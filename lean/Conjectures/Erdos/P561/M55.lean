import Mathlib.Order.Lattice.Nat
import Conjectures.Erdos.P561.M44
import Conjectures.Erdos.P561.M45
import Conjectures.Erdos.P561.M46
import Conjectures.Erdos.P561.M48
import Conjectures.Erdos.P561.M52
import Conjectures.Erdos.P561.M53
import Conjectures.Erdos.P561.M54
/- Adapted from github.com/rleshner/erdos-561 (1abd4cd12c3782d22916dbf41f4dfaf26c8f4cbc), MIT License, Copyright (c) 2026 Robert Leshner. -/
section Mod353
open Finset SimpleGraph
open scoped Classical
namespace Erdos561
theorem gap3_small_boundary_budget_of_caseII
    (dispatch : ∀ c : CaseIICtx, CaseIITopData c → c.Goal)
    {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {a b : List ℕ} (hab : (a,b) ∈ shiftFam n m d S 0)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hne : Ks ≠ []) (hposKs : 1 ≤ (Ks.map (bdryDef G D)).sum → 2 ≤ Ks.length) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hb : ∀ K ∈ Ks, 3 * bdryDef G D K < D)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (hsize : layerW (shiftFam n m d S 0) (D + 1) ≤ Ks.length)
    (X : Finset (Fin N))
    (hdegH : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (h1 : ∃ y ∈ achievableSet Ks X, y < a.length ∧
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) - y < b.length)
    (hT : ∃ h ∈ Finset.Icc 1 D, ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) 0) h < layerW (shiftFam n m d S 0) h) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  classical
  let F := shiftFam n m d S 0
  let W := layerW F (D + 1)
  have hF : IsValidFam F := isValidFam_shiftFam hn hm d S 0
  have hlen : 1 ≤ Ks.length := List.length_pos_iff.mpr hne
  have hsmall (K) (hK : K ∈ Ks) : SmallBdryComp G D 3 K := ⟨hcomp K hK, hb K hK⟩
  have hcount (L : List (Finset (Fin N))) : L.length ≤ (L.map (fun K => max 1 (bdryDef G D K))).sum := by
    induction L with
    | nil => rfl
    | cons K L ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  have hbudget := hsize.trans (hcount Ks)
  have hbds := smallBdryComp_Ks_sum_bounds hD (by decide : 3 ≤ 3) Ks hsmall
  have hw : Ks.map (fun K => (K.card - 1) / 2) = Ks.map (fun K => K.card / 2) :=
    List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega
  have huntrap := layerW_one_untrapped_of_h1_hit hn hm hS hab hnd hcomp h1
  have hlt := targetLFam_shiftFam_extract_lt (by omega : 3 ≤ D) hn hm hS hell hnd hcomp
    (X := X) (by omega)
  rw [hw] at huntrap hT hlt he_del
  let c : CaseIICtx :=
    { N, D, L_bound := targetLFam F, α := 3, β := D - 3, need := W,
      hD5 := hD, hα3 := le_rfl, hβ2 := by omega, hsum := by omega,
      G, hdegG := hdeg, n, m, hn, hm, d, k := 0, S, hS, hG, hIH, Ks, hnd, hdisj,
      hne,
      hcomp := hsmall, X, hdegH,
      he_tot := by rw [Nat.mul_add]; omega,
      hF'_lt := hlt,
      hFsub_lt := fun _ hFs hLe hArr => targetLFam_lt_of_deg_lt_ell (by omega) hdegH hF hFs hArr hell hLe,
      hneed_bdry := hbudget, hWD1 := hbudget, h1_untrapped := huntrap,
      hT_ne := by
        obtain ⟨h, hh, hbad⟩ := hT
        obtain ⟨hpos, hD'⟩ := Finset.mem_Icc.mp hh
        have hne : h ≠ 1 := fun hEq => by subst h; omega
        exact ⟨h, mem_trappedLayers_iff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hD'⟩, hbad⟩⟩ }
  obtain ⟨a', b', hm', hsum', ha2', _, hb2', _, _, htau'⟩ :=
    exists_top_layer_achiever_fam (by omega : 3 ≤ D) hF hG hell hdeg
  by_cases shape : D=5 → Ks.length=3 → W=3 →
      ∃ A B, (A,B)∈F ∧ ((0<countGe A 5 ∧ 0<countGe B 2) ∨ (0<countGe A 2 ∧ 0<countGe B 5))
  swap
  · push Not at shape
    obtain ⟨five,_,_,no⟩ := shape
    have pos (l : List ℕ) (valid : IsValidSeq l) (i : ℕ)
        (le : i≤l[0]'(isValidSeq_length_pos valid)) : 0<countGe l i := by
      cases l with
      | nil => exact False.elim (valid.1 rfl)
      | cons head tail =>
        change i≤head at le
        simp [countGe, le]
    have left : 3≤a'[0]'(isValidSeq_length_pos (hF _ hm').1) := by
      by_contra! small
      exact (Nat.not_lt_of_ge ((no a' b' hm').2 (pos a' (hF _ hm').1 _ ha2')))
        (pos b' (hF _ hm').2 _ (by omega))
    have right : 3≤b'[0]'(isValidSeq_length_pos (hF _ hm').2) := by
      by_contra! small
      exact (Nat.not_lt_of_ge ((no a' b' hm').1 (pos a' (hF _ hm').1 _ (by omega))))
        (pos b' (hF _ hm').2 _ hb2')
    exact pureBranchI_residual_shift_of_caseII dispatch hD hdeg hn hm hS hG hell hnu hIH
      a' b' hm' left right hsum' htau'
  have htop : CaseIITopData c :=
    { hk0 := rfl, hell, hnu, hL_eq := rfl, hneed_eq := rfl,
      hb_pos_Ks2 := hposKs,
      hbdry_bonus := fun K hK => by
        change bdryDef G D K ≤ (Ks.map (fun C => (D - bdryDef G D C) / 2)).sum - W
        change K ∈ Ks at hK
        have hmem := List.le_sum_of_mem (List.mem_map_of_mem
          (f := fun C => max 1 (bdryDef G D C)) hK)
        exact Nat.le_sub_of_add_le ((Nat.add_le_add ((le_max_right 1 _).trans hmem) hsize).trans hbds.1),
      hbdry3 := fun K hK => by have := hb K hK; change 3 * bdryDef G D K ≤ D - 1; omega,
      hbdry7 := fun K hK h7 => by
        have := hb K hK
        have := (hcomp K hK).hb_par
        change D ≤ 7 at h7
        change bdryDef G D K ≤ 1
        omega,
      hfive_pair := shape,
      hneed_count := fun _ _ => Or.inl hsize,
      hneed_omit := fun K hK two => by
        change K∈Ks at hK
        change 2≤Ks.length at two
        change W ≤ ((Ks.erase K).map (fun J => (D-bdryDef G D J)/2)).sum
        have len := List.length_erase_of_mem hK
        have charge := hcount (Ks.erase K)
        have credit := (smallBdryComp_Ks_sum_bounds hD (by decide : 3≤3) (Ks.erase K)
          (fun J mem => hsmall J (List.mem_of_mem_erase mem))).1
        change W≤Ks.length at hsize
        omega,
      hsum_bd := hbds.1,
      hex_top := ⟨a', b', hm', ha2', hb2', hsum', htau'⟩ }
  rw [targetLFam_eq_sum_layerW_D hF hell, Finset.sum_Icc_succ_top (by omega)]
  exact dispatch c htop
theorem gap3_chit_small_sublist_of_caseII
    (dispatch : ∀ c : CaseIICtx, CaseIITopData c → c.Goal)
    {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (hChit : ∃ h ∈ Finset.Icc 3 D,
      max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) <
      layerW (shiftFam n m d S 0) h)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup)
    (hWtop_2e : D * layerW (shiftFam n m d S 0) (D + 1) ≤
      2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (hdisj : Ks.Pairwise Disjoint) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hnuK : ∀ K ∈ Ks, matchingNum (inducedOn G K) = (K.card - 1) / 2)
    (L : List (Finset (Fin N))) (hsub : L.Sublist Ks) (hne : L ≠ [])
    (hposL : 1 ≤ (L.map (bdryDef G D)).sum → 2 ≤ L.length)
    (hb : ∀ K ∈ L, 3 * bdryDef G D K < D)
    (hsize : layerW (shiftFam n m d S 0) (D + 1) ≤ L.length) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  have hndL := hnd.sublist hsub
  have hdisjL := hdisj.sublist hsub
  have hcompL : ∀ K ∈ L, OddDegDComp G D K := fun K hK => hcomp K (hsub.subset hK)
  have hnuL : ∀ K ∈ L, matchingNum (inducedOn G K) = (K.card - 1) / 2 :=
    fun K hK => hnuK K (hsub.subset hK)
  have hLsub : L.toFinset ⊆ Ks.toFinset := fun _ h => List.mem_toFinset.mpr (hsub.subset (List.mem_toFinset.mp h))
  have hsmall : ∀ K ∈ L, SmallBdryComp G D 3 K := fun K hK => ⟨hcompL K hK, hb K hK⟩
  have hbds := (smallBdryComp_Ks_sum_bounds hD (by decide : 3 ≤ 3) L hsmall).1
  have hpay : layerW (shiftFam n m d S 0) (D + 1) ≤ (L.map (fun K => (D - bdryDef G D K) / 2)).sum :=
    hsize.trans ((Nat.le_add_left _ _).trans hbds)
  obtain ⟨X, hdegX, _, heX⟩ := greedy_deg_extract (delIntEdgesList G L) D (by omega)
  have heL := delIntEdgesList_edges_oddDegD G L hdisjL hcompL
  let F := shiftFam n m d S 0
  let Δ := (L.map (fun K => (K.card - 1) / 2)).sum + X.card
  let F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet L X)) 0
  by_cases hz : ∀ h ∈ Finset.Icc 1 D, layerW F h ≤ Δ + layerW F' h
  · exact gap3_case0_close (by omega) hn hm hS hG hell hIH L hndL hdisjL hne hcompL X heX hpay hz
  push Not at hz
  by_cases hhit : ∃ y ∈ achievableSet L X, y < a_top.length ∧ Δ - y < b_top.length
  · exact gap3_small_boundary_budget_of_caseII dispatch hD hdeg hn hm hS hG hell hnu hIH hmem L hndL
      hdisjL hne hposL hcompL hb heL hsize X hdegX heX hhit hz
  have hr : Ks.length - L.length ≤ X.card := by
    let Drop := Ks.toFinset \ L.toFinset
    have hDrop_card : Drop.card = Ks.length - L.length := by
      have hs := Finset.card_sdiff_add_card_eq_card hLsub
      rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup hndL] at hs
      dsimp only [Drop]; omega
    have hper : ∀ K ∈ Drop, 1 ≤ (X ∩ K).card := fun K hK => by
      have hKin : K ∈ Ks := List.mem_toFinset.mp (Finset.mem_sdiff.mp hK).1
      have hKnot : K ∉ L := fun hm => (Finset.mem_sdiff.mp hK).2 (List.mem_toFinset.mpr hm)
      exact Finset.card_pos.mpr (dropped_comp_hits_X_min (by omega) hdisj hsub hcomp hKin hKnot hdegX)
    have hpw : (Drop : Set (Finset (Fin N))).PairwiseDisjoint (fun K => X ∩ K) := by
      intro K₁ h1 K₂ h2 hne
      have hd : Disjoint K₁ K₂ := hdisj.forall
        (List.mem_toFinset.mp (Finset.mem_sdiff.mp h1).1)
        (List.mem_toFinset.mp (Finset.mem_sdiff.mp h2).1) hne
      exact hd.mono Finset.inter_subset_right Finset.inter_subset_right
    calc Ks.length - L.length
        = ∑ _ ∈ Drop, 1 := by simp [hDrop_card]
      _ ≤ ∑ K ∈ Drop, (X ∩ K).card := Finset.sum_le_sum hper
      _ = (Drop.biUnion (fun K => X ∩ K)).card := (Finset.card_biUnion hpw).symm
      _ ≤ X.card := Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_left))
  exact gap3_leaf3_minK_case1_close (by omega) hn hm hS hG hell hnu a_top b_top hmem haD hb2 hChit
    Ks hnd hWtop_2e L X hsub hndL hdisjL hcompL hnuL hpay hr heL heX
    (fun y hy hya hyb => hhit ⟨y, hy, hya, hyb⟩)
theorem gap3_top_width_le_length_erase_pos {N D W : ℕ} (hD : 1 ≤ D) {G : SimpleGraph (Fin N)}
    {Ks : List (Finset (Fin N))} {K : Finset (Fin N)} (hK : K ∈ Ks)
    (hb : 1 ≤ bdryDef G D K)
    (hW : D * W ≤ 2 * (Ks.map (fun C => (D - bdryDef G D C) / 2)).sum) :
    W ≤ (Ks.erase K).length := by
  let ef := fun C => (D - bdryDef G D C) / 2
  have he : (Ks.map ef).sum = ef K + ((Ks.erase K).map ef).sum := by
    simpa only [List.map_cons, List.sum_cons] using ((List.perm_cons_erase hK).map ef).sum_eq
  change D * W ≤ 2 * (Ks.map ef).sum at hW
  rw [he, Nat.mul_add] at hW
  have hrest := two_mul_econst_le_D_mul_len G D (Ks.erase K)
  change 2 * ((Ks.erase K).map ef).sum ≤ _ at hrest
  have hs : 2 * ef K < D := by dsimp only [ef]; omega
  have hstrict : D * W < D * ((Ks.erase K).length + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hstrict)
theorem gap3_chit_erase_exception_of_caseII
    (dispatch : ∀ c : CaseIICtx, CaseIITopData c → c.Goal)
    {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (hChit : ∃ h ∈ Finset.Icc 3 D,
      max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) <
      layerW (shiftFam n m d S 0) h)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup)
    (hWtop_2e : D * layerW (shiftFam n m d S 0) (D + 1) ≤
      2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (hdisj : Ks.Pairwise Disjoint) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hnuK : ∀ K ∈ Ks, matchingNum (inducedOn G K) = (K.card - 1) / 2)
    (hlen : 3 ≤ Ks.length) {K : Finset (Fin N)} (hK : K ∈ Ks)
    (hpos : 1 ≤ bdryDef G D K) (hsmall : ∀ C ∈ Ks, C ≠ K → 3 * bdryDef G D C < D) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  have htwo : 2 ≤ (Ks.erase K).length := by rw [List.length_erase_of_mem hK]; omega
  have hcount := gap3_top_width_le_length_erase_pos (by omega : 1 ≤ D) hK hpos hWtop_2e
  apply gap3_chit_small_sublist_of_caseII dispatch hD hdeg hn hm hS hG hell hnu hIH a_top b_top hmem
    haD hb2 hChit Ks hnd hWtop_2e hdisj hcomp hnuK (Ks.erase K) (List.erase_sublist ..)
    (List.length_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 2) htwo)) (fun _ => htwo)
  · intro C hC
    exact hsmall C (List.mem_of_mem_erase hC) (hnd.mem_erase_iff.mp hC).1
  · exact hcount
end Erdos561
end Mod353
section Mod354
open Finset SimpleGraph
open scoped Classical
namespace Erdos561
private lemma gap3_side_needs_boundary {w c u x : ℕ} (hx : x ≤ w)
    (hf : x ≤ (2*w+1-(w+1-x)+(c-(w+1-x)))/(u+1)) :
    u*x ≤ w ∨ (u-1)*x+1 ≤ c := by
  have hprod := (Nat.mul_le_mul_left (u+1) hf).trans (Nat.mul_div_le _ _)
  rw [Nat.add_mul,one_mul] at hprod
  by_cases h : c ≤ w+1-x
  · left; omega
  · right
    have he := Nat.sub_mul u 1 x
    rw [one_mul] at he
    omega
private lemma gap3_half_impossible {w c e u v x y : ℕ}
    (hu : 2 ≤ u) (hv : 2 ≤ v) (hx : x ≤ w) (hy : y ≤ w) (hxy : w+2 ≤ x+y)
    (hr : u*x ≤ w ∨ (u-1)*x+1 ≤ c) (hb : v*y ≤ w ∨ (v-1)*y+1 ≤ e) :
    2*(u+v) ≤ c+e+3 := by
  have hx2 : 2 ≤ x := by omega
  have hy2 : 2 ≤ y := by omega
  have one_side {a b z q k : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hz : 2 ≤ z)
      (hlo : a*z ≤ w) (hsum : w+2 ≤ z+q) (hcost : (b-1)*q+1 ≤ k) :
      2*(a+b) ≤ k+3 := by
    have haeq : a-1+1=a := by omega
    have hab := Nat.mul_le_mul_left (a-1) hz
    have hq : 2*a ≤ q := by rw [←haeq,Nat.add_mul,one_mul] at hlo; omega
    have hcost' := Nat.mul_le_mul_left (b-1) hq
    obtain ⟨a',rfl⟩ := Nat.exists_eq_add_of_le ha
    obtain ⟨b',rfl⟩ := Nat.exists_eq_add_of_le hb
    simp only [show 2+b'-1=b'+1 by omega] at hcost hcost'
    nlinarith only [hcost,hcost',Nat.zero_le (a'*b'),Nat.zero_le b']
  rcases hr with hr|hr <;> rcases hb with hb|hb
  · have h1 := Nat.mul_le_mul_right x hu
    have h2 := Nat.mul_le_mul_right y hv
    omega
  · have := one_side hu hv hx2 hr hxy hb
    omega
  · have := one_side hv hu hy2 hb (show w+2≤y+x by omega) hr
    omega
  · have h1 := Nat.mul_le_mul_left (u-1) hx2
    have h2 := Nat.mul_le_mul_left (v-1) hy2
    omega
theorem gap3_unpaid_pivot {N D h : ℕ} (hD : 3 ≤ D)
    {G : SimpleGraph (Fin N)} {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hc : ∀ K ∈ Ks, OddDegDComp G D K)
    {X U : Finset (Fin N)} {a b : List ℕ} (hp : (a,b) ∈ shiftFam n m d S 0)
    {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hh : 2 ≤ h) (huv : h+1 ≤ u+v)
    (hcu : 1 ≤ countGe a u) (hcv : 1 ≤ countGe b v)
    (hw : layerW (shiftFam n m d S 0) h ≤ countGe a u + countGe b v-1)
    (hcol : HasABColoring (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U) (u-1) (v-1)) :
    let Δ := (Ks.map (fun K => (K.card-1)/2)).sum + X.card
    let F := shiftFam n m d S 0
    let F' := shiftFam n m (d+Δ) (finsetAdd S (achievableSet Ks X)) 0
    Δ + layerW F' h < layerW F h → Δ + U.card < layerW F h →
      ∃ K ∈ Ks, 2*h ≤ bdryDef G D K + 1 ∨
        ((u = 1 ∨ v = 1) ∧ h*(layerW F h - Δ + 1) ≤ K.card/2) := by
  intro Δ F F' htrap hunpaid
  have ha := (isValidFam_shiftFam hn hm d S 0 _ hp).1
  have hb := (isValidFam_shiftFam hn hm d S 0 _ hp).2
  let A := countGe a u
  let B := countGe b v
  change layerW F h ≤ A+B-1 at hw
  change 1 ≤ A at hcu
  change 1 ≤ B at hcv
  have hmap : Ks.map (fun K => K.card/2) = Ks.map (fun K => (K.card-1)/2) :=
    List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hc K hK); omega
  have htot : (Ks.map (fun K => K.card/2)).sum + X.card = Δ := by rw [hmap]
  have hΔin : Δ ∈ achievableSet Ks X := mem_achievableSet_iff.mpr
    ⟨Ks.toFinset,Subset.rfl,X.card,le_rfl,by rw [List.sum_toFinset _ hnd,htot]⟩
  have hno (y) (hy : y ∈ achievableSet Ks X) (hya : y < A) (hyb : Δ-y < B) : False := by
    have hdrop := layerW_drop_of_achievable_k0 hn hm hS hp hnd (fun K hK => (hc K hK).hodd)
      hy (h:=h) (by omega) huv hya hyb
    change A+B-1 ≤ Δ+layerW F' h at hdrop
    omega
  have hA : A ≤ Δ := le_of_not_gt (fun hh => hno Δ hΔin hh (by omega))
  have hmiss : A-1 ∉ achievableSet Ks X := fun h => hno _ h (by omega) (by omega)
  obtain ⟨K,hK,J,hJ,_,hl,hr⟩ := exists_gap_partition_of_not_achievable Ks hnd X
    (t_val:=A-1) (by omega) hmiss
  let W₁ := ∑ C ∈ J, C.card/2
  let W₂ := ∑ C ∈ Ks.toFinset.erase K \ J, C.card/2
  let w := K.card/2
  change W₁+X.card < A-1 at hl
  change A-1 < W₁+w at hr
  have hsum₁ : W₂+W₁ = ∑ C ∈ Ks.toFinset.erase K, C.card/2 := sum_sdiff hJ
  have hsum₂ := Finset.add_sum_erase Ks.toFinset (fun C => C.card/2) (List.mem_toFinset.mpr hK)
  rw [List.sum_toFinset _ hnd] at hsum₂
  have hmem₁ : W₁+X.card ∈ achievableSet Ks X := mem_achievableSet_iff.mpr
    ⟨J,hJ.trans (erase_subset ..),X.card,le_rfl,rfl⟩
  have hBub : B ≤ W₂+w := by by_contra! h; exact hno _ hmem₁ (by omega) (by omega)
  have hA' : countGe (a.drop W₁) u = A-W₁ := ns_countGe_drop_antitone ha.2.2 _ _
  have hB' : countGe (b.drop (W₂+X.card)) v = B-(W₂+X.card) := ns_countGe_drop_antitone hb.2.2 _ _
  let H := deleteVertsEdges (delIntEdgesList G Ks) X
  let τ := tauAB H (u-1) (v-1)
  have hτ : τ ≤ U.card := tauAB_le_of_coloring hcol
  let a' := a.drop W₁
  let b' := b.drop (W₂+X.card)
  let x := countGe a' u
  let y := countGe b' v
  change x = A-W₁ at hA'
  change y = B-(W₂+X.card) at hB'
  have hx : x ≤ w := by omega
  have hy : y ≤ w := by omega
  have hxy : w+2 ≤ x+y := by omega
  have htop : w+1+τ < x+y := by omega
  have hsize : K.card=2*w+1 := by have := oddDegDComp_card_eq (hc K hK); dsimp only [w]; omega
  obtain ⟨r,s,hrs,hred,hblue⟩ := lemma43_smart_bRB ha hb (hG _ hp) hK hJ (X:=X)
    (sum_degree_delIntEdgesList_le_bdryDef hK ((hc K hK).toSmallBdryComp_one hD)) (by omega : 1≤u) (by omega : 1≤v)
  change ∀ t : ℕ, 2 ≤ u → t ≤ K.card → starPackCapGe a' u (K.card-t+(r-t)) < x → t < y →
    x+y ≤ starPackCapGe a' u (K.card-t+(r-t)) + t + 1 + τ at hred
  change ∀ t : ℕ, 2 ≤ v → t ≤ K.card → starPackCapGe b' v (K.card-t+(s-t)) < y → t < x →
    x+y ≤ starPackCapGe b' v (K.card-t+(s-t)) + t + 1 + τ at hblue
  have hr (hu2 : 2 ≤ u) : x ≤ (2*w+1-(w+1-x)+(r-(w+1-x)))/(u+1) := by
    by_contra! h
    have hcap := (starPackCapGe_le_div a' u (K.card-(w+1-x)+(r-(w+1-x))))
    rw [←hsize] at h
    have := hred (w+1-x) hu2 (by omega) (hcap.trans_lt h) (by omega)
    omega
  have hs (hv2 : 2 ≤ v) : y ≤ (2*w+1-(w+1-y)+(s-(w+1-y)))/(v+1) := by
    by_contra! h
    have hcap := (starPackCapGe_le_div b' v (K.card-(w+1-y)+(s-(w+1-y))))
    rw [←hsize] at h
    have := hblue (w+1-y) hv2 (by omega) (hcap.trans_lt h) (by omega)
    omega
  refine ⟨K,hK,?_⟩
  have hrow : layerW F h-Δ+1 ≤ x ∧ layerW F h-Δ+1 ≤ y := by omega
  have endpoint {z k j : ℕ} (zrow : layerW F h-Δ+1 ≤ z) (z2 : 2≤z) (jh : h ≤ j)
      (hk : k ≤ bdryDef G D K) (zalt : j*z ≤ w ∨ (j-1)*z+1 ≤ k) :
      2*h ≤ bdryDef G D K + 1 ∨ h*(layerW F h-Δ+1) ≤ w := by
    rcases zalt with hz | hz
    · exact Or.inr ((Nat.mul_le_mul jh zrow).trans hz)
    · have := Nat.mul_le_mul (Nat.sub_le_sub_right jh 1) z2
      omega
  by_cases hu2 : 2≤u
  · by_cases hv2 : 2≤v
    · have := gap3_half_impossible hu2 hv2 hx hy hxy
        (gap3_side_needs_boundary hx (hr hu2)) (gap3_side_needs_boundary hy (hs hv2))
      exact Or.inl (by omega)
    · have hv1 : v=1 := by omega
      rcases endpoint hrow.1 (by omega) (show h≤u by omega) (by omega : r ≤ bdryDef G D K)
        (gap3_side_needs_boundary hx (hr hu2)) with z | z
      · exact Or.inl z
      · exact Or.inr ⟨Or.inr hv1,z⟩
  · have hu1 : u=1 := by omega
    rcases endpoint hrow.2 (by omega) (show h≤v by omega) (by omega : s ≤ bdryDef G D K)
      (gap3_side_needs_boundary hy (hs (by omega))) with z | z
    · exact Or.inl z
    · exact Or.inr ⟨Or.inl hu1,z⟩
theorem gap3_upper_row_debt {N D h : ℕ} (hD : 3 ≤ D)
    {G : SimpleGraph (Fin N)} {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hd : Ks.Pairwise Disjoint)
    (hc : ∀ K ∈ Ks, OddDegDComp G D K) {X : Finset (Fin N)} {w : ℕ}
    (hmax : ∀ K ∈ Ks, K.card/2 ≤ w) (hh : 2 ≤ h)
    (hbd : ∀ K ∈ Ks, bdryDef G D K+1 < 2*h) :
    let row := layerW (shiftFam n m d S 0)
    let Δ := (Ks.map (fun K => (K.card-1)/2)).sum+X.card
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    ∃ α β, α+β=h-1 ∧ row h ≤ Δ+tauAB H α β+(w/h-1) := by
  intro row Δ H
  by_contra! hncover
  have hnall (α β) (hsum : α+β=h-1) : Δ+tauAB H α β < row h := by
    have := hncover α β hsum; omega
  let F' := shiftFam n m (d+Δ) (finsetAdd S (achievableSet Ks X)) 0
  have hmap : Ks.map (fun K => K.card/2) = Ks.map (fun K => (K.card-1)/2) :=
    List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hc K hK); omega
  have hH : ArrowsFam H F' := by
    have ha := arrowsFam_shiftFam_of_oddDegD_extract hn hm hS hG Ks hnd hd X
    dsimp only at ha; rw [hmap] at ha; exact ha
  obtain ⟨α,β,hab,hpost⟩ := exists_tauAB_ge_layerW (isValidFam_shiftFam hn hm _ _ 0) hH hh
  have htrap : Δ+layerW F' h < row h := (Nat.add_le_add_left hpost _).trans_lt (hnall α β hab)
  have hre := hnall 0 (h-1) (Nat.zero_add _)
  obtain ⟨x,hx,u,v,hp,hu,hv,huv,hcu,hcv,hw⟩ := layerW_achieved_pair_k0 hn hm
    (by omega : 1 ≤ h) (by change 1 ≤ row h; omega)
  obtain ⟨U,hcol,hcard⟩ := exists_min_tauAB H (u-1) (v-1)
  have hbad := hnall (u-1) (v-1) (by omega)
  obtain ⟨K,hK,hforced⟩ := gap3_unpaid_pivot hD hn hm hS hG hnd hc hp hu hv hh (by omega) hcu hcv hw
    hcol htrap (by change Δ+U.card < row h; omega)
  rcases hforced with hlarge | ⟨_,hweight⟩
  · exact (not_le.mpr (hbd K hK)) hlarge
  · change h*(row h-Δ+1) ≤ K.card/2 at hweight
    have hq : row h-Δ+1 ≤ w/h := (Nat.le_div_iff_mul_le (by omega)).mpr (by
      rw [Nat.mul_comm]; exact hweight.trans (hmax K hK))
    have hz := hncover 0 (h-1) (Nat.zero_add _)
    omega
private lemma credit_after_two {D W a b R : ℕ} (hd : 5 ≤ D) (hw : 3 ≤ W)
    (ha : 2*a ≤ D) (hb : 2*b ≤ D) (hc : D*W ≤ 2*(a+b+R)) : W ≤ R := by
  by_cases he : D = 5
  · subst D; omega
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (show 6 ≤ D by omega)
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hw
  have hprod : 2*D+2*W ≤ D*W := by rw [hi,hj]; nlinarith [Nat.zero_le (i*j)]
  omega
theorem gap3_bottom_slack_of_funded {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D+1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hK2 : 2 ≤ Ks.length) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K) {X : Finset (Fin N)}
    (heX : D*X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hWpos : 1 ≤ layerW (shiftFam n m d S 0) (D+1))
    (hfail : ¬ targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard)
    {A : Finset (Fin N)} (hA : A ∈ Ks)
    (hfund : ∀ B ∈ Ks.erase A, (∀ C ∈ Ks.erase A, C.card/2 ≤ B.card/2) →
      layerW (shiftFam n m d S 0) (D+1) ≤ prefixCredit G D ((Ks.erase A).erase B)) :
    layerW (shiftFam n m d S 0) D + A.card/2 <
      (Ks.map (fun K => (K.card-1)/2)).sum + X.card := by
  let L := Ks.erase A
  have hLlen : Ks.length = L.length+1 := (List.perm_cons_erase hA).length_eq
  have hnL : L ≠ [] := by intro h; simp [h] at hLlen; omega
  obtain ⟨B,hB,hmax⟩ := exists_max_mem L hnL (fun K => K.card/2)
  let Q := L.erase B
  have hpay := hfund B hB hmax
  change _ ≤ prefixCredit G D Q at hpay
  have hneQ : Q ≠ [] := by intro h; simp [h,prefixCredit] at hpay; omega
  have hsub : Q.Sublist Ks := (List.erase_sublist ..).trans (List.erase_sublist ..)
  obtain ⟨i,hi,_,hband⟩ := exists_layer_in_prefix_band hD hn hm hS hG hell hIH
    (hnd.sublist hsub) (hdisj.sublist hsub) (fun K hK => hsub.subset hK) hcomp heX hneQ
    (fun K hK => hmax K (List.mem_of_mem_erase hK)) hpay hfail
  have hanti := layerW_antitone_h (shiftFam n m d S 0) (mem_Icc.mp hi).2
  have hQ : prefixMass L = B.card/2 + prefixMass Q := ((List.perm_cons_erase hB).map (fun C => C.card/2)).sum_eq
  have hL : prefixMass Ks = A.card/2 + prefixMass L := ((List.perm_cons_erase hA).map (fun C => C.card/2)).sum_eq
  have hwmap : Ks.map (fun K => (K.card-1)/2) = Ks.map (fun K => K.card/2) :=
    List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega
  rw [hwmap]
  change _ < prefixMass Ks + X.card
  omega
theorem gap3_bottom_slack {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D+1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hK2 : 2 ≤ Ks.length) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K) {X : Finset (Fin N)}
    (heX : D*X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hWtop_2e : D*layerW (shiftFam n m d S 0) (D+1) ≤
      2*(Ks.map (fun K => (D-bdryDef G D K)/2)).sum)
    (hWpos : 1 ≤ layerW (shiftFam n m d S 0) (D+1))
    (hfail : ¬ targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard)
    {A : Finset (Fin N)} (hA : A ∈ Ks)
    (hwide_or_long : 3 ≤ layerW (shiftFam n m d S 0) (D+1) ∨
      layerW (shiftFam n m d S 0) (D+1)+2 ≤ Ks.length) :
    layerW (shiftFam n m d S 0) D + A.card/2 <
      (Ks.map (fun K => (K.card-1)/2)).sum + X.card := by
  apply gap3_bottom_slack_of_funded (by omega) hn hm hS hG hell hIH hnd hdisj hK2 hcomp heX hWpos hfail hA
  intro B hB _
  let L := Ks.erase A
  let Q := L.erase B
  change _ ≤ prefixCredit G D Q
  rcases hwide_or_long with hw | hlen
  · have hEL : prefixCredit G D Ks = (D-bdryDef G D A)/2 + prefixCredit G D L :=
      ((List.perm_cons_erase hA).map (fun K => (D-bdryDef G D K)/2)).sum_eq
    have hEQ : prefixCredit G D L = (D-bdryDef G D B)/2 + prefixCredit G D Q :=
      ((List.perm_cons_erase hB).map (fun K => (D-bdryDef G D K)/2)).sum_eq
    change _ ≤ 2*prefixCredit G D Ks at hWtop_2e
    rw [hEL,hEQ,←Nat.add_assoc] at hWtop_2e
    exact credit_after_two hD hw (by omega) (by omega) hWtop_2e
  · have hLlen : Ks.length = L.length+1 := (List.perm_cons_erase hA).length_eq
    have hQlen : L.length = Q.length+1 := (List.perm_cons_erase hB).length_eq
    have hsub : Q.Sublist Ks := (List.erase_sublist ..).trans (List.erase_sublist ..)
    have hcredit := length_le_prefix_credit (by omega : 2 ≤ D) Q (fun K hK => hcomp K (hsub.subset hK))
    omega
theorem gap3_bottom_slack_of_caseII
    (dispatch : ∀ c : CaseIICtx, CaseIITopData c → c.Goal)
    {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a b : List ℕ) (hab : (a,b) ∈ shiftFam n m d S 0)
    (haD : a[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hab).1) = D)
    (hb2 : b[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hab).2) = 2)
    (hChit : ∃ h ∈ Icc 3 D, max (countGe a h + b.length - 1)
      (countGe a (h - 1) + countGe b 2 - 1) < layerW (shiftFam n m d S 0) h)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K) (hnuK : ∀ K ∈ Ks,
      matchingNum (inducedOn G K) = (K.card - 1) / 2) {X : Finset (Fin N)}
    (heX : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hW : 2 ≤ layerW (shiftFam n m d S 0) (D+1))
    (hE : D * layerW (shiftFam n m d S 0) (D+1) ≤ 2 * prefixCredit G D Ks)
    (hexception : ¬ (D = 6 ∧ Ks.length = 3 ∧ layerW (shiftFam n m d S 0) (D+1) = 2 ∧
        ∃ C ∈ Ks, ∃ A ∈ Ks, ∃ B ∈ Ks,
          bdryDef G D C = 4 ∧ bdryDef G D A = 2 ∧ bdryDef G D B = 0)) :
    ∀ A ∈ Ks, layerW (shiftFam n m d S 0) D + A.card/2 <
      (Ks.map (fun K => (K.card-1)/2)).sum + X.card ∨
      targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  intro A hA
  by_cases hfail : targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard
  · exact Or.inr hfail
  left
  let W := layerW (shiftFam n m d S 0) (D+1)
  change 2 ≤ W at hW
  have hlen : W ≤ Ks.length := Nat.le_of_mul_le_mul_left (hE.trans
    (two_mul_econst_le_D_mul_len G D Ks)) (by omega : 0 < D)
  by_cases hsize : 3 ≤ W ∨ W+2 ≤ Ks.length
  · exact gap3_bottom_slack hD hn hm hS hG hell hIH hnd hdisj (by omega) hcomp heX hE
      (show 1 ≤ W by omega) hfail hA hsize
  have hW2 : W = 2 := by omega
  by_cases htwo : Ks.length = 2
  · have hb0 (K) (hK : K ∈ Ks) : bdryDef G D K = 0 := by
      by_contra! hp
      have hs := gap3_top_width_le_length_erase_pos (by omega : 1 ≤ D) hK (by omega) hE
      change W ≤ (Ks.erase K).length at hs
      rw [List.length_erase_of_mem hK] at hs
      omega
    exfalso
    apply hfail
    apply gap3_chit_small_sublist_of_caseII dispatch hD hdeg hn hm hS hG hell hnu hIH a b hab haD hb2
      hChit Ks hnd hE hdisj hcomp hnuK Ks (List.Sublist.refl _)
      (by intro he; simp only [he, List.length_nil] at htwo; omega) (fun _ => by omega)
    · intro K hK; rw [hb0 K hK]; omega
    · exact hlen
  have hthree : Ks.length = 3 := by omega
  let L := Ks.erase A
  have hlenL : L.length = 2 := by dsimp only [L]; rw [List.length_erase_of_mem hA]; omega
  by_contra hnoslack
  have hbad : ¬ ∀ B ∈ L, (∀ C ∈ L, C.card/2 ≤ B.card/2) → W ≤ prefixCredit G D (L.erase B) :=
    fun hall => hnoslack (gap3_bottom_slack_of_funded (by omega) hn hm hS hG hell hIH hnd hdisj
      (by omega) hcomp heX (show 1 ≤ W by omega) hfail hA hall)
  push Not at hbad
  obtain ⟨B,hB,_,hbad⟩ := hbad
  have hB' : B ∈ Ks := List.mem_of_mem_erase hB
  let R := L.erase B
  have hlenR : R.length = 1 := by dsimp only [R]; rw [List.length_erase_of_mem hB]; omega
  obtain ⟨C, hR⟩ := List.length_eq_one_iff.mp hlenR
  have hCR : C ∈ R := hR ▸ List.mem_singleton_self _
  have hC : C ∈ Ks := List.mem_of_mem_erase (List.mem_of_mem_erase hCR)
  have hpA := List.perm_cons_erase hA
  have hpB := List.perm_cons_erase hB
  have hpaid : ¬W ≤ prefixCredit G D R := Nat.not_le_of_gt hbad
  have hrem : (D - bdryDef G D C) / 2 < 2 := by
    rw [hR] at hpaid
    simp only [prefixCredit, List.map_singleton, List.sum_singleton] at hpaid
    omega
  have hbCA := (hcomp C hC).hb_le
  have hparC := (hcomp C hC).hb_par
  have hbC : bdryDef G D C = D - 2 := by omega
  have hsum : prefixCredit G D Ks =
      (D - bdryDef G D A)/2 + (D - bdryDef G D B)/2 + (D - bdryDef G D C)/2 := by
    have sA : prefixCredit G D Ks = (D - bdryDef G D A)/2 + prefixCredit G D L :=
      (hpA.map (fun K => (D - bdryDef G D K) / 2)).sum_eq
    have sB : prefixCredit G D L = (D - bdryDef G D B)/2 + prefixCredit G D R :=
      (hpB.map (fun K => (D - bdryDef G D K) / 2)).sum_eq
    rw [sA, sB, hR]; simp only [prefixCredit, List.map_singleton, List.sum_singleton, add_assoc]
  have hE' : D * 2 ≤ 2 * prefixCredit G D Ks := hW2 ▸ hE
  have hAb := (hcomp A hA).hb_le
  have hBb := (hcomp B hB').hb_le
  have hAp := (hcomp A hA).hb_par
  have hBp := (hcomp B hB').hb_par
  have hbsum : bdryDef G D A + bdryDef G D B ≤ 2 := by omega
  have hAB : 3 * bdryDef G D A < D ∧ 3 * bdryDef G D B < D := by
    by_contra! hbad
    have hD6 : D = 6 := by omega
    have hbpat : (bdryDef G D A = 2 ∧ bdryDef G D B = 0) ∨
        (bdryDef G D B = 2 ∧ bdryDef G D A = 0) := by omega
    apply hexception
    refine ⟨hD6, hthree, hW2, C, hC, ?_⟩
    rcases hbpat with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨A, hA, B, hB', by omega, h1, h2⟩
    · exact ⟨B, hB', A, hA, by omega, h1, h2⟩
  apply hfail
  apply gap3_chit_erase_exception_of_caseII dispatch hD hdeg hn hm hS hG hell hnu hIH a b hab
    haD hb2 hChit Ks hnd hE hdisj hcomp hnuK (by omega) hC (by omega)
  intro K hK hne
  have hor := hpA.mem_iff.mp hK
  rcases List.mem_cons.mp hor with he | hk
  · simpa only [he] using hAB.1
  · have hor' := hpB.mem_iff.mp hk
    rcases List.mem_cons.mp hor' with he | hk'
    · simpa only [he] using hAB.2
    · change K ∈ R at hk'; rw [hR, List.mem_singleton] at hk'
      exact (hne hk').elim
private def SixPureAt (n m : List ℕ) (d : ℕ) (S : Finset ℕ) (h : ℕ) : Prop :=
  ∃ x ∈ S, (n.drop x,m.drop (d-x)) ∈ shiftFam n m d S 0 ∧
    ((1 ≤ countGe (m.drop (d-x)) h ∧ layerW (shiftFam n m d S 0) h ≤
       (n.drop x).length + countGe (m.drop (d-x)) h-1) ∨
     (1 ≤ countGe (n.drop x) h ∧ layerW (shiftFam n m d S 0) h ≤
       (m.drop (d-x)).length + countGe (n.drop x) h-1))
private theorem pure_at_three {N D : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) {a b : List ℕ} (hab : (a,b) ∈ shiftFam n m d S 0)
    (haD : a[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hab).1) = D)
    (hb2 : b[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hab).2) = 2)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hc : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)} :
    let Δ := (Ks.map (fun K => (K.card-1)/2)).sum + X.card
    let F := shiftFam n m d S 0
    let post := layerW (shiftFam n m (d+Δ) (finsetAdd S (achievableSet Ks X)) 0)
    Δ + post 3 < layerW F 3 → Δ+layerW F (D+1) ≤ layerW F 3 → SixPureAt n m d S 3 := by
  intro Δ F post htrap hlarge
  obtain ⟨x,hx,u,v,hp,hu,hv,huv,hcu,hcv,hw⟩ := layerW_achieved_pair_k0 hn hm
    (show 1 ≤ 3 by decide) (show 1 ≤ layerW F 3 by omega)
  change layerW F 3 ≤ _ at hw
  have hva := (isValidFam_shiftFam hn hm d S 0 _ hp).1
  have hvb := (isValidFam_shiftFam hn hm d S 0 _ hp).2
  by_cases hu1 : u=1
  · have hv3 : v=3 := by omega
    subst u; subst v
    exact ⟨x,hx,hp,Or.inl ⟨hcv,by rwa [ns_countGe_one_eq_length hva] at hw⟩⟩
  by_cases hv1 : v=1
  · have hu3 : u=3 := by omega
    subst u; subst v
    exact ⟨x,hx,hp,Or.inr ⟨hcu,by rw [ns_countGe_one_eq_length hvb,Nat.add_comm] at hw; exact hw⟩⟩
  have hu2 : u=2 := by omega
  have hv2 : v=2 := by omega
  subst u; subst v
  have hmap : Ks.map (fun K => K.card/2) = Ks.map (fun K => (K.card-1)/2) :=
    List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hc K hK); omega
  have hΔin : Δ ∈ achievableSet Ks X := mem_achievableSet_iff.mpr
    ⟨Ks.toFinset,Subset.rfl,X.card,le_rfl,by rw [List.sum_toFinset _ hnd,hmap]⟩
  have hle : countGe (n.drop x) 2 ≤ Δ := by
    by_contra! hh
    have ht := layerW_drop_of_achievable_k0 hn hm hS hp hnd (fun K hK => (hc K hK).hodd)
      hΔin (h:=3) (u:=2) (v:=2) (by decide) (by decide) hh (by change Δ-Δ < _; omega)
    change _ ≤ Δ + post 3 at ht
    omega
  have hrow := layerW_ge_countGe_add_of_mem (isValidFam_shiftFam hn hm d S 0) hp
    (h:=3) (by decide : 3+1 ≤ 2+2) hcu hcv
  have hsmall := btop2_v2_trapped_le_add_W (by decide : 2 ≤ 3) hn hm hS hab haD hb2 hnd hc htrap hp
    hcu hcv hle (Nat.le_antisymm hw hrow)
  change layerW F 3 ≤ Δ+layerW F (D+1)-1 at hsmall
  have hp3 : 1 ≤ layerW F 3 := by omega
  omega
theorem gap3_six_layers {N c : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = 7) (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {a b : List ℕ} (hab : (a,b) ∈ shiftFam n m d S 0)
    (ha : a[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hab).1) = 6)
    (hb : b[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hab).2) = 2)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hd : Ks.Pairwise Disjoint)
    (hc : ∀ K ∈ Ks, OddDegDComp G 6 K) {X A : Finset (Fin N)}
    (hmax : ∀ K ∈ Ks, K.card/2 ≤ A.card/2)
    (hedges : G.edgeSet.ncard = 6*(Ks.map (fun K => (K.card-1)/2)).sum +
      (Ks.map (fun K => (6-bdryDef G 6 K)/2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (heX : 6*X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hi : c ∈ Icc 3 5) :
    let F := shiftFam n m d S 0
    let row := layerW F
    let Δ := (Ks.map (fun K => (K.card-1)/2)).sum+X.card
    let post := layerW (shiftFam n m (d+Δ) (finsetAdd S (achievableSet Ks X)) 0)
    (∀ h ∈ Icc 1 (c-1), row h ≤ Δ+post h) → Δ+post c < row c →
    Δ+row 7 ≤ row c → row 6 + A.card/2 < Δ →
    (Icc 1 6).filter (fun h => row h < Δ) ≠ {6} →
    row 7 ≤ (Ks.map (fun K => (6-bdryDef G 6 K)/2)).sum → targetLFam F ≤ G.edgeSet.ncard := by
  intro F row Δ post hlo htrap hwide hlast hmulti hpay
  let w := A.card/2
  let H := deleteVertsEdges (delIntEdgesList G Ks) X
  have hpos : 1≤Δ := by omega
  have h5 : row 5 < Δ := by
    by_contra! hx
    apply hmulti
    ext i
    simp only [mem_filter,mem_Icc,mem_singleton]
    constructor
    · rintro ⟨⟨_,hi⟩,hlt⟩
      by_contra! hne
      have hanti := layerW_antitone_h F (show i≤5 by omega)
      change row 5 ≤ row i at hanti
      omega
    · rintro rfl; exact ⟨by decide,by omega⟩
  have hraw (h : ℕ) (hh : 1≤h) (ht : Δ+post h<row h) : row h≤Δ+w := by
    obtain ⟨K,hK,_,hb⟩ := trapped_layer_gap_ub hn hm hS ⟨_,hab⟩ hnd (fun K hK => (hc K hK).hodd) hh ht
    change row h+X.card+1 ≤ Δ+K.card/2 at hb
    have := hmax K hK; dsimp only [w]; omega
  have hl := (mem_Icc.mp hi)
  have hc34 : c=3 ∨ c=4 := by
    by_contra! h
    have he : c=5 := by omega
    rw [he] at htrap
    omega
  have hmap : Ks.map (fun K => K.card/2) = Ks.map (fun K => (K.card-1)/2) :=
    List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hc K hK); omega
  have harr := arrowsFam_shiftFam_of_oddDegD_extract hn hm hS hG Ks hnd hd X
  dsimp only at harr; rw [hmap] at harr
  have hs' (z) (hz : z ∈ finsetAdd S (achievableSet Ks X)) : z≤d+Δ := by
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_finsetAdd_iff.mp hz
    have hh := achievableSet_le_delta hnd hy
    rw [hmap] at hh; exact Nat.add_le_add (hS x hx) hh
  have hlt := targetLFam_shiftFam_extract_lt (by decide : 3≤6) hn hm hS hell hnd hc hpos
  have hii (k : ℕ) (hk : k=1 ∨ k=2) : row k ≤ Δ+post k :=
    hlo k (mem_Icc.mpr ⟨by omega,by omega⟩)
  have h1 := hii 1 (Or.inl rfl)
  have h2 := hii 2 (Or.inr rfl)
  have hext := targetLFam_eq_sum_layerW (isValidFam_shiftFam hn hm d S 0)
  rw [hell] at hext
  change targetLFam F = ∑ i ∈ Icc 1 7,row i at hext
  have hsix : targetLFam F = row 1+row 2+row 3+row 4+row 5+row 6+row 7 := by
    rw [hext,show Icc 1 7 = {1,2,3,4,5,6,7} by decide]
    simp [add_assoc]
  have edges : 6*Δ + (Ks.map (fun K => (6-bdryDef G 6 K)/2)).sum+H.edgeSet.ncard ≤ G.edgeSet.ncard := by
    dsimp only [Δ,H]; rw [Nat.mul_add]; omega
  have close (cost : post 1+post 2+row 3+row 4 ≤ H.edgeSet.ncard + 2*Δ+w) :
      targetLFam F ≤ G.edgeSet.ncard := by dsimp only [w] at cost; omega
  have cover4 (α β : ℕ) (hs : α+β=3) : post 1+post 2+tauAB H α β ≤ H.edgeSet.ncard := by
    have hp := degree_peel_sum_tauAB (D:=4) (M:=2) hn hm hs' harr hIH hlt
      (by decide) (by decide) (fun _ => α) (fun _ => β) (by intro h hh; have := mem_Icc.mp hh; omega)
    change (∑ h ∈ Icc 1 2,post h)+(∑ _h ∈ Icc 4 4,tauAB H α β) ≤ H.edgeSet.ncard at hp
    simpa [show Icc 1 2={1,2} by decide,Finset.sum_pair (by decide : ¬1=2),add_assoc] using hp
  rcases hc34 with rfl | rfl
  swap
  · have h123 := degree_peel_sum_tauAB (D:=4) (M:=3) hn hm hs' harr hIH hlt
      (by decide) (by decide) (fun _ => 0) (fun t => t-1) (by simp)
    change (∑ h ∈ Icc 1 3,post h)+_ ≤ H.edgeSet.ncard at h123
    have hp : post 1+post 2+post 3 ≤ H.edgeSet.ncard := by
      simpa [show Icc 1 3={1,2,3} by decide,add_assoc] using h123
    have hx := hlo 3 (by decide)
    have hw4 := hraw 4 (by decide) htrap
    exact close (by omega)
  have h3 := pure_at_three hn hm hS hab ha hb hnd hc (X:=X) htrap hwide
  have hw3 := hraw 3 (by decide) htrap
  by_cases ht4 : Δ+post 4 < row 4
  · by_cases hz3 : IsZOCoveredL3 H Δ F 3
    · have hw4 := hraw 4 (by decide) ht4
      obtain ⟨α,β,hαβ,hzo,hpaid⟩ := hz3
      have hres := degree_peel_sum_zeroOffset (D:=3) (M:=2) (by decide) (by decide)
        hn hm hs' harr hIH hlt (fun _ => α) (fun _ => β)
        (by intro h hh; have := mem_Icc.mp hh; exact ⟨by omega,hzo⟩)
      change (∑ i ∈ Icc 1 2,post i)+(∑ _i ∈ Icc 3 3,tauAB H α β) ≤ H.edgeSet.ncard at hres
      have hres' : post 1+post 2+tauAB H α β ≤ H.edgeSet.ncard := by
        simpa [show Icc 1 2={1,2} by decide,add_assoc] using hres
      change row 3≤Δ+tauAB H α β at hpaid
      exact close (by omega)
    · have hbound (u v : ℕ) (hs : u+v=4) (hu : 1≤u) (hv : 1≤v) (hzo : u=1 ∨ v=1)
          {aa bb : List ℕ} (hp : (aa,bb)∈F) (hcu : 1≤countGe aa u) (hcv : 1≤countGe bb v)
          (hw : row 3≤countGe aa u+countGe bb v-1) : 3*(row 3-Δ+1) ≤ w := by
        obtain ⟨U,hcol,hcard⟩ := exists_min_tauAB H (u-1) (v-1)
        have hbad : Δ+U.card < row 3 := by
          by_contra! h
          apply hz3
          refine ⟨u-1,v-1,by omega,?_,?_⟩
          swap
          · change row 3 ≤ Δ+tauAB H (u-1) (v-1); omega
          rcases hzo with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        obtain ⟨K,hK,hpiv⟩ := gap3_unpaid_pivot (by decide : 3≤6) hn hm hS hG hnd hc hp hu hv
          (by decide : 2≤3) hs.ge hcu hcv hw hcol htrap hbad
        rcases hpiv with hbd | ⟨_,hh⟩
        · have := (hc K hK).hb_le; omega
        · exact hh.trans (hmax K hK)
      obtain ⟨x,_,hp,hor⟩ := h3
      have hver := isValidFam_shiftFam hn hm d S 0 _ hp
      have hsmall : 3*(row 3-Δ+1) ≤ w := by
        rcases hor with ⟨hcv,hw⟩ | ⟨hcu,hw⟩
        · apply hbound 1 3 rfl (by decide) (by decide) (Or.inl rfl) hp _ hcv
          · rwa [ns_countGe_one_eq_length hver.1]
          · rw [ns_countGe_one_eq_length hver.1]; exact isValidSeq_length_pos hver.1
        · apply hbound 3 1 rfl (by decide) (by decide) (Or.inr rfl) hp hcu
          · rw [ns_countGe_one_eq_length hver.2]; exact isValidSeq_length_pos hver.2
          · rwa [ns_countGe_one_eq_length hver.2,Nat.add_comm]
      obtain ⟨α,β,hαβ,h4⟩ := gap3_upper_row_debt (X:=X) (by decide : 3≤6) hn hm hS hG hnd hd hc hmax
        (by decide : 2≤4) (fun K hK => by have := (hc K hK).hb_le; omega)
      change row 4≤Δ+tauAB H α β+(w/4-1) at h4
      have := cover4 α β hαβ
      exact close (by omega)
  · obtain ⟨α,β,hs,hw⟩ := exists_tauAB_ge_layerW (isValidFam_shiftFam hn hm _ _ 0) harr (by decide : 2≤4)
    change post 4≤tauAB H α β at hw
    have := cover4 α β hs
    exact close (by omega)
end Erdos561
end Mod354
section Mod355
open Finset SimpleGraph
open scoped Classical
namespace Erdos561
theorem gap3_single_low_layer_of_caseII
    (dispatch : ∀ c : CaseIICtx, CaseIITopData c → c.Goal)
    {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a b : List ℕ) (hab : (a,b) ∈ shiftFam n m d S 0)
    (haD : a[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hab).1) = D)
    (hb2 : b[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hab).2) = 2)
    (hChit : ∃ h ∈ Icc 3 D, max (countGe a h + b.length - 1)
      (countGe a (h - 1) + countGe b 2 - 1) < layerW (shiftFam n m d S 0) h)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K) (hnuK : ∀ K ∈ Ks,
      matchingNum (inducedOn G K) = (K.card - 1) / 2) {X : Finset (Fin N)}
    (heX : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hW : 2 ≤ layerW (shiftFam n m d S 0) (D+1))
    (hE : D * layerW (shiftFam n m d S 0) (D+1) ≤ 2 * prefixCredit G D Ks)
    (hJ : (Icc 1 D).filter (fun h => layerW (shiftFam n m d S 0) h <
        (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) = {D})
    (hexception : ¬ (D = 6 ∧ Ks.length = 3 ∧ layerW (shiftFam n m d S 0) (D+1) = 2 ∧
        ∃ C ∈ Ks, ∃ A ∈ Ks, ∃ B ∈ Ks,
          bdryDef G D C = 4 ∧ bdryDef G D A = 2 ∧ bdryDef G D B = 0)) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  let W := layerW (shiftFam n m d S 0) (D+1)
  change 2 ≤ W at hW
  by_cases hsize : 3 ≤ W ∨ 4 ≤ Ks.length
  · exact gap3_single_low_layer_close hD hn hm hS hG hell hIH hnd hdisj hcomp heX
      (by change 1 ≤ W; omega) hE hsize hJ
  have hW2 : W = 2 := by omega
  have hlen : W ≤ Ks.length := Nat.le_of_mul_le_mul_left (hE.trans
    (two_mul_econst_le_D_mul_len G D Ks)) (by omega : 0 < D)
  by_cases htwo : Ks.length = 2
  · have hb0 (K) (hK : K ∈ Ks) : bdryDef G D K = 0 := by
      by_contra! hp
      have hs := gap3_top_width_le_length_erase_pos (by omega : 1 ≤ D) hK (by omega) hE
      change W ≤ (Ks.erase K).length at hs
      rw [List.length_erase_of_mem hK] at hs
      omega
    apply gap3_chit_small_sublist_of_caseII dispatch hD hdeg hn hm hS hG hell hnu hIH a b hab haD hb2
      hChit Ks hnd hE hdisj hcomp hnuK Ks (List.Sublist.refl _)
      (by intro he; simp only [he, List.length_nil] at htwo; omega) (fun _ => by omega)
    · intro K hK; rw [hb0 K hK]; omega
    · exact hlen
  have hthree : Ks.length = 3 := by omega
  obtain ⟨A, hA, ha⟩ := exists_max_mem Ks (by intro h; simp only [h, List.length_nil] at hthree; omega)
    (fun K => K.card / 2)
  let L := Ks.erase A
  have hlenL : L.length = 2 := by dsimp only [L]; rw [List.length_erase_of_mem hA]; omega
  obtain ⟨B, hB, hb⟩ := exists_max_mem L (by intro h; simp only [h, List.length_nil] at hlenL; omega)
    (fun K => K.card / 2)
  have hB' : B ∈ Ks := List.mem_of_mem_erase hB
  let R := L.erase B
  have hlenR : R.length = 1 := by dsimp only [R]; rw [List.length_erase_of_mem hB]; omega
  obtain ⟨C, hR⟩ := List.length_eq_one_iff.mp hlenR
  have hCR : C ∈ R := hR ▸ List.mem_singleton_self _
  have hC : C ∈ Ks := List.mem_of_mem_erase (List.mem_of_mem_erase hCR)
  have hpA := List.perm_cons_erase hA
  have hpB := List.perm_cons_erase hB
  by_cases hpaid : W ≤ prefixCredit G D R
  · have hw : Ks.map (fun K => (K.card - 1) / 2) = Ks.map (fun K => K.card / 2) :=
      List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega
    rw [hw] at hJ
    apply gap3_close_of_two_erased_prefixes (by omega) hn hm hS hG hell hIH hnd hdisj hcomp heX
      hA ha hB hb (by change 1 ≤ W; omega) hpaid
    intro h hh hl
    exact mem_singleton.mp (hJ ▸ mem_filter.mpr ⟨hh, hl⟩)
  have hrem : (D - bdryDef G D C) / 2 < 2 := by
    rw [hR] at hpaid
    simp only [prefixCredit, List.map_singleton, List.sum_singleton] at hpaid
    omega
  have hbCA := (hcomp C hC).hb_le
  have hparC := (hcomp C hC).hb_par
  have hbC : bdryDef G D C = D - 2 := by omega
  have hsum : prefixCredit G D Ks =
      (D - bdryDef G D A)/2 + (D - bdryDef G D B)/2 + (D - bdryDef G D C)/2 := by
    have sA : prefixCredit G D Ks = (D - bdryDef G D A)/2 + prefixCredit G D L :=
      (hpA.map (fun K => (D - bdryDef G D K) / 2)).sum_eq
    have sB : prefixCredit G D L = (D - bdryDef G D B)/2 + prefixCredit G D R :=
      (hpB.map (fun K => (D - bdryDef G D K) / 2)).sum_eq
    rw [sA, sB, hR]; simp only [prefixCredit, List.map_singleton, List.sum_singleton, add_assoc]
  have hE' : D * 2 ≤ 2 * prefixCredit G D Ks := hW2 ▸ hE
  have hAb := (hcomp A hA).hb_le
  have hBb := (hcomp B hB').hb_le
  have hAp := (hcomp A hA).hb_par
  have hBp := (hcomp B hB').hb_par
  have hbsum : bdryDef G D A + bdryDef G D B ≤ 2 := by omega
  have hAB : 3 * bdryDef G D A < D ∧ 3 * bdryDef G D B < D := by
    by_contra! hbad
    have hD6 : D = 6 := by omega
    have hbpat : (bdryDef G D A = 2 ∧ bdryDef G D B = 0) ∨
        (bdryDef G D B = 2 ∧ bdryDef G D A = 0) := by omega
    apply hexception
    refine ⟨hD6, hthree, hW2, C, hC, ?_⟩
    rcases hbpat with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨A, hA, B, hB', by omega, h1, h2⟩
    · exact ⟨B, hB', A, hA, by omega, h1, h2⟩
  apply gap3_chit_erase_exception_of_caseII dispatch hD hdeg hn hm hS hG hell hnu hIH a b hab
    haD hb2 hChit Ks hnd hE hdisj hcomp hnuK (by omega) hC (by omega)
  intro K hK hne
  have hor := hpA.mem_iff.mp hK
  rcases List.mem_cons.mp hor with he | hk
  · simpa only [he] using hAB.1
  · have hor' := hpB.mem_iff.mp hk
    rcases List.mem_cons.mp hor' with he | hk'
    · simpa only [he] using hAB.2
    · change K ∈ R at hk'; rw [hR, List.mem_singleton] at hk'
      exact (hne hk').elim
theorem gap3_five_boundary_profile_of_caseII
    (dispatch : ∀ c : CaseIICtx, CaseIITopData c → c.Goal)
    {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a b : List ℕ) (hab : (a,b) ∈ shiftFam n m d S 0)
    (haD : a[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hab).1) = D)
    (hb2 : b[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hab).2) = 2)
    (hChit : ∃ h ∈ Icc 3 D, max (countGe a h + b.length - 1)
      (countGe a (h - 1) + countGe b 2 - 1) < layerW (shiftFam n m d S 0) h)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K) (hnuK : ∀ K ∈ Ks,
      matchingNum (inducedOn G K) = (K.card - 1) / 2) {X : Finset (Fin N)}
    (heX : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hW : 2 ≤ layerW (shiftFam n m d S 0) (D+1))
    (hE : D * layerW (shiftFam n m d S 0) (D+1) ≤ 2 * prefixCredit G D Ks)
    (h5 : D = 5)
    (hfail : ¬ targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard) :
    let F := shiftFam n m d S 0
    let W := layerW F (D+1)
    let J := (Icc 1 D).filter (fun h => layerW F h <
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    J.card ≤ 2 → W = 2 ∧ Ks.length = 4 ∧ J.card = 2 ∧
      (Ks.filter (fun K => decide (bdryDef G D K = 1))).length = 1 ∧
      ∀ K ∈ Ks, bdryDef G D K = 1 ∨ bdryDef G D K = 3 := by
  subst h5
  intro F W J hj
  have hb (K) (hK : K ∈ Ks) : bdryDef G 5 K = 1 ∨ bdryDef G 5 K = 3 := by
    have hl := (hcomp K hK).hb_le
    have hp := (hcomp K hK).hb_par
    omega
  let S1 := Ks.filter (fun K => decide (bdryDef G 5 K = 1))
  have hcredit (L : List (Finset (Fin N))) (hL : ∀ C ∈ L, C ∈ Ks) :
      prefixCredit G 5 L = L.length + (L.filter (fun K => decide (bdryDef G 5 K = 1))).length := by
    induction L with
    | nil => rfl
    | cons C L ih =>
      have hi := ih (fun K hK => hL K (List.mem_cons_of_mem _ hK))
      have hC := hb C (hL C (List.mem_cons_self ..))
      change (5 - bdryDef G 5 C) / 2 + prefixCredit G 5 L = _
      rcases hC with hval | hval <;>
        simp only [List.filter_cons, hval, decide_true, decide_false, Bool.false_eq_true,
          if_true, if_false, List.length_cons, Nat.reduceSub, Nat.reduceDiv, Nat.reduceEqDiff] <;> omega
  have he : prefixCredit G 5 Ks = Ks.length + S1.length := hcredit Ks (fun _ h => h)
  change 2 ≤ W at hW
  have hsmall : S1.length < W := by
    by_contra! hlen
    have htwo : 2 ≤ S1.length := hW.trans hlen
    apply hfail
    apply gap3_chit_small_sublist_of_caseII dispatch hD hdeg hn hm hS hG hell hnu hIH
      a b hab haD hb2 hChit Ks hnd hE hdisj hcomp hnuK S1 List.filter_sublist
      (List.length_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 2) htwo)) (fun _ => htwo)
    · intro C hC
      have h1 := of_decide_eq_true (List.mem_filter.mp hC).2
      change bdryDef G 5 C = 1 at h1
      omega
    · exact hlen
  have hcount := gap3_count_low_layers hD hn hm hS hG hell hIH hnd hdisj hcomp heX
    (show 1 ≤ W by omega) hfail (Ks.length - W)
  have hq : Ks.length ≤ W + J.card := by
    by_cases hle : W ≤ Ks.length
    · have hh := hcount (Or.inl (by change W + (Ks.length - W) ≤ Ks.length; omega))
      change Ks.length - W ≤ J.card at hh
      omega
    · omega
  change 5 * W ≤ 2 * prefixCredit G 5 Ks at hE
  rw [he] at hE
  exact ⟨by omega, by omega, by omega, by change S1.length = 1; omega, hb⟩
theorem gap3_single_trap_slack_close
    {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K) {X : Finset (Fin N)}
    (heX : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard) {h0 M : ℕ} :
    let Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
    let E := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
    let F := shiftFam n m d S 0
    let F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0
    1 ≤ Δ → layerW F (D+1) ≤ E → h0 ∈ Icc 1 D → h0 ≠ D →
    (∀ h ∈ Icc 1 D, h ≠ h0 → layerW F h ≤ Δ + layerW F' h) →
    layerW F h0 ≤ Δ + M → layerW F D + M ≤ Δ → targetLFam F ≤ G.edgeSet.ncard := by
  intro Δ E F F' hΔpos hbudget hh0 hne hgood hpeak hlast
  apply multi_K_sum_drop_IH_close hD hn hm hS hG hell hIH hnd hdisj (fun _ h => h) hcomp heX hΔpos
  change targetLFam F ≤ D*Δ + E + targetLFam F'
  have hper (h : ℕ) (hh : h ∈ Icc 1 D) :
      layerW F h + (if h = D then M else 0) ≤
        (Δ + layerW F' h) + (if h = h0 then M else 0) := by
    by_cases he : h = D
    · subst h
      simp only [ite_true, if_neg (Ne.symm hne), add_zero]
      exact hlast.trans (Nat.le_add_right ..)
    by_cases he0 : h = h0
    · subst h
      simp only [if_neg he, add_zero, ite_true]
      omega
    simp only [if_neg he, if_neg he0, add_zero]
    exact hgood h hh he0
  have hs := Finset.sum_le_sum hper
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,
    Nat.card_Icc,Nat.add_sub_cancel,smul_eq_mul] at hs
  have hDm : D ∈ Icc 1 D := mem_Icc.mpr ⟨by omega,le_rfl⟩
  simp only [Finset.sum_ite_eq',hDm,hh0,if_true] at hs
  have hp := sum_layerW_Icc_le_targetLFam_l3 (isValidFam_shiftFam hn hm (d+Δ) (finsetAdd S (achievableSet Ks X)) 0) D
  change (∑ h ∈ Icc 1 D, layerW F' h) ≤ targetLFam F' at hp
  have hsum := targetLFam_eq_sum_layerW_D (isValidFam_shiftFam hn hm d S 0) hell
  rw [Finset.sum_Icc_succ_top (by omega)] at hsum
  change targetLFam F = (∑ h ∈ Icc 1 D, layerW F h) + layerW F (D+1) at hsum
  omega
theorem gap3_lone_trap_close {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K) {X : Finset (Fin N)}
    (heX : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hW : 1 ≤ layerW (shiftFam n m d S 0) (D+1))
    (hE : layerW (shiftFam n m d S 0) (D+1) ≤ prefixCredit G D Ks)
    (hlen : layerW (shiftFam n m d S 0) (D+1) + 2 ≤ Ks.length)
    {h0 : ℕ} (hh : h0 ∈ Icc 1 D) (hne : h0 ≠ D) :
    let F := shiftFam n m d S 0
    let Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
    let F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0
    (∀ j ∈ Icc 1 D, j ≠ h0 → layerW F j ≤ Δ + layerW F' j) →
    Δ + layerW F' h0 < layerW F h0 → targetLFam F ≤ G.edgeSet.ncard := by
  intro F Δ F' hgood htrap
  have hw : Ks.map (fun K => (K.card - 1) / 2) = Ks.map (fun K => K.card / 2) :=
    List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega
  obtain ⟨A, hA, hmax⟩ := exists_max_mem Ks (by intro he; rw [he] at hlen; simp only [List.length_nil] at hlen; omega)
    (fun K => K.card / 2)
  let w := A.card / 2
  have hsplit : Δ = w + ((Ks.erase A).map (fun K => (K.card - 1) / 2)).sum + X.card := by
    have he := ((List.perm_cons_erase hA).map (fun K => (K.card - 1) / 2)).sum_eq
    simp only [List.map_cons, List.sum_cons] at he
    have hwA := oddDegDComp_card_eq (hcomp A hA)
    dsimp only [Δ,w]
    omega
  have hpeak : layerW F h0 ≤ Δ + w := by
    by_contra! hhigh
    have htrap' := htrap
    dsimp only [F', Δ] at htrap'
    rw [hw] at htrap'
    obtain ⟨B,hB,hlarge⟩ := component_weight_of_trapped_layer hn hm hS Ks hnd X (mem_Icc.mp hh).1
      (g := w) (by dsimp only [Δ] at hhigh; rwa [hw] at hhigh) htrap'
    have hbw : B.card / 2 ≤ w := hmax B hB
    omega
  by_contra hfail
  have hsmall := gap3_last_width_lt_erased hD hn hm hS hG hell hIH hnd hdisj hcomp heX hW hfail hA hlen
  have hΔ : 1 ≤ Δ := by dsimp only [w] at hsplit; omega
  apply hfail
  apply gap3_single_trap_slack_close (by omega) hn hm hS hG hell hIH hnd hdisj hcomp heX
    hΔ hE hh hne hgood hpeak
  change layerW (shiftFam n m d S 0) D + w ≤ Δ
  omega
theorem gap3_degree_five_no2T
    (dispatch : ∀ c : CaseIICtx, CaseIITopData c → c.Goal)
    {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (hW2 : 2 ≤ layerW (shiftFam n m d S 0) (D + 1))
    (hChit : ∃ h ∈ Finset.Icc 3 D,
      max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) <
      layerW (shiftFam n m d S 0) h)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint) (_hK2 : 2 ≤ Ks.length)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hnuK : ∀ K ∈ Ks, matchingNum (inducedOn G K) = (K.card - 1) / 2)
    (_he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (hWtop_2e : D * layerW (shiftFam n m d S 0) (D + 1) ≤
      2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (X : Finset (Fin N))
    (_hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (_h1_hit : ∃ y ∈ achievableSet Ks X, y < a_top.length ∧
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) - y < b_top.length)
    (_hWD_bd : layerW (shiftFam n m d S 0) D + X.card + 1 ≤
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (_hEr : ∀ K ∈ Ks, layerW (shiftFam n m d S 0) (D + 1) ≤
        ((Ks.erase K).map (fun K' => (D - bdryDef G D K') / 2)).sum →
      ∃ h' ∈ Finset.Icc 1 D,
        (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card) +
          layerW (shiftFam n m (d + (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card))
            (finsetAdd S (achievableSet (Ks.erase K) X)) 0) h' <
          layerW (shiftFam n m d S 0) h')
    (_h2_not_T : layerW (shiftFam n m d S 0) 2 ≤
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) 0) 2)
    {h_min : ℕ} (hhmin_I : h_min ∈ Finset.Icc 3 (D - 1))
    (hhmin_lt : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) 0) h_min <
      layerW (shiftFam n m d S 0) h_min)
    (hlo_drop : ∀ h ∈ Finset.Icc 1 (h_min - 1),
      layerW (shiftFam n m d S 0) h ≤
        ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S (achievableSet Ks X)) 0) h)
    (hWhmin_ge : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m d S 0) (D + 1) ≤ layerW (shiftFam n m d S 0) h_min)
    (h5 : D = 5) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  let F := shiftFam n m d S 0
  let Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
  let W := layerW F (D+1)
  let J := (Icc 1 D).filter (fun h => layerW F h < Δ)
  change Δ + W ≤ layerW F h_min at hWhmin_ge
  have hmin := mem_Icc.mp hhmin_I
  have hJsub : J ⊆ Icc 4 5 := by
    intro h hh
    obtain ⟨hhD, hlt⟩ := Finset.mem_filter.mp hh
    have hhi := (mem_Icc.mp hhD).2
    have hn : ¬ h ≤ h_min := fun he => by
      have hi := layerW_antitone_h F he
      omega
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hjcard : J.card ≤ 2 := (card_le_card hJsub).trans (by decide)
  by_contra hfail
  obtain ⟨hwidth,hq,hjc,_,_⟩ := gap3_five_boundary_profile_of_caseII dispatch hD hdeg hn hm hS hG hell
    hnu hIH a_top b_top hmem haD hb2 hChit Ks hnd hdisj hcomp hnuK he_X hW2 hWtop_2e h5 hfail hjcard
  have hJeq := Finset.eq_of_subset_of_card_le hJsub (show (Icc 4 5).card ≤ J.card by
    change J.card = 2 at hjc; rw [hjc]; decide)
  have hfour : 4 ∈ J := hJeq ▸ (show 4 ∈ Icc 4 5 by decide)
  have h4 : layerW F 4 < Δ := (Finset.mem_filter.mp hfour).2
  have hm3 : h_min = 3 := by
    by_contra hn3
    have hi := layerW_antitone_h F (show 4 ≤ h_min by omega)
    omega
  have hE : W ≤ prefixCredit G D Ks := by
    change D * W ≤ 2 * prefixCredit G D Ks at hWtop_2e
    rw [h5] at hWtop_2e ⊢
    omega
  apply hfail
  apply gap3_lone_trap_close hD hn hm hS hG hell hIH hnd hdisj hcomp he_X
    ((by decide : 1 ≤ 2).trans hW2) hE (by rw [hwidth, hq]) (h0 := h_min)
    (mem_Icc.mpr ⟨by omega, by omega⟩) (by omega) _ hhmin_lt
  intro j hj hjne
  by_cases hjl : j < h_min
  · exact hlo_drop j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by omega⟩)
  have hi := layerW_antitone_h F (show 4 ≤ j by omega)
  exact (hi.trans h4.le).trans (Nat.le_add_right _ _)
end Erdos561
end Mod355
section Mod356
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
theorem leaf3_d4_case_2zo {N : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = 5)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a_top b_top : List ℕ) (htop : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ htop).1) = 4)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ htop).2) = 2)
    (hca_top2 : 1 ≤ countGe a_top 2) (hW_ge_cb2 : countGe b_top 2 ≤ layerW (shiftFam n m d S 0) 5)
    (hW1 : 1 ≤ layerW (shiftFam n m d S 0) 5)
    {h_C : ℕ} (hh_C_mem : h_C ∈ Finset.Icc 3 4)
    (hChit_hC : max (countGe a_top h_C + b_top.length - 1) (countGe a_top (h_C - 1) + countGe b_top 2 - 1) <
      layerW (shiftFam n m d S 0) h_C)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G 4 K)
    (he_del : G.edgeSet.ncard = 4 * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (4 - bdryDef G 4 K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (h2W_le : 2 * layerW (shiftFam n m d S 0) 5 ≤ (Ks.map (fun K => (4 - bdryDef G 4 K) / 2)).sum)
    (X : Finset (Fin N))
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ 3)
    (he_X : 4 * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hΔ_pos : 1 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (h1_untrap : layerW (shiftFam n m d S 0) 1 ≤
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) 0) 1)
    (h2_zo : IsZOCoveredL3 (deleteVertsEdges (delIntEdgesList G Ks) X)
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) (shiftFam n m d S 0) 2)
    (hW4_le : layerW (shiftFam n m d S 0) 4 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (h4_zo : IsZOCoveredL3 (deleteVertsEdges (delIntEdgesList G Ks) X)
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) (shiftFam n m d S 0) 4)
    (hrem_branch :
      (((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
          layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
            (finsetAdd S (achievableSet Ks X)) 0) 2 <
        layerW (shiftFam n m d S 0) 2 ∧
        a_top.length + countGe b_top 2 - 1 ≤ countGe a_top 2 + b_top.length - 1) ∨
      (layerW (shiftFam n m d S 0) 2 ≤
          ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
          layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
            (finsetAdd S (achievableSet Ks X)) 0) 2 ∧
        ∃ h_min ∈ Finset.Icc 3 3,
          ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
            layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
              (finsetAdd S (achievableSet Ks X)) 0) h_min <
            layerW (shiftFam n m d S 0) h_min ∧
          (∀ h ∈ Finset.Icc 1 (h_min - 1),
            layerW (shiftFam n m d S 0) h ≤
              ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
              layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
                (finsetAdd S (achievableSet Ks X)) 0) h) ∧
          ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) + layerW (shiftFam n m d S 0) 5 ≤
            layerW (shiftFam n m d S 0) h_min)) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
  set e_const := (Ks.map (fun K => (4 - bdryDef G 4 K) / 2)).sum
  set Δ := w_tot + X.card
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set W := layerW F 5
  have he_tot : 4 * Δ + e_const + H.edgeSet.ncard ≤ G.edgeSet.ncard := by
    omega
  have htL : targetLFam F = (∑ h ∈ Finset.Icc 1 4, layerW F h) + W := by
    rw [targetLFam_eq_sum_layerW_D (isValidFam_shiftFam hn hm d S 0) hell,
      Finset.sum_Icc_succ_top (by omega)]
  by_cases h3_zo : IsZOCoveredL3 H Δ F 3
  · exact leaf3_minK_dpZ_close (D := 4) (h_min := 2) le_rfl le_rfl (by omega) hn hm hS hG hell hIH
      hnd hdisj hcomp hΔ_pos (by change W ≤ e_const; omega) he_del he_X
      (fun h hh => by have heq : h = 1 := by have := Finset.mem_Icc.mp hh; omega
                      subst heq; exact h1_untrap)
      (fun h hh => by
        have : h = 2 ∨ h = 3 ∨ h = 4 := by have := Finset.mem_Icc.mp hh; omega
        rcases this with rfl | rfl | rfl
        · exact h2_zo
        · exact h3_zo
        · exact h4_zo)
  · by_cases hW3_small : layerW F 3 ≤ Δ + W - 1
    · exact leaf3_skip_one_close (D := 4) (M := 1) (s := 3) (by omega) le_rfl (by omega) (by omega)
        hn hm hS hG hell hIH hnd hdisj hcomp hΔ_pos hHdeg he_del he_X
        (fun h hh => by have heq : h = 1 := by have := Finset.mem_Icc.mp hh; omega
                        subst heq; exact h1_untrap)
        (fun h hh => by have heq : h = 2 := by have := Finset.mem_Icc.mp hh; omega
                        subst heq; exact h2_zo)
        (fun h hh => by have := Finset.mem_Icc.mp hh; omega)
        hW4_le (by change layerW F 3 + W ≤ Δ + e_const; omega)
    · have h3_trap : Δ + layerW F' 3 < layerW F 3 := by
        by_contra h3_untrap; push Not at h3_untrap
        rcases hrem_branch with ⟨htrap2, hbrA⟩ | ⟨_, h_min, hh_min_mem, htrap_min, _, _⟩
        · have hca_le := countGe_atop_two_le_of_2inT_brA hn hm hS htop hnd hcomp htrap2 hbrA
          have hW3'_pos : 1 ≤ layerW F' 3 := by omega
          have hw_eq : (Ks.map (fun K => K.card / 2)).sum = w_tot := by
            congr 1; exact List.map_congr_left fun K hKm => by have := oddDegDComp_card_eq (hcomp K hKm); omega
          have hS'_le : ∀ z ∈ finsetAdd S (achievableSet Ks X), z ≤ d + Δ := fun z hz => by
            rw [finsetAdd, Finset.mem_biUnion] at hz; obtain ⟨x', hx', hz'⟩ := hz
            rw [Finset.mem_image] at hz'; obtain ⟨y', hy', rfl⟩ := hz'
            have := hS x' hx'; have := achievableSet_le_delta hnd hy'; dsimp only [Δ]; omega
          obtain ⟨x', hx'S', u', v', hu', hv', huv', hAn', hBm', hEq'⟩ :=
            layerW_shiftFam_achieved_UV hn hm hS'_le (by omega : 1 ≤ 3) hW3'_pos
          have hx'_le : x' ≤ d + Δ := hS'_le x' hx'S'
          have hArr' : ArrowsFam H F' := by
            have h1 := arrowsFam_shiftFam_of_oddDegD_extract hn hm hS hG Ks hnd hdisj X
            simpa only [hw_eq, Δ, F', H] using h1
          have hcases : (u' = 1 ∧ v' = 3) ∨ (u' = 3 ∧ v' = 1) ∨ (u' = 2 ∧ v' = 2) := by omega
          rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · set a' := n.drop x'; set b' := m.drop ((d + Δ) - x')
            have hca' : countGe a' 1 = countGe n 1 - x' := ns_countGe_drop_antitone hn.2.2 x' 1
            have hcb' : countGe b' 3 = countGe m 3 - ((d + Δ) - x') := ns_countGe_drop_antitone hm.2.2 _ 3
            have hmem' : (a', b') ∈ F' := by
              rw [mem_shiftFam_iff]
              refine ⟨⟨List.ne_nil_of_length_pos (by have : countGe a' 1 ≤ a'.length := List.length_filter_le ..; dsimp only; omega),
                List.ne_nil_of_length_pos (by have : countGe b' 3 ≤ b'.length := List.length_filter_le ..; dsimp only; omega)⟩,
                x', hx'S', 0, le_rfl,
                (dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))).symm,
                by rw [Nat.sub_zero]; exact (dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))).symm⟩
            have hca'_pos : 1 ≤ countGe a' 1 := by omega
            have hcb'_pos : 1 ≤ countGe b' 3 := by omega
            have htau := tauAB_ge_of_arrows (hArr' (a', b') hmem') (u := 1) (v := 3) le_rfl (by omega) hca'_pos hcb'_pos
            change countGe a' 1 + countGe b' 3 - 1 ≤ tauAB H 0 2 at htau
            have hEq3' : layerW F' 3 = countGe a' 1 + countGe b' 3 - 1 := by
              change layerW F' 3 = countGe n 1 + countGe m 3 - (d + Δ + 1) at hEq'; omega
            exact h3_zo ⟨0, 2, rfl, Or.inl rfl, by omega⟩
          · set a' := n.drop x'; set b' := m.drop ((d + Δ) - x')
            have hca' : countGe a' 3 = countGe n 3 - x' := ns_countGe_drop_antitone hn.2.2 x' 3
            have hcb' : countGe b' 1 = countGe m 1 - ((d + Δ) - x') := ns_countGe_drop_antitone hm.2.2 _ 1
            have hmem' : (a', b') ∈ F' := by
              rw [mem_shiftFam_iff]
              refine ⟨⟨List.ne_nil_of_length_pos (by have : countGe a' 3 ≤ a'.length := List.length_filter_le ..; dsimp only; omega),
                List.ne_nil_of_length_pos (by have : countGe b' 1 ≤ b'.length := List.length_filter_le ..; dsimp only; omega)⟩,
                x', hx'S', 0, le_rfl,
                (dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))).symm,
                by rw [Nat.sub_zero]; exact (dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))).symm⟩
            have hca'_pos : 1 ≤ countGe a' 3 := by omega
            have hcb'_pos : 1 ≤ countGe b' 1 := by omega
            have htau := tauAB_ge_of_arrows (hArr' (a', b') hmem') (u := 3) (v := 1) (by omega) le_rfl hca'_pos hcb'_pos
            change countGe a' 3 + countGe b' 1 - 1 ≤ tauAB H 2 0 at htau
            have hEq3' : layerW F' 3 = countGe a' 3 + countGe b' 1 - 1 := by
              change layerW F' 3 = countGe n 3 + countGe m 1 - (d + Δ + 1) at hEq'; omega
            exact h3_zo ⟨2, 0, rfl, Or.inr (Or.inl rfl), by omega⟩
          · have htop_copy := htop
            rw [mem_shiftFam_iff] at htop_copy
            obtain ⟨_, x_top, hx_top_S, k_top, hk0, ha_eq, hb_eq⟩ := htop_copy
            have hk_top : k_top = 0 := Nat.le_zero.mp hk0; subst hk_top; dsimp only at ha_eq hb_eq
            have ha_top_eq : a_top = n.drop x_top := by
              rw [ha_eq]; exact dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))
            have hb_top_eq : b_top = m.drop (d - x_top) := by
              rw [hb_eq, Nat.sub_zero]; exact dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))
            have hx_top_le : x_top ≤ d := hS x_top hx_top_S
            have hca_t : countGe a_top 2 = countGe n 2 - x_top := by
              rw [ha_top_eq]; exact ns_countGe_drop_antitone hn.2.2 x_top 2
            have hcb_t : countGe b_top 2 = countGe m 2 - (d - x_top) := by
              rw [hb_top_eq]; exact ns_countGe_drop_antitone hm.2.2 (d - x_top) 2
            change layerW F' 3 = _ at hEq'; omega
        · have : h_min = 3 := by have := Finset.mem_Icc.mp hh_min_mem; omega
          subst this; omega
      obtain ⟨x, u₃, v₃, K_star, Ks₁, hxS, hu₃, hv₃, huv₃, hK, hKs₁,
        hmem, hW3_eq, hxu_ge, hxu_le, hyv_ge, hyv_le, hst⟩ :=
        leaf3_minK_trapped_witness (D := 4) (h := 3) le_rfl (by omega) (by omega) hn hm hS hnd hcomp h3_trap
      set W₁ := ∑ K ∈ Ks₁, K.card / 2
      set W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
      set a := n.drop x; set b := m.drop (d - x)
      have hval := isValidFam_shiftFam hn hm d S 0 (a, b) hmem
      dsimp only at hval
      have hw_eq : (Ks.map (fun K => K.card / 2)).sum = w_tot := by
        congr 1; exact List.map_congr_left fun K hKm => by have := oddDegDComp_card_eq (hcomp K hKm); omega
      have hΔ_eq : Δ = W₁ + W₂ + X.card + K_star.card / 2 := by
        have hsum_all : ∑ K ∈ Ks.toFinset, K.card / 2 = w_tot := by rw [List.sum_toFinset _ hnd, hw_eq]
        have herase : K_star.card / 2 + ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 = w_tot := by
          rw [← hsum_all]; exact Finset.add_sum_erase Ks.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hK)
        have hpart : W₂ + W₁ = ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 := Finset.sum_sdiff hKs₁
        dsimp only [Δ]; omega
      have hcases : (u₃ = 2 ∧ v₃ = 2) ∨ (u₃ = 1 ∧ v₃ = 3) ∨ (u₃ = 3 ∧ v₃ = 1) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hca_eq : countGe (a.drop W₁) 2 = countGe a 2 - W₁ := ns_countGe_drop_antitone hval.1.2.2 W₁ 2
        have hcb_eq : countGe (b.drop (W₂ + X.card)) 2 = countGe b 2 - (W₂ + X.card) :=
          ns_countGe_drop_antitone hval.2.2.2 (W₂ + X.card) 2
        have hW3_eq' : layerW F 3 = W₁ + W₂ + X.card + countGe (a.drop W₁) 2 + countGe (b.drop (W₂ + X.card)) 2 - 1 := hW3_eq
        have hbd := btop2_v2_trapped_le_add_W (D := 4) (h := 3) (by omega) hn hm hS htop haD hb2
          hnd hcomp h3_trap hmem (by change 1 ≤ countGe a 2; omega) (by omega)
          (by change countGe a 2 ≤ Δ; omega) (by change layerW F 3 = countGe a 2 + countGe b 2 - 1; omega)
        change layerW F 3 ≤ Δ + W - 1 at hbd; omega
      ·
        have hW3_eq' : layerW F 3 = W₁ + W₂ + X.card + countGe (a.drop W₁) 1 + countGe (b.drop (W₂ + X.card)) 3 - 1 := hW3_eq
        have hca1 : countGe (a.drop W₁) 1 = (a.drop W₁).length := by
          have ha'_v : IsValidSeq (a.drop W₁) := isValidSeq_drop hval.1 W₁ (by
            have : countGe (a.drop W₁) 1 ≤ (a.drop W₁).length := List.length_filter_le ..
            have : (a.drop W₁).length = a.length - W₁ := List.length_drop ..; omega)
          exact ns_countGe_one_eq_length ha'_v
        have hs_pos : 1 ≤ (a.drop W₁).length := by omega
        have ht_pos : 1 ≤ (b.drop (W₂ + X.card)).length := by
          have : countGe (b.drop (W₂ + X.card)) 3 ≤ (b.drop (W₂ + X.card)).length := List.length_filter_le ..; omega
        have hst_len : K_star.card / 2 + 2 ≤ (a.drop W₁).length + (b.drop (W₂ + X.card)).length := by
          have : countGe (b.drop (W₂ + X.card)) 3 ≤ (b.drop (W₂ + X.card)).length := List.length_filter_le ..; omega
        have hfitA : excessSum (a.drop W₁) + 2 * (a.drop W₁).length ≤ K_star.card := by
          by_contra hnf; push Not at hnf
          exact h3_zo (leaf3_minK_zo_of_nonfit_or_evenTrig (D := 4) (h := 3) le_rfl (by omega)
            (isValidFam_shiftFam hn hm d S 0) hG hnd hcomp hmem le_rfl (by omega) rfl hK hKs₁
            hW3_eq (by change 1 ≤ countGe (a.drop W₁) 1; omega) hxu_le
            (by change 1 ≤ countGe (b.drop (W₂ + X.card)) 3; omega)
            (by change countGe (b.drop (W₂ + X.card)) 3 ≤ K_star.card / 2; omega)
            (Or.inl ⟨rfl, by change K_star.card < excessSum (a.drop W₁) + 2 * (a.drop W₁).length; omega⟩))
        by_cases hfitB : excessSum (b.drop (W₂ + X.card)) + 2 * (b.drop (W₂ + X.card)).length ≤ K_star.card
        · rcases hrem_branch with ⟨_, hbrA⟩ | ⟨_, _, _, _, _, _⟩
          · obtain ⟨Z, z, _, _, he_peel, _, _⟩ := peel_deg_gt_1_layers (by omega : 2 ≤ 4) H hHdeg
            exact leaf3_bothFit_close_of_not_pure_u1 le_rfl hn hm hS hG hell htop hca_top2
              hh_C_mem hChit_hC hnd hcomp he_del he_X (by change W ≤ e_const; omega) hK hKs₁ hmem hs_pos ht_pos
              hfitA hfitB hst_len Z (by change Z.card + (deleteVertsEdges H Z).edgeSet.ncard ≤ H.edgeSet.ncard; omega) (Or.inl hbrA)
          · let w : FitBdryL3 := {
              N := N, D := 4, hD := le_rfl, G := G, Ks := Ks, hcomp := hcomp,
              X := X, K_star := K_star, hK := hK, Ks₁ := Ks₁, hKs₁ := hKs₁,
              a := a, b := b, ha := hval.1, hb := hval.2, hArr := hG (a, b) hmem
            }
            have hmc := fitBdryL3_maxcut_bound w (by change 3 ≤ 4; omega) hs_pos
              (by change (a.drop W₁).length ≤ K_star.card / 2; omega)
              (h := 3) (by omega) (by change 4 < 2 * 3; omega)
              (fun v hv => le_of_eq ((hcomp K_star hK).hdeg_G v hv))
            have hb_le : bdryDef G 4 K_star ≤ 2 := (hcomp K_star hK).hb_le
            have hW3_mc : layerW F 3 ≤ Δ + tauAB H 0 2 + 1 := by
              have hmc' : countGe (b.drop (W₂ + X.card)) 3 ≤ (K_star.card / 2 + 1 - (a.drop W₁).length) +
                bdryDef G 4 K_star / 2 + tauAB H 0 2 := hmc
              omega
            exact leaf3_dpZ_extra_close (D := 4) (h_min := 2) le_rfl le_rfl (by omega) hn hm hS hG hell hIH
              hnd hdisj hcomp hΔ_pos he_del he_X
              (fun h hh => by have heq : h = 1 := by have := Finset.mem_Icc.mp hh; omega
                              subst heq; exact h1_untrap)
              (fun h => if h = 3 then 1 else 0)
              (by
                have hsum1 : ∑ h ∈ Finset.Icc 2 4, (if h = 3 then 1 else 0) = 1 := by decide
                change W + _ ≤ e_const; rw [hsum1]; omega)
              (fun h hh => by
                have : h = 2 ∨ h = 3 ∨ h = 4 := by have := Finset.mem_Icc.mp hh; omega
                rcases this with rfl | rfl | rfl
                · rcases h2_zo with ⟨α, β, h1, h2, h3⟩; exact ⟨α, β, h1, h2, by simp; omega⟩
                · exact ⟨0, 2, rfl, Or.inl rfl, by simp; exact hW3_mc⟩
                · rcases h4_zo with ⟨α, β, h1, h2, h3⟩; exact ⟨α, β, h1, h2, by simp; omega⟩)
        · push Not at hfitB
          let w : FitBdryL3 := {
            N := N, D := 4, hD := le_rfl, G := G, Ks := Ks, hcomp := hcomp,
            X := X, K_star := K_star, hK := hK, Ks₁ := Ks₁, hKs₁ := hKs₁,
            a := a, b := b, ha := hval.1, hb := hval.2, hArr := hG (a, b) hmem
          }
          have hW1_bd : layerW F 1 + w.w_star ≤ Δ + w.a'.length + w.b'.length - 1 := by
            have ⟨u₁, v₁, hu₁, hv₁, huv₁, hle₁, _⟩ :=
              layerW_shiftFam_uv_on_witness (X := X) hn hm hS htop hnd hcomp hK hKs₁ hmem hs_pos le_rfl
            have : u₁ = 1 := by omega
            have : v₁ = 1 := by omega
            subst_vars
            have hb'_v : IsValidSeq w.b' := isValidSeq_drop hval.2 (W₂ + X.card) (by
              have : (b.drop (W₂ + X.card)).length = b.length - (W₂ + X.card) := List.length_drop ..; omega)
            have hcb1 : countGe w.b' 1 = w.b'.length := ns_countGe_one_eq_length hb'_v
            have hle₁' : layerW F 1 + w.w_star + 1 ≤ Δ + countGe w.a' 1 + countGe w.b' 1 := hle₁
            have hca1' : countGe w.a' 1 = w.a'.length := hca1
            omega
          rw [htL]
          exact fitBdryL3_master_oneFit_close w F Δ W e_const le_rfl (by omega) he_tot hHdeg
            hs_pos hfitA (by change K_star.card < 2 * (b.drop (W₂ + X.card)).length + excessSum (b.drop (W₂ + X.card)); omega)
            hW1_bd {3} (Finset.singleton_subset_iff.mpr (Finset.mem_Icc.mpr ⟨by omega, by change 3 ≤ 4; omega⟩))
            (fun h hh => by
              have heq : h = 3 := Finset.mem_singleton.mp hh; subst heq
              change layerW F 3 ≤ Δ + (countGe (b.drop (W₂ + X.card)) 3 - (K_star.card / 2 + 1 - (a.drop W₁).length))
              omega)
            (fun h hh => by
              have : h = 2 ∨ h = 4 := by
                simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton] at hh
                change (2 ≤ h ∧ h ≤ 4) ∧ h ≠ 3 at hh; omega
              rcases this with rfl | rfl
              · exact h2_zo
              · exact h4_zo)
      ·
        have hW3_eq' : layerW F 3 = W₁ + W₂ + X.card + countGe (a.drop W₁) 3 + countGe (b.drop (W₂ + X.card)) 1 - 1 := hW3_eq
        have hca_R : countGe (a.drop (W₁ + X.card)) 3 = countGe (a.drop W₁) 3 - X.card := by
          rw [ns_countGe_drop_antitone hval.1.2.2, ns_countGe_drop_antitone hval.1.2.2, Nat.sub_sub]
        have hcb_R : countGe (b.drop W₂) 1 = (b.drop W₂).length := by
          have hb'_v : IsValidSeq (b.drop W₂) := isValidSeq_drop hval.2 W₂ (by
            have : countGe (b.drop (W₂ + X.card)) 1 ≤ (b.drop (W₂ + X.card)).length := List.length_filter_le ..
            have : (b.drop (W₂ + X.card)).length = b.length - (W₂ + X.card) := List.length_drop ..
            omega)
          exact ns_countGe_one_eq_length hb'_v
        have hcb_R_eq : (b.drop W₂).length = countGe (b.drop (W₂ + X.card)) 1 + X.card := by
          have h1 := ns_countGe_drop_antitone hval.2.2.2 (W₂ + X.card) 1
          have h2 := ns_countGe_drop_antitone hval.2.2.2 W₂ 1
          omega
        have hs_pos_R : 1 ≤ (a.drop (W₁ + X.card)).length := by
          have : countGe (a.drop (W₁ + X.card)) 3 ≤ (a.drop (W₁ + X.card)).length := List.length_filter_le ..; omega
        have ht_pos_R : 1 ≤ (b.drop W₂).length := by omega
        have hst_R : K_star.card / 2 + 2 ≤ (a.drop (W₁ + X.card)).length + (b.drop W₂).length := by
          have : countGe (a.drop (W₁ + X.card)) 3 ≤ (a.drop (W₁ + X.card)).length := List.length_filter_le ..; omega
        set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
        have hKs₂_sub : Ks₂ ⊆ Ks.toFinset.erase K_star := Finset.sdiff_subset
        have hsdiff_eq : (Ks.toFinset.erase K_star) \ Ks₂ = Ks₁ := Finset.sdiff_sdiff_eq_self hKs₁
        have hfitB_R : excessSum (b.drop W₂) + 2 * (b.drop W₂).length ≤ K_star.card := by
          by_contra hnf; push Not at hnf
          have hFsw_val : IsValidFam (F.image Prod.swap) := fun p hp => by
            rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
            exact ⟨(isValidFam_shiftFam hn hm d S 0 q hq).2, (isValidFam_shiftFam hn hm d S 0 q hq).1⟩
          have hGsw : ArrowsFam G (F.image Prod.swap) := fun p hp => by
            rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩; exact arrows_swap (hG q hq)
          have hzo' := leaf3_minK_zo_of_nonfit_or_evenTrig (D := 4) (h := 3) (X_min := X) (u := 1) (v := 3)
            le_rfl (by omega) hFsw_val hGsw hnd hcomp (Finset.mem_image.mpr ⟨(a, b), hmem, rfl⟩)
            le_rfl (by omega) rfl hK hKs₂_sub
            (by rw [layerW_image_swap, hsdiff_eq]; change layerW F 3 = W₂ + W₁ + X.card + countGe (b.drop W₂) 1 + countGe (a.drop (W₁ + X.card)) 3 - 1; omega)
            (by change 1 ≤ countGe (b.drop W₂) 1; omega) (by change countGe (b.drop W₂) 1 ≤ K_star.card / 2; omega)
            (by rw [hsdiff_eq]; change 1 ≤ countGe (a.drop (W₁ + X.card)) 3; omega)
            (by rw [hsdiff_eq]; change countGe (a.drop (W₁ + X.card)) 3 ≤ K_star.card / 2; omega)
            (Or.inl ⟨rfl, by change K_star.card < excessSum (b.drop W₂) + 2 * (b.drop W₂).length; omega⟩)
          rcases hzo' with ⟨α, β, h1, h2, h3⟩
          rw [layerW_image_swap] at h3
          exact h3_zo ⟨α, β, h1, h2, h3⟩
        by_cases hfitA_R : excessSum (a.drop (W₁ + X.card)) + 2 * (a.drop (W₁ + X.card)).length ≤ K_star.card
        · have hhC_ne3 : h_C ≠ 3 := by
            intro hEq3; subst hEq3
            have hca_p : 1 ≤ countGe a 3 := by have := ns_countGe_drop_antitone hval.1.2.2 W₁ 3; omega
            have hcb_p : 1 ≤ countGe b 1 := by have := ns_countGe_drop_antitone hval.2.2.2 (W₂ + X.card) 1; omega
            have hEq3' : layerW F 3 = countGe a 3 + countGe b 1 - 1 := by
              have h1 := ns_countGe_drop_antitone hval.1.2.2 W₁ 3
              have h2 := ns_countGe_drop_antitone hval.2.2.2 (W₂ + X.card) 1; omega
            have hv3_ge := chit_witness_v_ge3 hn hm hS htop le_rfl hChit_hC hmem le_rfl rfl hca_p hcb_p hEq3'
            omega
          obtain ⟨Z, z, _, _, he_peel, _, _⟩ := peel_deg_gt_1_layers (by omega : 2 ≤ 4) H hHdeg
          exact leaf3_bothFit_red_close_of_not_pure_u1 le_rfl hn hm hS hG hell htop hca_top2
            hh_C_mem hChit_hC hnd hcomp he_del he_X (by change W ≤ e_const; omega) hK hKs₁ hmem hs_pos_R ht_pos_R
            hfitA_R hfitB_R hst_R Z (by change Z.card + (deleteVertsEdges H Z).edgeSet.ncard ≤ H.edgeSet.ncard; omega)
            (Or.inr ⟨3, by decide, 3, 1, by omega, le_rfl, rfl, Or.inl (Ne.symm hhC_ne3),
              by change layerW F 3 + K_star.card / 2 + 1 ≤ Δ + countGe (a.drop (W₁ + X.card)) 3 + countGe (b.drop W₂) 1; omega⟩)
        · push Not at hfitA_R
          have hW1_bd : layerW F 1 + K_star.card / 2 ≤ Δ + (b.drop W₂).length + (a.drop (W₁ + X.card)).length - 1 := by
            by_cases hW1_0 : layerW F 1 = 0
            · omega
            · obtain ⟨x₁, hx₁S, u₁, v₁, hu₁, hv₁, huv₁, hAn, hBm, hEq⟩ :=
                layerW_shiftFam_achieved_UV hn hm hS le_rfl (Nat.pos_of_ne_zero hW1_0)
              have : u₁ = 1 := by omega
              have : v₁ = 1 := by omega
              subst_vars
              have hx₁_le : x₁ ≤ d := hS x₁ hx₁S
              set a₁ := n.drop x₁; set b₁ := m.drop (d - x₁)
              have hca₁ : countGe a₁ 1 = countGe n 1 - x₁ := ns_countGe_drop_antitone hn.2.2 x₁ 1
              have hcb₁ : countGe b₁ 1 = countGe m 1 - (d - x₁) := ns_countGe_drop_antitone hm.2.2 (d - x₁) 1
              have hmem₁ : (a₁, b₁) ∈ F := by
                rw [mem_shiftFam_iff]
                refine ⟨⟨List.ne_nil_of_length_pos (by have : countGe a₁ 1 ≤ a₁.length := List.length_filter_le ..; dsimp only; omega),
                  List.ne_nil_of_length_pos (by have : countGe b₁ 1 ≤ b₁.length := List.length_filter_le ..; dsimp only; omega)⟩,
                  x₁, hx₁S, 0, le_rfl,
                  (dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))).symm,
                  by rw [Nat.sub_zero]; exact (dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))).symm⟩
              have htr := shiftFam_uv_le_of_mem hn hm hS hmem hmem₁ (u := 1) (v := 1) (by omega) (by omega)
              have hca_l : countGe a 1 = a.length := ns_countGe_one_eq_length hval.1
              have hcb_l : countGe b 1 = b.length := ns_countGe_one_eq_length hval.2
              have hda : (a.drop (W₁ + X.card)).length = a.length - (W₁ + X.card) := List.length_drop ..
              have hdb : (b.drop W₂).length = b.length - W₂ := List.length_drop ..
              change layerW F 1 = _ at hEq; omega
          rw [htL]
          exact fitBdryL3_master_oneFit_red_close le_rfl Ks hcomp X K_star hK Ks₁ hKs₁
            a b hval.1 hval.2 (hG (a, b) hmem) F Δ W e_const (by omega) he_tot hHdeg
            ht_pos_R hfitB_R (by change K_star.card < 2 * (a.drop (W₁ + X.card)).length + excessSum (a.drop (W₁ + X.card)); omega)
            hW1_bd {3} (by decide)
            (fun h hh => by
              have : h = 3 := Finset.mem_singleton.mp hh; subst this
              change layerW F 3 ≤ Δ + (countGe (a.drop (W₁ + X.card)) 3 - (K_star.card / 2 + 1 - (b.drop W₂).length))
              omega)
            (fun h hh => by
              have : h = 2 ∨ h = 4 := by
                simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton] at hh; omega
              rcases this with rfl | rfl
              · exact h2_zo
              · exact h4_zo)
private lemma leaf3_d4_h3_universal {N : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (a_top b_top : List ℕ) (htop : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ htop).1) = 4)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ htop).2) = 2)
    (hW_ge_cb2 : countGe b_top 2 ≤ layerW (shiftFam n m d S 0) 5)
    (hW1 : 1 ≤ layerW (shiftFam n m d S 0) 5)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G 4 K) (X : Finset (Fin N))
    (hca_top_le : countGe a_top 2 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) :
    layerW (shiftFam n m d S 0) 3 ≤
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      tauAB (deleteVertsEdges (delIntEdgesList G Ks) X) 0 2 +
      layerW (shiftFam n m d S 0) 5 := by
  set F := shiftFam n m d S 0
  set w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
  set Δ := w_tot + X.card
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set W := layerW F 5
  by_cases hW3_small : layerW F 3 ≤ Δ + W
  · omega
  · have hw_eq : (Ks.map (fun K => K.card / 2)).sum = w_tot := by
      congr 1; exact List.map_congr_left fun K hKm => by have := oddDegDComp_card_eq (hcomp K hKm); omega
    by_cases h3_trap : Δ + layerW F' 3 < layerW F 3
    · obtain ⟨x, u₃, v₃, K_star, Ks₁, hxS, hu₃, hv₃, huv₃, hK, hKs₁,
        hmem, hW3_eq, hxu_ge, hxu_le, hyv_ge, hyv_le, hst⟩ :=
        leaf3_minK_trapped_witness (D := 4) (h := 3) le_rfl (by omega) (by omega) hn hm hS hnd hcomp h3_trap
      set W₁ := ∑ K ∈ Ks₁, K.card / 2
      set W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
      set a := n.drop x; set b := m.drop (d - x)
      have hval := isValidFam_shiftFam hn hm d S 0 (a, b) hmem; dsimp only at hval
      have hΔ_eq : Δ = W₁ + W₂ + X.card + K_star.card / 2 := by
        have hsum_all : ∑ K ∈ Ks.toFinset, K.card / 2 = w_tot := by rw [List.sum_toFinset _ hnd, hw_eq]
        have herase : K_star.card / 2 + ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 = w_tot := by
          rw [← hsum_all]; exact Finset.add_sum_erase Ks.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hK)
        have hpart : W₂ + W₁ = ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 := Finset.sum_sdiff hKs₁
        dsimp only [Δ]; omega
      have hcases : (u₃ = 2 ∧ v₃ = 2) ∨ (u₃ = 1 ∧ v₃ = 3) ∨ (u₃ = 3 ∧ v₃ = 1) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hca_eq : countGe (a.drop W₁) 2 = countGe a 2 - W₁ := ns_countGe_drop_antitone hval.1.2.2 W₁ 2
        have hcb_eq : countGe (b.drop (W₂ + X.card)) 2 = countGe b 2 - (W₂ + X.card) :=
          ns_countGe_drop_antitone hval.2.2.2 (W₂ + X.card) 2
        have hW3_eq' : layerW F 3 = W₁ + W₂ + X.card + countGe (a.drop W₁) 2 + countGe (b.drop (W₂ + X.card)) 2 - 1 := hW3_eq
        have hbd := btop2_v2_trapped_le_add_W (D := 4) (h := 3) (by omega) hn hm hS htop haD hb2
          hnd hcomp h3_trap hmem (by change 1 ≤ countGe a 2; omega) (by omega)
          (by change countGe a 2 ≤ Δ; omega) (by change layerW F 3 = countGe a 2 + countGe b 2 - 1; omega)
        change layerW F 3 ≤ Δ + W - 1 at hbd; omega
      ·
        have hW3_eq' : layerW F 3 = W₁ + W₂ + X.card + countGe (a.drop W₁) 1 + countGe (b.drop (W₂ + X.card)) 3 - 1 := hW3_eq
        have hca1 : countGe (a.drop W₁) 1 = (a.drop W₁).length := by
          have ha'_v : IsValidSeq (a.drop W₁) := isValidSeq_drop hval.1 W₁ (by
            have : countGe (a.drop W₁) 1 ≤ (a.drop W₁).length := List.length_filter_le ..
            have : (a.drop W₁).length = a.length - W₁ := List.length_drop ..; omega)
          exact ns_countGe_one_eq_length ha'_v
        have hs_pos : 1 ≤ (a.drop W₁).length := by omega
        let w : FitBdryL3 := {
          N := N, D := 4, hD := le_rfl, G := G, Ks := Ks, hcomp := hcomp,
          X := X, K_star := K_star, hK := hK, Ks₁ := Ks₁, hKs₁ := hKs₁,
          a := a, b := b, ha := hval.1, hb := hval.2, hArr := hG (a, b) hmem
        }
        have hmc := fitBdryL3_maxcut_bound w (by change 3 ≤ 4; omega) hs_pos
          (by change (a.drop W₁).length ≤ K_star.card / 2; omega)
          (h := 3) (by omega) (by change 4 < 2 * 3; omega)
          (fun v hv => le_of_eq ((hcomp K_star hK).hdeg_G v hv))
        have hb_le : bdryDef G 4 K_star ≤ 2 := (hcomp K_star hK).hb_le
        have hmc' : countGe (b.drop (W₂ + X.card)) 3 ≤ (K_star.card / 2 + 1 - (a.drop W₁).length) +
          bdryDef G 4 K_star / 2 + tauAB H 0 2 := hmc
        omega
      ·
        have hW3_eq' : layerW F 3 = W₁ + W₂ + X.card + countGe (a.drop W₁) 3 + countGe (b.drop (W₂ + X.card)) 1 - 1 := hW3_eq
        have hca_R : countGe (a.drop (W₁ + X.card)) 3 = countGe (a.drop W₁) 3 - X.card := by
          rw [ns_countGe_drop_antitone hval.1.2.2, ns_countGe_drop_antitone hval.1.2.2, Nat.sub_sub]
        have hcb_R : countGe (b.drop W₂) 1 = (b.drop W₂).length := by
          have hb'_v : IsValidSeq (b.drop W₂) := isValidSeq_drop hval.2 W₂ (by
            have : countGe (b.drop (W₂ + X.card)) 1 ≤ (b.drop (W₂ + X.card)).length := List.length_filter_le ..
            have : (b.drop (W₂ + X.card)).length = b.length - (W₂ + X.card) := List.length_drop ..
            omega)
          exact ns_countGe_one_eq_length hb'_v
        have hcb_R_eq : (b.drop W₂).length = countGe (b.drop (W₂ + X.card)) 1 + X.card := by
          have h1 := ns_countGe_drop_antitone hval.2.2.2 (W₂ + X.card) 1
          have h2 := ns_countGe_drop_antitone hval.2.2.2 W₂ 1
          omega
        set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
        have hKs₂_sub : Ks₂ ⊆ Ks.toFinset.erase K_star := Finset.sdiff_subset
        have hsdiff_eq : (Ks.toFinset.erase K_star) \ Ks₂ = Ks₁ := Finset.sdiff_sdiff_eq_self hKs₁
        let w_sw : FitBdryL3 := {
          N := N, D := 4, hD := le_rfl, G := G, Ks := Ks, hcomp := hcomp,
          X := X, K_star := K_star, hK := hK, Ks₁ := Ks₂, hKs₁ := hKs₂_sub,
          a := b, b := a, ha := hval.2, hb := hval.1, hArr := arrows_swap (hG (a, b) hmem)
        }
        have hmc := fitBdryL3_maxcut_bound w_sw (by change 3 ≤ 4; omega)
          (by change 1 ≤ (b.drop W₂).length; omega)
          (by change (b.drop W₂).length ≤ K_star.card / 2; omega)
          (h := 3) (by omega) (by change 4 < 2 * 3; omega)
          (fun v hv => le_of_eq ((hcomp K_star hK).hdeg_G v hv))
        have hb_le : bdryDef G 4 K_star ≤ 2 := (hcomp K_star hK).hb_le
        have hmc' : countGe (a.drop (W₁ + X.card)) 3 ≤ (K_star.card / 2 + 1 - (b.drop W₂).length) +
          bdryDef G 4 K_star / 2 + tauAB H 0 2 := by
          have h1 : w_sw.b' = a.drop (W₁ + X.card) := by
            change a.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₂, K.card / 2) + X.card) = _; rw [hsdiff_eq]
          rw [h1] at hmc; exact hmc
        omega
    · push Not at h3_trap
      have hS'_le : ∀ z ∈ finsetAdd S (achievableSet Ks X), z ≤ d + Δ := fun z hz => by
        rw [finsetAdd, Finset.mem_biUnion] at hz; obtain ⟨x', hx', hz'⟩ := hz
        rw [Finset.mem_image] at hz'; obtain ⟨y', hy', rfl⟩ := hz'
        have := hS x' hx'; have := achievableSet_le_delta hnd hy'; dsimp only [Δ]; omega
      have hArr' : ArrowsFam H F' := by
        have h1 := arrowsFam_shiftFam_of_oddDegD_extract hn hm hS hG Ks hnd hdisj X
        simpa only [hw_eq, Δ, F', H] using h1
      obtain ⟨x', hx'S', u', v', hu', hv', huv', hAn', hBm', hEq'⟩ :=
        layerW_shiftFam_achieved_UV (k := 0) hn hm hS'_le (by omega : 1 ≤ 3) (by change 1 ≤ layerW F' 3; omega)
      have hx'_le : x' ≤ d + Δ := hS'_le x' hx'S'
      have hcases : (u' = 1 ∧ v' = 3) ∨ (u' = 3 ∧ v' = 1) ∨ (u' = 2 ∧ v' = 2) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · set a' := n.drop x'; set b' := m.drop ((d + Δ) - x')
        have hca' : countGe a' 1 = countGe n 1 - x' := ns_countGe_drop_antitone hn.2.2 x' 1
        have hcb' : countGe b' 3 = countGe m 3 - ((d + Δ) - x') := ns_countGe_drop_antitone hm.2.2 _ 3
        have hmem' : (a', b') ∈ F' := by
          rw [mem_shiftFam_iff]
          refine ⟨⟨List.ne_nil_of_length_pos (by have : countGe a' 1 ≤ a'.length := List.length_filter_le ..; dsimp only; omega),
            List.ne_nil_of_length_pos (by have : countGe b' 3 ≤ b'.length := List.length_filter_le ..; dsimp only; omega)⟩,
            x', hx'S', 0, le_rfl,
            (dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))).symm,
            by rw [Nat.sub_zero]; exact (dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))).symm⟩
        have hca'_pos : 1 ≤ countGe a' 1 := by omega
        have hcb'_pos : 1 ≤ countGe b' 3 := by omega
        have htau := tauAB_ge_of_arrows (hArr' (a', b') hmem') (u := 1) (v := 3) le_rfl (by omega) hca'_pos hcb'_pos
        change countGe a' 1 + countGe b' 3 - 1 ≤ tauAB H 0 2 at htau
        change layerW F' 3 = countGe n 1 + countGe m 3 - (d + Δ + 1) at hEq'; omega
      · set a' := n.drop x'; set b' := m.drop ((d + Δ) - x')
        have hca' : countGe a' 3 = countGe n 3 - x' := ns_countGe_drop_antitone hn.2.2 x' 3
        have hcb' : countGe b' 1 = countGe m 1 - ((d + Δ) - x') := ns_countGe_drop_antitone hm.2.2 _ 1
        have hmem' : (a', b') ∈ F' := by
          rw [mem_shiftFam_iff]
          refine ⟨⟨List.ne_nil_of_length_pos (by have : countGe a' 3 ≤ a'.length := List.length_filter_le ..; dsimp only; omega),
            List.ne_nil_of_length_pos (by have : countGe b' 1 ≤ b'.length := List.length_filter_le ..; dsimp only; omega)⟩,
            x', hx'S', 0, le_rfl,
            (dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))).symm,
            by rw [Nat.sub_zero]; exact (dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))).symm⟩
        have hca'_pos : 1 ≤ countGe a' 3 := by omega
        have hcb'_pos : 1 ≤ countGe b' 1 := by omega
        have htau := tauAB_ge_of_arrows (hArr' (a', b') hmem') (u := 3) (v := 1) (by omega) le_rfl hca'_pos hcb'_pos
        change countGe a' 3 + countGe b' 1 - 1 ≤ tauAB H 2 0 at htau
        rw [tauAB_comm] at htau
        change layerW F' 3 = countGe n 3 + countGe m 1 - (d + Δ + 1) at hEq'; omega
      · have htop_copy := htop
        rw [mem_shiftFam_iff] at htop_copy
        obtain ⟨_, x_top, hx_top_S, k_top, hk0, ha_eq, hb_eq⟩ := htop_copy
        have hk_top : k_top = 0 := Nat.le_zero.mp hk0; subst hk_top; dsimp only at ha_eq hb_eq
        have ha_top_eq : a_top = n.drop x_top := by
          rw [ha_eq]; exact dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))
        have hb_top_eq : b_top = m.drop (d - x_top) := by
          rw [hb_eq, Nat.sub_zero]; exact dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))
        have hx_top_le : x_top ≤ d := hS x_top hx_top_S
        have hca_t : countGe a_top 2 = countGe n 2 - x_top := by
          rw [ha_top_eq]; exact ns_countGe_drop_antitone hn.2.2 x_top 2
        have hcb_t : countGe b_top 2 = countGe m 2 - (d - x_top) := by
          rw [hb_top_eq]; exact ns_countGe_drop_antitone hm.2.2 (d - x_top) 2
        change layerW F' 3 = _ at hEq'; omega
theorem leaf3_d4_case_2notzo {N : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = 5)
    (a_top b_top : List ℕ) (htop : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ htop).1) = 4)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ htop).2) = 2)
    (hca_top2 : 1 ≤ countGe a_top 2) (hW_ge_cb2 : countGe b_top 2 ≤ layerW (shiftFam n m d S 0) 5)
    (hW1 : 1 ≤ layerW (shiftFam n m d S 0) 5)
    {h_C : ℕ} (hh_C_mem : h_C ∈ Finset.Icc 3 4)
    (hChit_hC : max (countGe a_top h_C + b_top.length - 1) (countGe a_top (h_C - 1) + countGe b_top 2 - 1) <
      layerW (shiftFam n m d S 0) h_C)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G 4 K)
    (he_del : G.edgeSet.ncard = 4 * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (4 - bdryDef G 4 K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (h2W_le : 2 * layerW (shiftFam n m d S 0) 5 ≤ (Ks.map (fun K => (4 - bdryDef G 4 K) / 2)).sum)
    (X : Finset (Fin N))
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ 3)
    (he_X : 4 * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hW4_le : layerW (shiftFam n m d S 0) 4 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (h2_notzo : ¬ IsZOCoveredL3 (deleteVertsEdges (delIntEdgesList G Ks) X)
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) (shiftFam n m d S 0) 2)
    (htrap2 : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) 0) 2 < layerW (shiftFam n m d S 0) 2)
    (hbrA : a_top.length + countGe b_top 2 - 1 ≤ countGe a_top 2 + b_top.length - 1) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
  set e_const := (Ks.map (fun K => (4 - bdryDef G 4 K) / 2)).sum
  set Δ := w_tot + X.card
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set W := layerW F 5
  have he_tot : 4 * Δ + e_const + H.edgeSet.ncard ≤ G.edgeSet.ncard := by
    omega
  have htL : targetLFam F = (∑ h ∈ Finset.Icc 1 4, layerW F h) + W := by
    rw [targetLFam_eq_sum_layerW_D (isValidFam_shiftFam hn hm d S 0) hell,
      Finset.sum_Icc_succ_top (by omega)]
  have hca_top_le : countGe a_top 2 ≤ Δ :=
    countGe_atop_two_le_of_2inT_brA hn hm hS htop hnd hcomp htrap2 hbrA
  have hW3_univ : layerW F 3 ≤ Δ + tauAB H 0 2 + W :=
    leaf3_d4_h3_universal hn hm hS hG a_top b_top htop haD hb2 hW_ge_cb2 hW1 Ks hnd hdisj hcomp X hca_top_le
  obtain ⟨x, u₂, v₂, K_star, Ks₁, hxS, hu₂, hv₂, huv₂, hK, hKs₁,
    hmem, hW2_eq, hxu_ge, hxu_le, hyv_ge, hyv_le, hst⟩ :=
    leaf3_minK_trapped_witness (D := 4) (h := 2) le_rfl le_rfl (by omega) hn hm hS hnd hcomp htrap2
  set W₁ := ∑ K ∈ Ks₁, K.card / 2
  set W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
  set a := n.drop x; set b := m.drop (d - x)
  have hval := isValidFam_shiftFam hn hm d S 0 (a, b) hmem; dsimp only at hval
  have hw_eq : (Ks.map (fun K => K.card / 2)).sum = w_tot := by
    congr 1; exact List.map_congr_left fun K hKm => by have := oddDegDComp_card_eq (hcomp K hKm); omega
  have hΔ_eq : Δ = W₁ + W₂ + X.card + K_star.card / 2 := by
    have hsum_all : ∑ K ∈ Ks.toFinset, K.card / 2 = w_tot := by rw [List.sum_toFinset _ hnd, hw_eq]
    have herase : K_star.card / 2 + ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 = w_tot := by
      rw [← hsum_all]; exact Finset.add_sum_erase Ks.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hK)
    have hpart : W₂ + W₁ = ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 := Finset.sum_sdiff hKs₁
    dsimp only [Δ]; omega
  obtain ⟨Z, z, hH₀_deg, _, he_peel, htau_le_z, hhit_le_z⟩ := peel_deg_gt_1_layers (by omega : 2 ≤ 4) H hHdeg
  have hcases : (u₂ = 1 ∧ v₂ = 2) ∨ (u₂ = 2 ∧ v₂ = 1) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  ·
    have hW2_eq' : layerW F 2 = W₁ + W₂ + X.card + countGe (a.drop W₁) 1 + countGe (b.drop (W₂ + X.card)) 2 - 1 := hW2_eq
    have hca1 : countGe (a.drop W₁) 1 = (a.drop W₁).length := by
      have ha'_v : IsValidSeq (a.drop W₁) := isValidSeq_drop hval.1 W₁ (by
        have : countGe (a.drop W₁) 1 ≤ (a.drop W₁).length := List.length_filter_le ..
        have : (a.drop W₁).length = a.length - W₁ := List.length_drop ..; omega)
      exact ns_countGe_one_eq_length ha'_v
    have hs_pos : 1 ≤ (a.drop W₁).length := by omega
    have ht_pos : 1 ≤ (b.drop (W₂ + X.card)).length := by
      have : countGe (b.drop (W₂ + X.card)) 2 ≤ (b.drop (W₂ + X.card)).length := List.length_filter_le ..; omega
    have hst_len : K_star.card / 2 + 2 ≤ (a.drop W₁).length + (b.drop (W₂ + X.card)).length := by
      have : countGe (b.drop (W₂ + X.card)) 2 ≤ (b.drop (W₂ + X.card)).length := List.length_filter_le ..; omega
    have hfitA : excessSum (a.drop W₁) + 2 * (a.drop W₁).length ≤ K_star.card := by
      by_contra hnf; push Not at hnf
      exact h2_notzo (leaf3_minK_zo_of_nonfit_or_evenTrig (D := 4) (h := 2) le_rfl le_rfl
        (isValidFam_shiftFam hn hm d S 0) hG hnd hcomp hmem le_rfl (by omega) rfl hK hKs₁
        hW2_eq (by change 1 ≤ countGe (a.drop W₁) 1; omega) hxu_le
        (by change 1 ≤ countGe (b.drop (W₂ + X.card)) 2; omega)
        (by change countGe (b.drop (W₂ + X.card)) 2 ≤ K_star.card / 2; omega)
        (Or.inl ⟨rfl, by change K_star.card < excessSum (a.drop W₁) + 2 * (a.drop W₁).length; omega⟩))
    by_cases hfitB : excessSum (b.drop (W₂ + X.card)) + 2 * (b.drop (W₂ + X.card)).length ≤ K_star.card
    · exact leaf3_bothFit_close_of_not_pure_u1 le_rfl hn hm hS hG hell htop hca_top2
        hh_C_mem hChit_hC hnd hcomp he_del he_X (by change W ≤ e_const; omega) hK hKs₁ hmem hs_pos ht_pos
        hfitA hfitB hst_len Z (by change Z.card + (deleteVertsEdges H Z).edgeSet.ncard ≤ H.edgeSet.ncard; omega) (Or.inl hbrA)
    · push Not at hfitB
      let w : FitBdryL3 := {
        N := N, D := 4, hD := le_rfl, G := G, Ks := Ks, hcomp := hcomp,
        X := X, K_star := K_star, hK := hK, Ks₁ := Ks₁, hKs₁ := hKs₁,
        a := a, b := b, ha := hval.1, hb := hval.2, hArr := hG (a, b) hmem
      }
      have hs_le_ZH₀ : w.a'.length - 1 ≤ Z.card + (deleteVertsEdges w.H Z).edgeSet.ncard :=
        fitBdryL3_notfit_implies_s_le_ZH₀ w hs_pos
          (by change K_star.card < 2 * (b.drop (W₂ + X.card)).length + excessSum (b.drop (W₂ + X.card)); omega) Z
      have hW1_bd : layerW F 1 + w.w_star ≤ Δ + w.a'.length + w.b'.length - 1 := by
        have ⟨u₁, v₁, hu₁, hv₁, huv₁, hle₁, _⟩ :=
          layerW_shiftFam_uv_on_witness (X := X) hn hm hS htop hnd hcomp hK hKs₁ hmem hs_pos le_rfl
        have : u₁ = 1 := by omega
        have : v₁ = 1 := by omega
        subst_vars
        have hb'_v : IsValidSeq w.b' := isValidSeq_drop hval.2 (W₂ + X.card) (by
          have : (b.drop (W₂ + X.card)).length = b.length - (W₂ + X.card) := List.length_drop ..; omega)
        have hcb1 : countGe w.b' 1 = w.b'.length := ns_countGe_one_eq_length hb'_v
        have hle₁' : layerW F 1 + w.w_star + 1 ≤ Δ + countGe w.a' 1 + countGe w.b' 1 := hle₁
        have hca1' : countGe w.a' 1 = w.a'.length := hca1; omega
      rw [htL]
      exact fitBdryL3_master_of_le_ZH0 w F Δ W e_const le_rfl he_tot hs_pos hfitA hW1_bd
        {2} (Finset.singleton_subset_iff.mpr (Finset.mem_Icc.mpr ⟨le_rfl, by change 2 ≤ 4; omega⟩))
        (fun h hh => by
          have heq : h = 2 := Finset.mem_singleton.mp hh; subst heq
          change layerW F 2 ≤ Δ + (countGe (b.drop (W₂ + X.card)) 2 - (K_star.card / 2 + 1 - (a.drop W₁).length)); omega)
        (fun h => if h = 3 then W else 0)
        (by have hsd : Finset.Icc 2 w.D \ {2} = {3, 4} := by change Finset.Icc 2 4 \ {2} = {3, 4}; decide
            rw [hsd]; simp; omega)
        (fun h hh => by
          have : h = 3 ∨ h = 4 := by
            simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton] at hh
            change (2 ≤ h ∧ h ≤ 4) ∧ h ≠ 2 at hh; omega
          rcases this with rfl | rfl
          · exact ⟨0, 2, rfl, Or.inl rfl, by simp; exact hW3_univ⟩
          · exact ⟨0, 3, rfl, Or.inl rfl, by simp; omega⟩)
        Z z hH₀_deg (by change (∑ h ∈ Finset.Icc 2 4, z h) + Z.card + (deleteVertsEdges H Z).edgeSet.ncard ≤ H.edgeSet.ncard; omega)
        htau_le_z hhit_le_z hs_le_ZH₀
  ·
    have hW2_eq' : layerW F 2 = W₁ + W₂ + X.card + countGe (a.drop W₁) 2 + countGe (b.drop (W₂ + X.card)) 1 - 1 := hW2_eq
    have hca_R : countGe (a.drop (W₁ + X.card)) 2 = countGe (a.drop W₁) 2 - X.card := by
      rw [ns_countGe_drop_antitone hval.1.2.2, ns_countGe_drop_antitone hval.1.2.2, Nat.sub_sub]
    have hcb_R : countGe (b.drop W₂) 1 = (b.drop W₂).length := by
      have hb'_v : IsValidSeq (b.drop W₂) := isValidSeq_drop hval.2 W₂ (by
        have : countGe (b.drop (W₂ + X.card)) 1 ≤ (b.drop (W₂ + X.card)).length := List.length_filter_le ..
        have : (b.drop (W₂ + X.card)).length = b.length - (W₂ + X.card) := List.length_drop ..
        omega)
      exact ns_countGe_one_eq_length hb'_v
    have hcb_R_eq : (b.drop W₂).length = countGe (b.drop (W₂ + X.card)) 1 + X.card := by
      have h1 := ns_countGe_drop_antitone hval.2.2.2 (W₂ + X.card) 1
      have h2 := ns_countGe_drop_antitone hval.2.2.2 W₂ 1
      omega
    have hs_pos_R : 1 ≤ (a.drop (W₁ + X.card)).length := by
      have : countGe (a.drop (W₁ + X.card)) 2 ≤ (a.drop (W₁ + X.card)).length := List.length_filter_le ..; omega
    have ht_pos_R : 1 ≤ (b.drop W₂).length := by omega
    have hst_R : K_star.card / 2 + 2 ≤ (a.drop (W₁ + X.card)).length + (b.drop W₂).length := by
      have : countGe (a.drop (W₁ + X.card)) 2 ≤ (a.drop (W₁ + X.card)).length := List.length_filter_le ..; omega
    set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
    have hKs₂_sub : Ks₂ ⊆ Ks.toFinset.erase K_star := Finset.sdiff_subset
    have hsdiff_eq : (Ks.toFinset.erase K_star) \ Ks₂ = Ks₁ := Finset.sdiff_sdiff_eq_self hKs₁
    have hfitB_R : excessSum (b.drop W₂) + 2 * (b.drop W₂).length ≤ K_star.card := by
      by_contra hnf; push Not at hnf
      have hFsw_val : IsValidFam (F.image Prod.swap) := fun p hp => by
        rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
        exact ⟨(isValidFam_shiftFam hn hm d S 0 q hq).2, (isValidFam_shiftFam hn hm d S 0 q hq).1⟩
      have hGsw : ArrowsFam G (F.image Prod.swap) := fun p hp => by
        rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩; exact arrows_swap (hG q hq)
      have hzo' := leaf3_minK_zo_of_nonfit_or_evenTrig (D := 4) (h := 2) (X_min := X) (u := 1) (v := 2)
        le_rfl le_rfl hFsw_val hGsw hnd hcomp (Finset.mem_image.mpr ⟨(a, b), hmem, rfl⟩)
        le_rfl (by omega) rfl hK hKs₂_sub
        (by rw [layerW_image_swap, hsdiff_eq]; change layerW F 2 = W₂ + W₁ + X.card + countGe (b.drop W₂) 1 + countGe (a.drop (W₁ + X.card)) 2 - 1; omega)
        (by change 1 ≤ countGe (b.drop W₂) 1; omega) (by change countGe (b.drop W₂) 1 ≤ K_star.card / 2; omega)
        (by rw [hsdiff_eq]; change 1 ≤ countGe (a.drop (W₁ + X.card)) 2; omega)
        (by rw [hsdiff_eq]; change countGe (a.drop (W₁ + X.card)) 2 ≤ K_star.card / 2; omega)
        (Or.inl ⟨rfl, by change K_star.card < excessSum (b.drop W₂) + 2 * (b.drop W₂).length; omega⟩)
      rcases hzo' with ⟨α, β, h1, h2, h3⟩; rw [layerW_image_swap] at h3
      exact h2_notzo ⟨α, β, h1, h2, h3⟩
    by_cases hfitA_R : excessSum (a.drop (W₁ + X.card)) + 2 * (a.drop (W₁ + X.card)).length ≤ K_star.card
    · exact leaf3_bothFit_red_close_of_not_pure_u1 le_rfl hn hm hS hG hell htop hca_top2
        hh_C_mem hChit_hC hnd hcomp he_del he_X (by change W ≤ e_const; omega) hK hKs₁ hmem hs_pos_R ht_pos_R
        hfitA_R hfitB_R hst_R Z (by change Z.card + (deleteVertsEdges H Z).edgeSet.ncard ≤ H.edgeSet.ncard; omega) (Or.inl hbrA)
    · push Not at hfitA_R
      let w_sw : FitBdryL3 := {
        N := N, D := 4, hD := le_rfl, G := G, Ks := Ks, hcomp := hcomp,
        X := X, K_star := K_star, hK := hK, Ks₁ := Ks₂, hKs₁ := hKs₂_sub,
        a := b, b := a, ha := hval.2, hb := hval.1, hArr := arrows_swap (hG (a, b) hmem)
      }
      have ht_le_ZH₀ : (b.drop W₂).length - 1 ≤ Z.card + (deleteVertsEdges H Z).edgeSet.ncard := by
        have hnf_sw : w_sw.K_star.card < 2 * w_sw.b'.length + excessSum w_sw.b' := by
          change K_star.card < 2 * (a.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₂, K.card / 2) + X.card)).length +
            excessSum (a.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₂, K.card / 2) + X.card))
          rw [hsdiff_eq]; change K_star.card < 2 * (a.drop (W₁ + X.card)).length + excessSum (a.drop (W₁ + X.card)); omega
        exact fitBdryL3_notfit_implies_s_le_ZH₀ w_sw ht_pos_R hnf_sw Z
      have hW1_bd : layerW F 1 + K_star.card / 2 ≤ Δ + (b.drop W₂).length + (a.drop (W₁ + X.card)).length - 1 := by
        by_cases hW1_0 : layerW F 1 = 0
        · omega
        · obtain ⟨x₁, hx₁S, u₁, v₁, hu₁, hv₁, huv₁, hAn, hBm, hEq⟩ :=
            layerW_shiftFam_achieved_UV (k := 0) hn hm hS le_rfl (Nat.pos_of_ne_zero hW1_0)
          have : u₁ = 1 := by omega
          have : v₁ = 1 := by omega
          subst_vars
          have hx₁_le : x₁ ≤ d := hS x₁ hx₁S
          set a₁ := n.drop x₁; set b₁ := m.drop (d - x₁)
          have hca₁ : countGe a₁ 1 = countGe n 1 - x₁ := ns_countGe_drop_antitone hn.2.2 x₁ 1
          have hcb₁ : countGe b₁ 1 = countGe m 1 - (d - x₁) := ns_countGe_drop_antitone hm.2.2 (d - x₁) 1
          have hmem₁ : (a₁, b₁) ∈ F := by
            rw [mem_shiftFam_iff]
            refine ⟨⟨List.ne_nil_of_length_pos (by have : countGe a₁ 1 ≤ a₁.length := List.length_filter_le ..; dsimp only; omega),
              List.ne_nil_of_length_pos (by have : countGe b₁ 1 ≤ b₁.length := List.length_filter_le ..; dsimp only; omega)⟩,
              x₁, hx₁S, 0, le_rfl,
              (dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))).symm,
              by rw [Nat.sub_zero]; exact (dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))).symm⟩
          have htr := shiftFam_uv_le_of_mem hn hm hS hmem hmem₁ (u := 1) (v := 1) (by omega) (by omega)
          have hca_l : countGe a 1 = a.length := ns_countGe_one_eq_length hval.1
          have hcb_l : countGe b 1 = b.length := ns_countGe_one_eq_length hval.2
          have hda : (a.drop (W₁ + X.card)).length = a.length - (W₁ + X.card) := List.length_drop ..
          have hdb : (b.drop W₂).length = b.length - W₂ := List.length_drop ..
          change layerW F 1 = _ at hEq; omega
      rw [htL]
      exact fitBdryL3_master_of_le_ZH0_red le_rfl hcomp hK hKs₁ a b hval.1 hval.2 (hG (a, b) hmem)
        F Δ W e_const he_tot ht_pos_R hfitB_R hW1_bd {2} (by decide)
        (fun h hh => by
          have heq : h = 2 := Finset.mem_singleton.mp hh; subst heq
          change layerW F 2 ≤ Δ + (countGe (a.drop (W₁ + X.card)) 2 - (K_star.card / 2 + 1 - (b.drop W₂).length)); omega)
        (fun h => if h = 3 then W else 0)
        (by have hsd : Finset.Icc 2 4 \ {2} = {3, 4} := by decide
            rw [hsd]; simp; omega)
        (fun h hh => by
          have : h = 3 ∨ h = 4 := by
            simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton] at hh; omega
          rcases this with rfl | rfl
          · exact ⟨0, 2, rfl, Or.inl rfl, by simp; exact hW3_univ⟩
          · exact ⟨0, 3, rfl, Or.inl rfl, by simp; omega⟩)
        Z z hH₀_deg (by change (∑ h ∈ Finset.Icc 2 4, z h) + Z.card + (deleteVertsEdges H Z).edgeSet.ncard ≤ H.edgeSet.ncard; omega)
        htau_le_z hhit_le_z ht_le_ZH₀
theorem leaf3_d4_chit_close {N : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = 5)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a_top b_top : List ℕ) (htop : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ htop).1) = 4)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ htop).2) = 2)
    (hChit : ∃ h ∈ Finset.Icc 3 4,
      max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) <
      layerW (shiftFam n m d S 0) h)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint) (hK2 : 2 ≤ Ks.length)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G 4 K)
    (he_del : G.edgeSet.ncard = 4 * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (4 - bdryDef G 4 K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (hWtop_2e : 4 * layerW (shiftFam n m d S 0) 5 ≤
      2 * (Ks.map (fun K => (4 - bdryDef G 4 K) / 2)).sum)
    (X : Finset (Fin N))
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ 3)
    (he_X : 4 * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (h1_hit : ∃ y ∈ achievableSet Ks X, y < a_top.length ∧
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) - y < b_top.length)
    (hWD_bd : layerW (shiftFam n m d S 0) 4 + X.card + 1 ≤
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (hrem_branch :
      (((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
          layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
            (finsetAdd S (achievableSet Ks X)) 0) 2 <
        layerW (shiftFam n m d S 0) 2 ∧
        a_top.length + countGe b_top 2 - 1 ≤ countGe a_top 2 + b_top.length - 1) ∨
      (layerW (shiftFam n m d S 0) 2 ≤
          ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
          layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
            (finsetAdd S (achievableSet Ks X)) 0) 2 ∧
        ∃ h_min ∈ Finset.Icc 3 3,
          ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
            layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
              (finsetAdd S (achievableSet Ks X)) 0) h_min <
            layerW (shiftFam n m d S 0) h_min ∧
          (∀ h ∈ Finset.Icc 1 (h_min - 1),
            layerW (shiftFam n m d S 0) h ≤
              ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
              layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
                (finsetAdd S (achievableSet Ks X)) 0) h) ∧
          ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) + layerW (shiftFam n m d S 0) 5 ≤
            layerW (shiftFam n m d S 0) h_min)) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  have hval_top := isValidFam_shiftFam hn hm d S 0 (a_top, b_top) htop; dsimp only at hval_top
  have hca_top4 : 1 ≤ countGe a_top 4 := by
    have hpos := isValidSeq_length_pos hval_top.1
    cases h_eq : a_top with
    | nil => simp [h_eq] at hpos
    | cons x xs => simp only [h_eq, List.getElem_cons_zero] at haD; simp [countGe, haD]
  have hca_top2 : 1 ≤ countGe a_top 2 := by
    have := ns_countGe_antitone a_top (by omega : 2 ≤ 4); omega
  have hcb_top2 : 1 ≤ countGe b_top 2 := by
    have hpos := isValidSeq_length_pos hval_top.2
    cases h_eq : b_top with
    | nil => simp [h_eq] at hpos
    | cons x xs => simp only [h_eq, List.getElem_cons_zero] at hb2; simp [countGe, hb2]
  have hW_ge_cb2 : countGe b_top 2 ≤ layerW F 5 := by
    have hsing := layerW_singleton_ge_of_countGe hval_top.1 hval_top.2 hca_top4 hcb_top2
    have hsup : layerW ({(a_top, b_top)} : Finset (List ℕ × List ℕ)) 5 ≤ layerW F 5 := by
      rw [layerW_eq_sup_singleton (isValidFam_shiftFam hn hm d S 0) 5 (by omega)]
      exact Finset.le_sup (f := fun p => layerW ({p} : Finset (List ℕ × List ℕ)) 5) htop
    change countGe a_top 4 + countGe b_top 2 - 1 ≤ layerW ({(a_top, b_top)} : Finset (List ℕ × List ℕ)) 5 at hsing
    omega
  have hW1 : 1 ≤ layerW F 5 := by omega
  have h2W_le : 2 * layerW F 5 ≤ (Ks.map (fun K => (4 - bdryDef G 4 K) / 2)).sum := by omega
  have hΔ_pos : 1 ≤ Δ := by
    cases hKeq : Ks with
    | nil => simp [hKeq] at hK2
    | cons K Ks' =>
      have hc := (hcomp K (by simp [hKeq])).hge
      simp only [Δ, hKeq, List.map_cons, List.sum_cons]; omega
  have h1_untrap := layerW_one_untrapped_of_h1_hit hn hm hS htop hnd hcomp h1_hit
  have hW4_le : layerW F 4 ≤ Δ := by omega
  have h4_zo : IsZOCoveredL3 H Δ F 4 := ⟨0, 3, rfl, Or.inl rfl, by omega⟩
  obtain ⟨h_C, hh_C_mem, hChit_hC⟩ := hChit
  by_cases h2_zo : IsZOCoveredL3 H Δ F 2
  · exact leaf3_d4_case_2zo hn hm hS hG hell hIH a_top b_top htop haD hb2
      hca_top2 hW_ge_cb2 hW1 hh_C_mem hChit_hC Ks hnd hdisj hcomp he_del h2W_le X hHdeg he_X
      hΔ_pos h1_untrap h2_zo hW4_le h4_zo hrem_branch
  · have htrap2 : Δ + layerW (shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0) 2 < layerW F 2 := by
      by_contra h2u; push Not at h2u
      exact h2_zo (not_trapped_two_isZO hn hm hS hG hnd hdisj hcomp h2u)
    have hbrA : a_top.length + countGe b_top 2 - 1 ≤ countGe a_top 2 + b_top.length - 1 := by
      rcases hrem_branch with ⟨_, hbr⟩ | ⟨h2u, _⟩
      · exact hbr
      · omega
    exact leaf3_d4_case_2notzo hn hm hS hG hell a_top b_top htop haD hb2 hca_top2 hW_ge_cb2 hW1
      hh_C_mem hChit_hC Ks hnd hdisj hcomp he_del h2W_le X hHdeg he_X hW4_le h2_zo htrap2 hbrA
end Erdos561
end Mod356
section Mod357
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
theorem sub2_degree_four_by_width (ctx : Sub2Ctx) (hD : ctx.D = 4)
    (hb : bdryDef ctx.G ctx.D ctx.K_star = 0) (hr : ctx.r + 2 ≤ ctx.w)
    (hIH : IH_shift_k0 (targetLFam (shiftFam ctx.n ctx.m ctx.d ctx.S 0)))
    (he : ctx.D * ctx.Δ + (ctx.D - bdryDef ctx.G ctx.D ctx.K_star) / 2 +
      ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard)
    (hW : layerW (shiftFam ctx.n ctx.m ctx.d ctx.S 0) (ctx.D + 1) ≤ 1)
    (h2 : layerW (shiftFam ctx.n ctx.m ctx.d ctx.S 0) 2 ≤ ctx.Δ +
      layerW (shiftFam ctx.n ctx.m (ctx.d + ctx.Δ)
        (finsetAdd ctx.S (achievableSet [ctx.K_star] ctx.X)) 0) 2)
    (hhit : ∃ h ∈ Finset.Icc 3 ctx.D,
      max (countGe ctx.a_top h + ctx.b_top.length - 1) (countGe ctx.a_top (h-1)) <
        layerW (shiftFam ctx.n ctx.m ctx.d ctx.S 0) h) :
    targetLFam (shiftFam ctx.n ctx.m ctx.d ctx.S 0) ≤ ctx.G.edgeSet.ncard := by
  let F := shiftFam ctx.n ctx.m ctx.d ctx.S 0
  let F' := shiftFam ctx.n ctx.m (ctx.d + ctx.Δ)
    (finsetAdd ctx.S (achievableSet [ctx.K_star] ctx.X)) 0
  by_cases h4 : layerW F 4 ≤ ctx.Δ
  · have h1 : layerW F 1 ≤ ctx.Δ + layerW F' 1 := ctx.h1T
    have h3 : ctx.Δ + layerW F' 3 < layerW F 3 := by
      by_contra! h3
      apply ctx.hTne
      intro h hh
      have hi := Finset.mem_Icc.mp hh
      have : h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
      · exact h4.trans (Nat.le_add_right ..)
    let Ks := [ctx.K_star]
    have hc : ∀ K ∈ Ks, OddDegDComp ctx.G 4 K := by
      intro K hK
      rw [List.mem_singleton.mp hK, ← hD]
      exact ctx.hK
    have hw : (ctx.K_star.card - 1) / 2 = ctx.K_star.card / 2 := by
      have := oddDegDComp_card_eq ctx.hK
      omega
    have hΔ : (Ks.map (fun K => (K.card - 1) / 2)).sum + ctx.X.card = ctx.Δ := by
      simp only [Ks, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hw]
    have hd := delIntEdgesList_edges_oddDegD ctx.G Ks (List.pairwise_singleton ..) hc
    have hb4 : bdryDef ctx.G 4 ctx.K_star = 0 := hD ▸ hb
    have hcost : (Ks.map (fun K => (4 - bdryDef ctx.G 4 K) / 2)).sum = 2 := by
      simp [Ks, hb4]
    have hX : 4 * ctx.X.card + ctx.H.edgeSet.ncard ≤
        (delIntEdgesList ctx.G Ks).edgeSet.ncard := by
      have htot : 4 * ctx.Δ + 2 + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := by
        simpa only [hD, hb4, Nat.sub_zero] using he
      rw [hcost] at hd
      rw [← hΔ, Nat.mul_add] at htot
      omega
    have h5 : layerW F 5 = 1 := by
      have hl := ctx.hWtop_lb
      simp only [hD] at hW hl
      exact le_antisymm hW hl
    have h2zo := not_trapped_two_isZO ctx.hn ctx.hm ctx.hS ctx.hG (Ks := Ks) (List.nodup_singleton _)
      (List.pairwise_singleton ..) hc (X := ctx.X) (by simpa only [hΔ] using h2)
    obtain ⟨j, hj, hch⟩ := hhit
    refine leaf3_d4_case_2zo ctx.hn ctx.hm ctx.hS ctx.hG (by simpa only [hD] using ctx.hell) hIH
      ctx.a_top ctx.b_top ctx.hmem (ctx.haD.trans hD) ctx.hb2 ?_ ?_ h5.ge (hD ▸ hj) ?_
      Ks (List.nodup_singleton _) (List.pairwise_singleton ..) hc hd ?_ ctx.X
      (fun v => by
        have hh := ctx.hHdeg v
        rw [hD] at hh
        convert! hh using 2) hX ?_ (hΔ.symm ▸ h1) h2zo (hΔ.symm ▸ h4) ?_ ?_
    · exact le_trans (Nat.le_add_left 1 ctx.Δ) ctx.hbig_c2
    · rw [ctx.hcb2]; exact h5.ge
    · simpa only [ctx.hcb2, Nat.add_sub_cancel] using hch
    · rw [hcost]; change 2 * layerW F 5 ≤ 2; rw [h5]
    · rw [hΔ]; exact le_trans (by omega : 1 ≤ ctx.w) (Nat.le_add_right ..)
    · exact ⟨0, 3, rfl, Or.inl rfl, le_trans (hΔ.symm ▸ h4) (Nat.le_add_right ..)⟩
    · right
      rw [hΔ]
      refine ⟨h2, 3, by decide, h3, ?_, ?_⟩
      · intro h hh
        have hi := Finset.mem_Icc.mp hh
        rcases (show h = 1 ∨ h = 2 by omega) with rfl | rfl
        · exact h1
        · exact h2
      · change ctx.Δ + layerW F 5 ≤ layerW F 3
        rw [h5]; omega
  · apply sub2_close_D4 ctx hD hb hr hIH he hW h2
    · rintro ⟨hrest, _⟩
      exact h4 (hrest 4 (by rw [hD]; decide))
    · rintro ⟨T, _, hT, _, _, _, _, hrest, _⟩
      apply h4
      apply hrest 4
      rw [hD] at hT ⊢
      exact Finset.mem_sdiff.mpr ⟨by decide, fun ht => (by decide : 4 ∉ Finset.Icc 4 (4-1)) (hT ht)⟩
    · rintro ⟨x, T, _, hx, _, hmem, _, _, hcase, hwidth, hrest, _⟩
      by_cases ht : 4 ∈ T
      · obtain rfl | hpos := hcase
        · exact Finset.notMem_empty _ ht
        · have hcb : 1 ≤ countGe (ctx.m.drop (ctx.d - x)) 4 := by
            have hp := (hpos 4 ht).1
            omega
          exact sub2_d4_no_u1_v4 ctx hD hmem hcb
            (le_trans (Nat.lt_of_not_ge h4) (hwidth 4 ht))
      · exact h4 (hrest 4 (Finset.mem_sdiff.mpr ⟨by rw [hD]; decide, ht⟩))
end Erdos561
end Mod357
section Mod358
open SimpleGraph Finset
open scoped Classical
namespace Erdos561
theorem w1_length_of_excess {N D : ℕ} {G : SimpleGraph (Fin N)} {a b : List ℕ}
    (hD : 3 ≤ D) (hdeg : ∀ v, G.degree v ≤ D) (ha : IsValidSeq a) (hb : IsValidSeq b)
    (harr : Arrows G (starForestL a) (starForestL b))
    (hnu : matchingNum G ≤ a.length + b.length - 2)
    (he : b.length ≤ excessSum a) : 2 * excessSum a + 2 ≤ a.length := by
  obtain ⟨k, hk, hkt, h⟩ := cpw_of_arrows_lt_len hD G hdeg hb ha (arrows_symm harr)
    (by simpa only [Nat.add_comm b.length] using hnu)
  change 2 + excessSum a ≤ _ at h
  have hb := isValidSeq_length_pos hb
  have ha := isValidSeq_length_pos ha
  have hfloor : 2 + excessSum a ≤ k + (k + a.length - 1) / (k + 1) :=
    h.trans (Nat.add_le_add (Nat.sub_le ..) (min_le_left ..))
  have ek : k + (2 + excessSum a - k) = 2 + excessSum a := by omega
  have hmul := (Nat.le_div_iff_mul_le (by omega : 0 < k + 1)).mp
    (show 2 + excessSum a - k ≤ (k + a.length - 1) / (k + 1) by omega)
  have hl : k + a.length - 1 + 1 = k + a.length := by omega
  have ed : k + 1 + (excessSum a - k - 1) = excessSum a := by omega
  have kd : 1 + (k - 1) = k := by omega
  nlinarith only [ek, hmul, hl, ed, kd,
    Nat.zero_le ((k - 1) * (excessSum a - k - 1)),
    congrArg (· * (k + 1)) ek, congrArg (· * (k - 1)) ed, congrArg (· * (k + 1)) kd,
    congrArg (excessSum a * ·) kd]
private lemma evenCountL_le_countGe_two {a : List ℕ} (ha : IsValidSeq a) :
    evenCountL a ≤ countGe a 2 := by
  rw [evenCountL, countGe_eq_card_fin]
  refine Finset.card_le_card fun i hi => ?_
  obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hi).2
  have hp := isValidSeq_pos ha i
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
theorem w1_excess_after_twos {N D : ℕ} {G : SimpleGraph (Fin N)} {a b : List ℕ}
    (hD : 3 ≤ D) (hdeg : ∀ v, G.degree v ≤ D) (ha : IsValidSeq a) (hb : IsValidSeq b)
    (harr : Arrows G (starForestL a) (starForestL b))
    (hnu : matchingNum G ≤ a.length + b.length - 2) :
    2 + excessSum a ≤ b.length + countGe a 2 := by
  obtain ⟨k, hk, hkt, h⟩ := cpw_of_arrows_lt_len hD G hdeg hb ha (arrows_symm harr)
    (by simpa only [Nat.add_comm b.length] using hnu)
  change 2 + excessSum a ≤ _ at h
  have heven := evenCountL_le_countGe_two ha
  have hmin := min_le_right ((k + a.length - 1) / (k + 1)) (1 + evenCountL a)
  have hp := isValidSeq_length_pos hb
  have hsub := Nat.sub_le k (k / D)
  omega
private theorem w1_long_red_right_shift {N D d x₀ x Δ : ℕ} {n m a b : List ℕ} {G : SimpleGraph (Fin N)}
    (hD : 3 ≤ D) (hdeg : ∀ v, G.degree v ≤ D) (hn : IsValidSeq n) (hm : IsValidSeq m)
    (hx₀ : x₀ ≤ d) (hx : x ≤ d) (hlt : x₀ < x)
    (hax : a = n.drop x₀) (hbx : b = m.drop (d - x₀))
    (ha : IsValidSeq a) (hb : IsValidSeq b) (hb2 : b[0]'(isValidSeq_length_pos hb) = 2)
    (hcb : countGe b 2 = 1)
    (ha' : IsValidSeq (n.drop x)) (hb' : IsValidSeq (m.drop (d - x)))
    (harr : Arrows G (starForestL a) (starForestL b))
    (harr' : Arrows G (starForestL (n.drop x)) (starForestL (m.drop (d - x))))
    (hnu : matchingNum G ≤ a.length + b.length - 2) (ht : b.length ≤ Δ)
    (hc : Δ < countGe a 2) : excessSum a + 1 < (n.drop x).length := by
  obtain ⟨hcb', _, hs', ht'⟩ := shiftFam_gt_x0_antitone hn hm hx₀ hx hlt hax hbx hb hb2 hcb
    (isValidSeq_length_pos ha')
  have he : countGe a 2 ≤ excessSum a := by
    simpa using (mul_countGe_le_excessSum ha (by decide : 2 ≤ 2))
  have he' : countGe (m.drop (d - x)) 2 ≤ excessSum (m.drop (d - x)) := by
    simpa using (mul_countGe_le_excessSum hb' (by decide : 2 ≤ 2))
  have hl := w1_length_of_excess hD hdeg ha hb harr hnu (by omega)
  by_contra! hy
  have hpair : matchingNum G ≤ (m.drop (d - x)).length + (n.drop x).length - 2 := by omega
  have hl' := w1_length_of_excess hD hdeg hb' ha' (arrows_symm harr') hpair (by omega)
  omega
lemma two_three_le_excess (a : List ℕ) :
    countGe a 2 + countGe a 3 ≤ excessSum a := by
  rw [countGe_eq_card_fin, countGe_eq_card_fin, excessSum]
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  split <;> split <;> omega
private lemma w1_red_endpoint_from_split {N : ℕ} {G : SimpleGraph (Fin N)} {K X U : Finset (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b) (arr : Arrows G (starForestL a) (starForestL b))
    {h y : ℕ} (hh : 1 ≤ h) (hy : y ∈ achievableSet [K] X) (hya : y < countGe a h)
    (hyb : K.card / 2 + X.card - y < b.length)
    (hdeg : ∀ v, (deleteVertsEdges (deleteVertsEdges (delIntEdges G K) X) U).degree v ≤ h - 1) :
    countGe a h + b.length - 1 ≤ K.card / 2 + X.card + U.card := by
  rcases mem_achievableSet_iff.mp hy with ⟨KR, hKR, r, hr, rfl⟩
  obtain ⟨XR, hXR, hrfl⟩ := Finset.exists_subset_card_eq hr
  let ar := (∑ C ∈ KR, C.card / 2) + XR.card
  let br := (∑ C ∈ [K].toFinset \ KR, C.card / 2) + (X \ XR).card
  have hsum := Finset.sum_sdiff hKR (f := fun C : Finset (Fin N) => C.card / 2)
  have hab : ar + br = K.card / 2 + X.card := by
    change (∑ x ∈ [K].toFinset \ KR, x.card / 2) + (∑ x ∈ KR, x.card / 2) = K.card / 2 at hsum
    have hx := Finset.card_sdiff_add_card_eq_card hXR
    dsimp only [ar, br]; omega
  have hca : ar < countGe a h := by dsimp only [ar]; rwa [hrfl]
  have hla : ar < a.length := hca.trans_le (List.length_filter_le ..)
  have hlb : br < b.length := by rw [← hrfl] at hyb; change _ - ar < _ at hyb; omega
  have harr := arrows_of_comp_bipartition ha hb arr [K] (List.pairwise_singleton ..) X KR hKR XR hXR hla hlb
  change Arrows (deleteVertsEdges (delIntEdges G K) X) (starForestL (a.drop ar)) (starForestL (b.drop br)) at harr
  have hcg := ns_countGe_drop_antitone ha.2.2 ar h
  have hbound := layerW_u1_v_le_peel hh hdeg (isValidSeq_drop hb br hlb) (isValidSeq_drop ha ar hla)
    (arrows_symm harr) (show 1 ≤ countGe (a.drop ar) h by omega)
  rw [List.length_drop] at hbound
  omega
private theorem w1_low_rows_with_red_excess {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (haD : a[0]'(isValidSeq_length_pos ha) = D) (hb2 : b[0]'(isValidSeq_length_pos hb) = 2)
    (hG : Arrows G (starForestL a) (starForestL b))
    {K X : Finset (Fin N)} (hK : OddDegDComp G D K)
    (hc : K.card / 2 < countGe a 2) (hs : K.card / 2 + X.card < a.length) (U : ℕ → Finset (Fin N))
    (hU : ∀ h ∈ Icc 3 (D - 1), ∀ v, (deleteVertsEdges (deleteVertsEdges (delIntEdges G K) X) (U h)).degree v ≤ h - 1) :
    let Δ := K.card / 2 + X.card
    let J := deleteVertsEdges (deleteVertsEdges (delIntEdges G K) X) (U 3)
    let E := ∑ h ∈ Icc 3 (D - 1), (countGe a h - 1 - X.card - (U h).card)
    a.length + b.length - 1 + a.length + E + (if 0 < E then 1 else tauAB J 1 1) ≤
      2 * Δ + 2 * (U 3).card + J.edgeSet.ncard := by
  intro Δ J E
  have hJ : ∀ v, J.degree v ≤ 2 := hU 3 (mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hsp : a.length - Δ + Δ = a.length := Nat.sub_add_cancel hs.le
  by_cases hpos : 0 < E
  · obtain ⟨hr, _, ht⟩ := sub3b_ET_RV1_RH_bounds hD hK hU ha hb hb2 hG hs (T := Icc 3 (D - 1)) (by rfl) hpos
    change 2 * (a.length - Δ) + 2 * b.length + E + 2 * (tauK J 1) ≤ 2 * (U 3).card + 2 * J.edgeSet.ncard + 1 at hr
    change 2 * (a.length - Δ) + E + 1 ≤ 2 * (U 3).card + 2 * (tauK J 1) at ht
    rw [if_pos hpos]
    have := isValidSeq_length_pos ha
    omega
  · have h1 := sub2_W1_le_Unu2 hD hJ ha hb haD hs hG
    have h2 := (sub2_W2p_le_Ut1 (K_star := K) (X := X) (U := U 3) ha hb (by rw [hb2]) (by omega) hG).1
    have h3 := matchingNum_add_tau10_add_tau11_le_edges J
    change _ ≤ Δ + (U 3).card + matchingNum J at h1
    change _ ≤ Δ + (U 3).card + tauAB J 1 0 at h2
    rw [if_neg hpos]
    omega
private theorem w1_endpoint_budget {N : ℕ} {G : SimpleGraph (Fin N)} {K X U : Finset (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b) (arr : Arrows G (starForestL a) (starForestL b))
    {h W : ℕ} (hh : 1 ≤ h) (hp : 0 < countGe a h)
    (hd : ∀ v, (deleteVertsEdges (deleteVertsEdges (delIntEdges G K) X) U).degree v ≤ h - 1)
    (hcover : W ≤ K.card / 2 + X.card + U.card ∨ W ≤ countGe a h + b.length - 1) :
    W ≤ K.card / 2 + X.card + U.card + (countGe a h - 1 - X.card - U.card) := by
  by_cases hpaid : W ≤ K.card / 2 + X.card + U.card
  · omega
  have hred := hcover.resolve_left hpaid
  have htr := single_K_trapped_bounds (K_star := K) (X := X)
    (A := countGe a h) (B := b.length) hp (isValidSeq_length_pos hb) (by omega)
    (fun y hy hya hyb => by
      have hbound := w1_red_endpoint_from_split ha hb arr hh hy hya hyb hd
      omega)
  omega
private theorem w1_unfunded_transition {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F) (hell : ellFam F 2 = D + 1)
    {a b : List ℕ} (hm : (a, b) ∈ F) (haD : a[0]'(isValidSeq_length_pos (hF _ hm).1) = D)
    (hb2 : b[0]'(isValidSeq_length_pos (hF _ hm).2) = 2)
    (hcaD : countGe a D = 1) (hG : ArrowsFam G F)
    {K X : Finset (Fin N)} (hK : OddDegDComp G D K)
    (hG_lb : D * (K.card / 2 + X.card) + (D - bdryDef G D K) / 2 + (deleteVertsEdges (delIntEdges G K) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    (htop : layerW F (D + 1) = 1)
    (hs : K.card / 2 + X.card < a.length) (hbig : K.card / 2 + X.card < countGe a 2)
    (hw1 : layerW F 1 = a.length + b.length - 1) (hw2 : layerW F 2 ≤ a.length)
    (U : ℕ → Finset (Fin N)) (hUd : U D = ∅)
    (hdeg : ∀ h ∈ Icc 3 D, ∀ v,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K) X) (U h)).degree v ≤ h - 1)
    (he : 2 * (U 3).card + (∑ h ∈ Icc 3 (D - 1), (U h).card) +
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K) X) (U 3)).edgeSet.ncard ≤
        (deleteVertsEdges (delIntEdges G K) X).edgeSet.ncard)
    {g : ℕ} (hg : g ∈ Icc 3 D)
    (hothers : ∀ h ∈ Icc 3 D, h ≠ g →
      layerW F h ≤ K.card / 2 + X.card + (U h).card ∨ layerW F h ≤ countGe a h + b.length - 1)
    (hfail : ¬ targetLFam F ≤ G.edgeSet.ncard) :
    let Δ := K.card / 2 + X.card
    let J := deleteVertsEdges (deleteVertsEdges (delIntEdges G K) X) (U 3)
    let E := ∑ h ∈ Icc 3 (D - 1), (countGe a h - 1 - X.card - (U h).card)
    let budget := fun h => Δ + (U h).card + (countGe a h - 1 - X.card - (U h).card)
    budget g + ((D - bdryDef G D K) / 2 - 1) + (if 0 < E then 1 else tauAB J 1 1) +
      (∑ h ∈ (Icc 3 D).erase g, (budget h - layerW F h)) < layerW F g := by
  intro Δ J E budget
  let excess := fun h => countGe a h - 1 - X.card - (U h).card
  let credit := (D - bdryDef G D K) / 2 - 1 + (if 0 < E then 1 else tauAB J 1 1)
  have hlast : excess D = 0 := by simp [excess, hcaD]
  have hUs := w1_low_rows_with_red_excess (a := a) (b := b) hD (hF _ hm).1 (hF _ hm).2 haD hb2 (hG _ hm) hK
    (by omega) hs U (fun h hi => hdeg h (mem_Icc.mpr ⟨(mem_Icc.mp hi).1,
      by have := (mem_Icc.mp hi).2; omega⟩))
  change a.length + b.length - 1 + a.length + E + (if 0 < E then 1 else tauAB J 1 1) ≤
    2 * Δ + 2 * (U 3).card + J.edgeSet.ncard at hUs
  by_contra! hle
  have hother (h) (hi : h ∈ (Icc 3 D).erase g) : layerW F h ≤ budget h := by
    obtain ⟨hne, hh⟩ := mem_erase.mp hi
    have hlo := mem_Icc.mp hh
    have hp := ns_countGe_antitone a hlo.2
    exact w1_endpoint_budget (a := a) (b := b) (h := h) (hF _ hm).1 (hF _ hm).2 (hG _ hm)
      (by omega) (by omega) (hdeg h hh) (hothers h hh hne)
  have hbalances : (∑ h ∈ (Icc 3 D).erase g, layerW F h) +
      (∑ h ∈ (Icc 3 D).erase g, (budget h - layerW F h)) =
      ∑ h ∈ (Icc 3 D).erase g, budget h := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun h hi => Nat.add_sub_of_le (hother h hi))
  have hsum : (∑ h ∈ Icc 3 D, layerW F h) ≤ (∑ h ∈ Icc 3 D, budget h) + credit := by
    rw [← sum_erase_add _ _ hg, ← sum_erase_add _ _ hg]
    dsimp only [credit]
    omega
  change (∑ h ∈ Icc 3 D, layerW F h) ≤ (∑ h ∈ Icc 3 D, (Δ + (U h).card + excess h)) + credit at hsum
  rw [sum_add_distrib, sum_add_distrib, sum_const, Nat.card_Icc, smul_eq_mul] at hsum
  have hi : Icc 3 D = insert D (Icc 3 (D - 1)) := by ext h; simp; omega
  have hn : D ∉ Icc 3 (D - 1) := by simp; omega
  have hq : (∑ h ∈ Icc 3 D, (U h).card) = ∑ h ∈ Icc 3 (D - 1), (U h).card := by rw [hi, sum_insert hn, hUd, card_empty, zero_add]
  have hex : (∑ h ∈ Icc 3 D, excess h) = E := by rw [hi, sum_insert hn, hlast, zero_add]
  rw [hq, hex] at hsum
  have harea : targetLFam F = layerW F 1 + layerW F 2 + (∑ h ∈ Icc 3 D, layerW F h) + layerW F (D + 1) := by
    rw [targetLFam_eq_sum_layerW_D hF hell, show Icc 1 (D + 1) = insert (D + 1) (Icc 1 D) by ext h; simp; omega,
      Finset.sum_insert (by simp), show Icc 1 D = insert 1 (insert 2 (Icc 3 D)) by ext h; simp; omega,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; ac_rfl
  have hmul : (D + 1 - 3) * Δ + 2 * Δ = D * Δ := by rw [← Nat.add_mul]; congr 1; omega
  have hb := hK.hb_le
  dsimp only [credit] at hsum
  change D * Δ + _ + _ ≤ _ at hG_lb
  change 2 * (U 3).card + _ + J.edgeSet.ncard ≤ _ at he
  omega
def W1TransitionHeight (n m : List ℕ) (d : ℕ) (S : Finset ℕ) (x₀ h : ℕ) : Prop :=
  (∃ x ∈ S, x₀ < x ∧ (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0 ∧
    0 < countGe (m.drop (d - x)) (h - 1) ∧
    0 < countGe (n.drop x) 2 ∧
    layerW (shiftFam n m d S 0) h = countGe (n.drop x) 2 + countGe (m.drop (d - x)) (h - 1) - 1) ∧
  (∀ x ∈ S, x₀ < x → (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0 →
    countGe (m.drop (d - x)) h = 0)
private theorem w1_bad_peel_transition {N D d x₀ : ℕ} {n m a b : List ℕ}
    {S : Finset ℕ} {G : SimpleGraph (Fin N)} {K X U : Finset (Fin N)}
    (hD : 3 ≤ D) (hdeg : ∀ v, G.degree v ≤ D) (hn : IsValidSeq n) (hm : IsValidSeq m)
    (hS : ∀ x ∈ S, x ≤ d) (hx₀ : x₀ ∈ S)
    (hax : a = n.drop x₀) (hbx : b = m.drop (d - x₀))
    (ha : IsValidSeq a) (hb : IsValidSeq b) (hb2 : b[0]'(isValidSeq_length_pos hb) = 2)
    (hcb : countGe b 2 = 1)
    (hmem : (a, b) ∈ shiftFam n m d S 0) (hg : ArrowsFam G (shiftFam n m d S 0))
    (hnu : matchingNum G ≤ a.length + b.length - 2) (ht : b.length ≤ K.card / 2 + X.card)
    (hc : K.card / 2 + X.card < countGe a 2) {h : ℕ} (hh : 3 ≤ h)
    (hdegU : ∀ v, (deleteVertsEdges (deleteVertsEdges (delIntEdges G K) X) U).degree v ≤ h - 1)
    (hChit : ∃ z ∈ Icc 3 D,
      max (countGe a z + b.length - 1) (countGe a (z - 1) + countGe b 2 - 1) <
        layerW (shiftFam n m d S 0) z) :
    let F := shiftFam n m d S 0
    let Δ := K.card / 2 + X.card
    Δ + U.card < layerW F h → countGe a h + b.length - 1 < layerW F h →
    4 ≤ h ∧ layerW F h ≤ countGe a 2 - 1 ∧ W1TransitionHeight n m d S x₀ h := by
  intro F Δ hbad hred
  change b.length ≤ Δ at ht
  change Δ < countGe a 2 at hc
  have hv := isValidFam_shiftFam hn hm d S 0
  have hE : countGe a 2 ≤ excessSum a := by simpa using mul_countGe_le_excessSum ha (by decide : 2 ≤ 2)
  have he2 := w1_excess_after_twos hD hdeg ha hb (hg _ hmem) hnu
  have he3 := two_three_le_excess a
  have hblue (x) (hx : x ∈ S) (hlt : x₀ < x) (hmx : (n.drop x, m.drop (d - x)) ∈ F)
      (hpos : 0 < countGe (m.drop (d - x)) h) :
      excessSum a + 1 < layerW F h ∧
      (n.drop x).length + countGe (m.drop (d - x)) h - 1 ≤ Δ + U.card := by
    have ha' : IsValidSeq (n.drop x) := (hv _ hmx).1
    have hb' : IsValidSeq (m.drop (d - x)) := (hv _ hmx).2
    have hlen := w1_long_red_right_shift hD hdeg hn hm (hS _ hx₀) (hS _ hx) hlt hax hbx ha hb hb2 hcb
      ha' hb' (hg _ hmem) (hg _ hmx) hnu ht hc
    have hone := ns_countGe_one_eq_length ha'
    have hrow := layerW_ge_countGe_add_of_mem hv hmx (h := h) (u := 1) (v := h) (by omega)
      (by rw [hone]; exact isValidSeq_length_pos ha') hpos
    rw [hone] at hrow
    change _ ≤ layerW F h at hrow
    refine ⟨by omega, ?_⟩
    have hy : 0 ∈ achievableSet [K] X := mem_achievableSet_iff.mpr ⟨∅, empty_subset _, 0, by omega, by simp⟩
    have hp := w1_red_endpoint_from_split hb' ha' (arrows_symm (hg _ hmx)) (by omega) hy hpos
      (by change Δ - 0 < _; omega) hdegU
    change _ ≤ Δ + U.card at hp
    omega
  have hmax3 : ∃ x ∈ S, x₀ < x ∧ (n.drop x, m.drop (d - x)) ∈ F ∧ 0 < countGe (m.drop (d - x)) 3 := by
    obtain ⟨z, hz, hCh⟩ := hChit
    have hz3 := (mem_Icc.mp hz).1
    obtain h0 | hp | hi := shiftFam_layerW_h_cases hn hm hS hx₀ hax hbx hb hb2 hcb hz3
    · rw [hcb, Nat.add_sub_cancel] at hCh
      omega
    · obtain ⟨x, hx, hlt, hpair, hp,-⟩ := hp
      exact ⟨x, hx, hlt, hpair, hp.trans (ns_countGe_antitone _ hz3)⟩
    · obtain ⟨x, hx, u, v, hlt, hpair, hu, hv, heq, hp, hq,-⟩ := hi
      exact ⟨x, hx, hlt, hpair, hq.trans (ns_countGe_antitone _ hv)⟩
  have hpred := ns_countGe_antitone a (show 2 ≤ h - 1 by omega)
  obtain hh0 | hB | hI := shiftFam_layerW_h_cases hn hm hS hx₀ hax hbx hb hb2 hcb hh
  · change layerW F h ≤ _ at hh0
    have hdom : layerW F h ≤ countGe a (h - 1) := by omega
    by_cases h3 : h = 3
    · obtain ⟨x, hx, hlt, hpair, hp⟩ := hmax3
      have := (hblue x hx hlt hpair (h3 ▸ hp)).1
      omega
    · have := ns_countGe_antitone a (show 3 ≤ h - 1 by omega)
      omega
  · obtain ⟨x, hx, hlt, hmx, hp, hw⟩ := hB
    change layerW F h ≤ _ at hw
    have hd := (hblue x hx hlt hmx hp).2
    omega
  · obtain ⟨x, hx, u, v, hlt, hmx, hu, hv3, huv, hp, hq, hw⟩ := hI
    change layerW F h ≤ _ at hw
    have ha' : IsValidSeq (n.drop x) := (hv _ hmx).1
    have hprops := shiftFam_gt_x0_antitone hn hm (hS _ hx₀) (hS _ hx) hlt hax hbx hb hb2 hcb
      (isValidSeq_length_pos ha')
    have hqle := hprops.2.1 v hv3
    have hcu := ns_countGe_drop_antitone hn.2.2 x u
    have hca : countGe a u = countGe n u - x₀ := by rw [hax, ns_countGe_drop_antitone hn.2.2]
    have hwu : layerW F h < countGe a u := by omega
    have hu2 : u = 2 := by
      by_contra! hh'
      have hhlo := ns_countGe_antitone a (show 3 ≤ u by omega)
      omega
    have hvpred : v = h - 1 := by omega
    subst u; subst v
    have hl := layerW_ge_countGe_add_of_mem hv hmx (h := h) (u := 2) (v := h - 1) (by omega) hp hq
    have hnone (y) (hy : y ∈ S) (hlt' : x₀ < y) (hm' : (n.drop y, m.drop (d - y)) ∈ F) :
        countGe (m.drop (d - y)) h = 0 := by
      by_contra! hn'
      have hhigh := (hblue y hy hlt' hm' (by omega)).1
      omega
    refine ⟨by omega, by omega, ⟨⟨x, hx, hlt, hmx, hq, hp, le_antisymm hw hl⟩, hnone⟩⟩
theorem W1TransitionHeight.unique {n m d S x₀ h h' } (hh : W1TransitionHeight n m d S x₀ h)
    (hh' : W1TransitionHeight n m d S x₀ h') : h = h' := by
  have le_of_trans {j k} (hk : W1TransitionHeight n m d S x₀ k) (hj : W1TransitionHeight n m d S x₀ j) : j ≤ k := by
    by_contra! hlt
    obtain ⟨x, hx, hh, hpair, hy,-⟩ := hj.1
    have hz := hk.2 x hx hh hpair
    have hc := ns_countGe_antitone (m.drop (d - x)) (show k ≤ j - 1 by omega)
    omega
  exact le_antisymm (le_of_trans hh' hh) (le_of_trans hh hh')
theorem w1_red_length_three_counts {N D : ℕ} {G : SimpleGraph (Fin N)} {a b : List ℕ}
    (hD : 3 ≤ D) (hdeg : ∀ v, G.degree v ≤ D) (ha : IsValidSeq a) (hb : IsValidSeq b)
    (ha3 : 0 < countGe a 3) (ht : b.length < countGe a 2)
    (arr : Arrows G (starForestL a) (starForestL b))
    (hnu : matchingNum G ≤ a.length + b.length - 2) :
    3 * countGe a 2 + 2 ≤ a.length := by
  obtain ⟨k, hk, hkt, h⟩ := cpw_of_arrows_lt_len hD G hdeg hb ha (arrows_symm arr)
    (by simpa only [Nat.add_comm b.length] using hnu)
  change 2 + excessSum a ≤ _ at h
  have he := two_three_le_excess a
  have heven := evenCountL_le_countGe_two ha
  have hek := h.trans (Nat.add_le_add (Nat.sub_le ..) (min_le_right ..))
  have hfloor := h.trans (Nat.add_le_add (Nat.sub_le ..) (min_le_left ..))
  have hbpos := isValidSeq_length_pos hb
  have hc : 2 ≤ k := by omega
  have hkE : k + 2 ≤ excessSum a := by omega
  have hmul := (Nat.le_div_iff_mul_le (by omega : 0 < k + 1)).mp
    (show 2 + excessSum a - k ≤ (k + a.length - 1) / (k + 1) by omega)
  have hk1 : k = 2 + (k - 2) := by omega
  have hE1 : excessSum a = k + 2 + (excessSum a - k - 2) := by omega
  have hdiff : 2 + excessSum a - k = 4 + (excessSum a - k - 2) := by omega
  have hlen : k + a.length - 1 + 1 = k + a.length := by omega
  rw [hdiff] at hmul
  have hge : 3 * excessSum a ≤ a.length + 1 := by
    nlinarith only [hmul, hlen, hE1, congrArg (· * (excessSum a - k - 2)) hk1,
      Nat.zero_le ((k - 2) * (excessSum a - k - 2))]
  omega
theorem w1_mixed_red_prefix_length {n a : List ℕ} {x₀ x : ℕ}
    (hn : IsValidSeq n) (ha : a = n.drop x₀) (hx : x₀ ≤ x)
    (hp : 0 < countGe (n.drop x) 2) (hl : 3 * countGe a 2 ≤ a.length) :
    2 * countGe a 2 < (n.drop x).length := by
  subst a
  rw [ns_countGe_drop_antitone hn.2.2] at hp
  rw [ns_countGe_drop_antitone hn.2.2, List.length_drop] at hl ⊢
  have hlen : countGe n 2 ≤ n.length := List.length_filter_le ..
  omega
theorem w1_matching_at_anchor {N : ℕ} {G : SimpleGraph (Fin N)}
    {F : Finset (List ℕ × List ℕ)} (hF_val : IsValidFam F) {a b : List ℕ}
    (hW : layerW F 1 = a.length + b.length - 1) (hnu : matchingNum G ≤ lenFam F - 1) :
    matchingNum G ≤ a.length + b.length - 2 := by
  have hlen : lenFam F ≤ layerW F 1 := by
    refine Finset.sup_le fun ⟨a, b⟩ hab => ?_
    obtain ⟨ha, hb⟩ := hF_val _ hab
    simpa only [ns_countGe_one_eq_length ha, ns_countGe_one_eq_length hb] using
      (layerW_ge_countGe_add_of_mem hF_val hab (h := 1) (u := 1) (v := 1) le_rfl
        (by rw [ns_countGe_one_eq_length ha]; exact isValidSeq_length_pos ha)
        (by rw [ns_countGe_one_eq_length hb]; exact isValidSeq_length_pos hb))
  omega
theorem w1_transition_rows {N D g d x₀ Δ : ℕ} {G : SimpleGraph (Fin N)} {n m a b : List ℕ}
    {S : Finset ℕ} (hD : 3 ≤ D) (hdeg : ∀ v, G.degree v ≤ D)
    (hn : IsValidSeq n) (hm : IsValidSeq m) (hS : ∀ x ∈ S, x ≤ d)
    (hx₀ : x₀ ∈ S) (hax : a = n.drop x₀) (hbx : b = m.drop (d - x₀))
    (hp : (a, b) ∈ shiftFam n m d S 0)
    (haD : a[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hp).1) = D)
    (hb2 : b[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hp).2) = 2)
    (hWtop : layerW (shiftFam n m d S 0) (D + 1) = 1)
    (hG : ArrowsFam G (shiftFam n m d S 0))
    (hnuF : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (ht : b.length ≤ Δ) (hc : Δ < countGe a 2) (hg : 4 ≤ g)
    (htrans : W1TransitionHeight n m d S x₀ g) :
    let F := shiftFam n m d S 0
    ∃ x ∈ S, x₀ < x ∧ (n.drop x, m.drop (d - x)) ∈ F ∧
      2 * countGe a 2 < (n.drop x).length ∧
      0 < countGe (n.drop x) 2 ∧ 0 < countGe (m.drop (d - x)) (g - 1) ∧
      layerW F g = countGe (n.drop x) 2 + countGe (m.drop (d - x)) (g - 1) - 1 ∧
      (∀ h ∈ Icc 1 (g - 1), 0 < countGe (m.drop (d - x)) h ∧
        layerW F h = (n.drop x).length + countGe (m.drop (d - x)) h - 1) ∧
      (∀ h ∈ Icc (g + 1) D, 0 < countGe a h ∧ countGe a h ≤ b.length ∧
        layerW F h = countGe a h + b.length - 1) ∧ (g < D → layerW F D = b.length) := by
  intro F
  have hf := isValidFam_shiftFam hn hm d S 0
  have ha : IsValidSeq a := (hf _ hp).1
  have hb : IsValidSeq b := (hf _ hp).2
  have hlayers := shiftFam_layerW_upper_k0 hD hn hm hS hp haD hb2
  have hpD := (getElem_ge_iff_lt_countGe ha.2.2 (isValidSeq_length_pos ha) D).mp haD.ge
  have hp2 := (getElem_ge_iff_lt_countGe hb.2.2 (isValidSeq_length_pos hb) 2).mp hb2.ge
  have hcaD : countGe a D = 1 := by omega
  have hcb : countGe b 2 = 1 := by omega
  have hnu := w1_matching_at_anchor hf hlayers.1 hnuF
  have he := w1_excess_after_twos hD hdeg ha hb (hG _ hp) hnu
  have he3 := two_three_le_excess a
  have hE2 : countGe a 2 ≤ excessSum a := by simpa using mul_countGe_le_excessSum ha (by decide : 2 ≤ 2)
  have haLong := w1_length_of_excess hD hdeg ha hb (hG _ hp) hnu (by omega)
  obtain ⟨⟨x, hx, hlt, hpair, hq, hr, hwg⟩, hglobal⟩ := htrans
  have hlen := w1_long_red_right_shift hD hdeg hn hm (hS _ hx₀) (hS _ hx) hlt hax hbx ha hb hb2 hcb
    (hf _ hpair).1 (hf _ hpair).2 (hG _ hp) (hG _ hpair) hnu ht hc
  have hxprops := shiftFam_gt_x0_antitone hn hm (hS _ hx₀) (hS _ hx) hlt hax hbx hb hb2 hcb
    (isValidSeq_length_pos (hf _ hpair).1)
  have hLang := isValidSeq_length_pos (hf _ hpair).1
  change 0 < (n.drop x).length at hLang
  have hI (y u v : ℕ) (hy : y ∈ S) (hylt : x₀ < y)
      (hyp : (n.drop y, m.drop (d - y)) ∈ F) (hv : 3 ≤ v) (hpos : 0 < countGe (n.drop y) u) :
      countGe (n.drop y) u + countGe (m.drop (d - y)) v - 1 < countGe a u := by
    have H := shiftFam_gt_x0_antitone hn hm (hS _ hx₀) (hS _ hy) hylt hax hbx hb hb2 hcb
      (isValidSeq_length_pos (hf _ hyp).1)
    have hyv := H.2.1 v hv
    have hyu := ns_countGe_drop_antitone hn.2.2 y u
    have hau : countGe a u = countGe n u - x₀ := by rw [hax, ns_countGe_drop_antitone hn.2.2]
    omega
  have hsuf (h) (hi : h ∈ Icc (g + 1) D) : 0 < countGe a h ∧ countGe a h ≤ b.length ∧
      layerW F h = countGe a h + b.length - 1 := by
    have hh := mem_Icc.mp hi
    have hpa := ns_countGe_antitone a hh.2
    have h3 := ns_countGe_antitone a (show 3 ≤ h by omega)
    have hpre := ns_countGe_antitone a (show 3 ≤ h - 1 by omega)
    have hlow := layerW_ge_countGe_add_of_mem hf hp (h := h) (u := h) (v := 1) (by omega) (by omega)
      (by rw [ns_countGe_one_eq_length hb]; exact isValidSeq_length_pos hb)
    rw [ns_countGe_one_eq_length hb] at hlow
    change _ ≤ layerW F h at hlow
    refine ⟨by omega, by omega, le_antisymm ?_ hlow⟩
    obtain hA | hB | hI' := shiftFam_layerW_h_cases hn hm hS hx₀ hax hbx hb hb2 hcb (by omega : 3 ≤ h)
    · change layerW F h ≤ max _ _ at hA
      omega
    · obtain ⟨y, hy, hgt, hp', hpos, _⟩ := hB
      have hz := hglobal y hy hgt hp'
      have hle := ns_countGe_antitone (m.drop (d - y)) (show g ≤ h by omega)
      omega
    · obtain ⟨y, hy, u, v, hgt, hp', hu, hv, hs, hru, hbv, hw⟩ := hI'
      have hz := hglobal y hy hgt hp'
      have huv : 3 ≤ u := by
        by_contra! hno
        have := ns_countGe_antitone (m.drop (d - y)) (show g ≤ v by omega)
        omega
      have hbound := hI y u v hy hgt hp' hv hru
      have := ns_countGe_antitone a huv
      change layerW F h ≤ _ at hw
      omega
  have h3 := ns_countGe_antitone a (show 3 ≤ D by omega)
  have hanchorLength := w1_red_length_three_counts hD hdeg ha hb (by omega) (by omega) (hG _ hp) hnu
  have hlong := w1_mixed_red_prefix_length hn hax hlt.le hr (by omega)
  refine ⟨x, hx, hlt, hpair, hlong, hr, hq, hwg,?_, hsuf,?_⟩
  · intro h hi
    have hh := mem_Icc.mp hi
    have hqh := hq.trans_le (ns_countGe_antitone _ hh.2)
    refine ⟨hqh,?_⟩
    rcases hxprops with ⟨ht2, hv3, hlenx, hlenb⟩
    by_cases h1 : h = 1
    · subst h
      rw [ns_countGe_one_eq_length (hf _ hpair).2]
      rw [hlayers.1]
      change a.length + b.length - 1 = (n.drop x).length + (m.drop (d - x)).length - 1
      omega
    by_cases h2 : h = 2
    · subst h
      rw [hlayers.2.1, hcb, ht2]
      omega
    have hlarge := layerW_ge_countGe_add_of_mem hf hpair (h := h) (u := 1) (v := h) (by omega)
      (by rw [ns_countGe_one_eq_length (hf _ hpair).1]; exact hLang) hqh
    rw [ns_countGe_one_eq_length (hf _ hpair).1] at hlarge
    change (n.drop x).length + countGe (m.drop (d - x)) h - 1 ≤ layerW F h at hlarge
    refine le_antisymm ?_ hlarge
    obtain hA | hB | hI' := shiftFam_layerW_h_cases hn hm hS hx₀ hax hbx hb hb2 hcb (by omega : 3 ≤ h)
    · have hp3 := ns_countGe_antitone a (show 3 ≤ h by omega)
      have hpred := ns_countGe_antitone a (show 2 ≤ h - 1 by omega)
      change layerW F h ≤ max _ _ at hA
      omega
    · obtain ⟨y, hy, hgt, hp', hypos, hw⟩ := hB
      change layerW F h ≤ _ at hw
      have hlenY := isValidSeq_length_pos (hf _ hp').1
      change 0 < (n.drop y).length at hlenY
      have hdX := hS x hx
      have hdY := hS y hy
      rw [List.length_drop] at hw hlenY hLang ⊢
      rw [ns_countGe_drop_antitone hm.2.2] at hw hypos hqh ⊢
      omega
    · obtain ⟨y, hy, u, v, hgt, hp', hu, hv, hs, hru, hbv, hw⟩ := hI'
      have hbound := hI y u v hy hgt hp' hv hru
      have := ns_countGe_antitone a hu
      change layerW F h ≤ _ at hw
      omega
  · intro hh
    have H := (hsuf D (mem_Icc.mpr ⟨by omega, le_rfl⟩)).2.2
    omega
noncomputable def W1UnpaidRows {N D : ℕ} (F : Finset (List ℕ × List ℕ))
    (a b : List ℕ) (Δ : ℕ) (U : ℕ → Finset (Fin N)) : Finset ℕ :=
  (Icc 3 D).filter (fun h => Δ + (U h).card < layerW F h ∧ countGe a h + b.length - 1 < layerW F h)
theorem w1_large_red_transition {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
    (hdeg : ∀ v, G.degree v ≤ D) {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (hWtop1 : layerW (shiftFam n m d S 0) (D + 1) = 1)
    (hChit : ∃ z ∈ Icc 3 D, max (countGe a_top z + b_top.length - 1)
      (countGe a_top (z - 1) + countGe b_top 2 - 1) < layerW (shiftFam n m d S 0) z)
    (K X : Finset (Fin N)) (hK : OddDegDComp G D K)
    (hH : ∀ v, (deleteVertsEdges (delIntEdgesList G [K]) X).degree v ≤ D - 1)
    (heK : G.edgeSet.ncard = D * ((K.card - 1) / 2) + (D - bdryDef G D K) / 2 + (delIntEdgesList G [K]).edgeSet.ncard)
    (heX : D * X.card + (deleteVertsEdges (delIntEdgesList G [K]) X).edgeSet.ncard ≤ (delIntEdgesList G [K]).edgeSet.ncard)
    (hbig : K.card / 2 + X.card < countGe a_top 2) :
    let F := shiftFam n m d S 0
    let Δ := K.card / 2 + X.card
    let H := deleteVertsEdges (delIntEdges G K) X
    ∀ U : ℕ → Finset (Fin N), U D = ∅ →
      (∀ h ∈ Icc 3 D, ∀ v, (deleteVertsEdges H (U h)).degree v ≤ h - 1) →
      2 * (U 3).card + (∑ h ∈ Icc 3 (D - 1), (U h).card) + (deleteVertsEdges H (U 3)).edgeSet.ncard ≤ H.edgeSet.ncard →
      targetLFam F ≤ G.edgeSet.ncard ∨
      ∃ x₀ ∈ S, a_top = n.drop x₀ ∧ b_top = m.drop (d - x₀) ∧ ∃ h ∈ Icc 4 D,
        W1UnpaidRows (D := D) F a_top b_top Δ U = {h} ∧
        (Δ + (U h).card + (countGe a_top h - 1 - X.card - (U h).card) + ((D - bdryDef G D K) / 2 - 1)+
          (if 0 < ∑ j ∈ Icc 3 (D - 1), (countGe a_top j - 1 - X.card - (U j).card)
           then 1 else tauAB (deleteVertsEdges H (U 3)) 1 1) +
          (∑ j ∈ (Icc 3 D).erase h, (Δ + (U j).card + (countGe a_top j - 1 - X.card - (U j).card) -
            layerW F j)) < layerW F h) ∧
        layerW F h ≤ countGe a_top 2 - 1 ∧ W1TransitionHeight n m d S x₀ h := by
  intro F Δ H U hUd hdegU heU
  have hF_val : IsValidFam F := isValidFam_shiftFam hn hm d S 0
  have ha_val : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_val : IsValidSeq b_top := (hF_val _ hmem).2
  have hw : (K.card - 1) / 2 = K.card / 2 := by have := oddDegDComp_card_eq hK; omega
  have hG_lb : D * (K.card / 2 + X.card) + (D - bdryDef G D K) / 2 + H.edgeSet.ncard ≤ G.edgeSet.ncard := by
    rw [Nat.mul_add, ← hw, heK]
    change D * ((K.card - 1) / 2) + D * X.card + (D - bdryDef G D K) / 2 +
      (deleteVertsEdges (delIntEdgesList G [K]) X).edgeSet.ncard ≤ _
    omega
  have hx : ∃ x₀ ∈ S, a_top = n.drop x₀ ∧ b_top = m.drop (d - x₀) := by
    rcases mem_shiftFam_iff.mp hmem with ⟨_, x₀, hx₀S, c₀, hc₀, ha_eq, hb_eq⟩
    have hc₀z : c₀ = 0 := by omega
    subst hc₀z
    rw [dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))] at ha_eq
    rw [Nat.sub_zero, dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))] at hb_eq
    exact ⟨x₀, hx₀S, ha_eq, hb_eq⟩
  obtain ⟨x₀, hx₀, hax, hbx⟩ := hx
  have hlayers := shiftFam_layerW_upper_k0 (by omega : 3 ≤ D) hn hm hS hmem haD hb2
  have hW1 : layerW F 1 = a_top.length + b_top.length - 1 := hlayers.1
  have hWtop_lb : countGe a_top D + countGe b_top 2 - 1 ≤ layerW F (D + 1) := hlayers.2.2.2
  change layerW F (D + 1) = 1 at hWtop1
  have hap : 0 < countGe a_top D := (getElem_ge_iff_lt_countGe ha_val.2.2 (isValidSeq_length_pos ha_val) D).mp haD.ge
  have hbp : 0 < countGe b_top 2 := (getElem_ge_iff_lt_countGe hb_val.2.2 (isValidSeq_length_pos hb_val) 2).mp hb2.ge
  have hcaD : countGe a_top D = 1 := by omega
  have hcb : countGe b_top 2 = 1 := by omega
  have hW2 : layerW F 2 ≤ max (countGe a_top 2 + b_top.length - 1) a_top.length := by
    simpa only [hcb, Nat.add_sub_cancel] using le_of_eq hlayers.2.1
  have hnu_ab := w1_matching_at_anchor hF_val hW1 hnu
  have ht := sub2_t_le_Delta (G := G) (K_star := K) (X := X) hH ha_val hb_val haD (hG _ hmem)
  have hE : countGe a_top 2 ≤ excessSum a_top := by simpa using mul_countGe_le_excessSum ha_val (by decide : 2 ≤ 2)
  have hs := w1_length_of_excess (by omega) hdeg ha_val hb_val (hG _ hmem) hnu_ab (by omega)
  let T := W1UnpaidRows (D := D) F a_top b_top Δ U
  by_cases hgoal : targetLFam F ≤ G.edgeSet.ncard
  · exact Or.inl hgoal
  right
  have hs2 : layerW F 2 ≤ a_top.length := hW2.trans (max_le (by omega) le_rfl)
  have fund (g : ℕ) (hg : g ∈ Icc 3 D)
      (hother : ∀ k ∈ Icc 3 D, k ≠ g → k ∉ T) :=
    w1_unfunded_transition (by omega : 4 ≤ D) hF_val hell hmem haD hb2 hcaD hG hK hG_lb hWtop1
      (by omega) hbig hW1 hs2 U hUd hdegU heU hg (fun k hi hne => by
        by_contra! hbad
        exact hother k hi hne (mem_filter.mpr ⟨hi, hbad⟩)) hgoal
  by_cases hT : T.Nonempty
  ·
    have hloc (k) (hk : k ∈ T) : 4 ≤ k ∧ layerW F k ≤ countGe a_top 2 - 1 ∧ W1TransitionHeight n m d S x₀ k := by
      have hi := Finset.mem_filter.mp hk
      exact w1_bad_peel_transition (by omega) hdeg hn hm hS hx₀ hax hbx ha_val hb_val hb2 hcb hmem hG hnu_ab ht hbig
        (mem_Icc.mp hi.1).1 (hdegU k hi.1) hChit hi.2.1 hi.2.2
    obtain ⟨h, hh⟩ := hT
    have hc := hloc h hh
    have hunique (k) (hk : k ∈ T) : k = h := (hloc k hk).2.2.unique hc.2.2
    refine ⟨x₀, hx₀, hax, hbx, h, mem_Icc.mpr ⟨hc.1, (mem_Icc.mp (mem_filter.mp hh).1).2⟩,?_,
      fund h (mem_filter.mp hh).1 (fun k _ hne hk => hne (hunique k hk)), hc.2.1, hc.2.2⟩
    exact Finset.Subset.antisymm (fun k hk => mem_singleton.mpr (hunique k hk)) (singleton_subset_iff.mpr hh)
  · have hi : D ∈ Icc 3 D := mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hbad := fund D hi (fun k _ _ hk => hT ⟨k, hk⟩)
    have hcover : layerW F D ≤ Δ + (U D).card ∨ layerW F D ≤ countGe a_top D + b_top.length - 1 := by
      by_contra! hno
      exact hT ⟨D, mem_filter.mpr ⟨hi, hno⟩⟩
    have hrow := w1_endpoint_budget (a := a_top) (b := b_top) (h := D) ha_val hb_val (hG _ hmem)
      (by omega) (by omega) (hdegU D hi) hcover
    change _ ≤ Δ + _ + _ at hrow
    dsimp only at hbad
    omega
end Erdos561
end Mod358
