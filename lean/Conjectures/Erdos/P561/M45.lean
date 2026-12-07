import Mathlib.Order.Lattice.Nat
import Conjectures.Erdos.P561.M42
import Conjectures.Erdos.P561.M43
import Conjectures.Erdos.P561.M44
/- Adapted from github.com/rleshner/erdos-561 (1abd4cd12c3782d22916dbf41f4dfaf26c8f4cbc), MIT License, Copyright (c) 2026 Robert Leshner. -/
section Mod283
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private lemma deg_le_of_le_aux {N : ℕ} {G₁ G₂ : SimpleGraph (Fin N)} (hle : G₁ ≤ G₂) (w : Fin N) :
    G₁.degree w ≤ G₂.degree w := by
  rw [← G₁.card_neighborFinset_eq_degree, ← G₂.card_neighborFinset_eq_degree]
  exact Finset.card_le_card (fun z hz => (mem_neighborFinset ..).mpr (hle ((mem_neighborFinset ..).mp hz)))
private lemma bdryEdgeCount_mono_aux {N : ℕ} {G₁ G₂ : SimpleGraph (Fin N)}
    (hle : G₁ ≤ G₂) (K : Finset (Fin N)) :
    bdryEdgeCount G₁ K ≤ bdryEdgeCount G₂ K := by
  unfold bdryEdgeCount
  refine Finset.card_le_card (fun e he => ?_)
  rcases Finset.mem_filter.mp he with ⟨he1, he2⟩
  exact Finset.mem_filter.mpr ⟨G₂.mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono hle (G₁.mem_edgeFinset.mp he1)), he2⟩
lemma matchingNum_starCover_sup_le {N : ℕ} (G R_H : SimpleGraph (Fin N)) (S_tot : Finset (Fin N)) :
    let R_S : SimpleGraph (Fin N) :=
      { Adj := fun x y => G.Adj x y ∧ (x ∈ S_tot ∨ y ∈ S_tot)
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
        loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
    matchingNum (R_S ⊔ R_H) ≤ S_tot.card + matchingNum R_H := by
  intro R_S
  have outside : deleteVertsEdges (R_S ⊔ R_H) S_tot ≤ R_H := by
    intro x y h
    rcases h.1 with ⟨_, hx | hy⟩ | edge
    · exact (h.2.1 hx).elim
    · exact (h.2.2 hy).elim
    · exact edge
  exact (matchingNum_le_card_add_deleteVertsEdges _ _).trans
    (Nat.add_le_add_left (matchingNum_mono outside) _)
theorem leaf2_bx_Hout_blue_of_S_RH {N D : ℕ} (hD : 4 ≤ D)
    {G : SimpleGraph (Fin N)} {K_star X : Finset (Fin N)}
    {Us : ℕ → Finset (Fin N)}
    (hUs_deg : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X)
        (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1)
    {a_x b_x : List ℕ} (ha : IsValidSeq a_x) (hb : IsValidSeq b_x)
    (hG_ax : Arrows G (starForestL a_x) (starForestL b_x))
    {S_X S_U : Finset (Fin N)} (hSX : S_X ⊆ X) (hSU : S_U ⊆ Us 3)
    {R_H : SimpleGraph (Fin N)}
    (hRH_le : R_H ≤ deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3))
    (hcap : S_X.card + S_U.card + matchingNum R_H ≤ a_x.length - 1) :
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)
    2 * (b_x.length - (X.card - S_X.card) - ((Us 3).card - S_U.card)) +
      (countGe b_x 3 - (X.card - S_X.card) - ((Us 3).card - S_U.card)) +
      (∑ h ∈ Finset.Icc 3 D,
        (countGe b_x h - (X.card - S_X.card) - (if h ≤ D - 1 then (Us h \ S_U).card else 0))) ≤
      K_star.card + bdryEdgeCount (H_2 \ R_H) K_star +
        2 * matchingNum (deleteVertsEdges (H_2 \ R_H) K_star) := by
  intro H_2
  set S_tot := S_X ∪ S_U
  let R_S : SimpleGraph (Fin N) :=
    { Adj := fun x y => G.Adj x y ∧ (x ∈ S_tot ∨ y ∈ S_tot)
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  let R := R_S ⊔ R_H
  have hR_le_G : R ≤ G := sup_le (fun _ _ h => h.1) (fun _ _ h => (hRH_le h).1.1.1)
  have hR_nu : matchingNum R < a_x.length := by
    have h1 : matchingNum R ≤ S_tot.card + matchingNum R_H := matchingNum_starCover_sup_le G R_H S_tot
    have h2 : S_tot.card ≤ S_X.card + S_U.card := Finset.card_union_le S_X S_U
    have hax_pos := isValidSeq_length_pos ha; omega
  obtain ⟨cB⟩ : Nonempty ((starForestL b_x).Copy (G \ R)) := by
    rcases hG_ax R hR_le_G with hred | hblue
    · exact absurd hred (not_copy_starForest_of_matchingNum_lt ha hR_nu)
    · exact hblue
  set G' := G \ R_S; set X' := X \ S_X
  let Us' : ℕ → Finset (Fin N) := fun h => Us h \ S_U
  have hG'_notS : ∀ x y, G'.Adj x y → x ∉ S_tot ∧ y ∉ S_tot := fun x y ⟨hGxy, hnotRS⟩ =>
    ⟨fun hx => hnotRS ⟨hGxy, Or.inl hx⟩, fun hy => hnotRS ⟨hGxy, Or.inr hy⟩⟩
  have hEq_GR : G \ R = G' \ R_H := by ext x y; simp only [sdiff_adj, R, sup_adj, G']; tauto
  have hcB' : (starForestL b_x).Copy (G' \ R_H) := by rwa [← hEq_GR]
  have hUs'_deg : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G' K_star) X')
        (if h ≤ D - 1 then Us' h else ∅)).degree w ≤ h - 1 := by
    intro h hh w
    have hle : deleteVertsEdges (deleteVertsEdges (delIntEdges G' K_star) X')
        (if h ≤ D - 1 then Us' h else ∅) ≤
        deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X)
        (if h ≤ D - 1 then Us h else ∅) := by
      intro x y hxy
      have hG'xy : G'.Adj x y := hxy.1.1.1
      have hnotS := hG'_notS x y hG'xy
      have hxX : x ∉ X := fun hx => by
        by_cases hxS : x ∈ S_X; exact hnotS.1 (Finset.mem_union_left _ hxS)
        exact hxy.1.2.1 (Finset.mem_sdiff.mpr ⟨hx, hxS⟩)
      have hyX : y ∉ X := fun hy => by
        by_cases hyS : y ∈ S_X; exact hnotS.2 (Finset.mem_union_left _ hyS)
        exact hxy.1.2.2 (Finset.mem_sdiff.mpr ⟨hy, hyS⟩)
      refine ⟨⟨⟨hG'xy.1, fun hint => hxy.1.1.2 ⟨hint.1, hint.2.1, hG'xy⟩⟩, hxX, hyX⟩, ?_, ?_⟩
      · by_cases hD1 : h ≤ D - 1
        · rw [if_pos hD1] at hxy ⊢; intro hxU
          by_cases hxS : x ∈ S_U; exact hnotS.1 (Finset.mem_union_right _ hxS)
          exact hxy.2.1 (Finset.mem_sdiff.mpr ⟨hxU, hxS⟩)
        · rw [if_neg hD1]; simp
      · by_cases hD1 : h ≤ D - 1
        · rw [if_pos hD1] at hxy ⊢; intro hyU
          by_cases hyS : y ∈ S_U; exact hnotS.2 (Finset.mem_union_right _ hyS)
          exact hxy.2.2 (Finset.mem_sdiff.mpr ⟨hyU, hyS⟩)
        · rw [if_neg hD1]; simp
    exact le_trans (deg_le_of_le_aux hle w) (hUs_deg h hh w)
  have hbb := blue_bx_Hout_bound hD hUs'_deg hb hcB'
  have hH2'_le : deleteVertsEdges (deleteVertsEdges (delIntEdges G' K_star) X') (Us' 3) \ R_H ≤ H_2 \ R_H := by
    intro x y ⟨hxy, hnotRH⟩
    have hG'xy : G'.Adj x y := hxy.1.1.1
    have hnotS := hG'_notS x y hG'xy
    have hxX : x ∉ X := fun hx => by
      by_cases hxS : x ∈ S_X; exact hnotS.1 (Finset.mem_union_left _ hxS)
      exact hxy.1.2.1 (Finset.mem_sdiff.mpr ⟨hx, hxS⟩)
    have hyX : y ∉ X := fun hy => by
      by_cases hyS : y ∈ S_X; exact hnotS.2 (Finset.mem_union_left _ hyS)
      exact hxy.1.2.2 (Finset.mem_sdiff.mpr ⟨hy, hyS⟩)
    have hxU : x ∉ Us 3 := fun hx => by
      by_cases hxS : x ∈ S_U; exact hnotS.1 (Finset.mem_union_right _ hxS)
      exact hxy.2.1 (Finset.mem_sdiff.mpr ⟨hx, hxS⟩)
    have hyU : y ∉ Us 3 := fun hy => by
      by_cases hyS : y ∈ S_U; exact hnotS.2 (Finset.mem_union_right _ hyS)
      exact hxy.2.2 (Finset.mem_sdiff.mpr ⟨hy, hyS⟩)
    exact ⟨⟨⟨⟨hG'xy.1, fun hint => hxy.1.1.2 ⟨hint.1, hint.2.1, hG'xy⟩⟩, hxX, hyX⟩, hxU, hyU⟩, hnotRH⟩
  have hbdry_le : bdryEdgeCount (deleteVertsEdges (deleteVertsEdges (delIntEdges G' K_star) X') (Us' 3) \ R_H) K_star ≤
      bdryEdgeCount (H_2 \ R_H) K_star := bdryEdgeCount_mono_aux hH2'_le K_star
  have hnu_le : matchingNum (deleteVertsEdges (deleteVertsEdges (deleteVertsEdges (delIntEdges G' K_star) X') (Us' 3) \ R_H) K_star) ≤
      matchingNum (deleteVertsEdges (H_2 \ R_H) K_star) :=
    matchingNum_mono (fun _ _ ⟨h1, h2, h3⟩ => ⟨hH2'_le h1, h2, h3⟩)
  have hX'_card : X'.card = X.card - S_X.card := Finset.card_sdiff_of_subset hSX
  have hU'_card : (Us' 3).card = (Us 3).card - S_U.card := Finset.card_sdiff_of_subset hSU
  rw [hX'_card, hU'_card] at hbb
  exact le_trans hbb (by omega)
theorem leaf2_bx_eh_ub {N D : ℕ}
    {G : SimpleGraph (Fin N)} {K_star X : Finset (Fin N)}
    {Us : ℕ → Finset (Fin N)}
    (hK : OddDegDComp G D K_star)
    (hUs_deg : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X)
        (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1)
    {a_x b_x : List ℕ} (ha : IsValidSeq a_x)
    (hG_ax : Arrows G (starForestL a_x) (starForestL b_x))
    (hax_le : a_x.length ≤ K_star.card / 2)
    (h : ℕ) (hh : h ∈ Finset.Icc 3 D) :
    countGe b_x h - X.card - (if h ≤ D - 1 then (Us h).card else 0) ≤
      2 * (K_star.card / 2 - a_x.length + 1) := by
  have hKcard : K_star.card = 2 * (K_star.card / 2) + 1 := by rcases hK.hodd with ⟨k, hk⟩; omega
  have hax_pos : 1 ≤ a_x.length := isValidSeq_length_pos ha
  obtain ⟨Q, hQsub, hQcard⟩ := Finset.exists_subset_card_eq (show 2 * (a_x.length - 1) + 1 ≤ K_star.card by omega)
  have hnuQ : matchingNum (inducedOn G Q) < a_x.length := by
    obtain ⟨M, hMle, hMdeg, hMc⟩ := hasMatchingOfSize_matchingNum (inducedOn G Q)
    have hsum := M.sum_degrees_eq_twice_card_edges
    have hdeg_out : ∀ v ∉ Q, M.degree v = 0 := fun v hv => by
      rw [← M.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw; exact hv (hMle ((mem_neighborFinset ..).mp hw)).1
    have hsumQ : ∑ v ∈ Q, M.degree v = 2 * M.edgeFinset.card := by
      rw [← hsum]; exact Finset.sum_subset (Finset.subset_univ Q) (fun v _ hv => hdeg_out v hv)
    have hle : ∑ v ∈ Q, M.degree v ≤ Q.card := by
      calc ∑ v ∈ Q, M.degree v ≤ ∑ _v ∈ Q, 1 := Finset.sum_le_sum (fun v _ => hMdeg v)
        _ = Q.card := by simp
    have hMeq : M.edgeFinset.card = M.edgeSet.ncard := by rw [← M.coe_edgeFinset, Set.ncard_coe_finset]
    omega
  obtain ⟨cBQ⟩ : Nonempty ((starForestL b_x).Copy (G \ inducedOn G Q)) := by
    rcases hG_ax (inducedOn G Q) (fun _ _ h => h.2.2) with hred | hblue
    · exact absurd hred (not_copy_starForest_of_matchingNum_lt ha hnuQ)
    · exact hblue
  have hcb := clique_red_blue_vstar_bound_exact hQsub le_rfl (by have := (Finset.mem_Icc.mp hh).1; omega)
    (hUs_deg h hh) cBQ
  by_cases hD1 : h ≤ D - 1
  · rw [if_pos hD1] at hcb ⊢; omega
  · rw [if_neg hD1] at hcb ⊢; simp at hcb; omega
lemma bx_lhs_EC_ge {N D : ℕ} (hD : 4 ≤ D)
    {K_star X : Finset (Fin N)} {Us : ℕ → Finset (Fin N)}
    {b_x : List ℕ} {a_x_len : ℕ} {C_T : Finset ℕ}
    (hCT_sub : C_T ⊆ Finset.Icc 3 D) (hCT_ne : C_T.Nonempty)
    {S_X S_U : Finset (Fin N)} (hSX : S_X ⊆ X) (hSU : S_U ⊆ Us 3)
    (hCT_gt : ∀ h ∈ C_T, K_star.card / 2 + X.card + (if h ≤ D - 1 then (Us h).card else 0) <
      a_x_len + countGe b_x h - 1)
    (hax_le : a_x_len ≤ K_star.card / 2)
    (heh_ub : ∀ h ∈ Finset.Icc 3 D, countGe b_x h - X.card - (if h ≤ D - 1 then (Us h).card else 0) ≤
      2 * (K_star.card / 2 - a_x_len + 1)) :
    (3 ∈ C_T → 2 * (∑ h ∈ C_T, (a_x_len + countGe b_x h - 1 - (K_star.card / 2 + X.card) -
          (if h ≤ D - 1 then (Us h).card else 0))) +
        2 * (K_star.card / 2 - a_x_len + 1) + 2 * (S_X.card + S_U.card) ≤
        (countGe b_x 3 - (X.card - S_X.card) - ((Us 3).card - S_U.card)) +
        (∑ h ∈ Finset.Icc 3 D,
          (countGe b_x h - (X.card - S_X.card) - (if h ≤ D - 1 then (Us h \ S_U).card else 0)))) ∧
    (3 ∉ C_T → 2 * (∑ h ∈ C_T, (a_x_len + countGe b_x h - 1 - (K_star.card / 2 + X.card) -
          (if h ≤ D - 1 then (Us h).card else 0))) +
        2 * (countGe b_x 3 - (X.card - S_X.card) - ((Us 3).card - S_U.card)) + S_X.card ≤
        (countGe b_x 3 - (X.card - S_X.card) - ((Us 3).card - S_U.card)) +
        (∑ h ∈ Finset.Icc 3 D,
          (countGe b_x h - (X.card - S_X.card) - (if h ≤ D - 1 then (Us h \ S_U).card else 0)))) := by
  have hSX_le : S_X.card ≤ X.card := Finset.card_le_card hSX
  have hSU_le : S_U.card ≤ (Us 3).card := Finset.card_le_card hSU
  have hpt_CT : ∀ h ∈ C_T,
      2 * (a_x_len + countGe b_x h - 1 - (K_star.card / 2 + X.card) - (if h ≤ D - 1 then (Us h).card else 0)) + S_X.card ≤
        countGe b_x h - (X.card - S_X.card) - (if h ≤ D - 1 then (Us h \ S_U).card else 0) := by
    intro h hh; have hgt := hCT_gt h hh; have hub := heh_ub h (hCT_sub hh)
    have hUle : (if h ≤ D - 1 then (Us h \ S_U).card else 0) ≤ (if h ≤ D - 1 then (Us h).card else 0) := by
      split_ifs; exact Finset.card_le_card Finset.sdiff_subset; exact le_rfl
    omega
  constructor
  · intro h3
    have hsum_er : ∑ h ∈ C_T.erase 3,
        2 * (a_x_len + countGe b_x h - 1 - (K_star.card / 2 + X.card) - (if h ≤ D - 1 then (Us h).card else 0)) ≤
        ∑ h ∈ C_T.erase 3,
          (countGe b_x h - (X.card - S_X.card) - (if h ≤ D - 1 then (Us h \ S_U).card else 0)) :=
      Finset.sum_le_sum (fun h hh => le_trans (Nat.le_add_right ..) (hpt_CT h (Finset.mem_of_mem_erase hh)))
    have h3_gt := hCT_gt 3 h3; rw [if_pos (by omega : 3 ≤ D - 1)] at h3_gt
    have hsum_ge := Finset.sum_le_sum_of_subset (f := fun h =>
      countGe b_x h - (X.card - S_X.card) - (if h ≤ D - 1 then (Us h \ S_U).card else 0)) hCT_sub
    have hadd1 := Finset.add_sum_erase C_T
      (fun h => countGe b_x h - (X.card - S_X.card) - (if h ≤ D - 1 then (Us h \ S_U).card else 0)) h3
    have hadd2 := Finset.add_sum_erase C_T
      (fun h => a_x_len + countGe b_x h - 1 - (K_star.card / 2 + X.card) - (if h ≤ D - 1 then (Us h).card else 0)) h3
    rw [← Finset.mul_sum] at hsum_er
    rw [if_pos (by omega : 3 ≤ D - 1), Finset.card_sdiff_of_subset hSU] at hadd1
    rw [if_pos (by omega : 3 ≤ D - 1)] at hadd2
    omega
  · intro h3not
    obtain ⟨h0, hh0⟩ := hCT_ne
    have h1 := Finset.add_sum_erase C_T
      (fun h => a_x_len + countGe b_x h - 1 - (K_star.card / 2 + X.card) - (if h ≤ D - 1 then (Us h).card else 0)) hh0
    have h2 := Finset.add_sum_erase C_T
      (fun h => countGe b_x h - (X.card - S_X.card) - (if h ≤ D - 1 then (Us h \ S_U).card else 0)) hh0
    have hpt0 := hpt_CT h0 hh0
    have hrest : ∑ h ∈ C_T.erase h0,
        2 * (a_x_len + countGe b_x h - 1 - (K_star.card / 2 + X.card) - (if h ≤ D - 1 then (Us h).card else 0)) ≤
        ∑ h ∈ C_T.erase h0,
          (countGe b_x h - (X.card - S_X.card) - (if h ≤ D - 1 then (Us h \ S_U).card else 0)) :=
      Finset.sum_le_sum (fun h hh => le_trans (Nat.le_add_right ..) (hpt_CT h (Finset.mem_of_mem_erase hh)))
    rw [← Finset.mul_sum] at hrest
    have hsub : insert 3 C_T ⊆ Finset.Icc 3 D :=
      Finset.insert_subset_iff.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hCT_sub⟩
    have hsum_ge := Finset.sum_le_sum_of_subset (f := fun h =>
      countGe b_x h - (X.card - S_X.card) - (if h ≤ D - 1 then (Us h \ S_U).card else 0)) hsub
    rw [Finset.sum_insert h3not, if_pos (by omega : 3 ≤ D - 1), Finset.card_sdiff_of_subset hSU] at hsum_ge
    omega
private lemma exists_RH_remove_Hout_and_bdry {N : ℕ} {G : SimpleGraph (Fin N)}
    {K_star X U : Finset (Fin N)} {q_b : ℕ}
    (hqb : q_b ≤ bdryEdgeCount (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U) K_star) :
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U
    let H_out := deleteVertsEdges H_2 K_star
    ∃ R_H : SimpleGraph (Fin N), R_H ≤ H_2 ∧ matchingNum R_H ≤ matchingNum H_out + q_b ∧
      matchingNum (deleteVertsEdges (H_2 \ R_H) K_star) = 0 ∧
      bdryEdgeCount (H_2 \ R_H) K_star ≤ bdryEdgeCount H_2 K_star - q_b := by
  intro H_2 H_out
  set E_b := H_2.edgeFinset.filter (fun e => ∃ v ∈ K_star, v ∈ e)
  obtain ⟨E_sub, hEsub, hEcard⟩ := Finset.exists_subset_card_eq (show q_b ≤ E_b.card from hqb)
  let R_b : SimpleGraph (Fin N) := SimpleGraph.fromEdgeSet (E_sub : Set (Sym2 (Fin N)))
  have hRb_le : R_b ≤ H_2 := fun x y ⟨hmem, _⟩ => mem_edgeFinset.mp (Finset.mem_filter.mp (hEsub hmem)).1
  let R_H : SimpleGraph (Fin N) := H_out ⊔ R_b
  refine ⟨R_H, sup_le (deleteVertsEdges_le H_2 K_star) hRb_le, ?_, ?_, ?_⟩
  · obtain ⟨M, hMle, hMdeg, hMc⟩ := hasMatchingOfSize_matchingNum R_H
    let M₁ := M ⊓ H_out; let M₂ := M ⊓ R_b
    have h1 : M₁.edgeSet.ncard ≤ matchingNum H_out :=
      le_matchingNum_of_hasMatchingOfSize ⟨M₁, inf_le_right,
        fun v => by convert le_trans (degree_le_of_le (v := v) inf_le_left) (hMdeg v), rfl⟩
    have h2 : M₂.edgeFinset ⊆ E_sub := fun e he => by
      revert he; induction e using Sym2.ind with | _ a b => intro he; exact (mem_edgeFinset.mp he).2.1
    have h2c := Finset.card_le_card h2
    have hcov : M.edgeFinset ⊆ M₁.edgeFinset ∪ M₂.edgeFinset := fun e he => by
      revert he; induction e using Sym2.ind with | _ a b =>
      intro he; have hab := mem_edgeFinset.mp he
      rcases hMle hab with ha' | hb'
      · exact Finset.mem_union_left _ (mem_edgeFinset.mpr ⟨hab, ha'⟩)
      · exact Finset.mem_union_right _ (mem_edgeFinset.mpr ⟨hab, hb'⟩)
    have hc := le_trans (Finset.card_le_card hcov) (Finset.card_union_le ..)
    have hMeq : M.edgeFinset.card = M.edgeSet.ncard := by rw [← M.coe_edgeFinset, Set.ncard_coe_finset]
    have hM1eq : M₁.edgeFinset.card = M₁.edgeSet.ncard := by rw [← M₁.coe_edgeFinset, Set.ncard_coe_finset]
    have hM2eq : M₂.edgeFinset.card = M₂.edgeSet.ncard := by rw [← M₂.coe_edgeFinset, Set.ncard_coe_finset]
    omega
  · have hbot : deleteVertsEdges (H_2 \ R_H) K_star = ⊥ := by
      ext x y; simp only [deleteVertsEdges, sdiff_adj, bot_adj, R_H, sup_adj, H_out]; tauto
    rw [hbot]
    obtain ⟨M, hMle, _, hMc⟩ := hasMatchingOfSize_matchingNum (⊥ : SimpleGraph (Fin N))
    have := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hMle) (Set.toFinite _); rw [hMc, SimpleGraph.edgeSet_bot, Set.ncard_empty] at this; omega
  · unfold bdryEdgeCount
    have hsub : (H_2 \ R_H).edgeFinset.filter (fun e => ∃ v ∈ K_star, v ∈ e) ⊆ E_b \ E_sub := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heH, hex⟩
      have hmem : e ∈ (H_2 \ R_H).edgeSet := (H_2 \ R_H).mem_edgeFinset.mp heH
      revert hmem hex; induction e using Sym2.ind with | _ a b =>
      intro hex hmem
      have hab : (H_2 \ R_H).Adj a b := hmem
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨H_2.mem_edgeFinset.mpr hab.1, hex⟩, fun hsub' => ?_⟩
      exact hab.2 (Or.inr ⟨hsub', H_2.ne_of_adj hab.1⟩)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset hEsub, hEcard] at hc
    convert hc
theorem leaf2_case1A_HCLOSE {N D : ℕ} (hD : 4 ≤ D)
    {G : SimpleGraph (Fin N)} {K_star X : Finset (Fin N)}
    {Us : ℕ → Finset (Fin N)}
    (hK : OddDegDComp G D K_star)
    (hUs_deg : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X)
        (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1)
    {a_top b_top a_x b_x : List ℕ}
    (ha_x : IsValidSeq a_x) (hb_x : IsValidSeq b_x)
    (hbx_leD : ∀ i : Fin b_x.length, b_x[i] ≤ D)
    (hG_ax : Arrows G (starForestL a_x) (starForestL b_x))
    (hax_le : a_x.length ≤ K_star.card / 2)
    (hbx_len : a_x.length + b_x.length = a_top.length + b_top.length)
    (hs_gt : K_star.card / 2 + X.card < a_top.length)
    (hcase1A : a_x.length - 1 ≤ X.card + (Us 3).card +
      matchingNum (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)))
    {C_T : Finset ℕ} (hCT_sub : C_T ⊆ Finset.Icc 3 D) (hCT_ne : C_T.Nonempty)
    (hCT_gt : ∀ h ∈ C_T, K_star.card / 2 + X.card + (if h ≤ D - 1 then (Us h).card else 0) <
      a_x.length + countGe b_x h - 1) :
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)
    let w := K_star.card / 2; let r := X.card; let U := (Us 3).card
    let sp := a_top.length - (w + r); let t := b_top.length; let g := w - a_x.length
    let EC := ∑ h ∈ C_T, (a_x.length + countGe b_x h - 1 - (w + r) - (if h ≤ D - 1 then (Us h).card else 0))
    (sp + t + tauK H_2 1 + EC + (if 3 ∈ C_T then g + 1 else 0) ≤ U + H_2.edgeSet.ncard + 1) ∧
    (sp + t + EC + (if 3 ∈ C_T then g + 1 else 0) ≤ U + matchingNum H_2 + 2) := by
  intro H_2 w r U sp t g EC
  have hKcard : K_star.card = 2 * w + 1 := by rcases hK.hodd with ⟨k, hk⟩; omega
  have hax_pos : 1 ≤ a_x.length := isValidSeq_length_pos ha_x
  have hbx_eq : b_x.length = sp + t + r + g := by dsimp only [w, r, sp, t, g]; omega
  have hH2_deg2 : ∀ v : Fin N, H_2.degree v ≤ 2 := fun v => by
    have h := hUs_deg 3 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) v
    rw [if_pos (by omega : 3 ≤ D - 1)] at h; exact h
  have heh_ub := fun h hh => leaf2_bx_eh_ub hK hUs_deg ha_x hG_ax hax_le h hh
  have hblue_zero : ∀ (R_H : SimpleGraph (Fin N)), R_H ≤ H_2 → matchingNum R_H ≤ a_x.length - 1 →
      sp + t + EC + (if 3 ∈ C_T then g + 1 else 0) ≤ U + (w - g) + matchingNum (H_2 \ R_H) := by
    intro R_H hRH_le hRH_nu
    obtain ⟨cB⟩ : Nonempty ((starForestL b_x).Copy (G \ R_H)) := by
      rcases hG_ax R_H (fun _ _ h => (hRH_le h).1.1.1) with hred | hblue
      · exact absurd hred (not_copy_starForest_of_matchingNum_lt ha_x (by omega))
      · exact hblue
    have hbb := blue_bx_zero_b_matching_bound hD hUs_deg hb_x hbx_leD cB
    have hec := bx_lhs_EC_ge hD hCT_sub hCT_ne (Finset.empty_subset X) (Finset.empty_subset (Us 3))
      hCT_gt hax_le heh_ub
    simp only [Finset.card_empty, Nat.sub_zero, Finset.sdiff_empty] at hec
    rw [hKcard] at hbb
    change 2 * (b_x.length - r - U) + (countGe b_x 3 - r - U) + _ ≤ 2 * w + 1 + 2 * matchingNum (H_2 \ R_H) at hbb
    by_cases h3 : 3 ∈ C_T
    · rw [if_pos h3]; have h := hec.1 h3; change 2 * EC + 2 * (g + 1) + 0 ≤ _ at h; omega
    · rw [if_neg h3]; have h := hec.2 h3; change 2 * EC + 2 * (countGe b_x 3 - r - U) + 0 ≤ _ at h; omega
  by_cases hax_nu : a_x.length - 1 ≤ matchingNum H_2
  · constructor
    · obtain ⟨R_H, hRH_le, hRH_nu, hRH_bd⟩ := deg_le_two_subgraph_remove H_2 hH2_deg2 (a_x.length - 1)
      rw [Nat.min_eq_left hax_nu] at hRH_bd
      have h1 := hblue_zero R_H hRH_le hRH_nu; dsimp only [w, g] at *; omega
    · obtain ⟨R_H, hRH_le, hRH_nu, hRH_bd⟩ := deg_le_two_nu_split_succ H_2 hH2_deg2 (a_x.length - 1)
      rw [Nat.min_eq_left hax_nu] at hRH_bd
      have h1 := hblue_zero R_H hRH_le hRH_nu; dsimp only [w, g] at *; omega
  · push Not at hax_nu
    have hcase1A' : a_x.length - 1 ≤ r + U + matchingNum H_2 := hcase1A
    set k_S := (a_x.length - 1) - matchingNum H_2
    obtain ⟨S_X, hSX_sub, hSX_c⟩ := Finset.exists_subset_card_eq (Nat.min_le_right k_S r)
    obtain ⟨S_U, hSU_sub, hSU_c⟩ := Finset.exists_subset_card_eq (show k_S - min k_S r ≤ U by omega)
    have hbb := leaf2_bx_Hout_blue_of_S_RH hD hUs_deg ha_x hb_x hG_ax hSX_sub hSU_sub le_rfl
      (by change S_X.card + S_U.card + matchingNum H_2 ≤ _; omega)
    have hec := bx_lhs_EC_ge hD hCT_sub hCT_ne hSX_sub hSU_sub hCT_gt hax_le heh_ub
    have hsdiff : H_2 \ H_2 = ⊥ := sdiff_self
    have hbd0 : bdryEdgeCount (⊥ : SimpleGraph (Fin N)) K_star = 0 := by unfold bdryEdgeCount; simp
    have hnu0 : matchingNum (deleteVertsEdges (⊥ : SimpleGraph (Fin N)) K_star) = 0 := by
      have hEq : deleteVertsEdges (⊥ : SimpleGraph (Fin N)) K_star = ⊥ := by ext x y; simp [deleteVertsEdges]
      rw [hEq]; obtain ⟨M, hMle, _, hMc⟩ := hasMatchingOfSize_matchingNum (⊥ : SimpleGraph (Fin N))
      have := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hMle) (Set.toFinite _); rw [hMc, SimpleGraph.edgeSet_bot, Set.ncard_empty] at this; omega
    rw [hKcard] at hbb
    change 2 * (b_x.length - (r - S_X.card) - (U - S_U.card)) + _ + _ ≤
      2 * w + 1 + bdryEdgeCount (H_2 \ H_2) K_star + 2 * matchingNum (deleteVertsEdges (H_2 \ H_2) K_star) at hbb
    rw [hsdiff, hbd0, hnu0] at hbb
    have hnt : matchingNum H_2 + tauK H_2 1 ≤ H_2.edgeSet.ncard := matchingNum_add_tauK_one_le_edges H_2
    by_cases h3 : 3 ∈ C_T
    · have h := hec.1 h3; change 2 * EC + 2 * (g + 1) + 2 * (S_X.card + S_U.card) ≤ _ at h
      rw [if_pos h3]; dsimp only [w, r, U, g] at *; constructor <;> omega
    · have h := hec.2 h3; change 2 * EC + 2 * (countGe b_x 3 - (r - S_X.card) - (U - S_U.card)) + S_X.card ≤ _ at h
      rw [if_neg h3]; dsimp only [w, r, U, g] at *; constructor <;> omega
theorem leaf2_case1A_Hout_bounds {N D : ℕ} (hD : 4 ≤ D)
    {G : SimpleGraph (Fin N)} {K_star X : Finset (Fin N)}
    {Us : ℕ → Finset (Fin N)}
    (hK : OddDegDComp G D K_star)
    (hUs_deg : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X)
        (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1)
    {a_top b_top a_x b_x : List ℕ}
    (ha_x : IsValidSeq a_x) (hb_x : IsValidSeq b_x)
    (hbx_leD : ∀ i : Fin b_x.length, b_x[i] ≤ D)
    (hG_ax : Arrows G (starForestL a_x) (starForestL b_x))
    (hax_le : a_x.length ≤ K_star.card / 2)
    (hbx_len : a_x.length + b_x.length = a_top.length + b_top.length)
    (hs_gt : K_star.card / 2 + X.card < a_top.length)
    (hcase1A : a_x.length - 1 ≤ X.card + (Us 3).card +
      matchingNum (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)))
    {C_T : Finset ℕ} (hCT_sub : C_T ⊆ Finset.Icc 3 D) (hCT_ne : C_T.Nonempty)
    (hCT_gt : ∀ h ∈ C_T, K_star.card / 2 + X.card + (if h ≤ D - 1 then (Us h).card else 0) <
      a_x.length + countGe b_x h - 1) :
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)
    let H_out := deleteVertsEdges H_2 K_star
    let w := K_star.card / 2
    let r := X.card
    let U := (Us 3).card
    let sp := a_top.length - (w + r)
    let t := b_top.length
    let g := w - a_x.length
    let cb3 := countGe b_x 3
    let eb3 := cb3 - r - U
    let EC := ∑ h ∈ C_T, (a_x.length + countGe b_x h - 1 - (w + r) - (if h ≤ D - 1 then (Us h).card else 0))
    let nu := matchingNum H_2
    let nu_out := matchingNum H_out
    let b2 := bdryEdgeCount H_2 K_star
    let e := H_2.edgeSet.ncard
    let tau1 := tauK H_2 1
    (sp + t + tau1 + EC + (if 3 ∈ C_T then g + 1 else 0) ≤ U + e + 1) ∧
    (sp + t + EC + (if 3 ∈ C_T then g + 1 else 0) ≤ U + nu + 2) ∧
    ( (r + U ≤ w - g - 1 ∧ w - g - 1 ≤ r + U + nu_out ∧
        (3 ∈ C_T → 2 * sp + 2 * t + 2 * EC + 2 * g + 2 * r ≤ 3 + b2 + 2 * nu_out) ∧
        (3 ∉ C_T → 2 * sp + 2 * t + 2 * cb3 + 2 * EC + r ≤ 5 + 2 * U + b2 + 2 * nu_out)) ∨
      (r + U + nu_out < w - g - 1 ∧
        (3 ∈ C_T → 2 * sp + 2 * t + 3 * r + 3 * g + 2 * EC + U ≤ w + nu_out + b2) ∧
        (3 ∉ C_T → 2 * sp + 2 * t + 2 * r + g + 2 * cb3 + 2 * EC ≤ w + U + nu_out + b2 + 2)) ∨
      (r ≤ w - g - 1 ∧ w - g - 1 < r + U ∧
        (3 ∈ C_T → 2 * sp + 2 * t + 2 * EC + 2 * w ≤ 3 + 2 * U + b2 + 2 * nu_out) ∧
        (3 ∉ C_T → 2 * sp + 2 * t + 2 * eb3 + 2 * EC + r ≤ 3 + 2 * U + b2 + 2 * nu_out ∧
          2 * sp + 2 * t + 2 * cb3 + 2 * w + 2 * EC ≤ 5 + 2 * g + r + 4 * U + b2 + 2 * nu_out)) ∨
      (w - g - 1 < r ∧
        (3 ∈ C_T → 2 * sp + 2 * t + 2 * EC + 2 * w ≤ 3 + 2 * U + b2 + 2 * nu_out) ∧
        (3 ∉ C_T → 2 * sp + 2 * t + 2 * eb3 + 2 * EC + (w - g - 1) ≤ 3 + 2 * U + b2 + 2 * nu_out)) ) := by
  intro H_2 H_out w r U sp t g cb3 eb3 EC nu nu_out b2 e tau1
  have hHCLOSE_both := leaf2_case1A_HCLOSE hD hK hUs_deg ha_x hb_x hbx_leD hG_ax
    hax_le hbx_len hs_gt hcase1A hCT_sub hCT_ne hCT_gt
  refine ⟨hHCLOSE_both.1, hHCLOSE_both.2, ?_⟩
  have hKcard : K_star.card = 2 * w + 1 := by rcases hK.hodd with ⟨k, hk⟩; omega
  have hax_pos : 1 ≤ a_x.length := isValidSeq_length_pos ha_x
  have hbx_eq : b_x.length = sp + t + r + g := by dsimp only [w, r, sp, t, g]; omega
  have hH2_deg2 : ∀ v : Fin N, H_2.degree v ≤ 2 := fun v => by
    have h := hUs_deg 3 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) v
    rw [if_pos (by omega : 3 ≤ D - 1)] at h; exact h
  have hHout_deg2 : ∀ v : Fin N, H_out.degree v ≤ 2 := fun v =>
    deg_le_of_le_aux (deleteVertsEdges_le H_2 K_star) v |>.trans (hH2_deg2 v)
  have heh_ub := fun h hh => leaf2_bx_eh_ub hK hUs_deg ha_x hG_ax hax_le h hh
  have hnu_bot_zero : matchingNum (⊥ : SimpleGraph (Fin N)) = 0 := by
    obtain ⟨M, hMle, _, hMc⟩ := hasMatchingOfSize_matchingNum (⊥ : SimpleGraph (Fin N))
    have := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hMle) (Set.toFinite _); rw [hMc, SimpleGraph.edgeSet_bot, Set.ncard_empty] at this; omega
  have hblue_pkg : ∀ (S_X S_U : Finset (Fin N)), S_X ⊆ X → S_U ⊆ Us 3 →
      ∀ (R_H : SimpleGraph (Fin N)), R_H ≤ H_2 → S_X.card + S_U.card + matchingNum R_H ≤ a_x.length - 1 →
      (3 ∈ C_T → 2 * (b_x.length - (r - S_X.card) - (U - S_U.card)) + 2 * EC + 2 * (g + 1) + 2 * (S_X.card + S_U.card) ≤
        2 * w + 1 + bdryEdgeCount (H_2 \ R_H) K_star + 2 * matchingNum (deleteVertsEdges (H_2 \ R_H) K_star)) ∧
      (3 ∉ C_T → 2 * (b_x.length - (r - S_X.card) - (U - S_U.card)) + 2 * EC +
          2 * (cb3 - (r - S_X.card) - (U - S_U.card)) + S_X.card ≤
        2 * w + 1 + bdryEdgeCount (H_2 \ R_H) K_star + 2 * matchingNum (deleteVertsEdges (H_2 \ R_H) K_star)) := by
    intro S_X S_U hSX hSU R_H hRH_le hcap
    have hbb := leaf2_bx_Hout_blue_of_S_RH hD hUs_deg ha_x hb_x hG_ax hSX hSU hRH_le hcap
    have hec := bx_lhs_EC_ge hD hCT_sub hCT_ne hSX hSU hCT_gt hax_le heh_ub
    rw [hKcard] at hbb
    change 2 * (b_x.length - (r - S_X.card) - (U - S_U.card)) + _ + _ ≤
      2 * w + 1 + bdryEdgeCount (H_2 \ R_H) K_star + 2 * matchingNum (deleteVertsEdges (H_2 \ R_H) K_star) at hbb
    exact ⟨fun h3 => by have h := hec.1 h3; change 2 * EC + 2 * (g + 1) + 2 * (S_X.card + S_U.card) ≤ _ at h; omega,
           fun h3 => by have h := hec.2 h3; change 2 * EC + 2 * (cb3 - (r - S_X.card) - (U - S_U.card)) + S_X.card ≤ _ at h; omega⟩
  by_cases hR1 : r + U ≤ w - g - 1
  · by_cases hR1in : w - g - 1 ≤ r + U + nu_out
    · left; refine ⟨hR1, hR1in, ?_⟩
      set q_H := (w - g - 1) - r - U
      obtain ⟨R_H, hRH_le_out, hRH_nu, hRH_bd⟩ := deg_le_two_nu_split_succ H_out hHout_deg2 q_H
      rw [Nat.min_eq_left (show q_H ≤ nu_out by omega)] at hRH_bd
      have hRH_le_H2 : R_H ≤ H_2 := le_trans hRH_le_out (deleteVertsEdges_le H_2 K_star)
      have hpkg := hblue_pkg X (Us 3) Subset.rfl Subset.rfl R_H hRH_le_H2 (by dsimp only [w, r, U, g] at *; omega)
      have hbd_le : bdryEdgeCount (H_2 \ R_H) K_star ≤ b2 :=
        bdryEdgeCount_mono_aux (G₁ := H_2 \ R_H) (G₂ := H_2) (fun _ _ h => h.1) K_star
      have hHout_eq : deleteVertsEdges (H_2 \ R_H) K_star = H_out \ R_H := by
        ext x y; simp only [deleteVertsEdges, sdiff_adj, H_out]; tauto
      rw [hHout_eq] at hpkg
      exact ⟨fun h3 => by have h := hpkg.1 h3; change _ ≤ _ + _ + 2 * matchingNum (H_out \ R_H) at h; change matchingNum (H_out \ R_H) + q_H ≤ nu_out + 1 at hRH_bd; dsimp only [w, r, U, g] at *; omega,
             fun h3 => by have h := hpkg.2 h3; change _ ≤ _ + _ + 2 * matchingNum (H_out \ R_H) at h; change matchingNum (H_out \ R_H) + q_H ≤ nu_out + 1 at hRH_bd; dsimp only [w, r, U, g] at *; omega⟩
    · right; left; push Not at hR1in; refine ⟨hR1in, ?_⟩
      set q_b := (w - g - 1) - r - U - nu_out
      have hnu_bdry : nu ≤ nu_out + b2 := matchingNum_H2_le_Hout_add_bdry (G := G) (K_star := K_star) (X := X) (U := Us 3)
      have hcase1A' : a_x.length - 1 ≤ r + U + nu := hcase1A
      have hqb_le : q_b ≤ b2 := by dsimp only [w, g] at *; omega
      obtain ⟨R_H, hRH_le, hRH_nu, hnu0, hbd_rem⟩ := exists_RH_remove_Hout_and_bdry hqb_le
      change matchingNum R_H ≤ nu_out + q_b at hRH_nu
      have hpkg := hblue_pkg X (Us 3) Subset.rfl Subset.rfl R_H hRH_le (by dsimp only [w, r, U, g] at *; omega)
      rw [hnu0] at hpkg
      change bdryEdgeCount (H_2 \ R_H) K_star ≤ b2 - q_b at hbd_rem
      exact ⟨fun h3 => by have h := hpkg.1 h3; dsimp only [w, r, U, g] at *; omega,
             fun h3 => by have h := hpkg.2 h3; dsimp only [w, r, U, g] at *; omega⟩
  · push Not at hR1
    by_cases hR2 : r ≤ w - g - 1
    · right; right; left; refine ⟨hR2, hR1, ?_⟩
      obtain ⟨S_U, hSU_sub, hSU_c⟩ := Finset.exists_subset_card_eq (show (w - g - 1) - r ≤ U by omega)
      have hpkg := hblue_pkg X S_U Subset.rfl hSU_sub ⊥ bot_le (by rw [hnu_bot_zero]; dsimp only [w, r, U, g] at *; omega)
      have hsdiff : H_2 \ ⊥ = H_2 := by ext x y; simp
      rw [hsdiff] at hpkg
      exact ⟨fun h3 => by have h := hpkg.1 h3; change _ ≤ 2 * w + 1 + b2 + 2 * nu_out at h; dsimp only [w, r, U, g] at *; omega,
             fun h3 => by have h := hpkg.2 h3; change _ ≤ 2 * w + 1 + b2 + 2 * nu_out at h; dsimp only [w, r, U, g, eb3] at *; exact ⟨by omega, by omega⟩⟩
    · right; right; right; push Not at hR2; refine ⟨hR2, ?_⟩
      obtain ⟨S_X, hSX_sub, hSX_c⟩ := Finset.exists_subset_card_eq (show w - g - 1 ≤ r by omega)
      have hpkg := hblue_pkg S_X ∅ hSX_sub (Finset.empty_subset _) ⊥ bot_le (by simp [hnu_bot_zero]; dsimp only [w, r, g] at *; omega)
      have hsdiff : H_2 \ ⊥ = H_2 := by ext x y; simp
      rw [hsdiff] at hpkg
      simp only [Finset.card_empty, Nat.sub_zero] at hpkg
      exact ⟨fun h3 => by have h := hpkg.1 h3; change _ ≤ 2 * w + 1 + b2 + 2 * nu_out at h; dsimp only [w, r, U, g] at *; omega,
             fun h3 => by have h := hpkg.2 h3; change _ ≤ 2 * w + 1 + b2 + 2 * nu_out at h; dsimp only [w, r, U, g, eb3] at *; omega⟩
theorem leaf2_caseB_star_exp_bound {N D : ℕ} (hD : 4 ≤ D)
    {G : SimpleGraph (Fin N)} {K_star X : Finset (Fin N)}
    {Us : ℕ → Finset (Fin N)}
    (hK : OddDegDComp G D K_star)
    (hUs_deg : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X)
        (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1)
    {a_top b_top a_x b_x : List ℕ}
    (ha_x : IsValidSeq a_x) (hb_x : IsValidSeq b_x)
    (hbx_leD : ∀ i : Fin b_x.length, b_x[i] ≤ D)
    (hG_ax : Arrows G (starForestL a_x) (starForestL b_x))
    (hax_le : a_x.length ≤ K_star.card / 2)
    (hbx_len : a_x.length + b_x.length = a_top.length + b_top.length)
    (hcbx2 : countGe b_x 2 = (a_top.length - a_x.length) + 1)
    (hs_gt : K_star.card / 2 + X.card < a_top.length)
    (hcaseB : X.card + (Us 3).card +
      matchingNum (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)) < a_x.length - 1)
    {C_T : Finset ℕ} (hCT_sub : C_T ⊆ Finset.Icc 3 D) (hCT_ne : C_T.Nonempty)
    (hCT_gt : ∀ h ∈ C_T, K_star.card / 2 + X.card + (if h ≤ D - 1 then (Us h).card else 0) <
      a_x.length + countGe b_x h - 1) :
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)
    let w := K_star.card / 2
    let r := X.card
    let U := (Us 3).card
    let sp := a_top.length - (w + r)
    let t := b_top.length
    let g := w - a_x.length
    let cb3 := countGe b_x 3
    let EC := ∑ h ∈ C_T, (a_x.length + countGe b_x h - 1 - (w + r) - (if h ≤ D - 1 then (Us h).card else 0))
    let nu := matchingNum H_2
    (3 ∈ C_T → 2 * g + 3 * sp + 3 * r + 2 * t + 2 * EC ≤ w + 1 + nu) ∧
    (3 ∉ C_T → 2 * g + 3 * sp + 3 * r + 2 * t + cb3 + 2 * EC ≤ w + 1 + U + nu) := by
  intro H_2 w r U sp t g cb3 EC nu
  have hKcard : K_star.card = 2 * w + 1 := by rcases hK.hodd with ⟨k, hk⟩; omega
  have hax_pos : 1 ≤ a_x.length := isValidSeq_length_pos ha_x
  set q_K := (a_x.length - 1) - (r + U + nu)
  obtain ⟨S_Q, hSQ_sub, hSQ_card⟩ := Finset.exists_subset_card_eq (show q_K ≤ K_star.card by dsimp only [w, r, U, nu] at *; omega)
  set S_tot := X ∪ Us 3 ∪ S_Q
  let R_S : SimpleGraph (Fin N) :=
    { Adj := fun x y => G.Adj x y ∧ (x ∈ S_tot ∨ y ∈ S_tot)
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  let R := R_S ⊔ H_2
  have hR_le_G : R ≤ G := sup_le (fun _ _ h => h.1) (fun _ _ h => h.1.1.1)
  have hR_nu : matchingNum R < a_x.length := by
    have h1 : matchingNum R ≤ S_tot.card + nu := matchingNum_starCover_sup_le G H_2 S_tot
    have h2 : S_tot.card ≤ r + U + q_K :=
      le_trans (Finset.card_union_le ..) (by have := Finset.card_union_le X (Us 3); dsimp only [r, U]; omega)
    have hcaseB' : r + U + nu < a_x.length - 1 := hcaseB
    omega
  obtain ⟨cB⟩ : Nonempty ((starForestL b_x).Copy (G \ R)) := by
    rcases hG_ax R hR_le_G with hred | hblue
    · exact absurd hred (not_copy_starForest_of_matchingNum_lt ha_x hR_nu)
    · exact hblue
  have hGR_in : ∀ x y, (G \ R).Adj x y → x ∈ K_star \ S_Q ∧ y ∈ K_star \ S_Q := by
    intro x y ⟨hGxy, hnotR⟩
    have hxS : x ∉ S_tot := fun hx => hnotR (Or.inl ⟨hGxy, Or.inl hx⟩)
    have hyS : y ∉ S_tot := fun hy => hnotR (Or.inl ⟨hGxy, Or.inr hy⟩)
    have hKxy : x ∈ K_star ∧ y ∈ K_star := by
      by_contra hnot
      exact hnotR (Or.inr ⟨⟨⟨hGxy, fun hint => hnot ⟨hint.1, hint.2.1⟩⟩,
        fun hx => hxS (Finset.mem_union_left _ (Finset.mem_union_left _ hx)),
        fun hy => hyS (Finset.mem_union_left _ (Finset.mem_union_left _ hy))⟩,
        fun hx => hxS (Finset.mem_union_left _ (Finset.mem_union_right _ hx)),
        fun hy => hyS (Finset.mem_union_left _ (Finset.mem_union_right _ hy))⟩)
    exact ⟨Finset.mem_sdiff.mpr ⟨hKxy.1, fun hx => hxS (Finset.mem_union_right _ hx)⟩,
           Finset.mem_sdiff.mpr ⟨hKxy.2, fun hy => hyS (Finset.mem_union_right _ hy)⟩⟩
  let starV : Fin b_x.length → Finset (Fin N) := fun i =>
    (Finset.univ : Finset (Fin (b_x[i] + 1))).image (fun l => cB ⟨i, l⟩)
  have hSV_disj : ∀ i j : Fin b_x.length, i ≠ j → Disjoint (starV i) (starV j) := by
    intro i j hij; rw [Finset.disjoint_left]; intro z hzi hzj
    rcases Finset.mem_image.mp hzi with ⟨li, _, rfl⟩
    rcases Finset.mem_image.mp hzj with ⟨lj, _, hEq⟩
    exact hij (Sigma.ext_iff.mp (cB.injective hEq.symm)).1
  have hSV_sub : ∀ i : Fin b_x.length, starV i ⊆ K_star \ S_Q := fun i z hz => by
    rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
    have hpos : 1 ≤ b_x[i] := isValidSeq_pos hb_x i
    refine Fin.cases ?_ (fun l => ?_) k
    · exact (hGR_in _ _ (cB.toHom.map_rel (starForest_adj_center_leaf (s := b_x.length) (n := fun j => b_x[j]) i ⟨0, hpos⟩))).1
    · exact (hGR_in _ _ (cB.toHom.map_rel (starForest_adj_center_leaf (s := b_x.length) (n := fun j => b_x[j]) i l))).2
  have hSV_card : ∀ i : Fin b_x.length, (starV i).card = b_x[i] + 1 := fun i => by
    have hinj : Function.Injective (fun l : Fin (b_x[i] + 1) => cB ⟨i, l⟩) := fun l₁ l₂ h =>
      eq_of_heq (Sigma.ext_iff.mp (cB.injective h)).2
    dsimp only [starV]; rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hsum_le : ∑ i : Fin b_x.length, (b_x[i] + 1) ≤ (K_star \ S_Q).card := by
    calc ∑ i : Fin b_x.length, (b_x[i] + 1)
        = ∑ i : Fin b_x.length, (starV i).card := Finset.sum_congr rfl (fun i _ => (hSV_card i).symm)
      _ = (Finset.univ.biUnion starV).card := (Finset.card_biUnion (fun i _ j _ hij => hSV_disj i j hij)).symm
      _ ≤ (K_star \ S_Q).card := Finset.card_le_card (Finset.biUnion_subset.mpr fun i _ => hSV_sub i)
  have hsum_eq : ∑ i : Fin b_x.length, (b_x[i] + 1) =
      2 * b_x.length + countGe b_x 2 + ∑ h ∈ Finset.Icc 3 D, countGe b_x h := by
    have hpt : ∀ i : Fin b_x.length,
        b_x[i] + 1 = 2 + (if 2 ≤ b_x[i] then 1 else 0) + ∑ h ∈ Finset.Icc 3 D, (if h ≤ b_x[i] then 1 else 0) := by
      intro i; have hpos := isValidSeq_pos hb_x i; have hleD := hbx_leD i
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      have hfilt : (Finset.Icc 3 D).filter (fun h => h ≤ b_x[i]) = Finset.Icc 3 b_x[i] := by
        ext h; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hfilt, Nat.card_Icc]; split_ifs <;> omega
    calc ∑ i : Fin b_x.length, (b_x[i] + 1)
        = ∑ i : Fin b_x.length, (2 + (if 2 ≤ b_x[i] then 1 else 0) + ∑ h ∈ Finset.Icc 3 D, (if h ≤ b_x[i] then 1 else 0)) :=
          Finset.sum_congr rfl (fun i _ => hpt i)
      _ = (∑ _ : Fin b_x.length, 2) + (∑ i : Fin b_x.length, if 2 ≤ b_x[i] then 1 else 0) +
          (∑ i : Fin b_x.length, ∑ h ∈ Finset.Icc 3 D, if h ≤ b_x[i] then 1 else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = 2 * b_x.length + countGe b_x 2 + ∑ h ∈ Finset.Icc 3 D, countGe b_x h := by
          congr 1
          · congr 1
            · simp [mul_comm]
            · rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; exact (countGe_eq_card_fin b_x 2).symm
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl (fun h _ => by
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; exact (countGe_eq_card_fin b_x h).symm)
  have hKQ : (K_star \ S_Q).card = K_star.card - q_K := by rw [Finset.card_sdiff_of_subset hSQ_sub, hSQ_card]
  have hstar_exp : 2 * g + 3 * sp + 2 * r + 2 * t + ∑ h ∈ Finset.Icc 3 D, countGe b_x h ≤ w + 1 + U + nu := by
    dsimp only [w, r, U, sp, t, g, nu] at *; omega
  have heh_ub := fun h hh => leaf2_bx_eh_ub hK hUs_deg ha_x hG_ax hax_le h hh
  have hpt_CT : ∀ h ∈ C_T,
      2 * (a_x.length + countGe b_x h - 1 - (w + r) - (if h ≤ D - 1 then (Us h).card else 0)) +
        r + (if h ≤ D - 1 then (Us h).card else 0) ≤ countGe b_x h := by
    intro h hh; have hgt := hCT_gt h hh; have hub := heh_ub h (hCT_sub hh); dsimp only [w, r] at *; omega
  constructor
  · intro h3
    have h1 := Finset.add_sum_erase C_T (fun h => countGe b_x h) h3
    have h2 := Finset.add_sum_erase C_T
      (fun h => a_x.length + countGe b_x h - 1 - (w + r) - (if h ≤ D - 1 then (Us h).card else 0)) h3
    have hpt3 := hpt_CT 3 h3; rw [if_pos (by omega : 3 ≤ D - 1)] at hpt3 h2
    have hrest : ∑ h ∈ C_T.erase 3,
        2 * (a_x.length + countGe b_x h - 1 - (w + r) - (if h ≤ D - 1 then (Us h).card else 0)) ≤
        ∑ h ∈ C_T.erase 3, countGe b_x h :=
      Finset.sum_le_sum (fun h hh => le_trans (Nat.le_add_right ..) (le_trans (Nat.le_add_right ..) (hpt_CT h (Finset.mem_of_mem_erase hh))))
    rw [← Finset.mul_sum] at hrest
    have hsub := Finset.sum_le_sum_of_subset (f := fun h => countGe b_x h) hCT_sub
    change _ + _ = EC at h2; omega
  · intro h3not
    obtain ⟨h0, hh0⟩ := hCT_ne
    have h1 := Finset.add_sum_erase C_T (fun h => countGe b_x h) hh0
    have h2 := Finset.add_sum_erase C_T
      (fun h => a_x.length + countGe b_x h - 1 - (w + r) - (if h ≤ D - 1 then (Us h).card else 0)) hh0
    have hpt0 := hpt_CT h0 hh0
    have hrest : ∑ h ∈ C_T.erase h0,
        2 * (a_x.length + countGe b_x h - 1 - (w + r) - (if h ≤ D - 1 then (Us h).card else 0)) ≤
        ∑ h ∈ C_T.erase h0, countGe b_x h :=
      Finset.sum_le_sum (fun h hh => le_trans (Nat.le_add_right ..) (le_trans (Nat.le_add_right ..) (hpt_CT h (Finset.mem_of_mem_erase hh))))
    rw [← Finset.mul_sum] at hrest
    have hsub : insert 3 C_T ⊆ Finset.Icc 3 D :=
      Finset.insert_subset_iff.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hCT_sub⟩
    have hsum_ge := Finset.sum_le_sum_of_subset (f := fun h => countGe b_x h) hsub
    rw [Finset.sum_insert h3not] at hsum_ge
    change _ + _ = EC at h2; change cb3 + _ ≤ _ at hsum_ge; omega
end Erdos561
end Mod283
section Mod284
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma sub3b_Hout_tau1_bounds {N : ℕ} {G : SimpleGraph (Fin N)}
    {K_star X U : Finset (Fin N)}
    (hH2_deg2 : ∀ v : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U).degree v ≤ 2) :
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U
    let H_out := deleteVertsEdges H_2 K_star
    let e := H_2.edgeSet.ncard
    let tau1 := tauK H_2 1
    let nu_out := matchingNum H_out
    let tau1_out := tauK H_out 1
    let b2 := bdryEdgeCount H_2 K_star
    tau1_out ≤ tau1 ∧ tau1_out ≤ nu_out ∧ nu_out + tau1_out + b2 ≤ e ∧
      e ≤ b2 + nu_out + 2 * tau1_out := by
  intro H_2 H_out e tau1 nu_out tau1_out b2
  have hHout_deg2 : ∀ v : Fin N, H_out.degree v ≤ 2 := fun v =>
    le_trans (degree_le_of_le (deleteVertsEdges_le H_2 K_star)) (hH2_deg2 v)
  have h1 : tau1_out ≤ tau1 := tauK_mono_subgraph (deleteVertsEdges_le H_2 K_star) 1
  have h2 : tau1_out ≤ nu_out := deg_le_two_tauK1_le_matchingNum hHout_deg2
  have h3 : nu_out + tau1_out ≤ H_out.edgeSet.ncard := matchingNum_add_tauK_one_le_edges H_out
  have h4 : H_out.edgeSet.ncard ≤ nu_out + 2 * tau1_out := deg_le_two_e_le_nu_add_two_tau1 hHout_deg2
  have he : H_out.edgeSet.ncard + b2 = e := Hout_edges_add_bdry
  exact ⟨h1, h2, by linarith only [h3, he], by linarith only [h4, he]⟩
theorem sub3b_ET_RV1_RH_bounds {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {K_star X : Finset (Fin N)} (hK : OddDegDComp G D K_star)
    {Us : ℕ → Finset (Fin N)}
    (hUs_deg : ∀ h ∈ Finset.Icc 3 (D - 1), ∀ v : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us h)).degree v ≤ h - 1)
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hb2 : b[0]'(isValidSeq_length_pos hb) = 2)
    (hArr : Arrows G (starForestL a) (starForestL b))
    (hsp_pos : K_star.card / 2 + X.card < a.length)
    {T : Finset ℕ} (hT_sub : T ⊆ Finset.Icc 3 (D - 1))
    (hET_pos : 1 ≤ ∑ h ∈ T, (countGe a h - 1 - X.card - (Us h).card)) :
    let w := K_star.card / 2; let r := X.card; let U := (Us 3).card
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)
    let e := H_2.edgeSet.ncard; let nu := matchingNum H_2; let tau1 := tauK H_2 1
    let sp := a.length - (w + r); let t := b.length
    let E_T := ∑ h ∈ T, (countGe a h - 1 - r - (Us h).card)
    (2 * sp + 2 * t + E_T + 2 * tau1 ≤ 2 * U + 2 * e + 1) ∧
    (2 * sp + 2 * t + E_T ≤ 2 * U + 2 * nu + 3) ∧
    (2 * sp + E_T + 1 ≤ 2 * U + 2 * tau1) := by
  intro w r U H_2 e nu tau1 sp t E_T
  have hH2_deg2 : ∀ v : Fin N, H_2.degree v ≤ 2 :=
    hUs_deg 3 (Finset.mem_Icc.mpr ⟨le_rfl, by clear * - hD; omega⟩)
  have hsp_eq : sp + w + r = a.length := by
    have : sp + (w + r) = a.length := Nat.sub_add_cancel (le_of_lt hsp_pos)
    linarith only [this]
  set q := sp + E_T / 2
  set q_U := min q U
  set q_H := q - q_U
  have hqH_le : q_H ≤ nu := by
    by_contra hgt; push Not at hgt
    rcases hArr G le_rfl with ⟨⟨cA⟩⟩ | ⟨⟨cB⟩⟩
    · have hcov : ∀ x y, G.Adj x y → (x ∈ K_star ∧ y ∈ K_star) ∨ x ∈ X ∪ Us 3 ∨ y ∈ X ∪ Us 3 ∨ H_2.Adj x y :=
        fun x y hGxy => by
          by_cases hK' : x ∈ K_star ∧ y ∈ K_star; exact Or.inl hK'
          by_cases hx : x ∈ X ∪ Us 3; exact Or.inr (Or.inl hx)
          by_cases hy : y ∈ X ∪ Us 3; exact Or.inr (Or.inr (Or.inl hy))
          exact Or.inr (Or.inr (Or.inr ⟨⟨⟨hGxy, fun h => hK' ⟨h.1, h.2.1⟩⟩,
            fun h => hx (Finset.mem_union_left _ h), fun h => hy (Finset.mem_union_left _ h)⟩,
            fun h => hx (Finset.mem_union_right _ h), fun h => hy (Finset.mem_union_right _ h)⟩))
      have hbd := red_Kstar_SR_RH_ET_bound hD hK hUs_deg le_rfl hH2_deg2 hcov ha cA hT_sub hET_pos
      change 2 * a.length + E_T + 2 ≤ 2 * w + 2 * (X ∪ Us 3).card + 2 * nu at hbd
      have hcu : (X ∪ Us 3).card ≤ r + U := Finset.card_union_le X (Us 3)
      have hqU_eq : q_U = U := Nat.min_eq_right (by clear * - hgt; omega)
      clear * - hbd hcu hsp_eq hgt hqU_eq; omega
    · rw [sdiff_self] at cB
      have hb0 : 1 ≤ b[(⟨0, isValidSeq_length_pos hb⟩ : Fin b.length)] := isValidSeq_pos hb _
      exact cB.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun i => b[i])
        ⟨0, isValidSeq_length_pos hb⟩ ⟨0, hb0⟩)
  obtain ⟨U_R, hUR_sub, hUR_card⟩ := Finset.exists_subset_card_eq (show q_U ≤ (Us 3).card from Nat.min_le_right ..)
  have hRH_gen : ∀ R_H : SimpleGraph (Fin N), R_H ≤ H_2 → matchingNum R_H ≤ q_H →
      t ≤ (U - q_U) + matchingNum (H_2 \ R_H) := by
    intro R_H hRH_le hRH_nu
    have hRH_deg2 : ∀ v : Fin N, R_H.degree v ≤ 2 := fun v => le_trans (degree_le_of_le hRH_le) (hH2_deg2 v)
    let R : SimpleGraph (Fin N) :=
      { Adj := fun x y => G.Adj x y ∧ ((x ∈ K_star ∧ y ∈ K_star) ∨ x ∈ X ∪ U_R ∨ y ∈ X ∪ U_R ∨ R_H.Adj x y)
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨a1, a2⟩ => Or.inl ⟨a2, a1⟩)
          (fun h => h.elim (fun h3 => Or.inr (Or.inr (Or.inl h3)))
            (fun h => h.elim (fun h3 => Or.inr (Or.inl h3)) (fun h3 => Or.inr (Or.inr (Or.inr h3.symm)))))⟩⟩
        loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
    obtain ⟨cB⟩ : Nonempty ((starForestL b).Copy (G \ R)) := by
      rcases hArr R (fun _ _ h => h.1) with ⟨⟨cA⟩⟩ | hblue
      · exfalso
        have hbd := red_Kstar_SR_RH_ET_bound (R := R) hD hK hUs_deg (fun _ _ h => h.1) hRH_deg2
          (fun _ _ h => h.2) ha cA hT_sub hET_pos
        change 2 * a.length + E_T + 2 ≤ 2 * w + 2 * (X ∪ U_R).card + 2 * matchingNum R_H at hbd
        have hcu : (X ∪ U_R).card ≤ r + q_U := by
          have := Finset.card_union_le X U_R; change (X ∪ U_R).card ≤ r + U_R.card at this
          linarith only [this, hUR_card]
        clear * - hbd hcu hsp_eq hRH_nu; omega
      · exact hblue
    have hB_cov : ∀ x y, (G \ R).Adj x y → (false = true ∧ x ∈ K_star ∧ y ∈ K_star) ∨
        x ∈ Us 3 \ U_R ∨ y ∈ Us 3 \ U_R ∨ (H_2 \ R_H).Adj x y := fun x y ⟨hGxy, hnotR⟩ => by
      by_contra hno; push Not at hno; rcases hno with ⟨_, hxU, hyU, hnotH⟩
      have hnotK : ¬ (x ∈ K_star ∧ y ∈ K_star) := fun h => hnotR ⟨hGxy, Or.inl h⟩
      have hxX : x ∉ X := fun h => hnotR ⟨hGxy, Or.inr (Or.inl (Finset.mem_union_left _ h))⟩
      have hyX : y ∉ X := fun h => hnotR ⟨hGxy, Or.inr (Or.inr (Or.inl (Finset.mem_union_left _ h)))⟩
      have hxUR : x ∉ U_R := fun h => hnotR ⟨hGxy, Or.inr (Or.inl (Finset.mem_union_right _ h))⟩
      have hyUR : y ∉ U_R := fun h => hnotR ⟨hGxy, Or.inr (Or.inr (Or.inl (Finset.mem_union_right _ h)))⟩
      have hxU' : x ∉ Us 3 := fun h => hxU (Finset.mem_sdiff.mpr ⟨h, hxUR⟩)
      have hyU' : y ∉ Us 3 := fun h => hyU (Finset.mem_sdiff.mpr ⟨h, hyUR⟩)
      exact hnotH ⟨⟨⟨⟨hGxy, fun h => hnotK ⟨h.1, h.2.1⟩⟩, hxX, hyX⟩, hxU', hyU'⟩,
        fun hRH => hnotR ⟨hGxy, Or.inr (Or.inr (Or.inr hRH))⟩⟩
    have hb_le := starForest_len_le_cover_matching false hB_cov hb cB
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hb_le
    have hUsdiff : (Us 3 \ U_R).card = U - q_U := by rw [Finset.card_sdiff_of_subset hUR_sub, hUR_card]
    rw [hUsdiff] at hb_le; exact hb_le
  have hbd1 : 2 * sp + 2 * t + E_T + 2 * tau1 ≤ 2 * U + 2 * e + 1 := by
    obtain ⟨R_H, hRH_le, hRH_nu, hRH_bd⟩ := deg_le_two_subgraph_remove H_2 hH2_deg2 q_H
    rw [Nat.min_eq_left hqH_le] at hRH_bd
    have ht_le := hRH_gen R_H hRH_le hRH_nu
    have hq_add : q_U + q_H = q := Nat.add_sub_of_le (Nat.min_le_left ..)
    have hU_ge : q_U ≤ U := Nat.min_le_right ..
    clear * - ht_le hRH_bd hq_add hU_ge; omega
  have hbd2 : 2 * sp + 2 * t + E_T ≤ 2 * U + 2 * nu + 3 := by
    obtain ⟨R_H, hRH_le, hRH_nu, hRH_bd⟩ := deg_le_two_nu_split_succ H_2 hH2_deg2 q_H
    rw [Nat.min_eq_left hqH_le] at hRH_bd
    have ht_le := hRH_gen R_H hRH_le hRH_nu
    have hq_add : q_U + q_H = q := Nat.add_sub_of_le (Nat.min_le_left ..)
    have hU_ge : q_U ≤ U := Nat.min_le_right ..
    clear * - ht_le hRH_bd hq_add hU_ge; omega
  have hbd3 : 2 * sp + E_T + 1 ≤ 2 * U + 2 * tau1 := by
    have htau_ne : {k : ℕ | ∃ W : Finset (Fin N), W.card = k ∧ HasABColoring (deleteVertsEdges H_2 W) 1 0}.Nonempty := by
      refine ⟨N, Finset.univ, by simp, (hasABColoring_zero_iff _ 1).mpr (fun v => ?_)⟩
      have h0 : (deleteVertsEdges H_2 Finset.univ).degree v = 0 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro u hu; rw [SimpleGraph.mem_neighborFinset] at hu; exact hu.2.1 (Finset.mem_univ v)
      linarith only [h0]
    obtain ⟨V_1, hV1_card, hV1_col⟩ := Nat.sInf_mem htau_ne
    change V_1.card = tau1 at hV1_card
    have hV1_deg1 : ∀ v : Fin N, (deleteVertsEdges H_2 V_1).degree v ≤ 1 :=
      (hasABColoring_zero_iff (deleteVertsEdges H_2 V_1) 1).mp hV1_col
    set S_V1 := X ∪ Us 3 ∪ V_1
    let R_V1 : SimpleGraph (Fin N) :=
      { Adj := fun x y => G.Adj x y ∧ ((x ∈ K_star ∧ y ∈ K_star) ∨ x ∈ S_V1 ∨ y ∈ S_V1)
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨a1, a2⟩ => Or.inl ⟨a2, a1⟩)
          (fun h => h.elim (fun h3 => Or.inr (Or.inr h3)) (fun h3 => Or.inr (Or.inl h3)))⟩⟩
        loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
    obtain ⟨cA⟩ : Nonempty ((starForestL a).Copy R_V1) := by
      rcases hArr R_V1 (fun _ _ h => h.1) with hred | ⟨⟨cB⟩⟩
      · exact hred
      · exfalso
        have hGR_le : G \ R_V1 ≤ deleteVertsEdges H_2 V_1 := fun x y ⟨hGxy, hnotR⟩ => by
          have hnotK : ¬ (x ∈ K_star ∧ y ∈ K_star) := fun h => hnotR ⟨hGxy, Or.inl h⟩
          have hxS : x ∉ S_V1 := fun h => hnotR ⟨hGxy, Or.inr (Or.inl h)⟩
          have hyS : y ∉ S_V1 := fun h => hnotR ⟨hGxy, Or.inr (Or.inr h)⟩
          exact ⟨⟨⟨⟨hGxy, fun h => hnotK ⟨h.1, h.2.1⟩⟩,
            fun h => hxS (Finset.mem_union_left _ (Finset.mem_union_left _ h)),
            fun h => hyS (Finset.mem_union_left _ (Finset.mem_union_left _ h))⟩,
            fun h => hxS (Finset.mem_union_left _ (Finset.mem_union_right _ h)),
            fun h => hyS (Finset.mem_union_left _ (Finset.mem_union_right _ h))⟩,
            fun h => hxS (Finset.mem_union_right _ h), fun h => hyS (Finset.mem_union_right _ h)⟩
        let i0 : Fin b.length := ⟨0, isValidSeq_length_pos hb⟩
        have hb0_ge2 : 2 ≤ b[i0] := by change 2 ≤ b[0]'(isValidSeq_length_pos hb); rw [hb2]
        have hdeg_ge2 : 2 ≤ (G \ R_V1).degree (cB ⟨i0, 0⟩) := by
          let S_l : Finset (Fin b[i0]) := Finset.univ
          have hsub : S_l.image (fun l => cB ⟨i0, l.succ⟩) ⊆ (G \ R_V1).neighborFinset (cB ⟨i0, 0⟩) := by
            intro u hu; rcases Finset.mem_image.mp hu with ⟨l, _, rfl⟩
            exact (mem_neighborFinset ..).mpr (cB.toHom.map_rel
              (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i0 l))
          have hinj : Function.Injective (fun l : Fin b[i0] => cB ⟨i0, l.succ⟩) := fun l₁ l₂ h =>
            Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective h)).2)
          have hc := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
            SimpleGraph.card_neighborFinset_eq_degree] at hc
          linarith only [hc, hb0_ge2]
        have hdeg_le1 := le_trans (degree_le_of_le hGR_le) (hV1_deg1 (cB ⟨i0, 0⟩))
        linarith only [hdeg_ge2, hdeg_le1]
    have hbot_nu : matchingNum (⊥ : SimpleGraph (Fin N)) = 0 := by
      obtain ⟨M, hMle, _, hMc⟩ := hasMatchingOfSize_matchingNum (⊥ : SimpleGraph (Fin N))
      have := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hMle) (Set.toFinite _)
      rw [hMc, SimpleGraph.edgeSet_bot, Set.ncard_empty] at this; omega
    have hbd := red_Kstar_SR_RH_ET_bound (R := R_V1) (R_H := ⊥) hD hK hUs_deg
      (fun _ _ h => h.1)
      (fun v => by convert (show (⊥ : SimpleGraph (Fin N)).degree v ≤ 2 by simp))
      (fun _ _ h => by rcases h.2 with h1 | h2 | h3; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr (Or.inl h3)))
      ha cA hT_sub hET_pos
    rw [hbot_nu] at hbd
    have hSV1_le : S_V1.card ≤ r + U + tau1 := by
      have h1 := Finset.card_union_le (X ∪ Us 3) V_1
      have h2 := Finset.card_union_le X (Us 3)
      change S_V1.card ≤ (X ∪ Us 3).card + V_1.card at h1
      change (X ∪ Us 3).card ≤ r + U at h2
      linarith only [h1, h2, hV1_card]
    change 2 * a.length + E_T + 2 ≤ 2 * w + 2 * S_V1.card + 2 * 0 at hbd
    linarith only [hbd, hSV1_le, hsp_eq]
  exact ⟨hbd1, hbd2, hbd3⟩
end Erdos561
end Mod284
section Mod285
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
def starCoverLU {N : ℕ} (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) : SimpleGraph (Fin N) where
  Adj x y := G.Adj x y ∧ (x ∈ S ∨ y ∈ S)
  symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩
private lemma arrows_swap_lu {N : ℕ} {α β : Type*} {G : SimpleGraph (Fin N)}
    {F₁ : SimpleGraph α} {F₂ : SimpleGraph β}
    (h : Arrows G F₁ F₂) : Arrows G F₂ F₁ := fun R hR => by
  rcases h (G \ R) sdiff_le with h1 | h2
  · exact Or.inr h1
  · left
    have hEq : G \ (G \ R) = R := by
      ext x y; simp only [sdiff_adj]
      exact ⟨fun ⟨h1, h2⟩ => by by_contra hn; exact h2 ⟨h1, hn⟩, fun hr => ⟨hR hr, fun ⟨_, hn⟩ => hn hr⟩⟩
    rwa [hEq] at h2
private lemma lu_edge_cov {N : ℕ} {G : SimpleGraph (Fin N)} {K_star X U' : Finset (Fin N)}
    (x y : Fin N) (h : (G \ starCoverLU G (X ∪ U')).Adj x y) :
    (x ∈ K_star ∧ y ∈ K_star) ∨ (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U').Adj x y := by
  rcases h with ⟨hGxy, hnotR⟩
  by_cases hKK : x ∈ K_star ∧ y ∈ K_star; exact Or.inl hKK
  exact Or.inr ⟨⟨⟨hGxy, fun h => hKK ⟨h.1, h.2.1⟩⟩,
    fun h => hnotR ⟨hGxy, Or.inl (Finset.mem_union_left _ h)⟩,
    fun h => hnotR ⟨hGxy, Or.inr (Finset.mem_union_left _ h)⟩⟩,
    fun h => hnotR ⟨hGxy, Or.inl (Finset.mem_union_right _ h)⟩,
    fun h => hnotR ⟨hGxy, Or.inr (Finset.mem_union_right _ h)⟩⟩
private lemma star_deg_le_of_adj {N : ℕ} {G' H' : SimpleGraph (Fin N)}
    {a : List ℕ} (c : (starForestL a).Copy G') (i : Fin a.length)
    (hadj : ∀ l : Fin a[i], H'.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩)) :
    a[i] ≤ H'.degree (c ⟨i, 0⟩) := by
  have hsub : (Finset.univ : Finset (Fin a[i])).image (fun l => c ⟨i, l.succ⟩) ⊆
      H'.neighborFinset (c ⟨i, 0⟩) := fun v hv => by
    rcases Finset.mem_image.mp hv with ⟨l, _, rfl⟩; exact (H'.mem_neighborFinset ..).mpr (hadj l)
  have hinj : Function.Injective (fun l : Fin a[i] => c ⟨i, l.succ⟩) := fun l₁ l₂ h =>
    Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
  have hc := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
    SimpleGraph.card_neighborFinset_eq_degree] at hc
private lemma starForest_inter_sum_le {N : ℕ} {G' : SimpleGraph (Fin N)}
    {a : List ℕ} (c : (starForestL a).Copy G') (W : Finset (Fin N)) :
    ∑ i : Fin a.length, (((Finset.univ : Finset (Fin (a[i] + 1))).image (fun l => c ⟨i, l⟩)) ∩ W).card ≤ W.card := by
  have hdisj : ∀ i j : Fin a.length, i ≠ j →
      Disjoint ((Finset.univ : Finset (Fin (a[i] + 1))).image (fun l => c ⟨i, l⟩))
        ((Finset.univ : Finset (Fin (a[j] + 1))).image (fun l => c ⟨j, l⟩)) := fun i j hij =>
    Finset.disjoint_left.mpr (fun u hu1 hu2 => by
      rcases Finset.mem_image.mp hu1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hu2 with ⟨_, _, hEq⟩
      exact hij (congrArg Sigma.fst (c.injective hEq)).symm)
  rw [← Finset.card_biUnion (fun i _ j _ hij =>
    Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hdisj i j hij))]
  exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
private lemma starForest_bdry_sum_le {N : ℕ} {G' H' : SimpleGraph (Fin N)}
    {K_star : Finset (Fin N)} {a : List ℕ} (c : (starForestL a).Copy G') :
    ∑ i : Fin a.length,
      (((Finset.univ : Finset (Fin a[i])).image (fun l => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩))).filter
        (fun e => e ∈ H'.edgeSet ∧ ∃ v ∈ K_star, v ∈ e)).card ≤
      bdryEdgeCount H' K_star := by
  let starV : Fin a.length → Finset (Fin N) := fun i =>
    (Finset.univ : Finset (Fin (a[i] + 1))).image (fun l => c ⟨i, l⟩)
  have hSV_disj : ∀ i j : Fin a.length, i ≠ j → Disjoint (starV i) (starV j) := fun i j hij =>
    Finset.disjoint_left.mpr (fun u hu1 hu2 => by
      rcases Finset.mem_image.mp hu1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hu2 with ⟨_, _, hEq⟩
      exact hij (congrArg Sigma.fst (c.injective hEq)).symm)
  let E_b : Fin a.length → Finset (Sym2 (Fin N)) := fun i =>
    ((Finset.univ : Finset (Fin a[i])).image (fun l => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩))).filter
      (fun e => e ∈ H'.edgeSet ∧ ∃ v ∈ K_star, v ∈ e)
  have hdisj : ((Finset.univ : Finset (Fin a.length)) : Set (Fin a.length)).PairwiseDisjoint E_b := fun i _ j _ hij => by
    rw [Function.onFun, Finset.disjoint_left]; intro e hei hej
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hei).1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hej).1 with ⟨lj, _, hEq⟩
    have hm1 : c ⟨i, 0⟩ ∈ starV i := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
    have hm2 : c ⟨i, 0⟩ ∈ starV j := by
      rcases Sym2.eq_iff.mp hEq.symm with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [h1]; exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
      · rw [h1]; exact Finset.mem_image.mpr ⟨lj.succ, Finset.mem_univ _, rfl⟩
    exact Finset.disjoint_left.mp (hSV_disj i j hij) hm1 hm2
  rw [← Finset.card_biUnion hdisj]; unfold bdryEdgeCount
  exact Finset.card_le_card (Finset.biUnion_subset.mpr fun i _ e he => by
    have h2 := (Finset.mem_filter.mp he).2; exact Finset.mem_filter.mpr ⟨H'.mem_edgeFinset.mpr h2.1, h2.2⟩)
private lemma star_center_K_pt {N : ℕ} {G G' : SimpleGraph (Fin N)} (hG'le : G' ≤ G)
    {K_star : Finset (Fin N)} {a : List ℕ} (c : (starForestL a).Copy G')
    (i : Fin a.length) (hc0K : c ⟨i, 0⟩ ∈ K_star) :
    a[i] + 1 ≤ (((Finset.univ : Finset (Fin (a[i] + 1))).image (fun l => c ⟨i, l⟩)) ∩ K_star).card +
      (((Finset.univ : Finset (Fin a[i])).image (fun l => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩))).filter
        (fun e => e ∈ (delIntEdges G K_star).edgeSet ∧ ∃ v ∈ K_star, v ∈ e)).card := by
  let L_K := (Finset.univ : Finset (Fin a[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K_star)
  let L_nK := (Finset.univ : Finset (Fin a[i])).filter (fun l => c ⟨i, l.succ⟩ ∉ K_star)
  have hinj : Function.Injective (fun l : Fin a[i] => c ⟨i, l.succ⟩) := fun l₁ l₂ h =>
    Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
  have hLK : L_K.card + 1 ≤ (((Finset.univ : Finset (Fin (a[i] + 1))).image (fun l => c ⟨i, l⟩)) ∩ K_star).card := by
    have hsub : insert (c ⟨i, 0⟩) (L_K.image (fun l => c ⟨i, l.succ⟩)) ⊆
        ((Finset.univ : Finset (Fin (a[i] + 1))).image (fun l => c ⟨i, l⟩)) ∩ K_star := fun v hv => by
      rcases Finset.mem_insert.mp hv with rfl | hv2
      · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hc0K⟩
      · rcases Finset.mem_image.mp hv2 with ⟨l, hl, rfl⟩
        exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩, (Finset.mem_filter.mp hl).2⟩
    have hnot0 : c ⟨i, 0⟩ ∉ L_K.image (fun l => c ⟨i, l.succ⟩) := fun hm => by
      rcases Finset.mem_image.mp hm with ⟨l, _, hEq⟩
      exact Fin.succ_ne_zero l (eq_of_heq (Sigma.ext_iff.mp (c.injective hEq)).2)
    have hc := Finset.card_le_card hsub
    rwa [Finset.card_insert_of_notMem hnot0, Finset.card_image_of_injective _ hinj] at hc
  let E_b := ((Finset.univ : Finset (Fin a[i])).image (fun l => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩))).filter
    (fun e => e ∈ (delIntEdges G K_star).edgeSet ∧ ∃ v ∈ K_star, v ∈ e)
  have hLnK : L_nK.card ≤ E_b.card := by
    have hsub : L_nK.image (fun l => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩)) ⊆ E_b := fun e he => by
      rcases Finset.mem_image.mp he with ⟨l, hl, rfl⟩
      have hadj := hG'le (c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l))
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩,
        ⟨hadj, fun h => (Finset.mem_filter.mp hl).2 h.2.1⟩, c ⟨i, 0⟩, hc0K, Sym2.mem_mk_left ..⟩
    have hinjE : Function.Injective (fun l : Fin a[i] => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩)) := fun l₁ l₂ hEq => by
      rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hinj h2
      · exact absurd (eq_of_heq (Sigma.ext_iff.mp (c.injective h1)).2).symm (Fin.succ_ne_zero l₂)
    have hc := Finset.card_le_card hsub; rwa [Finset.card_image_of_injective _ hinjE] at hc
  have hpart : L_K.card + L_nK.card = a[i] := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin a[i])))
      (p := fun l => c ⟨i, l.succ⟩ ∈ K_star)
    rwa [Finset.card_univ, Fintype.card_fin] at this
  change L_nK.card ≤ _ at hLnK
  linarith only [hLK, hLnK, hpart]
private lemma lu_IK3_sum_lb {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {K_star X U' : Finset (Fin N)}
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdges G K_star) X).degree v ≤ D - 1)
    {Us : ℕ → Finset (Fin N)}
    (hUs_deg : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X)
        (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1)
    {a : List ℕ} (ha : IsValidSeq a) (haD : a[0]'(isValidSeq_length_pos ha) = D)
    (c : (starForestL a).Copy (G \ starCoverLU G (X ∪ U')))
    {T_A : Finset ℕ} (hTA_sub : T_A ⊆ Finset.Icc 3 (D - 1)) (hTA_ne : T_A.Nonempty)
    (hTA_gt : ∀ h ∈ T_A, 1 + X.card + (Us h).card < countGe a h) :
    let I_K := (Finset.univ : Finset (Fin a.length)).filter (fun i => c ⟨i, 0⟩ ∈ K_star)
    let I_K3 := I_K.filter (fun i => 3 ≤ a[i])
    (X.card + 2 ≤ I_K3.card) ∧
    ((∑ h ∈ T_A, (countGe a h - 1 - X.card - (Us h).card)) + X.card + (D - 2) ≤
      ∑ i ∈ I_K3, (a[i] - 2)) := by
  intro I_K I_K3
  set H := deleteVertsEdges (delIntEdges G K_star) X
  let starV : Fin a.length → Finset (Fin N) := fun i =>
    (Finset.univ : Finset (Fin (a[i] + 1))).image (fun l => c ⟨i, l⟩)
  have hR_cov := @lu_edge_cov N G K_star X U'
  have ha_leD : ∀ i : Fin a.length, a[i] ≤ D := fun i => by
    have h1 := isValidSeq_antitone ha (show (⟨0, isValidSeq_length_pos ha⟩ : Fin a.length) ≤ i from Fin.mk_le_mk.mpr (Nat.zero_le _))
    change a[i] ≤ a[0]'(isValidSeq_length_pos ha) at h1; linarith only [h1, haD]
  have h0_IK : (⟨0, isValidSeq_length_pos ha⟩ : Fin a.length) ∈ I_K := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra hnotK
    let i0 : Fin a.length := ⟨0, isValidSeq_length_pos ha⟩
    have hc := star_deg_le_of_adj (H' := H) c i0 (fun l => by
      rcases hR_cov _ _ (c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i0 l)) with hKK | hHU
      · exact absurd hKK.1 hnotK
      · exact hHU.1)
    have hdeg := hHdeg (c ⟨i0, 0⟩); have hai0 : a[i0] = D := haD; clear * - hc hdeg hai0 hD; omega
  have hlayer_IK : ∀ h ∈ Finset.Icc 3 (D - 1), countGe a h - (Us h).card ≤ (I_K.filter (fun i => h ≤ a[i])).card := by
    intro h hh
    let A := (Finset.univ : Finset (Fin a.length)).filter (fun i => h ≤ a[i])
    let A_in := A.filter (fun i => c ⟨i, 0⟩ ∈ K_star)
    let A_out := A.filter (fun i => c ⟨i, 0⟩ ∉ K_star)
    have hA_card : A.card = countGe a h := (countGe_eq_card_fin a h).symm
    have hA_part : A_in.card + A_out.card = A.card := Finset.card_filter_add_card_filter_not _
    have hA_in_eq : A_in = I_K.filter (fun i => h ≤ a[i]) := by ext i; simp [A_in, A, I_K, and_comm]
    have hA_out_le : A_out.card ≤ (Us h).card := by
      have hhit : ∀ i ∈ A_out, 1 ≤ (starV i ∩ Us h).card := fun i hi => by
        rcases Finset.mem_filter.mp hi with ⟨hiA, hnotK⟩
        have hhi : h ≤ a[i] := (Finset.mem_filter.mp hiA).2
        by_contra hlt; push Not at hlt
        have hdisj : Disjoint (starV i) (Us h) := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by clear * - hlt; omega))
        have hc := star_deg_le_of_adj (H' := deleteVertsEdges H (Us h)) c i (fun l => by
          rcases hR_cov _ _ (c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)) with hKK | hHU
          · exact absurd hKK.1 hnotK
          · exact ⟨hHU.1, Finset.disjoint_left.mp hdisj (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩),
              Finset.disjoint_left.mp hdisj (Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩)⟩)
        have hdeg := hUs_deg h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; clear * - this; omega⟩) (c ⟨i, 0⟩)
        rw [if_pos (Finset.mem_Icc.mp hh).2] at hdeg
        have hh3 : 3 ≤ h := (Finset.mem_Icc.mp hh).1; clear * - hc hdeg hhi hh3; omega
      have h1 : A_out.card ≤ ∑ i ∈ A_out, (starV i ∩ Us h).card := by
        calc A_out.card = ∑ _i ∈ A_out, 1 := by simp
          _ ≤ ∑ i ∈ A_out, (starV i ∩ Us h).card := Finset.sum_le_sum hhit
      exact le_trans h1 (le_trans (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)) (starForest_inter_sum_le c (Us h)))
    rw [← hA_in_eq]; clear * - hA_card hA_part hA_out_le; omega
  constructor
  · obtain ⟨h0, hh0⟩ := hTA_ne
    have h1 := hlayer_IK h0 (hTA_sub hh0); have h2 := hTA_gt h0 hh0
    have h3 := Finset.card_le_card (show I_K.filter (fun i => h0 ≤ a[i]) ⊆ I_K3 from fun i hi => by
      rcases Finset.mem_filter.mp hi with ⟨hiK, hhi⟩
      exact Finset.mem_filter.mpr ⟨hiK, le_trans (Finset.mem_Icc.mp (hTA_sub hh0)).1 hhi⟩)
    clear * - h1 h2 h3; omega
  · have hswap : ∑ i ∈ I_K3, (a[i] - 2) = ∑ h ∈ Finset.Icc 3 D, (I_K.filter (fun i => h ≤ a[i])).card := by
      have h1 : ∀ i ∈ I_K3, a[i] - 2 = ((Finset.Icc 3 D).filter (fun h => h ≤ a[i])).card := fun i hi => by
        have h3 : 3 ≤ a[i] := (Finset.mem_filter.mp hi).2; have hle := ha_leD i
        have hfeq : (Finset.Icc 3 D).filter (fun h => h ≤ a[i]) = Finset.Icc 3 a[i] := by
          ext h; simp only [Finset.mem_filter, Finset.mem_Icc]; clear * - hle; omega
        rw [hfeq, Nat.card_Icc]; clear * - h3; omega
      rw [Finset.sum_congr rfl h1]; simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun h hh => ?_)
      have h3 : 3 ≤ h := (Finset.mem_Icc.mp hh).1
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      apply congrArg Finset.card; ext i; simp only [Finset.mem_filter, I_K3]
      exact ⟨fun ⟨⟨hi, _⟩, hhi⟩ => ⟨hi, hhi⟩, fun ⟨hi, hhi⟩ => ⟨⟨hi, le_trans h3 hhi⟩, hhi⟩⟩
    rw [hswap]
    have hTA_Icc : T_A ⊆ Finset.Icc 3 D := fun h hh =>
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hTA_sub hh)).1, by have := (Finset.mem_Icc.mp (hTA_sub hh)).2; clear * - this; omega⟩
    rw [← Finset.sum_sdiff hTA_Icc]
    have hpart1 : (∑ h ∈ T_A, (countGe a h - 1 - X.card - (Us h).card)) + T_A.card * (1 + X.card) ≤
        ∑ h ∈ T_A, (I_K.filter (fun i => h ≤ a[i])).card := by
      have h1 : (∑ h ∈ T_A, (countGe a h - 1 - X.card - (Us h).card)) + T_A.card * (1 + X.card) =
          ∑ h ∈ T_A, ((countGe a h - 1 - X.card - (Us h).card) + (1 + X.card)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      rw [h1]
      exact Finset.sum_le_sum (fun h hh => by have hlb := hlayer_IK h (hTA_sub hh); have hgt := hTA_gt h hh; clear * - hlb hgt; omega)
    have hpart2 : (Finset.Icc 3 D \ T_A).card ≤ ∑ h ∈ Finset.Icc 3 D \ T_A, (I_K.filter (fun i => h ≤ a[i])).card := by
      calc (Finset.Icc 3 D \ T_A).card = ∑ _h ∈ Finset.Icc 3 D \ T_A, 1 := by simp
        _ ≤ ∑ h ∈ Finset.Icc 3 D \ T_A, (I_K.filter (fun i => h ≤ a[i])).card := Finset.sum_le_sum (fun h hh => by
            refine Finset.card_pos.mpr ⟨⟨0, isValidSeq_length_pos ha⟩, Finset.mem_filter.mpr ⟨h0_IK, ?_⟩⟩
            have hleD : h ≤ D := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hh).1).2
            change h ≤ a[0]'(isValidSeq_length_pos ha); linarith only [hleD, haD])
    have hsdiff : (Finset.Icc 3 D \ T_A).card + T_A.card = D - 2 := by
      rw [Finset.card_sdiff_of_subset hTA_Icc, Nat.card_Icc]
      have hTA_le : T_A.card ≤ D + 1 - 3 := by have := Finset.card_le_card hTA_Icc; rwa [Nat.card_Icc] at this
      clear * - hTA_le hD; omega
    have hmul : T_A.card + X.card ≤ T_A.card * (1 + X.card) := by
      have : T_A.card * (1 + X.card) = T_A.card + T_A.card * X.card := by ring
      have hr : X.card ≤ T_A.card * X.card := Nat.le_mul_of_pos_left X.card (Finset.card_pos.mpr hTA_ne)
      linarith only [this, hr]
    clear * - hpart1 hpart2 hsdiff hmul; omega
private lemma lu_3c2_bound {N D : ℕ} {G : SimpleGraph (Fin N)}
    {K_star X U' U3 : Finset (Fin N)} (hK : OddDegDComp G D K_star)
    {a : List ℕ} (c : (starForestL a).Copy (G \ starCoverLU G (X ∪ U'))) :
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U3
    let H_out := deleteVertsEdges H_2 K_star
    let I_K3 := ((Finset.univ : Finset (Fin a.length)).filter (fun i => c ⟨i, 0⟩ ∈ K_star)).filter (fun i => 3 ≤ a[i])
    3 * countGe a 2 + ∑ i ∈ I_K3, (a[i] - 2) ≤
      K_star.card + 3 * (U3 \ U').card + 3 * tauK H_out 1 + bdryEdgeCount H_2 K_star + bdryDef G D K_star := by
  intro H_2 H_out I_K3
  set H := deleteVertsEdges (delIntEdges G K_star) X
  set U_rem := U3 \ U'
  have hR_cov := @lu_edge_cov N G K_star X U'
  have htau_ne : {k : ℕ | ∃ W : Finset (Fin N), W.card = k ∧ HasABColoring (deleteVertsEdges H_out W) 1 0}.Nonempty := by
    refine ⟨N, Finset.univ, by simp, (hasABColoring_zero_iff _ 1).mpr (fun v => ?_)⟩
    have h0 : (deleteVertsEdges H_out Finset.univ).degree v = 0 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u hu; rw [SimpleGraph.mem_neighborFinset] at hu; exact hu.2.1 (Finset.mem_univ v)
    linarith only [h0]
  obtain ⟨V_1, hV1_card, hV1_col⟩ := Nat.sInf_mem htau_ne
  have hV1_deg1 : ∀ v : Fin N, (deleteVertsEdges H_out V_1).degree v ≤ 1 :=
    (hasABColoring_zero_iff (deleteVertsEdges H_out V_1) 1).mp hV1_col
  let starV : Fin a.length → Finset (Fin N) := fun i =>
    (Finset.univ : Finset (Fin (a[i] + 1))).image (fun l => c ⟨i, l⟩)
  let I_K := (Finset.univ : Finset (Fin a.length)).filter (fun i => c ⟨i, 0⟩ ∈ K_star)
  let I_2 := (Finset.univ : Finset (Fin a.length)).filter (fun i => 2 ≤ a[i])
  let E_bdef : Fin a.length → Finset (Sym2 (Fin N)) := fun i =>
    ((Finset.univ : Finset (Fin a[i])).image (fun l => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩))).filter
      (fun e => e ∈ (delIntEdges G K_star).edgeSet ∧ ∃ v ∈ K_star, v ∈ e)
  let E_b2 : Fin a.length → Finset (Sym2 (Fin N)) := fun i =>
    ((Finset.univ : Finset (Fin a[i])).image (fun l => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩))).filter
      (fun e => e ∈ H_2.edgeSet ∧ ∃ v ∈ K_star, v ∈ e)
  have hpt2 : ∀ i ∈ I_2, 3 + (if i ∈ I_K ∧ 3 ≤ a[i] then a[i] - 2 else 0) ≤
      (starV i ∩ K_star).card + 3 * (starV i ∩ U_rem).card + 3 * (starV i ∩ V_1).card +
        (E_b2 i).card + (E_bdef i).card := fun i hi => by
    have h2 : 2 ≤ a[i] := (Finset.mem_filter.mp hi).2
    by_cases hiK : i ∈ I_K
    · have h1 := star_center_K_pt sdiff_le c i (Finset.mem_filter.mp hiK).2
      change a[i] + 1 ≤ (starV i ∩ K_star).card + (E_bdef i).card at h1
      by_cases h3 : 3 ≤ a[i]
      · rw [if_pos ⟨hiK, h3⟩]; clear * - h1 h3; omega
      · rw [if_neg (fun h => h3 h.2)]; clear * - h1 h2; omega
    · rw [if_neg (fun h => hiK h.1), add_zero]
      by_cases hu : 1 ≤ (starV i ∩ U_rem).card; · clear * - hu; omega
      by_cases hv : 1 ≤ (starV i ∩ V_1).card; · clear * - hv; omega
      push Not at hu hv
      have hdisjU : Disjoint (starV i) U_rem := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by clear * - hu; omega))
      have hdisjV : Disjoint (starV i) V_1 := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by clear * - hv; omega))
      have hnotK : c ⟨i, 0⟩ ∉ K_star := fun h => hiK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hexK : ∃ l : Fin a[i], c ⟨i, l.succ⟩ ∈ K_star := by
        by_contra hno; push Not at hno
        have hc := star_deg_le_of_adj (H' := deleteVertsEdges H_out V_1) c i (fun l => by
          rcases hR_cov _ _ (c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)) with hKK | hHU
          · exact absurd hKK.1 hnotK
          · exact ⟨⟨⟨hHU.1,
              fun h => Finset.disjoint_left.mp hdisjU (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩) (Finset.mem_sdiff.mpr ⟨h, hHU.2.1⟩),
              fun h => Finset.disjoint_left.mp hdisjU (Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩) (Finset.mem_sdiff.mpr ⟨h, hHU.2.2⟩)⟩,
              hnotK, hno l⟩,
              Finset.disjoint_left.mp hdisjV (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩),
              Finset.disjoint_left.mp hdisjV (Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩)⟩)
        have hdeg1 := hV1_deg1 (c ⟨i, 0⟩); clear * - hc hdeg1 h2; omega
      obtain ⟨l, hlK⟩ := hexK
      have hk1 : 1 ≤ (starV i ∩ K_star).card := Finset.card_pos.mpr ⟨c ⟨i, l.succ⟩,
        Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩, hlK⟩⟩
      rcases hR_cov _ _ (c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)) with hKK | hHU
      · exact absurd hKK.1 hnotK
      · have hH2adj : H_2.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := ⟨hHU.1,
          fun h => Finset.disjoint_left.mp hdisjU (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩) (Finset.mem_sdiff.mpr ⟨h, hHU.2.1⟩),
          fun h => Finset.disjoint_left.mp hdisjU (Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩) (Finset.mem_sdiff.mpr ⟨h, hHU.2.2⟩)⟩
        have hb2_1 : 1 ≤ (E_b2 i).card := Finset.card_pos.mpr ⟨s(c ⟨i, 0⟩, c ⟨i, l.succ⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩, hH2adj, c ⟨i, l.succ⟩, hlK, Sym2.mem_mk_right ..⟩⟩
        have hbdef_1 : 1 ≤ (E_bdef i).card := Finset.card_pos.mpr ⟨s(c ⟨i, 0⟩, c ⟨i, l.succ⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩, hH2adj.1.1, c ⟨i, l.succ⟩, hlK, Sym2.mem_mk_right ..⟩⟩
        clear * - hk1 hb2_1 hbdef_1; omega
  have hsum := Finset.sum_le_sum hpt2
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at hsum
  have hI2_card : I_2.card = countGe a 2 := (countGe_eq_card_fin a 2).symm
  have hIK3_eq : ∑ i ∈ I_2, (if i ∈ I_K ∧ 3 ≤ a[i] then a[i] - 2 else 0) = ∑ i ∈ I_K3, (a[i] - 2) := by
    rw [← Finset.sum_filter]; congr 1; ext i
    simp only [Finset.mem_filter, I_2, I_K3, I_K, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, hK', h3⟩ => ⟨hK', h3⟩, fun ⟨hK', h3⟩ => ⟨by clear * - h3; omega, hK', h3⟩⟩
  rw [hI2_card, hIK3_eq] at hsum
  have hK_le := le_trans (Finset.sum_le_univ_sum_of_nonneg (s := I_2) (f := fun i => (starV i ∩ K_star).card) (fun _ => Nat.zero_le _)) (starForest_inter_sum_le c K_star)
  have hU_le := le_trans (Finset.sum_le_univ_sum_of_nonneg (s := I_2) (f := fun i => (starV i ∩ U_rem).card) (fun _ => Nat.zero_le _)) (starForest_inter_sum_le c U_rem)
  have hV_le := le_trans (Finset.sum_le_univ_sum_of_nonneg (s := I_2) (f := fun i => (starV i ∩ V_1).card) (fun _ => Nat.zero_le _)) (starForest_inter_sum_le c V_1)
  have hB2_le := le_trans (Finset.sum_le_univ_sum_of_nonneg (s := I_2) (f := fun i => (E_b2 i).card) (fun _ => Nat.zero_le _)) (starForest_bdry_sum_le (H' := H_2) (K_star := K_star) c)
  have hBd_le := le_trans (Finset.sum_le_univ_sum_of_nonneg (s := I_2) (f := fun i => (E_bdef i).card) (fun _ => Nat.zero_le _)) (starForest_bdry_sum_le (H' := delIntEdges G K_star) (K_star := K_star) c)
  have hbd_eq := oddDegDComp_bdryEdgeCount_eq hK
  change V_1.card = tauK H_out 1 at hV1_card
  linarith only [hsum, hK_le, hU_le, hV_le, hB2_le, hBd_le, hV1_card, hbd_eq]
private lemma lu_3c3_bound {N D : ℕ} {G : SimpleGraph (Fin N)}
    {K_star X U' U3 : Finset (Fin N)} (hK : OddDegDComp G D K_star)
    (hH2_deg2 : ∀ v : Fin N, (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U3).degree v ≤ 2)
    {a : List ℕ} (c : (starForestL a).Copy (G \ starCoverLU G (X ∪ U'))) :
    let I_K3 := ((Finset.univ : Finset (Fin a.length)).filter (fun i => c ⟨i, 0⟩ ∈ K_star)).filter (fun i => 3 ≤ a[i])
    3 * countGe a 3 + ∑ i ∈ I_K3, (a[i] - 2) ≤ K_star.card + 3 * (U3 \ U').card + bdryDef G D K_star := by
  intro I_K3
  set H := deleteVertsEdges (delIntEdges G K_star) X
  set H_2 := deleteVertsEdges H U3; set U_rem := U3 \ U'
  have hR_cov := @lu_edge_cov N G K_star X U'
  let starV : Fin a.length → Finset (Fin N) := fun i =>
    (Finset.univ : Finset (Fin (a[i] + 1))).image (fun l => c ⟨i, l⟩)
  let I_K := (Finset.univ : Finset (Fin a.length)).filter (fun i => c ⟨i, 0⟩ ∈ K_star)
  let I_3 := (Finset.univ : Finset (Fin a.length)).filter (fun i => 3 ≤ a[i])
  have hpt3 : ∀ i ∈ I_3, 3 + (if i ∈ I_K then a[i] - 2 else 0) ≤
      (starV i ∩ K_star).card + 3 * (starV i ∩ U_rem).card +
        (((Finset.univ : Finset (Fin a[i])).image (fun l => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩))).filter
          (fun e => e ∈ (delIntEdges G K_star).edgeSet ∧ ∃ v ∈ K_star, v ∈ e)).card := fun i hi => by
    have h3 : 3 ≤ a[i] := (Finset.mem_filter.mp hi).2
    by_cases hiK : i ∈ I_K
    · rw [if_pos hiK]
      have h1 := star_center_K_pt sdiff_le c i (Finset.mem_filter.mp hiK).2
      change a[i] + 1 ≤ (starV i ∩ K_star).card + _ at h1; clear * - h1 h3; omega
    · rw [if_neg hiK, add_zero]
      have hu1 : 1 ≤ (starV i ∩ U_rem).card := by
        by_contra hlt; push Not at hlt
        have hdisj : Disjoint (starV i) U_rem := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by clear * - hlt; omega))
        have hnotK : c ⟨i, 0⟩ ∉ K_star := fun h => hiK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hc := star_deg_le_of_adj (H' := H_2) c i (fun l => by
          rcases hR_cov _ _ (c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)) with hKK | hHU
          · exact absurd hKK.1 hnotK
          · exact ⟨hHU.1,
              fun h => Finset.disjoint_left.mp hdisj (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩) (Finset.mem_sdiff.mpr ⟨h, hHU.2.1⟩),
              fun h => Finset.disjoint_left.mp hdisj (Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩) (Finset.mem_sdiff.mpr ⟨h, hHU.2.2⟩)⟩)
        have hdeg := hH2_deg2 (c ⟨i, 0⟩); clear * - hc hdeg h3; omega
      clear * - hu1; omega
  have hsum := Finset.sum_le_sum hpt3
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at hsum
  have hI3_card : I_3.card = countGe a 3 := (countGe_eq_card_fin a 3).symm
  have hIK3_eq : ∑ i ∈ I_3, (if i ∈ I_K then a[i] - 2 else 0) = ∑ i ∈ I_K3, (a[i] - 2) := by
    rw [← Finset.sum_filter]; congr 1; ext i; simp [I_3, I_K3, I_K, and_comm]
  rw [hI3_card, hIK3_eq] at hsum
  have hK_le := le_trans (Finset.sum_le_univ_sum_of_nonneg (s := I_3) (f := fun i => (starV i ∩ K_star).card) (fun _ => Nat.zero_le _)) (starForest_inter_sum_le c K_star)
  have hU_le := le_trans (Finset.sum_le_univ_sum_of_nonneg (s := I_3) (f := fun i => (starV i ∩ U_rem).card) (fun _ => Nat.zero_le _)) (starForest_inter_sum_le c U_rem)
  have hB_le := le_trans (Finset.sum_le_univ_sum_of_nonneg (s := I_3) (fun _ => Nat.zero_le _)) (starForest_bdry_sum_le (H' := delIntEdges G K_star) (K_star := K_star) c)
  have hbd_eq := oddDegDComp_bdryEdgeCount_eq hK
  linarith only [hsum, hK_le, hU_le, hB_le, hbd_eq]
theorem sub3b_largeU_bounds {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {K_star X : Finset (Fin N)} (hK : OddDegDComp G D K_star)
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdges G K_star) X).degree v ≤ D - 1)
    {Us : ℕ → Finset (Fin N)}
    (hUs_deg : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X)
        (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1)
    {a_top b_top : List ℕ} (ha : IsValidSeq a_top) (hb : IsValidSeq b_top)
    (haD : a_top[0]'(isValidSeq_length_pos ha) = D)
    (hG_ab : Arrows G (starForestL a_top) (starForestL b_top))
    (hsp_pos : K_star.card / 2 + X.card < a_top.length)
    (ht_gt_r : X.card < b_top.length) (hlargeU : b_top.length ≤ X.card + (Us 3).card)
    {T_A : Finset ℕ} (hTA_sub : T_A ⊆ Finset.Icc 3 (D - 1)) (hTA_ne : T_A.Nonempty)
    (hTA_gt : ∀ h ∈ T_A, 1 + X.card + (Us h).card < countGe a_top h) :
    let w := K_star.card / 2; let r := X.card; let U := (Us 3).card
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)
    let H_out := deleteVertsEdges H_2 K_star
    let e := H_2.edgeSet.ncard; let tau1_out := tauK H_out 1
    let b2 := bdryEdgeCount H_2 K_star; let bdef := bdryDef G D K_star; let Dm2 := D - 2
    let sp := a_top.length - (w + r); let t := b_top.length
    let c2 := countGe a_top 2; let c3 := countGe a_top 3
    let ET := ∑ h ∈ T_A, (countGe a_top h - 1 - r - (Us h).card)
    (sp + c2 + 2 * t + ET ≤ w + 2 * U + e + 1) ∧
    (ET + 4 * r + Dm2 + 5 ≤ 2 * w + bdef) ∧
    (3 * c3 + 3 * t + ET + Dm2 ≤ 2 * w + 2 * r + 3 * U + bdef + 4) ∧
    (3 * c2 + 3 * t + ET + Dm2 ≤ 2 * w + 2 * r + 3 * U + 3 * tau1_out + b2 + bdef + 4) := by
  intro w r U H_2 H_out e tau1_out b2 bdef Dm2 sp t c2 c3 ET
  set H := deleteVertsEdges (delIntEdges G K_star) X
  have hKcard : K_star.card = 2 * w + 1 := by
    rcases hK.hodd with ⟨k, hk⟩; change K_star.card = 2 * k + 1 at hk; clear * - hk; omega
  have hsp_eq : sp + w + r = a_top.length := by
    have : sp + (w + r) = a_top.length := Nat.sub_add_cancel (le_of_lt hsp_pos); linarith only [this]
  obtain ⟨U', hU'sub, hU'card⟩ := Finset.exists_subset_card_eq (show t - 1 - r ≤ (Us 3).card by clear * - hlargeU ht_gt_r; omega)
  have hUrem_card : (Us 3 \ U').card = U + r + 1 - t := by
    rw [Finset.card_sdiff_of_subset hU'sub, hU'card]; clear * - hlargeU ht_gt_r; omega
  have hRS_nu : matchingNum (starCoverLU G (X ∪ U')) < b_top.length := by
    have h1 := matchingNum_starCover_sup_le G ⊥ (X ∪ U'); dsimp only at h1
    have hbot : matchingNum (⊥ : SimpleGraph (Fin N)) = 0 := by
      obtain ⟨M, hMle, _, hMc⟩ := hasMatchingOfSize_matchingNum (⊥ : SimpleGraph (Fin N))
      have := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hMle) (Set.toFinite _)
      rw [hMc, SimpleGraph.edgeSet_bot, Set.ncard_empty] at this; omega
    rw [sup_bot_eq, hbot, add_zero] at h1
    have h2 : (X ∪ U').card ≤ r + U'.card := Finset.card_union_le X U'
    change matchingNum (starCoverLU G (X ∪ U')) ≤ (X ∪ U').card at h1; clear * - h1 h2 hU'card ht_gt_r; omega
  obtain ⟨c⟩ : Nonempty ((starForestL a_top).Copy (G \ starCoverLU G (X ∪ U'))) := by
    rcases arrows_swap_lu hG_ab (starCoverLU G (X ∪ U')) (fun _ _ h => h.1) with hred | hblue
    · exact absurd hred (not_copy_starForest_of_matchingNum_lt hb hRS_nu)
    · exact hblue
  have hR_cov := @lu_edge_cov N G K_star X U'
  have hbd1 : sp + c2 + 2 * t + ET ≤ w + 2 * U + e + 1 := by
    let Us0 : ℕ → Finset (Fin N) := fun h => if h ≤ D - 1 then Us h else ∅
    have hTA_Icc : T_A ⊆ Finset.Icc 3 D := fun h hh =>
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hTA_sub hh)).1, by have := (Finset.mem_Icc.mp (hTA_sub hh)).2; clear * - this; omega⟩
    have h1 := single_K_2inT_large_U_bound (H := H) (Us := Us0) hD hK hHdeg hUs_deg
      hR_cov ha haD c hTA_Icc
    have hU3 : Us0 3 = Us 3 := if_pos (by clear * - hD; omega)
    have hfilt : T_A.filter (fun h => h ≤ D - 1) = T_A :=
      Finset.filter_true_of_mem (fun h hh => (Finset.mem_Icc.mp (hTA_sub hh)).2)
    have hsum_Us : ∑ h ∈ T_A, (Us0 h).card = ∑ h ∈ T_A, (Us h).card :=
      Finset.sum_congr rfl (fun h hh => by dsimp only [Us0]; rw [if_pos (Finset.mem_Icc.mp (hTA_sub hh)).2])
    rw [hU3, hfilt, hUrem_card, hsum_Us] at h1
    have hET_sum : ET + (∑ h ∈ T_A, (Us h).card) + T_A.card * (1 + r) = ∑ h ∈ T_A, countGe a_top h := by
      have h1' : ∑ h ∈ T_A, ((countGe a_top h - 1 - r - (Us h).card) + (Us h).card + (1 + r)) =
          ∑ h ∈ T_A, countGe a_top h :=
        Finset.sum_congr rfl (fun h hh => by have := hTA_gt h hh; clear * - this; omega)
      simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h1'
      change ET + (∑ h ∈ T_A, (Us h).card) + (T_A.card * 1 + T_A.card * r) = _ at h1'
      have hmul : T_A.card * (1 + r) = T_A.card * 1 + T_A.card * r := by ring
      linarith only [h1', hmul]
    have hmul_ge : 1 + r ≤ T_A.card * (1 + r) := Nat.le_mul_of_pos_left (1 + r) (Finset.card_pos.mpr hTA_ne)
    change a_top.length + c2 + ∑ h ∈ T_A, countGe a_top h ≤ 2 * w + 2 * (U + r + 1 - t) + (∑ h ∈ T_A, (Us h).card) + e at h1
    clear * - h1 hET_sum hmul_ge hsp_eq hlargeU ht_gt_r; omega
  obtain ⟨hIK3_ge, hIK3_sum⟩ := lu_IK3_sum_lb hD hHdeg hUs_deg ha haD c hTA_sub hTA_ne hTA_gt
  let I_K := (Finset.univ : Finset (Fin a_top.length)).filter (fun i => c ⟨i, 0⟩ ∈ K_star)
  let I_K3 := I_K.filter (fun i => 3 ≤ a_top[i])
  change r + 2 ≤ I_K3.card at hIK3_ge
  change ET + r + Dm2 ≤ ∑ i ∈ I_K3, (a_top[i] - 2) at hIK3_sum
  have hSbdef : ∑ i : Fin a_top.length,
      (((Finset.univ : Finset (Fin a_top[i])).image (fun l => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩))).filter
        (fun e => e ∈ (delIntEdges G K_star).edgeSet ∧ ∃ v ∈ K_star, v ∈ e)).card ≤ bdef := by
    have h1 := starForest_bdry_sum_le (H' := delIntEdges G K_star) (K_star := K_star) c
    have h2 := oddDegDComp_bdryEdgeCount_eq hK
    change _ ≤ bdryEdgeCount (delIntEdges G K_star) K_star at h1; linarith only [h1, h2]
  have hbd2 : ET + 4 * r + Dm2 + 5 ≤ 2 * w + bdef := by
    have hsum := Finset.sum_le_sum (s := I_K3) (fun i hi => by
      have h1 := star_center_K_pt sdiff_le c i (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
      have h3 : 3 ≤ a_top[i] := (Finset.mem_filter.mp hi).2
      show 3 + (a_top[i] - 2) ≤ (((Finset.univ : Finset (Fin (a_top[i] + 1))).image (fun l => c ⟨i, l⟩)) ∩ K_star).card +
        (((Finset.univ : Finset (Fin a_top[i])).image (fun l => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩))).filter
          (fun e => e ∈ (delIntEdges G K_star).edgeSet ∧ ∃ v ∈ K_star, v ∈ e)).card
      clear * - h1 h3; omega)
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum
    have hK_le := le_trans (Finset.sum_le_univ_sum_of_nonneg (s := I_K3) (fun _ => Nat.zero_le _)) (starForest_inter_sum_le c K_star)
    have hB_le := le_trans (Finset.sum_le_univ_sum_of_nonneg (s := I_K3) (fun _ => Nat.zero_le _)) hSbdef
    clear * - hsum hIK3_ge hIK3_sum hK_le hB_le hKcard; omega
  have hbd3 : 3 * c3 + 3 * t + ET + Dm2 ≤ 2 * w + 2 * r + 3 * U + bdef + 4 := by
    have hH2_deg2 : ∀ v : Fin N, H_2.degree v ≤ 2 := fun v => by
      have h1 := hUs_deg 3 (Finset.mem_Icc.mpr ⟨le_rfl, by clear * - hD; omega⟩) v
      rwa [if_pos (by clear * - hD; omega : 3 ≤ D - 1)] at h1
    have h3 := lu_3c3_bound (U3 := Us 3) hK hH2_deg2 c
    dsimp only at h3
    change 3 * c3 + ∑ i ∈ I_K3, (a_top[i] - 2) ≤ K_star.card + 3 * (Us 3 \ U').card + bdef at h3
    clear * - h3 hIK3_sum hKcard hUrem_card hlargeU ht_gt_r; omega
  have hbd4 : 3 * c2 + 3 * t + ET + Dm2 ≤ 2 * w + 2 * r + 3 * U + 3 * tau1_out + b2 + bdef + 4 := by
    have h4 := lu_3c2_bound (U3 := Us 3) hK c
    dsimp only at h4
    change 3 * c2 + ∑ i ∈ I_K3, (a_top[i] - 2) ≤ K_star.card + 3 * (Us 3 \ U').card + 3 * tau1_out + b2 + bdef at h4
    clear * - h4 hIK3_sum hKcard hUrem_card hlargeU ht_gt_r; omega
  exact ⟨hbd1, hbd2, hbd3, hbd4⟩
end Erdos561
end Mod285
section Mod286
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private lemma starForest_layer_disj_lb {N : ℕ} {b : List ℕ}
    (starV : Fin b.length → Finset (Fin N))
    (hSV_disj : ∀ i j : Fin b.length, i ≠ j → Disjoint (starV i) (starV j))
    (h : ℕ) (W : Finset (Fin N)) :
    countGe b h - W.card ≤
      ((Finset.univ : Finset (Fin b.length)).filter (fun i => h ≤ b[i] ∧ Disjoint (starV i) W)).card := by
  let A := (Finset.univ : Finset (Fin b.length)).filter (fun i => h ≤ b[i])
  let A_disj := A.filter (fun i => Disjoint (starV i) W)
  let A_hit := A.filter (fun i => ¬ Disjoint (starV i) W)
  have hA_card : A.card = countGe b h := (countGe_eq_card_fin b h).symm
  have hA_part : A_disj.card + A_hit.card = A.card := Finset.card_filter_add_card_filter_not _
  have hdisj_inter : ∑ i : Fin b.length, (starV i ∩ W).card ≤ W.card := by
    rw [← Finset.card_biUnion (fun i _ j _ hij =>
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hSV_disj i j hij))]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
  have hhit_le : A_hit.card ≤ W.card := by
    have h1 : A_hit.card ≤ ∑ i ∈ A_hit, (starV i ∩ W).card := by
      calc A_hit.card = ∑ _i ∈ A_hit, 1 := by simp
        _ ≤ ∑ i ∈ A_hit, (starV i ∩ W).card := Finset.sum_le_sum (fun i hi => by
            rcases Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hi).2 with ⟨v, hv1, hv2⟩
            exact Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hv1, hv2⟩⟩)
    exact le_trans h1 (le_trans (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)) hdisj_inter)
  have hA_disj_eq : A_disj =
      (Finset.univ : Finset (Fin b.length)).filter (fun i => h ≤ b[i] ∧ Disjoint (starV i) W) := by
    ext i; simp only [A_disj, A, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← hA_disj_eq]; clear * - hA_card hA_part hhit_le; omega
def starCoverG {N : ℕ} (G : SimpleGraph (Fin N)) (S : Finset (Fin N)) : SimpleGraph (Fin N) where
  Adj x y := G.Adj x y ∧ (x ∈ S ∨ y ∈ S)
  symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩
private lemma starForest_Kstar_H2_pt {N D : ℕ} (hD : 4 ≤ D)
    {G R_H : SimpleGraph (Fin N)} {K_star X S_X S_U : Finset (Fin N)}
    {Us : ℕ → Finset (Fin N)}
    (hUs_deg : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X)
        (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1)
    {b : List ℕ} (hb : IsValidSeq b)
    (c : (starForestL b).Copy (G \ (starCoverG G (S_X ∪ S_U) ⊔ R_H)))
    (i : Fin b.length) :
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)
    let H' := H_2 \ R_H
    let X' := X \ S_X; let U' := Us 3 \ S_U; let XU' := X' ∪ U'
    let Us' : ℕ → Finset (Fin N) := fun h => if h ≤ D - 1 then Us h \ S_U else ∅
    let starV : Finset (Fin N) := (Finset.univ : Finset (Fin (b[i] + 1))).image (fun l => c ⟨i, l⟩)
    2 + (if 3 ≤ b[i] ∧ Disjoint starV XU' then 1 else 0) +
      ((Finset.Icc 3 D).filter (fun h => h ≤ b[i] ∧ Disjoint starV (X' ∪ Us' h))).card ≤
    (starV ∩ K_star).card + 2 * (starV ∩ XU').card +
      2 * (if ∃ l : Fin b[i], H'.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) then 1 else 0) := by
  intro H_2 H' X' U' XU' Us' starV
  let S_tot := S_X ∪ S_U
  set k_i := (starV ∩ K_star).card
  set u_i := (starV ∩ XU').card
  set m_i := if ∃ l : Fin b[i], H'.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) then 1 else 0
  set c3_i := if 3 ≤ b[i] ∧ Disjoint starV XU' then 1 else 0
  set t_set := (Finset.Icc 3 D).filter (fun h => h ≤ b[i] ∧ Disjoint starV (X' ∪ Us' h))
  set t_i := t_set.card
  have hH'_deg2 : ∀ v : Fin N, H'.degree v ≤ 2 := fun v => by
    have h1 := hUs_deg 3 (Finset.mem_Icc.mpr ⟨le_rfl, by clear * - hD; omega⟩) v
    rw [if_pos (by clear * - hD; omega : 3 ≤ D - 1)] at h1
    exact le_trans (degree_le_of_le (fun _ _ h => h.1)) h1
  have hGR_cov : ∀ x y, (G \ (starCoverG G S_tot ⊔ R_H)).Adj x y →
      (x ∈ K_star ∧ y ∈ K_star) ∨ x ∈ XU' ∨ y ∈ XU' ∨ H'.Adj x y := by
    intro x y ⟨hGxy, hnotR⟩
    have hxS : x ∉ S_tot := fun h => hnotR (Or.inl ⟨hGxy, Or.inl h⟩)
    have hyS : y ∉ S_tot := fun h => hnotR (Or.inl ⟨hGxy, Or.inr h⟩)
    by_cases hK' : x ∈ K_star ∧ y ∈ K_star; exact Or.inl hK'
    by_cases hxX : x ∈ X; exact Or.inr (Or.inl (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxX, fun h => hxS (Finset.mem_union_left _ h)⟩)))
    by_cases hyX : y ∈ X; exact Or.inr (Or.inr (Or.inl (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hyX, fun h => hyS (Finset.mem_union_left _ h)⟩))))
    by_cases hxU : x ∈ Us 3; exact Or.inr (Or.inl (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxU, fun h => hxS (Finset.mem_union_right _ h)⟩)))
    by_cases hyU : y ∈ Us 3; exact Or.inr (Or.inr (Or.inl (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hyU, fun h => hyS (Finset.mem_union_right _ h)⟩))))
    exact Or.inr (Or.inr (Or.inr ⟨⟨⟨⟨hGxy, fun h => hK' ⟨h.1, h.2.1⟩⟩, hxX, hyX⟩, hxU, hyU⟩, fun h => hnotR (Or.inr h)⟩))
  have hbi_pos : 1 ≤ b[i] := isValidSeq_pos hb i
  have hinj_l : Function.Injective (fun l : Fin b[i] => c ⟨i, l.succ⟩) := fun l₁ l₂ h =>
    Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
  by_cases hti0 : t_i = 0
  · have hc3_0 : c3_i = 0 := by
      dsimp only [c3_i]; split_ifs with h
      · exfalso
        have hmem3 : 3 ∈ t_set := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by clear * - hD; omega⟩, h.1,
          Disjoint.mono_right (fun v hv => by dsimp only [Us'] at hv; rwa [if_pos (by clear * - hD; omega)] at hv) h.2⟩
        have := Finset.card_pos.mpr ⟨3, hmem3⟩; change 0 < t_i at this; linarith only [hti0, this]
      · rfl
    rw [hti0, hc3_0]
    let l0 : Fin b[i] := ⟨0, hbi_pos⟩
    have hadj := c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l0)
    rcases hGR_cov _ _ hadj with ⟨h1, h2⟩ | h1 | h2 | hH
    · have hne : c ⟨i, 0⟩ ≠ c ⟨i, l0.succ⟩ := fun h =>
        Fin.succ_ne_zero l0 (eq_of_heq (Sigma.ext_iff.mp (c.injective h.symm)).2)
      have hsub : ({c ⟨i, 0⟩, c ⟨i, l0.succ⟩} : Finset (Fin N)) ⊆ starV ∩ K_star := fun v hv => by
        rcases Finset.mem_insert.mp hv with rfl | hv2
        · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, h1⟩
        · rw [Finset.mem_singleton.mp hv2]
          exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l0.succ, Finset.mem_univ _, rfl⟩, h2⟩
      have hc := Finset.card_le_card hsub; rw [Finset.card_pair hne] at hc
      change 2 ≤ k_i at hc; linarith only [hc]
    · have : 1 ≤ u_i := Finset.card_pos.mpr ⟨c ⟨i, 0⟩,
        Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, h1⟩⟩
      linarith only [this]
    · have : 1 ≤ u_i := Finset.card_pos.mpr ⟨c ⟨i, l0.succ⟩,
        Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l0.succ, Finset.mem_univ _, rfl⟩, h2⟩⟩
      linarith only [this]
    · have : m_i = 1 := if_pos ⟨l0, hH⟩; linarith only [this]
  · have ht_ne : t_set.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hti0)
    let h1 := t_set.min' ht_ne
    have hh1 : h1 ∈ t_set := Finset.min'_mem t_set ht_ne
    rcases Finset.mem_filter.mp hh1 with ⟨hh1I, hh1_le, hdisj_h1⟩
    have hh1_ge3 : 3 ≤ h1 := (Finset.mem_Icc.mp hh1I).1
    have hti_le_h1 : t_i ≤ b[i] + 1 - h1 := by
      have hsub : t_set ⊆ Finset.Icc h1 b[i] := fun h hh =>
        Finset.mem_Icc.mpr ⟨Finset.min'_le t_set h hh, (Finset.mem_filter.mp hh).2.1⟩
      have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc; exact hc
    set H_h1 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (if h1 ≤ D - 1 then Us h1 else ∅)
    have hleaf_Hh1 : ∀ l : Fin b[i], ¬ (c ⟨i, 0⟩ ∈ K_star ∧ c ⟨i, l.succ⟩ ∈ K_star) →
        H_h1.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := fun l hnotKK => by
      have hadj := c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
      have hGxy : G.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := hadj.1
      have hxS : c ⟨i, 0⟩ ∉ S_tot := fun h => hadj.2 (Or.inl ⟨hGxy, Or.inl h⟩)
      have hyS : c ⟨i, l.succ⟩ ∉ S_tot := fun h => hadj.2 (Or.inl ⟨hGxy, Or.inr h⟩)
      have h0m : c ⟨i, 0⟩ ∈ starV := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
      have hlm : c ⟨i, l.succ⟩ ∈ starV := Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩
      have hxX : c ⟨i, 0⟩ ∉ X := fun h =>
        Finset.disjoint_left.mp hdisj_h1 h0m (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h, fun hs => hxS (Finset.mem_union_left _ hs)⟩))
      have hyX : c ⟨i, l.succ⟩ ∉ X := fun h =>
        Finset.disjoint_left.mp hdisj_h1 hlm (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h, fun hs => hyS (Finset.mem_union_left _ hs)⟩))
      refine ⟨⟨⟨hGxy, fun h => hnotKK ⟨h.1, h.2.1⟩⟩, hxX, hyX⟩, ?_, ?_⟩
      · intro hU; by_cases hD1 : h1 ≤ D - 1
        · rw [if_pos hD1] at hU
          exact Finset.disjoint_left.mp hdisj_h1 h0m (Finset.mem_union_right _ (by
            dsimp only [Us']; rw [if_pos hD1]
            exact Finset.mem_sdiff.mpr ⟨hU, fun hs => hxS (Finset.mem_union_right _ hs)⟩))
        · rw [if_neg hD1] at hU; exact (Finset.notMem_empty _ hU).elim
      · intro hU; by_cases hD1 : h1 ≤ D - 1
        · rw [if_pos hD1] at hU
          exact Finset.disjoint_left.mp hdisj_h1 hlm (Finset.mem_union_right _ (by
            dsimp only [Us']; rw [if_pos hD1]
            exact Finset.mem_sdiff.mpr ⟨hU, fun hs => hyS (Finset.mem_union_right _ hs)⟩))
        · rw [if_neg hD1] at hU; exact (Finset.notMem_empty _ hU).elim
    have hc0K : c ⟨i, 0⟩ ∈ K_star := by
      by_contra hnotK
      have hsubN : (Finset.univ : Finset (Fin b[i])).image (fun l => c ⟨i, l.succ⟩) ⊆
          H_h1.neighborFinset (c ⟨i, 0⟩) := fun v hv => by
        rcases Finset.mem_image.mp hv with ⟨l, _, rfl⟩
        exact (mem_neighborFinset ..).mpr (hleaf_Hh1 l (fun h => hnotK h.1))
      have hc := Finset.card_le_card hsubN
      rw [Finset.card_image_of_injective _ hinj_l, Finset.card_univ, Fintype.card_fin,
        SimpleGraph.card_neighborFinset_eq_degree] at hc
      have hdeg : H_h1.degree (c ⟨i, 0⟩) ≤ h1 - 1 := hUs_deg h1 hh1I (c ⟨i, 0⟩)
      clear * - hc hdeg hh1_le hh1_ge3; omega
    let L_K := (Finset.univ : Finset (Fin b[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K_star)
    have hLK_le : L_K.card + 1 ≤ k_i := by
      have hsub : insert (c ⟨i, 0⟩) (L_K.image (fun l => c ⟨i, l.succ⟩)) ⊆ starV ∩ K_star := fun v hv => by
        rcases Finset.mem_insert.mp hv with rfl | hv2
        · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hc0K⟩
        · rcases Finset.mem_image.mp hv2 with ⟨l, hl, rfl⟩
          exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩, (Finset.mem_filter.mp hl).2⟩
      have hnot0 : c ⟨i, 0⟩ ∉ L_K.image (fun l => c ⟨i, l.succ⟩) := fun hm => by
        rcases Finset.mem_image.mp hm with ⟨l, _, hEq⟩
        exact Fin.succ_ne_zero l (eq_of_heq (Sigma.ext_iff.mp (c.injective hEq)).2)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot0, Finset.card_image_of_injective _ hinj_l] at hc; exact hc
    by_cases hc0U : c ⟨i, 0⟩ ∈ XU'
    · have hu1 : 1 ≤ u_i := Finset.card_pos.mpr ⟨c ⟨i, 0⟩,
        Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hc0U⟩⟩
      have hc3_0 : c3_i = 0 := if_neg (fun h =>
        Finset.disjoint_left.mp h.2 (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩) hc0U)
      let L_notK := (Finset.univ : Finset (Fin b[i])).filter (fun l => c ⟨i, l.succ⟩ ∉ K_star)
      have hLnK_le : L_notK.card ≤ h1 - 1 := by
        have hsub : L_notK.image (fun l => c ⟨i, l.succ⟩) ⊆ H_h1.neighborFinset (c ⟨i, 0⟩) := fun v hv => by
          rcases Finset.mem_image.mp hv with ⟨l, hl, rfl⟩
          exact (mem_neighborFinset ..).mpr (hleaf_Hh1 l (fun h => (Finset.mem_filter.mp hl).2 h.2))
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hinj_l, SimpleGraph.card_neighborFinset_eq_degree] at hc
        have hdeg : H_h1.degree (c ⟨i, 0⟩) ≤ h1 - 1 := hUs_deg h1 hh1I (c ⟨i, 0⟩)
        exact le_trans hc hdeg
      have hpart : L_K.card + L_notK.card = b[i] := by
        have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin b[i])))
          (p := fun l => c ⟨i, l.succ⟩ ∈ K_star)
        rw [Finset.card_univ, Fintype.card_fin] at h1; exact h1
      clear * - hc3_0 hu1 hLK_le hLnK_le hpart hti_le_h1 hh1_ge3 hh1_le; omega
    · let L_U := (Finset.univ : Finset (Fin b[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ XU')
      let L_H := (Finset.univ : Finset (Fin b[i])).filter (fun l => H'.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
      have hLU_le : L_U.card ≤ u_i := by
        have hsub : L_U.image (fun l => c ⟨i, l.succ⟩) ⊆ starV ∩ XU' := fun v hv => by
          rcases Finset.mem_image.mp hv with ⟨l, hl, rfl⟩
          exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩, (Finset.mem_filter.mp hl).2⟩
        have hc := Finset.card_le_card hsub; rwa [Finset.card_image_of_injective _ hinj_l] at hc
      have hLH_le : L_H.card ≤ 2 * m_i := by
        by_cases hLH0 : L_H.card = 0
        · rw [hLH0]; exact Nat.zero_le _
        · obtain ⟨l, hl⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hLH0)
          have hm1 : m_i = 1 := if_pos ⟨l, (Finset.mem_filter.mp hl).2⟩
          have hsub : L_H.image (fun l => c ⟨i, l.succ⟩) ⊆ H'.neighborFinset (c ⟨i, 0⟩) := fun v hv => by
            rcases Finset.mem_image.mp hv with ⟨l', hl', rfl⟩
            exact (H'.mem_neighborFinset (c ⟨i, 0⟩) (c ⟨i, l'.succ⟩)).mpr (Finset.mem_filter.mp hl').2
          have hc := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ hinj_l, SimpleGraph.card_neighborFinset_eq_degree] at hc
          have hdeg2 := hH'_deg2 (c ⟨i, 0⟩); linarith only [hc, hdeg2, hm1]
      have hcov_l : (Finset.univ : Finset (Fin b[i])) ⊆ L_K ∪ L_U ∪ L_H := fun l _ => by
        have hadj := c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
        rcases hGR_cov _ _ hadj with ⟨_, h2⟩ | h1 | h2 | hH
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
        · exact absurd h1 hc0U
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH⟩)
      have hcu := le_trans (Finset.card_le_card hcov_l) (le_trans (Finset.card_union_le ..)
        (Nat.add_le_add_right (Finset.card_union_le ..) _))
      rw [Finset.card_univ, Fintype.card_fin] at hcu
      have hc3_le1 : c3_i ≤ 1 := by dsimp only [c3_i]; split_ifs <;> decide
      clear * - hcu hLK_le hLU_le hLH_le hti_le_h1 hc3_le1 hh1_ge3 hh1_le; omega
theorem starForest_Kstar_H2_nu_bound {N D : ℕ} (hD : 4 ≤ D)
    {G R_H : SimpleGraph (Fin N)} {K_star X : Finset (Fin N)}
    {Us : ℕ → Finset (Fin N)}
    (hUs_deg : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X)
        (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1)
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hG_ab : Arrows G (starForestL a) (starForestL b))
    {S_X S_U : Finset (Fin N)} (hSX : S_X ⊆ X) (hSU : S_U ⊆ Us 3)
    (hRH_le : R_H ≤ deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3))
    (hcap : S_X.card + S_U.card + matchingNum R_H ≤ a.length - 1) :
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)
    2 * b.length +
      (countGe b 3 - (X.card - S_X.card) - ((Us 3).card - S_U.card)) +
      (∑ h ∈ Finset.Icc 3 D,
        (countGe b h - (X.card - S_X.card) - (if h ≤ D - 1 then (Us h \ S_U).card else 0))) ≤
      K_star.card + 2 * (X.card - S_X.card) + 2 * ((Us 3).card - S_U.card) + 2 * matchingNum (H_2 \ R_H) := by
  intro H_2
  let R := starCoverG G (S_X ∪ S_U) ⊔ R_H
  have hR_le_G : R ≤ G := sup_le (fun _ _ h => h.1) (fun _ _ h => (hRH_le h).1.1.1)
  have hR_nu : matchingNum R < a.length := by
    have h1 : matchingNum R ≤ (S_X ∪ S_U).card + matchingNum R_H := matchingNum_starCover_sup_le G R_H (S_X ∪ S_U)
    have h2 : (S_X ∪ S_U).card ≤ S_X.card + S_U.card := Finset.card_union_le S_X S_U
    have hap := isValidSeq_length_pos ha
    clear * - h1 h2 hcap hap; omega
  obtain ⟨c⟩ : Nonempty ((starForestL b).Copy (G \ R)) := by
    rcases hG_ab R hR_le_G with hred | hblue
    · exact absurd hred (not_copy_starForest_of_matchingNum_lt ha hR_nu)
    · exact hblue
  set X' := X \ S_X; set U' := Us 3 \ S_U; set XU' := X' ∪ U'
  set H' := H_2 \ R_H
  let Us' : ℕ → Finset (Fin N) := fun h => if h ≤ D - 1 then Us h \ S_U else ∅
  let starV : Fin b.length → Finset (Fin N) := fun i =>
    (Finset.univ : Finset (Fin (b[i] + 1))).image (fun l => c ⟨i, l⟩)
  have hSV_disj : ∀ i j : Fin b.length, i ≠ j → Disjoint (starV i) (starV j) := fun i j hij =>
    Finset.disjoint_left.mpr (fun u hu1 hu2 => by
      rcases Finset.mem_image.mp hu1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hu2 with ⟨_, _, hEq⟩
      exact hij (congrArg Sigma.fst (c.injective hEq)).symm)
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin b.length)))
    (fun i _ => starForest_Kstar_H2_pt hD hUs_deg hb c i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    ← Finset.mul_sum] at hsum
  have hdisj_inter : ∀ W : Finset (Fin N), ∑ i : Fin b.length, (starV i ∩ W).card ≤ W.card := fun W => by
    rw [← Finset.card_biUnion (fun i _ j _ hij =>
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hSV_disj i j hij))]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
  have hSk : ∑ i : Fin b.length, (starV i ∩ K_star).card ≤ K_star.card := hdisj_inter K_star
  have hSu : ∑ i : Fin b.length, (starV i ∩ XU').card ≤ (X.card - S_X.card) + ((Us 3).card - S_U.card) := by
    have h1 := hdisj_inter XU'
    have h2 : XU'.card ≤ X'.card + U'.card := Finset.card_union_le X' U'
    rw [Finset.card_sdiff_of_subset hSX, Finset.card_sdiff_of_subset hSU] at h2
    linarith only [h1, h2]
  have hSm : ∑ i : Fin b.length, (if ∃ l : Fin b[i], H'.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) then 1 else 0) ≤ matchingNum H' := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    exact starForest_hit_le_matchingNum c (fun _ hi => (Finset.mem_filter.mp hi).2)
  have hSc3 : countGe b 3 - (X.card - S_X.card) - ((Us 3).card - S_U.card) ≤
      ∑ i : Fin b.length, (if 3 ≤ b[i] ∧ Disjoint (starV i) XU' then 1 else 0) := by
    have h1 := starForest_layer_disj_lb starV hSV_disj 3 XU'
    have h2 : XU'.card ≤ (X.card - S_X.card) + ((Us 3).card - S_U.card) := by
      have := Finset.card_union_le X' U'
      rwa [Finset.card_sdiff_of_subset hSX, Finset.card_sdiff_of_subset hSU] at this
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    clear * - h1 h2; omega
  have hSt : ∑ h ∈ Finset.Icc 3 D, (countGe b h - (X.card - S_X.card) - (if h ≤ D - 1 then (Us h \ S_U).card else 0)) ≤
      ∑ i : Fin b.length, ((Finset.Icc 3 D).filter (fun h => h ≤ b[i] ∧ Disjoint (starV i) (X' ∪ Us' h))).card := by
    have hswap : ∑ i : Fin b.length, ((Finset.Icc 3 D).filter (fun h => h ≤ b[i] ∧ Disjoint (starV i) (X' ∪ Us' h))).card =
        ∑ h ∈ Finset.Icc 3 D, ((Finset.univ : Finset (Fin b.length)).filter (fun i => h ≤ b[i] ∧ Disjoint (starV i) (X' ∪ Us' h))).card := by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm
    rw [hswap]
    refine Finset.sum_le_sum (fun h _ => ?_)
    have h1 := starForest_layer_disj_lb starV hSV_disj h (X' ∪ Us' h)
    have h2 : (X' ∪ Us' h).card ≤ (X.card - S_X.card) + (if h ≤ D - 1 then (Us h \ S_U).card else 0) := by
      have := Finset.card_union_le X' (Us' h)
      rw [Finset.card_sdiff_of_subset hSX] at this
      have hu : (Us' h).card = if h ≤ D - 1 then (Us h \ S_U).card else 0 := by dsimp only [Us']; split_ifs <;> simp
      linarith only [this, hu]
    clear * - h1 h2; omega
  change (b.length * 2 + ∑ i : Fin b.length, if 3 ≤ b[i] ∧ Disjoint (starV i) XU' then 1 else 0) +
      ∑ i : Fin b.length, ((Finset.Icc 3 D).filter (fun h => h ≤ b[i] ∧ Disjoint (starV i) (X' ∪ Us' h))).card ≤
      (∑ i : Fin b.length, (starV i ∩ K_star).card) + 2 * (∑ i : Fin b.length, (starV i ∩ XU').card) +
      2 * (∑ i : Fin b.length, if ∃ l : Fin b[i], H'.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) then 1 else 0) at hsum
  linarith only [hsum, hSk, hSu, hSm, hSc3, hSt]
end Erdos561
end Mod286
section Mod287
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private lemma us_subset_three_of_mono {N D : ℕ} {Us : ℕ → Finset (Fin N)}
    (hUs_mono : ∀ h ∈ Finset.Icc 3 (D - 1), Us (h + 1) ⊆ Us h) :
    ∀ h ∈ Finset.Icc 3 (D - 1), Us h ⊆ Us 3 := by
  intro h hh
  rcases Finset.mem_Icc.mp hh with ⟨h3, hD1⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h3
  clear h3 hh
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    have hstep := hUs_mono (3 + k) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    exact Subset.trans hstep (ih (by omega))
private lemma arrows_swap {N : ℕ} {α β : Type*} {G : SimpleGraph (Fin N)}
    {F₁ : SimpleGraph α} {F₂ : SimpleGraph β}
    (h : Arrows G F₁ F₂) : Arrows G F₂ F₁ := fun R hR => by
  rcases h (G \ R) sdiff_le with h1 | h2
  · exact Or.inr h1
  · left
    have hEq : G \ (G \ R) = R := by
      ext x y; simp only [sdiff_adj]; exact ⟨fun ⟨h1, h2⟩ => by by_contra hn; exact h2 ⟨h1, hn⟩, fun hr => ⟨hR hr, fun ⟨_, hn⟩ => hn hr⟩⟩
    rwa [hEq] at h2
theorem sub3b_master_a_smallU {N D : ℕ} (hD : 4 ≤ D)
    {G : SimpleGraph (Fin N)} {K_star X : Finset (Fin N)} (hK : OddDegDComp G D K_star)
    {Us : ℕ → Finset (Fin N)}
    (hUs_mono : ∀ h ∈ Finset.Icc 3 (D - 1), Us (h + 1) ⊆ Us h)
    (hUs_deg : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X)
        (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1)
    {a_top b_top : List ℕ} (ha : IsValidSeq a_top) (hb : IsValidSeq b_top)
    (hG_ab : Arrows G (starForestL a_top) (starForestL b_top))
    (hsp_pos : K_star.card / 2 + X.card < a_top.length)
    (hU_le : (Us 3).card + X.card + 1 ≤ b_top.length) :
    let w := K_star.card / 2; let r := X.card; let U := (Us 3).card
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)
    let e := H_2.edgeSet.ncard; let nu := matchingNum H_2; let tau1 := tauK H_2 1
    let sp := a_top.length - (w + r); let t := b_top.length
    let c3 := countGe a_top 3; let Sca := ∑ h ∈ Finset.Icc 3 D, countGe a_top h
    (2 * sp + 2 * t + c3 + Sca + 2 * tau1 ≤ 2 * U + 2 * e + 3) ∧
    (2 * sp + 2 * t + c3 + Sca ≤ 2 * U + 2 * nu + 5) := by
  intro w r U H_2 e nu tau1 sp t c3 Sca
  have hKcard : K_star.card = 2 * w + 1 := by rcases hK.hodd with ⟨k, hk⟩; change K_star.card = 2 * k + 1 at hk; clear * - hk; omega
  have hsp_eq : sp + w + r = a_top.length := by
    have : sp + (w + r) = a_top.length := Nat.sub_add_cancel (le_of_lt hsp_pos); linarith only [this]
  have hH2_deg2 : ∀ v : Fin N, H_2.degree v ≤ 2 := fun v => by
    have h1 := hUs_deg 3 (Finset.mem_Icc.mpr ⟨le_rfl, by clear * - hD; omega⟩) v
    rwa [if_pos (by clear * - hD; omega : 3 ≤ D - 1)] at h1
  have hUs_sub3 := us_subset_three_of_mono hUs_mono
  have hbase : ∀ R_H : SimpleGraph (Fin N), R_H ≤ H_2 → r + U + matchingNum R_H ≤ t - 1 →
      2 * sp + 2 * r + c3 + Sca ≤ 1 + 2 * matchingNum (H_2 \ R_H) := by
    intro R_H hRH_le hcap
    have hbd := starForest_Kstar_H2_nu_bound hD hUs_deg hb ha (arrows_swap hG_ab)
      Subset.rfl Subset.rfl hRH_le hcap
    dsimp only at hbd
    have hsum_eq : ∑ h ∈ Finset.Icc 3 D,
        (countGe a_top h - (X.card - X.card) - (if h ≤ D - 1 then (Us h \ Us 3).card else 0)) = Sca := by
      refine Finset.sum_congr rfl (fun h hh => ?_)
      rw [Nat.sub_self, Nat.sub_zero]
      by_cases hD1 : h ≤ D - 1
      · rw [if_pos hD1, Finset.sdiff_eq_empty_iff_subset.mpr
          (hUs_sub3 h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, hD1⟩)), Finset.card_empty, Nat.sub_zero]
      · rw [if_neg hD1, Nat.sub_zero]
    rw [hsum_eq, Nat.sub_self, Nat.sub_self, Nat.sub_zero, Nat.sub_zero, mul_zero, add_zero, add_zero] at hbd
    change 2 * a_top.length + c3 + Sca ≤ K_star.card + 2 * matchingNum (H_2 \ R_H) at hbd
    linarith only [hbd, hKcard, hsp_eq]
  set q := t - 1 - r - U
  have hq_add : q + r + U + 1 = t := by clear * - hU_le; omega
  have hq_le_nu : q ≤ nu := by
    by_contra hgt; push Not at hgt
    have h0 := hbase H_2 le_rfl (by clear * - hgt hq_add; omega)
    rw [sdiff_self] at h0
    have hbot : matchingNum (⊥ : SimpleGraph (Fin N)) = 0 := by
      obtain ⟨M, hMle, _, hMc⟩ := hasMatchingOfSize_matchingNum (⊥ : SimpleGraph (Fin N))
      have := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hMle) (Set.toFinite _)
      rw [hMc, SimpleGraph.edgeSet_bot, Set.ncard_empty] at this; omega
    rw [hbot] at h0
    clear * - h0 hsp_pos hsp_eq; omega
  constructor
  · obtain ⟨R_H, hRH_le, hRH_nu, hRH_bd⟩ := deg_le_two_subgraph_remove H_2 hH2_deg2 q
    rw [Nat.min_eq_left hq_le_nu] at hRH_bd
    have h0 := hbase R_H hRH_le (by clear * - hRH_nu hq_add; omega)
    change matchingNum (H_2 \ R_H) + q + tau1 ≤ e at hRH_bd
    linarith only [h0, hRH_bd, hq_add]
  · obtain ⟨R_H, hRH_le, hRH_nu, hRH_bd⟩ := deg_le_two_nu_split_succ H_2 hH2_deg2 q
    rw [Nat.min_eq_left hq_le_nu] at hRH_bd
    have h0 := hbase R_H hRH_le (by clear * - hRH_nu hq_add; omega)
    change matchingNum (H_2 \ R_H) + q ≤ nu + 1 at hRH_bd
    linarith only [h0, hRH_bd, hq_add]
theorem sub3b_master_b_case1A {N D : ℕ} (hD : 4 ≤ D)
    {G : SimpleGraph (Fin N)} {K_star X : Finset (Fin N)} (hK : OddDegDComp G D K_star)
    {Us : ℕ → Finset (Fin N)}
    (hUs_deg : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X)
        (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1)
    {a_top b_top a_x b_x : List ℕ} (hax : IsValidSeq a_x) (hbx : IsValidSeq b_x)
    (hG_ax : Arrows G (starForestL a_x) (starForestL b_x))
    (hsp_pos : K_star.card / 2 + X.card < a_top.length)
    (hax_le : a_x.length ≤ K_star.card / 2)
    (hbx_len : a_x.length + b_x.length = a_top.length + b_top.length)
    {C_T : Finset ℕ} (hCT_sub : C_T ⊆ Finset.Icc 3 D) (hCT_ne : C_T.Nonempty)
    (hCT_gt : ∀ h ∈ C_T, K_star.card / 2 + X.card + (if h ≤ D - 1 then (Us h).card else 0) <
      a_x.length + countGe b_x h - 1)
    (hcase1A : a_x.length - 1 ≤ X.card + (Us 3).card +
      matchingNum (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3))) :
    let w := K_star.card / 2; let r := X.card; let U := (Us 3).card
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)
    let e := H_2.edgeSet.ncard; let nu := matchingNum H_2; let tau1 := tauK H_2 1
    let sp := a_top.length - (w + r); let t := b_top.length; let g := w - a_x.length
    let cb3 := countGe b_x 3; let eb3 := cb3 - r - U
    let EC := ∑ h ∈ C_T, (a_x.length + countGe b_x h - 1 - (w + r) - (if h ≤ D - 1 then (Us h).card else 0))
    (r + U ≤ a_x.length - 1 →
      (3 ∈ C_T → 2 * sp + 2 * t + 2 * EC + 2 * g + 2 * r + 2 * tau1 ≤ 2 * e + 1 ∧
        2 * sp + 2 * t + 2 * EC + 2 * g + 2 * r ≤ 2 * nu + 3) ∧
      (3 ∉ C_T → 2 * sp + 2 * t + 2 * cb3 + 2 * EC + r + 2 * tau1 ≤ 2 * U + 2 * e + 3 ∧
        2 * sp + 2 * t + 2 * cb3 + 2 * EC + r ≤ 2 * U + 2 * nu + 5)) ∧
    (r ≤ a_x.length - 1 → a_x.length - 1 < r + U →
      (3 ∈ C_T → 2 * sp + 2 * t + 2 * EC + 2 * w ≤ 2 * U + 2 * nu + 3) ∧
      (3 ∉ C_T → 2 * sp + 2 * t + 2 * eb3 + 2 * EC + r ≤ 2 * U + 2 * nu + 3 ∧
        2 * sp + 2 * t + 2 * cb3 + 2 * w + 2 * EC ≤ 2 * g + r + 4 * U + 2 * nu + 5)) ∧
    (a_x.length - 1 < r →
      (3 ∈ C_T → 2 * sp + 2 * t + 2 * EC + 2 * w ≤ 2 * U + 2 * nu + 3) ∧
      (3 ∉ C_T → 2 * sp + 2 * t + 2 * eb3 + 2 * EC + (a_x.length - 1) ≤ 2 * U + 2 * nu + 3)) := by
  intro w r U H_2 e nu tau1 sp t g cb3 eb3 EC
  have hKcard : K_star.card = 2 * w + 1 := by rcases hK.hodd with ⟨k, hk⟩; change K_star.card = 2 * k + 1 at hk; clear * - hk; omega
  have hax_pos : 1 ≤ a_x.length := isValidSeq_length_pos hax
  have hg_add : a_x.length + g = w := Nat.add_sub_of_le hax_le
  have hsp_eq : sp + w + r = a_top.length := by
    have : sp + (w + r) = a_top.length := Nat.sub_add_cancel (le_of_lt hsp_pos); linarith only [this]
  have hbx_eq : b_x.length = sp + t + r + g := by clear * - hbx_len hg_add hsp_eq; omega
  have hH2_deg2 : ∀ v : Fin N, H_2.degree v ≤ 2 := fun v => by
    have h1 := hUs_deg 3 (Finset.mem_Icc.mpr ⟨le_rfl, by clear * - hD; omega⟩) v
    rwa [if_pos (by clear * - hD; omega : 3 ≤ D - 1)] at h1
  have heh_ub : ∀ h ∈ Finset.Icc 3 D, countGe b_x h - r - (if h ≤ D - 1 then (Us h).card else 0) ≤ 2 * (g + 1) :=
    fun h hh => leaf2_bx_eh_ub hK hUs_deg hax hG_ax hax_le h hh
  have hbot_nu : matchingNum (⊥ : SimpleGraph (Fin N)) = 0 := by
    obtain ⟨M, hMle, _, hMc⟩ := hasMatchingOfSize_matchingNum (⊥ : SimpleGraph (Fin N))
    have := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hMle) (Set.toFinite _)
    rw [hMc, SimpleGraph.edgeSet_bot, Set.ncard_empty] at this; omega
  change a_x.length - 1 ≤ r + U + nu at hcase1A
  refine ⟨?_, ?_, ?_⟩
  ·
    intro hR1
    set q := a_x.length - 1 - r - U
    have hq_add : q + r + U = a_x.length - 1 := by clear * - hR1; omega
    have hq_le_nu : q ≤ nu := by clear * - hcase1A hq_add; omega
    have hR1_gen : ∀ R_H : SimpleGraph (Fin N), R_H ≤ H_2 → matchingNum R_H ≤ q →
        (3 ∈ C_T → 2 * sp + 2 * t + 2 * EC + 4 * g + 4 * r + 2 * U + 2 ≤ 2 * w + 1 + 2 * matchingNum (H_2 \ R_H)) ∧
        (3 ∉ C_T → 2 * sp + 2 * t + 2 * cb3 + 2 * EC + 2 * g + 3 * r ≤ 2 * w + 1 + 2 * matchingNum (H_2 \ R_H)) := by
      intro R_H hRH_le hRH_nu
      have hbd := starForest_Kstar_H2_nu_bound hD hUs_deg hax hbx hG_ax Subset.rfl Subset.rfl hRH_le
        (by clear * - hRH_nu hq_add; omega)
      have hec := bx_lhs_EC_ge hD hCT_sub hCT_ne Subset.rfl Subset.rfl hCT_gt hax_le heh_ub
      dsimp only at hbd hec
      rw [Nat.sub_self, Nat.sub_self, Nat.sub_zero, Nat.sub_zero, mul_zero, add_zero, add_zero] at hbd
      rw [Nat.sub_self, Nat.sub_self, Nat.sub_zero, Nat.sub_zero] at hec
      change 2 * b_x.length + cb3 + _ ≤ K_star.card + 2 * matchingNum (H_2 \ R_H) at hbd
      exact ⟨fun h3 => by
          have h1 := hec.1 h3
          change 2 * EC + 2 * (g + 1) + 2 * (r + U) ≤ cb3 + _ at h1
          clear * - hbd h1 hbx_eq hKcard; omega,
        fun h3 => by
          have h1 := hec.2 h3
          change 2 * EC + 2 * cb3 + r ≤ cb3 + _ at h1
          clear * - hbd h1 hbx_eq hKcard; omega⟩
    obtain ⟨R1, hR1_le, hR1_nu, hR1_bd⟩ := deg_le_two_subgraph_remove H_2 hH2_deg2 q
    rw [Nat.min_eq_left hq_le_nu] at hR1_bd
    obtain ⟨R2, hR2_le, hR2_nu, hR2_bd⟩ := deg_le_two_nu_split_succ H_2 hH2_deg2 q
    rw [Nat.min_eq_left hq_le_nu] at hR2_bd
    have hg1 := hR1_gen R1 hR1_le hR1_nu
    have hg2 := hR1_gen R2 hR2_le hR2_nu
    change matchingNum (H_2 \ R1) + q + tau1 ≤ e at hR1_bd
    change matchingNum (H_2 \ R2) + q ≤ nu + 1 at hR2_bd
    exact ⟨fun h3 => ⟨by have := hg1.1 h3; clear * - this hR1_bd hq_add hg_add hax_pos; omega,
        by have := hg2.1 h3; clear * - this hR2_bd hq_add hg_add hax_pos; omega⟩,
      fun h3 => ⟨by have := hg1.2 h3; clear * - this hR1_bd hq_add hg_add hax_pos; omega,
        by have := hg2.2 h3; clear * - this hR2_bd hq_add hg_add hax_pos; omega⟩⟩
  ·
    intro hR2_lo hR2_hi
    obtain ⟨S_U, hSU, hSU_card⟩ := Finset.exists_subset_card_eq (show a_x.length - 1 - r ≤ (Us 3).card by clear * - hR2_hi; omega)
    have hbd := starForest_Kstar_H2_nu_bound (R_H := ⊥) hD hUs_deg hax hbx hG_ax Subset.rfl hSU bot_le
      (by rw [hbot_nu, hSU_card]; clear * - hR2_lo; omega)
    have hec := bx_lhs_EC_ge hD hCT_sub hCT_ne Subset.rfl hSU hCT_gt hax_le heh_ub
    dsimp only at hbd hec
    rw [sdiff_bot, Nat.sub_self, Nat.sub_zero, mul_zero, add_zero] at hbd
    rw [Nat.sub_self, Nat.sub_zero] at hec
    change 2 * b_x.length + (cb3 - (U - S_U.card)) + _ ≤ K_star.card + 2 * (U - S_U.card) + 2 * nu at hbd
    exact ⟨fun h3 => by
        have h1 := hec.1 h3
        change 2 * EC + 2 * (g + 1) + 2 * (r + S_U.card) ≤ (cb3 - (U - S_U.card)) + _ at h1
        clear * - hbd h1 hSU_card hbx_eq hKcard hg_add hax_pos hR2_lo hR2_hi; omega,
      fun h3 => by
        have h1 := hec.2 h3
        change 2 * EC + 2 * (cb3 - (U - S_U.card)) + r ≤ (cb3 - (U - S_U.card)) + _ at h1
        exact ⟨by clear * - hbd h1 hSU_card hbx_eq hKcard hg_add hax_pos hR2_lo hR2_hi; omega,
          by clear * - hbd h1 hSU_card hbx_eq hKcard hg_add hax_pos hR2_lo hR2_hi; omega⟩⟩
  ·
    intro hR3
    obtain ⟨S_X, hSX, hSX_card⟩ := Finset.exists_subset_card_eq (show a_x.length - 1 ≤ X.card by clear * - hR3; omega)
    have hbd := starForest_Kstar_H2_nu_bound (R_H := ⊥) hD hUs_deg hax hbx hG_ax hSX (Finset.empty_subset _) bot_le
      (by rw [hbot_nu, hSX_card, Finset.card_empty]; omega)
    have hec := bx_lhs_EC_ge hD hCT_sub hCT_ne hSX (Finset.empty_subset _) hCT_gt hax_le heh_ub
    dsimp only at hbd hec
    rw [sdiff_bot, Finset.card_empty, Nat.sub_zero] at hbd
    rw [Finset.card_empty, Nat.sub_zero, add_zero] at hec
    change 2 * b_x.length + (cb3 - (r - S_X.card) - U) + _ ≤ K_star.card + 2 * (r - S_X.card) + 2 * U + 2 * nu at hbd
    exact ⟨fun h3 => by
        have h1 := hec.1 h3
        change 2 * EC + 2 * (g + 1) + 2 * S_X.card ≤ (cb3 - (r - S_X.card) - U) + _ at h1
        clear * - hbd h1 hSX_card hbx_eq hKcard hg_add hax_pos hR3; omega,
      fun h3 => by
        have h1 := hec.2 h3
        change 2 * EC + 2 * (cb3 - (r - S_X.card) - U) + S_X.card ≤ (cb3 - (r - S_X.card) - U) + _ at h1
        clear * - hbd h1 hSX_card hbx_eq hKcard hg_add hax_pos hR3; omega⟩
theorem sub3b_graph_bounds_base
    {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {K_star X U : Finset (Fin N)} (hK : OddDegDComp G D K_star)
    (hnuK : matchingNum (inducedOn G K_star) = K_star.card / 2)
    (hH2_deg2 : ∀ v : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U).degree v ≤ 2)
    {a_top b_top : List ℕ} (hbt_ge2 : 2 ≤ b_top.length)
    (hnu_ab : matchingNum G ≤ a_top.length + b_top.length - 2)
    (hsp_pos : K_star.card / 2 + X.card < a_top.length)
    {W_Dp1 : ℕ} (hW1' : W_Dp1 ≤ 1) (hWtop : W_Dp1 ≤ (D - bdryDef G D K_star) / 2) :
    let w := K_star.card / 2; let r := X.card
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U
    let H_out := deleteVertsEdges H_2 K_star
    let e := H_2.edgeSet.ncard; let nu := matchingNum H_2; let tau1 := tauK H_2 1
    let nu_out := matchingNum H_out; let b2 := bdryEdgeCount H_2 K_star
    let bdef := bdryDef G D K_star; let Dm2 := D - 2; let slack := (D - bdef) / 2 - W_Dp1
    let sp := a_top.length - (w + r); let t := b_top.length
    (tau1 ≤ nu ∧ nu + tau1 ≤ e ∧ e ≤ nu + 2 * tau1) ∧
    (nu_out ≤ nu ∧ nu ≤ nu_out + b2 ∧ nu_out + b2 ≤ e ∧ e ≤ b2 + nu_out + 2 * tau1) ∧
    (b2 ≤ bdef ∧ bdef ≤ Dm2 ∧ Dm2 ≤ 2 * slack + bdef ∧ nu_out + 2 ≤ r + sp + t) := by
  intro w r H_2 H_out e nu tau1 nu_out b2 bdef Dm2 slack sp t
  have hHout_e : H_out.edgeSet.ncard + b2 = e := Hout_edges_add_bdry
  have hHout_deg2 : ∀ v : Fin N, H_out.degree v ≤ 2 := fun v =>
    le_trans (degree_le_of_le (deleteVertsEdges_le H_2 K_star)) (hH2_deg2 v)
  have hHout_nu_le_e : nu_out ≤ H_out.edgeSet.ncard := by
    obtain ⟨M, hMle, _, hMc⟩ := hasMatchingOfSize_matchingNum H_out
    linarith only [hMc, Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hMle) (Set.toFinite _)]
  have hHout_e_ub := deg_le_two_e_le_nu_add_two_tau1 hHout_deg2
  have hHout_tau : tauK H_out 1 ≤ tau1 := tauK_mono_subgraph (deleteVertsEdges_le H_2 K_star) 1
  have hbdef_Dm2 : bdef ≤ Dm2 := hK.hb_le
  have hslack : Dm2 ≤ 2 * slack + bdef := by
    have hdiv : 2 * ((D - bdef) / 2) = D - bdef := by
      have := Nat.div_add_mod (D - bdef) 2; linarith only [this, hK.hb_par]
    have hDm : Dm2 + 2 = D := Nat.sub_add_cancel (by linarith only [hD])
    have hDb : (D - bdef) + bdef = D := Nat.sub_add_cancel (by linarith only [hDm, hbdef_Dm2])
    have hsl : slack + W_Dp1 = (D - bdef) / 2 := Nat.sub_add_cancel hWtop
    linarith only [hdiv, hDb, hDm, hsl, hW1']
  have hsp_add : sp + w + r = a_top.length := by
    have : sp + (w + r) = a_top.length := Nat.sub_add_cancel (le_of_lt hsp_pos); linarith only [this]
  have hnuG : nu_out + 2 ≤ r + sp + t := by
    have h1 := wstar_add_matchingNum_Hout_le (G := G) (K_star := K_star) (X := X) (U := U) hnuK
    change w + nu_out ≤ matchingNum G at h1
    have h4 : (a_top.length + t - 2) + 2 = a_top.length + t := Nat.sub_add_cancel (by linarith only [hbt_ge2])
    linarith only [h1, hnu_ab, hsp_add, h4]
  exact ⟨⟨deg_le_two_tauK1_le_matchingNum hH2_deg2, matchingNum_add_tauK_one_le_edges H_2,
      deg_le_two_e_le_nu_add_two_tau1 hH2_deg2⟩,
    ⟨matchingNum_mono (deleteVertsEdges_le H_2 K_star), matchingNum_H2_le_Hout_add_bdry,
      by linarith only [hHout_nu_le_e, hHout_e], by linarith only [hHout_e, hHout_e_ub, hHout_tau]⟩,
    ⟨bdryEdgeCount_le_bdryDef_H2 hK, hbdef_Dm2, hslack, hnuG⟩⟩
end Erdos561
end Mod287
