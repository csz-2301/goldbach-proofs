import Mathlib.Order.Lattice.Nat
import Conjectures.Erdos.P561.M14
import Conjectures.Erdos.P561.M18
import Conjectures.Erdos.P561.M24
import Conjectures.Erdos.P561.M41
import Conjectures.Erdos.P561.M43
import Conjectures.Erdos.P561.M44
import Conjectures.Erdos.P561.M45
/- Adapted from github.com/rleshner/erdos-561 (1abd4cd12c3782d22916dbf41f4dfaf26c8f4cbc), MIT License, Copyright (c) 2026 Robert Leshner. -/
section Mod288
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private lemma div4_le_of_mul {a b : ℕ} (h : 4 * a ≤ 4 * b) : a ≤ b := by omega
private lemma div6_le_of_mul {a b : ℕ} (h : 6 * a ≤ 6 * b) : a ≤ b := by omega
private lemma copy_deg2_c2_c3_bounds {N : ℕ} {R R_H : SimpleGraph (Fin N)}
    {K_star S : Finset (Fin N)}
    (hRH_deg : ∀ v : Fin N, ∀ T : Finset (Fin N), (∀ w ∈ T, R_H.Adj v w) → T.card ≤ 2)
    (hR_cov : ∀ x y, R.Adj x y → (x ∈ K_star ∧ y ∈ K_star) ∨ x ∈ S ∨ y ∈ S ∨ R_H.Adj x y)
    {a : List ℕ} (ha : IsValidSeq a) (cA : (starForestL a).Copy R) :
    2 * a.length + countGe a 2 ≤ K_star.card + 3 * S.card + 3 * matchingNum R_H ∧
    2 * a.length + 2 * countGe a 3 ≤ K_star.card + 4 * S.card + 2 * matchingNum R_H := by
  let starV : Fin a.length → Finset (Fin N) := fun i =>
    (Finset.univ : Finset (Fin (a[i] + 1))).image (fun l => cA ⟨i, l⟩)
  have hSV_disj : ∀ i j : Fin a.length, i ≠ j → Disjoint (starV i) (starV j) := fun i j hij =>
    Finset.disjoint_left.mpr (fun w hw1 hw2 => by
      rcases Finset.mem_image.mp hw1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hw2 with ⟨_, _, hEq⟩
      exact hij (congrArg Sigma.fst (cA.injective hEq)).symm)
  let I_S := (Finset.univ : Finset (Fin a.length)).filter (fun i => ¬ Disjoint (starV i) S)
  let I_H := ((Finset.univ : Finset (Fin a.length)) \ I_S).filter
    (fun i => ∃ l : Fin a[i], R_H.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩))
  have hIS_le : I_S.card ≤ S.card := by
    have hex : ∀ i ∈ I_S, ∃ w ∈ S, w ∈ starV i := fun i hi => by
      obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hi).2
      exact ⟨w, hw2, hw1⟩
    choose f hfS hfV using hex
    refine Finset.card_le_card_of_injOn (fun i => if h : i ∈ I_S then f i h else cA ⟨i, 0⟩)
      (fun i hi => by have hi' := Finset.mem_coe.mp hi; dsimp only; rw [dif_pos hi']; exact Finset.mem_coe.mpr (hfS i hi')) ?_
    intro i₁ hi₁ i₂ hi₂ hEq
    have hi₁' := Finset.mem_coe.mp hi₁; have hi₂' := Finset.mem_coe.mp hi₂
    dsimp only at hEq; rw [dif_pos hi₁', dif_pos hi₂'] at hEq
    by_contra hne
    exact Finset.disjoint_left.mp (hSV_disj i₁ i₂ hne) (hfV i₁ hi₁') (hEq ▸ hfV i₂ hi₂')
  have hIH_le : I_H.card ≤ matchingNum R_H :=
    starForest_hit_le_matchingNum cA (fun i hi => (Finset.mem_filter.mp hi).2)
  let k_i : Fin a.length → ℕ := fun i => (starV i ∩ K_star).card
  have hsum_K : ∑ i : Fin a.length, k_i i ≤ K_star.card := by
    rw [← Finset.card_biUnion (fun i _ j _ hij =>
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hSV_disj i j hij))]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
  have hnotS_of : ∀ i, i ∉ I_S → ∀ l : Fin (a[i] + 1), cA ⟨i, l⟩ ∉ S := fun i hi l hl =>
    hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.not_disjoint_iff.mpr
      ⟨cA ⟨i, l⟩, Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩, hl⟩⟩)
  have hK_all : ∀ i, i ∉ I_S → i ∉ I_H → a[i] + 1 ≤ k_i i := fun i hiS hiH => by
    have hnoH : ∀ l : Fin a[i], ¬ R_H.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩) := fun l hH =>
      hiH (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiS⟩, ⟨l, hH⟩⟩)
    have hsub : starV i ⊆ starV i ∩ K_star := fun w hw => by
      refine Finset.mem_inter.mpr ⟨hw, ?_⟩
      rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
      refine Fin.cases ?_ (fun l' => ?_) l
      · let l0 : Fin a[i] := ⟨0, isValidSeq_pos ha i⟩
        have hadj := cA.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l0)
        rcases hR_cov _ _ hadj with hK | h0 | h1 | hH
        · exact hK.1
        · exact absurd h0 (hnotS_of i hiS 0)
        · exact absurd h1 (hnotS_of i hiS l0.succ)
        · exact absurd hH (hnoH l0)
      · have hadj := cA.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l')
        rcases hR_cov _ _ hadj with hK | h0 | h1 | hH
        · exact hK.2
        · exact absurd h0 (hnotS_of i hiS 0)
        · exact absurd h1 (hnotS_of i hiS l'.succ)
        · exact absurd hH (hnoH l')
    have hinj : Function.Injective (fun l : Fin (a[i] + 1) => cA ⟨i, l⟩) := fun l₁ l₂ h =>
      eq_of_heq (Sigma.ext_iff.mp (cA.injective h)).2
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hc
    exact hc
  have hK_ge2_of_3 : ∀ i, i ∉ I_S → 3 ≤ a[i] → 2 ≤ k_i i := fun i hiS ha3 => by
    have hexK : ∃ l : Fin a[i], cA ⟨i, 0⟩ ∈ K_star ∧ cA ⟨i, l.succ⟩ ∈ K_star := by
      by_contra hno; push Not at hno
      have hadj_H : ∀ w ∈ (Finset.univ : Finset (Fin a[i])).image (fun l => cA ⟨i, l.succ⟩),
          R_H.Adj (cA ⟨i, 0⟩) w := fun w hw => by
        rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
        have hadj := cA.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
        rcases hR_cov _ _ hadj with hK | h0 | h1 | hH
        · exact absurd hK.2 (hno l hK.1)
        · exact absurd h0 (hnotS_of i hiS 0)
        · exact absurd h1 (hnotS_of i hiS l.succ)
        · exact hH
      have hinj : Function.Injective (fun l : Fin a[i] => cA ⟨i, l.succ⟩) := fun l₁ l₂ h =>
        Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cA.injective h)).2)
      have hc := hRH_deg (cA ⟨i, 0⟩) _ hadj_H
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hc
      omega
    obtain ⟨l, hc0, hcl⟩ := hexK
    have hne : cA ⟨i, 0⟩ ≠ cA ⟨i, l.succ⟩ := fun h =>
      Fin.succ_ne_zero l (eq_of_heq (Sigma.ext_iff.mp (cA.injective h.symm)).2)
    have hsub : ({cA ⟨i, 0⟩, cA ⟨i, l.succ⟩} : Finset (Fin N)) ⊆ starV i ∩ K_star := fun w hw => by
      rcases Finset.mem_insert.mp hw with rfl | h2
      · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hc0⟩
      · rw [Finset.mem_singleton.mp h2]
        exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩, hcl⟩
    have hc := Finset.card_le_card hsub; rwa [Finset.card_pair hne] at hc
  constructor
  · have hpt : ∀ i : Fin a.length,
        (2 + if 2 ≤ a[i] then 1 else 0) ≤ k_i i + (if i ∈ I_S then 3 else 0) + (if i ∈ I_H then 3 else 0) := fun i => by
      by_cases hiS : i ∈ I_S
      · simp [hiS]; split_ifs <;> omega
      · by_cases hiH : i ∈ I_H
        · simp [hiS, hiH]; split_ifs <;> omega
        · have hk := hK_all i hiS hiH; have hp := isValidSeq_pos ha i
          simp [hiS, hiH]; split_ifs with h2
          · change 2 ≤ a[i] at h2; omega
          · omega
    have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpt i)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter] at hs
    have hc2 : ((Finset.univ : Finset (Fin a.length)).filter (fun i => 2 ≤ a[i])).card = countGe a 2 :=
      (countGe_eq_card_fin a 2).symm
    omega
  · have hpt : ∀ i : Fin a.length,
        (2 + if 3 ≤ a[i] then 2 else 0) ≤ k_i i + (if i ∈ I_S then 4 else 0) + (if i ∈ I_H then 2 else 0) := fun i => by
      by_cases hiS : i ∈ I_S
      · simp [hiS]; split_ifs <;> omega
      · by_cases hiH : i ∈ I_H
        · simp [hiS, hiH]
          split_ifs with h3
          · have hk := hK_ge2_of_3 i hiS h3; omega
          · omega
        · have hk := hK_all i hiS hiH; have hp := isValidSeq_pos ha i
          simp [hiS, hiH]; split_ifs with h3
          · change 3 ≤ a[i] at h3; omega
          · omega
    have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpt i)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter] at hs
    have hc3 : ((Finset.univ : Finset (Fin a.length)).filter (fun i => 3 ≤ a[i])).card = countGe a 3 :=
      (countGe_eq_card_fin a 3).symm
    omega
theorem a_top_deg2_blocking_c2_c3 {N : ℕ} {G : SimpleGraph (Fin N)}
    {K_star X U : Finset (Fin N)}
    (hH2_deg2 : ∀ v : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U).degree v ≤ 2)
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hbt_ge2 : 2 ≤ b.length)
    (hs_gt : K_star.card / 2 + X.card + 1 ≤ a.length)
    (hArr : Arrows G (starForestL a) (starForestL b)) :
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U
    2 * a.length + countGe a 2 + 3 * b.length ≤
      K_star.card + 3 * X.card + 3 * U.card + 3 * matchingNum H_2 + 6 ∧
    2 * a.length + 2 * countGe a 3 + 2 * b.length ≤
      K_star.card + 4 * X.card + 4 * U.card + 2 * matchingNum H_2 + 4 := by
  intro H_2
  have hW1_nu := leaf2_W1_le_nu_succ hH2_deg2 ha hb hArr hs_gt
  change a.length + b.length - 1 ≤ (K_star.card / 2 + X.card) + U.card + matchingNum H_2 + 1 at hW1_nu
  have ht_le_Unu : b.length - 1 ≤ U.card + matchingNum H_2 := by omega
  by_cases hnu_lt : matchingNum H_2 + 1 ≤ b.length
  ·
    set q_U := U.card + matchingNum H_2 + 1 - b.length
    have hqU_le : q_U ≤ U.card := by omega
    obtain ⟨U_R, hUR_sub, hUR_card⟩ := Finset.exists_subset_card_eq hqU_le
    let R : SimpleGraph (Fin N) :=
      { Adj := fun x y => G.Adj x y ∧ ((x ∈ K_star ∧ y ∈ K_star) ∨ x ∈ X ∪ U_R ∨ y ∈ X ∪ U_R)
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨a1, a2⟩ => Or.inl ⟨a2, a1⟩)
          (fun h => h.elim (fun h3 => Or.inr (Or.inr h3)) (fun h3 => Or.inr (Or.inl h3)))⟩⟩
        loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
    have hcA_ex : starForestL a ⊑ R := by
      rcases hArr R (fun _ _ h => h.1) with hred | ⟨⟨cB⟩⟩
      · exact hred
      · exfalso
        have hB_cov : ∀ x y, (G \ R).Adj x y → (false = true ∧ x ∈ K_star ∧ y ∈ K_star) ∨
            x ∈ U \ U_R ∨ y ∈ U \ U_R ∨ H_2.Adj x y := fun x y ⟨hGxy, hnotR⟩ => by
          by_contra hno; push Not at hno
          rcases hno with ⟨_, hxU, hyU, hnotH⟩
          have hnotK : ¬ (x ∈ K_star ∧ y ∈ K_star) := fun h => hnotR ⟨hGxy, Or.inl h⟩
          have hxX : x ∉ X := fun h => hnotR ⟨hGxy, Or.inr (Or.inl (Finset.mem_union_left _ h))⟩
          have hyX : y ∉ X := fun h => hnotR ⟨hGxy, Or.inr (Or.inr (Finset.mem_union_left _ h))⟩
          have hxUR : x ∉ U_R := fun h => hnotR ⟨hGxy, Or.inr (Or.inl (Finset.mem_union_right _ h))⟩
          have hyUR : y ∉ U_R := fun h => hnotR ⟨hGxy, Or.inr (Or.inr (Finset.mem_union_right _ h))⟩
          have hxU' : x ∉ U := fun h => hxU (Finset.mem_sdiff.mpr ⟨h, hxUR⟩)
          have hyU' : y ∉ U := fun h => hyU (Finset.mem_sdiff.mpr ⟨h, hyUR⟩)
          exact hnotH ⟨⟨⟨hGxy, fun h => hnotK ⟨h.1, h.2.1⟩⟩, hxX, hyX⟩, hxU', hyU'⟩
        have hb_le := starForest_len_le_cover_matching false hB_cov hb cB
        simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hb_le
        have hUsdiff : (U \ U_R).card = U.card - q_U := by rw [Finset.card_sdiff_of_subset hUR_sub, hUR_card]
        omega
    obtain ⟨cA⟩ := hcA_ex
    have hbot_deg : ∀ v : Fin N, ∀ T : Finset (Fin N), (∀ w ∈ T, (⊥ : SimpleGraph (Fin N)).Adj v w) → T.card ≤ 2 :=
      fun _ T hT => by
        have hT0 : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun w hw => hT w hw)
        rw [hT0]; simp
    have hbot_nu : matchingNum (⊥ : SimpleGraph (Fin N)) = 0 := by
      apply Nat.eq_zero_of_le_zero
      obtain ⟨M, hMle, _, hMc⟩ := hasMatchingOfSize_matchingNum (⊥ : SimpleGraph (Fin N))
      have hMe : M = ⊥ := le_bot_iff.mp hMle
      subst hMe; simp at hMc; omega
    have hcov : ∀ x y, R.Adj x y → (x ∈ K_star ∧ y ∈ K_star) ∨ x ∈ X ∪ U_R ∨ y ∈ X ∪ U_R ∨ (⊥ : SimpleGraph (Fin N)).Adj x y :=
      fun _ _ h => h.2.elim Or.inl (fun h2 => h2.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inl))
    have hbd := copy_deg2_c2_c3_bounds (R := R) (R_H := ⊥) hbot_deg hcov ha cA
    rw [hbot_nu] at hbd
    have hcu := Finset.card_union_le X U_R
    omega
  ·
    set q := matchingNum H_2 + 2 - b.length
    have hq_le : q ≤ matchingNum H_2 := by omega
    obtain ⟨R_H, hRH_le, hRH_nu, hRH_bd⟩ := deg_le_two_nu_drop_exact_minus_one hH2_deg2 hq_le
    change matchingNum (H_2 \ R_H) + q ≤ matchingNum H_2 + 1 at hRH_bd
    let R : SimpleGraph (Fin N) :=
      { Adj := fun x y => G.Adj x y ∧ ((x ∈ K_star ∧ y ∈ K_star) ∨ x ∈ X ∪ U ∨ y ∈ X ∪ U ∨ R_H.Adj x y)
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨a1, a2⟩ => Or.inl ⟨a2, a1⟩)
          (fun h => h.elim (fun h3 => Or.inr (Or.inr (Or.inl h3)))
            (fun h => h.elim (fun h3 => Or.inr (Or.inl h3)) (fun h3 => Or.inr (Or.inr (Or.inr h3.symm)))))⟩⟩
        loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
    have hcA_ex : starForestL a ⊑ R := by
      rcases hArr R (fun _ _ h => h.1) with hred | ⟨⟨cB⟩⟩
      · exact hred
      · exfalso
        have hB_le : G \ R ≤ H_2 \ R_H := fun x y ⟨hGxy, hnotR⟩ => by
          have hnotK : ¬ (x ∈ K_star ∧ y ∈ K_star) := fun h => hnotR ⟨hGxy, Or.inl h⟩
          have hxX : x ∉ X := fun h => hnotR ⟨hGxy, Or.inr (Or.inl (Finset.mem_union_left _ h))⟩
          have hyX : y ∉ X := fun h => hnotR ⟨hGxy, Or.inr (Or.inr (Or.inl (Finset.mem_union_left _ h)))⟩
          have hxU : x ∉ U := fun h => hnotR ⟨hGxy, Or.inr (Or.inl (Finset.mem_union_right _ h))⟩
          have hyU : y ∉ U := fun h => hnotR ⟨hGxy, Or.inr (Or.inr (Or.inl (Finset.mem_union_right _ h)))⟩
          exact ⟨⟨⟨⟨hGxy, fun h => hnotK ⟨h.1, h.2.1⟩⟩, hxX, hyX⟩, hxU, hyU⟩,
            fun hRH => hnotR ⟨hGxy, Or.inr (Or.inr (Or.inr hRH))⟩⟩
        have hnuB : matchingNum (G \ R) < b.length :=
          lt_of_le_of_lt (matchingNum_mono hB_le) (by omega)
        exact not_copy_starForest_of_matchingNum_lt hb hnuB ⟨cB⟩
    obtain ⟨cA⟩ := hcA_ex
    have hRH_deg : ∀ v : Fin N, ∀ T : Finset (Fin N), (∀ w ∈ T, R_H.Adj v w) → T.card ≤ 2 := fun v T hT => by
      have hsub : T ⊆ R_H.neighborFinset v := fun w hw => (mem_neighborFinset ..).mpr (hT w hw)
      exact le_trans (Finset.card_le_card hsub) (by rw [R_H.card_neighborFinset_eq_degree]; exact le_trans (SimpleGraph.degree_le_of_le hRH_le) (hH2_deg2 v))
    have hbd := copy_deg2_c2_c3_bounds (R := R) (R_H := R_H) hRH_deg (fun _ _ h => h.2) ha cA
    have hcu := Finset.card_union_le X U
    omega
lemma u1_le_xstar_sum_eq {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d) {x₀ x_star x : ℕ}
    (hx_S : x_star ∈ S) (hxS : x ∈ S)
    (hmem_x : (n.drop x_star, m.drop (d - x_star)) ∈ shiftFam n m d S 0)
    (hmem_x' : (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0)
    {w_star : ℕ} (hax_le : (n.drop x_star).length ≤ w_star)
    (hx_max : ∀ y ∈ S, x₀ < y → (n.drop y, m.drop (d - y)) ∈ shiftFam n m d S 0 →
      (n.drop y).length ≤ w_star → y ≤ x_star)
    (hlt : x₀ < x) {h : ℕ} (hcb_pos : 1 ≤ countGe (m.drop (d - x)) h) :
    x ≤ x_star ∧ 1 ≤ countGe (m.drop (d - x_star)) h ∧
    (n.drop x).length + countGe (m.drop (d - x)) h =
      (n.drop x_star).length + countGe (m.drop (d - x_star)) h := by
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have hax_pos : 1 ≤ (n.drop x_star).length := isValidSeq_length_pos (hF_val _ hmem_x).1
  have hx_le : x ≤ x_star := by
    by_contra hgt; push Not at hgt
    have hlen_le : (n.drop x).length ≤ (n.drop x_star).length := by
      rw [List.length_drop, List.length_drop]; omega
    exact absurd (hx_max x hxS hlt hmem_x' (le_trans hlen_le hax_le)) (by omega)
  have h1 : (n.drop x).length = n.length - x := List.length_drop
  have h2 : (n.drop x_star).length = n.length - x_star := List.length_drop
  have h3 : countGe (m.drop (d - x)) h = countGe m h - (d - x) := ns_countGe_drop_antitone hm.2.2 (d - x) h
  have h4 : countGe (m.drop (d - x_star)) h = countGe m h - (d - x_star) := ns_countGe_drop_antitone hm.2.2 (d - x_star) h
  have hd1 := hS x hxS; have hd2 := hS x_star hx_S
  refine ⟨hx_le, by omega, by omega⟩
theorem gap3_leaf2_sub3c
    {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) {x₀ x_star : ℕ} (hx₀S : x₀ ∈ S) (hx_S : x_star ∈ S)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (hmem_x : (n.drop x_star, m.drop (d - x_star)) ∈ shiftFam n m d S 0)
    (ha_eq : a_top = n.drop x₀) (hb_eq : b_top = m.drop (d - x₀))
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (hcb2 : countGe b_top 2 = 1) (hbt_ge2 : 2 ≤ b_top.length)
    (hW1_eq : layerW (shiftFam n m d S 0) 1 = a_top.length + b_top.length - 1)
    {K_star X : Finset (Fin N)} (hK : OddDegDComp G D K_star)
    (hG_lb : D * (K_star.card / 2 + X.card) + (D - bdryDef G D K_star) / 2 +
      (deleteVertsEdges (delIntEdges G K_star) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    (hWtop : layerW (shiftFam n m d S 0) (D + 1) ≤ (D - bdryDef G D K_star) / 2)
    {Us : ℕ → Finset (Fin N)}
    (hUs_deg_3D : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1)
    (hUs_e : 2 * (Us 3).card + (∑ h ∈ Finset.Icc 3 (D - 1), (Us h).card) +
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)).edgeSet.ncard ≤
      (deleteVertsEdges (delIntEdges G K_star) X).edgeSet.ncard)
    (hc2_le_Δ : countGe a_top 2 ≤ K_star.card / 2 + X.card)
    (hax_le : (n.drop x_star).length ≤ K_star.card / 2)
    (hx_max : ∀ y ∈ S, x₀ < y → (n.drop y, m.drop (d - y)) ∈ shiftFam n m d S 0 →
      (n.drop y).length ≤ K_star.card / 2 → y ≤ x_star)
    (hbx_len : (n.drop x_star).length + (m.drop (d - x_star)).length = a_top.length + b_top.length)
    (hcbx2 : countGe (m.drop (d - x_star)) 2 = (a_top.length - (n.drop x_star).length) + 1)
    (hbx_leD : ∀ i : Fin (m.drop (d - x_star)).length, (m.drop (d - x_star))[i] ≤ D)
    {C_T : Finset ℕ}
    (hCT_def : C_T = (Finset.Icc 3 D).filter (fun h =>
      K_star.card / 2 + X.card < (n.drop x_star).length + countGe (m.drop (d - x_star)) h - 1 ∧
      layerW (shiftFam n m d S 0) h ≤ (n.drop x_star).length + countGe (m.drop (d - x_star)) h - 1))
    (hW2_tau : layerW (shiftFam n m d S 0) 2 ≤ K_star.card / 2 + X.card + (Us 3).card +
      tauK (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)) 1)
    (hWh_out : ∀ h ∈ Finset.Icc 3 D \ C_T,
      layerW (shiftFam n m d S 0) h ≤ K_star.card / 2 + X.card + (if h ≤ D - 1 then (Us h).card else 0))
    (hcaseB : X.card + (Us 3).card +
      matchingNum (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)) <
      (n.drop x_star).length - 1)
    (hCT_ne : C_T.Nonempty) (h3_not_CT : 3 ∉ C_T) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set w_star := K_star.card / 2
  set r := X.card
  set Δ := w_star + r
  set U := Us 3
  set H := deleteVertsEdges (delIntEdges G K_star) X
  set H_2 := deleteVertsEdges H U
  set a_x := n.drop x_star
  set b_x := m.drop (d - x_star)
  have hF_val : IsValidFam F := isValidFam_shiftFam hn hm d S 0
  have ha_val := (hF_val _ hmem).1
  have hb_val := (hF_val _ hmem).2
  have hax_val := (hF_val _ hmem_x).1
  have hbx_val := (hF_val _ hmem_x).2
  have hH2_deg2 : ∀ v : Fin N, H_2.degree v ≤ 2 := fun v => by
    have h1 := hUs_deg_3D 3 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) v
    rw [if_pos (by omega : 3 ≤ D - 1)] at h1; exact h1
  have hLF_eq : targetLFam F = layerW F 1 + layerW F 2 + (∑ h ∈ Finset.Icc 3 D, layerW F h) + layerW F (D + 1) := by
    rw [targetLFam_eq_sum_layerW_D hF_val hell]
    have hsp1 : Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) := by ext x; simp; omega
    have hsp2 : Finset.Icc 1 D = insert 1 (insert 2 (Finset.Icc 3 D)) := by ext x; simp; omega
    rw [hsp1, Finset.sum_insert (by simp), hsp2, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    omega
  let Us' : ℕ → ℕ := fun h => if h ≤ D - 1 then (Us h).card else 0
  have hUs_3D_eq : ∑ h ∈ Finset.Icc 3 D, Us' h = ∑ h ∈ Finset.Icc 3 (D - 1), (Us h).card := by
    have hsp : Finset.Icc 3 D = insert D (Finset.Icc 3 (D - 1)) := by ext x; simp; omega
    rw [hsp, Finset.sum_insert (by simp; omega)]
    have hD0 : Us' D = 0 := if_neg (by omega)
    rw [hD0, zero_add]
    exact Finset.sum_congr rfl (fun h hh => if_pos (Finset.mem_Icc.mp hh).2)
  suffices hmain : layerW F 1 + layerW F 2 + (∑ h ∈ Finset.Icc 3 D, layerW F h) ≤
      D * Δ + 2 * U.card + (∑ h ∈ Finset.Icc 3 (D - 1), (Us h).card) + H_2.edgeSet.ncard by
    linarith only [hLF_eq, hmain, hUs_e, hG_lb, hWtop]
  have hCT_sub : C_T ⊆ Finset.Icc 3 D := by rw [hCT_def]; exact Finset.filter_subset ..
  have hCT_gt : ∀ h ∈ C_T, Δ < a_x.length + countGe b_x h - 1 := fun h hh => by
    rw [hCT_def] at hh; exact (Finset.mem_filter.mp hh).2.1
  have hWh_in : ∀ h ∈ C_T, layerW F h ≤ a_x.length + countGe b_x h - 1 := fun h hh => by
    rw [hCT_def] at hh; exact (Finset.mem_filter.mp hh).2.2
  obtain ⟨h₀, hh₀⟩ := hCT_ne
  have hh₀_I : h₀ ∈ Finset.Icc 3 D := hCT_sub hh₀
  have hcbx3_gt : Δ < a_x.length + countGe b_x 3 - 1 := by
    have h1 := hCT_gt h₀ hh₀
    have h2 := ns_countGe_antitone b_x (Finset.mem_Icc.mp hh₀_I).1
    omega
  have hW3_gt : a_x.length + countGe b_x 3 - 1 < layerW F 3 := by
    by_contra hle; push Not at hle
    exact h3_not_CT (by rw [hCT_def]; exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hcbx3_gt, hle⟩)
  have hW3_c3 : layerW F 3 ≤ countGe a_top 3 + b_top.length - 1 := by
    rcases shiftFam_layerW_h_cases hn hm hS hx₀S ha_eq hb_eq hb_val hb2 hcb2 (le_rfl : 3 ≤ 3) with h1 | h2 | h3
    · change layerW F 3 ≤ _ at h1
      have hc2' : countGe a_top (3 - 1) ≤ Δ := hc2_le_Δ
      rcases max_cases (countGe a_top 3 + b_top.length - 1) (countGe a_top (3 - 1)) with ⟨hm1, _⟩ | ⟨hm2, _⟩
      · rw [hm1] at h1; exact h1
      · rw [hm2] at h1; omega
    · exfalso
      rcases h2 with ⟨x, hxS, hlt, hmem_x', hcb_pos, hWle⟩
      change layerW F 3 ≤ _ at hWle
      have hEq := (u1_le_xstar_sum_eq hn hm hS hx_S hxS hmem_x hmem_x' hax_le hx_max hlt hcb_pos).2.2
      change (n.drop x).length + countGe (m.drop (d - x)) 3 = a_x.length + countGe b_x 3 at hEq
      omega
    · exfalso
      rcases h3 with ⟨_, _, u, v, _, _, hu2, hv3, huv, _, _, _⟩
      omega
  have hs_gt : Δ + 1 ≤ a_top.length := by
    have h1 := ns_countGe_antitone b_x (show 2 ≤ 3 by decide)
    omega
  set s' := a_top.length - Δ
  have hs'_pos : 1 ≤ s' := by omega
  have hs_eq : a_top.length = Δ + s' := by omega
  set g := w_star - a_x.length
  have hax_g : a_x.length + g = w_star := Nat.add_sub_of_le hax_le
  have hK_card : K_star.card = 2 * w_star + 1 := by have := oddDegDComp_card_eq hK; omega
  have hblk := (a_top_deg2_blocking_c2_c3 hH2_deg2 ha_val hb_val hbt_ge2 hs_gt (hG _ hmem)).2
  change 2 * a_top.length + 2 * countGe a_top 3 + 2 * b_top.length ≤
    K_star.card + 4 * r + 4 * U.card + 2 * matchingNum H_2 + 4 at hblk
  have h2W3_blk : 2 * layerW F 3 + 2 * s' ≤ 2 * r + 3 + 4 * U.card + 2 * matchingNum H_2 := by omega
  have hW3_out : layerW F 3 ≤ Δ + U.card := by
    have h1 := hWh_out 3 (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, h3_not_CT⟩)
    change layerW F 3 ≤ Δ + Us' 3 at h1
    have hU3 : Us' 3 = U.card := if_pos (by omega)
    omega
  obtain ⟨hstar_bx, he_ub⟩ := u1_caseB_bx_star_and_he_ub hD hK hUs_deg_3D
    hax_val hbx_val hbx_leD (hG _ hmem_x) hax_le hcaseB
  change 2 * b_x.length + countGe b_x 2 + (∑ h ∈ Finset.Icc 3 D, countGe b_x h) +
      (a_x.length - 1 - (r + U.card + matchingNum H_2)) ≤ 2 * w_star + 1 at hstar_bx
  change ∀ h ∈ Finset.Icc 3 D,
      countGe b_x h ≤ r + Us' h + 2 * (w_star - a_x.length + 1) at he_ub
  have hstar_exp : 2 * g + 3 * s' + 2 * r + 2 * b_top.length + (∑ h ∈ Finset.Icc 3 D, countGe b_x h) ≤
      w_star + 1 + U.card + matchingNum H_2 := by
    have hcbx2_eq : countGe b_x 2 = g + r + s' + 1 := by omega
    have hdel_eq : a_x.length - 1 - (r + U.card + matchingNum H_2) + (r + U.card + matchingNum H_2) =
        a_x.length - 1 := Nat.sub_add_cancel (by omega)
    omega
  have hCT_sub4 : C_T ⊆ Finset.Icc 4 D := fun h hh => by
    have hI := Finset.mem_Icc.mp (hCT_sub hh)
    have hne : h ≠ 3 := fun heq => h3_not_CT (heq ▸ hh)
    exact Finset.mem_Icc.mpr ⟨by omega, hI.2⟩
  have hCT_le4 : C_T.card ≤ D - 3 := by
    have := Finset.card_le_card hCT_sub4; rw [Nat.card_Icc] at this; omega
  have hsum_3D_split : ∑ h ∈ Finset.Icc 3 D, layerW F h = layerW F 3 + ∑ h ∈ Finset.Icc 4 D, layerW F h := by
    have hsp : Finset.Icc 3 D = insert 3 (Finset.Icc 4 D) := by ext x; simp; omega
    rw [hsp, Finset.sum_insert (by simp)]
  have hUs_3D_split : ∑ h ∈ Finset.Icc 3 (D - 1), (Us h).card = U.card + ∑ h ∈ Finset.Icc 4 D, Us' h := by
    rw [← hUs_3D_eq]
    have hsp : Finset.Icc 3 D = insert 3 (Finset.Icc 4 D) := by ext x; simp; omega
    rw [hsp, Finset.sum_insert (by simp)]
    have hU3 : Us' 3 = U.card := if_pos (by omega)
    rw [hU3]
  have hsum_4D_part : ∑ h ∈ Finset.Icc 4 D, layerW F h ≤
      ((D - 3) - C_T.card) * Δ + (∑ h ∈ Finset.Icc 4 D \ C_T, Us' h) + ∑ h ∈ C_T, layerW F h := by
    have hunion : (Finset.Icc 4 D \ C_T) ∪ C_T = Finset.Icc 4 D := Finset.sdiff_union_of_subset hCT_sub4
    conv_lhs => rw [← hunion, Finset.sum_union Finset.sdiff_disjoint]
    have h1 : ∑ h ∈ Finset.Icc 4 D \ C_T, layerW F h ≤
        ((D - 3) - C_T.card) * Δ + ∑ h ∈ Finset.Icc 4 D \ C_T, Us' h := by
      have hle : ∑ h ∈ Finset.Icc 4 D \ C_T, layerW F h ≤ ∑ h ∈ Finset.Icc 4 D \ C_T, (Δ + Us' h) :=
        Finset.sum_le_sum (fun h hh => hWh_out h (Finset.mem_sdiff.mpr
          ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hh).1).1; omega,
            (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hh).1).2⟩, (Finset.mem_sdiff.mp hh).2⟩))
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.card_sdiff,
          Finset.inter_eq_left.mpr hCT_sub4, Nat.card_Icc] at hle
      have hc : D + 1 - 4 = D - 3 := by omega
      rwa [hc] at hle
    exact Nat.add_le_add_right h1 _
  have hhe_CT : ∑ h ∈ C_T, layerW F h ≤ C_T.card * Δ + (∑ h ∈ C_T, Us' h) + C_T.card * (g + 1) := by
    have hpt : ∀ h ∈ C_T, layerW F h ≤ Δ + Us' h + (g + 1) := fun h hh => by
      have h1 := hWh_in h hh; have h2 := he_ub h (hCT_sub hh); omega
    have hs := Finset.sum_le_sum hpt
    have hsR : ∑ h ∈ C_T, (Δ + Us' h + (g + 1)) = C_T.card * Δ + (∑ h ∈ C_T, Us' h) + C_T.card * (g + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
          smul_eq_mul, smul_eq_mul]
    rwa [hsR] at hs
  have hstar_CT : (∑ h ∈ C_T, layerW F h) + C_T.card * (g + r + 1) + 3 * g + 3 * r + 3 * s' + 2 * b_top.length + 2 ≤
      C_T.card * Δ + w_star + 1 + U.card + matchingNum H_2 := by
    have hsub_sum : countGe b_x 3 + ∑ h ∈ C_T, countGe b_x h ≤ ∑ h ∈ Finset.Icc 3 D, countGe b_x h := by
      have hsub : insert 3 C_T ⊆ Finset.Icc 3 D := Finset.insert_subset (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) hCT_sub
      have h1 := Finset.sum_le_sum_of_subset (f := fun h => countGe b_x h) hsub
      rwa [Finset.sum_insert h3_not_CT] at h1
    have hcb3_lb : g + r + 2 ≤ countGe b_x 3 := by omega
    have hpt : ∀ h ∈ C_T, layerW F h + (g + r + 1) ≤ Δ + countGe b_x h := fun h hh => by
      have h1 := hWh_in h hh; omega
    have hs := Finset.sum_le_sum hpt
    have hsL : ∑ h ∈ C_T, (layerW F h + (g + r + 1)) = (∑ h ∈ C_T, layerW F h) + C_T.card * (g + r + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    have hsR : ∑ h ∈ C_T, (Δ + countGe b_x h) = C_T.card * Δ + ∑ h ∈ C_T, countGe b_x h := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    rw [hsL, hsR] at hs
    linarith only [hs, hsub_sum, hcb3_lb, hstar_exp]
  have hmul_sub : ((D - 3) - C_T.card) * Δ + C_T.card * Δ = (D - 3) * Δ := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hCT_le4]
  have hUs_split : (∑ h ∈ Finset.Icc 4 D \ C_T, Us' h) + ∑ h ∈ C_T, Us' h = ∑ h ∈ Finset.Icc 4 D, Us' h := by
    rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hCT_sub4]
  have hsum_4D_2x : 2 * (∑ h ∈ Finset.Icc 4 D, layerW F h) + 3 * g + 3 * r + 3 * s' + 2 * b_top.length + 2 ≤
      2 * ((D - 3) * Δ) + 2 * (∑ h ∈ Finset.Icc 4 D, Us' h) + w_star + 1 + U.card + matchingNum H_2 := by
    have hmul_gr : C_T.card * (g + 1) ≤ C_T.card * (g + r + 1) := Nat.mul_le_mul_left _ (by omega)
    have hUs_nn : 0 ≤ ∑ h ∈ C_T, Us' h := Nat.zero_le _
    linarith only [hsum_4D_part, hmul_sub, hUs_split, hhe_CT, hstar_CT, hmul_gr, hUs_nn]
  have hH2_nt : matchingNum H_2 + tauK H_2 1 ≤ H_2.edgeSet.ncard := matchingNum_add_tauK_one_le_edges H_2
  have hD3 : D * Δ = 3 * Δ + (D - 3) * Δ := by
    have h1 : 3 + (D - 3) = D := by omega
    calc D * Δ = (3 + (D - 3)) * Δ := by rw [h1]
      _ = 3 * Δ + (D - 3) * Δ := Nat.add_mul ..
  have hΔ_def : Δ = w_star + r := rfl
  have h4W1' : 4 * layerW F 1 + 4 ≤ 4 * Δ + 4 * s' + 4 * b_top.length := by omega
  rw [hsum_3D_split, hUs_3D_split, hD3]
  refine div4_le_of_mul ?_
  linarith only [h4W1', hW2_tau, hW3_out, h2W3_blk, hsum_4D_2x, hH2_nt, hΔ_def]
private lemma sub3d_sum_3Dm1_2x {D w_star r ax s' t U_c nu : ℕ}
    {F : Finset (List ℕ × List ℕ)} {b_x : List ℕ} {C_T : Finset ℕ} {Us' : ℕ → ℕ}
    (hD : 4 ≤ D) (hax_pos : 1 ≤ ax) (hax_le : ax ≤ w_star) (hUs3 : Us' 3 = U_c)
    (hCT_sub : C_T ⊆ Finset.Icc 3 D) (h3_in_CT : 3 ∈ C_T)
    (hWh_out : ∀ h ∈ Finset.Icc 3 D \ C_T, layerW F h ≤ (w_star + r) + Us' h)
    (hWh_in : ∀ h ∈ C_T, layerW F h ≤ ax + countGe b_x h - 1)
    (he_ub : ∀ h ∈ Finset.Icc 3 D, countGe b_x h ≤ r + Us' h + 2 * (w_star - ax + 1))
    (hstar_exp : 2 * (w_star - ax) + 3 * s' + 2 * r + 2 * t + (∑ h ∈ Finset.Icc 3 D, countGe b_x h) ≤
      w_star + 1 + U_c + nu) :
    2 * (∑ h ∈ Finset.Icc 3 (D - 1), layerW F h) + 2 * (w_star - ax) + 3 * s' + 2 * r + 2 * t ≤
      2 * ((D - 3) * (w_star + r)) + 2 * (∑ h ∈ Finset.Icc 3 (D - 1), Us' h) + w_star + 1 + nu := by
  set Δ := w_star + r
  set g := w_star - ax
  set C_T' := C_T.erase D
  have h3_in_CT' : 3 ∈ C_T' := Finset.mem_erase.mpr ⟨by omega, h3_in_CT⟩
  have hCT'_sub : C_T' ⊆ Finset.Icc 3 (D - 1) := fun h hh => by
    have h1 := hCT_sub (Finset.mem_of_mem_erase hh)
    have hne := Finset.ne_of_mem_erase hh
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h1).1, by have := (Finset.mem_Icc.mp h1).2; omega⟩
  have hCT'_le : C_T'.card ≤ D - 3 := by
    have := Finset.card_le_card hCT'_sub; rw [Nat.card_Icc] at this; omega
  have hmul_sub' : ((D - 3) - C_T'.card) * Δ + C_T'.card * Δ = (D - 3) * Δ := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hCT'_le]
  have hUs_split' : (∑ h ∈ Finset.Icc 3 (D - 1) \ C_T', Us' h) + ∑ h ∈ C_T', Us' h =
      ∑ h ∈ Finset.Icc 3 (D - 1), Us' h := by
    rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hCT'_sub]
  have hUs_CT'_ge : U_c ≤ ∑ h ∈ C_T', Us' h := by
    rw [← hUs3]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) h3_in_CT'
  have hsum_3Dm1_part : ∑ h ∈ Finset.Icc 3 (D - 1), layerW F h ≤
      ((D - 3) - C_T'.card) * Δ + (∑ h ∈ Finset.Icc 3 (D - 1) \ C_T', Us' h) + ∑ h ∈ C_T', layerW F h := by
    have hunion : (Finset.Icc 3 (D - 1) \ C_T') ∪ C_T' = Finset.Icc 3 (D - 1) := Finset.sdiff_union_of_subset hCT'_sub
    conv_lhs => rw [← hunion, Finset.sum_union Finset.sdiff_disjoint]
    have h1 : ∑ h ∈ Finset.Icc 3 (D - 1) \ C_T', layerW F h ≤
        ((D - 3) - C_T'.card) * Δ + ∑ h ∈ Finset.Icc 3 (D - 1) \ C_T', Us' h := by
      have hle : ∑ h ∈ Finset.Icc 3 (D - 1) \ C_T', layerW F h ≤ ∑ h ∈ Finset.Icc 3 (D - 1) \ C_T', (Δ + Us' h) :=
        Finset.sum_le_sum (fun h hh => by
          have hI : h ∈ Finset.Icc 3 D := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_sdiff.mp hh).1).1,
            le_trans (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hh).1).2 (by omega)⟩
          have hnotC : h ∉ C_T := fun hC => (Finset.mem_sdiff.mp hh).2 (Finset.mem_erase.mpr ⟨by
            have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hh).1).2; omega, hC⟩)
          exact hWh_out h (Finset.mem_sdiff.mpr ⟨hI, hnotC⟩))
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.card_sdiff,
          Finset.inter_eq_left.mpr hCT'_sub, Nat.card_Icc] at hle
      have hc : D - 1 + 1 - 3 = D - 3 := by omega
      rwa [hc] at hle
    exact Nat.add_le_add_right h1 _
  have hhe_CT' : ∑ h ∈ C_T', layerW F h ≤ C_T'.card * Δ + (∑ h ∈ C_T', Us' h) + C_T'.card * (g + 1) := by
    have hpt : ∀ h ∈ C_T', layerW F h ≤ Δ + Us' h + (g + 1) := fun h hh => by
      have h1 := hWh_in h (Finset.mem_of_mem_erase hh)
      have h2 := he_ub h (hCT_sub (Finset.mem_of_mem_erase hh)); omega
    have hs := Finset.sum_le_sum hpt
    have hsR : ∑ h ∈ C_T', (Δ + Us' h + (g + 1)) = C_T'.card * Δ + (∑ h ∈ C_T', Us' h) + C_T'.card * (g + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
          smul_eq_mul, smul_eq_mul]
    rwa [hsR] at hs
  have hstar_CT' : (∑ h ∈ C_T', layerW F h) + C_T'.card * (g + r + 1) + 2 * g + 3 * s' + 2 * r + 2 * t ≤
      C_T'.card * Δ + w_star + 1 + U_c + nu := by
    have hsub_sum : ∑ h ∈ C_T', countGe b_x h ≤ ∑ h ∈ Finset.Icc 3 D, countGe b_x h :=
      Finset.sum_le_sum_of_subset (Finset.Subset.trans (Finset.erase_subset D C_T) hCT_sub)
    have hpt : ∀ h ∈ C_T', layerW F h + (g + r + 1) ≤ Δ + countGe b_x h := fun h hh => by
      have h1 := hWh_in h (Finset.mem_of_mem_erase hh); omega
    have hs := Finset.sum_le_sum hpt
    have hsL : ∑ h ∈ C_T', (layerW F h + (g + r + 1)) = (∑ h ∈ C_T', layerW F h) + C_T'.card * (g + r + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    have hsR : ∑ h ∈ C_T', (Δ + countGe b_x h) = C_T'.card * Δ + ∑ h ∈ C_T', countGe b_x h := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    rw [hsL, hsR] at hs
    linarith only [hs, hsub_sum, hstar_exp]
  have hmul_gr : C_T'.card * (g + 1) ≤ C_T'.card * (g + r + 1) := Nat.mul_le_mul_left _ (by omega)
  linarith only [hsum_3Dm1_part, hmul_sub', hUs_split', hhe_CT', hstar_CT', hmul_gr, hUs_CT'_ge]
private lemma sub3d_final_arith {D w_star r g s' t U_c nu tau1 eH2 c2 W1 W2 WD S_W S_U : ℕ}
    (hW1 : W1 + 1 ≤ (w_star + r) + s' + t)
    (hW2_tau : W2 ≤ (w_star + r) + U_c + tau1)
    (hW2_max : W2 ≤ max (c2 + t - 1) ((w_star + r) + s'))
    (hWD_c2 : WD + 1 ≤ c2)
    (hWD_Δ : WD + 1 ≤ w_star + r)
    (hsum : 2 * S_W + 2 * g + 3 * s' + 2 * r + 2 * t ≤ 2 * ((D - 3) * (w_star + r)) + 2 * S_U + w_star + 1 + nu)
    (h3c2 : 3 * s' + 3 * c2 + 3 * nu ≤ w_star + 2 + 3 * r + 6 * U_c + 3 * eH2)
    (hcomb : 5 * s' + 4 * c2 + 3 * t ≤ w_star + 4 * r + 9 * U_c + 3 * eH2 + 9)
    (hnt : nu + tau1 ≤ eH2)
    (ht : 2 ≤ t) :
    W1 + W2 + (S_W + WD) ≤ 3 * (w_star + r) + (D - 3) * (w_star + r) + 2 * U_c + S_U + eH2 := by
  rcases le_max_iff.mp hW2_max with hW2_c2 | hW2_s
  · have hW2_c2' : W2 + 1 ≤ c2 + t := by omega
    refine div6_le_of_mul ?_
    linarith only [hW1, hW2_c2', hW2_tau, hsum, hWD_c2, hWD_Δ, hcomb, hnt]
  · refine div6_le_of_mul ?_
    linarith only [hW1, hW2_s, hsum, hWD_c2, h3c2]
private lemma sub3d_WD_le_c2 {D d x₀ x_star w_star : ℕ} (hD : 4 ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hx₀S : x₀ ∈ S) (hx_S : x_star ∈ S)
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (hmem_x : (n.drop x_star, m.drop (d - x_star)) ∈ shiftFam n m d S 0)
    (ha_eq : a_top = n.drop x₀) (hb_eq : b_top = m.drop (d - x₀))
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (hcaD1 : countGe a_top D = 1) (hcb2 : countGe b_top 2 = 1)
    (hax_le : (n.drop x_star).length ≤ w_star)
    (hx_max : ∀ y ∈ S, x₀ < y → (n.drop y, m.drop (d - y)) ∈ shiftFam n m d S 0 →
      (n.drop y).length ≤ w_star → y ≤ x_star)
    (hnot_WD : ¬ (layerW (shiftFam n m d S 0) D ≤ max (max b_top.length (countGe a_top 3))
      (if countGe (m.drop (d - x_star)) D = 0 then 0 else (n.drop x_star).length + countGe (m.drop (d - x_star)) D - 1))) :
    layerW (shiftFam n m d S 0) D ≤ countGe a_top 2 - 1 := by
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have hb_val := (hF_val _ hmem).2
  rcases shiftFam_layerW_h_cases hn hm hS hx₀S ha_eq hb_eq hb_val hb2 hcb2 (by omega : 3 ≤ D) with h1 | h2 | h3
  · exfalso
    have hcD1 : countGe a_top D + b_top.length - 1 = b_top.length := by omega
    have hcDm1 : countGe a_top (D - 1) ≤ countGe a_top 3 := ns_countGe_antitone a_top (by omega)
    rw [hcD1] at h1
    exact hnot_WD (le_trans h1 (le_trans (max_le_max le_rfl hcDm1) (le_max_left ..)))
  · exfalso
    rcases h2 with ⟨x, hxS, hlt, hmem_x', hcb_pos, hWle⟩
    have ⟨_, hcbx_pos, hEq⟩ := u1_le_xstar_sum_eq hn hm hS hx_S hxS hmem_x hmem_x' hax_le hx_max hlt hcb_pos
    have hne0 : countGe (m.drop (d - x_star)) D ≠ 0 := by omega
    refine hnot_WD (le_trans ?_ (le_max_right ..))
    rw [if_neg hne0]; omega
  · rcases h3 with ⟨x, hxS, u, v, hlt, hmem_x', hu2, hv3, _, hca_pos, _, hWle⟩
    have hant := shiftFam_gt_x0_antitone hn hm (hS x₀ hx₀S) (hS x hxS) hlt ha_eq hb_eq hb_val hb2 hcb2
      (isValidSeq_length_pos (hF_val _ hmem_x').1)
    have hcb_le := hant.2.1 v hv3
    have hca_x : countGe (n.drop x) u = countGe n u - x := ns_countGe_drop_antitone hn.2.2 x u
    have hca_t : countGe a_top u = countGe n u - x₀ := by rw [ha_eq]; exact ns_countGe_drop_antitone hn.2.2 x₀ u
    have hca_u2 : countGe a_top u ≤ countGe a_top 2 := ns_countGe_antitone a_top hu2
    omega
theorem gap3_leaf2_sub3d
    {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) {x₀ x_star : ℕ} (hx₀S : x₀ ∈ S) (hx_S : x_star ∈ S)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (hmem_x : (n.drop x_star, m.drop (d - x_star)) ∈ shiftFam n m d S 0)
    (ha_eq : a_top = n.drop x₀) (hb_eq : b_top = m.drop (d - x₀))
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (hcaD1 : countGe a_top D = 1) (hcb2 : countGe b_top 2 = 1) (hbt_ge2 : 2 ≤ b_top.length)
    (hW1_eq : layerW (shiftFam n m d S 0) 1 = a_top.length + b_top.length - 1)
    (hW2_max : layerW (shiftFam n m d S 0) 2 ≤ max (countGe a_top 2 + b_top.length - 1) a_top.length)
    {K_star X : Finset (Fin N)} (hK : OddDegDComp G D K_star)
    (hG_lb : D * (K_star.card / 2 + X.card) + (D - bdryDef G D K_star) / 2 +
      (deleteVertsEdges (delIntEdges G K_star) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    (hWtop : layerW (shiftFam n m d S 0) (D + 1) ≤ (D - bdryDef G D K_star) / 2)
    {Us : ℕ → Finset (Fin N)}
    (hUs_deg_3D : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1)
    (hUs_e : 2 * (Us 3).card + (∑ h ∈ Finset.Icc 3 (D - 1), (Us h).card) +
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)).edgeSet.ncard ≤
      (deleteVertsEdges (delIntEdges G K_star) X).edgeSet.ncard)
    (hc2_le_Δ : countGe a_top 2 ≤ K_star.card / 2 + X.card)
    (hax_le : (n.drop x_star).length ≤ K_star.card / 2)
    (hx_max : ∀ y ∈ S, x₀ < y → (n.drop y, m.drop (d - y)) ∈ shiftFam n m d S 0 →
      (n.drop y).length ≤ K_star.card / 2 → y ≤ x_star)
    (hbx_len : (n.drop x_star).length + (m.drop (d - x_star)).length = a_top.length + b_top.length)
    (hcbx2 : countGe (m.drop (d - x_star)) 2 = (a_top.length - (n.drop x_star).length) + 1)
    (hbx_leD : ∀ i : Fin (m.drop (d - x_star)).length, (m.drop (d - x_star))[i] ≤ D)
    {C_T : Finset ℕ} (hCT_sub : C_T ⊆ Finset.Icc 3 D) (h3_in_CT : 3 ∈ C_T)
    (hCT_gt : ∀ h ∈ C_T, K_star.card / 2 + X.card < (n.drop x_star).length + countGe (m.drop (d - x_star)) h - 1)
    (hWh_out : ∀ h ∈ Finset.Icc 3 D \ C_T,
      layerW (shiftFam n m d S 0) h ≤ K_star.card / 2 + X.card + (if h ≤ D - 1 then (Us h).card else 0))
    (hWh_in : ∀ h ∈ C_T, layerW (shiftFam n m d S 0) h ≤ (n.drop x_star).length + countGe (m.drop (d - x_star)) h - 1)
    (hW2_tau : layerW (shiftFam n m d S 0) 2 ≤ K_star.card / 2 + X.card + (Us 3).card +
      tauK (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)) 1)
    (hcaseB : X.card + (Us 3).card +
      matchingNum (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)) <
      (n.drop x_star).length - 1)
    (hnot_WD : ¬ (layerW (shiftFam n m d S 0) D ≤ max (max b_top.length (countGe a_top 3))
      (if countGe (m.drop (d - x_star)) D = 0 then 0 else (n.drop x_star).length + countGe (m.drop (d - x_star)) D - 1))) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set w_star := K_star.card / 2
  set r := X.card
  set Δ := w_star + r
  set U := Us 3
  set H := deleteVertsEdges (delIntEdges G K_star) X
  set H_2 := deleteVertsEdges H U
  set a_x := n.drop x_star
  set b_x := m.drop (d - x_star)
  have hF_val : IsValidFam F := isValidFam_shiftFam hn hm d S 0
  have ha_val := (hF_val _ hmem).1
  have hb_val := (hF_val _ hmem).2
  have hax_val := (hF_val _ hmem_x).1
  have hbx_val := (hF_val _ hmem_x).2
  have hH2_deg2 : ∀ v : Fin N, H_2.degree v ≤ 2 := fun v => by
    have h1 := hUs_deg_3D 3 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) v
    rw [if_pos (by omega : 3 ≤ D - 1)] at h1; exact h1
  have hWD_le_c2 : layerW F D ≤ countGe a_top 2 - 1 :=
    sub3d_WD_le_c2 hD hn hm hS hx₀S hx_S hmem hmem_x ha_eq hb_eq hb2 hcaD1 hcb2 hax_le hx_max hnot_WD
  have hc2_pos : 1 ≤ countGe a_top 2 := by
    omega
  have hs_gt : Δ + 1 ≤ a_top.length := by
    have h1 := hCT_gt 3 h3_in_CT
    have h2 := ns_countGe_antitone b_x (show 2 ≤ 3 by decide)
    omega
  set s' := a_top.length - Δ
  have hs'_pos : 1 ≤ s' := by omega
  have hs_eq : a_top.length = Δ + s' := by omega
  set g := w_star - a_x.length
  have hax_g : a_x.length + g = w_star := Nat.add_sub_of_le hax_le
  have hK_card : K_star.card = 2 * w_star + 1 := by have := oddDegDComp_card_eq hK; omega
  have hLF_eq : targetLFam F = layerW F 1 + layerW F 2 + (∑ h ∈ Finset.Icc 3 D, layerW F h) + layerW F (D + 1) := by
    rw [targetLFam_eq_sum_layerW_D hF_val hell]
    have hsp1 : Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) := by ext x; simp; omega
    have hsp2 : Finset.Icc 1 D = insert 1 (insert 2 (Finset.Icc 3 D)) := by ext x; simp; omega
    rw [hsp1, Finset.sum_insert (by simp), hsp2, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    omega
  let Us' : ℕ → ℕ := fun h => if h ≤ D - 1 then (Us h).card else 0
  suffices hmain : layerW F 1 + layerW F 2 + (∑ h ∈ Finset.Icc 3 D, layerW F h) ≤
      D * Δ + 2 * U.card + (∑ h ∈ Finset.Icc 3 (D - 1), (Us h).card) + H_2.edgeSet.ncard by
    linarith only [hLF_eq, hmain, hUs_e, hG_lb, hWtop]
  obtain ⟨hstar_bx, he_ub⟩ := u1_caseB_bx_star_and_he_ub hD hK hUs_deg_3D
    hax_val hbx_val hbx_leD (hG _ hmem_x) hax_le hcaseB
  change 2 * b_x.length + countGe b_x 2 + (∑ h ∈ Finset.Icc 3 D, countGe b_x h) +
      (a_x.length - 1 - (r + U.card + matchingNum H_2)) ≤ 2 * w_star + 1 at hstar_bx
  change ∀ h ∈ Finset.Icc 3 D,
      countGe b_x h ≤ r + Us' h + 2 * (w_star - a_x.length + 1) at he_ub
  have hstar_exp : 2 * g + 3 * s' + 2 * r + 2 * b_top.length + (∑ h ∈ Finset.Icc 3 D, countGe b_x h) ≤
      w_star + 1 + U.card + matchingNum H_2 := by
    have hcbx2_eq : countGe b_x 2 = g + r + s' + 1 := by omega
    have hdel_eq : a_x.length - 1 - (r + U.card + matchingNum H_2) + (r + U.card + matchingNum H_2) =
        a_x.length - 1 := Nat.sub_add_cancel (by omega)
    omega
  have hUs_eq_3Dm1 : ∑ h ∈ Finset.Icc 3 (D - 1), Us' h = ∑ h ∈ Finset.Icc 3 (D - 1), (Us h).card :=
    Finset.sum_congr rfl (fun h hh => if_pos (Finset.mem_Icc.mp hh).2)
  have hsum_3Dm1_2x := sub3d_sum_3Dm1_2x hD (isValidSeq_length_pos hax_val) hax_le (if_pos (by omega) : Us' 3 = U.card)
    hCT_sub h3_in_CT hWh_out hWh_in he_ub hstar_exp
  rw [hUs_eq_3Dm1] at hsum_3Dm1_2x
  have h3c2 := leaf2_three_s_add_c2_le (K_star := K_star) (X := X) (U := U) ha_val hb_val
    (le_of_eq hb2.symm) (hG _ hmem)
  change 3 * (a_top.length + countGe a_top 2) + 3 * matchingNum H_2 ≤
    2 * K_star.card + 6 * (r + U.card) + 3 * H_2.edgeSet.ncard at h3c2
  have hΔ_def : Δ = w_star + r := rfl
  have h3c2' : 3 * s' + 3 * countGe a_top 2 + 3 * matchingNum H_2 ≤
      w_star + 2 + 3 * r + 6 * U.card + 3 * H_2.edgeSet.ncard := by
    linarith only [h3c2, hs_eq, hK_card, hΔ_def]
  have hblk_c2 := (a_top_deg2_blocking_c2_c3 hH2_deg2 ha_val hb_val hbt_ge2 hs_gt (hG _ hmem)).1
  change 2 * a_top.length + countGe a_top 2 + 3 * b_top.length ≤
    K_star.card + 3 * r + 3 * U.card + 3 * matchingNum H_2 + 6 at hblk_c2
  have hcomb_c2 : 5 * s' + 4 * countGe a_top 2 + 3 * b_top.length ≤
      w_star + 4 * r + 9 * U.card + 3 * H_2.edgeSet.ncard + 9 := by
    linarith only [h3c2', hblk_c2, hs_eq, hK_card, hΔ_def]
  have hH2_nt : matchingNum H_2 + tauK H_2 1 ≤ H_2.edgeSet.ncard := matchingNum_add_tauK_one_le_edges H_2
  have hsum_3D_split : ∑ h ∈ Finset.Icc 3 D, layerW F h = (∑ h ∈ Finset.Icc 3 (D - 1), layerW F h) + layerW F D := by
    have hsp : Finset.Icc 3 D = insert D (Finset.Icc 3 (D - 1)) := by ext x; simp; omega
    rw [hsp, Finset.sum_insert (by simp; omega), add_comm]
  have hD3 : D * Δ = 3 * Δ + (D - 3) * Δ := by
    have h1 : 3 + (D - 3) = D := by omega
    calc D * Δ = (3 + (D - 3)) * Δ := by rw [h1]
      _ = 3 * Δ + (D - 3) * Δ := Nat.add_mul ..
  have hWD_c2' : layerW F D + 1 ≤ countGe a_top 2 := by
    have := Nat.sub_add_cancel hc2_pos; linarith only [hWD_le_c2, this]
  have hWD_Δ' : layerW F D + 1 ≤ w_star + r := by linarith only [hWD_c2', hc2_le_Δ, hΔ_def]
  have hW1' : layerW F 1 + 1 ≤ (w_star + r) + s' + b_top.length := by
    have h1 : 1 ≤ a_top.length + b_top.length := by linarith only [hbt_ge2]
    have h2 := Nat.sub_add_cancel h1
    linarith only [hW1_eq, h2, hs_eq, hΔ_def]
  have hW2_max' : layerW F 2 ≤ max (countGe a_top 2 + b_top.length - 1) ((w_star + r) + s') := by
    rw [← hs_eq]; exact hW2_max
  have hW2_tau' : layerW F 2 ≤ (w_star + r) + U.card + tauK H_2 1 := hW2_tau
  rw [hsum_3D_split, hD3]
  exact sub3d_final_arith (D := D) (w_star := w_star) (r := r) (g := g) (s' := s') (t := b_top.length)
    (U_c := U.card) (nu := matchingNum H_2) (tau1 := tauK H_2 1) (eH2 := H_2.edgeSet.ncard)
    (c2 := countGe a_top 2) (W1 := layerW F 1) (W2 := layerW F 2) (WD := layerW F D)
    (S_W := ∑ h ∈ Finset.Icc 3 (D - 1), layerW F h) (S_U := ∑ h ∈ Finset.Icc 3 (D - 1), (Us h).card)
    hW1' hW2_tau' hW2_max' hWD_c2' hWD_Δ' hsum_3Dm1_2x h3c2' hcomb_c2 hH2_nt hbt_ge2
end Erdos561
end Mod288
section Mod289
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma sub3_delta_mem_achievable {N : ℕ} (K_star X : Finset (Fin N)) :
    K_star.card / 2 + X.card ∈ achievableSet [K_star] X := by
  unfold achievableSet
  refine Finset.mem_biUnion.mpr ⟨K_star.card / 2, ?_,
    Finset.mem_image.mpr ⟨X.card, Finset.mem_range.mpr (by omega), rfl⟩⟩
  exact Finset.mem_image.mpr ⟨{K_star}, Finset.mem_powerset.mpr (fun K hK => by simpa using hK), by simp⟩
lemma sub3_layerW_drop_of_achievable {N : ℕ} {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    {a b : List ℕ} (hmem : (a, b) ∈ shiftFam n m d S 0)
    {K_star X : Finset (Fin N)}
    {h u v y : ℕ} (_hh : 1 ≤ h) :
    (hu : 1 ≤ u) → (_hv : 1 ≤ v) → (huv : h + 1 ≤ u + v) →
    (hyA : y ∈ achievableSet [K_star] X) →
    (hy_lt_a : y < countGe a u) → (hy_lt_b : (K_star.card / 2 + X.card) - y < countGe b v) →
    countGe a u + countGe b v - 1 ≤ (K_star.card / 2 + X.card) +
      layerW (shiftFam n m (d + (K_star.card / 2 + X.card))
        (finsetAdd S (achievableSet [K_star] X)) 0) h := by
  intro _ _ huv hyA hy_lt_a hy_lt_b
  have bounded := achievableSet_le_delta (List.nodup_singleton K_star) hyA
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at bounded
  exact layerW_drop_of_split hn hm hS hmem hyA bounded huv hy_lt_a hy_lt_b
lemma sub3_Wh_cases {D w : ℕ}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d x₀ x_star : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hx₀S : x₀ ∈ S) (hx_S : x_star ∈ S)
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (hmem_x : (n.drop x_star, m.drop (d - x_star)) ∈ shiftFam n m d S 0)
    (ha_eq : a_top = n.drop x₀) (hb_eq : b_top = m.drop (d - x₀))
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (hcb2 : countGe b_top 2 = 1)
    (hax_le : (n.drop x_star).length ≤ w)
    (hx_max' : ∀ y ∈ S, x₀ < y → (n.drop y, m.drop (d - y)) ∈ shiftFam n m d S 0 →
      (n.drop y).length ≤ w → y ≤ x_star) :
    ∀ h ∈ Finset.Icc 3 D,
      layerW (shiftFam n m d S 0) h ≤ countGe a_top 2 ∨
      layerW (shiftFam n m d S 0) h ≤ countGe a_top h + b_top.length - 1 ∨
      layerW (shiftFam n m d S 0) h ≤ (n.drop x_star).length + countGe (m.drop (d - x_star)) h - 1 := by
  have hF_val : IsValidFam (shiftFam n m d S 0) := isValidFam_shiftFam hn hm d S 0
  have hb_val := (hF_val _ hmem).2
  intro h hh
  rcases shiftFam_layerW_h_cases hn hm hS hx₀S ha_eq hb_eq hb_val hb2 hcb2 (Finset.mem_Icc.mp hh).1 with h1 | h2 | h3
  · have hca_le : countGe a_top (h - 1) ≤ countGe a_top 2 :=
      ns_countGe_antitone a_top (by have := (Finset.mem_Icc.mp hh).1; omega)
    by_cases hcmp : countGe a_top h + b_top.length - 1 ≤ countGe a_top (h - 1)
    · left; exact le_trans h1 (le_trans (max_le hcmp le_rfl) hca_le)
    · right; left; exact le_trans h1 (max_le le_rfl (by omega))
  · rcases h2 with ⟨x, hxS, hlt, hmem_x', hcb_pos, hWle⟩
    have hEq := (u1_le_xstar_sum_eq hn hm hS hx_S hxS hmem_x hmem_x' hax_le hx_max' hlt hcb_pos).2.2
    right; right; omega
  · rcases h3 with ⟨x, hxS, u, v, hlt, hmem_x', hu2, hv3, _, _, _, hWle⟩
    have hant := shiftFam_gt_x0_antitone hn hm (hS x₀ hx₀S) (hS x hxS) hlt ha_eq hb_eq hb_val hb2 hcb2
      (isValidSeq_length_pos (hF_val _ hmem_x').1)
    have hcb_le := hant.2.1 v hv3
    have hca_x : countGe (n.drop x) u = countGe n u - x := ns_countGe_drop_antitone hn.2.2 x u
    have hca_t : countGe a_top u = countGe n u - x₀ := by rw [ha_eq]; exact ns_countGe_drop_antitone hn.2.2 x₀ u
    have hca_u2 : countGe a_top u ≤ countGe a_top 2 := ns_countGe_antitone a_top hu2
    left; omega
lemma sub3_TA_sum_bounds {D w r t : ℕ} (hD : 4 ≤ D) (ht_le : t ≤ w)
    {a_top : List ℕ} {T_A : Finset ℕ} {W Us' : ℕ → ℕ}
    (hTA_sub : T_A ⊆ Finset.Icc 3 D)
    (hca_ge1 : ∀ h ∈ Finset.Icc 3 D, 1 ≤ countGe a_top h)
    (hTA_gt : ∀ h ∈ T_A, w + r + Us' h < W h)
    (hTA_ub : ∀ h ∈ T_A, W h ≤ countGe a_top h + t - 1) :
    let EA := ∑ h ∈ T_A, (W h - (w + r) - Us' h)
    let UA := ∑ h ∈ T_A, Us' h
    let Sca := ∑ h ∈ Finset.Icc 3 D, countGe a_top h
    (T_A = ∅ → EA = 0 ∧ UA = 0 ∧ countGe a_top 3 + (D - 2) ≤ Sca + 1) ∧
    (T_A.Nonempty → 1 ≤ EA ∧
      (3 ∈ T_A → EA + UA + (D - 2) + w + r ≤ t + Sca ∧ Us' 3 ≤ UA ∧ w + r + Us' 3 + 2 ≤ countGe a_top 3 + t) ∧
      (3 ∉ T_A → EA + UA + (D - 2) + countGe a_top 3 + w + r ≤ t + Sca + 1)) := by
  intro EA UA Sca
  constructor
  · intro hTAe
    refine ⟨by simp [EA, hTAe], by simp [UA, hTAe], ?_⟩
    have hsp3 : Finset.Icc 3 D = insert 3 (Finset.Icc 4 D) := by ext x; simp; omega
    have hsum : Sca = countGe a_top 3 + ∑ h ∈ Finset.Icc 4 D, countGe a_top h := by
      dsimp only [Sca]; rw [hsp3, Finset.sum_insert (by simp)]
    have hge : (Finset.Icc 4 D).card ≤ ∑ h ∈ Finset.Icc 4 D, countGe a_top h := by
      calc (Finset.Icc 4 D).card = ∑ _h ∈ Finset.Icc 4 D, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum (fun h hh =>
          hca_ge1 h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩))
    rw [Nat.card_Icc] at hge; omega
  · intro hne
    obtain ⟨hA0, hhA0⟩ := hne
    have hEA_pos : 1 ≤ EA := by
      have h1 := Finset.single_le_sum (f := fun h => W h - (w + r) - Us' h) (fun _ _ => Nat.zero_le _) hhA0
      have hgt := hTA_gt hA0 hhA0; omega
    have hpt_TA : ∀ h ∈ T_A, (W h - (w + r) - Us' h) + Us' h + (w + r - t) + 1 ≤ countGe a_top h := fun h hh => by
      have := hTA_gt h hh; have := hTA_ub h hh; omega
    have hsum_TA : EA + UA + T_A.card * (w + r - t + 1) ≤ ∑ h ∈ T_A, countGe a_top h := by
      have h1 := Finset.sum_le_sum hpt_TA
      simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h1
      have hmul_eq : T_A.card * (w + r - t + 1) = T_A.card * (w + r - t) + T_A.card := by rw [Nat.mul_add, mul_one]
      dsimp only [EA, UA]; omega
    have hpart_Sca : (∑ h ∈ T_A, countGe a_top h) + (∑ h ∈ Finset.Icc 3 D \ T_A, countGe a_top h) = Sca := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hTA_sub]
    have hcard_Icc : (Finset.Icc 3 D).card = D - 2 := by rw [Nat.card_Icc]; omega
    have hcard_part := Finset.card_sdiff_add_card_eq_card hTA_sub
    have hTA_card_pos : 1 ≤ T_A.card := Finset.card_pos.mpr ⟨hA0, hhA0⟩
    have hmul : w + r - t + T_A.card ≤ T_A.card * (w + r - t + 1) := by
      have h1 : 1 * (w + r - t) ≤ T_A.card * (w + r - t) := Nat.mul_le_mul_right _ hTA_card_pos
      rw [Nat.mul_add, mul_one] at *; omega
    refine ⟨hEA_pos, ?_, ?_⟩
    · intro h3TA
      have hrest : (Finset.Icc 3 D \ T_A).card ≤ ∑ h ∈ Finset.Icc 3 D \ T_A, countGe a_top h := by
        calc (Finset.Icc 3 D \ T_A).card = ∑ _h ∈ Finset.Icc 3 D \ T_A, 1 := by simp
          _ ≤ _ := Finset.sum_le_sum (fun h hh => hca_ge1 h (Finset.mem_sdiff.mp hh).1)
      have hU_UA : Us' 3 ≤ UA := Finset.single_le_sum (f := Us') (fun _ _ => Nat.zero_le _) h3TA
      have h3_gt := hTA_gt 3 h3TA; have h3_ub := hTA_ub 3 h3TA
      exact ⟨by omega, hU_UA, by omega⟩
    · intro h3notTA
      have h3_in_sd : 3 ∈ Finset.Icc 3 D \ T_A :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, h3notTA⟩
      have hadd3 := Finset.add_sum_erase (Finset.Icc 3 D \ T_A) (fun h => countGe a_top h) h3_in_sd
      have hrest : ((Finset.Icc 3 D \ T_A).erase 3).card ≤ ∑ h ∈ (Finset.Icc 3 D \ T_A).erase 3, countGe a_top h := by
        calc ((Finset.Icc 3 D \ T_A).erase 3).card = ∑ _h ∈ (Finset.Icc 3 D \ T_A).erase 3, 1 := by simp
          _ ≤ _ := Finset.sum_le_sum (fun h hh => hca_ge1 h (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hh)).1)
      have hcard_er := Finset.card_erase_of_mem h3_in_sd
      omega
lemma sub3_sum_3D_bounds {D Δ : ℕ} (hD : 4 ≤ D)
    {C_T T_A : Finset ℕ} {W Us' C_ub : ℕ → ℕ}
    (hCT_sub : C_T ⊆ Finset.Icc 3 D) (hTA_sub : T_A ⊆ Finset.Icc 3 D)
    (hdisj : Disjoint C_T T_A)
    (hCT_ub : ∀ h ∈ C_T, W h ≤ C_ub h)
    (hout : ∀ h ∈ Finset.Icc 3 D, h ∉ C_T → h ∉ T_A → W h ≤ Δ + Us' h) :
    let EC := ∑ h ∈ C_T, (C_ub h - Δ - Us' h)
    let EA := ∑ h ∈ T_A, (W h - Δ - Us' h)
    (∑ h ∈ Finset.Icc 3 D, W h ≤ (D - 2) * Δ + (∑ h ∈ Finset.Icc 3 D, Us' h) + EC + EA) ∧
    (3 ∉ C_T → 3 ∉ T_A →
      ∑ h ∈ Finset.Icc 3 D, W h + Us' 3 ≤ (D - 3) * Δ + (∑ h ∈ Finset.Icc 3 D, Us' h) + W 3 + EC + EA) := by
  intro EC EA
  have hpt : ∀ h ∈ Finset.Icc 3 D,
      W h ≤ Δ + Us' h + (if h ∈ C_T then C_ub h - Δ - Us' h else 0) +
        (if h ∈ T_A then W h - Δ - Us' h else 0) := by
    intro h hh
    by_cases hC : h ∈ C_T
    · rw [if_pos hC, if_neg (Finset.disjoint_left.mp hdisj hC)]; have := hCT_ub h hC; omega
    · rw [if_neg hC]
      by_cases hA : h ∈ T_A
      · rw [if_pos hA]; omega
      · rw [if_neg hA]; have := hout h hh hC hA; omega
  constructor
  · have hs := Finset.sum_le_sum hpt
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hs
    have hcard : (Finset.Icc 3 D).card = D - 2 := by rw [Nat.card_Icc]; omega
    have hS1 : ∑ h ∈ Finset.Icc 3 D, (if h ∈ C_T then C_ub h - Δ - Us' h else 0) = EC := by
      rw [← Finset.sum_filter, show (Finset.Icc 3 D).filter (fun h => h ∈ C_T) = C_T by
        ext h; simp only [Finset.mem_filter]; exact ⟨fun h' => h'.2, fun h' => ⟨hCT_sub h', h'⟩⟩]
    have hS2 : ∑ h ∈ Finset.Icc 3 D, (if h ∈ T_A then W h - Δ - Us' h else 0) = EA := by
      rw [← Finset.sum_filter, show (Finset.Icc 3 D).filter (fun h => h ∈ T_A) = T_A by
        ext h; simp only [Finset.mem_filter]; exact ⟨fun h' => h'.2, fun h' => ⟨hTA_sub h', h'⟩⟩]
    rw [hcard, hS1, hS2] at hs; exact hs
  · intro h3nC h3nA
    have hsp3 : Finset.Icc 3 D = insert 3 (Finset.Icc 4 D) := by ext x; simp; omega
    have hs := Finset.sum_le_sum (fun h (hh : h ∈ Finset.Icc 4 D) =>
      hpt h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩))
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hs
    have hcard : (Finset.Icc 4 D).card = D - 3 := by rw [Nat.card_Icc]; omega
    have hCT_sub4 : C_T ⊆ Finset.Icc 4 D := fun h hh => by
      have hm := Finset.mem_Icc.mp (hCT_sub hh)
      refine Finset.mem_Icc.mpr ⟨?_, hm.2⟩
      by_contra hlt; exact h3nC ((show h = 3 by omega) ▸ hh)
    have hTA_sub4 : T_A ⊆ Finset.Icc 4 D := fun h hh => by
      have hm := Finset.mem_Icc.mp (hTA_sub hh)
      refine Finset.mem_Icc.mpr ⟨?_, hm.2⟩
      by_contra hlt; exact h3nA ((show h = 3 by omega) ▸ hh)
    have hS1 : ∑ h ∈ Finset.Icc 4 D, (if h ∈ C_T then C_ub h - Δ - Us' h else 0) = EC := by
      rw [← Finset.sum_filter, show (Finset.Icc 4 D).filter (fun h => h ∈ C_T) = C_T by
        ext h; simp only [Finset.mem_filter]; exact ⟨fun h' => h'.2, fun h' => ⟨hCT_sub4 h', h'⟩⟩]
    have hS2 : ∑ h ∈ Finset.Icc 4 D, (if h ∈ T_A then W h - Δ - Us' h else 0) = EA := by
      rw [← Finset.sum_filter, show (Finset.Icc 4 D).filter (fun h => h ∈ T_A) = T_A by
        ext h; simp only [Finset.mem_filter]; exact ⟨fun h' => h'.2, fun h' => ⟨hTA_sub4 h', h'⟩⟩]
    have hUsp : ∑ h ∈ Finset.Icc 3 D, Us' h = Us' 3 + ∑ h ∈ Finset.Icc 4 D, Us' h := by
      rw [hsp3, Finset.sum_insert (by simp)]
    have hWsp : ∑ h ∈ Finset.Icc 3 D, W h = W 3 + ∑ h ∈ Finset.Icc 4 D, W h := by
      rw [hsp3, Finset.sum_insert (by simp)]
    rw [hcard, hS1, hS2] at hs; omega
lemma sub3_graph_bounds
    {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {a_top b_top : List ℕ} (ha_val : IsValidSeq a_top) (hb_val : IsValidSeq b_top)
    (haD : a_top[0]'(isValidSeq_length_pos ha_val) = D) (hbt_ge2 : 2 ≤ b_top.length)
    (hG_ab : Arrows G (starForestL a_top) (starForestL b_top))
    (hnu_ab : matchingNum G ≤ a_top.length + b_top.length - 2)
    {K_star X U : Finset (Fin N)} (hK : OddDegDComp G D K_star)
    (hnuK : matchingNum (inducedOn G K_star) = K_star.card / 2)
    (hH2_deg2 : ∀ v : Fin N, (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U).degree v ≤ 2)
    {W_Dp1 : ℕ} (hWtop : W_Dp1 ≤ (D - bdryDef G D K_star) / 2) (hW1' : W_Dp1 ≤ 1)
    (hsp_pos : K_star.card / 2 + X.card < a_top.length)
    (ht_lo : X.card < b_top.length) (hU_le_t' : U.card ≤ b_top.length - X.card - 1) :
    let w := K_star.card / 2; let r := X.card; let U_c := U.card
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U
    let H_out := deleteVertsEdges H_2 K_star
    let e := H_2.edgeSet.ncard; let nu := matchingNum H_2; let tau1 := tauK H_2 1
    let nu_out := matchingNum H_out; let b2 := bdryEdgeCount H_2 K_star
    let bdef := bdryDef G D K_star; let Dm2 := D - 2; let slack := (D - bdef) / 2 - W_Dp1
    let sp := a_top.length - (w + r); let t := b_top.length
    let c2 := countGe a_top 2; let c3 := countGe a_top 3; let Sca := ∑ h ∈ Finset.Icc 3 D, countGe a_top h
    (tau1 ≤ nu ∧ nu + tau1 ≤ e ∧ e ≤ nu + 2 * tau1) ∧
    (nu_out ≤ nu ∧ nu ≤ nu_out + b2 ∧ nu_out + b2 ≤ e ∧ e ≤ b2 + nu_out + 2 * tau1) ∧
    (b2 ≤ bdef ∧ bdef ≤ Dm2 ∧ Dm2 ≤ 2 * slack + bdef ∧ nu_out + 2 ≤ r + sp + t) ∧
    ((c2 + Sca + sp + 2 * t ≤ w + r + 2 * U_c + e + 2 ∧
      c2 + Sca + 2 * sp + 4 * t ≤ 2 * r + 4 * U_c + 2 * e + 5 ∧
      2 * t ≤ 2 * r + 2 * U_c + e + 2 ∧ nu + t ≤ r + U_c + e + 1 ∧ c3 + Sca ≤ 2 * w + 1) ∨
     (c2 + Sca + sp + t ≤ r + 2 * U_c + e + 1 ∧
      tau1 + t ≤ r + U_c + e + 1 ∧ 2 * c2 + Sca ≤ 2 * w + 1)) := by
  intro w r U_c H_2 H_out e nu tau1 nu_out b2 bdef Dm2 slack sp t c2 c3 Sca
  have hHout_e : H_out.edgeSet.ncard + b2 = e := Hout_edges_add_bdry
  have hHout_deg2 : ∀ v : Fin N, H_out.degree v ≤ 2 := fun v =>
    le_trans (degree_le_of_le (deleteVertsEdges_le H_2 K_star)) (hH2_deg2 v)
  have hHout_nu_le_e : nu_out ≤ H_out.edgeSet.ncard := by
    obtain ⟨M, hMle, _, hMc⟩ := hasMatchingOfSize_matchingNum H_out
    have h1 := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hMle) (Set.toFinite _)
    linarith only [hMc, h1]
  have hHout_e_ub : H_out.edgeSet.ncard ≤ nu_out + 2 * tauK H_out 1 := deg_le_two_e_le_nu_add_two_tau1 hHout_deg2
  have hHout_tau : tauK H_out 1 ≤ tau1 := tauK_mono_subgraph (deleteVertsEdges_le H_2 K_star) 1
  have hbdef_Dm2 : bdef ≤ Dm2 := hK.hb_le
  have hslack : Dm2 ≤ 2 * slack + bdef := by
    have hpar := hK.hb_par
    have hdiv : 2 * ((D - bdef) / 2) = D - bdef := by
      have := Nat.div_add_mod (D - bdef) 2; linarith only [this, hpar]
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
  have ha_top_leD : ∀ i : Fin a_top.length, a_top[i] ≤ D := fun i => by
    have h1 := isValidSeq_antitone ha_val (show (⟨0, isValidSeq_length_pos ha_val⟩ : Fin a_top.length) ≤ i from Fin.mk_le_mk.mpr (Nat.zero_le _))
    change a_top[i] ≤ a_top[0]'(isValidSeq_length_pos ha_val) at h1; linarith only [h1, haD]
  have hex_ge : c2 + Sca ≤ excessSum a_top := by
    have hsum_ex := sum_countGe_eq_excessSum_add_len ha_val ha_top_leD
    have h1 : Finset.Icc 1 D = insert 1 (insert 2 (Finset.Icc 3 D)) := by clear * - hD; ext x; simp; omega
    rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ns_countGe_one_eq_length ha_val] at hsum_ex
    change a_top.length + (c2 + Sca) = excessSum a_top + a_top.length at hsum_ex; linarith only [hsum_ex]
  have ht_sub : (t - r - 1) + r + 1 = t := by clear * - ht_lo; omega
  have hatop_raw := leaf2_c2_inT_a_top_dichotomy (D := D) hK hnuK hH2_deg2 ha_val hb_val
    hG_ab hnu_ab hsp_pos ht_lo hU_le_t'
  refine ⟨⟨deg_le_two_tauK1_le_matchingNum hH2_deg2, matchingNum_add_tauK_one_le_edges H_2,
    deg_le_two_e_le_nu_add_two_tau1 hH2_deg2⟩,
    ⟨matchingNum_mono (deleteVertsEdges_le H_2 K_star), matchingNum_H2_le_Hout_add_bdry,
    by linarith only [hHout_nu_le_e, hHout_e], by linarith only [hHout_e, hHout_e_ub, hHout_tau]⟩,
    ⟨bdryEdgeCount_le_bdryDef_H2 hK, hbdef_Dm2, hslack, hnuG⟩, ?_⟩
  rcases hatop_raw with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3⟩
  · left
    change excessSum a_top + a_top.length + 2 * (t - r - 1) ≤ 2 * w + 2 * U_c + e at h1
    change excessSum a_top + 2 * a_top.length + 4 * (t - r - 1) ≤ 2 * w + 1 + 4 * U_c + 2 * e at h2
    change 2 * (t - r - 1) ≤ 2 * U_c + e at h3; change nu + (t - r - 1) ≤ U_c + e at h4; change c3 + Sca ≤ 2 * w + 1 at h5
    exact ⟨by linarith only [hex_ge, hsp_add, ht_sub, h1], by linarith only [hex_ge, hsp_add, ht_sub, h2],
      by linarith only [ht_sub, h3], by linarith only [ht_sub, h4], h5⟩
  · right
    change excessSum a_top + a_top.length + (t - r - 1) ≤ w + r + 2 * U_c + e at h1
    change tau1 + (t - r - 1) ≤ U_c + e at h2; change 2 * c2 + Sca ≤ 2 * w + 1 at h3
    exact ⟨by linarith only [hex_ge, hsp_add, ht_sub, h1], by linarith only [ht_sub, h2], h3⟩
end Erdos561
end Mod289
section Mod290
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private lemma d4_sum_Icc_1_4 (f : ℕ → ℕ) :
    ∑ h ∈ Finset.Icc 1 4, f h = f 1 + f 2 + f 3 + f 4 := by
  have h1 : Finset.Icc 1 4 = insert 1 (insert 2 (insert 3 ({4} : Finset ℕ))) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_singleton]
  ring
private lemma d4_sum_Icc_1_3 (f : ℕ → ℕ) :
    ∑ h ∈ Finset.Icc 1 3, f h = f 1 + f 2 + f 3 := by
  have h1 : Finset.Icc 1 3 = insert 1 (insert 2 ({3} : Finset ℕ)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
  ring
private lemma d4_sum_Icc_1_2 (f : ℕ → ℕ) :
    ∑ h ∈ Finset.Icc 1 2, f h = f 1 + f 2 := by
  have h1 : Finset.Icc 1 2 = insert 1 ({2} : Finset ℕ) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [h1, Finset.sum_insert (by simp), Finset.sum_singleton]
private lemma d4_sum_Icc_3_4 (f : ℕ → ℕ) :
    ∑ h ∈ Finset.Icc 3 4, f h = f 3 + f 4 := by
  have h1 : Finset.Icc 3 4 = insert 3 ({4} : Finset ℕ) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [h1, Finset.sum_insert (by simp), Finset.sum_singleton]
private lemma d4_countGe2_le_excessSum (a : List ℕ) :
    countGe a 2 ≤ excessSum a := by
  unfold excessSum
  rw [countGe_eq_card_fin]
  set S := Finset.univ.filter (fun i : Fin a.length => 2 ≤ a[i])
  calc S.card = ∑ _i ∈ S, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ ∑ i ∈ S, (a[i] - 1) := Finset.sum_le_sum (fun i hi => by
        have := (Finset.mem_filter.mp hi).2; omega)
    _ ≤ ∑ i : Fin a.length, (a[i] - 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => Nat.zero_le _)
private lemma d4_le_headD_of_countGe_pos {l : List ℕ} (hl : IsValidSeq l) {u : ℕ}
    (hpos : 1 ≤ countGe l u) : u ≤ l.headD 0 := by
  by_contra hgt; push Not at hgt
  have h0 : countGe l u = 0 := by
    rw [countGe_eq_card_fin, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    have hi0 : l[i] ≤ l[0]'(isValidSeq_length_pos hl) :=
      isValidSeq_antitone hl
        (show (⟨0, isValidSeq_length_pos hl⟩ : Fin l.length) ≤ i from Fin.mk_le_mk.mpr (Nat.zero_le _))
    have hhd : l.headD 0 = l[0]'(isValidSeq_length_pos hl) := by
      cases l with
      | nil => exact absurd rfl hl.1
      | cons _ _ => rfl
    omega
  omega
lemma singleton_d4_blue_endpoint_bound {N : ℕ} {G : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, G.degree v ≤ 4)
    {K X : Finset (Fin N)} (hK : OddDegDComp G 4 K)
    (hH : ∀ v : Fin N, (deleteVertsEdges (delIntEdges G K) X).degree v ≤ 3)
    {a b : List ℕ} (ha : IsValidSeq a) (hab : Arrows G (starForestL a) (starForestL b))
    (hb : 1 ≤ countGe b 4) : a.length + countGe b 4 - 1 < K.card / 2 + X.card := by
  have hc : ∀ J ∈ [K], OddDegDComp G 4 J := fun J hJ => (List.mem_singleton.mp hJ) ▸ hK
  have h := gap3_top_star_endpoint (by decide : 4 ≤ 4) hdeg (List.nodup_singleton K) hc
    (X := X) hH ha hab hb
  simp only [List.length_singleton, one_mul, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero] at h
  omega
lemma sub2_d4_no_u1_v4 (ctx : Sub2Ctx) (hD4 : ctx.D = 4)
    {x : ℕ}
    (hmem_x : (ctx.n.drop x, ctx.m.drop (ctx.d - x)) ∈ shiftFam ctx.n ctx.m ctx.d ctx.S 0)
    (hcb4_pos : 1 ≤ countGe (ctx.m.drop (ctx.d - x)) 4)
    (hge : ctx.Δ + 1 ≤ (ctx.n.drop x).length + countGe (ctx.m.drop (ctx.d - x)) 4 - 1) :
    False := by
  have h := singleton_d4_blue_endpoint_bound (hD4 ▸ ctx.hdeg) (hD4 ▸ ctx.hK)
    (X := ctx.X) (fun v => by simpa only [hD4] using ctx.hHdeg v)
    ((isValidFam_shiftFam ctx.hn ctx.hm ctx.d ctx.S 0) _ hmem_x).1 (ctx.hG _ hmem_x) hcb4_pos
  change (ctx.n.drop x).length + countGe (ctx.m.drop (ctx.d-x)) 4 - 1 < ctx.Δ at h
  omega
set_option maxHeartbeats 400000 in
private lemma sub2_d4_close_4C_blue (ctx : Sub2Ctx)
    (hb0_4 : bdryDef ctx.G 4 ctx.K_star = 0)
    (hcomp_small : ∀ K ∈ ([ctx.K_star] : List (Finset (Fin ctx.N))), SmallBdryComp ctx.G 4 1 K)
    (F : Finset (List ℕ × List ℕ)) (hF_def : F = shiftFam ctx.n ctx.m ctx.d ctx.S 0)
    (hIH_le : IH_shift_le 0 (targetLFam F))
    (he_tot_list : 4 * ((([ctx.K_star] : List (Finset (Fin ctx.N))).map (fun K => K.card / 2)).sum + ctx.X.card) +
      (([ctx.K_star] : List (Finset (Fin ctx.N))).map (fun K => (4 - bdryDef ctx.G 4 K) / 2)).sum +
      (deleteVertsEdges (delIntEdgesList ctx.G [ctx.K_star]) ctx.X).edgeSet.ncard ≤ ctx.G.edgeSet.ncard)
    (hFsub_lt : ∀ F_sub, IsValidFam F_sub →
      (∀ h, 1 ≤ h → layerW F_sub h ≤ layerW F h) →
      ArrowsFam ctx.H F_sub → targetLFam F_sub < targetLFam F)
    (S_rest : Finset ℕ)
    (hS_rest_def : S_rest = finsetAdd ctx.S (achievableSet ([] : List (Finset (Fin ctx.N))) ctx.X))
    (hS_rest_le : ∀ z ∈ S_rest, z ≤ ctx.d + ctx.r)
    (q2 q3 : ℕ) (hq2_def : q2 = gap2Q ctx.w 0 2) (hq3_def : q3 = gap2Q ctx.w 0 3)
    (_hq2_mul : 3 * q2 ≤ 2 * ctx.w + 1) (hq3_mul : 4 * q3 ≤ 2 * ctx.w + 1)
    (hW1_eq : layerW F 1 = ctx.a_top.length + ctx.b_top.length - 1)
    (hW2_eq : layerW F 2 = max (countGe ctx.a_top 2 + ctx.b_top.length - 1) ctx.a_top.length)
    (hW3_2w : layerW F 3 ≤ 2 * ctx.w - 1)
    (hW4_gt : ctx.Δ + 1 ≤ layerW F 4)
    {x₄ : ℕ} (hx₄S : x₄ ∈ ctx.S) (hx4_le : x₄ ≤ ctx.d)
    (a_4 b_4 : List ℕ) (ha4_def : a_4 = ctx.n.drop x₄) (hb4_def : b_4 = ctx.m.drop (ctx.d - x₄))
    (ha4_val : IsValidSeq a_4) (hb4_val : IsValidSeq b_4)
    (x2 b3 : ℕ) (hb3_def : b3 = countGe b_4 3)
    (hca₄_pos : 1 ≤ x2) (hW4_ub : layerW F 4 ≤ x2 + b3 - 1)
    (hant1 : countGe b_4 2 = (x₄ - ctx.x₀) + 1)
    (hant3 : a_4.length + (x₄ - ctx.x₀) = ctx.a_top.length)
    (hant4 : b_4.length = ctx.b_top.length + (x₄ - ctx.x₀))
    (hx2_n : x2 + x₄ = countGe ctx.n 2)
    (hx2_add_diff : x2 + (x₄ - ctx.x₀) = countGe ctx.a_top 2)
    (hb3_gt : ctx.r + q3 < b3) :
    (∑ h ∈ Finset.Icc 1 4, layerW F h) + 1 ≤ ctx.G.edgeSet.ncard := by
  have hΔ_eq : ctx.Δ = ctx.w + ctx.r := rfl
  have hw_eq : ctx.w = ctx.K_star.card / 2 := rfl
  have hr_eq : ctx.r = ctx.X.card := rfl
  have hΔ_card : ctx.K_star.card / 2 + ctx.X.card = ctx.Δ := rfl
  obtain ⟨mt, hmt_def⟩ : ∃ mt, mt = exactRemQK ctx.m ctx.w 0 0 := ⟨_, rfl⟩
  obtain ⟨F_blue, hFblue_def⟩ : ∃ F_blue, F_blue = shiftFam ctx.n mt (ctx.d + ctx.r) S_rest 0 := ⟨_, rfl⟩
  have hz4_mem : x₄ ∈ S_rest := by
    rw [hS_rest_def]
    refine (mem_finsetAdd_iff ..).mpr ⟨x₄, hx₄S, 0, ?_, add_zero x₄⟩
    rw [mem_achievableSet_iff]
    exact ⟨∅, Finset.empty_subset _, 0, Nat.zero_le _, by simp⟩
  have hb3_m : b3 + (ctx.d - x₄) = countGe ctx.m 3 := by
    have h1 : b3 = countGe ctx.m 3 - (ctx.d - x₄) := by
      rw [hb3_def, hb4_def]; exact ns_countGe_drop_antitone ctx.hm.2.2 (ctx.d - x₄) 3
    omega
  have hmt3_ge : (ctx.d + ctx.r - x₄) + (b3 - ctx.r - q3) ≤ exactRemQKCount ctx.m ctx.w 0 0 3 := by
    have hhd : 3 ≤ ctx.m.headD 0 := d4_le_headD_of_countGe_pos ctx.hm (by omega : 1 ≤ countGe ctx.m 3)
    have hs := exactRemQKCount_ge_sub ctx.m ctx.w 0 0 (v := 3) (j := 3) le_rfl hhd
    simp only [Nat.not_le.mpr (by decide : 0 < 3), ↓reduceIte, Nat.sub_zero] at hs
    rw [← hq3_def, Nat.min_eq_right (by omega : q3 ≤ ctx.w)] at hs
    omega
  have hmt2_ge3 : exactRemQKCount ctx.m ctx.w 0 0 3 ≤ exactRemQKCount ctx.m ctx.w 0 0 2 :=
    exactRemQKCount_antitone ctx.m ctx.w 0 0 (by decide : 2 ≤ 3)
  have hmt1_ge3 : exactRemQKCount ctx.m ctx.w 0 0 3 ≤ exactRemQKCount ctx.m ctx.w 0 0 1 :=
    exactRemQKCount_antitone ctx.m ctx.w 0 0 (by decide : 1 ≤ 3)
  have hmt_pos : 1 ≤ exactRemQKCount ctx.m ctx.w 0 0 1 := by omega
  have hmt_val : IsValidSeq mt := hmt_def ▸ isValidSeq_exactRemQK ctx.m ctx.w 0 0 hmt_pos
  have hcg_m1 : countGe mt 1 = exactRemQKCount ctx.m ctx.w 0 0 1 := by
    rw [hmt_def]; exact countGe_exactRemQK ctx.m ctx.w 0 0 le_rfl
  have hcg_m2 : countGe mt 2 = exactRemQKCount ctx.m ctx.w 0 0 2 := by
    rw [hmt_def]; exact countGe_exactRemQK ctx.m ctx.w 0 0 (by decide)
  have hcg_m3 : countGe mt 3 = exactRemQKCount ctx.m ctx.w 0 0 3 := by
    rw [hmt_def]; exact countGe_exactRemQK ctx.m ctx.w 0 0 (by decide)
  have ha4_pos := isValidSeq_length_pos ha4_val
  have ha4_len_n : a_4.length + x₄ = countGe ctx.n 1 := by
    have h1 : a_4.length = ctx.n.length - x₄ := by rw [ha4_def, List.length_drop]
    have h2 : countGe ctx.n 1 = ctx.n.length := ns_countGe_one_eq_length ctx.hn
    omega
  have hb4_pos := isValidSeq_length_pos hb4_val
  have hb4_len_m : b_4.length + (ctx.d - x₄) = countGe ctx.m 1 := by
    have h1 : b_4.length = ctx.m.length - (ctx.d - x₄) := by rw [hb4_def, List.length_drop]
    have h2 : countGe ctx.m 1 = ctx.m.length := ns_countGe_one_eq_length ctx.hm
    omega
  have hcb4_2_m : countGe b_4 2 + (ctx.d - x₄) = countGe ctx.m 2 := by
    have h1 : countGe b_4 2 = countGe ctx.m 2 - (ctx.d - x₄) := by
      rw [hb4_def]; exact ns_countGe_drop_antitone ctx.hm.2.2 (ctx.d - x₄) 2
    omega
  have hFb_W1 : layerW F 1 ≤ ctx.Δ + layerW F_blue 1 := by
    by_cases hb4_big : ctx.Δ + 1 ≤ b_4.length
    · have hd := exactRemQKCount_ge_drop ctx.m ctx.hm ctx.w 0 0 (v := 1)
      rw [ns_countGe_drop_antitone ctx.hm.2.2 ctx.w 1] at hd
      have hm1_lb : (ctx.d + ctx.r - x₄) + (b_4.length - ctx.Δ) ≤ exactRemQKCount ctx.m ctx.w 0 0 1 := by omega
      have hge := layerW_shiftFam_ge_of_UV (k := 0) ctx.hn hmt_val hS_rest_le hz4_mem
        le_rfl le_rfl le_rfl rfl (by omega) (by rw [hcg_m1]; omega)
      rw [← hFblue_def, hcg_m1] at hge; omega
    · have hge := layerW_shiftFam_ge_of_UV (k := 0) ctx.hn hmt_val hS_rest_le hz4_mem
        le_rfl le_rfl le_rfl rfl (by omega) (by rw [hcg_m1]; omega)
      rw [← hFblue_def, hcg_m1] at hge; omega
  have hFb_W2 : layerW F 2 ≤ ctx.Δ + layerW F_blue 2 := by
    have hx4_lt_n2 : x₄ < countGe ctx.n 2 := by omega
    have hpart1 : countGe ctx.a_top 2 + ctx.b_top.length - 1 ≤ ctx.Δ + layerW F_blue 2 := by
      by_cases hb4_big : ctx.Δ + 1 ≤ b_4.length
      · have hd := exactRemQKCount_ge_drop ctx.m ctx.hm ctx.w 0 0 (v := 1)
        rw [ns_countGe_drop_antitone ctx.hm.2.2 ctx.w 1] at hd
        have hge := layerW_shiftFam_ge_of_UV (k := 0) ctx.hn hmt_val hS_rest_le hz4_mem
          (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) le_rfl rfl hx4_lt_n2 (by rw [hcg_m1]; omega)
        rw [← hFblue_def, hcg_m1] at hge; omega
      · have hge := layerW_shiftFam_ge_of_UV (k := 0) ctx.hn hmt_val hS_rest_le hz4_mem
          (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) le_rfl rfl hx4_lt_n2 (by rw [hcg_m1]; omega)
        rw [← hFblue_def, hcg_m1] at hge; omega
    have hpart2 : ctx.a_top.length ≤ ctx.Δ + layerW F_blue 2 := by
      have hx4_lt_n1 : x₄ < countGe ctx.n 1 := by omega
      by_cases hcb2_big : ctx.r + q2 + 1 ≤ countGe b_4 2
      · have hhd2 : 2 ≤ ctx.m.headD 0 := d4_le_headD_of_countGe_pos ctx.hm (by omega : 1 ≤ countGe ctx.m 2)
        have hs2 := exactRemQKCount_ge_sub ctx.m ctx.w 0 0 (v := 2) (j := 2) le_rfl hhd2
        simp only [Nat.not_le.mpr (by decide : 0 < 2), ↓reduceIte, Nat.sub_zero] at hs2
        rw [← hq2_def, Nat.min_eq_right (by omega : q2 ≤ ctx.w)] at hs2
        have hge := layerW_shiftFam_ge_of_UV (k := 0) ctx.hn hmt_val hS_rest_le hz4_mem
          (by decide : 1 ≤ 2) le_rfl (by decide : 1 ≤ 2) rfl hx4_lt_n1 (by rw [hcg_m2]; omega)
        rw [← hFblue_def, hcg_m2] at hge; omega
      · have hge := layerW_shiftFam_ge_of_UV (k := 0) ctx.hn hmt_val hS_rest_le hz4_mem
          (by decide : 1 ≤ 2) le_rfl (by decide : 1 ≤ 2) rfl hx4_lt_n1 (by rw [hcg_m2]; omega)
        rw [← hFblue_def, hcg_m2] at hge; omega
    rw [hW2_eq]; exact max_le hpart1 hpart2
  have hFb_W3 : x2 + (b3 - ctx.r - q3) - 1 ≤ layerW F_blue 3 := by
    have hge := layerW_shiftFam_ge_of_UV (k := 0) ctx.hn hmt_val hS_rest_le hz4_mem
      (by decide : 1 ≤ 3) (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) rfl (by omega) (by rw [hcg_m2]; omega)
    rw [← hFblue_def, hcg_m2] at hge; omega
  have hFb_W4 : x2 + (b3 - ctx.r - q3) - 1 ≤ layerW F_blue 4 := by
    have hge := layerW_shiftFam_ge_of_UV (k := 0) ctx.hn hmt_val hS_rest_le hz4_mem
      (by decide : 1 ≤ 4) (by decide : 1 ≤ 2) (by decide : 1 ≤ 3) rfl (by omega) (by rw [hcg_m3]; omega)
    rw [← hFblue_def, hcg_m3] at hge; omega
  have hgoal_blue : (∑ h ∈ Finset.Icc 1 4, layerW F h) + 1 ≤
      4 * ctx.Δ + 2 + ∑ h ∈ Finset.Icc 1 4, layerW F_blue h := by
    rw [d4_sum_Icc_1_4, d4_sum_Icc_1_4]; omega
  have hcl := close_by_remBlue (D := 4) (L_bound := targetLFam F) (α := 1) (need := 1)
    ctx.hn ctx.hm ctx.hS ctx.hG hIH_le (Ks := [ctx.K_star]) (List.nodup_singleton _)
    hcomp_small (List.mem_singleton_self _) ctx.X he_tot_list
    (fun F_sub hFs hle hArr => hFsub_lt F_sub hFs (fun h hh => hF_def ▸ hle h hh) hArr)
    (by rw [hb0_4, ← hw_eq]; exact hmt_pos)
    (by
      subst hF_def; subst hFblue_def; subst hmt_def; subst hS_rest_def
      simp only [List.erase_cons_head, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add, hb0_4, hΔ_card, ← hr_eq, ← hw_eq]
      exact hgoal_blue)
  subst hF_def; exact hcl
set_option maxHeartbeats 400000 in
private lemma sub2_d4_case4C_W4_tau (ctx : Sub2Ctx)
    (hb0_4 : bdryDef ctx.G 4 ctx.K_star = 0)
    (hsmall : SmallBdryComp ctx.G 4 1 ctx.K_star)
    (hKcard : ctx.K_star.card = 2 * ctx.w + 1)
    (hHdeg4 : ∀ v : Fin ctx.N, ctx.H.degree v ≤ 4 - 1)
    (F : Finset (List ℕ × List ℕ)) (S' : Finset ℕ) (F' : Finset (List ℕ × List ℕ))
    (hS'_def : S' = finsetAdd ctx.S (achievableSet [ctx.K_star] ctx.X))
    (hF'_def : F' = shiftFam ctx.n ctx.m (ctx.d + ctx.Δ) S' 0)
    (hF'_val : IsValidFam F') (hArr_F' : ArrowsFam ctx.H F')
    (q2 q3 : ℕ) (hq2_def : q2 = gap2Q ctx.w 0 2) (hq3_def : q3 = gap2Q ctx.w 0 3)
    (hq3_mul : 4 * q3 ≤ 2 * ctx.w + 1)
    (hW4_gt : ctx.Δ + 1 ≤ layerW F 4)
    {x₄ : ℕ} (hmem₄' : (ctx.n.drop x₄, ctx.m.drop (ctx.d - x₄)) ∈ shiftFam ctx.n ctx.m ctx.d ctx.S 0)
    (a_4 b_4 : List ℕ) (ha4_def : a_4 = ctx.n.drop x₄) (hb4_def : b_4 = ctx.m.drop (ctx.d - x₄))
    (ha4_val : IsValidSeq a_4) (hb4_val : IsValidSeq b_4)
    (hArr4 : Arrows ctx.G (starForestL a_4) (starForestL b_4))
    (x2 b3 : ℕ) (hx2_def : x2 = countGe a_4 2) (hb3_def : b3 = countGe b_4 3)
    (hca₄_pos : 1 ≤ x2) (hcb₄_pos : 1 ≤ b3) (hW4_ub : layerW F 4 ≤ x2 + b3 - 1) :
    ∃ α₀ β₀ : ℕ, α₀ + β₀ = 3 ∧ (α₀ = 1 ∨ β₀ = 1) ∧
      layerW F 4 ≤ ctx.Δ + tauAB ctx.H α₀ β₀ := by
  have hΔ_eq : ctx.Δ = ctx.w + ctx.r := rfl
  have hw_eq : ctx.w = ctx.K_star.card / 2 := rfl
  have hr_eq : ctx.r = ctx.X.card := rfl
  have hΔ_card : ctx.K_star.card / 2 + ctx.X.card = ctx.Δ := rfl
  by_cases h4_notT : layerW F 4 ≤ ctx.Δ + layerW F' 4
  · obtain ⟨α₀, β₀, hsum0, htau0⟩ :=
      layerW_le_tauAB_of_arrowsFam hF'_val hArr_F' (h := 4) (by decide) (by omega)
    have hone : α₀ = 1 ∨ β₀ = 1 := by
      by_cases hα0 : α₀ = 0
      · exfalso
        have hβ3 : β₀ = 3 := by omega
        have hc0 : tauAB ctx.H 0 3 = 0 :=
          tauAB_eq_zero_of_hasABColoring (hasABColoring_zero_left hHdeg4)
        rw [hα0, hβ3, hc0] at htau0; omega
      · by_cases hβ0 : β₀ = 0
        · exfalso
          have hα3 : α₀ = 3 := by omega
          have hc0 : tauAB ctx.H 3 0 = 0 :=
            tauAB_eq_zero_of_hasABColoring (hasABColoring_zero_right hHdeg4)
          rw [hα3, hβ0, hc0] at htau0; omega
        · omega
    exact ⟨α₀, β₀, hsum0, hone, by omega⟩
  · push Not at h4_notT
    have htr4 := single_K_trapped_bounds (K_star := ctx.K_star) (X := ctx.X)
      (A := x2) (B := b3) hca₄_pos hcb₄_pos (by rw [hΔ_card]; omega)
      (fun y hyA hya hyb => by
        have hd := sub3_layerW_drop_of_achievable ctx.hn ctx.hm ctx.hS hmem₄'
          (K_star := ctx.K_star) (X := ctx.X) (h := 4) (u := 2) (v := 3) (y := y)
          (by decide) (by decide) (by decide) (by decide) hyA
          (ha4_def ▸ hx2_def ▸ hya) (hb4_def ▸ hb3_def ▸ hyb)
        rw [hΔ_card, ← hS'_def, ← hF'_def, ← ha4_def, ← hx2_def, ← hb4_def, ← hb3_def] at hd; omega)
    rw [← hw_eq, ← hr_eq] at htr4
    obtain ⟨y3, hy3_def⟩ : ∃ y3, y3 = countGe (b_4.drop ctx.r) 3 := ⟨_, rfl⟩
    have hy3_eq : y3 = b3 - ctx.r := by
      rw [hy3_def, hb3_def]; exact ns_countGe_drop_antitone hb4_val.2.2 ctx.r 3
    have hy3_ge2 : 2 ≤ y3 := by omega
    have hbstar_deg : ∑ v ∈ ctx.K_star, (delIntEdgesList ctx.G [ctx.K_star]).degree v ≤ 0 := by
      have hs := sum_degree_delIntEdgesList_le_bdryDef (List.mem_singleton_self _) hsmall
      rwa [hb0_4] at hs
    have hsdiff0 : (([ctx.K_star] : List (Finset (Fin ctx.N))).toFinset.erase ctx.K_star) \ ∅ = ∅ := by simp
    refine ⟨1, 2, rfl, Or.inl rfl, ?_⟩
    by_cases hx2_gt : q2 < x2
    · have hcap_le : starPackCapGe (a_4.drop 0) 2 (ctx.K_star.card - 0 + 0) ≤ q2 := by
        rw [hq2_def]
        simpa only [List.drop_zero, Nat.sub_zero, add_zero, hKcard, ← hw_eq] using
          starPackCapGe_le_gap2Q (a := a_4) 2 ctx.w 0
      have hl43 := lemma43_split_pack_obstruction ha4_val hb4_val hArr4
        (Ks := [ctx.K_star]) (List.mem_singleton_self _) (Ks₁ := ∅) (Finset.empty_subset _)
        (X := ctx.X) hbstar_deg (u := 2) (v := 3) (t := 0) (by decide) (by decide) (Nat.zero_le _)
        (by simpa [← hx2_def] using lt_of_le_of_lt hcap_le hx2_gt)
        (by rw [hsdiff0, Finset.sum_empty, zero_add, ← hr_eq, ← hy3_def]; omega)
      dsimp only at hl43
      rw [hsdiff0, Finset.sum_empty, List.drop_zero, zero_add, ← hr_eq, ← hx2_def, ← hy3_def] at hl43
      change x2 + y3 ≤ starPackCapGe a_4 2 (ctx.K_star.card - 0 + 0) + 0 + 1 + tauAB ctx.H 1 2 at hl43
      simp only [List.drop_zero] at hcap_le
      omega
    · by_cases hy3_gt : q3 < y3
      · have hcap_le : starPackCapGe (b_4.drop ctx.r) 3 (ctx.K_star.card - 0 + 0) ≤ q3 := by
          rw [hq3_def]
          simpa only [Nat.sub_zero, add_zero, hKcard] using
            starPackCapGe_le_gap2Q (a := b_4.drop ctx.r) 3 ctx.w 0
        have hl43 := lemma43_split_pack_obstruction_symm ha4_val hb4_val hArr4
          (Ks := [ctx.K_star]) (List.mem_singleton_self _) (Ks₁ := ∅) (Finset.empty_subset _)
          (X := ctx.X) hbstar_deg (u := 2) (v := 3) (t := 0) (by decide) (by decide) (Nat.zero_le _)
          (by rw [hsdiff0, Finset.sum_empty, zero_add, ← hr_eq]; exact lt_of_le_of_lt hcap_le (hy3_def ▸ hy3_gt))
          (by simp only [Finset.sum_empty, List.drop_zero, ← hx2_def]; omega)
        dsimp only at hl43
        rw [hsdiff0, Finset.sum_empty, List.drop_zero, zero_add, ← hr_eq, ← hx2_def, ← hy3_def] at hl43
        change x2 + y3 ≤ starPackCapGe (b_4.drop ctx.r) 3 (ctx.K_star.card - 0 + 0) + 0 + 1 + tauAB ctx.H 1 2 at hl43
        omega
      · obtain ⟨t0, ht0_def⟩ : ∃ t0, t0 = y3 - 1 := ⟨_, rfl⟩
        have ht0_le : t0 ≤ ctx.K_star.card := by omega
        have h2t0_le : 2 * t0 + 2 ≤ ctx.w := by omega
        have hcap_div : starPackCapGe a_4 2 (ctx.K_star.card - t0 + 0) ≤ (2 * ctx.w + 1 - t0) / 3 := by
          rw [add_zero, hKcard]; exact starPackCapGe_le_div a_4 2 _
        have hcap_lt : starPackCapGe a_4 2 (ctx.K_star.card - t0 + 0) < x2 := by omega
        have hl43 := lemma43_split_pack_obstruction ha4_val hb4_val hArr4
          (Ks := [ctx.K_star]) (List.mem_singleton_self _) (Ks₁ := ∅) (Finset.empty_subset _)
          (X := ctx.X) hbstar_deg (u := 2) (v := 3) (t := t0) (by decide) (by decide) ht0_le
          (by simpa [← hx2_def] using hcap_lt)
          (by rw [hsdiff0, Finset.sum_empty, zero_add, ← hr_eq, ← hy3_def]; omega)
        dsimp only at hl43
        rw [hsdiff0, Finset.sum_empty, List.drop_zero, zero_add, ← hr_eq, ← hx2_def, ← hy3_def] at hl43
        change x2 + y3 ≤ starPackCapGe a_4 2 (ctx.K_star.card - t0 + 0) + t0 + 1 + tauAB ctx.H 1 2 at hl43
        omega
private lemma sub2_d4_close_4C_red_3B (ctx : Sub2Ctx)
    (hKcard : ctx.K_star.card = 2 * ctx.w + 1)
    (hHdeg4 : ∀ v : Fin ctx.N, ctx.H.degree v ≤ 4 - 1)
    (he_tot4 : 4 * ctx.Δ + 2 + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard)
    (F : Finset (List ℕ × List ℕ)) (hF_def : F = shiftFam ctx.n ctx.m ctx.d ctx.S 0)
    (S' : Finset ℕ) (hS' : ∀ z ∈ S', z ≤ ctx.d + ctx.Δ)
    (F' : Finset (List ℕ × List ℕ)) (hF'_def : F' = shiftFam ctx.n ctx.m (ctx.d + ctx.Δ) S' 0)
    (hArr_F' : ArrowsFam ctx.H F') (hF'_lt : targetLFam F' < targetLFam F)
    (h1_notT : layerW F 1 ≤ ctx.Δ + layerW F' 1) (h2_notT' : layerW F 2 ≤ ctx.Δ + layerW F' 2)
    (hIH_le : IH_shift_le 0 (targetLFam F))
    (q2 q3 : ℕ) (_hq2_mul : 3 * q2 ≤ 2 * ctx.w + 1) (hq3_mul : 4 * q3 ≤ 2 * ctx.w + 1)
    (F_red : Finset (List ℕ × List ℕ))
    (hFred_W1 : layerW F 1 ≤ ctx.Δ + layerW F_red 1)
    (hFred_W2 : layerW F 2 ≤ ctx.Δ + layerW F_red 2)
    (hFred_W3_c2 : countGe ctx.a_top 2 - ctx.r - q2 ≤ layerW F_red 3)
    {α₀ β₀ : ℕ} (hW4_le_tau : layerW F 4 ≤ ctx.Δ + tauAB ctx.H α₀ β₀)
    (hdp_Fred : (layerW F_red 1 + layerW F_red 2 + layerW F_red 3) + tauAB ctx.H α₀ β₀ ≤
      ctx.H.edgeSet.ncard + 1)
    (hW4_gt : ctx.Δ + 1 ≤ layerW F 4)
    {x₄ : ℕ} (hx4_le : x₄ ≤ ctx.d)
    (hmem₄' : (ctx.n.drop x₄, ctx.m.drop (ctx.d - x₄)) ∈ shiftFam ctx.n ctx.m ctx.d ctx.S 0)
    (a_4 b_4 : List ℕ) (ha4_def : a_4 = ctx.n.drop x₄) (hb4_def : b_4 = ctx.m.drop (ctx.d - x₄))
    (ha4_val : IsValidSeq a_4) (hb4_val : IsValidSeq b_4)
    (hArr4 : Arrows ctx.G (starForestL a_4) (starForestL b_4))
    (x2 b3 : ℕ) (hx2_def : x2 = countGe a_4 2) (hb3_def : b3 = countGe b_4 3)
    (hcb₄_pos : 1 ≤ b3) (hW4_ub : layerW F 4 ≤ x2 + b3 - 1)
    (hb3_le_diff : b3 ≤ x₄ - ctx.x₀)
    (hx2_add_diff : x2 + (x₄ - ctx.x₀) = countGe ctx.a_top 2)
    (hb3_le : b3 ≤ ctx.r + q3)
    (h3_in_T : ctx.Δ + layerW F' 3 < layerW F 3)
    (S'_eq : S' = finsetAdd ctx.S (achievableSet [ctx.K_star] ctx.X))
    {x₃ : ℕ} (hx₃S : x₃ ∈ ctx.S)
    (ha3_lo : ctx.r + 2 ≤ (ctx.n.drop x₃).length)
    (hb3x_lo : ctx.r + 2 ≤ countGe (ctx.m.drop (ctx.d - x₃)) 3)
    (hW3_ub : layerW F 3 ≤ (ctx.n.drop x₃).length + countGe (ctx.m.drop (ctx.d - x₃)) 3 - 1) :
    (∑ h ∈ Finset.Icc 1 4, layerW F h) + 1 ≤ ctx.G.edgeSet.ncard := by
  have hΔ_eq : ctx.Δ = ctx.w + ctx.r := rfl
  have hw_eq : ctx.w = ctx.K_star.card / 2 := rfl
  have hr_eq : ctx.r = ctx.X.card := rfl
  have hΔ_card : ctx.K_star.card / 2 + ctx.X.card = ctx.Δ := rfl
  have hsum34_eq : (ctx.n.drop x₃).length + countGe (ctx.m.drop (ctx.d - x₃)) 3 = a_4.length + b3 := by
    have hx3_le := ctx.hS x₃ hx₃S
    have h1 : (ctx.n.drop x₃).length = ctx.n.length - x₃ := List.length_drop ..
    have h2 : countGe (ctx.m.drop (ctx.d - x₃)) 3 = countGe ctx.m 3 - (ctx.d - x₃) :=
      ns_countGe_drop_antitone ctx.hm.2.2 (ctx.d - x₃) 3
    have h3 : a_4.length = ctx.n.length - x₄ := by rw [ha4_def, List.length_drop]
    have h4 : b3 = countGe ctx.m 3 - (ctx.d - x₄) := by
      rw [hb3_def, hb4_def]; exact ns_countGe_drop_antitone ctx.hm.2.2 (ctx.d - x₄) 3
    have ha4_pos := isValidSeq_length_pos ha4_val
    omega
  have hc1a4 : countGe a_4 1 = a_4.length := ns_countGe_one_eq_length ha4_val
  have htr4_3 := single_K_trapped_bounds (K_star := ctx.K_star) (X := ctx.X)
    (A := a_4.length) (B := b3) (isValidSeq_length_pos ha4_val) hcb₄_pos
    (by rw [hΔ_card]; omega)
    (fun y hyA hya hyb => by
      have hd := sub3_layerW_drop_of_achievable ctx.hn ctx.hm ctx.hS hmem₄'
        (K_star := ctx.K_star) (X := ctx.X) (h := 3) (u := 1) (v := 3) (y := y)
        (by decide) le_rfl (by decide) (by decide) hyA
        (by rw [← ha4_def, hc1a4]; exact hya) (hb4_def ▸ hb3_def ▸ hyb)
      rw [hΔ_card, ← S'_eq, ← hF'_def, ← ha4_def, hc1a4, ← hb4_def, ← hb3_def] at hd; omega)
  rw [← hw_eq, ← hr_eq] at htr4_3
  have hb3_ge_r2 : ctx.r + 2 ≤ b3 := by omega
  by_cases hfit_or_hi : q2 ≤ x2 + 1 ∨ excessSum a_4 + 2 * a_4.length ≤ ctx.K_star.card
  · rcases hfit_or_hi with hhi | hfitA
    · rw [d4_sum_Icc_1_4]; omega
    · have hx2_le_ex : x2 ≤ excessSum a_4 := hx2_def ▸ d4_countGe2_le_excessSum a_4
      rw [d4_sum_Icc_1_4]; omega
  · push Not at hfit_or_hi
    obtain ⟨hx2_lt, hnotfitA⟩ := hfit_or_hi
    have hsdiff0 : (([ctx.K_star] : List (Finset (Fin ctx.N))).toFinset.erase ctx.K_star) \ ∅ = ∅ := by simp
    have hy3_pos : 1 ≤ countGe (b_4.drop ctx.r) 3 := by
      rw [ns_countGe_drop_antitone hb4_val.2.2, ← hb3_def]; omega
    have hu43 := caseII_u43_m_obstruction_symm ha4_val hb4_val hArr4
      (Ks := [ctx.K_star]) (List.mem_singleton_self _) (Ks₁ := ∅) (Finset.empty_subset _)
      (X := ctx.X) (h := 3) (by decide)
      (by rw [hsdiff0, Finset.sum_empty, zero_add, ← hr_eq]; exact hy3_pos)
      (by simpa using hnotfitA)
    dsimp only at hu43
    rw [hsdiff0, Finset.sum_empty, List.drop_zero, zero_add, ← hr_eq] at hu43
    change a_4.length + countGe (b_4.drop ctx.r) 3 ≤
      starPackCap a_4 ctx.K_star.card + 1 + tauAB ctx.H 0 2 at hu43
    rw [ns_countGe_drop_antitone hb4_val.2.2 ctx.r 3, ← hb3_def] at hu43
    have hcap_tier := starPackCap_two_tier_one_two ha4_val ctx.K_star.card
    rw [← hx2_def] at hcap_tier
    have htau03_0 : tauAB ctx.H 0 3 = 0 :=
      tauAB_eq_zero_of_hasABColoring (hasABColoring_zero_left hHdeg4)
    have hgoal_dpZ : (∑ h ∈ Finset.Icc 1 4, layerW F h) + 1 ≤
        4 * ctx.Δ + 2 + (∑ h ∈ Finset.Icc 1 2, layerW F' h) +
        ∑ h ∈ Finset.Icc (2 + 1) 4, tauAB ctx.H 0 (h - 1) := by
      rw [d4_sum_Icc_1_4, d4_sum_Icc_1_2, d4_sum_Icc_3_4]
      change _ ≤ 4 * ctx.Δ + 2 + (layerW F' 1 + layerW F' 2) + (tauAB ctx.H 0 2 + tauAB ctx.H 0 3)
      omega
    have hcl := close_by_dpZ (D := 4) (M := 2) (by decide) (by decide)
      ctx.hn ctx.hm hS' (hF'_def ▸ hArr_F') hIH_le (hF'_def ▸ hF'_lt) he_tot4
      (fun _ => 0) (fun h => h - 1)
      (fun h hh => ⟨by omega, Or.inl rfl⟩)
      (by subst hF_def; subst hF'_def; exact hgoal_dpZ)
    subst hF_def; exact hcl
set_option maxHeartbeats 400000 in
private lemma sub2_d4_close_4C_red (ctx : Sub2Ctx)
    (hb0_4 : bdryDef ctx.G 4 ctx.K_star = 0)
    (hKcard : ctx.K_star.card = 2 * ctx.w + 1)
    (hsmall : SmallBdryComp ctx.G 4 1 ctx.K_star)
    (hHdeg4 : ∀ v : Fin ctx.N, ctx.H.degree v ≤ 4 - 1)
    (he_tot4 : 4 * ctx.Δ + 2 + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard)
    (F : Finset (List ℕ × List ℕ)) (hF_def : F = shiftFam ctx.n ctx.m ctx.d ctx.S 0)
    (S' : Finset ℕ) (hS'_def : S' = finsetAdd ctx.S (achievableSet [ctx.K_star] ctx.X))
    (hS' : ∀ z ∈ S', z ≤ ctx.d + ctx.Δ)
    (F' : Finset (List ℕ × List ℕ)) (hF'_def : F' = shiftFam ctx.n ctx.m (ctx.d + ctx.Δ) S' 0)
    (hArr_F' : ArrowsFam ctx.H F') (hF'_lt : targetLFam F' < targetLFam F)
    (h1_notT : layerW F 1 ≤ ctx.Δ + layerW F' 1) (h2_notT' : layerW F 2 ≤ ctx.Δ + layerW F' 2)
    (hIH_le : IH_shift_le 0 (targetLFam F))
    (hFsub_lt : ∀ F_sub, IsValidFam F_sub →
      (∀ h, 1 ≤ h → layerW F_sub h ≤ layerW F h) →
      ArrowsFam ctx.H F_sub → targetLFam F_sub < targetLFam F)
    (S_rest : Finset ℕ)
    (hS_rest_def : S_rest = finsetAdd ctx.S (achievableSet ([] : List (Finset (Fin ctx.N))) ctx.X))
    (hS_rest_le : ∀ z ∈ S_rest, z ≤ ctx.d + ctx.r)
    (hz0_mem : ctx.x₀ + ctx.r ∈ S_rest)
    (q2 q3 : ℕ) (hq3_def : q3 = gap2Q ctx.w 0 3)
    (_hq2_mul : 3 * q2 ≤ 2 * ctx.w + 1) (hq3_mul : 4 * q3 ≤ 2 * ctx.w + 1)
    (hx₀_le : ctx.x₀ ≤ ctx.d) (hb_len_m : ctx.b_top.length + (ctx.d - ctx.x₀) = countGe ctx.m 1)
    (hc3_n : countGe ctx.a_top 3 = countGe ctx.n 3 - ctx.x₀)
    (nt : List ℕ) (hnt_def : nt = exactRemQK ctx.n ctx.w 0 0)
    (hnt_pos : 1 ≤ exactRemQKCount ctx.n ctx.w 0 0 1) (hnt_val : IsValidSeq nt)
    (F_red : Finset (List ℕ × List ℕ)) (hFred_def : F_red = shiftFam nt ctx.m (ctx.d + ctx.r) S_rest 0)
    (hFred_W1 : layerW F 1 ≤ ctx.Δ + layerW F_red 1)
    (hFred_W2 : layerW F 2 ≤ ctx.Δ + layerW F_red 2 ∧
      (countGe ctx.a_top 2 - ctx.r - q2) + ctx.b_top.length - 1 ≤ layerW F_red 2)
    (hFred_W3_c2 : countGe ctx.a_top 2 - ctx.r - q2 ≤ layerW F_red 3)
    (hW2_eq : layerW F 2 = max (countGe ctx.a_top 2 + ctx.b_top.length - 1) ctx.a_top.length)
    (h3_in_T : ctx.Δ + layerW F' 3 < layerW F 3)
    (hW4_gt : ctx.Δ + 1 ≤ layerW F 4)
    {α₀ β₀ : ℕ} (hsum0 : α₀ + β₀ = 3) (hone : α₀ = 1 ∨ β₀ = 1)
    (hW4_le_tau : layerW F 4 ≤ ctx.Δ + tauAB ctx.H α₀ β₀)
    {x₄ : ℕ} (hx4_le : x₄ ≤ ctx.d)
    (hmem₄' : (ctx.n.drop x₄, ctx.m.drop (ctx.d - x₄)) ∈ shiftFam ctx.n ctx.m ctx.d ctx.S 0)
    (a_4 b_4 : List ℕ) (ha4_def : a_4 = ctx.n.drop x₄) (hb4_def : b_4 = ctx.m.drop (ctx.d - x₄))
    (ha4_val : IsValidSeq a_4) (hb4_val : IsValidSeq b_4)
    (hArr4 : Arrows ctx.G (starForestL a_4) (starForestL b_4))
    (x2 b3 : ℕ) (hx2_def : x2 = countGe a_4 2) (hb3_def : b3 = countGe b_4 3)
    (hcb₄_pos : 1 ≤ b3) (hW4_ub : layerW F 4 ≤ x2 + b3 - 1)
    (hant3 : a_4.length + (x₄ - ctx.x₀) = ctx.a_top.length)
    (hb3_le_diff : b3 ≤ x₄ - ctx.x₀)
    (hx2_add_diff : x2 + (x₄ - ctx.x₀) = countGe ctx.a_top 2)
    (hb3_le : b3 ≤ ctx.r + q3)
    (h3_cases :
      (ctx.r + 2 ≤ countGe ctx.a_top 3 ∧ countGe ctx.a_top 3 ≤ ctx.w ∧
        ctx.r + 2 ≤ ctx.b_top.length ∧ ctx.b_top.length ≤ ctx.w ∧
        layerW F 3 ≤ countGe ctx.a_top 3 + ctx.b_top.length - 1) ∨
      (∃ x₃ ∈ ctx.S, ctx.x₀ < x₃ ∧ (ctx.n.drop x₃, ctx.m.drop (ctx.d - x₃)) ∈ F ∧
        ctx.r + 2 ≤ (ctx.n.drop x₃).length ∧ (ctx.n.drop x₃).length ≤ ctx.w ∧
        ctx.r + 2 ≤ countGe (ctx.m.drop (ctx.d - x₃)) 3 ∧ countGe (ctx.m.drop (ctx.d - x₃)) 3 ≤ ctx.w ∧
        layerW F 3 ≤ (ctx.n.drop x₃).length + countGe (ctx.m.drop (ctx.d - x₃)) 3 - 1)) :
    (∑ h ∈ Finset.Icc 1 4, layerW F h) + 1 ≤ ctx.G.edgeSet.ncard := by
  have hΔ_eq : ctx.Δ = ctx.w + ctx.r := rfl
  have hw_eq : ctx.w = ctx.K_star.card / 2 := rfl
  have hr_eq : ctx.r = ctx.X.card := rfl
  have hΔ_card : ctx.K_star.card / 2 + ctx.X.card = ctx.Δ := rfl
  have hbt2 : 2 ≤ ctx.b_top.length := ctx.hbt_ge2
  have hbig_c2 : ctx.Δ + 1 ≤ countGe ctx.a_top 2 := ctx.hbig_c2
  have hle_s : countGe ctx.a_top 2 ≤ ctx.a_top.length := List.length_filter_le ..
  have ht_le_Δ : ctx.b_top.length ≤ ctx.Δ :=
    sub2_t_le_Delta ctx.hHdeg ctx.ha_val ctx.hb_val ctx.haD (ctx.hG _ ctx.hmem)
  have hArr_Fred : ArrowsFam ctx.H F_red := by
    rw [hFred_def, hnt_def, hS_rest_def]
    have hs_deg : ∑ x ∈ ctx.K_star, (delIntEdgesList ctx.G [ctx.K_star]).degree x ≤ 0 := by
      have hs := sum_degree_delIntEdgesList_le_bdryDef (List.mem_singleton_self _) hsmall
      rwa [hb0_4] at hs
    have h1 := arrowsFam_exactRemQK_shiftFam_red ctx.hn ctx.hm ctx.hS ctx.hG
      [ctx.K_star] (List.nodup_singleton _) (List.mem_singleton_self _) ctx.X (bstar := 0)
      (by omega) hs_deg
    simpa only [List.erase_cons_head, List.map_nil, List.sum_nil, zero_add, delIntEdgesList, Sub2Ctx.H,
      ← hw_eq, ← hr_eq] using h1
  have hS_rest_ex : ∀ z ∈ S_rest.image (fun y => ctx.d + ctx.r - y),
      ∃ x ∈ ctx.S.image (fun y => ctx.d - y), x ≤ z ∧ z - x ≤ ctx.r := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨_, hmem, rfl⟩
    rw [hS_rest_def] at hmem
    rcases mem_finsetAdd_iff.mp hmem with ⟨x, hx, y, hy, rfl⟩
    have := ctx.hS x hx
    have hy_le := achievableSet_le_delta (Ks := []) List.nodup_nil hy
    simp only [List.map_nil, List.sum_nil, zero_add] at hy_le
    exact ⟨ctx.d - x, Finset.mem_image.mpr ⟨x, hx, rfl⟩, by omega, by omega⟩
  have hFred_le_F : ∀ h, 1 ≤ h → layerW F_red h ≤ layerW F h := fun h hh => by
    rw [hFred_def, hnt_def, hF_def]
    have hS_sw : ∀ x ∈ ctx.S.image (fun y => ctx.d - y), x ≤ ctx.d := fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩; omega
    have h1 := layerW_exactRemQK_blue_le ctx.hm ctx.hn hS_sw hS_rest_ex hnt_pos hh
    rw [shiftFam_swap hS_rest_le, layerW_image_swap] at h1
    rw [shiftFam_swap ctx.hS, layerW_image_swap] at h1
    exact h1
  have hFred_lt : targetLFam F_red < targetLFam F :=
    hFsub_lt F_red (hFred_def ▸ isValidFam_shiftFam hnt_val ctx.hm (ctx.d + ctx.r) S_rest 0)
      hFred_le_F hArr_Fred
  have hdp_Fred : (layerW F_red 1 + layerW F_red 2 + layerW F_red 3) + tauAB ctx.H α₀ β₀ ≤
      ctx.H.edgeSet.ncard + 1 := by
    subst hFred_def
    have hraw := degree_peel_sum_topTau_zero_alpha1 (D := 4) (M := 3) le_rfl hsum0 hone
      hnt_val ctx.hm hS_rest_le hArr_Fred hIH_le hFred_lt
      (fun _ => 0) (fun _ => 0)
      (fun h hh => by exfalso; have := Finset.mem_Icc.mp hh; omega)
    have hemp : Finset.Icc (3 + 2) 4 = ∅ := by
      ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty, add_zero, if_pos rfl, d4_sum_Icc_1_3] at hraw
    exact hraw
  have hc2_ge_xb : x2 + b3 ≤ countGe ctx.a_top 2 := by omega
  rcases h3_cases with ⟨hc3_lo, hc3_hi, ht_lo, ht_hi, hW3_ub⟩ |
      ⟨x₃, hx₃S, _hlt₃, _hmem₃, ha3_lo, _ha3_hi, hb3x_lo, _hb3x_hi, hW3_ub⟩
  · by_cases hc3_gt_q : ctx.r + q3 < countGe ctx.a_top 3
    · have hc3_n' : countGe ctx.a_top 3 + ctx.x₀ = countGe ctx.n 3 := by omega
      have hnt3_ge : ctx.x₀ + ctx.r + (countGe ctx.a_top 3 - ctx.r - q3) ≤ exactRemQKCount ctx.n ctx.w 0 0 3 := by
        have hhd : 3 ≤ ctx.n.headD 0 := d4_le_headD_of_countGe_pos ctx.hn (by omega : 1 ≤ countGe ctx.n 3)
        have hs := exactRemQKCount_ge_sub ctx.n ctx.w 0 0 (v := 3) (j := 3) le_rfl hhd
        simp only [Nat.not_le.mpr (by decide : 0 < 3), ↓reduceIte, Nat.sub_zero] at hs
        rw [← hq3_def, Nat.min_eq_right (by omega : q3 ≤ ctx.w)] at hs
        omega
      have hcg_nt3 : countGe nt 3 = exactRemQKCount ctx.n ctx.w 0 0 3 := by
        rw [hnt_def]; exact countGe_exactRemQK ctx.n ctx.w 0 0 (by decide)
      have hFred_W3_c3 : (countGe ctx.a_top 3 - ctx.r - q3) + ctx.b_top.length - 1 ≤ layerW F_red 3 := by
        have hge := layerW_shiftFam_ge_of_UV (k := 0) hnt_val ctx.hm hS_rest_le hz0_mem
          (by decide : 1 ≤ 3) (by decide : 1 ≤ 3) le_rfl rfl (by rw [hcg_nt3]; omega) (by omega)
        rw [← hFred_def, hcg_nt3] at hge; omega
      rw [d4_sum_Icc_1_4]
      omega
    · have hs_le_c2t : ctx.a_top.length ≤ countGe ctx.a_top 2 + ctx.b_top.length - 1 := by
        by_contra hgt_s; push Not at hgt_s
        have hx2_t_le : x2 + ctx.b_top.length ≤ a_4.length := by omega
        have ha4_gt_w : ctx.w < a_4.length := by omega
        have hc1a4 : countGe a_4 1 = a_4.length := ns_countGe_one_eq_length ha4_val
        by_cases hb3_gt_r : ctx.r < b3
        · have hyA : ctx.w ∈ achievableSet [ctx.K_star] ctx.X := by
            rw [mem_achievableSet_iff]
            exact ⟨{ctx.K_star}, by simp, 0, Nat.zero_le _, by simp [hw_eq]⟩
          have hd := sub3_layerW_drop_of_achievable ctx.hn ctx.hm ctx.hS hmem₄'
            (K_star := ctx.K_star) (X := ctx.X) (h := 3) (u := 1) (v := 3) (y := ctx.w)
            (by decide) le_rfl (by decide) (by decide) hyA
            (by rw [← ha4_def, hc1a4]; exact ha4_gt_w) (by rw [← hb4_def, ← hb3_def, hΔ_card]; omega)
          rw [hΔ_card, ← hS'_def, ← hF'_def, ← ha4_def, hc1a4, ← hb4_def, ← hb3_def] at hd; omega
        · obtain ⟨y, hy_def⟩ : ∃ y, y = ctx.Δ + 1 - b3 := ⟨_, rfl⟩
          have hyA : y ∈ achievableSet [ctx.K_star] ctx.X := by
            rw [mem_achievableSet_iff]
            refine ⟨{ctx.K_star}, by simp, y - ctx.w, ?_, ?_⟩
            · omega
            · simp only [Finset.sum_singleton]; omega
          have hd := sub3_layerW_drop_of_achievable ctx.hn ctx.hm ctx.hS hmem₄'
            (K_star := ctx.K_star) (X := ctx.X) (h := 3) (u := 1) (v := 3) (y := y)
            (by decide) le_rfl (by decide) (by decide) hyA
            (by rw [← ha4_def, hc1a4]; omega) (by rw [← hb4_def, ← hb3_def, hΔ_card]; omega)
          rw [hΔ_card, ← hS'_def, ← hF'_def, ← ha4_def, hc1a4, ← hb4_def, ← hb3_def] at hd; omega
      have hW2_eq_left : layerW F 2 = countGe ctx.a_top 2 + ctx.b_top.length - 1 := by
        rw [hW2_eq, max_eq_left hs_le_c2t]
      rw [d4_sum_Icc_1_4]
      omega
  · exact sub2_d4_close_4C_red_3B ctx hKcard hHdeg4 he_tot4 F hF_def S' hS' F' hF'_def hArr_F' hF'_lt
      h1_notT h2_notT' hIH_le q2 q3 _hq2_mul hq3_mul F_red hFred_W1 hFred_W2.1 hFred_W3_c2
      hW4_le_tau hdp_Fred hW4_gt hx4_le hmem₄' a_4 b_4 ha4_def hb4_def ha4_val hb4_val hArr4
      x2 b3 hx2_def hb3_def hcb₄_pos hW4_ub hb3_le_diff hx2_add_diff hb3_le h3_in_T hS'_def hx₃S
      ha3_lo hb3x_lo hW3_ub
set_option maxHeartbeats 400000 in
theorem sub2_close_D4 (ctx : Sub2Ctx) (hD4 : ctx.D = 4)
    (hb0 : bdryDef ctx.G ctx.D ctx.K_star = 0)
    (hr_lt_w : ctx.r + 2 ≤ ctx.w)
    (hIH : IH_shift_k0 (targetLFam (shiftFam ctx.n ctx.m ctx.d ctx.S 0)))
    (hG_lb : ctx.D * (ctx.K_star.card / 2 + ctx.X.card) + (ctx.D - bdryDef ctx.G ctx.D ctx.K_star) / 2 +
      ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard)
    (hW1' : layerW (shiftFam ctx.n ctx.m ctx.d ctx.S 0) (ctx.D + 1) ≤ 1)
    (h2_notT : layerW (shiftFam ctx.n ctx.m ctx.d ctx.S 0) 2 ≤ ctx.Δ +
      layerW (shiftFam ctx.n ctx.m (ctx.d + ctx.Δ)
        (finsetAdd ctx.S (achievableSet [ctx.K_star] ctx.X)) 0) 2)
    (hnot_pure_core : ¬ ((∀ h ∈ Finset.Icc 4 ctx.D,
        layerW (shiftFam ctx.n ctx.m ctx.d ctx.S 0) h ≤ ctx.Δ) ∧
      layerW (shiftFam ctx.n ctx.m ctx.d ctx.S 0) 3 ≤ countGe ctx.a_top 2))
    (hnot_D1b : ¬ ∃ (T_1b : Finset ℕ) (E3_n : ℕ),
      T_1b ⊆ Finset.Icc 4 (ctx.D - 1) ∧
      ctx.r + 1 ≤ ctx.t_m2_nat + 2 ∧ ctx.t_m2_nat + 2 ≤ ctx.w ∧
      (∀ h ∈ T_1b, ctx.w + ctx.r - ctx.t_m2_nat ≤ countGe ctx.a_top h ∧ countGe ctx.a_top h ≤ ctx.w) ∧
      (∀ h ∈ T_1b, layerW (shiftFam ctx.n ctx.m ctx.d ctx.S 0) h ≤ countGe ctx.a_top h + ctx.b_top.length - 1) ∧
      (∀ h ∈ Finset.Icc 4 ctx.D \ T_1b, layerW (shiftFam ctx.n ctx.m ctx.d ctx.S 0) h ≤ ctx.Δ) ∧
      (E3_n = 0 ∨ (countGe ctx.a_top 3 ≤ ctx.w ∧ 1 ≤ E3_n ∧
        E3_n + (ctx.w + ctx.r - ctx.t_m2_nat - 2) + 2 + ctx.c2_ex_nat = countGe ctx.a_top 3)) ∧
      (layerW (shiftFam ctx.n ctx.m ctx.d ctx.S 0) 3 : ℤ) - (ctx.Δ : ℤ) ≤
        (ctx.c2_ex_nat : ℤ) + 1 + (E3_n : ℤ))
    (hnot_D2 : ¬ ∃ (x : ℕ) (T_4 : Finset ℕ) (E3 : ℕ),
      x ∈ ctx.S ∧ ctx.x₀ < x ∧
      (ctx.n.drop x, ctx.m.drop (ctx.d - x)) ∈ shiftFam ctx.n ctx.m ctx.d ctx.S 0 ∧
      (ctx.n.drop x).length ≤ ctx.w ∧
      T_4 ⊆ Finset.Icc 4 ctx.D ∧
      (T_4 = ∅ ∨ (∀ h ∈ T_4,
        ctx.r + (ctx.w - (ctx.n.drop x).length) + 2 ≤ countGe (ctx.m.drop (ctx.d - x)) h ∧
        countGe (ctx.m.drop (ctx.d - x)) h ≤ ctx.w)) ∧
      (∀ h ∈ T_4, layerW (shiftFam ctx.n ctx.m ctx.d ctx.S 0) h ≤
        (ctx.n.drop x).length + countGe (ctx.m.drop (ctx.d - x)) h - 1) ∧
      (∀ h ∈ Finset.Icc 4 ctx.D \ T_4, layerW (shiftFam ctx.n ctx.m ctx.d ctx.S 0) h ≤ ctx.Δ) ∧
      (E3 = 0 ∨
        (E3 = countGe (ctx.m.drop (ctx.d - x)) 3 - (ctx.r + (ctx.w - (ctx.n.drop x).length) + ctx.c2_ex_nat + 2) ∧
         1 ≤ E3 ∧ countGe (ctx.m.drop (ctx.d - x)) 3 ≤ ctx.w)) ∧
      (layerW (shiftFam ctx.n ctx.m ctx.d ctx.S 0) 3 : ℤ) - (ctx.Δ : ℤ) ≤
        (ctx.c2_ex_nat : ℤ) + 1 + (E3 : ℤ)) :
    targetLFam (shiftFam ctx.n ctx.m ctx.d ctx.S 0) ≤ ctx.G.edgeSet.ncard := by
  obtain ⟨F, hF_def⟩ : ∃ F, F = shiftFam ctx.n ctx.m ctx.d ctx.S 0 := ⟨_, rfl⟩
  obtain ⟨S', hS'_def⟩ : ∃ S', S' = finsetAdd ctx.S (achievableSet [ctx.K_star] ctx.X) := ⟨_, rfl⟩
  obtain ⟨F', hF'_def⟩ : ∃ F', F' = shiftFam ctx.n ctx.m (ctx.d + ctx.Δ) S' 0 := ⟨_, rfl⟩
  have hΔ_eq : ctx.Δ = ctx.w + ctx.r := rfl
  have hw_eq : ctx.w = ctx.K_star.card / 2 := rfl
  have hr_eq : ctx.r = ctx.X.card := rfl
  have hΔ_card : ctx.K_star.card / 2 + ctx.X.card = ctx.Δ := rfl
  have h1_notT : layerW F 1 ≤ ctx.Δ + layerW F' 1 := by
    have h1 := ctx.h1T
    rw [hΔ_card, ← hS'_def, ← hF'_def, ← hF_def] at h1
    exact h1
  have h2_notT' : layerW F 2 ≤ ctx.Δ + layerW F' 2 := by
    rw [← hS'_def, ← hF'_def, ← hF_def] at h2_notT
    exact h2_notT
  have hF_val : IsValidFam F := hF_def ▸ isValidFam_shiftFam ctx.hn ctx.hm ctx.d ctx.S 0
  have hS' : ∀ z ∈ S', z ≤ ctx.d + ctx.Δ := by
    rw [hS'_def]; intro z hz; rcases mem_finsetAdd_iff.mp hz with ⟨x, hx, y, hy, rfl⟩
    have := ctx.hS x hx
    have hy_le := achievableSet_le_delta (Ks := [ctx.K_star]) (List.nodup_singleton _) hy
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hy_le
    omega
  have hF'_val : IsValidFam F' := hF'_def ▸ isValidFam_shiftFam ctx.hn ctx.hm (ctx.d + ctx.Δ) S' 0
  have hArr_F' : ArrowsFam ctx.H F' := by
    rw [hF'_def, hS'_def]
    have h1 := arrowsFam_shiftFam_of_oddDegD_extract ctx.hn ctx.hm ctx.hS ctx.hG [ctx.K_star]
      (List.nodup_singleton _) (List.pairwise_singleton ..) ctx.X
    simpa [List.map_cons, List.map_nil, hw_eq, hr_eq, hΔ_eq, delIntEdgesList, Sub2Ctx.H] using h1
  have hKcard : ctx.K_star.card = 2 * ctx.w + 1 := by
    have := oddDegDComp_card_eq ctx.hK; omega
  have hw2 : 2 ≤ ctx.w := by omega
  have hb0_4 : bdryDef ctx.G 4 ctx.K_star = 0 := hD4 ▸ hb0
  have hK4 : OddDegDComp ctx.G 4 ctx.K_star := hD4 ▸ ctx.hK
  have hW5_eq1 : layerW F 5 = 1 := by
    have h1 : 1 ≤ layerW F (4 + 1) := by rw [hF_def, ← hD4]; exact ctx.hWtop_lb
    have h2 : layerW F (4 + 1) ≤ 1 := by rw [hF_def, ← hD4]; exact hW1'
    change 1 ≤ layerW F 5 at h1
    change layerW F 5 ≤ 1 at h2
    omega
  have hLF_eq : targetLFam F = (∑ h ∈ Finset.Icc 1 4, layerW F h) + 1 := by
    have hell4 : ellFam F 2 = 4 + 1 := by rw [hF_def, ← hD4]; exact ctx.hell
    rw [targetLFam_eq_sum_layerW_D hF_val hell4]
    have hsp : Finset.Icc 1 (4 + 1) = insert 5 (Finset.Icc 1 4) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp), hW5_eq1, add_comm]
  suffices hgoal_tot : (∑ h ∈ Finset.Icc 1 4, layerW F h) + 1 ≤ ctx.G.edgeSet.ncard by
    rw [← hLF_eq] at hgoal_tot
    exact hF_def ▸ hgoal_tot
  have he_tot4 : 4 * ctx.Δ + 2 + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := by
    have h := hG_lb; rw [hD4, hb0_4, hΔ_card] at h
    change 4 * ctx.Δ + (4 - 0) / 2 + ctx.H.edgeSet.ncard ≤ _ at h; omega
  have hHdeg4 : ∀ v : Fin ctx.N, ctx.H.degree v ≤ 4 - 1 := fun v => hD4 ▸ ctx.hHdeg v
  have hell4 : ellFam F 2 = 4 + 1 := by rw [hF_def, ← hD4]; exact ctx.hell
  have hF'_lt : targetLFam F' < targetLFam F := by
    rw [hF'_def, hS'_def, hF_def]
    have hlt := targetLFam_shiftFam_extract_lt (D := 4) (by decide) ctx.hn ctx.hm ctx.hS
      (hF_def ▸ hell4) (Ks_sub := [ctx.K_star]) (List.nodup_singleton _)
      (fun K hK => by rw [List.mem_singleton] at hK; subst hK; exact hK4)
      (X := ctx.X) (by
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        omega)
    have hcard_eq : (ctx.K_star.card - 1) / 2 = ctx.K_star.card / 2 := by omega
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hcard_eq, hΔ_card] using hlt
  have hIH_le : IH_shift_le 0 (targetLFam F) := hF_def ▸ hIH
  have hFsub_lt : ∀ F_sub, IsValidFam F_sub →
      (∀ h, 1 ≤ h → layerW F_sub h ≤ layerW F h) →
      ArrowsFam ctx.H F_sub → targetLFam F_sub < targetLFam F :=
    fun F_sub hFs hle hArr => targetLFam_lt_of_deg_lt_ell (by decide : 2 ≤ 4) hHdeg4 hF_val hFs hArr hell4 hle
  have hsmall : SmallBdryComp ctx.G 4 1 ctx.K_star :=
    { toOddDegDComp := hK4
      hab_lt := by rw [hb0_4]; decide }
  have hcomp_small : ∀ K ∈ ([ctx.K_star] : List (Finset (Fin ctx.N))), SmallBdryComp ctx.G 4 1 K := by
    intro K hK; rw [List.mem_singleton] at hK; subst hK; exact hsmall
  have he_tot_list : 4 * ((([ctx.K_star] : List (Finset (Fin ctx.N))).map (fun K => K.card / 2)).sum + ctx.X.card) +
      (([ctx.K_star] : List (Finset (Fin ctx.N))).map (fun K => (4 - bdryDef ctx.G 4 K) / 2)).sum +
      (deleteVertsEdges (delIntEdgesList ctx.G [ctx.K_star]) ctx.X).edgeSet.ncard ≤ ctx.G.edgeSet.ncard := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hb0_4, hΔ_card]
    exact he_tot4
  have ht_le_Δ : ctx.b_top.length ≤ ctx.Δ :=
    sub2_t_le_Delta ctx.hHdeg ctx.ha_val ctx.hb_val ctx.haD (ctx.hG _ ctx.hmem)
  have hbt2 : 2 ≤ ctx.b_top.length := ctx.hbt_ge2
  have hbig_c2 : ctx.Δ + 1 ≤ countGe ctx.a_top 2 := ctx.hbig_c2
  have hle_s : countGe ctx.a_top 2 ≤ ctx.a_top.length := List.length_filter_le ..
  have hW1_eq : layerW F 1 = ctx.a_top.length + ctx.b_top.length - 1 := hF_def ▸ ctx.hW1_eq
  have hW2_eq : layerW F 2 = max (countGe ctx.a_top 2 + ctx.b_top.length - 1) ctx.a_top.length :=
    hF_def ▸ ctx.hW2_eq
  have hc2_le_W'3 : countGe ctx.a_top 2 ≤ ctx.Δ + layerW F' 3 := by
    have hd := sub3_layerW_drop_of_achievable ctx.hn ctx.hm ctx.hS ctx.hmem
      (K_star := ctx.K_star) (X := ctx.X) (h := 3) (u := 2) (v := 2) (y := ctx.Δ)
      (by decide) (by decide) (by decide) (by decide)
      (by rw [← hΔ_card]; exact sub3_delta_mem_achievable ctx.K_star ctx.X)
      (by omega) (by rw [ctx.hcb2, hΔ_card]; omega)
    rw [hΔ_card, ← hS'_def, ← hF'_def, ctx.hcb2, Nat.add_sub_cancel] at hd
    exact hd
  have hd4_cases : ∀ (h : ℕ), 3 ≤ h →
      layerW F h ≤ max (countGe ctx.a_top h + ctx.b_top.length - 1) (countGe ctx.a_top (h - 1)) ∨
      (∃ x ∈ ctx.S, ctx.x₀ < x ∧ (ctx.n.drop x, ctx.m.drop (ctx.d - x)) ∈ F ∧
        1 ≤ countGe (ctx.m.drop (ctx.d - x)) h ∧
        layerW F h ≤ (ctx.n.drop x).length + countGe (ctx.m.drop (ctx.d - x)) h - 1) ∨
      (∃ x ∈ ctx.S, ∃ u v : ℕ, ctx.x₀ < x ∧ (ctx.n.drop x, ctx.m.drop (ctx.d - x)) ∈ F ∧
        2 ≤ u ∧ 3 ≤ v ∧ u + v = h + 1 ∧
        1 ≤ countGe (ctx.n.drop x) u ∧ 1 ≤ countGe (ctx.m.drop (ctx.d - x)) v ∧
        layerW F h ≤ countGe (ctx.n.drop x) u + countGe (ctx.m.drop (ctx.d - x)) v - 1) := by
    intro h hh3
    subst hF_def
    exact shiftFam_layerW_h_cases ctx.hn ctx.hm ctx.hS ctx.hx₀S ctx.ha_eq ctx.hb_eq
      ctx.hb_val ctx.hb2 ctx.hcb2 hh3
  by_cases hLFp : ∑ h ∈ Finset.Icc 1 4, layerW F h ≤ 4 * ctx.Δ + 1 + ∑ h ∈ Finset.Icc 1 4, layerW F' h
  · have hgoal_lfp : (∑ h ∈ Finset.Icc 1 4, layerW F h) + 1 ≤
        4 * ctx.Δ + 2 + ∑ h ∈ Finset.Icc 1 4, layerW F' h := by omega
    have hcl := close_by_LFp (D := 4) (need := 1) ctx.hn ctx.hm hS' (hF'_def ▸ hArr_F')
      hIH_le (hF'_def ▸ hF'_lt) he_tot4
      (by subst hF_def; subst hF'_def; exact hgoal_lfp)
    subst hF_def; exact hcl
  by_cases htop3 : ∃ α₀ β₀ : ℕ, α₀ + β₀ = 3 ∧ (α₀ = 1 ∨ β₀ = 1) ∧
      layerW F 3 ≤ ctx.Δ + layerW F' 3 ∧ layerW F 4 ≤ ctx.Δ + tauAB ctx.H α₀ β₀
  · obtain ⟨α₀, β₀, hsum0, hone, hW3_le, hW4_tau⟩ := htop3
    have hdp : (layerW F' 1 + layerW F' 2 + layerW F' 3) + tauAB ctx.H α₀ β₀ ≤
        ctx.H.edgeSet.ncard + 1 := by
      subst hF'_def
      have hraw := degree_peel_sum_topTau_zero_alpha1 (D := 4) (M := 3) le_rfl hsum0 hone
        ctx.hn ctx.hm hS' hArr_F' hIH_le hF'_lt
        (fun _ => 0) (fun _ => 0)
        (fun h hh => by exfalso; have := Finset.mem_Icc.mp hh; omega)
      have hemp : Finset.Icc (3 + 2) 4 = ∅ := by
        ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hemp, Finset.sum_empty, add_zero, if_pos rfl, d4_sum_Icc_1_3] at hraw
      exact hraw
    rw [d4_sum_Icc_1_4]
    omega
  have hW4_gt : ctx.Δ + 1 ≤ layerW F 4 := by
    by_contra hle4; push Not at hle4
    have hW4_le : layerW F 4 ≤ ctx.Δ := by omega
    have h3_in_T : ctx.Δ + layerW F' 3 < layerW F 3 := by
      by_contra hle3; push Not at hle3
      apply hLFp
      rw [d4_sum_Icc_1_4, d4_sum_Icc_1_4]
      omega
    have hc2_lt_W3 : countGe ctx.a_top 2 < layerW F 3 := by
      by_contra hle_c2; push Not at hle_c2
      apply hnot_pure_core
      refine ⟨fun h hh => ?_, hF_def ▸ hle_c2⟩
      have heq : h = 4 := by omega
      subst heq; exact hF_def ▸ hW4_le
    have hcases3 := hd4_cases 3 le_rfl
    rcases hcases3 with h3A | ⟨x₃, hx₃S, hlt₃, hmem₃, hcb3_pos, hW3_ub⟩ |
        ⟨_, _, u, v, _, _, hu2, hv3, huv, _, _, _⟩
    ·
      have h3m1 : (3 : ℕ) - 1 = 2 := rfl
      rw [h3m1] at h3A
      have hW3_ub : layerW F 3 ≤ countGe ctx.a_top 3 + ctx.b_top.length - 1 := by
        rcases le_max_iff.mp h3A with h | h <;> omega
      have hc1b : countGe ctx.b_top 1 = ctx.b_top.length := ns_countGe_one_eq_length ctx.hb_val
      have htr := single_K_trapped_bounds (K_star := ctx.K_star) (X := ctx.X)
        (A := countGe ctx.a_top 3) (B := ctx.b_top.length) (by omega) (by omega)
        (by rw [hΔ_card]; omega)
        (fun y hyA hya hyb => by
          have hd := sub3_layerW_drop_of_achievable ctx.hn ctx.hm ctx.hS ctx.hmem
            (K_star := ctx.K_star) (X := ctx.X) (h := 3) (u := 3) (v := 1) (y := y)
            (by decide) (by decide) le_rfl (by decide) hyA hya (by rw [hc1b]; exact hyb)
          rw [hΔ_card, ← hS'_def, ← hF'_def, hc1b] at hd; omega)
      rw [← hw_eq, ← hr_eq] at htr
      apply hnot_D1b
      refine ⟨∅, countGe ctx.a_top 3 + ctx.b_top.length - 1 - countGe ctx.a_top 2,
        Finset.empty_subset _, ?_, ?_, by simp, by simp, ?_, Or.inr ⟨htr.2.1, ?_, ?_⟩, ?_⟩
      · dsimp only [Sub2Ctx.t_m2_nat]; omega
      · dsimp only [Sub2Ctx.t_m2_nat]; omega
      · intro h hh; have := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hh).1; rw [hD4] at this
        have heq : h = 4 := by omega
        subst heq; exact hF_def ▸ hW4_le
      · omega
      · have htd : ctx.t_m2_nat = ctx.b_top.length - 2 := rfl
        have hc2d : ctx.c2_ex_nat = countGe ctx.a_top 2 - (ctx.Δ + 1) := rfl
        omega
      · have hc2d : ctx.c2_ex_nat = countGe ctx.a_top 2 - (ctx.Δ + 1) := rfl
        have hW3_s : layerW (shiftFam ctx.n ctx.m ctx.d ctx.S 0) 3 ≤ countGe ctx.a_top 3 + ctx.b_top.length - 1 :=
          hF_def ▸ hW3_ub
        omega
    ·
      have hmem₃' : (ctx.n.drop x₃, ctx.m.drop (ctx.d - x₃)) ∈ shiftFam ctx.n ctx.m ctx.d ctx.S 0 :=
        hF_def ▸ hmem₃
      have ha3_val := (hF_val _ hmem₃).1
      have hc1a3 : countGe (ctx.n.drop x₃) 1 = (ctx.n.drop x₃).length := ns_countGe_one_eq_length ha3_val
      have htr := single_K_trapped_bounds (K_star := ctx.K_star) (X := ctx.X)
        (A := (ctx.n.drop x₃).length) (B := countGe (ctx.m.drop (ctx.d - x₃)) 3)
        (isValidSeq_length_pos ha3_val) hcb3_pos (by rw [hΔ_card]; omega)
        (fun y hyA hya hyb => by
          have hd := sub3_layerW_drop_of_achievable ctx.hn ctx.hm ctx.hS hmem₃'
            (K_star := ctx.K_star) (X := ctx.X) (h := 3) (u := 1) (v := 3) (y := y)
            (by decide) le_rfl (by decide) (by decide) hyA (by rw [hc1a3]; exact hya) hyb
          rw [hΔ_card, ← hS'_def, ← hF'_def, hc1a3] at hd; omega)
      rw [← hw_eq, ← hr_eq] at htr
      apply hnot_D2
      refine ⟨x₃, ∅, countGe (ctx.m.drop (ctx.d - x₃)) 3 -
          (ctx.r + (ctx.w - (ctx.n.drop x₃).length) + ctx.c2_ex_nat + 2),
        hx₃S, hlt₃, hmem₃', htr.2.1, Finset.empty_subset _, Or.inl rfl, by simp, ?_,
        Or.inr ⟨rfl, ?_, htr.2.2.2⟩, ?_⟩
      · intro h hh; have := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hh).1; rw [hD4] at this
        have heq : h = 4 := by omega
        subst heq; exact hF_def ▸ hW4_le
      · have hc2d : ctx.c2_ex_nat = countGe ctx.a_top 2 - (ctx.Δ + 1) := rfl
        omega
      · have hc2d : ctx.c2_ex_nat = countGe ctx.a_top 2 - (ctx.Δ + 1) := rfl
        have hW3_s : layerW (shiftFam ctx.n ctx.m ctx.d ctx.S 0) 3 ≤
            (ctx.n.drop x₃).length + countGe (ctx.m.drop (ctx.d - x₃)) 3 - 1 := hF_def ▸ hW3_ub
        omega
    · omega
  obtain ⟨S_rest, hS_rest_def⟩ : ∃ S_rest,
      S_rest = finsetAdd ctx.S (achievableSet ([] : List (Finset (Fin ctx.N))) ctx.X) := ⟨_, rfl⟩
  have hS_rest_le : ∀ z ∈ S_rest, z ≤ ctx.d + ctx.r := by
    rw [hS_rest_def]; intro z hz; rcases mem_finsetAdd_iff.mp hz with ⟨x, hx, y, hy, rfl⟩
    have := ctx.hS x hx
    have hy_le := achievableSet_le_delta (Ks := []) List.nodup_nil hy
    simp only [List.map_nil, List.sum_nil, zero_add] at hy_le
    omega
  have hz0_mem : ctx.x₀ + ctx.r ∈ S_rest := by
    rw [hS_rest_def]
    refine (mem_finsetAdd_iff ..).mpr ⟨ctx.x₀, ctx.hx₀S, ctx.r, ?_, rfl⟩
    rw [mem_achievableSet_iff]
    exact ⟨∅, Finset.empty_subset _, ctx.r, le_rfl, by simp [hr_eq]⟩
  obtain ⟨q2, hq2_def⟩ : ∃ q2, q2 = gap2Q ctx.w 0 2 := ⟨_, rfl⟩
  obtain ⟨q3, hq3_def⟩ : ∃ q3, q3 = gap2Q ctx.w 0 3 := ⟨_, rfl⟩
  have hq2_mul : 3 * q2 ≤ 2 * ctx.w + 1 := hq2_def ▸ gap2Q_mul_le ctx.w 0 2
  have hq3_mul : 4 * q3 ≤ 2 * ctx.w + 1 := hq3_def ▸ gap2Q_mul_le ctx.w 0 3
  have hq2_lt_w : q2 + 1 ≤ ctx.w := by omega
  have hq3_le_q2 : q3 ≤ q2 := by rw [hq2_def, hq3_def]; exact gap2Q_anti ctx.w 0 (by decide : 2 ≤ 3)
  have hx₀_le := ctx.hS ctx.x₀ ctx.hx₀S
  have ha_len_pos : 1 ≤ ctx.a_top.length := isValidSeq_length_pos ctx.ha_val
  have ha_len_n : ctx.a_top.length + ctx.x₀ = countGe ctx.n 1 := by
    have h1 : ctx.a_top.length = ctx.n.length - ctx.x₀ := by rw [ctx.ha_eq, List.length_drop]
    have h2 : countGe ctx.n 1 = ctx.n.length := ns_countGe_one_eq_length ctx.hn
    omega
  have hb_len_m : ctx.b_top.length + (ctx.d - ctx.x₀) = countGe ctx.m 1 := by
    have h1 : ctx.b_top.length = ctx.m.length - (ctx.d - ctx.x₀) := by rw [ctx.hb_eq, List.length_drop]
    have h2 : countGe ctx.m 1 = ctx.m.length := ns_countGe_one_eq_length ctx.hm
    omega
  have hc2_n : countGe ctx.a_top 2 + ctx.x₀ = countGe ctx.n 2 := by
    have h1 : countGe ctx.a_top 2 = countGe ctx.n 2 - ctx.x₀ := by
      rw [ctx.ha_eq]; exact ns_countGe_drop_antitone ctx.hn.2.2 ctx.x₀ 2
    omega
  have hc3_n : countGe ctx.a_top 3 = countGe ctx.n 3 - ctx.x₀ := by
    rw [ctx.ha_eq]; exact ns_countGe_drop_antitone ctx.hn.2.2 ctx.x₀ 3
  have hcb2_1 : countGe ctx.b_top 2 = 1 := ctx.hcb2
  have hcb2_m : 1 + (ctx.d - ctx.x₀) = countGe ctx.m 2 := by
    have h1 : countGe ctx.b_top 2 = countGe ctx.m 2 - (ctx.d - ctx.x₀) := by
      rw [ctx.hb_eq]; exact ns_countGe_drop_antitone ctx.hm.2.2 (ctx.d - ctx.x₀) 2
    omega
  obtain ⟨nt, hnt_def⟩ : ∃ nt, nt = exactRemQK ctx.n ctx.w 0 0 := ⟨_, rfl⟩
  obtain ⟨F_red, hFred_def⟩ : ∃ F_red, F_red = shiftFam nt ctx.m (ctx.d + ctx.r) S_rest 0 := ⟨_, rfl⟩
  have hnt1_ge : ctx.x₀ + ctx.r + (ctx.a_top.length - ctx.Δ) ≤ exactRemQKCount ctx.n ctx.w 0 0 1 := by
    have hd := exactRemQKCount_ge_drop ctx.n ctx.hn ctx.w 0 0 (v := 1)
    rw [ns_countGe_drop_antitone ctx.hn.2.2 ctx.w 1] at hd
    omega
  have hnt_pos : 1 ≤ exactRemQKCount ctx.n ctx.w 0 0 1 := by omega
  have hnt_val : IsValidSeq nt := hnt_def ▸ isValidSeq_exactRemQK ctx.n ctx.w 0 0 hnt_pos
  have hnt2_ge : ctx.x₀ + ctx.r + (countGe ctx.a_top 2 - ctx.r - q2) ≤ exactRemQKCount ctx.n ctx.w 0 0 2 := by
    have hhd : 2 ≤ ctx.n.headD 0 := d4_le_headD_of_countGe_pos ctx.hn (by omega : 1 ≤ countGe ctx.n 2)
    have hs := exactRemQKCount_ge_sub ctx.n ctx.w 0 0 (v := 2) (j := 2) le_rfl hhd
    simp only [Nat.not_le.mpr (by decide : 0 < 2), ↓reduceIte, Nat.sub_zero] at hs
    rw [← hq2_def, Nat.min_eq_right (by omega : q2 ≤ ctx.w)] at hs
    omega
  have hcg_nt1 : countGe nt 1 = exactRemQKCount ctx.n ctx.w 0 0 1 := by
    rw [hnt_def]; exact countGe_exactRemQK ctx.n ctx.w 0 0 le_rfl
  have hcg_nt2 : countGe nt 2 = exactRemQKCount ctx.n ctx.w 0 0 2 := by
    rw [hnt_def]; exact countGe_exactRemQK ctx.n ctx.w 0 0 (by decide)
  have hFred_W1 : layerW F 1 ≤ ctx.Δ + layerW F_red 1 := by
    have hge := layerW_shiftFam_ge_of_UV (k := 0) hnt_val ctx.hm hS_rest_le hz0_mem
      le_rfl le_rfl le_rfl rfl (by rw [hcg_nt1]; omega) (by omega)
    rw [← hFred_def, hcg_nt1] at hge
    omega
  have hFred_W2 : layerW F 2 ≤ ctx.Δ + layerW F_red 2 ∧
      (countGe ctx.a_top 2 - ctx.r - q2) + ctx.b_top.length - 1 ≤ layerW F_red 2 := by
    have hge21 := layerW_shiftFam_ge_of_UV (k := 0) hnt_val ctx.hm hS_rest_le hz0_mem
      (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) le_rfl rfl (by rw [hcg_nt2]; omega) (by omega)
    have hge12 := layerW_shiftFam_ge_of_UV (k := 0) hnt_val ctx.hm hS_rest_le hz0_mem
      (by decide : 1 ≤ 2) le_rfl (by decide : 1 ≤ 2) rfl (by rw [hcg_nt1]; omega) (by omega)
    rw [← hFred_def, hcg_nt2] at hge21
    rw [← hFred_def, hcg_nt1] at hge12
    rw [hW2_eq]
    exact ⟨max_le (by omega) (by omega), by omega⟩
  have hFred_W3_c2 : countGe ctx.a_top 2 - ctx.r - q2 ≤ layerW F_red 3 := by
    have hge := layerW_shiftFam_ge_of_UV (k := 0) hnt_val ctx.hm hS_rest_le hz0_mem
      (by decide : 1 ≤ 3) (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) rfl (by rw [hcg_nt2]; omega) (by omega)
    rw [← hFred_def, hcg_nt2] at hge
    omega
  have hcases4 := hd4_cases 4 (by decide)
  rcases hcases4 with h4A |
      ⟨x₄, hx₄S, _, hmem₄, hcb4_pos, hW4_ub⟩ |
      ⟨x₄, hx₄S, u₄, v₄, hlt₄, hmem₄, hu₄2, hv₄3, huv₄, hca₄_pos, hcb₄_pos, hW4_ub⟩
  ·
    have h4m1 : (4 : ℕ) - 1 = 3 := rfl
    have hca4_1 : countGe ctx.a_top 4 = 1 := hD4 ▸ ctx.hcaD1
    rw [h4m1, hca4_1] at h4A
    have hW4_c3 : layerW F 4 ≤ countGe ctx.a_top 3 := by
      rcases le_max_iff.mp h4A with h | h <;> omega
    have hc3_big : ctx.Δ + 1 ≤ countGe ctx.a_top 3 := by omega
    have hW4_notT : layerW F 4 ≤ ctx.Δ + layerW F' 4 := by
      have hd := sub3_layerW_drop_of_achievable ctx.hn ctx.hm ctx.hS ctx.hmem
        (K_star := ctx.K_star) (X := ctx.X) (h := 4) (u := 3) (v := 2) (y := ctx.Δ)
        (by decide) (by decide) (by decide) (by decide)
        (by rw [← hΔ_card]; exact sub3_delta_mem_achievable ctx.K_star ctx.X)
        (by omega) (by rw [ctx.hcb2, hΔ_card]; omega)
      rw [hΔ_card, ← hS'_def, ← hF'_def, ctx.hcb2, Nat.add_sub_cancel] at hd
      omega
    have h3_in_T : ctx.Δ + layerW F' 3 < layerW F 3 := by
      by_contra hle3; push Not at hle3
      apply hLFp; rw [d4_sum_Icc_1_4, d4_sum_Icc_1_4]; omega
    have hW3_2w : layerW F 3 ≤ 2 * ctx.w - 1 := by
      have hcases3 := hd4_cases 3 le_rfl
      rcases hcases3 with h3A | ⟨x₃, _, _, hmem₃, hcb3_pos, hW3_ub⟩ |
          ⟨_, _, u, v, _, _, hu2, hv3, huv, _, _, _⟩
      · exfalso
        have h3m1' : (3 : ℕ) - 1 = 2 := rfl
        rw [h3m1'] at h3A
        have h3A' : layerW F 3 ≤ countGe ctx.a_top 3 + ctx.b_top.length - 1 := by
          rcases le_max_iff.mp h3A with h | h <;> omega
        have hc1b : countGe ctx.b_top 1 = ctx.b_top.length := ns_countGe_one_eq_length ctx.hb_val
        have htr := single_K_trapped_bounds (K_star := ctx.K_star) (X := ctx.X)
          (A := countGe ctx.a_top 3) (B := ctx.b_top.length) (by omega) (by omega)
          (by rw [hΔ_card]; omega)
          (fun y hyA hya hyb => by
            have hd := sub3_layerW_drop_of_achievable ctx.hn ctx.hm ctx.hS ctx.hmem
              (K_star := ctx.K_star) (X := ctx.X) (h := 3) (u := 3) (v := 1) (y := y)
              (by decide) (by decide) le_rfl (by decide) hyA hya (by rw [hc1b]; exact hyb)
            rw [hΔ_card, ← hS'_def, ← hF'_def, hc1b] at hd; omega)
        rw [← hw_eq] at htr; omega
      · have hmem₃' : (ctx.n.drop x₃, ctx.m.drop (ctx.d - x₃)) ∈ shiftFam ctx.n ctx.m ctx.d ctx.S 0 :=
          hF_def ▸ hmem₃
        have ha3_val := (hF_val _ hmem₃).1
        have hc1a3 : countGe (ctx.n.drop x₃) 1 = (ctx.n.drop x₃).length := ns_countGe_one_eq_length ha3_val
        have htr := single_K_trapped_bounds (K_star := ctx.K_star) (X := ctx.X)
          (A := (ctx.n.drop x₃).length) (B := countGe (ctx.m.drop (ctx.d - x₃)) 3)
          (isValidSeq_length_pos ha3_val) hcb3_pos (by rw [hΔ_card]; omega)
          (fun y hyA hya hyb => by
            have hd := sub3_layerW_drop_of_achievable ctx.hn ctx.hm ctx.hS hmem₃'
              (K_star := ctx.K_star) (X := ctx.X) (h := 3) (u := 1) (v := 3) (y := y)
              (by decide) le_rfl (by decide) (by decide) hyA (by rw [hc1a3]; exact hya) hyb
            rw [hΔ_card, ← hS'_def, ← hF'_def, hc1a3] at hd; omega)
        rw [← hw_eq] at htr; omega
      · omega
    have hc3_n' : countGe ctx.a_top 3 + ctx.x₀ = countGe ctx.n 3 := by omega
    have hnt3_ge : ctx.x₀ + ctx.r + (countGe ctx.a_top 3 - ctx.r - q3) ≤ exactRemQKCount ctx.n ctx.w 0 0 3 := by
      have hhd : 3 ≤ ctx.n.headD 0 := d4_le_headD_of_countGe_pos ctx.hn (by omega : 1 ≤ countGe ctx.n 3)
      have hs := exactRemQKCount_ge_sub ctx.n ctx.w 0 0 (v := 3) (j := 3) le_rfl hhd
      simp only [Nat.not_le.mpr (by decide : 0 < 3), ↓reduceIte, Nat.sub_zero] at hs
      rw [← hq3_def, Nat.min_eq_right (by omega : q3 ≤ ctx.w)] at hs
      omega
    have hcg_nt3 : countGe nt 3 = exactRemQKCount ctx.n ctx.w 0 0 3 := by
      rw [hnt_def]; exact countGe_exactRemQK ctx.n ctx.w 0 0 (by decide)
    have hFred_W3 : (countGe ctx.a_top 3 - ctx.r - q3) + ctx.b_top.length - 1 ≤ layerW F_red 3 := by
      have hge := layerW_shiftFam_ge_of_UV (k := 0) hnt_val ctx.hm hS_rest_le hz0_mem
        (by decide : 1 ≤ 3) (by decide : 1 ≤ 3) le_rfl rfl (by rw [hcg_nt3]; omega) (by omega)
      rw [← hFred_def, hcg_nt3] at hge; omega
    have hFred_W4 : countGe ctx.a_top 3 - ctx.r - q3 ≤ layerW F_red 4 := by
      have hge := layerW_shiftFam_ge_of_UV (k := 0) hnt_val ctx.hm hS_rest_le hz0_mem
        (by decide : 1 ≤ 4) (by decide : 1 ≤ 3) (by decide : 1 ≤ 2) rfl (by rw [hcg_nt3]; omega) (by omega)
      rw [← hFred_def, hcg_nt3] at hge; omega
    have hgoal_red : (∑ h ∈ Finset.Icc 1 4, layerW F h) + 1 ≤
        4 * ctx.Δ + 2 + ∑ h ∈ Finset.Icc 1 4, layerW F_red h := by
      rw [d4_sum_Icc_1_4, d4_sum_Icc_1_4]; omega
    have hcl := close_by_remRed (D := 4) (L_bound := targetLFam F) (α := 1) (need := 1)
      ctx.hn ctx.hm ctx.hS ctx.hG hIH_le (Ks := [ctx.K_star]) (List.nodup_singleton _)
      hcomp_small (List.mem_singleton_self _) ctx.X he_tot_list
      (fun F_sub hFs hle hArr => hFsub_lt F_sub hFs (fun h hh => hF_def ▸ hle h hh) hArr)
      (by rw [hb0_4, ← hw_eq]; exact hnt_pos)
      (by
        subst hF_def; subst hFred_def; subst hnt_def; subst hS_rest_def
        simp only [List.erase_cons_head, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add, hb0_4, hΔ_card, ← hr_eq, ← hw_eq]
        exact hgoal_red)
    subst hF_def; exact hcl
  ·
    exact absurd (le_trans hW4_gt hW4_ub)
      (sub2_d4_no_u1_v4 ctx hD4 (hF_def ▸ hmem₄) hcb4_pos)
  ·
    have hu₄_eq : u₄ = 2 := by omega
    have hv₄_eq : v₄ = 3 := by omega
    subst hu₄_eq; subst hv₄_eq
    have hmem₄' : (ctx.n.drop x₄, ctx.m.drop (ctx.d - x₄)) ∈ shiftFam ctx.n ctx.m ctx.d ctx.S 0 :=
      hF_def ▸ hmem₄
    obtain ⟨a_4, ha4_def⟩ : ∃ a_4, a_4 = ctx.n.drop x₄ := ⟨_, rfl⟩
    obtain ⟨b_4, hb4_def⟩ : ∃ b_4, b_4 = ctx.m.drop (ctx.d - x₄) := ⟨_, rfl⟩
    have ha4_val : IsValidSeq a_4 := ha4_def ▸ (hF_val _ hmem₄).1
    have hb4_val : IsValidSeq b_4 := hb4_def ▸ (hF_val _ hmem₄).2
    have hArr4 : Arrows ctx.G (starForestL a_4) (starForestL b_4) :=
      ha4_def ▸ hb4_def ▸ ctx.hG _ hmem₄'
    obtain ⟨x2, hx2_def⟩ : ∃ x2, x2 = countGe a_4 2 := ⟨_, rfl⟩
    obtain ⟨b3, hb3_def⟩ : ∃ b3, b3 = countGe b_4 3 := ⟨_, rfl⟩
    rw [← ha4_def, ← hx2_def] at hca₄_pos hW4_ub
    rw [← hb4_def, ← hb3_def] at hcb₄_pos hW4_ub
    have hx4_le := ctx.hS x₄ hx₄S
    obtain ⟨hant1, hant2, hant3, hant4⟩ := shiftFam_gt_x0_antitone ctx.hn ctx.hm
      hx₀_le hx4_le hlt₄ ctx.ha_eq ctx.hb_eq ctx.hb_val ctx.hb2 ctx.hcb2
      (ha4_def ▸ isValidSeq_length_pos ha4_val)
    rw [← ha4_def] at hant3
    rw [← hb4_def] at hant1 hant2 hant4
    have hb3_le_diff : b3 ≤ x₄ - ctx.x₀ := hb3_def ▸ hant2 3 le_rfl
    have hx2_n : x2 + x₄ = countGe ctx.n 2 := by
      have h1 : x2 = countGe ctx.n 2 - x₄ := by
        rw [hx2_def, ha4_def]; exact ns_countGe_drop_antitone ctx.hn.2.2 x₄ 2
      omega
    have hx2_add_diff : x2 + (x₄ - ctx.x₀) = countGe ctx.a_top 2 := by omega
    obtain ⟨α₀, β₀, hsum0, hone, hW4_le_tau⟩ :=
      sub2_d4_case4C_W4_tau ctx hb0_4 hsmall hKcard hHdeg4 F S' F' hS'_def hF'_def hF'_val hArr_F'
        q2 q3 hq2_def hq3_def hq3_mul hW4_gt hmem₄' a_4 b_4 ha4_def hb4_def ha4_val hb4_val hArr4
        x2 b3 hx2_def hb3_def hca₄_pos hcb₄_pos hW4_ub
    have h3_in_T : ctx.Δ + layerW F' 3 < layerW F 3 := by
      by_contra hle3; push Not at hle3
      exact htop3 ⟨α₀, β₀, hsum0, hone, hle3, hW4_le_tau⟩
    have hc2_lt_W3 : countGe ctx.a_top 2 < layerW F 3 := by omega
    have h3_cases :
        (ctx.r + 2 ≤ countGe ctx.a_top 3 ∧ countGe ctx.a_top 3 ≤ ctx.w ∧
          ctx.r + 2 ≤ ctx.b_top.length ∧ ctx.b_top.length ≤ ctx.w ∧
          layerW F 3 ≤ countGe ctx.a_top 3 + ctx.b_top.length - 1) ∨
        (∃ x₃ ∈ ctx.S, ctx.x₀ < x₃ ∧ (ctx.n.drop x₃, ctx.m.drop (ctx.d - x₃)) ∈ F ∧
          ctx.r + 2 ≤ (ctx.n.drop x₃).length ∧ (ctx.n.drop x₃).length ≤ ctx.w ∧
          ctx.r + 2 ≤ countGe (ctx.m.drop (ctx.d - x₃)) 3 ∧ countGe (ctx.m.drop (ctx.d - x₃)) 3 ≤ ctx.w ∧
          layerW F 3 ≤ (ctx.n.drop x₃).length + countGe (ctx.m.drop (ctx.d - x₃)) 3 - 1) := by
      have hcases3 := hd4_cases 3 le_rfl
      rcases hcases3 with h3A | ⟨x₃, hx₃S, hlt₃, hmem₃, hcb3_pos, hW3_ub⟩ |
          ⟨_, _, u, v, _, _, hu2, hv3, huv, _, _, _⟩
      · left
        have h3m1' : (3 : ℕ) - 1 = 2 := rfl
        rw [h3m1'] at h3A
        have hW3_ub : layerW F 3 ≤ countGe ctx.a_top 3 + ctx.b_top.length - 1 := by
          rcases le_max_iff.mp h3A with h | h <;> omega
        have hc1b : countGe ctx.b_top 1 = ctx.b_top.length := ns_countGe_one_eq_length ctx.hb_val
        have htr := single_K_trapped_bounds (K_star := ctx.K_star) (X := ctx.X)
          (A := countGe ctx.a_top 3) (B := ctx.b_top.length) (by omega) (by omega)
          (by rw [hΔ_card]; omega)
          (fun y hyA hya hyb => by
            have hd := sub3_layerW_drop_of_achievable ctx.hn ctx.hm ctx.hS ctx.hmem
              (K_star := ctx.K_star) (X := ctx.X) (h := 3) (u := 3) (v := 1) (y := y)
              (by decide) (by decide) le_rfl (by decide) hyA hya (by rw [hc1b]; exact hyb)
            rw [hΔ_card, ← hS'_def, ← hF'_def, hc1b] at hd; omega)
        rw [← hw_eq, ← hr_eq] at htr
        exact ⟨by omega, htr.2.1, by omega, htr.2.2.2, hW3_ub⟩
      · right
        have hmem₃' : (ctx.n.drop x₃, ctx.m.drop (ctx.d - x₃)) ∈ shiftFam ctx.n ctx.m ctx.d ctx.S 0 :=
          hF_def ▸ hmem₃
        have ha3_val := (hF_val _ hmem₃).1
        have hc1a3 : countGe (ctx.n.drop x₃) 1 = (ctx.n.drop x₃).length := ns_countGe_one_eq_length ha3_val
        have htr := single_K_trapped_bounds (K_star := ctx.K_star) (X := ctx.X)
          (A := (ctx.n.drop x₃).length) (B := countGe (ctx.m.drop (ctx.d - x₃)) 3)
          (isValidSeq_length_pos ha3_val) hcb3_pos (by rw [hΔ_card]; omega)
          (fun y hyA hya hyb => by
            have hd := sub3_layerW_drop_of_achievable ctx.hn ctx.hm ctx.hS hmem₃'
              (K_star := ctx.K_star) (X := ctx.X) (h := 3) (u := 1) (v := 3) (y := y)
              (by decide) le_rfl (by decide) (by decide) hyA (by rw [hc1a3]; exact hya) hyb
            rw [hΔ_card, ← hS'_def, ← hF'_def, hc1a3] at hd; omega)
        rw [← hw_eq, ← hr_eq] at htr
        exact ⟨x₃, hx₃S, hlt₃, hmem₃, by omega, htr.2.1, by omega, htr.2.2.2, hW3_ub⟩
      · omega
    have hW3_2w : layerW F 3 ≤ 2 * ctx.w - 1 := by
      rcases h3_cases with ⟨_, hc3w, _, htw, hub⟩ | ⟨_, _, _, _, _, haw, _, hbw, hub⟩ <;> omega
    by_cases hb3_gt : ctx.r + q3 < b3
    · exact sub2_d4_close_4C_blue ctx hb0_4 hcomp_small F hF_def hIH_le he_tot_list hFsub_lt
        S_rest hS_rest_def hS_rest_le q2 q3 hq2_def hq3_def hq2_mul hq3_mul
        hW1_eq hW2_eq hW3_2w hW4_gt hx₄S hx4_le a_4 b_4 ha4_def hb4_def ha4_val hb4_val
        x2 b3 hb3_def hca₄_pos hW4_ub hant1 hant3 hant4 hx2_n hx2_add_diff hb3_gt
    · exact sub2_d4_close_4C_red ctx hb0_4 hKcard hsmall hHdeg4 he_tot4 F hF_def S' hS'_def hS'
        F' hF'_def hArr_F' hF'_lt h1_notT h2_notT' hIH_le hFsub_lt S_rest hS_rest_def hS_rest_le hz0_mem
        q2 q3 hq3_def hq2_mul hq3_mul hx₀_le hb_len_m hc3_n nt hnt_def hnt_pos hnt_val F_red hFred_def
        hFred_W1 hFred_W2 hFred_W3_c2 hW2_eq h3_in_T hW4_gt hsum0 hone hW4_le_tau hx4_le hmem₄'
        a_4 b_4 ha4_def hb4_def ha4_val hb4_val hArr4 x2 b3 hx2_def hb3_def hcb₄_pos hW4_ub
        hant3 hb3_le_diff hx2_add_diff (by omega) h3_cases
end Erdos561
end Mod290
section Mod291
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private lemma sub3a_setup
    {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d x₀ x_star : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hx₀S : x₀ ∈ S) (hx_S : x_star ∈ S)
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (hmem_x : (n.drop x_star, m.drop (d - x_star)) ∈ shiftFam n m d S 0)
    (ha_eq : a_top = n.drop x₀) (hb_eq : b_top = m.drop (d - x₀))
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (hcaD1 : countGe a_top D = 1) (hcb2 : countGe b_top 2 = 1) (hbt_ge2 : 2 ≤ b_top.length)
    (hW2_max : layerW (shiftFam n m d S 0) 2 ≤ max (countGe a_top 2 + b_top.length - 1) a_top.length)
    {K_star X : Finset (Fin N)}
    (hArr_F' : ArrowsFam (deleteVertsEdges (delIntEdges G K_star) X)
      (shiftFam n m (d + (K_star.card / 2 + X.card)) (finsetAdd S (achievableSet [K_star] X)) 0))
    {U : Finset (Fin N)}
    (hax_le : (n.drop x_star).length ≤ K_star.card / 2)
    (hx_max' : ∀ y ∈ S, x₀ < y → (n.drop y, m.drop (d - y)) ∈ shiftFam n m d S 0 →
      (n.drop y).length ≤ K_star.card / 2 → y ≤ x_star)
    (hcbx2 : countGe (m.drop (d - x_star)) 2 = (a_top.length - (n.drop x_star).length) + 1)
    (hChitT : ∃ h ∈ Finset.Icc 3 D,
      max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1)) < layerW (shiftFam n m d S 0) h ∧
      (K_star.card / 2 + X.card) +
        layerW (shiftFam n m (d + (K_star.card / 2 + X.card)) (finsetAdd S (achievableSet [K_star] X)) 0) h <
        layerW (shiftFam n m d S 0) h)
    (hW2_gt : K_star.card / 2 + X.card + U.card +
      tauK (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U) 1 <
      layerW (shiftFam n m d S 0) 2) :
    let F := shiftFam n m d S 0
    let w := K_star.card / 2; let r := X.card; let Δ := w + r
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U
    (a_top.length ≤ Δ + U.card + tauK H_2 1) ∧
    (layerW F 2 ≤ countGe a_top 2 + b_top.length - 1) ∧
    (r < countGe a_top 2 ∧ countGe a_top 2 ≤ w ∧ r < b_top.length ∧ b_top.length ≤ w) ∧
    (Δ < a_top.length) := by
  intro F w r Δ H_2
  set H := deleteVertsEdges (delIntEdges G K_star) X
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet [K_star] X)) 0
  have hF_val : IsValidFam F := isValidFam_shiftFam hn hm d S 0
  have ha_val := (hF_val _ hmem).1; have hb_val := (hF_val _ hmem).2
  have hF'_val : IsValidFam F' := isValidFam_shiftFam hn hm (d + Δ) (finsetAdd S (achievableSet [K_star] X)) 0
  change layerW F 2 ≤ max (countGe a_top 2 + b_top.length - 1) a_top.length at hW2_max
  change Δ + U.card + tauK H_2 1 < layerW F 2 at hW2_gt
  have hW2_F' : layerW F' 2 ≤ U.card + tauK H_2 1 := by
    have h1 := layerW_two_le_tauK1 hF'_val hArr_F'
    have h2 := tauK_one_le_add_deleteVertsEdges H U
    change layerW F' 2 ≤ tauK H 1 at h1; change tauK H 1 ≤ U.card + tauK H_2 1 at h2; omega
  have ha_len_le : a_top.length ≤ Δ + U.card + tauK H_2 1 := by
    by_cases hle : a_top.length ≤ Δ
    · omega
    · push Not at hle
      have hc1 : countGe a_top 1 = a_top.length := ns_countGe_one_eq_length ha_val
      have hdrop := sub3_layerW_drop_of_achievable hn hm hS hmem (h := 2) (u := 1) (v := 2)
        (by omega) le_rfl (by omega) (by omega) (sub3_delta_mem_achievable K_star X)
        (by rw [hc1]; exact hle) (by omega)
      rw [hc1, hcb2] at hdrop; change a_top.length + 1 - 1 ≤ Δ + layerW F' 2 at hdrop; omega
  have hW2_c2t : layerW F 2 ≤ countGe a_top 2 + b_top.length - 1 := by omega
  have hc2_pos : 1 ≤ countGe a_top 2 := by
    have := ns_countGe_antitone a_top (show 2 ≤ D by omega); omega
  have hc2t_tr : r < countGe a_top 2 ∧ countGe a_top 2 ≤ w ∧ r < b_top.length ∧ b_top.length ≤ w := by
    have htr := single_K_trapped_bounds (K_star := K_star) (X := X)
      hc2_pos (show 1 ≤ b_top.length by omega)
      (show w + r < countGe a_top 2 + b_top.length - 1 by omega)
      (fun y hyA hya hyb => by
        have hc1b : countGe b_top 1 = b_top.length := ns_countGe_one_eq_length hb_val
        have hdrop := sub3_layerW_drop_of_achievable hn hm hS hmem (h := 2) (u := 2) (v := 1)
          (by omega) (by omega) le_rfl (by omega) hyA hya (by rw [hc1b]; exact hyb)
        rw [hc1b] at hdrop; change countGe a_top 2 + b_top.length - 1 ≤ Δ + layerW F' 2 at hdrop; omega)
    exact ⟨htr.1, htr.2.1, htr.2.2.1, htr.2.2.2⟩
  have hWh_cases := sub3_Wh_cases (D := D) hn hm hS hx₀S hx_S hmem hmem_x ha_eq hb_eq hb2 hcb2 hax_le hx_max'
  have hsp_pos : Δ < a_top.length := by
    rcases hChitT with ⟨h₀, hh₀I, hh₀C, hh₀T⟩
    change max (countGe a_top h₀ + b_top.length - 1) (countGe a_top (h₀ - 1)) < layerW F h₀ at hh₀C
    change Δ + layerW F' h₀ < layerW F h₀ at hh₀T
    rcases hWh_cases h₀ hh₀I with h1 | h2 | h3
    · change layerW F h₀ ≤ countGe a_top 2 at h1; omega
    · change layerW F h₀ ≤ countGe a_top h₀ + b_top.length - 1 at h2; omega
    · change layerW F h₀ ≤ (n.drop x_star).length + countGe (m.drop (d - x_star)) h₀ - 1 at h3
      have hcb_le : countGe (m.drop (d - x_star)) h₀ ≤ countGe (m.drop (d - x_star)) 2 :=
        ns_countGe_antitone _ (by have := (Finset.mem_Icc.mp hh₀I).1; omega)
      omega
  exact ⟨ha_len_le, hW2_c2t, hc2t_tr, hsp_pos⟩
private lemma sub3a_dispatch_case1A
    {w r sp t c2 c3 g U e nu tau1 nu_out b2 bdef Dm2 slack cb3 eb3 EC EA UA Sca W3 : ℕ}
    {C_T T_A : Finset ℕ}
    (hD2 : 2 ≤ Dm2) (hsp : 1 ≤ sp) (hEC : 1 ≤ EC)
    (hg : g + 1 ≤ w) (hsp_le : sp ≤ U + tau1)
    (hc2_lo : r + 1 ≤ c2) (hc2_hi : c2 ≤ w) (ht_lo : r + 1 ≤ t) (ht_hi : t ≤ w)
    (hUt : U + tau1 + 2 + r ≤ t)
    (hc3_le : c3 ≤ c2) (hc3_pos : 1 ≤ c3) (htau_nu : tau1 ≤ nu) (hnt : nu + tau1 ≤ e) (he_ub : e ≤ nu + 2 * tau1)
    (hnu_out_le : nu_out ≤ nu) (hnu_bd : nu ≤ nu_out + b2) (he_lo_out : nu_out + b2 ≤ e) (he_ub_out : e ≤ b2 + nu_out + 2 * tau1)
    (hb2_bdef : b2 ≤ bdef) (hbdef_Dm2 : bdef ≤ Dm2) (hslack : Dm2 ≤ 2 * slack + bdef)
    (hnuG : nu_out + 2 ≤ r + sp + t) (hcase1A : w ≤ g + 1 + r + U + nu)
    (heb3_def : eb3 = cb3 - r - U)
    (hdisj : Disjoint C_T T_A)
    (hHC : sp + t + tau1 + EC + (if 3 ∈ C_T then g + 1 else 0) ≤ U + e + 1)
    (hHC_nu : sp + t + EC + (if 3 ∈ C_T then g + 1 else 0) ≤ U + nu + 2)
    (hreg4 :
      (w - g - 1 ≥ r + U ∧ w - g - 1 ≤ r + U + nu_out ∧
        (3 ∈ C_T → 2 * sp + 2 * t + 2 * EC + 2 * g + 2 * r ≤ 3 + b2 + 2 * nu_out) ∧
        (3 ∉ C_T → 2 * sp + 2 * t + 2 * cb3 + 2 * EC + r ≤ 5 + 2 * U + b2 + 2 * nu_out)) ∨
      (w - g - 1 > r + U + nu_out ∧
        (3 ∈ C_T → 2 * sp + 2 * t + 3 * r + 3 * g + 2 * EC + U ≤ w + nu_out + b2) ∧
        (3 ∉ C_T → 2 * sp + 2 * t + 2 * r + g + 2 * cb3 + 2 * EC ≤ w + U + nu_out + b2 + 2)) ∨
      (w - g - 1 ≥ r ∧ w - g - 1 < r + U ∧
        (3 ∈ C_T → 2 * sp + 2 * t + 2 * EC + 2 * w ≤ 3 + 2 * U + b2 + 2 * nu_out) ∧
        (3 ∉ C_T →
          2 * sp + 2 * t + 2 * eb3 + 2 * EC + r ≤ 3 + 2 * U + b2 + 2 * nu_out ∧
          2 * sp + 2 * t + 2 * cb3 + 2 * w + 2 * EC ≤ 5 + 2 * g + r + 4 * U + b2 + 2 * nu_out)) ∨
      (w - g - 1 < r ∧
        (3 ∈ C_T → 2 * sp + 2 * t + 2 * EC + 2 * w ≤ 3 + 2 * U + b2 + 2 * nu_out) ∧
        (3 ∉ C_T → 2 * sp + 2 * t + 2 * eb3 + 2 * EC + (w - g - 1) ≤ 3 + 2 * U + b2 + 2 * nu_out)))
    (hatop_1A : (c2 + Sca + sp + 2 * t ≤ w + r + 2 * U + e + 2 ∧ nu + t ≤ r + U + e + 1 ∧ c3 + Sca ≤ 2 * w + 1) ∨
      (c2 + Sca + sp + t ≤ r + 2 * U + e + 1 ∧ tau1 + t ≤ r + U + e + 1 ∧ 2 * c2 + Sca ≤ 2 * w + 1))
    (hTA_bounds : (T_A = ∅ → EA = 0 ∧ UA = 0 ∧ c3 + Dm2 ≤ Sca + 1) ∧
      (T_A.Nonempty → 1 ≤ EA ∧
        (3 ∈ T_A → EA + UA + Dm2 + w + r ≤ t + Sca ∧ U ≤ UA ∧ w + r + U + 2 ≤ c3 + t) ∧
        (3 ∉ T_A → EA + UA + Dm2 + c3 + w + r ≤ t + Sca + 1)))
    (hW3 : W3 ≤ c2 ∨ W3 + 1 ≤ c3 + t ∨ W3 + g + 1 ≤ w + cb3) :
    (3 ∈ C_T ∨ 3 ∈ T_A → sp + 2 * t + c2 + EC + EA ≤ w + r + 2 * U + e + slack + 2) ∧
    (3 ∉ C_T → 3 ∉ T_A → sp + 2 * t + c2 + W3 + EC + EA ≤ 2 * w + 2 * r + 3 * U + e + slack + 2) := by
  have hwg : g + 1 + (w - g - 1) = w := by rw [Nat.sub_sub]; exact Nat.add_sub_of_le hg
  have hcb_eb : cb3 ≤ r + U + eb3 := by clear * - heb3_def; omega
  have heb_cb : eb3 ≤ cb3 := by clear * - heb3_def; omega
  have hreg_not_fn : 3 ∉ C_T →
      (r + U + g + 1 ≤ w ∧ w ≤ g + 1 + r + U + nu_out ∧ 2 * sp + 2 * t + 2 * cb3 + 2 * EC + r ≤ 5 + 2 * U + b2 + 2 * nu_out) ∨
      (r + U + nu_out + g + 2 ≤ w ∧ 2 * sp + 2 * t + 2 * r + g + 2 * cb3 + 2 * EC ≤ w + U + nu_out + b2 + 2) ∨
      (r + g + 1 ≤ w ∧ w ≤ g + r + U ∧ 2 * sp + 2 * t + 2 * eb3 + 2 * EC + r ≤ 3 + 2 * U + b2 + 2 * nu_out ∧
        2 * sp + 2 * t + 2 * cb3 + 2 * w + 2 * EC ≤ 5 + 2 * g + r + 4 * U + b2 + 2 * nu_out) ∨
      (w ≤ g + r ∧ 2 * sp + 2 * t + 2 * eb3 + 2 * EC + (w - g - 1) ≤ 3 + 2 * U + b2 + 2 * nu_out) := fun h3C => by
    rcases hreg4 with ⟨h1, h2, _, h4⟩ | ⟨h1, _, h3⟩ | ⟨h1, h2, _, h4⟩ | ⟨h1, _, h3⟩
    · exact Or.inl ⟨by linarith only [hwg, h1], by linarith only [hwg, h2], h4 h3C⟩
    · exact Or.inr (Or.inl ⟨by linarith only [hwg, h1], h3 h3C⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by linarith only [hwg, h1], by linarith only [hwg, h2], (h4 h3C).1, (h4 h3C).2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by linarith only [hwg, h1], h3 h3C⟩))
  constructor
  · intro h3in
    rcases h3in with h3C | h3A
    · rw [if_pos h3C] at hHC hHC_nu
      have hTA_disj : (EA = 0 ∧ UA = 0 ∧ c3 + Dm2 ≤ Sca + 1) ∨ (1 ≤ EA ∧ EA + UA + Dm2 + c3 + w + r ≤ t + Sca + 1) := by
        by_cases hTAe : T_A = ∅
        · exact Or.inl (hTA_bounds.1 hTAe)
        · have hp := hTA_bounds.2 (Finset.nonempty_iff_ne_empty.mpr hTAe)
          exact Or.inr ⟨hp.1, hp.2.2 (Finset.disjoint_left.mp hdisj h3C)⟩
      have hreg_in : (r + U + g + 1 ≤ w ∧ w ≤ g + 1 + r + U + nu_out ∧ 2 * sp + 2 * t + 2 * EC + 2 * g + 2 * r ≤ 3 + b2 + 2 * nu_out) ∨
          (r + U + nu_out + g + 2 ≤ w ∧ 2 * sp + 2 * t + 3 * r + 3 * g + 2 * EC + U ≤ w + nu_out + b2) ∨
          (r + g + 1 ≤ w ∧ w ≤ g + r + U ∧ 2 * sp + 2 * t + 2 * EC + 2 * w ≤ 3 + 2 * U + b2 + 2 * nu_out) ∨
          (w ≤ g + r ∧ 2 * sp + 2 * t + 2 * EC + 2 * w ≤ 3 + 2 * U + b2 + 2 * nu_out) := by
        rcases hreg4 with ⟨h1, h2, h3, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, h3, _⟩ | ⟨h1, h2, _⟩
        · exact Or.inl ⟨by linarith only [hwg, h1], by linarith only [hwg, h2], h3 h3C⟩
        · exact Or.inr (Or.inl ⟨by linarith only [hwg, h1], h2 h3C⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨by linarith only [hwg, h1], by linarith only [hwg, h2], h3 h3C⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨by linarith only [hwg, h1], h2 h3C⟩))
      exact sub3a_case1A_arith_inCT hD2 hsp hEC hg hsp_le hc2_lo hc2_hi ht_lo ht_hi hUt hc3_le hc3_pos
        htau_nu hnt he_ub hnu_out_le hnu_bd he_lo_out he_ub_out hb2_bdef hbdef_Dm2 hslack hnuG hcase1A
        (by linarith only [hHC]) (by linarith only [hHC_nu]) hatop_1A hTA_disj hreg_in
    · have h3C : 3 ∉ C_T := Finset.disjoint_right.mp hdisj h3A
      rw [if_neg h3C, add_zero] at hHC hHC_nu
      have hp := hTA_bounds.2 ⟨3, h3A⟩; have h3p := hp.2.1 h3A
      exact sub3a_case1A_arith_notCT_inTA hD2 hsp hEC hg hsp_le hc2_lo hc2_hi ht_lo ht_hi hUt hc3_le hc3_pos
        htau_nu hnt he_ub hnu_out_le hnu_bd he_lo_out he_ub_out hb2_bdef hbdef_Dm2 hslack hnuG hcase1A
        hHC hHC_nu hcb_eb heb_cb hatop_1A hp.1 h3p.1 h3p.2.1 h3p.2.2 (hreg_not_fn h3C)
  · intro h3C h3A
    rw [if_neg h3C, add_zero] at hHC hHC_nu
    have hreg_not := hreg_not_fn h3C
    rcases hatop_1A with ⟨hA1, hA2, hA3⟩ | ⟨hA1, hA2, hA3⟩
    · by_cases hTAe : T_A = ∅
      · rcases hTA_bounds.1 hTAe with ⟨hEA0, _, hT1⟩; rw [hEA0, add_zero]
        exact sub3a_case1A_arith_notCT_notTA_full_empty hD2 hsp hEC hg hsp_le hc2_lo hc2_hi ht_lo ht_hi hUt
          hc3_le hc3_pos htau_nu hnt he_ub hnu_out_le hnu_bd he_lo_out he_ub_out hb2_bdef hbdef_Dm2 hslack hnuG
          hcase1A hHC hHC_nu hcb_eb heb_cb hA1 hA2 hA3 hT1 hW3 hreg_not
      · have hp := hTA_bounds.2 (Finset.nonempty_iff_ne_empty.mpr hTAe)
        exact sub3a_case1A_arith_notCT_notTA_full_ne hD2 hsp hEC hg hsp_le hc2_lo hc2_hi ht_lo ht_hi hUt
          hc3_le hc3_pos htau_nu hnt he_ub hnu_out_le hnu_bd he_lo_out he_ub_out hb2_bdef hbdef_Dm2 hslack hnuG
          hcase1A hHC hHC_nu hcb_eb heb_cb hA1 hA2 hA3 hp.1 (hp.2.2 h3A) hW3 hreg_not
    · by_cases hTAe : T_A = ∅
      · rcases hTA_bounds.1 hTAe with ⟨hEA0, _, hT1⟩; rw [hEA0, add_zero]
        exact sub3a_case1A_arith_notCT_notTA_match_empty hD2 hsp hEC hg hsp_le hc2_lo hc2_hi ht_lo ht_hi hUt
          hc3_le hc3_pos htau_nu hnt he_ub hnu_out_le hnu_bd he_lo_out he_ub_out hb2_bdef hbdef_Dm2 hslack hnuG
          hcase1A hHC hHC_nu hcb_eb heb_cb hA1 hA2 hA3 hT1 hW3 hreg_not
      · have hp := hTA_bounds.2 (Finset.nonempty_iff_ne_empty.mpr hTAe)
        exact sub3a_case1A_arith_notCT_notTA_match_ne hD2 hsp hEC hg hsp_le hc2_lo hc2_hi ht_lo ht_hi hUt
          hc3_le hc3_pos htau_nu hnt he_ub hnu_out_le hnu_bd he_lo_out he_ub_out hb2_bdef hbdef_Dm2 hslack hnuG
          hcase1A hHC hHC_nu hcb_eb heb_cb hA1 hA2 hA3 hp.1 (hp.2.2 h3A) hW3 hreg_not
theorem gap3_leaf2_sub3a
    {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d x₀ x_star : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hx₀S : x₀ ∈ S) (hx_S : x_star ∈ S)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (hmem_x : (n.drop x_star, m.drop (d - x_star)) ∈ shiftFam n m d S 0)
    (ha_eq : a_top = n.drop x₀) (hb_eq : b_top = m.drop (d - x₀))
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (hcaD1 : countGe a_top D = 1) (hcb2 : countGe b_top 2 = 1) (hbt_ge2 : 2 ≤ b_top.length)
    (hnu_ab : matchingNum G ≤ a_top.length + b_top.length - 2)
    (hW1_eq : layerW (shiftFam n m d S 0) 1 = a_top.length + b_top.length - 1)
    (hW2_max : layerW (shiftFam n m d S 0) 2 ≤ max (countGe a_top 2 + b_top.length - 1) a_top.length)
    {K_star X : Finset (Fin N)} (hK : OddDegDComp G D K_star)
    (hnuK : matchingNum (inducedOn G K_star) = K_star.card / 2)
    (hG_lb : D * (K_star.card / 2 + X.card) + (D - bdryDef G D K_star) / 2 +
      (deleteVertsEdges (delIntEdges G K_star) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    (hWtop : layerW (shiftFam n m d S 0) (D + 1) ≤ (D - bdryDef G D K_star) / 2)
    (hW1' : layerW (shiftFam n m d S 0) (D + 1) ≤ 1)
    (hArr_F' : ArrowsFam (deleteVertsEdges (delIntEdges G K_star) X)
      (shiftFam n m (d + (K_star.card / 2 + X.card)) (finsetAdd S (achievableSet [K_star] X)) 0))
    {Us : ℕ → Finset (Fin N)}
    (hUs_deg_3D : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1)
    (hUs_e : 2 * (Us 3).card + (∑ h ∈ Finset.Icc 3 (D - 1), (Us h).card) +
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)).edgeSet.ncard ≤
      (deleteVertsEdges (delIntEdges G K_star) X).edgeSet.ncard)
    (hax_le : (n.drop x_star).length ≤ K_star.card / 2)
    (hx_max' : ∀ y ∈ S, x₀ < y → (n.drop y, m.drop (d - y)) ∈ shiftFam n m d S 0 →
      (n.drop y).length ≤ K_star.card / 2 → y ≤ x_star)
    (hbx_len : (n.drop x_star).length + (m.drop (d - x_star)).length = a_top.length + b_top.length)
    (hcbx2 : countGe (m.drop (d - x_star)) 2 = (a_top.length - (n.drop x_star).length) + 1)
    (hbx_leD : ∀ i : Fin (m.drop (d - x_star)).length, (m.drop (d - x_star))[i] ≤ D)
    (hChitT : ∃ h ∈ Finset.Icc 3 D,
      max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1)) < layerW (shiftFam n m d S 0) h ∧
      (K_star.card / 2 + X.card) +
        layerW (shiftFam n m (d + (K_star.card / 2 + X.card)) (finsetAdd S (achievableSet [K_star] X)) 0) h <
        layerW (shiftFam n m d S 0) h)
    (hW2_gt : K_star.card / 2 + X.card + (Us 3).card +
      tauK (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)) 1 <
      layerW (shiftFam n m d S 0) 2) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set w := K_star.card / 2; set r := X.card; set Δ := w + r
  set H := deleteVertsEdges (delIntEdges G K_star) X
  set U := Us 3; set H_2 := deleteVertsEdges H U; set H_out := deleteVertsEdges H_2 K_star
  set a_x := n.drop x_star; set b_x := m.drop (d - x_star)
  have hΔ : Δ = w + r := rfl
  have hF_val : IsValidFam F := isValidFam_shiftFam hn hm d S 0
  have ha_val := (hF_val _ hmem).1; have hb_val := (hF_val _ hmem).2
  have hax_val := (hF_val _ hmem_x).1; have hbx_val := (hF_val _ hmem_x).2
  have hH2_deg2 : ∀ v : Fin N, H_2.degree v ≤ 2 := fun v => by
    have h := hUs_deg_3D 3 (Finset.mem_Icc.mpr ⟨le_rfl, by linarith only [hD]⟩) v
    rw [if_pos (Nat.le_sub_of_add_le hD)] at h; exact h
  obtain ⟨ha_len_le, hW2_c2t, hc2t_tr, hsp_pos⟩ :=
    sub3a_setup hD hn hm hS hx₀S hx_S hmem hmem_x ha_eq hb_eq hb2 hcaD1 hcb2 hbt_ge2 hW2_max
      hArr_F' hax_le hx_max' hcbx2 hChitT hW2_gt
  change a_top.length ≤ Δ + U.card + tauK H_2 1 at ha_len_le
  change layerW F 2 ≤ countGe a_top 2 + b_top.length - 1 at hW2_c2t
  change r < countGe a_top 2 ∧ countGe a_top 2 ≤ w ∧ r < b_top.length ∧ b_top.length ≤ w at hc2t_tr
  change Δ < a_top.length at hsp_pos
  have hWh_cases := sub3_Wh_cases (D := D) hn hm hS hx₀S hx_S hmem hmem_x ha_eq hb_eq hb2 hcb2 hax_le hx_max'
  change Δ + U.card + tauK H_2 1 < layerW F 2 at hW2_gt
  change layerW F 1 = a_top.length + b_top.length - 1 at hW1_eq
  change layerW F (D + 1) ≤ (D - bdryDef G D K_star) / 2 at hWtop
  change layerW F (D + 1) ≤ 1 at hW1'
  let Us' : ℕ → ℕ := fun h => if h ≤ D - 1 then (Us h).card else 0
  let C_T := (Finset.Icc 3 D).filter (fun h => Δ + Us' h < layerW F h ∧ layerW F h ≤ a_x.length + countGe b_x h - 1)
  let T_A := (Finset.Icc 3 D \ C_T).filter (fun h => Δ + Us' h < layerW F h)
  have hCT_sub : C_T ⊆ Finset.Icc 3 D := Finset.filter_subset ..
  have hTA_sub : T_A ⊆ Finset.Icc 3 D := Subset.trans (Finset.filter_subset ..) Finset.sdiff_subset
  have hCT_TA_disj : Disjoint C_T T_A :=
    Finset.disjoint_left.mpr (fun h hh1 hh2 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hh2).1).2 hh1)
  have hCT_gt : ∀ h ∈ C_T, w + r + (if h ≤ D - 1 then (Us h).card else 0) < a_x.length + countGe b_x h - 1 := fun h hh => by
    rcases (Finset.mem_filter.mp hh).2 with ⟨h1, h2⟩; dsimp only [Us', Δ] at h1; exact lt_of_lt_of_le h1 h2
  have hTA_ub : ∀ h ∈ T_A, layerW F h ≤ countGe a_top h + b_top.length - 1 := fun h hh => by
    rcases Finset.mem_filter.mp hh with ⟨hsd, hgt⟩
    rcases Finset.mem_sdiff.mp hsd with ⟨hhI, hnotCT⟩
    have hnot_ax : a_x.length + countGe b_x h - 1 < layerW F h := by
      by_contra hle; push Not at hle; exact hnotCT (Finset.mem_filter.mpr ⟨hhI, hgt, hle⟩)
    rcases hWh_cases h hhI with h1 | h2 | h3
    · change layerW F h ≤ countGe a_top 2 at h1; linarith only [h1, hgt, hΔ, hc2t_tr.2.1]
    · exact h2
    · change layerW F h ≤ a_x.length + countGe b_x h - 1 at h3; linarith only [h3, hnot_ax]
  set sp := a_top.length - Δ; set t := b_top.length; set c2 := countGe a_top 2; set c3 := countGe a_top 3
  set g := w - a_x.length; set U_c := U.card; set e := H_2.edgeSet.ncard; set nu := matchingNum H_2
  set tau1 := tauK H_2 1; set nu_out := matchingNum H_out; set b2 := bdryEdgeCount H_2 K_star
  set bdef := bdryDef G D K_star; set Dm2 := D - 2; set slack := (D - bdef) / 2 - layerW F (D + 1)
  set cb3 := countGe b_x 3; set eb3 := cb3 - r - U_c
  set EC := ∑ h ∈ C_T, (a_x.length + countGe b_x h - 1 - Δ - Us' h)
  set EA := ∑ h ∈ T_A, (layerW F h - Δ - Us' h)
  set UA := ∑ h ∈ T_A, Us' h
  set Sca := ∑ h ∈ Finset.Icc 3 D, countGe a_top h
  have hax_pos : 1 ≤ a_x.length := isValidSeq_length_pos hax_val
  have hsp_add : sp + w + r = a_top.length := by
    have : sp + Δ = a_top.length := Nat.sub_add_cancel (le_of_lt hsp_pos); linarith only [this, hΔ]
  have hW2_add : layerW F 2 + 1 ≤ c2 + t := by
    have h1 : (c2 + t - 1) + 1 = c2 + t := Nat.sub_add_cancel (by linarith only [hc2t_tr.1])
    linarith only [hW2_c2t, h1]
  have hUt : U_c + tau1 + 2 + r ≤ t := by linarith only [hW2_gt, hW2_add, hΔ, hc2t_tr.2.1]
  have hU_le_t' : U.card ≤ b_top.length - X.card - 1 := by
    have ht_sub : (t - r - 1) + r + 1 = t := by clear * - hc2t_tr; omega
    linarith only [hUt, ht_sub]
  obtain ⟨⟨htau_nu, hnt, he_ub⟩, ⟨hnu_out_le, hnu_bd, he_lo_out, he_ub_out⟩,
    ⟨hb2_bdef, hbdef_Dm2, hslack, hnuG⟩, hatop_B⟩ :=
    sub3_graph_bounds hD ha_val hb_val haD hbt_ge2 (hG _ hmem) hnu_ab hK hnuK hH2_deg2 hWtop hW1'
      hsp_pos hc2t_tr.2.2.1 hU_le_t'
  change tau1 ≤ nu at htau_nu; change nu + tau1 ≤ e at hnt; change e ≤ nu + 2 * tau1 at he_ub
  change nu_out ≤ nu at hnu_out_le; change nu ≤ nu_out + b2 at hnu_bd
  change nu_out + b2 ≤ e at he_lo_out; change e ≤ b2 + nu_out + 2 * tau1 at he_ub_out
  change b2 ≤ bdef at hb2_bdef; change bdef ≤ Dm2 at hbdef_Dm2
  change Dm2 ≤ 2 * slack + bdef at hslack; change nu_out + 2 ≤ r + sp + t at hnuG
  change (c2 + Sca + sp + 2 * t ≤ w + r + 2 * U_c + e + 2 ∧
          c2 + Sca + 2 * sp + 4 * t ≤ 2 * r + 4 * U_c + 2 * e + 5 ∧
          2 * t ≤ 2 * r + 2 * U_c + e + 2 ∧ nu + t ≤ r + U_c + e + 1 ∧ c3 + Sca ≤ 2 * w + 1) ∨
         (c2 + Sca + sp + t ≤ r + 2 * U_c + e + 1 ∧
          tau1 + t ≤ r + U_c + e + 1 ∧ 2 * c2 + Sca ≤ 2 * w + 1) at hatop_B
  have hca_ge1 : ∀ h ∈ Finset.Icc 3 D, 1 ≤ countGe a_top h := fun h hh =>
    le_trans (le_of_eq hcaD1.symm) (ns_countGe_antitone a_top (Finset.mem_Icc.mp hh).2)
  have hc3_le : c3 ≤ c2 := ns_countGe_antitone a_top (by decide)
  have hc3_pos : 1 ≤ c3 := hca_ge1 3 (Finset.mem_Icc.mpr ⟨le_rfl, by linarith only [hD]⟩)
  have hcb3_ub : cb3 ≤ sp + r + g + 1 := by
    have h1 : cb3 ≤ countGe b_x 2 := ns_countGe_antitone b_x (by decide)
    change countGe b_x 2 = (a_top.length - a_x.length) + 1 at hcbx2
    have h3 : g + a_x.length = w := Nat.sub_add_cancel hax_le
    have h5 : (a_top.length - a_x.length) + a_x.length = a_top.length := Nat.sub_add_cancel (by linarith only [hsp_add, h3])
    linarith only [h1, hcbx2, hsp_add, h3, h5]
  have hTA_bounds := sub3_TA_sum_bounds hD hc2t_tr.2.2.2 hTA_sub hca_ge1
    (fun h hh => (Finset.mem_filter.mp hh).2) hTA_ub
  have h3D_bounds := sub3_sum_3D_bounds (Δ := Δ) hD hCT_sub hTA_sub hCT_TA_disj
    (fun h hh => (Finset.mem_filter.mp hh).2.2)
    (fun h hh hC hA => by by_contra hgt; push Not at hgt; exact hA (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hh, hC⟩, hgt⟩))
  have hLF_eq : targetLFam F = layerW F 1 + layerW F 2 + (∑ h ∈ Finset.Icc 3 D, layerW F h) + layerW F (D + 1) := by
    rw [targetLFam_eq_sum_layerW_D hF_val hell,
        show Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) by clear * - hD; ext x; simp; omega, Finset.sum_insert (by simp),
        show Finset.Icc 1 D = insert 1 (insert 2 (Finset.Icc 3 D)) by clear * - hD; ext x; simp; omega,
        Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; ring
  have hsum_Us_eq : ∑ h ∈ Finset.Icc 3 D, Us' h = ∑ h ∈ Finset.Icc 3 (D - 1), (Us h).card := by
    have hsp : Finset.Icc 3 D = insert D (Finset.Icc 3 (D - 1)) := by clear * - hD; ext x; simp; omega
    have hD_not_mem : D ∉ Finset.Icc 3 (D - 1) := by
      simp only [Finset.mem_Icc, not_and, not_le]; intro _; exact Nat.sub_lt (by linarith only [hD]) Nat.zero_lt_one
    have hUsD : Us' D = 0 := if_neg (by intro hle; exact Nat.not_lt.mpr hle (Nat.sub_lt (by linarith only [hD]) Nat.zero_lt_one))
    rw [hsp, Finset.sum_insert hD_not_mem, hUsD, zero_add]
    exact Finset.sum_congr rfl (fun h hh => if_pos (Finset.mem_Icc.mp hh).2)
  have hUs3_eq : Us' 3 = U_c := if_pos (Nat.le_sub_of_add_le hD)
  have hD_mul : D * Δ = 2 * Δ + Dm2 * Δ := by
    calc D * Δ = (2 + Dm2) * Δ := by rw [Nat.add_sub_of_le (by linarith only [hD])]
      _ = 2 * Δ + Dm2 * Δ := Nat.add_mul ..
  have hD_mul3 : D * Δ = 3 * Δ + (D - 3) * Δ := by
    calc D * Δ = (3 + (D - 3)) * Δ := by rw [Nat.add_sub_of_le (by linarith only [hD])]
      _ = 3 * Δ + (D - 3) * Δ := Nat.add_mul ..
  have hG_lb' : D * Δ + (D - bdef) / 2 + (2 * U_c + (∑ h ∈ Finset.Icc 3 D, Us' h) + e) ≤ G.edgeSet.ncard := by
    rw [hsum_Us_eq]; linarith only [hG_lb, hUs_e]
  have hW1_add : layerW F 1 + 1 = w + r + sp + t := by
    have h2 : (a_top.length + t - 1) + 1 = a_top.length + t := Nat.sub_add_cancel (by linarith only [hbt_ge2])
    linarith only [hW1_eq, h2, hsp_add]
  have hslack_add : layerW F (D + 1) + slack = (D - bdef) / 2 := Nat.add_sub_of_le hWtop
  have hclose_std : sp + 2 * t + c2 + EC + EA ≤ w + r + 2 * U_c + e + slack + 2 → targetLFam F ≤ G.edgeSet.ncard := fun hcore => by
    have h4 := h3D_bounds.1; change _ ≤ Dm2 * Δ + _ + EC + EA at h4
    linarith only [hLF_eq, hG_lb', hD_mul, hW1_add, hW2_add, hslack_add, h4, hcore, hΔ]
  have hclose_W3 : 3 ∉ C_T → 3 ∉ T_A →
      sp + 2 * t + c2 + layerW F 3 + EC + EA ≤ 2 * w + 2 * r + 3 * U_c + e + slack + 2 →
      targetLFam F ≤ G.edgeSet.ncard := fun h3nC h3nA hcore => by
    have h4 := h3D_bounds.2 h3nC h3nA; rw [hUs3_eq] at h4; change _ + U_c ≤ (D - 3) * Δ + _ + _ + EC + EA at h4
    linarith only [hLF_eq, hG_lb', hD_mul3, hW1_add, hW2_add, hslack_add, h4, hcore, hΔ]
  have hTA_bounds' : (T_A = ∅ → EA = 0 ∧ UA = 0 ∧ c3 + Dm2 ≤ Sca + 1) ∧
      (T_A.Nonempty → 1 ≤ EA ∧
        (3 ∈ T_A → EA + UA + Dm2 + w + r ≤ t + Sca ∧ U_c ≤ UA ∧ w + r + U_c + 2 ≤ c3 + t) ∧
        (3 ∉ T_A → EA + UA + Dm2 + c3 + w + r ≤ t + Sca + 1)) := by
    rw [← hUs3_eq]; exact hTA_bounds
  by_cases hCT_empty : C_T = ∅
  · apply hclose_std
    have hEC0 : EC = 0 := by simp [EC, hCT_empty]
    have hEA_le : EA ≤ Sca := by
      by_cases hTAe : T_A = ∅
      · have h1 := (hTA_bounds'.1 hTAe).1; linarith only [h1]
      · have hp := hTA_bounds'.2 (Finset.nonempty_iff_ne_empty.mpr hTAe)
        by_cases h3A : 3 ∈ T_A
        · have h1 := (hp.2.1 h3A).1; linarith only [h1, hc2t_tr.2.2.2]
        · have h1 := hp.2.2 h3A; linarith only [h1, hc2t_tr.2.2.2, hc3_pos]
    rcases hatop_B with ⟨h1, _, _, _, _⟩ | ⟨h1, _, _⟩
    · linarith only [h1, hEC0, hEA_le]
    · linarith only [h1, hc2t_tr.2.2.2, hEC0, hEA_le]
  have hCT_ne : C_T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hCT_empty
  have hEC_pos : 1 ≤ EC := by
    obtain ⟨h0, hh0⟩ := hCT_ne
    have h1 := Finset.single_le_sum (f := fun h => a_x.length + countGe b_x h - 1 - Δ - Us' h) (fun _ _ => Nat.zero_le _) hh0
    have hgt := hCT_gt h0 hh0; change Δ + Us' h0 < a_x.length + countGe b_x h0 - 1 at hgt
    have hpos : 1 ≤ a_x.length + countGe b_x h0 - 1 - Δ - Us' h0 := by rw [Nat.sub_sub]; exact Nat.sub_pos_of_lt hgt
    change _ ≤ EC at h1; exact le_trans hpos h1
  have hD2 : 2 ≤ Dm2 := Nat.le_sub_of_add_le hD
  have hsp1 : 1 ≤ sp := Nat.sub_pos_of_lt hsp_pos
  have hg1 : g + 1 ≤ w := by have : g + a_x.length = w := Nat.sub_add_cancel hax_le; linarith only [this, hax_pos]
  have hsp_le : sp ≤ U_c + tau1 := Nat.sub_le_iff_le_add'.mpr (by linarith only [ha_len_le, hΔ])
  have hW3 : layerW F 3 ≤ c2 ∨ layerW F 3 + 1 ≤ c3 + t ∨ layerW F 3 + g + 1 ≤ w + cb3 := by
    rcases hWh_cases 3 (Finset.mem_Icc.mpr ⟨le_rfl, by linarith only [hD]⟩) with h1 | h2 | h3
    · exact Or.inl h1
    · right; left; have h2' : c3 + t - 1 + 1 = c3 + t := Nat.sub_add_cancel (by linarith only [hc3_pos]); linarith only [h2, h2']
    · right; right; change layerW F 3 ≤ a_x.length + cb3 - 1 at h3
      have h1 : g + a_x.length = w := Nat.sub_add_cancel hax_le
      have h2' : a_x.length + cb3 - 1 + 1 = a_x.length + cb3 := Nat.sub_add_cancel (by linarith only [hax_pos])
      linarith only [h3, h1, h2']
  by_cases hcase1A : a_x.length - 1 ≤ r + U_c + nu
  · obtain ⟨hHC, hHC_nu, hreg4⟩ := leaf2_case1A_Hout_bounds hD hK hUs_deg_3D hax_val hbx_val
      hbx_leD (hG _ hmem_x) hax_le hbx_len hsp_pos hcase1A hCT_sub hCT_ne hCT_gt
    have hatop_1A : (c2 + Sca + sp + 2 * t ≤ w + r + 2 * U_c + e + 2 ∧ nu + t ≤ r + U_c + e + 1 ∧ c3 + Sca ≤ 2 * w + 1) ∨
        (c2 + Sca + sp + t ≤ r + 2 * U_c + e + 1 ∧ tau1 + t ≤ r + U_c + e + 1 ∧ 2 * c2 + Sca ≤ 2 * w + 1) := by
      rcases hatop_B with ⟨h1, _, _, h4, h5⟩ | ⟨h1, h2, h3⟩; exact Or.inl ⟨h1, h4, h5⟩; exact Or.inr ⟨h1, h2, h3⟩
    have hcase1A' : w ≤ g + 1 + r + U_c + nu := by
      have h1 : g + a_x.length = w := Nat.sub_add_cancel hax_le
      have h2' : a_x.length - 1 + 1 = a_x.length := Nat.sub_add_cancel hax_pos
      linarith only [h1, h2', hcase1A]
    have hdisp := sub3a_dispatch_case1A hD2 hsp1 hEC_pos hg1 hsp_le hc2t_tr.1 hc2t_tr.2.1
      hc2t_tr.2.2.1 hc2t_tr.2.2.2 hUt hc3_le hc3_pos htau_nu hnt he_ub hnu_out_le hnu_bd he_lo_out he_ub_out
      hb2_bdef hbdef_Dm2 hslack hnuG hcase1A' rfl hCT_TA_disj hHC hHC_nu hreg4 hatop_1A hTA_bounds' hW3
    by_cases h3C : 3 ∈ C_T
    · exact hclose_std (hdisp.1 (Or.inl h3C))
    · by_cases h3A : 3 ∈ T_A
      · exact hclose_std (hdisp.1 (Or.inr h3A))
      · exact hclose_W3 h3C h3A (hdisp.2 h3C h3A)
  · push Not at hcase1A
    have hcaseB' : r + g + U_c + nu + 2 ≤ w := by
      have h1 : g + a_x.length = w := Nat.sub_add_cancel hax_le
      have h2' : a_x.length - 1 + 1 = a_x.length := Nat.sub_add_cancel hax_pos
      linarith only [h1, h2', hcase1A]
    have hB := leaf2_caseB_star_exp_bound hD hK hUs_deg_3D hax_val hbx_val hbx_leD (hG _ hmem_x)
      hax_le hbx_len hcbx2 hsp_pos hcase1A hCT_sub hCT_ne hCT_gt
    change (3 ∈ C_T → 2 * g + 3 * sp + 3 * r + 2 * t + 2 * EC ≤ w + 1 + nu) ∧
           (3 ∉ C_T → 2 * g + 3 * sp + 3 * r + 2 * t + cb3 + 2 * EC ≤ w + 1 + U_c + nu) at hB
    by_cases h3C : 3 ∈ C_T
    · apply hclose_std
      have hTA_disj : (EA = 0 ∧ UA = 0 ∧ c3 + Dm2 ≤ Sca + 1) ∨ (1 ≤ EA ∧ EA + UA + Dm2 + c3 + w + r ≤ t + Sca + 1) := by
        by_cases hTAe : T_A = ∅
        · exact Or.inl (hTA_bounds'.1 hTAe)
        · have hp := hTA_bounds'.2 (Finset.nonempty_iff_ne_empty.mpr hTAe)
          exact Or.inr ⟨hp.1, hp.2.2 (Finset.disjoint_left.mp hCT_TA_disj h3C)⟩
      have hres := sub3a_caseB_arith (W3 := w + r + U_c) hD2 hsp1 hEC_pos hg1 hsp_le
        hc2t_tr.1 hc2t_tr.2.1 hc2t_tr.2.2.1 hc2t_tr.2.2.2 hUt hc3_le hc3_pos hcb3_ub
        htau_nu hnt he_ub hnu_out_le hnu_bd he_lo_out he_ub_out hb2_bdef hbdef_Dm2 hslack
        hnuG hcaseB' hatop_B (Or.inl ⟨hB.1 h3C, le_rfl, hTA_disj⟩)
      linarith only [hres]
    · by_cases h3A : 3 ∈ T_A
      · apply hclose_std
        have hp := hTA_bounds'.2 ⟨3, h3A⟩; have h3p := hp.2.1 h3A
        have hres := sub3a_caseB_arith (W3 := w + r + U_c) hD2 hsp1 hEC_pos hg1 hsp_le
          hc2t_tr.1 hc2t_tr.2.1 hc2t_tr.2.2.1 hc2t_tr.2.2.2 hUt hc3_le hc3_pos hcb3_ub
          htau_nu hnt he_ub hnu_out_le hnu_bd he_lo_out he_ub_out hb2_bdef hbdef_Dm2 hslack
          hnuG hcaseB' hatop_B (Or.inr (Or.inl ⟨hB.2 h3C, le_rfl, hp.1, h3p.1, h3p.2.1, h3p.2.2⟩))
        linarith only [hres]
      · apply hclose_W3 h3C h3A
        have hTA_disj : (EA = 0 ∧ UA = 0 ∧ c3 + Dm2 ≤ Sca + 1) ∨ (1 ≤ EA ∧ EA + UA + Dm2 + c3 + w + r ≤ t + Sca + 1) := by
          by_cases hTAe : T_A = ∅
          · exact Or.inl (hTA_bounds'.1 hTAe)
          · have hp := hTA_bounds'.2 (Finset.nonempty_iff_ne_empty.mpr hTAe)
            exact Or.inr ⟨hp.1, hp.2.2 h3A⟩
        exact sub3a_caseB_arith hD2 hsp1 hEC_pos hg1 hsp_le
          hc2t_tr.1 hc2t_tr.2.1 hc2t_tr.2.2.1 hc2t_tr.2.2.2 hUt hc3_le hc3_pos hcb3_ub
          htau_nu hnt he_ub hnu_out_le hnu_bd he_lo_out he_ub_out hb2_bdef hbdef_Dm2 hslack
          hnuG hcaseB' hatop_B (Or.inr (Or.inr ⟨hB.2 h3C, hW3, hTA_disj⟩))
end Erdos561
end Mod291
