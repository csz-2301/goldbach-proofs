import Mathlib.Order.Lattice.Nat
import Conjectures.Erdos.P561.M19
import Conjectures.Erdos.P561.M23
import Conjectures.Erdos.P561.M24
import Conjectures.Erdos.P561.M25
/- Adapted from github.com/rleshner/erdos-561 (1abd4cd12c3782d22916dbf41f4dfaf26c8f4cbc), MIT License, Copyright (c) 2026 Robert Leshner. -/
section Mod137
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
noncomputable def eBZi {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {G' : SimpleGraph (Fin ctx.N)} (cB : (starForestL w.b).Copy G')
    (Z_B : Finset (Fin ctx.N)) (i : Fin w.b.length) : Finset (Sym2 (Fin ctx.N)) :=
  if cB ⟨i, 0⟩ ∈ w.K_star ∧ cB ⟨i, 0⟩ ∈ Z_B then
    ((Finset.univ.filter (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩ ∉ w.K_star ∧ cB ⟨i, l.succ⟩ ∉ Z_B)).image
      (fun l => s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩)))
  else ∅
private lemma fitBdry_blue_star_bound {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (Z Z_R Z_B : Finset (Fin ctx.N)) (S_e S_b E_bdry : Finset (Sym2 (Fin ctx.N)))
    (hH₀_deg : ∀ v : Fin ctx.N, (deleteVertsEdges ctx.H Z).degree v ≤ 1)
    (hZB_eq : Z_B = Z \ Z_R)
    (hE_bdry_eq : E_bdry = (deleteVertsEdges ctx.H Z).edgeFinset.filter (fun e => ∃ x ∈ w.K_star, x ∈ e))
    (hSb_sub_Se : S_b ⊆ S_e) (hSb_sub : S_b ⊆ E_bdry)
    (cB : (starForestL w.b).Copy (ctx.G \ redGraph_fbm ctx.G w.Ks₁ ctx.H Z_R S_e))
    (J_rem J_K J_ZB : Finset (Fin w.b.length))
    (hJK_def : J_K = J_rem.filter (fun i => cB ⟨i, 0⟩ ∈ w.K_star ∨
      (cB ⟨i, 0⟩ ∉ Z_B ∧ ∃ l : Fin w.b[i], cB ⟨i, l.succ⟩ ∈ w.K_star)))
    (hJZB_def : J_ZB = (J_rem \ J_K).filter (fun i => ∃ l : Fin (w.b[i] + 1), cB ⟨i, l⟩ ∈ Z_B))
    (hedge_H : ∀ i ∈ J_rem, ∀ l : Fin w.b[i],
      ¬ (cB ⟨i, 0⟩ ∈ w.K_star ∧ cB ⟨i, l.succ⟩ ∈ w.K_star) →
      ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) ∧ cB ⟨i, 0⟩ ∉ Z_R ∧ cB ⟨i, l.succ⟩ ∉ Z_R ∧
        s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩) ∉ S_e) :
    2 * J_K.card + 2 * J_ZB.card + ∑ i ∈ J_K, (w.b[i] - 1) ≤
      w.K_star.card + (E_bdry.card - S_b.card) + (∑ i ∈ J_K, (eBZi w cB Z_B i).card) + 2 * Z_B.card := by
  let E_bZ_i := eBZi w cB Z_B
  set H₀ := deleteVertsEdges ctx.H Z
  let V_K : Fin w.b.length → Finset (Fin ctx.N) := fun i =>
    ((Finset.univ : Finset (Fin (w.b[i] + 1))).image (fun l => cB ⟨i, l⟩)) ∩ w.K_star
  let E_b_i : Fin w.b.length → Finset (Sym2 (Fin ctx.N)) := fun i =>
    ((Finset.univ : Finset (Fin w.b[i])).image (fun l => s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩))) ∩ (E_bdry \ S_b)
  let V_ZB : Fin w.b.length → Finset (Fin ctx.N) := fun i =>
    ((Finset.univ : Finset (Fin (w.b[i] + 1))).image (fun l => cB ⟨i, l⟩)) ∩ Z_B
  have hJK_per : ∀ i ∈ J_K, w.b[i] + 1 ≤ (V_K i).card + (E_b_i i).card + (E_bZ_i i).card + 2 * (V_ZB i).card := by
    intro i hi
    rw [hJK_def] at hi
    have hi_rem := (Finset.mem_filter.mp hi).1
    have hcase := (Finset.mem_filter.mp hi).2
    have hleaf_inj : Function.Injective (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩) :=
      fun _ _ heq => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2)
    have hedge_inj : Function.Injective (fun l : Fin w.b[i] => s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩)) := by
      intro l₁ l₂ heq
      dsimp only at heq
      have hmem : cB ⟨i, l₁.succ⟩ ∈ s(cB ⟨i, 0⟩, cB ⟨i, l₂.succ⟩) := by
        rw [← heq]; exact Sym2.mem_mk_right ..
      rcases Sym2.mem_iff.mp hmem with h0 | h1
      · exact absurd (eq_of_heq (Sigma.ext_iff.mp (cB.injective h0)).2) (Fin.succ_ne_zero _)
      · exact Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective h1)).2)
    by_cases hcK : cB ⟨i, 0⟩ ∈ w.K_star
    · let L_K := Finset.univ.filter (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩ ∈ w.K_star)
      let L_ZB := Finset.univ.filter (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩ ∉ w.K_star ∧ cB ⟨i, l.succ⟩ ∈ Z_B)
      let L_b := Finset.univ.filter (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩ ∉ w.K_star ∧ cB ⟨i, l.succ⟩ ∉ Z_B)
      have hLcov : w.b[i] ≤ L_K.card + L_ZB.card + L_b.card := by
        have hsub : (Finset.univ : Finset (Fin w.b[i])) ⊆ L_K ∪ L_ZB ∪ L_b := by
          intro l _; simp only [Finset.mem_union, Finset.mem_filter, L_K, L_ZB, L_b]; tauto
        calc w.b[i] = (Finset.univ : Finset (Fin w.b[i])).card := by simp
          _ ≤ (L_K ∪ L_ZB ∪ L_b).card := Finset.card_le_card hsub
          _ ≤ (L_K ∪ L_ZB).card + L_b.card := Finset.card_union_le ..
          _ ≤ L_K.card + L_ZB.card + L_b.card := Nat.add_le_add_right (Finset.card_union_le ..) _
      have hLK_le : L_K.card + 1 ≤ (V_K i).card := by
        have hsub : insert (cB ⟨i, 0⟩) (L_K.image (fun l => cB ⟨i, l.succ⟩)) ⊆ V_K i := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hcK⟩
          · rcases Finset.mem_image.mp hx' with ⟨l, hl, rfl⟩
            exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩,
              (Finset.mem_filter.mp hl).2⟩
        have hnotm : cB ⟨i, 0⟩ ∉ L_K.image (fun l => cB ⟨i, l.succ⟩) := by
          rintro hm; rcases Finset.mem_image.mp hm with ⟨l, _, heq⟩
          exact Fin.succ_ne_zero _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2)
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnotm, Finset.card_image_of_injective _ hleaf_inj] at hc; omega
      have hLZB_le : L_ZB.card ≤ (V_ZB i).card := by
        have hsub : L_ZB.image (fun l => cB ⟨i, l.succ⟩) ⊆ V_ZB i := fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨l, hl, rfl⟩
          exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩,
            (Finset.mem_filter.mp hl).2.2⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hleaf_inj] at hc; exact hc
      by_cases hcZB : cB ⟨i, 0⟩ ∈ Z_B
      · have hLb_eq : L_b.card = (E_bZ_i i).card := by
          dsimp only [E_bZ_i, eBZi]; rw [if_pos ⟨hcK, hcZB⟩]
          exact (Finset.card_image_of_injective _ hedge_inj).symm
        omega
      · have hLb_le : L_b.card ≤ (E_b_i i).card := by
          have hsub : L_b.image (fun l => s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩)) ⊆ E_b_i i := fun e he => by
            rcases Finset.mem_image.mp he with ⟨l, hl, rfl⟩
            have ⟨hnotK, hnotZBl⟩ := (Finset.mem_filter.mp hl).2
            obtain ⟨hH, h0nR, hlnR, hnSe⟩ := hedge_H i hi_rem l (fun h => hnotK h.2)
            have h0nZ : cB ⟨i, 0⟩ ∉ Z := fun h => hcZB (hZB_eq ▸ Finset.mem_sdiff.mpr ⟨h, h0nR⟩)
            have hlnZ : cB ⟨i, l.succ⟩ ∉ Z := fun h => hnotZBl (hZB_eq ▸ Finset.mem_sdiff.mpr ⟨h, hlnR⟩)
            have hH0 : H₀.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := ⟨hH, h0nZ, hlnZ⟩
            have hmemE : s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩) ∈ E_bdry := by
              rw [hE_bdry_eq]
              exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hH0, ⟨cB ⟨i, 0⟩, hcK, Sym2.mem_mk_left ..⟩⟩
            exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩,
              Finset.mem_sdiff.mpr ⟨hmemE, fun hm => hnSe (hSb_sub_Se hm)⟩⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ hedge_inj] at hc; exact hc
        omega
    · rcases hcase with hK | ⟨hc_notZB, l_K, hlK⟩
      · exact absurd hK hcK
      · have hVK_pos : 1 ≤ (V_K i).card := Finset.card_pos.mpr ⟨cB ⟨i, l_K.succ⟩,
          Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l_K.succ, Finset.mem_univ _, rfl⟩, hlK⟩⟩
        let L_ZB := Finset.univ.filter (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩ ∈ Z_B)
        let L_H0 := Finset.univ.filter (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩ ∉ Z_B)
        have hLcov : w.b[i] ≤ L_ZB.card + L_H0.card := by
          have hsub : (Finset.univ : Finset (Fin w.b[i])) ⊆ L_ZB ∪ L_H0 := by
            intro l _; simp only [Finset.mem_union, Finset.mem_filter, L_ZB, L_H0]; tauto
          calc w.b[i] = (Finset.univ : Finset (Fin w.b[i])).card := by simp
            _ ≤ (L_ZB ∪ L_H0).card := Finset.card_le_card hsub
            _ ≤ L_ZB.card + L_H0.card := Finset.card_union_le ..
        have hLZB_le : L_ZB.card ≤ (V_ZB i).card := by
          have hsub : L_ZB.image (fun l => cB ⟨i, l.succ⟩) ⊆ V_ZB i := fun x hx => by
            rcases Finset.mem_image.mp hx with ⟨l, hl, rfl⟩
            exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩,
              (Finset.mem_filter.mp hl).2⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ hleaf_inj] at hc; exact hc
        have hLH0_le1 : L_H0.card ≤ 1 := by
          have hsub : L_H0.image (fun l => cB ⟨i, l.succ⟩) ⊆ H₀.neighborFinset (cB ⟨i, 0⟩) := fun x hx => by
            rcases Finset.mem_image.mp hx with ⟨l, hl, rfl⟩
            obtain ⟨hH, h0nR, hlnR, _⟩ := hedge_H i hi_rem l (fun h => hcK h.1)
            have h0nZ : cB ⟨i, 0⟩ ∉ Z := fun h => hc_notZB (hZB_eq ▸ Finset.mem_sdiff.mpr ⟨h, h0nR⟩)
            have hlnZ : cB ⟨i, l.succ⟩ ∉ Z := fun h => (Finset.mem_filter.mp hl).2 (hZB_eq ▸ Finset.mem_sdiff.mpr ⟨h, hlnR⟩)
            exact (mem_neighborFinset ..).mpr ⟨hH, h0nZ, hlnZ⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ hleaf_inj, H₀.card_neighborFinset_eq_degree] at hc
          exact le_trans hc (hH₀_deg (cB ⟨i, 0⟩))
        by_cases hlK_ZB : cB ⟨i, l_K.succ⟩ ∈ Z_B
        · have hVZB_pos : 1 ≤ (V_ZB i).card := Finset.card_pos.mpr ⟨cB ⟨i, l_K.succ⟩,
            Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l_K.succ, Finset.mem_univ _, rfl⟩, hlK_ZB⟩⟩
          omega
        · have hEb_pos : 1 ≤ (E_b_i i).card := by
            refine Finset.card_pos.mpr ⟨s(cB ⟨i, 0⟩, cB ⟨i, l_K.succ⟩), Finset.mem_inter.mpr
              ⟨Finset.mem_image.mpr ⟨l_K, Finset.mem_univ _, rfl⟩, ?_⟩⟩
            obtain ⟨hH, h0nR, hlnR, hnSe⟩ := hedge_H i hi_rem l_K (fun h => hcK h.1)
            have h0nZ : cB ⟨i, 0⟩ ∉ Z := fun h => hc_notZB (hZB_eq ▸ Finset.mem_sdiff.mpr ⟨h, h0nR⟩)
            have hlnZ : cB ⟨i, l_K.succ⟩ ∉ Z := fun h => hlK_ZB (hZB_eq ▸ Finset.mem_sdiff.mpr ⟨h, hlnR⟩)
            have hH0 : H₀.Adj (cB ⟨i, 0⟩) (cB ⟨i, l_K.succ⟩) := ⟨hH, h0nZ, hlnZ⟩
            have hmemE : s(cB ⟨i, 0⟩, cB ⟨i, l_K.succ⟩) ∈ E_bdry := by
              rw [hE_bdry_eq]
              exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hH0, ⟨cB ⟨i, l_K.succ⟩, hlK, Sym2.mem_mk_right ..⟩⟩
            exact Finset.mem_sdiff.mpr ⟨hmemE, fun hm => hnSe (hSb_sub_Se hm)⟩
          omega
  have hsum_VK : ∑ i ∈ J_K, (V_K i).card ≤ w.K_star.card := by
    have hd : (J_K : Set (Fin w.b.length)).PairwiseDisjoint V_K := by
      intro i₁ _ i₂ _ hne; change Disjoint (V_K i₁) (V_K i₂)
      rw [Finset.disjoint_left]; intro x h1 h2
      rcases Finset.mem_image.mp (Finset.mem_inter.mp h1).1 with ⟨l₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_inter.mp h2).1 with ⟨l₂, _, heq⟩
      exact hne (congrArg Sigma.fst (cB.injective heq.symm))
    rw [← Finset.card_biUnion hd]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
  have hsum_Eb : ∑ i ∈ J_K, (E_b_i i).card ≤ E_bdry.card - S_b.card := by
    have hd : (J_K : Set (Fin w.b.length)).PairwiseDisjoint E_b_i := by
      intro i₁ _ i₂ _ hne; change Disjoint (E_b_i i₁) (E_b_i i₂)
      rw [Finset.disjoint_left]; intro e h1 h2
      rcases Finset.mem_image.mp (Finset.mem_inter.mp h1).1 with ⟨l₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_inter.mp h2).1 with ⟨l₂, _, heq⟩
      have hm : cB ⟨i₁, 0⟩ ∈ s(cB ⟨i₂, 0⟩, cB ⟨i₂, l₂.succ⟩) := by rw [heq]; exact Sym2.mem_mk_left ..
      rcases Sym2.mem_iff.mp hm with h | h <;> exact hne (congrArg Sigma.fst (cB.injective h))
    rw [← Finset.card_biUnion hd]
    have hle : (J_K.biUnion E_b_i).card ≤ (E_bdry \ S_b).card :=
      Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
    have hs := Finset.card_sdiff_add_card_eq_card hSb_sub
    omega
  have hd_K_ZB : Disjoint J_K J_ZB := by
    rw [hJZB_def]; exact Finset.disjoint_of_subset_right (Finset.filter_subset ..) Finset.disjoint_sdiff
  have hsum_VZB : J_ZB.card + ∑ i ∈ J_K, (V_ZB i).card ≤ Z_B.card := by
    have hd : ((J_K ∪ J_ZB : Finset (Fin w.b.length)) : Set (Fin w.b.length)).PairwiseDisjoint V_ZB := by
      intro i₁ _ i₂ _ hne; change Disjoint (V_ZB i₁) (V_ZB i₂)
      rw [Finset.disjoint_left]; intro x h1 h2
      rcases Finset.mem_image.mp (Finset.mem_inter.mp h1).1 with ⟨l₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_inter.mp h2).1 with ⟨l₂, _, heq⟩
      exact hne (congrArg Sigma.fst (cB.injective heq.symm))
    have h1 : J_ZB.card ≤ ∑ i ∈ J_ZB, (V_ZB i).card := by
      calc J_ZB.card = ∑ _ ∈ J_ZB, 1 := by simp
        _ ≤ ∑ i ∈ J_ZB, (V_ZB i).card := Finset.sum_le_sum (fun i hi => by
            rw [hJZB_def] at hi
            obtain ⟨l, hl⟩ := (Finset.mem_filter.mp hi).2
            exact Finset.card_pos.mpr ⟨cB ⟨i, l⟩, Finset.mem_inter.mpr
              ⟨Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩, hl⟩⟩)
    have h2 : ∑ i ∈ J_K ∪ J_ZB, (V_ZB i).card ≤ Z_B.card := by
      rw [← Finset.card_biUnion hd]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
    rw [Finset.sum_union hd_K_ZB] at h2; omega
  have h1 : ∑ i ∈ J_K, (w.b[i] + 1) = 2 * J_K.card + ∑ i ∈ J_K, (w.b[i] - 1) := by
    have : ∀ i ∈ J_K, w.b[i] + 1 = 2 + (w.b[i] - 1) := fun i _ => by
      have hpos : 1 ≤ w.b[i] := w.hb.2.1 _ (List.getElem_mem _); omega
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
  have h2 : ∑ i ∈ J_K, (w.b[i] + 1) ≤
      (∑ i ∈ J_K, (V_K i).card) + (∑ i ∈ J_K, (E_b_i i).card) +
      (∑ i ∈ J_K, (E_bZ_i i).card) + 2 * (∑ i ∈ J_K, (V_ZB i).card) := by
    calc ∑ i ∈ J_K, (w.b[i] + 1)
        ≤ ∑ i ∈ J_K, ((V_K i).card + (E_b_i i).card + (E_bZ_i i).card + 2 * (V_ZB i).card) :=
          Finset.sum_le_sum hJK_per
      _ = (∑ i ∈ J_K, (V_K i).card) + (∑ i ∈ J_K, (E_b_i i).card) +
          (∑ i ∈ J_K, (E_bZ_i i).card) + 2 * (∑ i ∈ J_K, (V_ZB i).card) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  dsimp only [E_bZ_i] at h2
  omega
private lemma fitBdry_bZ_bound {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (Z Z_K Z_RK Z_R Z_B : Finset (Fin ctx.N)) (S_e E_bdry : Finset (Sym2 (Fin ctx.N)))
    (hZ_ge2 : ∀ u ∈ Z, 2 ≤ ctx.H.degree u)
    (hZK_eq : Z_K = Z ∩ w.K_star) (hZRK_sub : Z_RK ⊆ Z_K)
    (hZRK_sub_ZR : Z_RK ⊆ Z_R) (hZB_eq : Z_B = Z \ Z_R)
    (hE_bdry_eq : E_bdry = (deleteVertsEdges ctx.H Z).edgeFinset.filter (fun e => ∃ x ∈ w.K_star, x ∈ e))
    (cB : (starForestL w.b).Copy (ctx.G \ redGraph_fbm ctx.G w.Ks₁ ctx.H Z_R S_e))
    (J_rem J_K : Finset (Fin w.b.length))
    (hJK_sub : J_K ⊆ J_rem)
    (hedge_H : ∀ i ∈ J_rem, ∀ l : Fin w.b[i],
      ¬ (cB ⟨i, 0⟩ ∈ w.K_star ∧ cB ⟨i, l.succ⟩ ∈ w.K_star) →
      ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) ∧ cB ⟨i, 0⟩ ∉ Z_R ∧ cB ⟨i, l.succ⟩ ∉ Z_R ∧
        s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩) ∉ S_e) :
    (∑ i ∈ J_K, (eBZi w cB Z_B i).card) + E_bdry.card + 2 * Z_RK.card ≤ w.b_star := by
  set H₀ := deleteVertsEdges ctx.H Z
  have hdeg_sum_le : ∑ x ∈ w.K_star, ctx.H.degree x ≤ w.b_star := by
    calc ∑ x ∈ w.K_star, ctx.H.degree x
        ≤ ∑ x ∈ w.K_star, (delIntEdgesList ctx.G ctx.Ks).degree x := Finset.sum_le_sum (fun x _ => by
          rw [← ctx.H.card_neighborFinset_eq_degree, ← (delIntEdgesList ctx.G ctx.Ks).card_neighborFinset_eq_degree]
          exact Finset.card_le_card (fun y hy => (mem_neighborFinset ..).mpr
            (deleteVertsEdges_le _ _ ((mem_neighborFinset ..).mp hy))))
      _ ≤ w.b_star := w.hbstar_deg
  have h1 : 2 * Z_RK.card ≤ ∑ x ∈ Z_RK, ctx.H.degree x := by
    calc 2 * Z_RK.card = ∑ _ ∈ Z_RK, 2 := by simp [mul_comm]
      _ ≤ ∑ x ∈ Z_RK, ctx.H.degree x :=
          Finset.sum_le_sum (fun x hx => hZ_ge2 x (Finset.mem_inter.mp (hZK_eq ▸ hZRK_sub hx)).1)
  have h2 : E_bdry.card ≤ ∑ x ∈ w.K_star \ Z, ctx.H.degree x := by
    have hsub : E_bdry ⊆ (w.K_star \ Z).biUnion (fun x =>
        (ctx.H.neighborFinset x).image (fun y => s(x, y))) := by
      intro e he
      rw [hE_bdry_eq] at he
      induction e using Sym2.ind with | _ u v =>
        rcases Finset.mem_filter.mp he with ⟨heH0, x, hxK, hxe⟩
        have hH0 : H₀.Adj u v := mem_edgeFinset.mp heH0
        rcases Sym2.mem_iff.mp hxe with hxu | hxv
        · subst hxu
          exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxK, hH0.2.1⟩,
            Finset.mem_image.mpr ⟨v, (mem_neighborFinset ..).mpr hH0.1, rfl⟩⟩
        · subst hxv
          exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxK, hH0.2.2⟩,
            Finset.mem_image.mpr ⟨u, (mem_neighborFinset ..).mpr hH0.1.symm, Sym2.eq_swap⟩⟩
    calc E_bdry.card ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ x ∈ w.K_star \ Z, ((ctx.H.neighborFinset x).image (fun y => s(x, y))).card := Finset.card_biUnion_le
      _ ≤ ∑ x ∈ w.K_star \ Z, (ctx.H.neighborFinset x).card :=
          Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
      _ = ∑ x ∈ w.K_star \ Z, ctx.H.degree x :=
          Finset.sum_congr rfl (fun x _ => ctx.H.card_neighborFinset_eq_degree x)
  have h3 : ∑ i ∈ J_K, (eBZi w cB Z_B i).card ≤ ∑ x ∈ Z_K \ Z_RK, ctx.H.degree x := by
    let J_KZ := J_K.filter (fun i => cB ⟨i, 0⟩ ∈ w.K_star ∧ cB ⟨i, 0⟩ ∈ Z_B)
    have hsum_eq : ∑ i ∈ J_K, (eBZi w cB Z_B i).card = ∑ i ∈ J_KZ, (eBZi w cB Z_B i).card := by
      rw [← Finset.sum_filter_add_sum_filter_not J_K (fun i => cB ⟨i, 0⟩ ∈ w.K_star ∧ cB ⟨i, 0⟩ ∈ Z_B)]
      have h0 : ∑ i ∈ J_K.filter (fun i => ¬ (cB ⟨i, 0⟩ ∈ w.K_star ∧ cB ⟨i, 0⟩ ∈ Z_B)), (eBZi w cB Z_B i).card = 0 :=
        Finset.sum_eq_zero (fun i hi => by dsimp only [eBZi]; rw [if_neg (Finset.mem_filter.mp hi).2]; simp)
      rw [h0, add_zero]
    rw [hsum_eq]
    have hinj_c : Set.InjOn (fun i : Fin w.b.length => cB ⟨i, 0⟩) (J_KZ : Set (Fin w.b.length)) :=
      fun _ _ _ _ h => congrArg Sigma.fst (cB.injective h)
    have hmaps : J_KZ.image (fun i => cB ⟨i, 0⟩) ⊆ Z_K \ Z_RK := fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rcases (Finset.mem_filter.mp hi).2 with ⟨hcK, hcZB⟩
      rw [hZB_eq] at hcZB
      exact Finset.mem_sdiff.mpr ⟨hZK_eq ▸ Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hcZB).1, hcK⟩,
        fun hm => (Finset.mem_sdiff.mp hcZB).2 (hZRK_sub_ZR hm)⟩
    have hper_deg : ∀ i ∈ J_KZ, (eBZi w cB Z_B i).card ≤ ctx.H.degree (cB ⟨i, 0⟩) := fun i hi => by
      rcases Finset.mem_filter.mp hi with ⟨hiJK, hcK, hcZB⟩
      have hi_rem := hJK_sub hiJK
      dsimp only [eBZi]; rw [if_pos ⟨hcK, hcZB⟩]
      rw [← ctx.H.card_neighborFinset_eq_degree]
      refine le_trans Finset.card_image_le ?_
      have hleaf_inj : Function.Injective (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩) :=
        fun _ _ heq => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2)
      rw [← Finset.card_image_of_injective _ hleaf_inj]
      refine Finset.card_le_card (fun y hy => ?_)
      rcases Finset.mem_image.mp hy with ⟨l, hl, rfl⟩
      have hnotK := (Finset.mem_filter.mp hl).2.1
      exact (mem_neighborFinset ..).mpr (hedge_H i hi_rem l (fun h => hnotK h.2)).1
    calc ∑ i ∈ J_KZ, (eBZi w cB Z_B i).card
        ≤ ∑ i ∈ J_KZ, ctx.H.degree (cB ⟨i, 0⟩) := Finset.sum_le_sum hper_deg
      _ = ∑ x ∈ J_KZ.image (fun i => cB ⟨i, 0⟩), ctx.H.degree x :=
          (Finset.sum_image (f := fun x => ctx.H.degree x) hinj_c).symm
      _ ≤ ∑ x ∈ Z_K \ Z_RK, ctx.H.degree x := Finset.sum_le_sum_of_subset hmaps
  have hd12 : Disjoint Z_RK (w.K_star \ Z) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp (hZK_eq ▸ hZRK_sub h1)).1
  have hd13 : Disjoint Z_RK (Z_K \ Z_RK) := Finset.disjoint_sdiff
  have hd23 : Disjoint (w.K_star \ Z) (Z_K \ Z_RK) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp (hZK_eq ▸ (Finset.mem_sdiff.mp h2).1)).1
  have hsub_K : Z_RK ∪ (w.K_star \ Z) ∪ (Z_K \ Z_RK) ⊆ w.K_star := by
    refine Finset.union_subset (Finset.union_subset ?_ Finset.sdiff_subset) ?_
    · intro x hx; exact (Finset.mem_inter.mp (hZK_eq ▸ hZRK_sub hx)).2
    · intro x hx; exact (Finset.mem_inter.mp (hZK_eq ▸ (Finset.mem_sdiff.mp hx).1)).2
  have hsum_all := Finset.sum_le_sum_of_subset (f := fun x => ctx.H.degree x) hsub_K
  rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩), Finset.sum_union hd12] at hsum_all
  linarith
private lemma fitBdry_blue_accounting {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (T_fb : Finset ℕ) (hT_sub : T_fb ⊆ Finset.Icc 2 ctx.D)
    (Z : Finset (Fin ctx.N)) (z : ℕ → ℕ)
    (hH₀_deg : ∀ v : Fin ctx.N, (deleteVertsEdges ctx.H Z).degree v ≤ 1)
    (hZ_ge2 : ∀ u ∈ Z, 2 ≤ ctx.H.degree u)
    (hhit_le_z : ∀ (b : List ℕ) (G : SimpleGraph (Fin ctx.N)) (cB : (starForestL b).Copy G)
      (J : Finset (Fin b.length)),
      (∀ i ∈ J, ∀ l : Fin b[i], ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩)) →
      (∀ i ∈ J, ∃ l : Fin (b[i] + 1), cB ⟨i, l⟩ ∈ Z) →
      ∀ h ∈ Finset.Icc 2 ctx.D, (J.filter (fun i => h ≤ b[i])).card ≤ z h)
    (hs_pos : 1 ≤ w.a'.length)
    (hs_le_ZH₀ : w.a'.length - 1 ≤ Z.card + (deleteVertsEdges ctx.H Z).edgeSet.ncard) :
    ∃ b_Z E_b S_bc : ℕ,
      S_bc ≤ E_b ∧
      (b_Z = 0 ∨ (b_Z + E_b + 2 * (w.a'.length - 1) ≤ w.b_star ∧ S_bc = 0)) ∧
      2 * (w.a'.length + w.b'.length - 1) + (∑ h ∈ T_fb, (countGe w.b' h - z h)) + E_b ≤
        2 * w.w_star + 1 + 2 * ((deleteVertsEdges ctx.H Z).edgeSet.ncard + Z.card) + b_Z + S_bc := by
  have hKcard := w.hK_card
  set s := w.a'.length
  set H₀ := deleteVertsEdges ctx.H Z
  set Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
  set E_bdry := H₀.edgeFinset.filter (fun e => ∃ x ∈ w.K_star, x ∈ e)
  set E_int := H₀.edgeFinset \ E_bdry
  have hE_part : E_int.card + E_bdry.card = H₀.edgeSet.ncard := by
    rw [← edgeFinset_card_eq_ncard_fbm H₀]
    exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset ..)
  set Z_K := Z ∩ w.K_star
  set Z_out := Z \ w.K_star
  have hZ_part : Z_K.card + Z_out.card = Z.card := by
    have h1 : Z_K = Z \ Z_out := by ext x; simp [Z_K, Z_out]
    have := Finset.card_sdiff_add_card_eq_card (Finset.sdiff_subset (s := Z) (t := w.K_star))
    rw [← h1] at this; exact this
  obtain ⟨Z_RK, hZRK_sub, hZRK_card⟩ := Finset.exists_subset_card_eq (Nat.min_le_right (s - 1) Z_K.card)
  have hrem_out : min (s - 1 - Z_RK.card) Z_out.card ≤ Z_out.card := Nat.min_le_right ..
  obtain ⟨Z_Ro, hZRo_sub, hZRo_card⟩ := Finset.exists_subset_card_eq hrem_out
  have hd_ZR : Disjoint Z_RK Z_Ro := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_sdiff.mp (hZRo_sub h2)).2 (Finset.mem_inter.mp (hZRK_sub h1)).2
  set Z_R := Z_RK ∪ Z_Ro
  have hZR_sub : Z_R ⊆ Z :=
    Finset.union_subset (Finset.Subset.trans hZRK_sub Finset.inter_subset_left)
      (Finset.Subset.trans hZRo_sub Finset.sdiff_subset)
  have hZR_card : Z_R.card = Z_RK.card + Z_Ro.card := Finset.card_union_of_disjoint hd_ZR
  have hrem1 : min (s - 1 - Z_R.card) E_int.card ≤ E_int.card := Nat.min_le_right ..
  obtain ⟨S_int, hSint_sub, hSint_card⟩ := Finset.exists_subset_card_eq hrem1
  have hrem2 : s - 1 - Z_R.card - S_int.card ≤ E_bdry.card := by omega
  obtain ⟨S_b, hSb_sub, hSb_card⟩ := Finset.exists_subset_card_eq hrem2
  have hd_S : Disjoint S_int S_b := by
    rw [Finset.disjoint_left]; intro e h1 h2
    exact (Finset.mem_sdiff.mp (hSint_sub h1)).2 (hSb_sub h2)
  set S_e := S_int ∪ S_b
  have hSe_card : S_e.card = S_int.card + S_b.card := Finset.card_union_of_disjoint hd_S
  have htot_R : Z_R.card + S_e.card = s - 1 := by omega
  obtain ⟨cB⟩ := fitBdry_red_gives_blue w Z_R S_e (le_of_eq htot_R)
  set R := redGraph_fbm ctx.G w.Ks₁ ctx.H Z_R S_e
  set Z_B := Z \ Z_R
  have hZB_card : Z_B.card + Z_R.card = Z.card := Finset.card_sdiff_add_card_eq_card hZR_sub
  let J_X := Finset.univ.filter (fun i : Fin w.b.length => ∃ l : Fin (w.b[i] + 1), cB ⟨i, l⟩ ∈ ctx.X)
  let J_K2 := Finset.univ.filter (fun i : Fin w.b.length =>
    ∃ K ∈ Ks₂, ∃ l : Fin w.b[i], cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, l.succ⟩ ∈ K)
  set J_rem := Finset.univ \ (J_X ∪ J_K2)
  have hJX : J_X.card ≤ ctx.X.card := stars_touching_le_card cB ctx.X
  have hJK2 : J_K2.card ≤ w.W₂ := by
    let subB : SimpleGraph (Fin ctx.N) := {
      Adj := fun u v => ctx.G.Adj u v ∧ ∃ K ∈ Ks₂, u ∈ K ∧ v ∈ K
      symm := ⟨fun _ _ ⟨h1, K, hK, hu, hv⟩ => ⟨h1.symm, K, hK, hv, hu⟩⟩
      loopless := ⟨fun x h => ctx.G.loopless.irrefl x h.1⟩
    }
    have hle := star_absorb_le_half_sum (R_K := subB) cB (fun _ _ h => h.2)
    refine le_trans (Finset.card_le_card (fun i hi => ?_)) hle
    simp only [J_K2, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rcases hi with ⟨K, hK, l, h0, hl⟩
    have hadj : ctx.G.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) :=
      (cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l)).1
    exact ⟨l, hadj, K, hK, h0, hl⟩
  have hJrem_ge : w.b'.length ≤ J_rem.card := by
    have h1 : J_rem.card + (J_X ∪ J_K2).card = w.b.length := by
      simpa [J_rem, Fintype.card_fin] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (J_X ∪ J_K2))
    have h2 := Finset.card_union_le J_X J_K2
    have hblen : w.b'.length = w.b.length - (w.W₂ + ctx.X.card) := List.length_drop ..
    omega
  have hedge_H_of_not_inK : ∀ i ∈ J_rem, ∀ l : Fin w.b[i],
      ¬ (cB ⟨i, 0⟩ ∈ w.K_star ∧ cB ⟨i, l.succ⟩ ∈ w.K_star) →
      ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) ∧ cB ⟨i, 0⟩ ∉ Z_R ∧ cB ⟨i, l.succ⟩ ∉ Z_R ∧
        s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩) ∉ S_e := by
    intro i hi l hnotK
    have hnotu := (Finset.mem_sdiff.mp hi).2
    have hnotX : ∀ l' : Fin (w.b[i] + 1), cB ⟨i, l'⟩ ∉ ctx.X := fun l' hm =>
      hnotu (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l', hm⟩))
    have hnotK2 : ∀ K ∈ Ks₂, ∀ l' : Fin w.b[i], ¬ (cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, l'.succ⟩ ∈ K) :=
      fun K hK l' h => hnotu (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, l', h⟩))
    have hadj := cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l)
    have hHadj : ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := by
      refine ⟨(delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr ⟨hadj.1, fun K hKm hK2 => ?_⟩,
        hnotX 0, hnotX l.succ⟩
      by_cases hKe : K = w.K_star
      · exact hnotK (hKe ▸ hK2)
      · by_cases hK1 : K ∈ w.Ks₁
        · exact hadj.2 (Or.inl ⟨hadj.1, K, hK1, hK2.1, hK2.2⟩)
        · exact hnotK2 K (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hKm⟩, hK1⟩) l hK2
    exact ⟨hHadj, fun h0 => hadj.2 (Or.inr (Or.inl ⟨hHadj, Or.inl h0⟩)),
      fun hl => hadj.2 (Or.inr (Or.inl ⟨hHadj, Or.inr hl⟩)),
      fun hs => hadj.2 (Or.inr (Or.inr ⟨hHadj, hs⟩))⟩
  set J_K := J_rem.filter (fun i => cB ⟨i, 0⟩ ∈ w.K_star ∨
    (cB ⟨i, 0⟩ ∉ Z_B ∧ ∃ l : Fin w.b[i], cB ⟨i, l.succ⟩ ∈ w.K_star))
  set J_ZB := (J_rem \ J_K).filter (fun i => ∃ l : Fin (w.b[i] + 1), cB ⟨i, l⟩ ∈ Z_B)
  set J_good := (J_rem \ J_K) \ J_ZB
  have hd_K_ZB : Disjoint J_K J_ZB :=
    Finset.disjoint_of_subset_right (Finset.filter_subset ..) Finset.disjoint_sdiff
  have hd_KZB_g : Disjoint (J_K ∪ J_ZB) J_good := by
    rw [Finset.disjoint_left]; intro i hi hg
    have hg1 := Finset.mem_sdiff.mp hg
    rcases Finset.mem_union.mp hi with h1 | h2
    · exact (Finset.mem_sdiff.mp hg1.1).2 h1
    · exact hg1.2 h2
  have hpart_rem : J_rem = J_K ∪ J_ZB ∪ J_good := by
    have h1 : J_K ⊆ J_rem := Finset.filter_subset ..
    have h2 : J_ZB ⊆ J_rem \ J_K := Finset.filter_subset ..
    ext i; constructor
    · intro hi
      by_cases hK : i ∈ J_K
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hK)
      · by_cases hZB : i ∈ J_ZB
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hZB)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hi, hK⟩, hZB⟩)
    · intro hi
      rcases Finset.mem_union.mp hi with h12 | hg
      · rcases Finset.mem_union.mp h12 with hK | hZB
        · exact h1 hK
        · exact (Finset.mem_sdiff.mp (h2 hZB)).1
      · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hg).1).1
  have hrem_card : J_rem.card = J_K.card + J_ZB.card + J_good.card := by
    rw [hpart_rem, Finset.card_union_of_disjoint hd_KZB_g, Finset.card_union_of_disjoint hd_K_ZB]
  have hJgood_edge : ∀ i ∈ J_good, w.b[i] = 1 ∧
      ∀ l : Fin w.b[i], s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩) ∈ E_int \ S_int := by
    intro i hi
    have hi_rem := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).1
    have hnotJK := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).2
    have hnotJZB := (Finset.mem_sdiff.mp hi).2
    have hc_notK : cB ⟨i, 0⟩ ∉ w.K_star := fun h => hnotJK (Finset.mem_filter.mpr ⟨hi_rem, Or.inl h⟩)
    have hnotZB : ∀ l : Fin (w.b[i] + 1), cB ⟨i, l⟩ ∉ Z_B := fun l hl =>
      hnotJZB (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hi_rem, hnotJK⟩, l, hl⟩)
    have hl_notK : ∀ l : Fin w.b[i], cB ⟨i, l.succ⟩ ∉ w.K_star := fun l hl =>
      hnotJK (Finset.mem_filter.mpr ⟨hi_rem, Or.inr ⟨hnotZB 0, l, hl⟩⟩)
    have hedge : ∀ l : Fin w.b[i], s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩) ∈ E_int \ S_int := by
      intro l
      obtain ⟨hH, h0nR, hlnR, hnSe⟩ := hedge_H_of_not_inK i hi_rem l (fun h => hc_notK h.1)
      have h0nZ : cB ⟨i, 0⟩ ∉ Z := fun h => hnotZB 0 (Finset.mem_sdiff.mpr ⟨h, h0nR⟩)
      have hlnZ : cB ⟨i, l.succ⟩ ∉ Z := fun h => hnotZB l.succ (Finset.mem_sdiff.mpr ⟨h, hlnR⟩)
      have hH0 : H₀.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := ⟨hH, h0nZ, hlnZ⟩
      have hnotHits : ¬ ∃ x ∈ w.K_star, x ∈ s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩) := by
        rintro ⟨x, hxK, hxe⟩
        rcases Sym2.mem_iff.mp hxe with rfl | rfl
        · exact hc_notK hxK
        · exact hl_notK l hxK
      have hmem_Eint : s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩) ∈ E_int :=
        Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr hH0, fun hm => hnotHits (Finset.mem_filter.mp hm).2⟩
      exact Finset.mem_sdiff.mpr ⟨hmem_Eint, fun hm => hnSe (Finset.mem_union_left _ hm)⟩
    have hb1 : w.b[i] = 1 := by
      have hpos : 0 < w.b[i] := w.hb.2.1 _ (List.getElem_mem _)
      have hdeg1 : w.b[i] ≤ H₀.degree (cB ⟨i, 0⟩) := by
        rw [← H₀.card_neighborFinset_eq_degree]
        have hinj : Function.Injective (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩) :=
          fun _ _ heq => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2)
        calc w.b[i] = ((Finset.univ : Finset (Fin w.b[i])).image (fun l => cB ⟨i, l.succ⟩)).card := by
                rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
          _ ≤ (H₀.neighborFinset (cB ⟨i, 0⟩)).card := Finset.card_le_card (fun x hx => by
                rcases Finset.mem_image.mp hx with ⟨l, _, rfl⟩
                exact (mem_neighborFinset ..).mpr (mem_edgeFinset.mp
                  (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hedge l)).1).1))
      have := hH₀_deg (cB ⟨i, 0⟩); omega
    exact ⟨hb1, hedge⟩
  have hJgood_card : J_good.card ≤ E_int.card - S_int.card := by
    let l0 : ∀ i : Fin w.b.length, Fin w.b[i] := fun i => ⟨0, w.hb.2.1 _ (List.getElem_mem _)⟩
    let f : Fin w.b.length → Sym2 (Fin ctx.N) := fun i => s(cB ⟨i, 0⟩, cB ⟨i, (l0 i).succ⟩)
    have hle : J_good.card ≤ (E_int \ S_int).card := by
      refine Finset.card_le_card_of_injOn f (fun i hi => (hJgood_edge i hi).2 (l0 i))
        (fun i₁ _ i₂ _ heq => ?_)
      have hmem : cB ⟨i₁, 0⟩ ∈ f i₂ := by rw [← heq]; exact Sym2.mem_mk_left ..
      rcases Sym2.mem_iff.mp hmem with h | h <;> exact congrArg Sigma.fst (cB.injective h)
    have hs := Finset.card_sdiff_add_card_eq_card hSint_sub
    omega
  have hJZB_layer : ∀ h ∈ Finset.Icc 2 ctx.D, (J_ZB.filter (fun i => h ≤ w.b[i])).card ≤ z h := by
    intro h hh
    refine hhit_le_z w.b (ctx.G \ R) cB J_ZB (fun i hi l => ?_) (fun i hi => ?_) h hh
    · have hi1 := (Finset.mem_filter.mp hi).1
      have hi_rem := (Finset.mem_sdiff.mp hi1).1
      have hc_notK : cB ⟨i, 0⟩ ∉ w.K_star := fun hK =>
        (Finset.mem_sdiff.mp hi1).2 (Finset.mem_filter.mpr ⟨hi_rem, Or.inl hK⟩)
      exact (hedge_H_of_not_inK i hi_rem l (fun h' => hc_notK h'.1)).1
    · obtain ⟨l, hl⟩ := (Finset.mem_filter.mp hi).2
      exact ⟨l, (Finset.mem_sdiff.mp hl).1⟩
  have hST_le_JK : ∑ h ∈ T_fb, (countGe w.b' h - z h) ≤ ∑ i ∈ J_K, (w.b[i] - 1) := by
    have hper : ∀ h ∈ T_fb, countGe w.b' h - z h ≤ (J_K.filter (fun i => h ≤ w.b[i])).card := fun h hh => by
      have hh2 := (Finset.mem_Icc.mp (hT_sub hh)).1
      have hcg : countGe w.b' h ≤ (J_rem.filter (fun i => h ≤ w.b[i])).card := by
        dsimp only [TrappedWitness.b']
        exact countGe_drop_le_filter_card (w.W₂ + ctx.X.card) h J_rem
          (by have hblen : w.b'.length = w.b.length - (w.W₂ + ctx.X.card) := List.length_drop ..; omega)
          w.hb.2.2
      have hsub : J_rem.filter (fun i => h ≤ w.b[i]) ⊆
          J_K.filter (fun i => h ≤ w.b[i]) ∪ J_ZB.filter (fun i => h ≤ w.b[i]) := by
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hi_rem, hbi⟩
        rw [hpart_rem] at hi_rem
        rcases Finset.mem_union.mp hi_rem with h1 | hg
        · rcases Finset.mem_union.mp h1 with hK | hZB
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hK, hbi⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hZB, hbi⟩)
        · have := (hJgood_edge i hg).1; omega
      have hle_u := le_trans (Finset.card_le_card hsub) (Finset.card_union_le ..)
      have hzb := hJZB_layer h (hT_sub hh)
      omega
    exact le_trans (Finset.sum_le_sum hper) (sum_filter_le_sum_sub_one w.hb ctx.D J_K T_fb hT_sub)
  have hstar_bd := fitBdry_blue_star_bound w Z Z_R Z_B S_e S_b E_bdry hH₀_deg rfl rfl
    Finset.subset_union_right hSb_sub cB J_rem J_K J_ZB rfl rfl hedge_H_of_not_inK
  let E_bZ_i := eBZi w cB Z_B
  have hSb0_of : ¬ Z_K.card ≤ s - 1 → Z_RK.card = s - 1 ∧ S_b.card = 0 := fun hnot => by
    have h1 : Z_RK.card = s - 1 := by
      rw [hZRK_card]; exact min_eq_left (le_of_not_ge hnot)
    have h2 : S_b.card = 0 := by
      rw [hSb_card, hZR_card, h1, Nat.sub_eq_zero_of_le (Nat.le_add_right ..), Nat.zero_sub]
    exact ⟨h1, h2⟩
  have hbZ_bound : (∑ i ∈ J_K, (E_bZ_i i).card) = 0 ∨
      ((∑ i ∈ J_K, (E_bZ_i i).card) + E_bdry.card + 2 * (s - 1) ≤ w.b_star ∧ S_b.card = 0) := by
    by_cases hZK_le : Z_K.card ≤ s - 1
    · left
      have hZRK_eq : Z_RK = Z_K :=
        Finset.eq_of_subset_of_card_le hZRK_sub (by rw [hZRK_card]; exact le_min hZK_le le_rfl)
      refine Finset.sum_eq_zero (fun i _ => ?_)
      dsimp only [E_bZ_i, eBZi]; split_ifs with h
      · exfalso
        have hmZK : cB ⟨i, 0⟩ ∈ Z_K := Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp h.2).1, h.1⟩
        exact (Finset.mem_sdiff.mp h.2).2 (Finset.mem_union_left _ (hZRK_eq ▸ hmZK))
      · rfl
    · right
      obtain ⟨hZRK_eq, hSb0⟩ := hSb0_of hZK_le
      refine ⟨?_, hSb0⟩
      have hbd := fitBdry_bZ_bound w Z Z_K Z_RK Z_R Z_B S_e E_bdry hZ_ge2 rfl hZRK_sub
        Finset.subset_union_left rfl rfl cB J_rem J_K (Finset.filter_subset ..) hedge_H_of_not_inK
      rw [hZRK_eq] at hbd; exact hbd
  have hSb_le : S_b.card ≤ E_bdry.card := Finset.card_le_card hSb_sub
  have hSint_le : S_int.card ≤ E_int.card := Finset.card_le_card hSint_sub
  have hZR_le : Z_R.card ≤ Z.card := Finset.card_le_card hZR_sub
  refine ⟨∑ i ∈ J_K, (eBZi w cB Z_B i).card, E_bdry.card, S_b.card, hSb_le, hbZ_bound, ?_⟩
  clear hJZB_layer hJgood_edge hedge_H_of_not_inK hZ_ge2 hH₀_deg hhit_le_z hSb0_of
  omega
theorem fitBdry_master_oneFit_close {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hfit : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hb_notfit : w.K_star.card < 2 * w.b'.length + excessSum w.b')
    (hW1 : layerW ctx.F 1 + w.w_star ≤ ctx.Δ + w.a'.length + w.b'.length - 1)
    (T_fb : Finset ℕ) (hT_sub : T_fb ⊆ Finset.Icc 2 ctx.D)
    (hT_fb : ∀ h ∈ T_fb, layerW ctx.F h ≤ ctx.Δ + (countGe w.b' h - (w.w_star + 1 - w.a'.length)) ∧
      countGe w.b' h ≤ w.w_star)
    (hU_fb : ∀ h ∈ Finset.Icc 2 ctx.D \ T_fb, IsZOCovered ctx h) :
    ctx.Goal := by
  have hD5 := ctx.hD5
  have hKcard := w.hK_card
  have hs_pos : 1 ≤ w.a'.length := isValidSeq_length_pos w.ha'
  have hs_le : w.a'.length ≤ w.w_star := by dsimp only [TrappedWitness.w_star]; omega
  set s := w.a'.length
  set c := w.w_star + 1 - s
  obtain ⟨Z, z, hH₀_deg, hZ_ge2, he_peel, htau_le_z, hhit_le_z⟩ :=
    peel_deg_gt_1_layers (by omega : 2 ≤ ctx.D) ctx.H ctx.hdegH
  set H₀ := deleteVertsEdges ctx.H Z
  by_cases hall_z : ∀ h ∈ T_fb, layerW ctx.F h ≤ ctx.Δ + z h
  · have hW1_le : layerW ctx.F 1 ≤ ctx.Δ + layerW ctx.F' 1 := ctx.h1_untrapped
    have hW1_peel : layerW ctx.F' 1 ≤ Z.card + H₀.edgeSet.ncard := by
      have h1 := layerW_shiftFam_drop_card_le (k := ctx.k) ctx.hn ctx.hm ctx.hS' le_rfl Z.card
      have hH₀_arr : ArrowsFam H₀ (shiftFam ctx.n ctx.m (ctx.d + ctx.Δ + Z.card)
          (finsetAdd ctx.S' (Finset.range (Z.card + 1))) ctx.k) :=
        arrowsFam_shiftFam_deleteVertsEdges ctx.hn ctx.hm ctx.hS' ctx.hH_arr Z
      have hS₀ : ∀ x ∈ finsetAdd ctx.S' (Finset.range (Z.card + 1)), x ≤ ctx.d + ctx.Δ + Z.card := by
        intro x hx; rcases mem_finsetAdd_iff.mp hx with ⟨u, hu, v, hv, rfl⟩
        have := ctx.hS' u hu; have := Finset.mem_range.mp hv; omega
      have hL₀ : targetLFam (shiftFam ctx.n ctx.m (ctx.d + ctx.Δ + Z.card)
          (finsetAdd ctx.S' (Finset.range (Z.card + 1))) ctx.k) < ctx.L_bound :=
        lt_of_le_of_lt (targetLFam_shiftFam_full_shift_le ctx.hn ctx.hm ctx.hS' Z.card) ctx.hF'_lt
      have hIH₀ := le_trans (sum_layerW_Icc_le_targetLFam
        (isValidFam_shiftFam ctx.hn ctx.hm _ _ ctx.k) 1) (ctx.hIH le_rfl ctx.hn ctx.hm hS₀ hH₀_arr hL₀)
      have h11 : Finset.Icc 1 1 = {1} := by decide
      rw [h11, Finset.sum_singleton] at hIH₀
      change layerW ctx.F' 1 ≤ _ at h1; omega
    have htail : ∑ h ∈ Finset.Icc 2 ctx.D, layerW ctx.F h ≤
        (ctx.D - 1) * ctx.Δ + ∑ h ∈ Finset.Icc 2 ctx.D, z h := by
      have hper : ∀ h ∈ Finset.Icc 2 ctx.D, layerW ctx.F h ≤ ctx.Δ + z h := fun h hh => by
        by_cases hT : h ∈ T_fb
        · exact hall_z h hT
        · rcases hU_fb h (Finset.mem_sdiff.mpr ⟨hh, hT⟩) with ⟨α, β, hsum, hzo, hle⟩
          exact le_trans hle (Nat.add_le_add_left (htau_le_z h hh α β hsum hzo) _)
      have hDsub : ctx.D + 1 - 2 = ctx.D - 1 := by omega
      calc ∑ h ∈ Finset.Icc 2 ctx.D, layerW ctx.F h
          ≤ ∑ h ∈ Finset.Icc 2 ctx.D, (ctx.Δ + z h) := Finset.sum_le_sum hper
        _ = (ctx.D - 1) * ctx.Δ + ∑ h ∈ Finset.Icc 2 ctx.D, z h := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc, hDsub]
    have hsplit : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
        layerW ctx.F 1 + ∑ h ∈ Finset.Icc 2 ctx.D, layerW ctx.F h := by
      have h1 : Finset.Icc 1 ctx.D = insert 1 (Finset.Icc 2 ctx.D) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp)]
    have hD_mul : ctx.Δ + (ctx.D - 1) * ctx.Δ = ctx.D * ctx.Δ := by
      have : 1 + (ctx.D - 1) = ctx.D := by omega
      calc ctx.Δ + (ctx.D - 1) * ctx.Δ = (1 + (ctx.D - 1)) * ctx.Δ := by ring
        _ = ctx.D * ctx.Δ := by rw [this]
    have hBonus : ctx.need ≤ ctx.E_const := by have := ctx.hneed; omega
    have he : ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := ctx.he_tot
    show (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
    omega
  push Not at hall_z
  obtain ⟨h₁, hh₁T, hh₁_gt⟩ := hall_z
  have hs_le_ZH₀ : s - 1 ≤ Z.card + H₀.edgeSet.ncard :=
    fitBdry_notfit_implies_s_le_ZH₀ w hb_notfit Z
  obtain ⟨b_Z, E_b, S_bc, hSb_le, hbZ_bound, hmain_peel⟩ :=
    fitBdry_blue_accounting w T_fb hT_sub Z z hH₀_deg hZ_ge2 hhit_le_z hs_pos hs_le_ZH₀
  set S_T := ∑ h ∈ T_fb, (countGe w.b' h - z h)
  have hT_per : ∀ h ∈ T_fb, 2 * layerW ctx.F h ≤ 2 * ctx.Δ + 2 * z h + (countGe w.b' h - z h) := fun h hh => by
    have ⟨hWh, _⟩ := hT_fb h hh
    have hU := fitBdry_U_bound w hfit (Finset.mem_Icc.mp (hT_sub hh)).1
    have htau := htau_le_z h (hT_sub hh) 0 (h - 1) (by have := (Finset.mem_Icc.mp (hT_sub hh)).1; omega) (Or.inl rfl)
    dsimp only [s, c] at hWh hU ⊢; omega
  have hU_per : ∀ h ∈ Finset.Icc 2 ctx.D \ T_fb, 2 * layerW ctx.F h ≤ 2 * ctx.Δ + 2 * z h := fun h hh => by
    rcases hU_fb h hh with ⟨α, β, hsum, hzo, hle⟩
    have htau := htau_le_z h (Finset.mem_sdiff.mp hh).1 α β hsum hzo
    omega
  have hsum_Icc2 : ∑ h ∈ Finset.Icc 2 ctx.D, 2 * layerW ctx.F h =
      (∑ h ∈ T_fb, 2 * layerW ctx.F h) + (∑ h ∈ Finset.Icc 2 ctx.D \ T_fb, 2 * layerW ctx.F h) := by
    have h1 := Finset.sum_sdiff (f := fun h => 2 * layerW ctx.F h) hT_sub; omega
  have hsum_z2 : ∑ h ∈ Finset.Icc 2 ctx.D, 2 * z h =
      (∑ h ∈ T_fb, 2 * z h) + (∑ h ∈ Finset.Icc 2 ctx.D \ T_fb, 2 * z h) := by
    have h1 := Finset.sum_sdiff (f := fun h => 2 * z h) hT_sub; omega
  have hsum_2U : ∑ h ∈ Finset.Icc 2 ctx.D \ T_fb, 2 * layerW ctx.F h ≤
      2 * (Finset.Icc 2 ctx.D \ T_fb).card * ctx.Δ + ∑ h ∈ Finset.Icc 2 ctx.D \ T_fb, 2 * z h := by
    calc ∑ h ∈ Finset.Icc 2 ctx.D \ T_fb, 2 * layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc 2 ctx.D \ T_fb, (2 * ctx.Δ + 2 * z h) := Finset.sum_le_sum hU_per
      _ = 2 * (Finset.Icc 2 ctx.D \ T_fb).card * ctx.Δ + ∑ h ∈ Finset.Icc 2 ctx.D \ T_fb, 2 * z h := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]; ring
  have hcard_TU : T_fb.card + (Finset.Icc 2 ctx.D \ T_fb).card = ctx.D - 1 := by
    have := Finset.card_sdiff_add_card_eq_card hT_sub; rw [Nat.card_Icc] at this; omega
  have hsum_1D : ∑ h ∈ Finset.Icc 1 ctx.D, 2 * layerW ctx.F h =
      2 * layerW ctx.F 1 + ∑ h ∈ Finset.Icc 2 ctx.D, 2 * layerW ctx.F h := by
    have h1 : Finset.Icc 1 ctx.D = insert 1 (Finset.Icc 2 ctx.D) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp)]
  have h2sum_eq : ∑ h ∈ Finset.Icc 1 ctx.D, 2 * layerW ctx.F h = 2 * ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h :=
    (Finset.mul_sum ..).symm
  have h2z_eq : ∑ h ∈ Finset.Icc 2 ctx.D, 2 * z h = 2 * ∑ h ∈ Finset.Icc 2 ctx.D, z h :=
    (Finset.mul_sum ..).symm
  have hD_Δ : 2 * ctx.Δ + 2 * T_fb.card * ctx.Δ + 2 * (Finset.Icc 2 ctx.D \ T_fb).card * ctx.Δ =
      2 * (ctx.D * ctx.Δ) := by
    have : 1 + T_fb.card + (Finset.Icc 2 ctx.D \ T_fb).card = ctx.D := by omega
    calc 2 * ctx.Δ + 2 * T_fb.card * ctx.Δ + 2 * (Finset.Icc 2 ctx.D \ T_fb).card * ctx.Δ
        = 2 * ((1 + T_fb.card + (Finset.Icc 2 ctx.D \ T_fb).card) * ctx.Δ) := by ring
      _ = 2 * (ctx.D * ctx.Δ) := by rw [this]
  have hBonus : ctx.need + 1 ≤ ctx.E_const := by have := ctx.hneed; have := ctx.hKs_pos; omega
  have he : ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := ctx.he_tot
  have hb_lt_w : w.b_star ≤ w.w_star := by
    have hc := ctx.hcomp w.K_star w.hK
    have h1 : 3 * w.b_star ≤ ctx.α * w.b_star := Nat.mul_le_mul_right _ ctx.hα3
    have h2 : ctx.α * w.b_star < ctx.D := hc.hab_lt
    have h3 : ctx.D + 1 ≤ w.K_star.card := hc.hge
    omega
  have h2sum_le : 2 * ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h ≤
      2 * (ctx.D * ctx.Δ) + 2 * ctx.H.edgeSet.ncard + 1 := by
    have hmain_peel' : 2 * (s + w.b'.length - 1) + S_T + E_b ≤
        2 * w.w_star + 1 + 2 * (H₀.edgeSet.ncard + Z.card) + b_Z + S_bc := hmain_peel
    rcases hbZ_bound with hbZ0 | ⟨hbZ_le, hSb0⟩
    · have hsum_2T : ∑ h ∈ T_fb, 2 * layerW ctx.F h ≤
          2 * T_fb.card * ctx.Δ + (∑ h ∈ T_fb, 2 * z h) + S_T := by
        calc ∑ h ∈ T_fb, 2 * layerW ctx.F h
            ≤ ∑ h ∈ T_fb, (2 * ctx.Δ + 2 * z h + (countGe w.b' h - z h)) := Finset.sum_le_sum hT_per
          _ = (∑ _ ∈ T_fb, 2 * ctx.Δ) + (∑ h ∈ T_fb, 2 * z h) + S_T := by
              simp only [Finset.sum_add_distrib, S_T]
          _ = 2 * T_fb.card * ctx.Δ + (∑ h ∈ T_fb, 2 * z h) + S_T := by rw [Finset.sum_const, smul_eq_mul]; ring
      clear hT_per hU_per hZ_ge2 hH₀_deg htau_le_z hhit_le_z hT_fb hU_fb hmain_peel
      omega
    · have h2s_le : 2 * s ≤ w.w_star + 2 := by omega
      have hh₁_extra : 2 * layerW ctx.F h₁ + (w.w_star + 2 - 2 * s) ≤
          2 * ctx.Δ + 2 * z h₁ + (countGe w.b' h₁ - z h₁) := by
        have ⟨hWh, hY_le⟩ := hT_fb h₁ hh₁T
        dsimp only [s, c] at hWh hh₁_gt h2s_le ⊢; omega
      have hsum_2T_extra : (∑ h ∈ T_fb, 2 * layerW ctx.F h) + (w.w_star + 2 - 2 * s) ≤
          2 * T_fb.card * ctx.Δ + (∑ h ∈ T_fb, 2 * z h) + S_T := by
        rw [← Finset.add_sum_erase _ _ hh₁T, ← Finset.add_sum_erase _ _ hh₁T]
        have hST_split : S_T = (countGe w.b' h₁ - z h₁) + ∑ h ∈ T_fb.erase h₁, (countGe w.b' h - z h) :=
          (Finset.add_sum_erase _ _ hh₁T).symm
        have hrest : ∑ h ∈ T_fb.erase h₁, 2 * layerW ctx.F h ≤
            2 * (T_fb.erase h₁).card * ctx.Δ + (∑ h ∈ T_fb.erase h₁, 2 * z h) +
            ∑ h ∈ T_fb.erase h₁, (countGe w.b' h - z h) := by
          calc ∑ h ∈ T_fb.erase h₁, 2 * layerW ctx.F h
              ≤ ∑ h ∈ T_fb.erase h₁, (2 * ctx.Δ + 2 * z h + (countGe w.b' h - z h)) :=
                Finset.sum_le_sum (fun h hh => hT_per h (Finset.mem_of_mem_erase hh))
            _ = (∑ _ ∈ T_fb.erase h₁, 2 * ctx.Δ) + (∑ h ∈ T_fb.erase h₁, 2 * z h) +
                ∑ h ∈ T_fb.erase h₁, (countGe w.b' h - z h) := by simp only [Finset.sum_add_distrib]
            _ = 2 * (T_fb.erase h₁).card * ctx.Δ + (∑ h ∈ T_fb.erase h₁, 2 * z h) +
                ∑ h ∈ T_fb.erase h₁, (countGe w.b' h - z h) := by rw [Finset.sum_const, smul_eq_mul]; ring
        have hcard_er : (T_fb.erase h₁).card + 1 = T_fb.card := Finset.card_erase_add_one hh₁T
        have hmul_er : 2 * T_fb.card * ctx.Δ = 2 * ctx.Δ + 2 * (T_fb.erase h₁).card * ctx.Δ := by
          rw [← hcard_er]; ring
        rw [hST_split, hmul_er]; omega
      clear hT_per hh₁_extra hU_per hZ_ge2 hH₀_deg htau_le_z hhit_le_z hT_fb hU_fb hmain_peel
      omega
  show (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
  omega
end Erdos561
end Mod137
section Mod138
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private lemma edgeSet_ncard_indep_delete {N : ℕ} (G : SimpleGraph (Fin N)) (Z : Finset (Fin N))
    (hind : ∀ u ∈ Z, ∀ v ∈ Z, ¬ G.Adj u v) (hdeg : ∀ v ∈ Z, G.degree v = 3) :
    G.edgeSet.ncard = 3 * Z.card + (deleteVertsEdges G Z).edgeSet.ncard := by
  induction Z using Finset.induction_on with
  | empty =>
    have hEq : deleteVertsEdges G ∅ = G := by ext x y; simp [deleteVertsEdges]
    rw [hEq]; simp
  | @insert a s ha ih =>
    have hind_s : ∀ u ∈ s, ∀ v ∈ s, ¬ G.Adj u v := fun u hu v hv =>
      hind u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv)
    have hdeg_s : ∀ v ∈ s, G.degree v = 3 := fun v hv => hdeg v (Finset.mem_insert_of_mem hv)
    have h1 := ih hind_s hdeg_s
    have hEq : deleteVertsEdges G (insert a s) = deleteVertexEdges (deleteVertsEdges G s) a := by
      ext x y; simp only [deleteVertsEdges, deleteVertexEdges, Finset.mem_insert, not_or]; tauto
    have hdeg_a : (deleteVertsEdges G s).degree a = 3 := by
      have hnb : (deleteVertsEdges G s).neighborFinset a = G.neighborFinset a := by
        ext w; rw [mem_neighborFinset, mem_neighborFinset]; simp only [deleteVertsEdges]
        exact ⟨fun h => h.1, fun hadj => ⟨hadj, ha, fun hws => hind a (Finset.mem_insert_self a s) w
          (Finset.mem_insert_of_mem hws) hadj⟩⟩
      rw [← (deleteVertsEdges G s).card_neighborFinset_eq_degree, hnb, G.card_neighborFinset_eq_degree]
      exact hdeg a (Finset.mem_insert_self a s)
    have h2 := edgeSet_ncard_eq_degree_add_deleteVertexEdges (deleteVertsEdges G s) a
    rw [hEq, Finset.card_insert_of_notMem ha]; omega
private lemma exists_two_nonadj_interior_D3 {N : ℕ} {G : SimpleGraph (Fin N)} {K : Finset (Fin N)}
    (hK : LovaszComp G 3 1 2 K) :
    ∃ u ∈ K, ∃ w ∈ K, u ≠ w ∧ ¬ G.Adj u w ∧
      (∀ x, G.Adj u x → x ∈ K) ∧ (∀ x, G.Adj w x → x ∈ K) := by
  have hK5 : 5 ≤ K.card := hK.hge_odd ⟨1, rfl⟩
  let K_int := K.filter (fun v => ∀ x, G.Adj v x → x ∈ K)
  have hbdry_card : (K \ K_int).card ≤ 1 := by
    have hsum : (K \ K_int).card ≤ ∑ v ∈ K, (3 - degIn G K v) := by
      have h1 : (K \ K_int).card = ∑ _ ∈ K \ K_int, 1 := by simp
      rw [h1]
      refine le_trans (Finset.sum_le_sum (fun v hv => ?_))
        (Finset.sum_le_sum_of_subset (Finset.sdiff_subset : K \ K_int ⊆ K))
      have hvK := (Finset.mem_sdiff.mp hv).1
      have hnot := (Finset.mem_sdiff.mp hv).2
      have hex : ∃ x, G.Adj v x ∧ x ∉ K := by
        by_contra hall; push Not at hall
        exact hnot (Finset.mem_filter.mpr ⟨hvK, hall⟩)
      obtain ⟨x, hadj, hxK⟩ := hex
      have hsub : K.filter (G.Adj v) ⊆ (G.neighborFinset v).erase x := fun y hy =>
        Finset.mem_erase.mpr ⟨fun heq => hxK (heq ▸ (Finset.mem_filter.mp hy).1),
          (mem_neighborFinset G v y).mpr (Finset.mem_filter.mp hy).2⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem ((mem_neighborFinset G v x).mpr hadj),
          G.card_neighborFinset_eq_degree, hK.hdeg_G v hvK] at hc
      unfold degIn; change 1 ≤ 3 - (K.filter (G.Adj v)).card; omega
    have hb := hK.hb_le; unfold bdryDef at hb; omega
  have hKint_card : 4 ≤ K_int.card := by
    have hs := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ K : K_int ⊆ K)
    change (K \ K_int).card + K_int.card = K.card at hs
    omega
  by_cases hEq : K_int = K
  · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < K_int.card)
    have hlt : (G.neighborFinset u).card < (K_int.erase u).card := by
      rw [G.card_neighborFinset_eq_degree, hK.hdeg_G u (Finset.mem_filter.mp hu).1,
          Finset.card_erase_of_mem hu, hEq]; omega
    obtain ⟨w, hw, hwn⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hw_ne := (Finset.mem_erase.mp hw).1
    have hw_int := (Finset.mem_erase.mp hw).2
    exact ⟨u, (Finset.mem_filter.mp hu).1, w, (Finset.mem_filter.mp hw_int).1, hw_ne.symm,
      fun hadj => hwn ((mem_neighborFinset G u w).mpr hadj),
      (Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hw_int).2⟩
  · have hsdiff_ne : (K \ K_int).Nonempty := by
      rw [Finset.sdiff_nonempty]; intro hsub; exact hEq (Finset.Subset.antisymm (Finset.filter_subset _ K) hsub)
    have hKint_ne : K_int.Nonempty := Finset.card_pos.mp (by omega)
    have hunion : K_int ∪ (K \ K_int) = K := Finset.union_sdiff_of_subset (Finset.filter_subset _ K)
    obtain ⟨u, hu, v, hv, huv⟩ := hK.hconn K_int (K \ K_int) hunion Finset.disjoint_sdiff hKint_ne hsdiff_ne
    have hsub : (K_int.erase u) ∩ G.neighborFinset u ⊆ (G.neighborFinset u).erase v := fun x hx =>
      Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_sdiff.mp hv).2 (heq ▸ (Finset.mem_erase.mp (Finset.mem_inter.mp hx).1).2),
        (Finset.mem_inter.mp hx).2⟩
    have hc1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem ((mem_neighborFinset G u v).mpr huv),
        G.card_neighborFinset_eq_degree, hK.hdeg_G u (Finset.mem_filter.mp hu).1] at hc1
    have hlt : ((K_int.erase u) ∩ G.neighborFinset u).card < (K_int.erase u).card := by
      rw [Finset.card_erase_of_mem hu]; omega
    obtain ⟨w, hw, hwn⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hw_ne := (Finset.mem_erase.mp hw).1
    have hw_int := (Finset.mem_erase.mp hw).2
    exact ⟨u, (Finset.mem_filter.mp hu).1, w, (Finset.mem_filter.mp hw_int).1, hw_ne.symm,
      fun hadj => hwn (Finset.mem_inter.mpr ⟨hw, (mem_neighborFinset G u w).mpr hadj⟩),
      (Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hw_int).2⟩
theorem double_tau_M2_base {N L_bound : ℕ}
    {H₀ : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, H₀.degree v ≤ 3)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d₀ k : ℕ}
    {S₀ : Finset ℕ} (hS₀ : ∀ x ∈ S₀, x ≤ d₀)
    (hH₀ : ArrowsFam H₀ (shiftFam n m d₀ S₀ k))
    (hIH : IH_shift_le k L_bound)
    (hLlt : targetLFam (shiftFam n m d₀ S₀ k) < L_bound) :
    (∑ h ∈ Finset.Icc 1 2, layerW (shiftFam n m d₀ S₀ k) h) + 2 * tauAB H₀ 1 2 ≤ H₀.edgeSet.ncard := by
  by_cases hcol : HasABColoring H₀ 1 2
  · rw [tauAB_eq_zero_of_hasABColoring hcol, mul_zero, add_zero]
    exact le_trans (sum_layerW_Icc_le_targetLFam (isValidFam_shiftFam hn hm d₀ S₀ k) 2)
      (hIH le_rfl hn hm hS₀ hH₀ hLlt)
  · obtain ⟨Ks₀, hnd, hdisj, _, hcomp, _, _, _, _, _, hD3, _⟩ :=
      iterated_lovasz_extraction H₀ 3 1 2 le_rfl le_rfl (by omega) rfl hdeg hcol
        ⟨fun _ => ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩, fun he => absurd he (by decide)⟩
    have htau_le : tauAB H₀ 1 2 + 1 ≤ Ks₀.length := (hD3 ⟨rfl, rfl, rfl⟩).1
    let pairOf : Finset (Fin N) → Finset (Fin N) := fun K =>
      if hK : K ∈ Ks₀ then
        let h := exists_two_nonadj_interior_D3 (hcomp K hK)
        {h.choose, h.choose_spec.2.choose}
      else ∅
    have hpair_sub : ∀ K ∈ Ks₀.toFinset, pairOf K ⊆ K := fun K hK => by
      have hKm := List.mem_toFinset.mp hK
      simp only [pairOf, dif_pos hKm]
      have h := exists_two_nonadj_interior_D3 (hcomp K hKm)
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact h.choose_spec.1
      · rw [Finset.mem_singleton.mp hx2]; exact h.choose_spec.2.choose_spec.1
    have hpair_card : ∀ K ∈ Ks₀.toFinset, (pairOf K).card = 2 := fun K hK => by
      have hKm := List.mem_toFinset.mp hK
      simp only [pairOf, dif_pos hKm]
      exact Finset.card_pair (exists_two_nonadj_interior_D3 (hcomp K hKm)).choose_spec.2.choose_spec.2.1
    have hdisj_fin : (Ks₀.toFinset : Set (Finset (Fin N))).PairwiseDisjoint pairOf := by
      intro K₁ hK₁ K₂ hK₂ hne
      have hdK : Disjoint K₁ K₂ := hdisj.forall
        (List.mem_toFinset.mp hK₁) (List.mem_toFinset.mp hK₂) hne
      exact hdK.mono (hpair_sub K₁ hK₁) (hpair_sub K₂ hK₂)
    set Z := Ks₀.toFinset.biUnion pairOf
    have hZ_card : Z.card = 2 * Ks₀.length := by
      rw [Finset.card_biUnion hdisj_fin, Finset.sum_congr rfl hpair_card, Finset.sum_const,
          smul_eq_mul, List.toFinset_card_of_nodup hnd, mul_comm]
    have hZ_ind : ∀ u ∈ Z, ∀ v ∈ Z, ¬ H₀.Adj u v := by
      intro u hu v hv hadj
      rcases Finset.mem_biUnion.mp hu with ⟨K₁, hK₁, hu₁⟩
      rcases Finset.mem_biUnion.mp hv with ⟨K₂, hK₂, hv₂⟩
      have hK₁m := List.mem_toFinset.mp hK₁
      have hK₂m := List.mem_toFinset.mp hK₂
      have hu_int : ∀ x, H₀.Adj u x → x ∈ K₁ := by
        simp only [pairOf, dif_pos hK₁m, Finset.mem_insert, Finset.mem_singleton] at hu₁
        have h := exists_two_nonadj_interior_D3 (hcomp K₁ hK₁m)
        rcases hu₁ with rfl | rfl
        · exact h.choose_spec.2.choose_spec.2.2.2.1
        · exact h.choose_spec.2.choose_spec.2.2.2.2
      have hvK₁ : v ∈ K₁ := hu_int v hadj
      have hvK₂ : v ∈ K₂ := hpair_sub K₂ hK₂ hv₂
      by_cases hEq : K₁ = K₂
      · subst hEq
        simp only [pairOf, dif_pos hK₁m, Finset.mem_insert, Finset.mem_singleton] at hu₁ hv₂
        have h := exists_two_nonadj_interior_D3 (hcomp K₁ hK₁m)
        have hna := h.choose_spec.2.choose_spec.2.2.1
        rcases hu₁ with rfl | rfl <;> rcases hv₂ with rfl | rfl
        · exact H₀.loopless.irrefl _ hadj
        · exact hna hadj
        · exact hna hadj.symm
        · exact H₀.loopless.irrefl _ hadj
      · exact Finset.disjoint_left.mp
          (hdisj.forall hK₁m hK₂m hEq) hvK₁ hvK₂
    have hZ_deg : ∀ v ∈ Z, H₀.degree v = 3 := fun v hv => by
      rcases Finset.mem_biUnion.mp hv with ⟨K, hK, hvK⟩
      exact (hcomp K (List.mem_toFinset.mp hK)).hdeg_G v (hpair_sub K hK hvK)
    have he_eq := edgeSet_ncard_indep_delete H₀ Z hZ_ind hZ_deg
    set H_rem := deleteVertsEdges H₀ Z
    set S_rem := finsetAdd S₀ (Finset.range (Z.card + 1))
    have hS_rem : ∀ x ∈ S_rem, x ≤ d₀ + Z.card := fun x hx => by
      rcases mem_finsetAdd_iff.mp hx with ⟨a, ha, b, hb, rfl⟩
      have := hS₀ a ha; have := Finset.mem_range.mp hb; omega
    have hH_rem_arr : ArrowsFam H_rem (shiftFam n m (d₀ + Z.card) S_rem k) :=
      arrowsFam_shiftFam_deleteVertsEdges hn hm hS₀ hH₀ Z
    have hL_rem : targetLFam (shiftFam n m (d₀ + Z.card) S_rem k) < L_bound :=
      lt_of_le_of_lt (targetLFam_shiftFam_full_shift_le hn hm hS₀ Z.card) hLlt
    have he_rem : ∑ h ∈ Finset.Icc 1 2, layerW (shiftFam n m (d₀ + Z.card) S_rem k) h ≤ H_rem.edgeSet.ncard :=
      le_trans (sum_layerW_Icc_le_targetLFam (isValidFam_shiftFam hn hm (d₀ + Z.card) S_rem k) 2)
        (hIH le_rfl hn hm hS_rem hH_rem_arr hL_rem)
    have hdrop : ∑ h ∈ Finset.Icc 1 2, layerW (shiftFam n m d₀ S₀ k) h ≤
        2 * Z.card + ∑ h ∈ Finset.Icc 1 2, layerW (shiftFam n m (d₀ + Z.card) S_rem k) h := by
      calc ∑ h ∈ Finset.Icc 1 2, layerW (shiftFam n m d₀ S₀ k) h
          ≤ ∑ h ∈ Finset.Icc 1 2, (Z.card + layerW (shiftFam n m (d₀ + Z.card) S_rem k) h) :=
            Finset.sum_le_sum (fun h hh => layerW_shiftFam_drop_card_le hn hm hS₀ (Finset.mem_Icc.mp hh).1 Z.card)
        _ = 2 * Z.card + ∑ h ∈ Finset.Icc 1 2, layerW (shiftFam n m (d₀ + Z.card) S_rem k) h := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
    omega
theorem degree_peel_sum_double_tau_M2_skip {N D s L_bound α₂ β₂ : ℕ}
    (hs5 : 5 ≤ s) (_hsD : s ≤ D) (hsum2 : α₂ + β₂ = 3)
    {H : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d' k : ℕ}
    {S' : Finset ℕ} (hS' : ∀ x ∈ S', x ≤ d')
    (hH : ArrowsFam H (shiftFam n m d' S' k))
    (hIH : IH_shift_le k L_bound)
    (hLlt : targetLFam (shiftFam n m d' S' k) < L_bound)
    (αf βf : ℕ → ℕ)
    (hzo : ∀ h ∈ Finset.Icc 5 (s - 1),
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h))))
    (hhi : ∀ h ∈ Finset.Icc (s + 1) D, αf h + βf h = h - 1) :
    (∑ h ∈ Finset.Icc 1 2, layerW (shiftFam n m d' S' k) h) + 2 * tauAB H α₂ β₂ +
      (∑ h ∈ Finset.Icc 5 (s - 1), tauAB H (αf h) (βf h)) +
      (∑ h ∈ Finset.Icc (s + 1) D, tauAB H (αf h) (βf h)) ≤ H.edgeSet.ncard := by
  have base (G : SimpleGraph (Fin N)) d S (hdeg : ∀ v, G.degree v ≤ 3) (hs : ∀ x ∈ S, x ≤ d)
      (arr : ArrowsFam G (shiftFam n m d S k)) (small : targetLFam (shiftFam n m d S k) < L_bound) :
      (∑ h ∈ Icc 1 2, layerW (shiftFam n m d S k) h) + 2 * tauAB G α₂ β₂ ≤ G.edgeSet.ncard := by
    by_cases hα0 : α₂ = 0
    · have h0 : tauAB G α₂ β₂ = 0 := tauAB_eq_zero_of_hasABColoring
        (hasABColoring_zeroOffset (fun v => by have := hdeg v; omega) (Or.inl hα0))
      rw [h0, mul_zero, add_zero]
      exact le_trans (sum_layerW_Icc_le_targetLFam (isValidFam_shiftFam hn hm d S k) 2)
        (hIH le_rfl hn hm hs arr small)
    · by_cases hβ0 : β₂ = 0
      · have h0 : tauAB G α₂ β₂ = 0 := tauAB_eq_zero_of_hasABColoring
          (hasABColoring_zeroOffset (fun v => by have := hdeg v; omega) (Or.inr (Or.inl hβ0)))
        rw [h0, mul_zero, add_zero]
        exact le_trans (sum_layerW_Icc_le_targetLFam (isValidFam_shiftFam hn hm d S k) 2)
          (hIH le_rfl hn hm hs arr small)
      · have hcases : (α₂ = 1 ∧ β₂ = 2) ∨ (α₂ = 2 ∧ β₂ = 1) := by omega
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact double_tau_M2_base hdeg hn hm hs arr hIH small
        · rw [tauAB_comm]; exact double_tau_M2_base hdeg hn hm hs arr hIH small
  have bound := degree_peel_with_tail (M := 3) (q := 4) (slack := 0) hn hm
    (Icc 1 2) (fun _ hh => (mem_Icc.mp hh).1) (List.replicate 2 (α₂, β₂)) (by simp [Nat.card_Icc])
    (by decide) le_rfl (fun _ => hs5) αf βf hzo hhi
    (fun G d S deg hs arr small => by simpa [two_mul] using base G d S deg hs arr small) hS' hH hLlt
  simpa [two_mul] using bound
theorem degree_peel_sum_double_tau_M2_zero {N D L_bound α₂ β₂ : ℕ}
    (_hD4 : 4 ≤ D) (hsum2 : α₂ + β₂ = 3)
    {H : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d' k : ℕ}
    {S' : Finset ℕ} (hS' : ∀ x ∈ S', x ≤ d')
    (hH : ArrowsFam H (shiftFam n m d' S' k))
    (hIH : IH_shift_le k L_bound)
    (hLlt : targetLFam (shiftFam n m d' S' k) < L_bound)
    (αf βf : ℕ → ℕ)
    (hzo : ∀ h ∈ Finset.Icc 5 D,
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h)))) :
    (∑ h ∈ Finset.Icc 1 2, layerW (shiftFam n m d' S' k) h) + 2 * tauAB H α₂ β₂ +
      (∑ h ∈ Finset.Icc 5 D, tauAB H (αf h) (βf h)) ≤ H.edgeSet.ncard := by
  have bound := degree_peel_sum_double_tau_M2_skip (D := D + 1) (s := D + 1)
    (by omega) le_rfl hsum2 hn hm hS' hH hIH hLlt αf βf
    (by simpa using hzo) (by simp)
  simpa using bound
end Erdos561
end Mod138
section Mod139
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
def HasFitBdry (ctx : CaseIICtx) : Prop :=
  ∃ h ∈ ctx.T, ¬ IsZOCovered ctx h ∧ ∃ w : TrappedWitness ctx h,
    (w.u = 1 ∧ excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card) ∨
    (w.v = 1 ∧ excessSum w.b' + 2 * w.b'.length ≤ w.K_star.card)
lemma u1_witness_isZOCovered (ctx : CaseIICtx) (hnoFB : ¬ HasFitBdry ctx) {h : ℕ}
    (w : TrappedWitness ctx h) (hu1 : w.u = 1) :
    IsZOCovered ctx h := by
  by_contra hnotZO
  have hnotfit : ¬ (excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card) := fun hfit =>
    hnoFB ⟨h, w.hhT, hnotZO, w, Or.inl ⟨hu1, hfit⟩⟩
  push Not at hnotfit
  have ⟨hh2, _⟩ := w.hh_bounds
  have ⟨hsub, hdef⟩ := w.hWh_sub_Δ
  have hKcard := w.hK_card
  have hv_eq : w.v = h := by have := w.huv; omega
  have hx_len : w.x_u = w.a'.length := by
    dsimp only [TrappedWitness.x_u]; rw [hu1, countGe_eq_card_fin]
    have hall : Finset.univ.filter (fun i : Fin w.a'.length => 1 ≤ w.a'[i]) = Finset.univ :=
      Finset.filter_eq_self.mpr (fun i _ => w.ha'.2.1 _ (List.getElem_mem _))
    rw [hall, Finset.card_univ, Fintype.card_fin]
  have hy_eq : countGe w.b' h = w.y_v := by dsimp only [TrappedWitness.y_v]; rw [hv_eq]
  have hy_pos : 1 ≤ countGe w.b' h := by
    rw [hy_eq]; have := w.hyv_lo; dsimp only [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂]; omega
  have hu43 := caseII_u43_m_obstruction_symm w.ha w.hb w.hArr w.hK w.hKs₁ hh2 hy_pos hnotfit
  change w.a'.length + countGe w.b' h ≤ starPackCap w.a' w.K_star.card + 1 + tauAB ctx.H 0 (h - 1) at hu43
  rw [hKcard] at hu43
  have hcap : starPackCap w.a' (2 * w.w_star + 1) ≤ w.w_star := starPackCap_le_half w.ha' w.w_star
  exact hnotZO ⟨0, h - 1, by omega, Or.inl rfl, by omega⟩
lemma v1_witness_isZOCovered (ctx : CaseIICtx) (hnoFB : ¬ HasFitBdry ctx) {h : ℕ}
    (w : TrappedWitness ctx h) (hv1 : w.v = 1) :
    IsZOCovered ctx h := by
  by_contra hnotZO
  have hnotfit : ¬ (excessSum w.b' + 2 * w.b'.length ≤ w.K_star.card) := fun hfit =>
    hnoFB ⟨h, w.hhT, hnotZO, w, Or.inr ⟨hv1, hfit⟩⟩
  push Not at hnotfit
  have ⟨hh2, _⟩ := w.hh_bounds
  have ⟨hsub, hdef⟩ := w.hWh_sub_Δ
  have hKcard := w.hK_card
  have hu_eq : w.u = h := by have := w.huv; omega
  have hy_len : w.y_v = w.b'.length := by
    dsimp only [TrappedWitness.y_v]; rw [hv1, countGe_eq_card_fin]
    have hall : Finset.univ.filter (fun i : Fin w.b'.length => 1 ≤ w.b'[i]) = Finset.univ :=
      Finset.filter_eq_self.mpr (fun i _ => w.hb'.2.1 _ (List.getElem_mem _))
    rw [hall, Finset.card_univ, Fintype.card_fin]
  have hx_eq : countGe w.a' h = w.x_u := by dsimp only [TrappedWitness.x_u]; rw [hu_eq]
  have hx_pos : 1 ≤ countGe w.a' h := by
    rw [hx_eq]; have := w.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁]; omega
  have hu43 := u43_m_obstruction_right w.ha w.hb w.hArr w.hK w.hKs₁ hh2 hx_pos hnotfit
  change countGe w.a' h + w.b'.length ≤ starPackCap w.b' w.K_star.card + 1 + tauAB ctx.H (h - 1) 0 at hu43
  rw [hKcard] at hu43
  have hcap : starPackCap w.b' (2 * w.w_star + 1) ≤ w.w_star := starPackCap_le_half w.hb' w.w_star
  exact hnotZO ⟨h - 1, 0, by omega, Or.inr (Or.inl rfl), by omega⟩
lemma trig_all_hasTauBound (ctx : CaseIICtx) (hnoFB : ¬ HasFitBdry ctx) {h : ℕ}
    (hh : h ∈ Finset.Icc 2 ctx.D) : HasTauBound ctx h := by
  by_cases hhT : h ∈ ctx.T
  · by_cases hzo : IsZOCovered ctx h
    · rcases hzo with ⟨α, β, hsum, _, hle⟩; exact ⟨α, β, hsum, hle⟩
    · match hcl : classify_trapped ctx hhT with
      | .fitBdryBlue w hu1 hfit => exact absurd ⟨h, hhT, hzo, w, Or.inl ⟨hu1, hfit⟩⟩ hnoFB
      | .fitBdryRed w hv1 hfit => exact absurd ⟨h, hhT, hzo, w, Or.inr ⟨hv1, hfit⟩⟩ hnoFB
      | .zeroOffset α β hsum _ hle _ => exact ⟨α, β, hsum, hle⟩
      | .packTrig w hu2 hv2 htau =>
        have ⟨hsub, hdef⟩ := w.hWh_sub_Δ
        exact ⟨w.u - 1, w.v - 1, by have := w.huv; omega, by rcases htau with h1 | h1 <;> omega⟩
      | .noTrig w hu2 hv2 _ _ =>
        exact ⟨w.u - 1, w.v - 1, by have := w.huv; omega, noTrig_layerW_le_add_tauAB ctx hhT w hu2 hv2⟩
  · exact untrapped_hasTauBound ctx hh hhT
lemma trappedWitness_to_UV {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h) :
    ∃ x ∈ ctx.S, ∃ c ≤ ctx.k,
      w.a = dropSeqIter (ctx.n.drop x) c ∧
      w.b = dropSeqIter (ctx.m.drop (ctx.d - x)) (ctx.k - c) ∧
      w.x_u = countGe ctx.n (w.u + c) - (x + w.W₁) ∧
      w.y_v = countGe ctx.m (w.v + (ctx.k - c)) - (ctx.d - x + w.W₂ + ctx.X.card) ∧
      x + w.W₁ + w.x_u = countGe ctx.n (w.u + c) ∧
      ctx.d - x + w.W₂ + ctx.X.card + w.y_v = countGe ctx.m (w.v + (ctx.k - c)) := by
  obtain ⟨_, x, hxS, c, hc, ha_eq, hb_eq⟩ := mem_shiftFam_iff.mp w.hmem
  dsimp only at ha_eq hb_eq
  have hx_u : w.x_u = countGe ctx.n (w.u + c) - (x + w.W₁) := by
    dsimp only [TrappedWitness.x_u, TrappedWitness.a']
    rw [ha_eq, ns_countGe_drop_antitone (by rw [← ha_eq]; exact w.ha.2.2),
      caseII_countGe_dropSeqIter _ c w.u w.hu1, ns_countGe_drop_antitone ctx.hn.2.2]
    omega
  have hy_v : w.y_v = countGe ctx.m (w.v + (ctx.k - c)) - (ctx.d - x + w.W₂ + ctx.X.card) := by
    dsimp only [TrappedWitness.y_v, TrappedWitness.b']
    rw [hb_eq, ns_countGe_drop_antitone (by rw [← hb_eq]; exact w.hb.2.2),
      caseII_countGe_dropSeqIter _ (ctx.k - c) w.v w.hv1, ns_countGe_drop_antitone ctx.hm.2.2]
    omega
  have hxu_pos : 1 ≤ w.x_u := by have := w.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁]; omega
  have hyv_pos : 1 ≤ w.y_v := by have := w.hyv_lo; dsimp only [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂]; omega
  exact ⟨x, hxS, c, hc, ha_eq, hb_eq, hx_u, hy_v, by omega, by omega⟩
lemma sum_Icc_split_skip (f : ℕ → ℕ) {M s D : ℕ} (hM1 : 1 ≤ M) (hMs : M + 1 ≤ s) (hsD : s ≤ D) :
    ∑ h ∈ Finset.Icc 1 D, f h =
      (∑ h ∈ Finset.Icc 1 M, f h) + (∑ h ∈ Finset.Icc (M + 1) (s - 1), f h) +
      f s + (∑ h ∈ Finset.Icc (s + 1) D, f h) := by
  have h1 : Finset.Icc 1 D = Finset.Icc 1 M ∪ Finset.Icc (M + 1) D := by
    ext h; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hd1 : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) D) := by
    rw [Finset.disjoint_left]; intro h h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  have h2 : Finset.Icc (M + 1) D = Finset.Icc (M + 1) (s - 1) ∪ insert s (Finset.Icc (s + 1) D) := by
    ext h; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert]; omega
  have hd2 : Disjoint (Finset.Icc (M + 1) (s - 1)) (insert s (Finset.Icc (s + 1) D)) := by
    rw [Finset.disjoint_left]; intro h h1 h2
    simp only [Finset.mem_Icc, Finset.mem_insert] at h1 h2; omega
  have hd3 : s ∉ Finset.Icc (s + 1) D := by simp only [Finset.mem_Icc]; omega
  rw [h1, Finset.sum_union hd1, h2, Finset.sum_union hd2, Finset.sum_insert hd3]; ring
theorem trig_close_skip_one (ctx : CaseIICtx) {M s : ℕ}
    (hM1 : 1 ≤ M) (hMs : M + 1 ≤ s) (hsD : s ≤ ctx.D)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (αf βf : ℕ → ℕ) (surp : ℕ → ℕ)
    (hzo : ∀ h ∈ Finset.Icc (M + 1) (s - 1),
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h))) ∧
      layerW ctx.F h + surp h ≤ ctx.Δ + tauAB ctx.H (αf h) (βf h))
    (hhi : ∀ h ∈ Finset.Icc (s + 1) ctx.D,
      αf h + βf h = h - 1 ∧
      layerW ctx.F h + surp h ≤ ctx.Δ + tauAB ctx.H (αf h) (βf h))
    (hpay : layerW ctx.F s ≤ ctx.Δ +
      (∑ h ∈ Finset.Icc (M + 1) (s - 1), surp h) +
      (∑ h ∈ Finset.Icc (s + 1) ctx.D, surp h) + ctx.Bonus) : ctx.Goal := by
  have hpeel := degree_peel_sum_skip_one hM1 hMs hsD ctx.hn ctx.hm ctx.hS' ctx.hH_arr ctx.hIH
    ctx.hF'_lt αf βf (fun h hh => ⟨(hzo h hh).1, (hzo h hh).2.1⟩) (fun h hh => (hhi h hh).1)
  change (∑ h ∈ Finset.Icc 1 M, layerW ctx.F' h) + _ + _ ≤ ctx.H.edgeSet.ncard at hpeel
  have hsum_low : ∑ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤
      M * ctx.Δ + ∑ h ∈ Finset.Icc 1 M, layerW ctx.F' h := by
    calc ∑ h ∈ Finset.Icc 1 M, layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc 1 M, (ctx.Δ + layerW ctx.F' h) := Finset.sum_le_sum hlow
      _ = M * ctx.Δ + ∑ h ∈ Finset.Icc 1 M, layerW ctx.F' h := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  have hsum_zo : (∑ h ∈ Finset.Icc (M + 1) (s - 1), layerW ctx.F h) +
      (∑ h ∈ Finset.Icc (M + 1) (s - 1), surp h) ≤
      (s - 1 - M) * ctx.Δ + ∑ h ∈ Finset.Icc (M + 1) (s - 1), tauAB ctx.H (αf h) (βf h) := by
    rw [← Finset.sum_add_distrib]
    calc ∑ h ∈ Finset.Icc (M + 1) (s - 1), (layerW ctx.F h + surp h)
        ≤ ∑ h ∈ Finset.Icc (M + 1) (s - 1), (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => (hzo h hh).2.2)
      _ = (s - 1 - M) * ctx.Δ + ∑ h ∈ Finset.Icc (M + 1) (s - 1), tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : s - 1 + 1 - (M + 1) = s - 1 - M := by omega
          rw [this]
  have hsum_hi : (∑ h ∈ Finset.Icc (s + 1) ctx.D, layerW ctx.F h) +
      (∑ h ∈ Finset.Icc (s + 1) ctx.D, surp h) ≤
      (ctx.D - s) * ctx.Δ + ∑ h ∈ Finset.Icc (s + 1) ctx.D, tauAB ctx.H (αf h) (βf h) := by
    rw [← Finset.sum_add_distrib]
    calc ∑ h ∈ Finset.Icc (s + 1) ctx.D, (layerW ctx.F h + surp h)
        ≤ ∑ h ∈ Finset.Icc (s + 1) ctx.D, (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => (hhi h hh).2)
      _ = (ctx.D - s) * ctx.Δ + ∑ h ∈ Finset.Icc (s + 1) ctx.D, tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : ctx.D + 1 - (s + 1) = ctx.D - s := by omega
          rw [this]
  have hsplit := sum_Icc_split_skip (fun h => layerW ctx.F h) hM1 hMs hsD
  have hΔ_sum : M * ctx.Δ + (s - 1 - M) * ctx.Δ + ctx.Δ + (ctx.D - s) * ctx.Δ = ctx.D * ctx.Δ := by
    have : M + (s - 1 - M) + 1 + (ctx.D - s) = ctx.D := by omega
    calc M * ctx.Δ + (s - 1 - M) * ctx.Δ + ctx.Δ + (ctx.D - s) * ctx.Δ
        = (M + (s - 1 - M) + 1 + (ctx.D - s)) * ctx.Δ := by ring
      _ = ctx.D * ctx.Δ := by rw [this]
  have he : ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := ctx.he_tot
  have hbon : ctx.need + ctx.Bonus = ctx.E_const := by
    have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
  unfold CaseIICtx.Goal
  omega
end Erdos561
end Mod139
section Mod140
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma isZOCovered_swap_iff (ctx : CaseIICtx) (h : ℕ) :
    IsZOCovered ctx.swap h ↔ IsZOCovered ctx h := by
  have hF_sw : ctx.swap.F = ctx.F.image Prod.swap := shiftFam_swap ctx.hS
  have hW_sw : layerW ctx.swap.F h = layerW ctx.F h := by
    rw [hF_sw, layerW_image_swap]
  constructor
  · rintro ⟨α, β, hsum, hzo, hle⟩
    refine ⟨β, α, by omega, ?_, ?_⟩
    · rcases hzo with h0 | h0 | ⟨h1, h2⟩
      · exact Or.inr (Or.inl h0)
      · exact Or.inl h0
      · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · have hle' : layerW ctx.F h ≤ ctx.Δ + tauAB ctx.H α β := by
        rw [← hW_sw]; exact hle
      rw [tauAB_swap ctx.H β α]; exact hle'
  · rintro ⟨α, β, hsum, hzo, hle⟩
    refine ⟨β, α, by omega, ?_, ?_⟩
    · rcases hzo with h0 | h0 | ⟨h1, h2⟩
      · exact Or.inr (Or.inl h0)
      · exact Or.inl h0
      · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · change layerW ctx.swap.F h ≤ ctx.Δ + tauAB ctx.H β α
      rw [hW_sw, tauAB_swap ctx.H β α]; exact hle
lemma swap_layerW_F' (ctx : CaseIICtx) (j : ℕ) :
    layerW ctx.swap.F' j = layerW ctx.F' j := by
  have hS'_sw : ctx.swap.S' = ctx.S'.image (fun z => (ctx.d + ctx.Δ) - z) := by
    ext z
    simp only [CaseIICtx.S', mem_finsetAdd_iff, Finset.mem_image, CaseIICtx.swap]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, b, hb, rfl⟩
      have hx_le := ctx.hS x hx
      have hb_le := achievableSet_le_delta ctx.hnd hb
      have hsym := CaseIICtx.caseII_achievableSet_symm ctx.hnd ctx.X hb
      refine ⟨x + (ctx.Δ - b), ⟨x, hx, ctx.Δ - b, hsym, rfl⟩, ?_⟩
      dsimp only [CaseIICtx.Δ] at hb_le ⊢; omega
    · rintro ⟨_, ⟨x, hx, b, hb, rfl⟩, rfl⟩
      have hx_le := ctx.hS x hx
      have hb_le := achievableSet_le_delta ctx.hnd hb
      have hsym := CaseIICtx.caseII_achievableSet_symm ctx.hnd ctx.X hb
      refine ⟨ctx.d - x, ⟨x, hx, rfl⟩, ctx.Δ - b, hsym, ?_⟩
      dsimp only [CaseIICtx.Δ] at hb_le ⊢; omega
  have hF'_sw : ctx.swap.F' = ctx.F'.image Prod.swap := by
    change shiftFam ctx.m ctx.n (ctx.d + ctx.Δ) ctx.swap.S' ctx.k =
      (shiftFam ctx.n ctx.m (ctx.d + ctx.Δ) ctx.S' ctx.k).image Prod.swap
    rw [hS'_sw]; exact shiftFam_swap ctx.hS'
  rw [hF'_sw, layerW_image_swap]
theorem trappedWitness_swap_blue {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h)
    (hv1 : w.v = 1) (hnotZO : ¬ IsZOCovered ctx h) :
    ∃ w_sw : TrappedWitness ctx.swap h,
      w_sw.u = 1 ∧
      excessSum w_sw.a' + 2 * w_sw.a'.length ≤ w_sw.K_star.card ∧
      ¬ IsZOCovered ctx.swap h := by
  have hF_sw : ctx.swap.F = ctx.F.image Prod.swap := shiftFam_swap ctx.hS
  have hW_sw : layerW ctx.swap.F h = layerW ctx.F h := by
    rw [hF_sw, layerW_image_swap]
  have hW'_sw : layerW ctx.swap.F' h = layerW ctx.F' h := swap_layerW_F' ctx h
  have hT_sw : ctx.swap.T = ctx.T := by
    ext j
    simp only [CaseIICtx.T, mem_trappedLayers_iff]
    have h1 : layerW ctx.swap.F j = layerW ctx.F j := by rw [hF_sw, layerW_image_swap]
    have h2 : layerW ctx.swap.F' j = layerW ctx.F' j := swap_layerW_F' ctx j
    rw [h1, h2]; rfl
  set Ks₁_sw := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
  have hKs₁_sw_sub : Ks₁_sw ⊆ ctx.Ks.toFinset.erase w.K_star := Finset.sdiff_subset
  have hKs₂_sw_eq : (ctx.Ks.toFinset.erase w.K_star) \ Ks₁_sw = w.Ks₁ := by
    ext K; simp only [Ks₁_sw, Finset.mem_sdiff]
    constructor
    · rintro ⟨h1, h2⟩; by_contra hnot; exact h2 ⟨h1, hnot⟩
    · intro h1; exact ⟨w.hKs₁ h1, fun h => h.2 h1⟩
  have hsum_sw : (∑ K ∈ Ks₁_sw, K.card / 2) + w.K_star.card / 2 +
      (∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ Ks₁_sw, K.card / 2) + ctx.X.card = ctx.swap.Δ := by
    rw [hKs₂_sw_eq]; have := w.hsumΔ; dsimp only [CaseIICtx.swap, CaseIICtx.Δ, Ks₁_sw] at *; omega
  have hxb_eq : countGe (w.b.drop (∑ K ∈ Ks₁_sw, K.card / 2)) 1 =
      w.y_v + ctx.X.card := by
    have h2 : w.y_v = (w.b.drop (w.W₂ + ctx.X.card)).length := by
      dsimp only [TrappedWitness.y_v, TrappedWitness.b']
      rw [hv1]; exact countGe_one_eq_length w.hb'
    have h3 : 2 ≤ (w.b.drop (w.W₂ + ctx.X.card)).length := by
      have := w.hyv_lo; dsimp only [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂] at h2 ⊢; omega
    rw [List.length_drop] at h3
    have hlen_pos : 1 ≤ (w.b.drop (∑ K ∈ Ks₁_sw, K.card / 2)).length := by
      rw [List.length_drop]; dsimp only [TrappedWitness.W₂, Ks₁_sw] at *; omega
    have h1 : countGe (w.b.drop (∑ K ∈ Ks₁_sw, K.card / 2)) 1 =
        (w.b.drop (∑ K ∈ Ks₁_sw, K.card / 2)).length :=
      countGe_one_eq_length (isValidSeq_drop w.hb _ (by rw [List.length_drop] at hlen_pos; omega))
    rw [h1, h2, List.length_drop, List.length_drop]
    dsimp only [TrappedWitness.W₂, Ks₁_sw] at *; omega
  have hya_eq : countGe (w.a.drop ((∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ Ks₁_sw, K.card / 2) + ctx.X.card)) w.u =
      w.x_u - ctx.X.card := by
    rw [hKs₂_sw_eq]
    have hdrop : w.a.drop ((∑ K ∈ w.Ks₁, K.card / 2) + ctx.X.card) = w.a'.drop ctx.X.card := by
      dsimp only [TrappedWitness.a', TrappedWitness.W₁]; rw [List.drop_drop]
    rw [hdrop, ns_countGe_drop_antitone w.ha'.2.2]; rfl
  have hxu_lo_w : ctx.X.card + 2 ≤ w.x_u := w.hxu_lo
  have hxu_hi_w : w.x_u ≤ w.K_star.card / 2 := w.hxu_hi
  have hyv_lo_w : 2 ≤ w.y_v := w.hyv_lo
  have hyv_hi_w : w.y_v ≤ w.K_star.card / 2 - ctx.X.card := w.hyv_hi
  have hsum_xy : (w.y_v + ctx.X.card) + (w.x_u - ctx.X.card) = w.x_u + w.y_v := by omega
  let w_sw : TrappedWitness ctx.swap h :=
    { hhT := hT_sw ▸ w.hhT
      a := w.b
      b := w.a
      hmem := by rw [hF_sw]; exact Finset.mem_image.mpr ⟨(w.a, w.b), w.hmem, rfl⟩
      u := 1
      v := w.u
      hu1 := le_rfl
      hv1 := w.hu1
      huv := by have := w.huv; omega
      K_star := w.K_star
      hK := w.hK
      Ks₁ := Ks₁_sw
      hKs₁ := hKs₁_sw_sub
      hsumΔ := hsum_sw
      hxu_lo := by
        change ctx.X.card + 2 ≤ countGe (w.b.drop (∑ K ∈ Ks₁_sw, K.card / 2)) 1
        rw [hxb_eq]; omega
      hxu_hi := by
        change countGe (w.b.drop (∑ K ∈ Ks₁_sw, K.card / 2)) 1 ≤ w.K_star.card / 2
        rw [hxb_eq]; omega
      hyv_lo := by
        change 2 ≤ countGe (w.a.drop ((∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ Ks₁_sw, K.card / 2) + ctx.X.card)) w.u
        rw [hya_eq]; omega
      hyv_hi := by
        change countGe (w.a.drop ((∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ Ks₁_sw, K.card / 2) + ctx.X.card)) w.u ≤
          w.K_star.card / 2 - ctx.X.card
        rw [hya_eq]; omega
      hWh := by
        change layerW ctx.swap.F h =
          ((∑ K ∈ Ks₁_sw, K.card / 2) +
            (∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ Ks₁_sw, K.card / 2) + ctx.X.card) +
          (countGe (w.b.drop (∑ K ∈ Ks₁_sw, K.card / 2)) 1 +
           countGe (w.a.drop ((∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ Ks₁_sw, K.card / 2) + ctx.X.card)) w.u - 1)
        rw [hW_sw, hxb_eq, hya_eq, hsum_xy, hKs₂_sw_eq]
        have hW := w.hWh
        dsimp only [TrappedWitness.x_u, TrappedWitness.y_v, TrappedWitness.a', TrappedWitness.b',
          TrappedWitness.W₁, TrappedWitness.W₂, Ks₁_sw] at hW ⊢
        omega
      hW'_lt := by
        change layerW ctx.swap.F' h + w.K_star.card / 2 <
          countGe (w.b.drop (∑ K ∈ Ks₁_sw, K.card / 2)) 1 +
            countGe (w.a.drop ((∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ Ks₁_sw, K.card / 2) + ctx.X.card)) w.u - 1
        rw [hW'_sw, hxb_eq, hya_eq, hsum_xy]
        exact w.hW'_lt
      hW'_w := by rw [hW'_sw]; exact w.hW'_w
      hWh_hi := by rw [hW_sw]; exact w.hWh_hi }
  have hnotZO_sw : ¬ IsZOCovered ctx.swap h := fun hzo =>
    hnotZO ((isZOCovered_swap_iff ctx h).mp hzo)
  have hfit_sw : excessSum w_sw.a' + 2 * w_sw.a'.length ≤ w_sw.K_star.card := by
    by_contra hnotfit; push Not at hnotfit
    have ⟨hh2, _⟩ := w_sw.hh_bounds
    have ⟨hsub, hdef⟩ := w_sw.hWh_sub_Δ
    have hKcard := w_sw.hK_card
    have hv_eq : w_sw.v = h := by have := w_sw.huv; dsimp only [w_sw] at *; omega
    have hx_len : w_sw.x_u = w_sw.a'.length := by
      dsimp only [TrappedWitness.x_u]; change countGe w_sw.a' 1 = w_sw.a'.length
      exact countGe_one_eq_length w_sw.ha'
    have hy_eq : countGe w_sw.b' h = w_sw.y_v := by dsimp only [TrappedWitness.y_v]; rw [hv_eq]
    have hy_pos : 1 ≤ countGe w_sw.b' h := by
      rw [hy_eq]; have := w_sw.hyv_lo; dsimp only [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂]; omega
    have hu43 := caseII_u43_m_obstruction_symm w_sw.ha w_sw.hb w_sw.hArr w_sw.hK w_sw.hKs₁ hh2 hy_pos hnotfit
    change w_sw.a'.length + countGe w_sw.b' h ≤ starPackCap w_sw.a' w_sw.K_star.card + 1 + tauAB ctx.swap.H 0 (h - 1) at hu43
    rw [hKcard] at hu43
    have hcap : starPackCap w_sw.a' (2 * w_sw.w_star + 1) ≤ w_sw.w_star := starPackCap_le_half w_sw.ha' w_sw.w_star
    exact hnotZO_sw ⟨0, h - 1, by omega, Or.inl rfl, by omega⟩
  exact ⟨w_sw, rfl, hfit_sw, hnotZO_sw⟩
lemma card_stars_in_H_le_matchingNum {N : ℕ} {G H : SimpleGraph (Fin N)} {b : List ℕ}
    (hb : IsValidSeq b) (c : (starForestL b).Copy G) (J : Finset (Fin b.length))
    (hJ_H : ∀ i ∈ J, ∀ l : Fin b[i], H.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩)) :
    J.card ≤ matchingNum H := by
  let M : SimpleGraph (Fin N) :=
    { Adj := fun x y => ∃ i ∈ J, ∃ hpos : 0 < b[i],
        (x = c ⟨i, 0⟩ ∧ y = c ⟨i, (⟨0, hpos⟩ : Fin b[i]).succ⟩) ∨
        (y = c ⟨i, 0⟩ ∧ x = c ⟨i, (⟨0, hpos⟩ : Fin b[i]).succ⟩)
      symm := ⟨fun _ _ ⟨i, hi, hp, h⟩ => ⟨i, hi, hp, h.symm⟩⟩
      loopless := ⟨fun x ⟨i, _, hp, h⟩ => by
        rcases h with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
        · exact Fin.succ_ne_zero _ (eq_of_heq (Sigma.mk.inj (c.injective h2)).2).symm
        · exact Fin.succ_ne_zero _ (eq_of_heq (Sigma.mk.inj (c.injective h2)).2).symm⟩ }
  have hM_le : M ≤ H := by
    intro x y ⟨i, hi, hp, h⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hJ_H i hi ⟨0, hp⟩
    · exact (hJ_H i hi ⟨0, hp⟩).symm
  have hM_deg : ∀ [DecidableRel M.Adj] (v : Fin N), M.degree v ≤ 1 := by
    intro _ v
    rw [← M.card_neighborFinset_eq_degree, Finset.card_le_one]
    intro y₁ hy₁ y₂ hy₂
    rcases (mem_neighborFinset ..).mp hy₁ with ⟨i₁, hi₁, hp₁, ⟨hv1, rfl⟩ | ⟨rfl, hv1⟩⟩ <;>
    rcases (mem_neighborFinset ..).mp hy₂ with ⟨i₂, hi₂, hp₂, ⟨hv2, rfl⟩ | ⟨rfl, hv2⟩⟩
    · have hi_eq : i₁ = i₂ := (Sigma.mk.inj (c.injective (hv1.symm.trans hv2))).1
      subst hi_eq; rfl
    · exfalso
      have hi_eq : i₁ = i₂ := (Sigma.mk.inj (c.injective (hv1.symm.trans hv2))).1
      subst hi_eq
      have h2 := eq_of_heq (Sigma.ext_iff.mp (c.injective (hv1.symm.trans hv2))).2
      simp [Fin.ext_iff] at h2
    · exfalso
      have hi_eq : i₁ = i₂ := (Sigma.mk.inj (c.injective (hv1.symm.trans hv2))).1
      subst hi_eq
      have h2 := eq_of_heq (Sigma.ext_iff.mp (c.injective (hv1.symm.trans hv2))).2
      simp [Fin.ext_iff] at h2
    · have hi_eq : i₁ = i₂ := (Sigma.mk.inj (c.injective (hv1.symm.trans hv2))).1
      subst hi_eq; rfl
  let f : Fin b.length → Sym2 (Fin N) := fun i =>
    if hp : 0 < b[i] then s(c ⟨i, 0⟩, c ⟨i, (⟨0, hp⟩ : Fin b[i]).succ⟩) else s(c ⟨i, 0⟩, c ⟨i, 0⟩)
  have hf_inj : Set.InjOn f (J : Set (Fin b.length)) := by
    intro i₁ hi₁ i₂ hi₂ heq
    have hp₁ : 0 < b[i₁] := hb.2.1 _ (List.getElem_mem _)
    have hp₂ : 0 < b[i₂] := hb.2.1 _ (List.getElem_mem _)
    simp only [f, dif_pos hp₁, dif_pos hp₂, Sym2.eq_iff] at heq
    rcases heq with ⟨h0, _⟩ | ⟨h0, _⟩
    · exact (Sigma.mk.inj (c.injective h0)).1
    · exact (Sigma.mk.inj (c.injective h0)).1
  have hcard : J.card ≤ M.edgeSet.ncard := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    have hf_sub : J.image f ⊆ M.edgeFinset := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨i, hi, rfl⟩
      have hp : 0 < b[i] := hb.2.1 _ (List.getElem_mem _)
      simp only [f, dif_pos hp, mem_edgeFinset]
      exact ⟨i, hi, hp, Or.inl ⟨rfl, rfl⟩⟩
    exact (Finset.card_image_of_injOn hf_inj).symm ▸ Finset.card_le_card hf_sub
  exact le_trans hcard (le_matchingNum_of_hasMatchingOfSize ⟨M, hM_le, fun v => hM_deg v, rfl⟩)
theorem fitBdry_U_bound_one {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hfit : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card) :
    w.b'.length ≤ (2 * (w.w_star + 1 - w.a'.length) - excessSum w.a') + matchingNum ctx.H := by
  set s := w.a'.length
  set E_a := excessSum w.a'
  set k_U := 2 * (w.w_star + 1 - s) - E_a
  have hKcard := w.hK_card
  have hs_pos : 1 ≤ s := isValidSeq_length_pos w.ha'
  have hk_le : k_U ≤ w.K_star.card := by dsimp only [k_U, s, E_a] at *; omega
  obtain ⟨U, hUK, hUcard⟩ := Finset.exists_subset_card_eq hk_le
  let R₀ : SimpleGraph (Fin ctx.N) := {
    Adj := fun u v => ctx.G.Adj u v ∧ u ∈ w.K_star \ U ∧ v ∈ w.K_star \ U
    symm := ⟨fun _ _ ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
    loopless := ⟨fun x h => ctx.G.loopless.irrefl x h.1⟩
  }
  let R := redKs1_fb ctx.G w.Ks₁ R₀
  have hR_le : R ≤ ctx.G := fun _ _ h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1
  have hnoR : ¬ (starForestL w.a).IsContained R := by
    rintro ⟨cR⟩
    let J_K := Finset.univ.filter (fun i : Fin w.a.length =>
      ∃ K ∈ w.Ks₁, ∃ j : Fin w.a[i], cR ⟨i, 0⟩ ∈ K ∧ cR ⟨i, j.succ⟩ ∈ K)
    have hJK : J_K.card ≤ w.W₁ := card_stars_using_Ks_le_fb cR w.Ks₁
    let J_R := Finset.univ \ J_K
    have hJR_card : s ≤ J_R.card := by
      have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J_K)
      rw [Finset.card_univ, Fintype.card_fin] at hs
      have hlen : s = w.a.length - w.W₁ := List.length_drop ..
      dsimp only [J_R]; omega
    let V_i : Fin w.a.length → Finset (Fin ctx.N) := fun i =>
      (Finset.univ : Finset (Fin (w.a[i] + 1))).image (fun j => cR ⟨i, j⟩)
    have hV_sub : J_R.biUnion V_i ⊆ w.K_star \ U := by
      intro x hx; rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
      rcases Finset.mem_image.mp hxi with ⟨j, _, rfl⟩
      have hpos : 0 < w.a[i] := w.ha.2.1 _ (List.getElem_mem _)
      by_cases hj0 : j.val = 0
      · have hj_eq : j = 0 := Fin.ext hj0; rw [hj_eq]
        let l0 : Fin w.a[i] := ⟨0, hpos⟩
        have hadj : R.Adj (cR ⟨i, 0⟩) (cR ⟨i, l0.succ⟩) :=
          cR.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
        rcases hadj with ⟨_, K, hK, h0, hl⟩ | ⟨_, h0, _⟩
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, l0, h0, hl⟩) (Finset.mem_sdiff.mp hi).2
        · exact h0
      · let l : Fin w.a[i] := ⟨j.val - 1, by omega⟩
        have hj_eq : j = l.succ := Fin.ext (by dsimp [l]; omega)
        rw [hj_eq]
        have hadj : R.Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) :=
          cR.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
        rcases hadj with ⟨_, K, hK, h0, hl⟩ | ⟨_, _, hl⟩
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, l, h0, hl⟩) (Finset.mem_sdiff.mp hi).2
        · exact hl
    have hV_disj : (J_R : Set (Fin w.a.length)).PairwiseDisjoint V_i := by
      intro i₁ _ i₂ _ hne; change Disjoint (V_i i₁) (V_i i₂); rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨j₂, _, heq⟩
      exact hne (Sigma.mk.inj (cR.injective heq)).1.symm
    have hV_card : ∀ i ∈ J_R, (V_i i).card = w.a[i] + 1 := fun i _ => by
      dsimp only [V_i]
      have hinj_j : Function.Injective (fun j : Fin (w.a[i] + 1) => cR ⟨i, j⟩) := fun j₁ j₂ heq =>
        eq_of_heq (Sigma.mk.inj (cR.injective heq)).2
      rw [Finset.card_image_of_injective _ hinj_j, Finset.card_univ, Fintype.card_fin]
    have hsum_JR : ∑ i ∈ J_R, (w.a[i] + 1) ≤ (w.K_star \ U).card := by
      calc ∑ i ∈ J_R, (w.a[i] + 1) = ∑ i ∈ J_R, (V_i i).card :=
            Finset.sum_congr rfl (fun i hi => (hV_card i hi).symm)
        _ = (J_R.biUnion V_i).card := (Finset.card_biUnion hV_disj).symm
        _ ≤ (w.K_star \ U).card := Finset.card_le_card hV_sub
    have hdrop_le : w.a'.sum + s ≤ ∑ i ∈ J_R, (w.a[i] + 1) := by
      have h1 := drop_tail_sum_le_sum_subset w.ha.2.2 J_R
      have h2 : w.a.length - J_R.card ≤ w.W₁ := by
        have hlen : s = w.a.length - w.W₁ := List.length_drop ..
        have := Finset.card_le_univ J_R; rw [Fintype.card_fin] at this; omega
      have h3 : w.a'.sum ≤ (w.a.drop (w.a.length - J_R.card)).sum := by
        dsimp only [TrappedWitness.a']
        have : w.a.drop w.W₁ = (w.a.drop (w.a.length - J_R.card)).drop (w.W₁ - (w.a.length - J_R.card)) := by
          rw [List.drop_drop, Nat.add_sub_of_le h2]
        rw [this]
        have hdrop_sum : ∀ (l : List ℕ) (t : ℕ), (l.drop t).sum ≤ l.sum := fun l t => by
          conv_rhs => rw [← List.take_append_drop t l]
          rw [List.sum_append]; omega
        exact hdrop_sum _ _
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]; omega
    have hcard_sdiff : (w.K_star \ U).card = w.K_star.card - k_U := by
      rw [Finset.card_sdiff_of_subset hUK, hUcard]
    have hsum_eq : w.a'.sum = s + E_a := list_sum_eq_len_add_excessSum w.ha'
    omega
  have hB_copy : (starForestL w.b).IsContained (ctx.G \ R) :=
    (w.hArr R hR_le).resolve_left hnoR
  obtain ⟨cB⟩ := hB_copy
  set Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
  let J_K2 := Finset.univ.filter (fun i : Fin w.b.length =>
    ∃ K ∈ Ks₂, ∃ j : Fin w.b[i], cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, j.succ⟩ ∈ K)
  let J_X := Finset.univ.filter (fun i : Fin w.b.length =>
    ∃ j : Fin (w.b[i] + 1), cB ⟨i, j⟩ ∈ ctx.X)
  have hJK2 : J_K2.card ≤ w.W₂ := card_stars_using_Ks_le_fb cB Ks₂
  have hJX : J_X.card ≤ ctx.X.card :=
    card_stars_hitting_set_le_fb (Fin.pos (cB ⟨⟨0, isValidSeq_length_pos w.hb⟩, 0⟩)) cB J_X ctx.X
      (fun i hi => (Finset.mem_filter.mp hi).2)
  let J_rem := Finset.univ \ (J_K2 ∪ J_X)
  have hJrem_card : w.b'.length ≤ J_rem.card := by
    have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (J_K2 ∪ J_X))
    rw [Finset.card_univ, Fintype.card_fin] at hs
    have hu := Finset.card_union_le J_K2 J_X
    have hlen : w.b'.length = w.b.length - (w.W₂ + ctx.X.card) := List.length_drop ..
    dsimp only [J_rem]; omega
  let J_U := J_rem.filter (fun i => ∃ j : Fin (w.b[i] + 1), cB ⟨i, j⟩ ∈ U)
  let J_H := J_rem \ J_U
  have hJU : J_U.card ≤ k_U := by
    rw [← hUcard]
    exact card_stars_hitting_set_le_fb (Fin.pos (cB ⟨⟨0, isValidSeq_length_pos w.hb⟩, 0⟩)) cB J_U U
      (fun i hi => (Finset.mem_filter.mp hi).2)
  have hJH_adj : ∀ i ∈ J_H, ∀ l : Fin w.b[i], ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := by
    intro i hi l
    have hi_rem := (Finset.mem_sdiff.mp hi).1
    have hnoU : ¬ ∃ j : Fin (w.b[i] + 1), cB ⟨i, j⟩ ∈ U := fun hex =>
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hi_rem, hex⟩)
    have hnoK2 : ¬ ∃ K ∈ Ks₂, ∃ j : Fin w.b[i], cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, j.succ⟩ ∈ K := fun hex =>
      (Finset.mem_sdiff.mp hi_rem).2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex⟩))
    have hnoX : ¬ ∃ j : Fin (w.b[i] + 1), cB ⟨i, j⟩ ∈ ctx.X := fun hex =>
      (Finset.mem_sdiff.mp hi_rem).2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex⟩))
    have hB : (ctx.G \ R).Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) :=
      cB.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
    refine ⟨(delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr ⟨hB.1, fun K hKm hboth => ?_⟩,
      fun h0 => hnoX ⟨0, h0⟩, fun hl => hnoX ⟨l.succ, hl⟩⟩
    by_cases hKe : K = w.K_star
    · subst hKe
      exact hB.2 (Or.inr ⟨hB.1, Finset.mem_sdiff.mpr ⟨hboth.1, fun h0 => hnoU ⟨0, h0⟩⟩,
        Finset.mem_sdiff.mpr ⟨hboth.2, fun hl => hnoU ⟨l.succ, hl⟩⟩⟩)
    · have hKer : K ∈ ctx.Ks.toFinset.erase w.K_star :=
        Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hKm⟩
      by_cases h1 : K ∈ w.Ks₁
      · exact hB.2 (Or.inl ⟨hB.1, K, h1, hboth.1, hboth.2⟩)
      · exact hnoK2 ⟨K, Finset.mem_sdiff.mpr ⟨hKer, h1⟩, l, hboth.1, hboth.2⟩
  have hJH : J_H.card ≤ matchingNum ctx.H := card_stars_in_H_le_matchingNum w.hb cB J_H hJH_adj
  have hpart := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun i : Fin w.b.length =>
    ∃ j : Fin (w.b[i] + 1), cB ⟨i, j⟩ ∈ U) J_rem)
  change J_H.card + J_U.card = J_rem.card at hpart
  omega
lemma fitBdry_Ea_lt_c {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hu1 : w.u = 1) (hfit : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hnotZO : ¬ IsZOCovered ctx h₀) :
    excessSum w.a' < w.w_star + 1 - w.a'.length := by
  have ⟨hh2, _⟩ := w.hh_bounds
  have ⟨hsub, hdef⟩ := w.hWh_sub_Δ
  have hv_eq : w.v = h₀ := by have := w.huv; omega
  have hx_len : w.x_u = w.a'.length := by
    dsimp only [TrappedWitness.x_u]; rw [hu1]; exact countGe_one_eq_length w.ha'
  have hy_eq : w.y_v = countGe w.b' h₀ := by dsimp only [TrappedWitness.y_v]; rw [hv_eq]
  have hU := fitBdry_U_bound w hfit hh2
  by_contra hge; push Not at hge
  have hle_tau : layerW ctx.F h₀ ≤ ctx.Δ + tauAB ctx.H 0 (h₀ - 1) := by
    have hKcard := w.hK_card
    have hs_le : w.a'.length ≤ w.w_star := by dsimp only [TrappedWitness.w_star]; omega
    omega
  exact hnotZO ⟨0, h₀ - 1, by omega, Or.inl rfl, hle_tau⟩
end Erdos561
end Mod140
