import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Intervals
import Conjectures.Erdos.P561.M08
import Conjectures.Erdos.P561.M09
import Conjectures.Erdos.P561.M15
import Conjectures.Erdos.P561.M23
import Conjectures.Erdos.P561.M24
/- Adapted from github.com/rleshner/erdos-561 (1abd4cd12c3782d22916dbf41f4dfaf26c8f4cbc), MIT License, Copyright (c) 2026 Robert Leshner. -/
section Mod125
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
noncomputable section
private lemma card_crossEdges_sum_disj_le {N : ℕ} (G : SimpleGraph (Fin N))
    (S T : Finset (Fin N)) (Cs : Finset (Finset (Fin N)))
    (_hST : Disjoint S T)
    (hCs_sub : ∀ C ∈ Cs, C ⊆ Finset.univ \ (S ∪ T))
    (hCs_disj : (Cs : Set (Finset (Fin N))).PairwiseDisjoint id) :
    (∑ C ∈ Cs, (crossEdges G C S).card) + (crossEdges G S T).card ≤ ∑ v ∈ S, G.degree v := by
  have h1 : ∀ C ∈ Cs, (crossEdges G C S).card = ∑ v ∈ S, (C.filter (G.Adj v)).card := fun C _ => by
    rw [crossEdges_symm, card_crossEdges_eq_sum]
  have h2 : (crossEdges G S T).card = ∑ v ∈ S, (T.filter (G.Adj v)).card :=
    card_crossEdges_eq_sum G S T
  rw [Finset.sum_congr rfl h1, h2, Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun v hv => ?_)
  rw [← G.card_neighborFinset_eq_degree]
  have hdisj_C : (Cs : Set (Finset (Fin N))).PairwiseDisjoint (fun C => C.filter (G.Adj v)) := by
    intro C₁ hC₁ C₂ hC₂ hne
    exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hCs_disj hC₁ hC₂ hne)
  rw [← Finset.card_biUnion hdisj_C]
  have hdisj_T : Disjoint (Cs.biUnion (fun C => C.filter (G.Adj v))) (T.filter (G.Adj v)) := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    rcases Finset.mem_biUnion.mp hw1 with ⟨C, hC, hwC⟩
    have hnotST := (Finset.mem_sdiff.mp (hCs_sub C hC (Finset.mem_filter.mp hwC).1)).2
    exact hnotST (Finset.mem_union_right _ (Finset.mem_filter.mp hw2).1)
  rw [← Finset.card_union_of_disjoint hdisj_T]
  refine Finset.card_le_card (fun w hw => ?_)
  rw [mem_neighborFinset]
  rcases Finset.mem_union.mp hw with hw1 | hw2
  · rcases Finset.mem_biUnion.mp hw1 with ⟨C, _, hwC⟩
    exact (Finset.mem_filter.mp hwC).2
  · exact (Finset.mem_filter.mp hw2).2
private lemma bdryDef_eq_crossEdges_add {N M : ℕ} (G : SimpleGraph (Fin N))
    (S T C : Finset (Fin N)) (hST : Disjoint S T) (hC_sub : C ⊆ Finset.univ \ (S ∪ T))
    (hC_comp : ∀ u ∈ C, ∀ w ∈ Finset.univ \ (S ∪ T), G.Adj u w → w ∈ C)
    (hC_deg : ∀ v ∈ C, G.degree v = M) :
    bdryDef G M C = (crossEdges G C S).card + (crossEdges G C T).card := by
  have hpt : ∀ v ∈ C, M - degIn G C v = (S.filter (G.Adj v)).card + (T.filter (G.Adj v)).card := by
    intro v hv
    rw [← hC_deg v hv, ← G.card_neighborFinset_eq_degree]
    unfold degIn
    have hunion : C.filter (G.Adj v) ∪ (S ∪ T).filter (G.Adj v) = G.neighborFinset v := by
      ext w; simp only [Finset.mem_union, Finset.mem_filter, mem_neighborFinset]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro hadj
        by_cases hwST : w ∈ S ∪ T
        · exact Or.inr ⟨Finset.mem_union.mp hwST, hadj⟩
        · exact Or.inl ⟨hC_comp v hv w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwST⟩) hadj, hadj⟩
    have hdisj1 : Disjoint (C.filter (G.Adj v)) ((S ∪ T).filter (G.Adj v)) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      exact (Finset.mem_sdiff.mp (hC_sub (Finset.mem_filter.mp h1).1)).2 (Finset.mem_filter.mp h2).1
    have hdisj2 : Disjoint (S.filter (G.Adj v)) (T.filter (G.Adj v)) :=
      Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hST
    have hunion2 : S.filter (G.Adj v) ∪ T.filter (G.Adj v) = (S ∪ T).filter (G.Adj v) := by
      ext w; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    rw [← hunion, Finset.card_union_of_disjoint hdisj1, ← hunion2, Finset.card_union_of_disjoint hdisj2]
    exact Nat.add_sub_cancel_left _ _
  unfold bdryDef
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← card_crossEdges_eq_sum, ← card_crossEdges_eq_sum]
theorem exists_ab_oriented_comps {N M α β : ℕ} {G : SimpleGraph (Fin N)}
    (hα1 : 1 ≤ α) (hβ1 : 1 ≤ β) (hsum : α + β = M)
    (orientation : (Odd M ∧ Even β) ∨ (Even M ∧ α ≤ β))
    (hdeg : ∀ v : Fin N, G.degree v ≤ M)
    (hnoCol : ¬ HasABColoring G α β) :
    ∃ Ks : List (Finset (Fin N)),
      Ks.Nodup ∧ Ks.Pairwise Disjoint ∧
      (∀ K ∈ Ks, (inducedOn G K).edgeSet.ncard = M * (K.card / 2) + (M - bdryDef G M K) / 2) ∧
      M * (tauAB G α β - 1) ≤ 2 * (Ks.map (fun K => (M - bdryDef G M K) / 2)).sum := by
  obtain ⟨S, T, Cs, hST, hCs_sub, _, hCs_disj, hCs_comp, hCs_deg, _, hCs_par, hdef_ub⟩ :=
    lovasz_ab_factor_criterion_deficiency N G α β hα1 hβ1 (by rw [hsum]; exact hdeg) hnoCol
  obtain ⟨A, htau_A⟩ := tauAB_le_gadget_deficiency G α β (by rw [hsum]; exact hdeg)
  have htau_def : (tauAB G α β : ℤ) + lovaszA G α β S T ≤ (Cs.card : ℤ) + 1 := by
    have h1 := hdef_ub A; linarith only [htau_A, h1]
  have hS_edges := card_crossEdges_sum_disj_le G S T Cs hST hCs_sub hCs_disj
  have hT_edges : (∑ C ∈ Cs, (crossEdges G C T).card) + (crossEdges G S T).card ≤ ∑ v ∈ T, G.degree v := by
    have h1 := card_crossEdges_sum_disj_le G T S Cs hST.symm
      (fun C hC => by have := hCs_sub C hC; rwa [Finset.union_comm]) hCs_disj
    rwa [crossEdges_symm G T S] at h1
  have hS_deg_le : ∑ v ∈ S, G.degree v ≤ M * S.card := by
    calc ∑ v ∈ S, G.degree v ≤ ∑ _v ∈ S, M := Finset.sum_le_sum (fun v _ => hdeg v)
      _ = M * S.card := by simp [mul_comm]
  have hT_min_le : β * (∑ v ∈ T, G.degree v) ≤ M * ∑ v ∈ T, min (G.degree v) β := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum (fun v _ => ?_)
    have hv := hdeg v
    by_cases h : G.degree v ≤ β
    · rw [min_eq_left h]; exact Nat.mul_le_mul_right _ (by omega)
    · rw [min_eq_right (by omega), mul_comm]; exact Nat.mul_le_mul_right β hv
  have hcomb : (∑ C ∈ Cs, (α * (crossEdges G C S).card + β * (crossEdges G C T).card)) +
      M * (crossEdges G S T).card ≤ M * (α * S.card + ∑ v ∈ T, min (G.degree v) β) := by
    have h1 : α * ((∑ C ∈ Cs, (crossEdges G C S).card) + (crossEdges G S T).card) ≤ α * (M * S.card) :=
      Nat.mul_le_mul_left α (le_trans hS_edges hS_deg_le)
    have h2 : β * ((∑ C ∈ Cs, (crossEdges G C T).card) + (crossEdges G S T).card) ≤
        M * ∑ v ∈ T, min (G.degree v) β :=
      le_trans (Nat.mul_le_mul_left β hT_edges) hT_min_le
    rw [Nat.mul_add, Finset.mul_sum] at h1 h2
    rw [Finset.sum_add_distrib]
    have hM_mul : M * (crossEdges G S T).card = α * (crossEdges G S T).card + β * (crossEdges G S T).card := by
      rw [← hsum, Nat.add_mul]
    have hM_S : M * (α * S.card) = α * (M * S.card) := by ring
    rw [Nat.mul_add, hM_mul, hM_S]; omega
  let Qs : Finset (Finset (Fin N)) :=
    Cs.filter (fun C => α * (crossEdges G C S).card + β * (crossEdges G C T).card < M)
  have hbdry_eq : ∀ C ∈ Cs, bdryDef G M C = (crossEdges G C S).card + (crossEdges G C T).card := fun C hC =>
    bdryDef_eq_crossEdges_add G S T C hST (hCs_sub C hC) (hCs_comp C hC) (fun v hv => by rw [← hsum]; exact hCs_deg C hC v hv)
  have hhand_C : ∀ C ∈ Cs, 2 * (inducedOn G C).edgeSet.ncard + bdryDef G M C = M * C.card := fun C hC => by
    have h2e := inducedOn_twice_edges G C
    have hdeg_sum : ∑ v ∈ C, degIn G C v + bdryDef G M C = M * C.card := by
      unfold bdryDef
      rw [← Finset.sum_add_distrib]
      calc ∑ v ∈ C, (degIn G C v + (M - degIn G C v))
          = ∑ _v ∈ C, M := Finset.sum_congr rfl (fun v hv => by
              have hle : degIn G C v ≤ M := by
                have h1 : degIn G C v ≤ G.degree v := by
                  rw [← G.card_neighborFinset_eq_degree]; unfold degIn
                  exact Finset.card_le_card (fun w hw => (mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hw).2)
                have h2 := hCs_deg C hC v hv; omega
              omega)
        _ = M * C.card := by simp [mul_comm]
    omega
  have hQ_props : ∀ C ∈ Qs,
      (crossEdges G C T).card = 0 ∧ 2 * ((M - bdryDef G M C) / 2) = M - bdryDef G M C ∧
      bdryDef G M C = (crossEdges G C S).card ∧
      (inducedOn G C).edgeSet.ncard = M * (C.card / 2) + (M - bdryDef G M C) / 2 := by
    intro C hCQ
    have ⟨hC, hlt⟩ := Finset.mem_filter.mp hCQ
    have hb_eq := hbdry_eq C hC
    have hhC := hhand_C C hC
    obtain ⟨r, hr⟩ := hCs_par C hC
    have heT0 : (crossEdges G C T).card = 0 := by
      by_contra hne
      have bound := Nat.le_mul_of_pos_right β (by omega : 0 < (crossEdges G C T).card)
      have heS0 : (crossEdges G C S).card = 0 := by
        by_contra hS
        have := Nat.le_mul_of_pos_right α (by omega : 0 < (crossEdges G C S).card)
        omega
      rcases orientation with ⟨_, p, hp⟩ | ⟨⟨k, hk⟩, order⟩
      · have hβC : β * C.card = 2 * (p * C.card) := by rw [hp]; ring
        omega
      · have hMC : M * C.card = 2 * (k * C.card) := by rw [hk]; ring
        have hT2 : 2 ≤ (crossEdges G C T).card := by omega
        have := Nat.mul_le_mul_left β hT2
        omega
    have hb_eqS : bdryDef G M C = (crossEdges G C S).card := by omega
    have hC_odd : Odd C.card := by
      by_contra even
      obtain ⟨q, hq⟩ := Nat.not_odd_iff_even.mp even
      have hMCard : M * C.card = 2 * (M * q) := by rw [hq]; ring
      have hβCard : β * C.card = 2 * (β * q) := by rw [hq]; ring
      omega
    obtain ⟨q, hq⟩ := hC_odd
    have hMCard : M * C.card = 2 * (M * q) + M := by rw [hq]; ring
    have hsmall := Nat.le_mul_of_pos_right (bdryDef G M C) hα1
    rw [Nat.mul_comm] at hsmall
    have hbound : bdryDef G M C ≤ M := by rw [← hb_eqS] at hlt; omega
    have hhalf : C.card / 2 = q := by omega
    rw [hhalf]
    exact ⟨heT0, by omega, hb_eqS, by omega⟩
  have hsum_Z : (M : ℤ) * ((Cs.card : ℤ) - lovaszA G α β S T) ≤
      2 * (∑ C ∈ Qs, ((M - bdryDef G M C) / 2 : ℕ) : ℕ) := by
    have hcomb_Z : ((∑ C ∈ Cs, (α * (crossEdges G C S).card + β * (crossEdges G C T).card) : ℕ) : ℤ) ≤
        (M : ℤ) * lovaszA G α β S T := by
      unfold lovaszA
      have h1 : ((∑ C ∈ Cs, (α * (crossEdges G C S).card + β * (crossEdges G C T).card) : ℕ) : ℤ) +
          (M : ℤ) * ((crossEdges G S T).card : ℤ) ≤
          (M : ℤ) * ((α : ℤ) * (S.card : ℤ) + ∑ v ∈ T, (min (G.degree v) β : ℤ)) := by
        exact_mod_cast hcomb
      linarith only [h1]
    have hdiff : (M : ℤ) * (Cs.card : ℤ) -
        ((∑ C ∈ Cs, (α * (crossEdges G C S).card + β * (crossEdges G C T).card) : ℕ) : ℤ) =
        ∑ C ∈ Cs, ((M : ℤ) - ((α * (crossEdges G C S).card + β * (crossEdges G C T).card : ℕ) : ℤ)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_sum, mul_comm]
    have hsplit : ∑ C ∈ Cs, ((M : ℤ) - ((α * (crossEdges G C S).card + β * (crossEdges G C T).card : ℕ) : ℤ)) =
        (∑ C ∈ Qs, ((M : ℤ) - ((α * (crossEdges G C S).card + β * (crossEdges G C T).card : ℕ) : ℤ))) +
        (∑ C ∈ Cs \ Qs, ((M : ℤ) - ((α * (crossEdges G C S).card + β * (crossEdges G C T).card : ℕ) : ℤ))) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    have hnonpos : ∑ C ∈ Cs \ Qs,
        ((M : ℤ) - ((α * (crossEdges G C S).card + β * (crossEdges G C T).card : ℕ) : ℤ)) ≤ 0 := by
      refine Finset.sum_nonpos (fun C hC => ?_)
      have h1 := (Finset.mem_sdiff.mp hC).1
      have h2 := (Finset.mem_sdiff.mp hC).2
      have hge : M ≤ α * (crossEdges G C S).card + β * (crossEdges G C T).card := by
        by_contra hlt; push Not at hlt; exact h2 (Finset.mem_filter.mpr ⟨h1, hlt⟩)
      have hgeZ : (M : ℤ) ≤ ((α * (crossEdges G C S).card + β * (crossEdges G C T).card : ℕ) : ℤ) := by
        exact_mod_cast hge
      linarith only [hgeZ]
    have hQ_le : ∑ C ∈ Qs,
        ((M : ℤ) - ((α * (crossEdges G C S).card + β * (crossEdges G C T).card : ℕ) : ℤ)) ≤
        ∑ C ∈ Qs, (2 * ((M - bdryDef G M C) / 2 : ℕ) : ℤ) := by
      refine Finset.sum_le_sum (fun C hCQ => ?_)
      obtain ⟨heT0, hhalf, hb_eqS, _⟩ := hQ_props C hCQ
      have hlt := (Finset.mem_filter.mp hCQ).2
      have hle_nat : M - (α * (crossEdges G C S).card + β * (crossEdges G C T).card) ≤
          2 * ((M - bdryDef G M C) / 2) := by
        rw [heT0, mul_zero, add_zero, ← hb_eqS]
        have h1 : bdryDef G M C ≤ α * bdryDef G M C := Nat.le_mul_of_pos_left _ (by omega)
        omega
      have hle_Z : ((M - (α * (crossEdges G C S).card + β * (crossEdges G C T).card) : ℕ) : ℤ) ≤
          (2 * ((M - bdryDef G M C) / 2 : ℕ) : ℤ) := by exact_mod_cast hle_nat
      have hsub_Z : (M : ℤ) - ((α * (crossEdges G C S).card + β * (crossEdges G C T).card : ℕ) : ℤ) =
          ((M - (α * (crossEdges G C S).card + β * (crossEdges G C T).card) : ℕ) : ℤ) := by
        exact (Nat.cast_sub (le_of_lt hlt)).symm
      rw [hsub_Z]; exact hle_Z
    have hsum_cast : ∑ C ∈ Qs, (2 * ((M - bdryDef G M C) / 2 : ℕ) : ℤ) =
        2 * (∑ C ∈ Qs, ((M - bdryDef G M C) / 2 : ℕ) : ℕ) := by
      rw [← Finset.mul_sum, Nat.cast_sum]
    linarith only [hcomb_Z, hdiff, hsplit, hnonpos, hQ_le, hsum_cast]
  refine ⟨Qs.toList, Qs.nodup_toList, ?_, ?_, ?_⟩
  · refine Qs.nodup_toList.pairwise_of_forall_ne (fun K₁ hK₁ K₂ hK₂ hne => ?_)
    exact hCs_disj (Finset.mem_filter.mp (Finset.mem_toList.mp hK₁)).1
      (Finset.mem_filter.mp (Finset.mem_toList.mp hK₂)).1 hne
  · intro K hK
    exact (hQ_props K (Finset.mem_toList.mp hK)).2.2.2
  · have hmap : (Qs.toList.map (fun K => (M - bdryDef G M K) / 2)).sum =
        ∑ K ∈ Qs, (M - bdryDef G M K) / 2 := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    rw [hmap]
    have hZ : (M : ℤ) * ((tauAB G α β - 1 : ℕ) : ℤ) ≤
        2 * (∑ C ∈ Qs, ((M - bdryDef G M C) / 2 : ℕ) : ℕ) := by
      by_cases htau0 : tauAB G α β = 0
      · rw [htau0]; simp only [Nat.zero_sub, Nat.cast_zero, mul_zero]
        exact mul_nonneg (by norm_num) (Nat.cast_nonneg _)
      · have h1 : ((tauAB G α β - 1 : ℕ) : ℤ) = (tauAB G α β : ℤ) - 1 := by omega
        rw [h1]
        have hM0 : (0 : ℤ) ≤ (M : ℤ) := Nat.cast_nonneg M
        have h2 : (M : ℤ) * ((tauAB G α β : ℤ) - 1) ≤ (M : ℤ) * ((Cs.card : ℤ) - lovaszA G α β S T) :=
          mul_le_mul_of_nonneg_left (by linarith only [htau_def]) hM0
        linarith only [h2, hsum_Z]
    exact_mod_cast hZ
theorem exists_ab_evenM_comps {N M α β : ℕ} {G : SimpleGraph (Fin N)}
    (hM_even : Even M) (hα1 : 1 ≤ α) (hα_le_β : α ≤ β) (hsum : α + β = M)
    (hdeg : ∀ v : Fin N, G.degree v ≤ M)
    (hnoCol : ¬ HasABColoring G α β) :
    ∃ Ks : List (Finset (Fin N)),
      Ks.Nodup ∧ Ks.Pairwise Disjoint ∧
      (∀ K ∈ Ks, (inducedOn G K).edgeSet.ncard = M * (K.card / 2) + (M - bdryDef G M K) / 2) ∧
      M * (tauAB G α β - 1) ≤ 2 * (Ks.map (fun K => (M - bdryDef G M K) / 2)).sum :=
  exists_ab_oriented_comps hα1 (hα1.trans hα_le_β) hsum (Or.inr ⟨hM_even, hα_le_β⟩) hdeg hnoCol
end
end Erdos561
end Mod125
section Mod126
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
noncomputable section
theorem exists_ab_oddM_comps {N M α β : ℕ} {G : SimpleGraph (Fin N)}
    (hM_odd : Odd M) (hα1 : 1 ≤ α) (hβ1 : 1 ≤ β) (hβ_even : Even β) (hsum : α + β = M)
    (hdeg : ∀ v : Fin N, G.degree v ≤ M)
    (hnoCol : ¬ HasABColoring G α β) :
    ∃ Ks : List (Finset (Fin N)),
      Ks.Nodup ∧ Ks.Pairwise Disjoint ∧
      (∀ K ∈ Ks, (inducedOn G K).edgeSet.ncard = M * (K.card / 2) + (M - bdryDef G M K) / 2) ∧
      M * (tauAB G α β - 1) ≤ 2 * (Ks.map (fun K => (M - bdryDef G M K) / 2)).sum :=
  exists_ab_oriented_comps hα1 hβ1 hsum (Or.inl ⟨hM_odd, hβ_even⟩) hdeg hnoCol
theorem exists_ab_allM_comps {N M α₀ β₀ : ℕ} {G : SimpleGraph (Fin N)}
    (hα1 : 1 ≤ α₀) (hβ1 : 1 ≤ β₀) (hsum : α₀ + β₀ = M)
    (hdeg : ∀ v : Fin N, G.degree v ≤ M)
    (hnoCol : ¬ HasABColoring G α₀ β₀) :
    ∃ Ks : List (Finset (Fin N)),
      Ks.Nodup ∧ Ks.Pairwise Disjoint ∧
      (∀ K ∈ Ks, (inducedOn G K).edgeSet.ncard = M * (K.card / 2) + (M - bdryDef G M K) / 2) ∧
      M * (tauAB G α₀ β₀ - 1) ≤ 2 * (Ks.map (fun K => (M - bdryDef G M K) / 2)).sum := by
  by_cases hMe : Even M
  · by_cases hle : α₀ ≤ β₀
    · exact exists_ab_evenM_comps hMe hα1 hle hsum hdeg hnoCol
    · rw [tauAB_swap]
      exact exists_ab_evenM_comps hMe hβ1 (by omega) (by omega) hdeg
        (fun h => hnoCol (hasABColoring_swap h))
  · have hMo : Odd M := Nat.not_even_iff_odd.mp hMe
    by_cases hβe : Even β₀
    · exact exists_ab_oddM_comps hMo hα1 hβ1 hβe hsum hdeg hnoCol
    · have hαe : Even α₀ := by
        have hβo : Odd β₀ := Nat.not_even_iff_odd.mp hβe
        rcases hMo with ⟨p, hp⟩; rcases hβo with ⟨q, hq⟩; exact ⟨p - q, by omega⟩
      rw [tauAB_swap]
      exact exists_ab_oddM_comps hMo hβ1 hα1 hαe (by omega) hdeg
        (fun h => hnoCol (hasABColoring_swap h))
end
end Erdos561
end Mod126
section Mod127
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
noncomputable section
private lemma inducedOn_eF_le_halfCard {N M : ℕ} (H₀ : SimpleGraph (Fin N)) (K : Finset (Fin N))
    (eF : ℕ) (he : (inducedOn H₀ K).edgeSet.ncard = M * (K.card / 2) + eF) (heF : 2 * eF ≤ M) :
    eF ≤ K.card / 2 := by
  have hhand := (inducedOn H₀ K).sum_degrees_eq_twice_card_edges
  have hncard : (inducedOn H₀ K).edgeFinset.card = (inducedOn H₀ K).edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, (inducedOn H₀ K).coe_edgeFinset]
  have hsum_le : ∑ v : Fin N, (inducedOn H₀ K).degree v ≤ K.card * (K.card - 1) := by
    have hsplit : ∑ v : Fin N, (inducedOn H₀ K).degree v = ∑ v ∈ K, (inducedOn H₀ K).degree v := by
      symm
      refine Finset.sum_subset (Finset.subset_univ K) (fun v _ hv => ?_)
      rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u hu
      have hadj : (inducedOn H₀ K).Adj v u := (SimpleGraph.mem_neighborFinset ..).mp hu
      exact hv hadj.1
    rw [hsplit]
    calc ∑ v ∈ K, (inducedOn H₀ K).degree v
        ≤ ∑ _v ∈ K, (K.card - 1) := by
          refine Finset.sum_le_sum (fun v hv => ?_)
          have hsub : (inducedOn H₀ K).neighborFinset v ⊆ K.erase v := by
            intro u hu
            have hadj : (inducedOn H₀ K).Adj v u := (SimpleGraph.mem_neighborFinset ..).mp hu
            exact Finset.mem_erase.mpr ⟨hadj.ne.symm, hadj.2.1⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hv] at hle
          exact hle
      _ = K.card * (K.card - 1) := by rw [Finset.sum_const, smul_eq_mul]
  have h2e : 2 * (M * (K.card / 2) + eF) ≤ K.card * (K.card - 1) := by omega
  set w := K.card / 2
  have hKc_le : K.card ≤ 2 * w + 1 := by omega
  by_cases hw0 : w = 0
  · have hK1 : K.card ≤ 1 := by omega
    have hprod0 : K.card * (K.card - 1) = 0 := by
      have h0 : K.card - 1 = 0 := by omega
      rw [h0, mul_zero]
    omega
  · have hprod_le : K.card * (K.card - 1) ≤ (2 * w + 1) * (2 * w) :=
      Nat.mul_le_mul hKc_le (by omega)
    by_contra hgt
    push Not at hgt
    have hMge : 2 * (w + 1) ≤ M := by omega
    have hmul : (2 * (w + 1)) * w ≤ M * w := Nat.mul_le_mul_right w hMge
    nlinarith only [h2e, hprod_le, hmul, hgt]
theorem peel_to_M_multi_tau_exp {N r_top M α₀ β₀ L_bound : ℕ}
    (hr1 : 1 ≤ r_top) (hrM : r_top ≤ M) (hM2 : 2 ≤ M)
    (hα1 : 1 ≤ α₀) (hβ1 : 1 ≤ β₀) (hsum : α₀ + β₀ = M)
    {H₀ : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, H₀.degree v ≤ M)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d₀ k : ℕ}
    {S₀ : Finset ℕ} (hS₀ : ∀ x ∈ S₀, x ≤ d₀)
    (hH₀ : ArrowsFam H₀ (shiftFam n m d₀ S₀ k))
    (hIH : IH_shift_le k L_bound)
    (hLlt : targetLFam (shiftFam n m d₀ S₀ k) < L_bound) :
    (∑ h ∈ Finset.Icc 1 r_top, layerW (shiftFam n m d₀ S₀ k) h) +
      (M - r_top + 1) * tauAB H₀ α₀ β₀ ≤
      H₀.edgeSet.ncard +
        (M - r_top + 1) * (Nat.log 2 r_top + 1 + if 3 ≤ M ∧ (α₀ = 1 ∨ β₀ = 1) then 0 else 1) := by
  by_cases htau0 : tauAB H₀ α₀ β₀ = 0
  · rw [htau0, mul_zero, add_zero]
    exact le_trans (sum_layerW_Icc_le_targetLFam (isValidFam_shiftFam hn hm d₀ S₀ k) r_top)
      (le_trans (hIH le_rfl hn hm hS₀ hH₀ hLlt) (Nat.le_add_right _ _))
  have hcol : ¬ HasABColoring H₀ α₀ β₀ := fun hc => htau0 (tauAB_eq_zero_of_hasABColoring hc)
  have htau_pos : 1 ≤ tauAB H₀ α₀ β₀ := by omega
  set off : ℕ := if 3 ≤ M ∧ (α₀ = 1 ∨ β₀ = 1) then 0 else 1
  set mult : ℕ := M - r_top + 1
  have hcomp_ex : ∃ Ks : List (Finset (Fin N)),
      Ks.Nodup ∧ Ks.Pairwise Disjoint ∧
      (∀ K ∈ Ks, (inducedOn H₀ K).edgeSet.ncard = M * (K.card / 2) + (M - bdryDef H₀ M K) / 2) ∧
      M * (tauAB H₀ α₀ β₀ - off) ≤ 2 * (Ks.map (fun K => (M - bdryDef H₀ M K) / 2)).sum := by
    by_cases h1 : 3 ≤ M ∧ (α₀ = 1 ∨ β₀ = 1)
    · have hoff : off = 0 := if_pos h1
      rw [hoff, Nat.sub_zero]
      have htau_eq : tauAB H₀ α₀ β₀ = tauAB H₀ 1 (M - 1) := by
        rcases h1.2 with rfl | rfl
        · have : β₀ = M - 1 := by omega
          rw [this]
        · have : α₀ = M - 1 := by omega
          rw [this, tauAB_swap]
      rw [htau_eq] at htau_pos ⊢
      obtain ⟨Ks, hnd, hdisj, _, hcomp, _, _, _, htau_ub⟩ :=
        exists_vd_small_comps_nu h1.1 hdeg htau_pos
      refine ⟨Ks, hnd, hdisj, fun K hK => ?_, htau_ub⟩
      have hKc := hcomp K hK
      have h1 := oddDegDComp_edges hKc
      have hcard := oddDegDComp_card_eq hKc
      have hdiv : (K.card - 1) / 2 = K.card / 2 := by omega
      rw [hdiv] at h1; exact h1
    · have hoff : off = 1 := if_neg h1
      rw [hoff]
      exact exists_ab_allM_comps hα1 hβ1 hsum hdeg hcol
  obtain ⟨Ks, hnd, hdisj, hKedges0, htau_ub⟩ := hcomp_ex
  let eF : Finset (Fin N) → ℕ := fun K => (M - bdryDef H₀ M K) / 2
  obtain ⟨Ks', c, hperm, hmono, hc_sum, hc_pre⟩ :=
    sorted_component_peel hn hm hS₀ hH₀ hIH hLlt hrM hnd hdisj eF hKedges0
  have heF_le_w : ∀ i < Ks'.length, eF (Ks'.getD i ∅) ≤ (Ks'.getD i ∅).card / 2 := fun i hi => by
    have hget : Ks'.getD i ∅ = Ks'[i]'hi := by simp [List.getD_eq_getElem?_getD, hi]
    rw [hget]
    exact inducedOn_eF_le_halfCard H₀ (Ks'[i]'hi) (eF (Ks'[i]'hi))
      (hKedges0 _ (hperm.mem_iff.mp (List.getElem_mem hi))) (by dsimp only [eF]; omega)
  have hpre' : ∀ m' ≤ Ks'.length,
      (∑ h ∈ Finset.Icc 1 r_top, layerW (shiftFam n m d₀ S₀ k) h) +
        (∑ i ∈ Finset.range m',
          ((∑ j ∈ Finset.range (i + 1), c j) * ((Ks'.getD i ∅).card / 2) +
            mult * eF (Ks'.getD i ∅))) ≤
      (∑ j ∈ Finset.range m', c j * (2 * ((Ks'.getD j ∅).card / 2) - 1)) + H₀.edgeSet.ncard := by
    intro m' hm'
    refine le_trans ?_ (hc_pre m' hm')
    refine Nat.add_le_add_left (Finset.sum_le_sum (fun i hi => ?_)) _
    have hilt : i < Ks'.length := lt_of_lt_of_le (Finset.mem_range.mp hi) hm'
    have hle := heF_le_w i hilt
    have hmul_le : (M - r_top) * eF (Ks'.getD i ∅) ≤ (M - r_top) * ((Ks'.getD i ∅).card / 2) :=
      Nat.mul_le_mul_left (M - r_top) hle
    have h1 : (M - r_top + ∑ j ∈ Finset.range (i + 1), c j) * ((Ks'.getD i ∅).card / 2) + eF (Ks'.getD i ∅) =
        (∑ j ∈ Finset.range (i + 1), c j) * ((Ks'.getD i ∅).card / 2) +
          ((M - r_top) * ((Ks'.getD i ∅).card / 2) + eF (Ks'.getD i ∅)) := by ring
    have h2 : mult * eF (Ks'.getD i ∅) = (M - r_top) * eF (Ks'.getD i ∅) + eF (Ks'.getD i ∅) := by
      dsimp only [mult]; ring
    linarith only [h1, h2, hmul_le]
  obtain ⟨m₁, hm₁_le, hbank, htail⟩ := greedy_peel_abel_exp_arith hr1
    (fun i => (Ks'.getD i ∅).card / 2) (fun i => mult * eF (Ks'.getD i ∅)) c hmono hc_sum hpre'
  have hsum_e : ∑ i ∈ Finset.range Ks'.length, eF (Ks'.getD i ∅) = (Ks.map eF).sum := by
    rw [sum_range_getD_eq_map_sum, (hperm.map eF).sum_eq]
  have htau' : M * (tauAB H₀ α₀ β₀ - off) ≤ 2 * ∑ i ∈ Finset.range Ks'.length, eF (Ks'.getD i ∅) := by
    rw [hsum_e]; exact htau_ub
  have hsplit_e : ∑ i ∈ Finset.range Ks'.length, eF (Ks'.getD i ∅) =
      (∑ i ∈ Finset.range m₁, eF (Ks'.getD i ∅)) + ∑ i ∈ Finset.Ico m₁ Ks'.length, eF (Ks'.getD i ∅) := by
    have hu : Finset.range Ks'.length = Finset.range m₁ ∪ Finset.Ico m₁ Ks'.length := by
      ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hd : Disjoint (Finset.range m₁) (Finset.Ico m₁ Ks'.length) := by
      rw [Finset.disjoint_left]; intro i h1 h2; simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [hu, Finset.sum_union hd]
  have hrem_e : 2 * ∑ i ∈ Finset.Ico m₁ Ks'.length, eF (Ks'.getD i ∅) ≤ (Ks'.length - m₁) * M := by
    rw [Finset.mul_sum]
    calc ∑ i ∈ Finset.Ico m₁ Ks'.length, 2 * eF (Ks'.getD i ∅)
        ≤ ∑ _i ∈ Finset.Ico m₁ Ks'.length, M := Finset.sum_le_sum (fun i _ => by dsimp only [eF]; omega)
      _ = (Ks'.length - m₁) * M := by rw [Finset.sum_const, smul_eq_mul, Nat.card_Ico]
  have htau_bound : tauAB H₀ α₀ β₀ - off ≤
      (∑ i ∈ Finset.range m₁, eF (Ks'.getD i ∅)) + (Ks'.length - m₁) := by
    have h2leM : 2 * ∑ i ∈ Finset.range m₁, eF (Ks'.getD i ∅) ≤
        M * ∑ i ∈ Finset.range m₁, eF (Ks'.getD i ∅) := Nat.mul_le_mul_right _ hM2
    have hM_mul : M * (tauAB H₀ α₀ β₀ - off) ≤
        M * ((∑ i ∈ Finset.range m₁, eF (Ks'.getD i ∅)) + (Ks'.length - m₁)) := by
      rw [hsplit_e, mul_add] at htau'
      have hcomm : (Ks'.length - m₁) * M = M * (Ks'.length - m₁) := mul_comm _ _
      rw [mul_add]
      linarith only [htau', hrem_e, h2leM, hcomm]
    exact Nat.le_of_mul_le_mul_left hM_mul (by omega)
  have hqm_le : Ks'.length - m₁ ≤ Nat.log 2 r_top + 1 := by
    rcases htail with rfl | hle
    · simp
    · exact hle
  have htau_full : tauAB H₀ α₀ β₀ ≤
      (∑ i ∈ Finset.range m₁, eF (Ks'.getD i ∅)) + (Nat.log 2 r_top + 1 + off) := by omega
  have hmul_tau := Nat.mul_le_mul_left mult htau_full
  rw [Nat.mul_add, Finset.mul_sum] at hmul_tau
  linarith only [hbank, hmul_tau]
theorem degree_peel_sum_multiTau_skip_allM_exp {N D r_top M s α₀ β₀ L_bound : ℕ}
    (hr1 : 1 ≤ r_top) (hrM : r_top ≤ M) (hM2 : 2 ≤ M) (hs : M + 2 ≤ s)
    (hα1 : 1 ≤ α₀) (hβ1 : 1 ≤ β₀) (hsum0 : α₀ + β₀ = M)
    {H : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d' k : ℕ}
    {S' : Finset ℕ} (hS' : ∀ x ∈ S', x ≤ d')
    (hH : ArrowsFam H (shiftFam n m d' S' k))
    (hIH : IH_shift_le k L_bound)
    (hLlt : targetLFam (shiftFam n m d' S' k) < L_bound)
    (αf βf : ℕ → ℕ)
    (hzo : ∀ h ∈ Finset.Icc (M + 2) (s - 1),
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h))))
    (hhi : ∀ h ∈ Finset.Icc (s + 1) D, αf h + βf h = h - 1) :
    (∑ h ∈ Finset.Icc 1 r_top, layerW (shiftFam n m d' S' k) h) +
      (M - r_top + 1) * tauAB H α₀ β₀ +
      (∑ h ∈ Finset.Icc (M + 2) (s - 1), tauAB H (αf h) (βf h)) +
      (∑ h ∈ Finset.Icc (s + 1) D, tauAB H (αf h) (βf h)) ≤
      H.edgeSet.ncard +
        (M - r_top + 1) * (Nat.log 2 r_top + 1 + if 3 ≤ M ∧ (α₀ = 1 ∨ β₀ = 1) then 0 else 1) := by
  let copies := M - r_top + 1
  have bound := degree_peel_with_tail (M := M) (q := M + 1) hn hm
    (Icc 1 r_top) (fun _ hh => (mem_Icc.mp hh).1) (List.replicate copies (α₀, β₀))
    (by simp only [Nat.card_Icc, Nat.add_sub_cancel, List.length_replicate, copies]; omega)
    (Nat.le_succ M) le_rfl (fun _ => hs) αf βf hzo hhi
    (fun G d S deg hsS arr small => by
      simpa [copies, List.sum_replicate, nsmul_eq_mul] using
        peel_to_M_multi_tau_exp hr1 hrM hM2 hα1 hβ1 hsum0 deg hn hm hsS arr hIH small)
    hS' hH hLlt
  simpa [copies, List.sum_replicate, nsmul_eq_mul] using bound
theorem degree_peel_sum_topTau_skip_allM_exp {N D M s α₀ β₀ L_bound : ℕ}
    (hM2 : 2 ≤ M) (hs : M + 2 ≤ s)
    (hα1 : 1 ≤ α₀) (hβ1 : 1 ≤ β₀) (hsum0 : α₀ + β₀ = M)
    {H : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d' k : ℕ}
    {S' : Finset ℕ} (hS' : ∀ x ∈ S', x ≤ d')
    (hH : ArrowsFam H (shiftFam n m d' S' k))
    (hIH : IH_shift_le k L_bound)
    (hLlt : targetLFam (shiftFam n m d' S' k) < L_bound)
    (αf βf : ℕ → ℕ)
    (hzo : ∀ h ∈ Finset.Icc (M + 2) (s - 1),
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h))))
    (hhi : ∀ h ∈ Finset.Icc (s + 1) D, αf h + βf h = h - 1) :
    (∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d' S' k) h) + tauAB H α₀ β₀ +
      (∑ h ∈ Finset.Icc (M + 2) (s - 1), tauAB H (αf h) (βf h)) +
      (∑ h ∈ Finset.Icc (s + 1) D, tauAB H (αf h) (βf h)) ≤
      H.edgeSet.ncard + (Nat.log 2 M + 1 + if 3 ≤ M ∧ (α₀ = 1 ∨ β₀ = 1) then 0 else 1) := by
  simpa only [Nat.sub_self, Nat.zero_add, one_mul] using
    degree_peel_sum_multiTau_skip_allM_exp (r_top := M) ((by decide : 1 ≤ 2).trans hM2) le_rfl
      hM2 hs hα1 hβ1 hsum0 hn hm hS' hH hIH hLlt αf βf hzo hhi
end
end Erdos561
end Mod127
section Mod128
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
theorem lemma43_smart_bRB {N u v : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)} {b_star : ℕ}
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ b_star)
    (hu1 : 1 ≤ u) (hv1 : 1 ≤ v) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    ∃ b_R b_B : ℕ, b_R + b_B ≤ b_star ∧
      (∀ t : ℕ, 2 ≤ u → t ≤ K_star.card →
        starPackCapGe a' u (K_star.card - t + (b_R - t)) < countGe a' u →
        t < countGe b' v →
        countGe a' u + countGe b' v ≤
          starPackCapGe a' u (K_star.card - t + (b_R - t)) + t + 1 + tauAB H (u - 1) (v - 1)) ∧
      (∀ t : ℕ, 2 ≤ v → t ≤ K_star.card →
        starPackCapGe b' v (K_star.card - t + (b_B - t)) < countGe b' v →
        t < countGe a' u →
        countGe a' u + countGe b' v ≤
          starPackCapGe b' v (K_star.card - t + (b_B - t)) + t + 1 + tauAB H (u - 1) (v - 1)) := by
  intro W₁ W₂ a' b' H
  obtain ⟨U, hUcol, hUcard⟩ := exists_min_tauAB H (u - 1) (v - 1)
  rcases hUcol with ⟨R₀, hR₀le, hR₀deg, hB₀deg⟩
  set B₀ := deleteVertsEdges H U \ R₀
  set b_R := ∑ x ∈ K_star, R₀.degree x
  set b_B := ∑ x ∈ K_star, B₀.degree x
  have hbRB : b_R + b_B ≤ b_star :=
    (coloring_degree_sum_le hR₀le ((deleteVertsEdges_le ..).trans (deleteVertsEdges_le ..)) K_star).trans hbstar
  refine ⟨b_R, b_B, hbRB, ?_, ?_⟩
  · intro t hu2 ht_le hgt_a hgt_b
    rw [← hUcard]
    exact split_pack_of_coloring ha hb hArr hK hKs₁ hR₀deg hB₀deg le_rfl hu2 hv1 ht_le hgt_a hgt_b
  · intro t hv2 ht_le hgt_b hgt_a
    have hXb : X.card < b.length := by
      have hpos : 0 < countGe b' v := lt_of_le_of_lt (Nat.zero_le _) hgt_b
      have hle : countGe b' v ≤ b'.length := by unfold countGe; exact List.length_filter_le ..
      dsimp only [b'] at hle hpos; rw [List.length_drop] at hle; omega
    set G₁ := deleteVertsEdges G X
    set b₁ := b.drop X.card
    have hb₁_val : IsValidSeq b₁ := isValidSeq_drop hb X.card hXb
    have hArr1 : Arrows G₁ (starForestL b₁) (starForestL a) :=
      arrows_symm (arrows_deleteVertsEdges_right ha hb hArr X hXb)
    set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
    have hKs₂_sub : Ks₂ ⊆ Ks.toFinset.erase K_star := Finset.sdiff_subset
    have hKs₂_compl : (Ks.toFinset.erase K_star) \ Ks₂ = Ks₁ := Finset.sdiff_sdiff_eq_self hKs₁
    have hb₁_drop : b₁.drop (∑ K ∈ Ks₂, K.card / 2) = b' := by
      dsimp only [b₁, b', W₂, Ks₂]; rw [List.drop_drop, add_comm]
    have hH_eq : deleteVertsEdges (delIntEdgesList G₁ Ks) ∅ = H := by
      ext x y; simp only [H, G₁, deleteVertsEdges, delIntEdgesList_adj_iff, Finset.notMem_empty,
        not_false_eq_true, and_true]; tauto
    have hdiff_eq : deleteVertsEdges (deleteVertsEdges (delIntEdgesList G₁ Ks) ∅) U \ B₀ = R₀ := by
      rw [hH_eq]; ext x y; simp only [B₀, sdiff_adj]
      exact ⟨fun ⟨h1, h2⟩ => by by_contra h'; exact h2 ⟨h1, h'⟩, fun h => ⟨hR₀le h, fun h' => h'.2 h⟩⟩
    have hB₀deg' : ∀ x : Fin N, B₀.degree x ≤ v - 1 := fun x => by convert hB₀deg x
    have hR₀deg' : ∀ x : Fin N, (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G₁ Ks) ∅) U \ B₀).degree x ≤ u - 1 := fun x => by
      have : (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G₁ Ks) ∅) U \ B₀).degree x = R₀.degree x := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        congr 1; ext w; simp only [mem_neighborFinset, hdiff_eq]
      rw [this]; exact hR₀deg x
    have hcore := split_pack_of_coloring hb₁_val ha hArr1 hK hKs₂_sub (R₀ := B₀) (X := ∅) (U := U)
      (fun x => by convert hB₀deg' x) (fun x => by convert hR₀deg' x)
      le_rfl hv2 hu1 ht_le (by rw [hb₁_drop]; convert hgt_b)
      (by simp only [hKs₂_compl, Finset.card_empty, add_zero]; exact hgt_a)
    dsimp only at hcore
    simp only [hKs₂_compl, Finset.card_empty, add_zero, hb₁_drop] at hcore
    have hcore' : countGe b' v + countGe a' u ≤
        starPackCapGe b' v (K_star.card - t + (b_B - t)) + t + 1 + U.card := by
      convert hcore
    rw [← hUcard]; omega
end Erdos561
end Mod128
section Mod129
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
def IsZOCovered (ctx : CaseIICtx) (h : ℕ) : Prop :=
  ∃ α β : ℕ, α + β = h - 1 ∧ (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) ∧
    layerW ctx.F h ≤ ctx.Δ + tauAB ctx.H α β
def HasTauBound (ctx : CaseIICtx) (h : ℕ) : Prop :=
  ∃ α β : ℕ, α + β = h - 1 ∧ layerW ctx.F h ≤ ctx.Δ + tauAB ctx.H α β
lemma IsZOCovered.toHasTauBound {ctx : CaseIICtx} {h : ℕ} (hzo : IsZOCovered ctx h) :
    HasTauBound ctx h := by
  rcases hzo with ⟨α, β, hsum, _, hle⟩
  exact ⟨α, β, hsum, hle⟩
lemma untrapped_hasTauBound (ctx : CaseIICtx) {h : ℕ} (hh : h ∈ Finset.Icc 2 ctx.D)
    (hnotT : h ∉ ctx.T) : HasTauBound ctx h :=
  untrapped_layer_tauAB_ge ctx.hF'_val ctx.hH_arr hh hnotT
lemma untrapped_low_le (ctx : CaseIICtx) {M : ℕ}
    (hbelow : ∀ h ∈ Finset.Icc 2 M, h ∉ ctx.T) :
    ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h := by
  intro h hh
  rcases Finset.mem_Icc.mp hh with ⟨h1, hM⟩
  by_cases heq1 : h = 1
  · subst heq1; exact ctx.h1_untrapped
  · have hnotT := hbelow h (Finset.mem_Icc.mpr ⟨by omega, hM⟩)
    by_contra hgt; push Not at hgt
    have hMD : M ≤ ctx.D := by
      by_contra hlt; push Not at hlt
      obtain ⟨t, ht⟩ := ctx.hT_ne
      have htD := (Finset.mem_Icc.mp (mem_trappedLayers_iff.mp ht).1).2
      have ht2 := (Finset.mem_Icc.mp (mem_trappedLayers_iff.mp ht).1).1
      exact hbelow t (Finset.mem_Icc.mpr ⟨ht2, by omega⟩) ht
    exact hnotT (mem_trappedLayers_iff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hgt⟩)
lemma isZOCovered_at_two_of_hasTauBound (ctx : CaseIICtx) (htau : HasTauBound ctx 2) :
    IsZOCovered ctx 2 := by
  rcases htau with ⟨α, β, hsum, hle⟩
  refine ⟨α, β, hsum, ?_, hle⟩
  by_cases h0 : α = 0
  · exact Or.inl h0
  · exact Or.inr (Or.inl (by omega))
theorem trig_close_C1 (ctx : CaseIICtx) {M : ℕ} (hM1 : 1 ≤ M) (hMD : M ≤ ctx.D)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (hzo : ∀ h ∈ Finset.Icc (M + 1) ctx.D, IsZOCovered ctx h) : ctx.Goal := by
  let αf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc (M + 1) ctx.D then (hzo h hh).choose else h - 1
  let βf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc (M + 1) ctx.D then (hzo h hh).choose_spec.choose else 0
  have hspec : ∀ h ∈ Finset.Icc (M + 1) ctx.D,
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h))) := by
    intro h hh; simp only [αf, βf, dif_pos hh]
    have hsp := (hzo h hh).choose_spec.choose_spec
    exact ⟨hsp.1, hsp.2.1⟩
  have hhi : ∀ h ∈ Finset.Icc (M + 1) ctx.D,
      layerW ctx.F h ≤ ctx.Δ + tauAB ctx.H (αf h) (βf h) := by
    intro h hh; simp only [αf, βf, dif_pos hh]
    exact (hzo h hh).choose_spec.choose_spec.2.2
  have hdp := degree_peel_sum_zeroOffset hM1 hMD ctx.hn ctx.hm ctx.hS' ctx.hH_arr ctx.hIH
    ctx.hF'_lt αf βf hspec
  have hBonus : ctx.need ≤ ctx.E_const := by have := ctx.hneed; omega
  have hgoal := trig_C1_dpZ_arith hMD hBonus (fun h => layerW ctx.F h) (fun h => layerW ctx.F' h)
    (fun h => tauAB ctx.H (αf h) (βf h)) hdp hlow hhi
  have he := ctx.he_tot
  unfold CaseIICtx.Goal CaseIICtx.Δ CaseIICtx.E_const CaseIICtx.H at *; omega
structure CaseIITopData (ctx : CaseIICtx) : Prop where
  hk0 : ctx.k = 0
  hell : ellFam ctx.F 2 = ctx.D + 1
  hnu : matchingNum ctx.G ≤ lenFam ctx.F - 1
  hL_eq : ctx.L_bound = targetLFam ctx.F
  hneed_eq : ctx.need = layerW ctx.F (ctx.D + 1)
  hb_pos_Ks2 : 1 ≤ (ctx.Ks.map (bdryDef ctx.G ctx.D)).sum → 2 ≤ ctx.Ks.length
  hbdry_bonus : ∀ K ∈ ctx.Ks, bdryDef ctx.G ctx.D K ≤ ctx.Bonus
  hbdry3 : ∀ K ∈ ctx.Ks, 3 * bdryDef ctx.G ctx.D K ≤ ctx.D - 1
  hbdry7 : ∀ K ∈ ctx.Ks, ctx.D ≤ 7 → bdryDef ctx.G ctx.D K ≤ 1
  hfive_pair : ctx.D=5 → ctx.Ks.length=3 → ctx.need=3 →
    ∃ A B, (A,B)∈ctx.F ∧ ((0<countGe A 5 ∧ 0<countGe B 2) ∨ (0<countGe A 2 ∧ 0<countGe B 5))
  hneed_count : ∀ B, (∀ K ∈ ctx.Ks, max 1 (bdryDef ctx.G ctx.D K) ≤ B) →
    ctx.need ≤ ctx.Ks.length ∨ ctx.need ≤ (ctx.Ks.length-1)*B ∧
      (Even ctx.D → ctx.D ≤ (ctx.β-ctx.α)*ctx.Ks.length)
  hneed_omit : ∀ K ∈ ctx.Ks, 2 ≤ ctx.Ks.length → ctx.need ≤
    ((ctx.Ks.erase K).map (fun J => (ctx.D - bdryDef ctx.G ctx.D J) / 2)).sum
  hsum_bd : (ctx.Ks.map (fun K => max 1 (bdryDef ctx.G ctx.D K))).sum + ctx.Ks.length ≤ ctx.E_const
  hex_top : ∃ (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ ctx.F),
    2 ≤ a_top[0]'(isValidSeq_length_pos (ctx.hF_val _ hmem).1) ∧
    2 ≤ b_top[0]'(isValidSeq_length_pos (ctx.hF_val _ hmem).2) ∧
    a_top[0]'(isValidSeq_length_pos (ctx.hF_val _ hmem).1) +
      b_top[0]'(isValidSeq_length_pos (ctx.hF_val _ hmem).2) = ctx.D + 2 ∧
    ctx.need ≤ tauAB ctx.G
      (a_top[0]'(isValidSeq_length_pos (ctx.hF_val _ hmem).1) - 1)
      (b_top[0]'(isValidSeq_length_pos (ctx.hF_val _ hmem).2) - 1)
lemma CaseIITopData.swap {ctx : CaseIICtx} (htop : CaseIITopData ctx) :
    CaseIITopData ctx.swap := by
  have hF_sw : ctx.swap.F = ctx.F.image Prod.swap := shiftFam_swap ctx.hS
  refine
    { hk0 := htop.hk0
      hell := by rw [hF_sw, ellFam_image_swap]; exact htop.hell
      hnu := by rw [hF_sw, lenFam_image_swap]; exact htop.hnu
      hL_eq := by rw [hF_sw, targetLFam_image_swap]; exact htop.hL_eq
      hneed_eq := by rw [hF_sw, layerW_image_swap]; exact htop.hneed_eq
      hb_pos_Ks2 := htop.hb_pos_Ks2
      hbdry_bonus := htop.hbdry_bonus
      hbdry3 := htop.hbdry3
      hbdry7 := htop.hbdry7
      hfive_pair := fun degree three need => by
        obtain ⟨A,B,mem,pair⟩ := htop.hfive_pair degree three need
        exact ⟨B,A,hF_sw ▸ Finset.mem_image.mpr ⟨(A,B),mem,rfl⟩,
          pair.elim (fun h=>Or.inr h.symm) (fun h=>Or.inl h.symm)⟩
      hneed_count := htop.hneed_count
      hneed_omit := htop.hneed_omit
      hsum_bd := htop.hsum_bd
      hex_top := ?_ }
  rcases htop.hex_top with ⟨a_top, b_top, hmem, ha3, hb3, hsum, htau⟩
  have hmem_sw : (b_top, a_top) ∈ ctx.swap.F := by
    rw [hF_sw]; exact Finset.mem_image.mpr ⟨(a_top, b_top), hmem, rfl⟩
  refine ⟨b_top, a_top, hmem_sw, hb3, ha3, ?_, ?_⟩
  · change b_top[0]'_ + a_top[0]'_ = ctx.D + 2; omega
  · change ctx.need ≤ tauAB ctx.G _ _
    rwa [tauAB_comm]
theorem CaseIITopData.hfive_source {c : CaseIICtx} (top : CaseIITopData c)
    (degree : c.D=5) (three : c.Ks.length=3) (need : c.need=3) :
    (∃ t∈c.S,t<countGe c.n 5 ∧ c.d-t<countGe c.m 2) ∨
      ∃ t∈c.S,t<countGe c.n 2 ∧ c.d-t<countGe c.m 5 := by
  obtain ⟨A,B,mem,shape⟩ := top.hfive_pair degree three need
  obtain ⟨_,t,ts,i,hi,red,blue⟩ := mem_shiftFam_iff.mp mem
  have zi : i=0 := by have := top.hk0;omega
  simp only [zi,top.hk0,Nat.sub_zero] at red blue
  rw [dropSeqIter_zero (fun y hy => c.hn.2.1 y (List.mem_of_mem_drop hy))] at red
  rw [dropSeqIter_zero (fun y hy => c.hm.2.1 y (List.mem_of_mem_drop hy))] at blue
  change A=c.n.drop t at red
  change B=c.m.drop (c.d-t) at blue
  rw [red,blue] at shape
  simp only [ns_countGe_drop_antitone c.hn.2.2,ns_countGe_drop_antitone c.hm.2.2] at shape
  exact shape.elim (fun h=>Or.inl ⟨t,ts,by omega⟩) (fun h=>Or.inr ⟨t,ts,by omega⟩)
private lemma vertex_set_edge_counts {N : ℕ} (G : SimpleGraph (Fin N)) (U : Finset (Fin N)) :
    (∑ v ∈ U, G.degree v) + (deleteVertsEdges G U).edgeSet.ncard =
        G.edgeSet.ncard + (inducedOn G U).edgeSet.ncard ∧
      (inducedOn G U).edgeSet.ncard ≤ U.card.choose 2 := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    have empty : inducedOn G ∅ = ⊥ := by ext; simp [inducedOn]
    simp [empty, deleteVertsEdges_empty]
  | @insert v U hv ih =>
    let H := inducedOn G (insert v U)
    have outside : (deleteVertsEdges G U).neighborFinset v = G.neighborFinset v \ U := by
      ext u
      simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
      change (_ ∧ v ∉ U ∧ _) ↔ _
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hv, h.2⟩⟩
    have inside : H.neighborFinset v = G.neighborFinset v ∩ U := by
      ext u
      simp only [H, SimpleGraph.mem_neighborFinset, inducedOn_adj, Finset.mem_insert,
        true_or, true_and, Finset.mem_inter]
      exact ⟨fun ⟨h, ha⟩ => ⟨ha, h.resolve_left ha.ne.symm⟩, fun ⟨ha, hu⟩ => ⟨Or.inr hu, ha⟩⟩
    have smaller : deleteVertexEdges H v = inducedOn G U := by
      ext x y; simp only [deleteVertexEdges, H, inducedOn_adj, Finset.mem_insert]
      exact ⟨fun ⟨⟨hx, hy, ha⟩, xne, yne⟩ => ⟨hx.resolve_left xne, hy.resolve_left yne, ha⟩,
        fun ⟨hx, hy, ha⟩ => ⟨⟨Or.inr hx, Or.inr hy, ha⟩, fun e => hv (e ▸ hx), fun e => hv (e ▸ hy)⟩⟩
    have split := Finset.card_sdiff_add_card_inter (G.neighborFinset v) U
    rw [← outside, ← inside, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree,
      card_neighborFinset_eq_degree] at split
    have step := edgeSet_ncard_eq_degree_add_deleteVertexEdges H v
    rw [smaller] at step
    have cap : H.degree v ≤ U.card := by
      rw [← H.card_neighborFinset_eq_degree, inside]
      exact Finset.card_le_card Finset.inter_subset_right
    change _ = _ + H.edgeSet.ncard ∧ H.edgeSet.ncard ≤ _
    rw [Finset.sum_insert hv, deleteVertsEdges_insert, Finset.card_insert_of_notMem hv,
      Nat.choose_succ_succ, Nat.choose_one_right]
    exact ⟨by linarith only [ih.1, step, split,
      edgeSet_ncard_eq_degree_add_deleteVertexEdges (deleteVertsEdges G U) v],
      by linarith only [ih.2, cap, step]⟩
theorem shiftFam_vertex_set_bound {N : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S k))
    (hIH : IH_shift_le k (targetLFam (shiftFam n m d S k)))
    {U : Finset (Fin N)} (hne : U.Nonempty) :
    targetLFam (shiftFam n m d S k) + (∑ v ∈ U, G.degree v) ≤
      G.edgeSet.ncard + (inducedOn G U).edgeSet.ncard +
        ∑ h ∈ Finset.Icc 1 (ellFam (shiftFam n m d S k) 2), min U.card (layerW (shiftFam n m d S k) h) := by
  classical
  let F := shiftFam n m d S k
  let F' := shiftFam n m (d + U.card) (finsetAdd S (Finset.range (U.card + 1))) k
  let I := Finset.Icc 1 (ellFam F 2)
  let cost := ∑ h ∈ I, min U.card (layerW F h)
  change targetLFam F + _ ≤ _ + cost
  have edges := (vertex_set_edge_counts G U).1
  have full : targetLFam F' = ∑ h ∈ I, (layerW F h - U.card) :=
    targetLFam_shiftFam_full_shift hn hm d k hS U.card
  have layers : targetLFam F = ∑ h ∈ I, layerW F h :=
    targetLFam_eq_sum_layerW (isValidFam_shiftFam hn hm d S k)
  have total : targetLFam F' + cost = targetLFam F := by
    rw [full, layers, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun h _ => by omega)
  by_cases zero : cost = 0
  · have all := Finset.sum_eq_zero_iff.mp zero
    have u := Finset.card_pos.mpr hne
    have empty : targetLFam F = 0 := layers.trans (Finset.sum_eq_zero (fun h hh => by
      have := all h hh; omega))
    omega
  · have less : targetLFam F' < targetLFam F := by omega
    have residual : targetLFam F' ≤ (deleteVertsEdges G U).edgeSet.ncard := hIH le_rfl hn hm (finsetAdd_range_le hS)
      (arrowsFam_shiftFam_deleteVertsEdges hn hm hS hG U) less
    omega
def CaseIICtx.HasDegreeCut (c : CaseIICtx) : Prop :=
  ∃ U : Finset (Fin c.N), U.Nonempty ∧ (∀ v ∈ U, c.G.degree v = c.D) ∧
    (∑ h ∈ Icc 1 (c.D + 1), min U.card (layerW c.F h)) + (inducedOn c.G U).edgeSet.ncard ≤
      U.card * c.D
lemma CaseIITopData.goal_iff {c : CaseIICtx} (top : CaseIITopData c) :
    c.Goal ↔ targetLFam c.F ≤ c.G.edgeSet.ncard := by
  rw [targetLFam_eq_sum_layerW_D c.hF_val top.hell, sum_Icc_succ_top (by omega)]
  simp only [CaseIICtx.Goal, top.hneed_eq]
theorem caseII_close_of_degree_cut (c : CaseIICtx) (top : CaseIITopData c)
    (pays : c.HasDegreeCut) : c.Goal := by
  classical
  obtain ⟨U, hne, hd, hpay⟩ := pays
  have bound := shiftFam_vertex_set_bound c.hn c.hm c.hS c.hG
    (show IH_shift_le c.k (targetLFam c.F) from top.hL_eq ▸ c.hIH) hne
  change targetLFam c.F + (∑ v ∈ U, c.G.degree v) ≤ c.G.edgeSet.ncard +
    (inducedOn c.G U).edgeSet.ncard + (∑ h ∈ Icc 1 (ellFam c.F 2), min U.card (layerW c.F h)) at bound
  rw [sum_congr rfl hd, sum_const, nsmul_eq_mul, top.hell] at bound
  exact top.goal_iff.mpr (by linarith only [bound, hpay])
theorem caseII_close_of_extraction_cost (c : CaseIICtx) (top : CaseIITopData c)
    (pays : targetLFam c.F ≤ c.D * c.Δ + c.E_const + targetLFam c.F') : c.Goal := by
  have residual : targetLFam c.F' ≤ c.H.edgeSet.ncard :=
    c.hIH le_rfl c.hn c.hm c.hS' c.hH_arr c.hF'_lt
  exact top.goal_iff.mpr (pays.trans ((Nat.add_le_add_left residual _).trans c.he_tot))
def CaseIICtx.HasComponentCut (c : CaseIICtx) : Prop :=
  ∃ L : List (Finset (Fin c.N)), L.Sublist c.Ks ∧ L ≠ [] ∧
    let w := (L.map (fun K => K.card / 2)).sum
    let R := shiftFam c.n c.m (c.d + w) (finsetAdd c.S (achievableSet L ∅)) c.k
    targetLFam c.F ≤ (L.map (fun K => (inducedOn c.G K).edgeSet.ncard)).sum + targetLFam R
theorem caseII_close_of_component_cut (c : CaseIICtx) (top : CaseIITopData c)
    (pays : c.HasComponentCut) : c.Goal := by
  obtain ⟨L, sub, ne, pay⟩ := pays
  have nd := c.hnd.sublist sub
  have disj := c.hdisj.sublist sub
  have comp (K) (hK : K ∈ L) := (c.hcomp K (sub.subset hK)).toOddDegDComp
  let w := (L.map (fun K => K.card / 2)).sum
  let A := finsetAdd c.S (achievableSet L ∅)
  let R := shiftFam c.n c.m (c.d + w) A c.k
  have weight : (L.map (fun K => (K.card - 1) / 2)).sum = w := by
    congr 1
    exact List.map_congr_left (fun K hK => by have := oddDegDComp_card_eq (comp K hK); omega)
  have wpos : 1 ≤ w := by
    have big := (comp _ (List.head_mem ne)).hge
    have member := List.le_sum_of_mem (List.mem_map_of_mem
      (f := fun K : Finset (Fin c.N) => K.card / 2) (List.head_mem ne))
    have := c.hD5
    exact (show 1 ≤ (L.head ne).card / 2 by omega).trans member
  have hD := c.hD5
  have small := targetLFam_shiftFam_extract_lt (by omega : 3 ≤ c.D) c.hn c.hm c.hS top.hell
    nd comp (X := ∅) (by simpa only [weight, card_empty, add_zero] using wpos)
  rw [weight, card_empty, add_zero] at small
  change targetLFam R < targetLFam c.F at small
  rw [← top.hL_eq] at small
  have arr := arrowsFam_shiftFam_of_oddDegD_extract c.hn c.hm c.hS c.hG L nd disj ∅
  have residual : ArrowsFam (delIntEdgesList c.G L) R := by
    simpa only [deleteVertsEdges_empty, card_empty, add_zero, R, A, w] using arr
  have valid : ∀ z ∈ A, z ≤ c.d + w := by
    intro z hz
    obtain ⟨x,hx,t,ht,rfl⟩ := mem_finsetAdd_iff.mp hz
    have cap := achievableSet_le_delta nd ht
    simp only [card_empty, add_zero] at cap
    exact Nat.add_le_add (c.hS x hx) cap
  have ih := c.hIH le_rfl c.hn c.hm valid residual small
  have edge := delIntEdgesList_edges_sum c.G L disj
  exact top.goal_iff.mpr (pay.trans (edge ▸ Nat.add_le_add_left ih _))
end Erdos561
end Mod129
section Mod130
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
theorem component_partition_gain (ctx : CaseIICtx) {K_star : Finset (Fin ctx.N)}
    (star : K_star ∈ ctx.Ks) {P : Finset (Finset (Fin ctx.N))}
    (sub : P ⊆ ctx.Ks.toFinset.erase K_star) {u v : ℕ} (hu : 2 ≤ u) (hv : 2 ≤ v) :
    let R := ctx.Ks.toFinset.erase K_star \ P
    let mass (S : Finset (Finset (Fin ctx.N))) := ∑ K ∈ S, K.card / 2
    let quota (S : Finset (Finset (Fin ctx.N))) (d : ℕ) :=
      ∑ K ∈ S, (K.card + bdryDef ctx.G ctx.D K) / (d + 1)
    let G := (mass P - quota P u) + (mass R - quota R v)
    quota P u ≤ mass P ∧ quota R v ≤ mass R ∧
      (∀ K ∈ ctx.Ks, K ≠ K_star →
        K.card / 2 - gap2Q (K.card / 2) (bdryDef ctx.G ctx.D K) 2 ≤ G) ∧
      (2 ≤ ctx.Ks.length → bdryDef ctx.G ctx.D K_star ≤ 6 * G + 1) := by
  intro R mass quota G
  have bound {K : Finset (Fin ctx.N)} (mem : K ∈ ctx.Ks) {d : ℕ} (hd : 2 ≤ d) :
      (K.card + bdryDef ctx.G ctx.D K) / (d + 1) ≤ K.card / 2 := by
    have size := ctx.hK_bounds mem
    have le := Nat.div_le_div_left (a := K.card + bdryDef ctx.G ctx.D K) (by omega : 3 ≤ d+1) (by decide)
    have odd := ctx.hodd K mem
    omega
  have subsetR : R ⊆ ctx.Ks.toFinset.erase K_star := Finset.sdiff_subset
  have member {S : Finset (Finset (Fin ctx.N))} (hs : S ⊆ ctx.Ks.toFinset.erase K_star)
      {K : Finset (Fin ctx.N)} (mem : K ∈ S) : K ∈ ctx.Ks :=
    List.mem_toFinset.mp (Finset.mem_of_mem_erase (hs mem))
  have entry {S : Finset (Finset (Fin ctx.N))} (hs : S ⊆ ctx.Ks.toFinset.erase K_star)
      {d : ℕ} (hd : 2 ≤ d) {K : Finset (Fin ctx.N)} (mem : K ∈ S) :
      K.card / 2 - gap2Q (K.card / 2) (bdryDef ctx.G ctx.D K) 2 ≤ mass S - quota S d := by
    have rest := Finset.sum_le_sum (s := S.erase K) (fun L h => bound (member hs (Finset.mem_of_mem_erase h)) hd)
    have left := Finset.sum_erase_add S (fun L => L.card / 2) mem
    have right := Finset.sum_erase_add S (fun L => (L.card + bdryDef ctx.G ctx.D L) / (d + 1)) mem
    have atTwo : (K.card + bdryDef ctx.G ctx.D K) / (d+1) ≤ gap2Q (K.card/2) (bdryDef ctx.G ctx.D K) 2 := by
      unfold gap2Q
      rw [← ctx.hodd K (member hs mem)]
      exact Nat.div_le_div_left (by omega) (by decide)
    dsimp only [mass, quota]
    omega
  have each (K : Finset (Fin ctx.N)) (mem : K ∈ ctx.Ks) (ne : K ≠ K_star) :
      K.card / 2 - gap2Q (K.card/2) (bdryDef ctx.G ctx.D K) 2 ≤ G := by
    by_cases left : K ∈ P
    · exact (entry sub hu left).trans (Nat.le_add_right ..)
    · have right : K ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨ne,List.mem_toFinset.mpr mem⟩,left⟩
      exact (entry subsetR hv right).trans (Nat.le_add_left ..)
  refine ⟨Finset.sum_le_sum fun _ h => bound (member sub h) hu,
    Finset.sum_le_sum fun _ h => bound (member subsetR h) hv, each, ?_⟩
  intro two
  have positive : 0 < (ctx.Ks.toFinset.erase K_star).card := by
    rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr star), List.toFinset_card_of_nodup ctx.hnd]
    omega
  obtain ⟨L,mem⟩ := Finset.card_pos.mp positive
  obtain ⟨ne,inside⟩ := Finset.mem_erase.mp mem
  have lm := List.mem_toFinset.mp inside
  have saved := each L lm ne
  have cost := (w_sub_q2_of_b ctx.hD5 (ctx.hK_bounds star).1 (ctx.hK_bounds lm).2.2.2 (ctx.hK_bounds lm).1).2
  unfold gap2Q at saved
  omega
private theorem untrapped_bad_component_gain (ctx : CaseIICtx) {h : ℕ}
    (hh : h ∈ Finset.Icc 2 ctx.D) (hnotT : h ∉ ctx.T) (hnotZO : ¬ IsZOCovered ctx h)
    {K_star : Finset (Fin ctx.N)} (hK : K_star ∈ ctx.Ks) :
    ∃ u v G : ℕ, 2 ≤ u ∧ 2 ≤ v ∧ u + v = h + 1 ∧ ¬ (Even (u - 1) ∧ Even (v - 1)) ∧
      (2 ≤ ctx.Ks.length → bdryDef ctx.G ctx.D K_star ≤ 6 * G + 1) ∧
      ((layerW ctx.F h - ctx.Δ) + (K_star.card / 2 + G - gap2Q (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) u) ≤
          tauAB ctx.H (u - 1) (v - 1) ∨
       (layerW ctx.F h - ctx.Δ) + (K_star.card / 2 + G - gap2Q (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) v) ≤
          tauAB ctx.H (u - 1) (v - 1)) := by
  have hh2 : 2 ≤ h := (Finset.mem_Icc.mp hh).1
  have hWh_le : layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h := by
    by_contra hgt; push Not at hgt
    exact hnotT (mem_trappedLayers_iff.mpr ⟨hh, hgt⟩)
  have hpos : 1 ≤ layerW ctx.F' h := by
    by_contra h0; push Not at h0
    exact hnotZO ⟨0, h - 1, by omega, Or.inl rfl, by omega⟩
  obtain ⟨z', hz', U', V', hU'1, hV'1, hUV', hAn, hBm, hEq⟩ :=
    layerW_shiftFam_achieved_UV ctx.hn ctx.hm ctx.hS' (by omega) hpos
  change layerW ctx.F' h = countGe ctx.n U' + countGe ctx.m V' - (ctx.d + ctx.Δ) - 1 at hEq
  have hz'_le := ctx.hS' z' hz'
  have hU'_ge : ctx.k + 2 ≤ U' := by
    by_contra hlt; push Not at hlt
    let c := U' - 1
    have hc : c ≤ ctx.k := by omega
    let a0 := dropSeqIter (ctx.n.drop z') c
    let b0 := dropSeqIter (ctx.m.drop (ctx.d + ctx.Δ - z')) (ctx.k - c)
    have hca : countGe a0 1 = countGe ctx.n U' - z' := by
      dsimp only [a0]; rw [caseII_countGe_dropSeqIter _ c 1 le_rfl, ns_countGe_drop_antitone ctx.hn.2.2]
      have : 1 + c = U' := by omega
      rw [this]
    have hcb : countGe b0 h = countGe ctx.m V' - (ctx.d + ctx.Δ - z') := by
      dsimp only [b0]; rw [caseII_countGe_dropSeqIter _ (ctx.k - c) h (by omega), ns_countGe_drop_antitone ctx.hm.2.2]
      have : h + (ctx.k - c) = V' := by omega
      rw [this]
    have ha0_ne : a0 ≠ [] := fun hn0 => by
      have h0 : countGe a0 1 = 0 := by rw [hn0]; simp [countGe]
      omega
    have hb0_ne : b0 ≠ [] := fun hn0 => by
      have h0 : countGe b0 h = 0 := by rw [hn0]; simp [countGe]
      omega
    have hmem : (a0, b0) ∈ ctx.F' := by
      rw [CaseIICtx.F', mem_shiftFam_iff]; exact ⟨⟨ha0_ne, hb0_ne⟩, z', hz', c, hc, rfl, rfl⟩
    have htau := tauAB_ge_of_arrows (a := a0) (b := b0) (ctx.hH_arr _ hmem) (u := 1) (v := h)
      le_rfl (by omega) (by omega) (by omega)
    rw [hca, hcb] at htau
    exact hnotZO ⟨0, h - 1, by omega, Or.inl rfl, by
      change layerW ctx.F h ≤ ctx.Δ + tauAB ctx.H (1 - 1) (h - 1); omega⟩
  have hV'_ge : ctx.k + 2 ≤ V' := by
    by_contra hlt; push Not at hlt
    let c := ctx.k - (V' - 1)
    have hc : c ≤ ctx.k := by omega
    let a0 := dropSeqIter (ctx.n.drop z') c
    let b0 := dropSeqIter (ctx.m.drop (ctx.d + ctx.Δ - z')) (ctx.k - c)
    have hca : countGe a0 h = countGe ctx.n U' - z' := by
      dsimp only [a0]; rw [caseII_countGe_dropSeqIter _ c h (by omega), ns_countGe_drop_antitone ctx.hn.2.2]
      have : h + c = U' := by omega
      rw [this]
    have hcb : countGe b0 1 = countGe ctx.m V' - (ctx.d + ctx.Δ - z') := by
      dsimp only [b0]; rw [caseII_countGe_dropSeqIter _ (ctx.k - c) 1 le_rfl, ns_countGe_drop_antitone ctx.hm.2.2]
      have : 1 + (ctx.k - c) = V' := by omega
      rw [this]
    have ha0_ne : a0 ≠ [] := fun hn0 => by
      have h0 : countGe a0 h = 0 := by rw [hn0]; simp [countGe]
      omega
    have hb0_ne : b0 ≠ [] := fun hn0 => by
      have h0 : countGe b0 1 = 0 := by rw [hn0]; simp [countGe]
      omega
    have hmem : (a0, b0) ∈ ctx.F' := by
      rw [CaseIICtx.F', mem_shiftFam_iff]; exact ⟨⟨ha0_ne, hb0_ne⟩, z', hz', c, hc, rfl, rfl⟩
    have htau := tauAB_ge_of_arrows (a := a0) (b := b0) (ctx.hH_arr _ hmem) (u := h) (v := 1)
      (by omega) le_rfl (by omega) (by omega)
    rw [hca, hcb] at htau
    exact hnotZO ⟨h - 1, 0, by omega, Or.inr (Or.inl rfl), by
      change layerW ctx.F h ≤ ctx.Δ + tauAB ctx.H (h - 1) (1 - 1); omega⟩
  let u := U'
  let v := V' - ctx.k
  have hu2 : 2 ≤ u := by omega
  have hv2 : 2 ≤ v := by omega
  have huv : u + v = h + 1 := by omega
  have hnotEE : ¬ (Even (u - 1) ∧ Even (v - 1)) := by
    intro hEE
    let a0 := ctx.n.drop z'
    let b0 := dropSeqIter (ctx.m.drop (ctx.d + ctx.Δ - z')) ctx.k
    have hca : countGe a0 u = countGe ctx.n U' - z' := ns_countGe_drop_antitone ctx.hn.2.2 z' U'
    have hcb : countGe b0 v = countGe ctx.m V' - (ctx.d + ctx.Δ - z') := by
      dsimp only [b0]; rw [caseII_countGe_dropSeqIter _ ctx.k v (by omega), ns_countGe_drop_antitone ctx.hm.2.2]
      have : v + ctx.k = V' := by omega
      rw [this]
    have ha0_ne : a0 ≠ [] := fun hn0 => by
      have h0 : countGe a0 u = 0 := by rw [hn0]; simp [countGe]
      omega
    have hb0_ne : b0 ≠ [] := fun hn0 => by
      have h0 : countGe b0 v = 0 := by rw [hn0]; simp [countGe]
      omega
    have hmem : (a0, b0) ∈ ctx.F' := by
      rw [CaseIICtx.F', mem_shiftFam_iff]
      refine ⟨⟨ha0_ne, hb0_ne⟩, z', hz', 0, Nat.zero_le _,
        (dropSeqIter_zero (fun y hy => ctx.hn.2.1 y (List.mem_of_mem_drop hy))).symm, by simp [b0]⟩
    have htau := tauAB_ge_of_arrows (a := a0) (b := b0) (ctx.hH_arr _ hmem) (u := u) (v := v)
      (by omega) (by omega) (by omega) (by omega)
    rw [hca, hcb] at htau
    exact hnotZO ⟨u - 1, v - 1, by omega, Or.inr (Or.inr hEE), by omega⟩
  rcases mem_finsetAdd_iff.mp hz' with ⟨x', hx'S, w', hw'A, rfl⟩
  rcases mem_achievableSet_iff.mp hw'A with ⟨Ks₁', hKs₁', r', hr'X, rfl⟩
  obtain ⟨X_R, hXR_sub, hXR_card⟩ := Finset.exists_subset_card_eq hr'X
  set X_B := ctx.X \ X_R
  have hXB_card : X_B.card = ctx.X.card - r' := by
    rw [Finset.card_sdiff_of_subset hXR_sub, hXR_card]
  set G₁ := deleteVertsEdges ctx.G X_R
  let a0 := ctx.n.drop x'
  let b0 := dropSeqIter (ctx.m.drop (ctx.d - x')) ctx.k
  have hx'd := ctx.hS x' hx'S
  have hwle := achievableSet_le_delta ctx.hnd hw'A
  have hΔ_def0 : ctx.Δ = (ctx.Ks.map (fun K => K.card / 2)).sum + ctx.X.card := rfl
  have hca0 : countGe a0 u = countGe ctx.n U' - x' := ns_countGe_drop_antitone ctx.hn.2.2 x' U'
  have hcb0 : countGe b0 v = countGe ctx.m V' - (ctx.d - x') := by
    dsimp only [b0]; rw [caseII_countGe_dropSeqIter _ ctx.k v (by omega), ns_countGe_drop_antitone ctx.hm.2.2]
    have : v + ctx.k = V' := by omega
    rw [this]
  have ha0_ne : a0 ≠ [] := fun hn0 => by
    have h0 : countGe a0 u = 0 := by rw [hn0]; simp [countGe]
    omega
  have hb0_ne : b0 ≠ [] := fun hn0 => by
    have h0 : countGe b0 v = 0 := by rw [hn0]; simp [countGe]
    omega
  have hmemF : (a0, b0) ∈ ctx.F := by
    rw [CaseIICtx.F, mem_shiftFam_iff]
    exact ⟨⟨ha0_ne, hb0_ne⟩, x', hx'S, 0, Nat.zero_le _,
      (dropSeqIter_zero (fun y hy => ctx.hn.2.1 y (List.mem_of_mem_drop hy))).symm, by simp [b0]⟩
  have ha0_val : IsValidSeq a0 := (ctx.hF_val _ hmemF).1
  have hb0_val : IsValidSeq b0 := (ctx.hF_val _ hmemF).2
  have hr'_lt : r' < a0.length := by
    have h1 : countGe a0 u ≤ a0.length := by
      rw [← ns_countGe_one_eq_length ha0_val]; exact countGe_antitone_val a0 (by omega)
    omega
  have hG1_arr : Arrows G₁ (starForestL (a0.drop r')) (starForestL b0) := by
    have h := arrows_symm (arrows_deleteVertsEdges_right hb0_val ha0_val (arrows_symm (ctx.hG _ hmemF)) X_R (by omega))
    rwa [hXR_card] at h
  have ha1_val : IsValidSeq (a0.drop r') := isValidSeq_drop ha0_val r' hr'_lt
  have hH_eq : deleteVertsEdges (delIntEdgesList G₁ ctx.Ks) X_B = ctx.H := by
    ext p q
    simp only [CaseIICtx.H, G₁, X_B, deleteVertsEdges, delIntEdgesList_adj_iff, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨⟨hG, hpR, hqR⟩, hnotK⟩, hpB, hqB⟩
      refine ⟨⟨hG, hnotK⟩, fun hpX => hpB ⟨hpX, hpR⟩, fun hqX => hqB ⟨hqX, hqR⟩⟩
    · rintro ⟨⟨hG, hnotK⟩, hpX, hqX⟩
      refine ⟨⟨⟨hG, fun h => hpX (hXR_sub h), fun h => hqX (hXR_sub h)⟩, hnotK⟩,
        fun h => hpX h.1, fun h => hqX h.1⟩
  have hbf1 : ∀ K ∈ ctx.Ks, ∑ x ∈ K, (delIntEdgesList G₁ ctx.Ks).degree x ≤ bdryDef ctx.G ctx.D K := by
    intro K hKm
    refine le_trans (Finset.sum_le_sum (fun x _ => ?_)) (sum_degree_delIntEdgesList_le_bdryDef hKm (ctx.hcomp K hKm))
    rw [← (delIntEdgesList G₁ ctx.Ks).card_neighborFinset_eq_degree,
        ← (delIntEdgesList ctx.G ctx.Ks).card_neighborFinset_eq_degree]
    refine Finset.card_le_card (fun w hw => ?_)
    rw [mem_neighborFinset, delIntEdgesList_adj_iff] at hw ⊢
    exact ⟨(deleteVertsEdges_le ctx.G X_R) hw.1, hw.2⟩
  have hKcard := ctx.hodd K_star hK
  have hKb := ctx.hK_bounds hK
  have hsum_all : ∑ K ∈ ctx.Ks.toFinset, K.card / 2 = (ctx.Ks.map (fun K => K.card / 2)).sum :=
    List.sum_toFinset _ ctx.hnd
  have hΔ_def : ctx.Δ = (ctx.Ks.map (fun K => K.card / 2)).sum + ctx.X.card := rfl
  by_cases hKin : K_star ∈ Ks₁'
  · set Ks₁ := Ks₁'.erase K_star
    have hKs₁_sub : Ks₁ ⊆ ctx.Ks.toFinset.erase K_star := Finset.erase_subset_erase K_star hKs₁'
    set Ks₂ := (ctx.Ks.toFinset.erase K_star) \ Ks₁
    let Q₁ := ∑ K ∈ Ks₁, (K.card + bdryDef ctx.G ctx.D K) / (u + 1)
    let Q₂ := ∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) / (v + 1)
    have hW₁_eq : (∑ K ∈ Ks₁, K.card / 2) + K_star.card / 2 = ∑ K ∈ Ks₁', K.card / 2 := by
      have := Finset.add_sum_erase Ks₁' (fun K => K.card / 2) hKin; dsimp only [Ks₁]; omega
    have hW₂_eq : (∑ K ∈ Ks₂, K.card / 2) + (∑ K ∈ Ks₁', K.card / 2) = (ctx.Ks.map (fun K => K.card / 2)).sum := by
      have h1 := Finset.sum_sdiff (f := fun K : Finset (Fin ctx.N) => K.card / 2) hKs₁_sub
      have h2 := Finset.add_sum_erase ctx.Ks.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hK)
      dsimp only [Ks₂]; omega
    set G := ((∑ K ∈ Ks₁, K.card / 2) - Q₁) + ((∑ K ∈ Ks₂, K.card / 2) - Q₂)
    have gains := component_partition_gain ctx hK hKs₁_sub hu2 hv2
    have hQ₁_bound : Q₁ ≤ ∑ K ∈ Ks₁, K.card / 2 := gains.1
    have hQ₂_bound : Q₂ ≤ ∑ K ∈ Ks₂, K.card / 2 := gains.2.1
    have hbG : 2 ≤ ctx.Ks.length → bdryDef ctx.G ctx.D K_star ≤ 6 * G + 1 := gains.2.2.2
    have hca1 : countGe (a0.drop r') u = (countGe ctx.n U' - (x' + ((∑ K ∈ Ks₁', K.card / 2) + r'))) +
        (∑ K ∈ Ks₁, K.card / 2) + K_star.card / 2 := by
      rw [ns_countGe_drop_antitone ha0_val.2.2, hca0]; omega
    have hcb1 : countGe b0 v = (countGe ctx.m V' - (ctx.d + ctx.Δ - (x' + ((∑ K ∈ Ks₁', K.card / 2) + r')))) +
        (∑ K ∈ Ks₂, K.card / 2) + X_B.card := by
      rw [hcb0]; omega
    have hcap_le : starPackCapGe (a0.drop r') u (K_star.card - 0 + (noTrigBCap (bdryDef ctx.G ctx.D K_star) u v - 0)) ≤
        gap2Q (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) u := by
      rw [Nat.sub_zero, Nat.sub_zero, hKcard]
      refine le_trans (starPackCapGe_le_div _ u _) ?_
      unfold gap2Q
      have hbc : noTrigBCap (bdryDef ctx.G ctx.D K_star) u v ≤ bdryDef ctx.G ctx.D K_star := by
        unfold noTrigBCap; split_ifs <;> omega
      exact Nat.div_le_div_right (by omega)
    have hq_lt := gap2Q_lt_w (w := K_star.card / 2) (bstar := bdryDef ctx.G ctx.D K_star) hKb.2.2.1 (by omega) hu2
    have hobs := lemma43_multi_smart (u := u) (v := v) (t := 0) ha1_val hb0_val hG1_arr ctx.hdisj hK hKs₁_sub (X := X_B) hbf1
      hu2 (by omega) (Nat.zero_le _)
      (by change starPackCapGe (a0.drop r') u _ + Q₁ < countGe (a0.drop r') u; omega)
      (by change Q₂ + X_B.card + 0 < countGe b0 v; omega)
    dsimp only at hobs
    rw [hH_eq] at hobs
    change countGe (a0.drop r') u + countGe b0 v ≤ starPackCapGe (a0.drop r') u _ + Q₁ + Q₂ + X_B.card + 0 + 1 +
      tauAB ctx.H (u - 1) (v - 1) at hobs
    exact ⟨u, v, G, hu2, hv2, huv, hnotEE, hbG, Or.inl (by omega)⟩
  · have hKs₁_sub : Ks₁' ⊆ ctx.Ks.toFinset.erase K_star := fun K hKm =>
      Finset.mem_erase.mpr ⟨fun heq => hKin (heq ▸ hKm), hKs₁' hKm⟩
    set Ks₂ := (ctx.Ks.toFinset.erase K_star) \ Ks₁'
    let Q₁ := ∑ K ∈ Ks₁', (K.card + bdryDef ctx.G ctx.D K) / (u + 1)
    let Q₂ := ∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) / (v + 1)
    have hW₂_eq : (∑ K ∈ Ks₂, K.card / 2) + K_star.card / 2 + (∑ K ∈ Ks₁', K.card / 2) =
        (ctx.Ks.map (fun K => K.card / 2)).sum := by
      have h1 := Finset.sum_sdiff (f := fun K : Finset (Fin ctx.N) => K.card / 2) hKs₁_sub
      have h2 := Finset.add_sum_erase ctx.Ks.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hK)
      dsimp only [Ks₂]; omega
    set G := ((∑ K ∈ Ks₁', K.card / 2) - Q₁) + ((∑ K ∈ Ks₂, K.card / 2) - Q₂)
    have gains := component_partition_gain ctx hK hKs₁_sub hu2 hv2
    have hQ₁_bound : Q₁ ≤ ∑ K ∈ Ks₁', K.card / 2 := gains.1
    have hQ₂_bound : Q₂ ≤ ∑ K ∈ Ks₂, K.card / 2 := gains.2.1
    have hbG : 2 ≤ ctx.Ks.length → bdryDef ctx.G ctx.D K_star ≤ 6 * G + 1 := gains.2.2.2
    have hca1 : countGe (a0.drop r') u = (countGe ctx.n U' - (x' + ((∑ K ∈ Ks₁', K.card / 2) + r'))) +
        (∑ K ∈ Ks₁', K.card / 2) := by
      rw [ns_countGe_drop_antitone ha0_val.2.2, hca0]; omega
    have hcb1 : countGe (b0.drop X_B.card) v = (countGe ctx.m V' - (ctx.d + ctx.Δ - (x' + ((∑ K ∈ Ks₁', K.card / 2) + r')))) +
        (∑ K ∈ Ks₂, K.card / 2) + K_star.card / 2 := by
      rw [ns_countGe_drop_antitone hb0_val.2.2, hcb0]; omega
    have hcap_le : starPackCapGe (b0.drop X_B.card) v (K_star.card - 0 + (noTrigBCap (bdryDef ctx.G ctx.D K_star) u v - 0)) ≤
        gap2Q (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) v := by
      rw [Nat.sub_zero, Nat.sub_zero, hKcard]
      refine le_trans (starPackCapGe_le_div _ v _) ?_
      unfold gap2Q
      have hbc : noTrigBCap (bdryDef ctx.G ctx.D K_star) u v ≤ bdryDef ctx.G ctx.D K_star := by
        unfold noTrigBCap; split_ifs <;> omega
      exact Nat.div_le_div_right (by omega)
    have hq_lt := gap2Q_lt_w (w := K_star.card / 2) (bstar := bdryDef ctx.G ctx.D K_star) hKb.2.2.1 (by omega) hv2
    have hobs := lemma43_multi_smart_symm (u := u) (v := v) (t := 0) ha1_val hb0_val hG1_arr ctx.hdisj hK hKs₁_sub (X := X_B) hbf1
      (by omega) hv2 (Nat.zero_le _)
      (by change starPackCapGe (b0.drop X_B.card) v _ + Q₂ < countGe (b0.drop X_B.card) v; omega)
      (by change Q₁ + 0 < countGe (a0.drop r') u; omega)
    dsimp only at hobs
    rw [hH_eq] at hobs
    change countGe (a0.drop r') u + countGe (b0.drop X_B.card) v ≤
      starPackCapGe (b0.drop X_B.card) v _ + Q₁ + Q₂ + 0 + 1 + tauAB ctx.H (u - 1) (v - 1) at hobs
    exact ⟨u, v, G, hu2, hv2, huv, hnotEE, hbG, Or.inr (by omega)⟩
theorem untrapped_bad_multi_obstruction (ctx : CaseIICtx) {h : ℕ}
    (hh : h ∈ Finset.Icc 2 ctx.D) (hnotT : h ∉ ctx.T) (hnotZO : ¬ IsZOCovered ctx h)
    {K_star : Finset (Fin ctx.N)} (hK : K_star ∈ ctx.Ks) (hKs2 : 2 ≤ ctx.Ks.length) :
    ∃ u v G : ℕ, 2 ≤ u ∧ 2 ≤ v ∧ u + v = h + 1 ∧ ¬ (Even (u - 1) ∧ Even (v - 1)) ∧
      bdryDef ctx.G ctx.D K_star ≤ 6 * G + 1 ∧
      ((layerW ctx.F h - ctx.Δ) + (K_star.card / 2 + G - gap2Q (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) u) ≤
          tauAB ctx.H (u - 1) (v - 1) ∨
       (layerW ctx.F h - ctx.Δ) + (K_star.card / 2 + G - gap2Q (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) v) ≤
          tauAB ctx.H (u - 1) (v - 1)) := by
  obtain ⟨u, v, G, hu, hv, huv, parity, budget, width⟩ :=
    untrapped_bad_component_gain ctx hh hnotT hnotZO hK
  exact ⟨u, v, G, hu, hv, huv, parity, budget hKs2, width⟩
theorem untrapped_bad_pack_obstruction (ctx : CaseIICtx) {h : ℕ}
    (hh : h ∈ Finset.Icc 2 ctx.D) (hnotT : h ∉ ctx.T) (hnotZO : ¬ IsZOCovered ctx h)
    {K_star : Finset (Fin ctx.N)} (hK : K_star ∈ ctx.Ks) :
    ∃ u v : ℕ, 2 ≤ u ∧ 2 ≤ v ∧ u + v = h + 1 ∧ ¬ (Even (u - 1) ∧ Even (v - 1)) ∧
      ((layerW ctx.F h - ctx.Δ) + (K_star.card / 2 - gap2Q (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) u) ≤
          tauAB ctx.H (u - 1) (v - 1) ∨
       (layerW ctx.F h - ctx.Δ) + (K_star.card / 2 - gap2Q (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) v) ≤
          tauAB ctx.H (u - 1) (v - 1)) := by
  obtain ⟨u, v, G, hu, hv, huv, parity, _, width⟩ :=
    untrapped_bad_component_gain ctx hh hnotT hnotZO hK
  refine ⟨u, v, hu, hv, huv, parity, ?_⟩
  rcases width with red | blue
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)
private lemma list_headD_eq_getElem0 (l : List ℕ) (hl : 0 < l.length) : l.headD 0 = l[0] := by
  cases l with
  | nil => simp at hl
  | cons _ _ => rfl
lemma F_red_dominates_UV (ctx : CaseIICtx) {K_star : Finset (Fin ctx.N)} (hK : K_star ∈ ctx.Ks)
    {y₀ U₀ V₀ : ℕ} (hy₀ : y₀ ∈ ctx.S_rest K_star)
    (hred_pos : y₀ < exactRemQKCount ctx.n (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) ctx.k U₀)
    (hblue_pos : ctx.d + ctx.Δ_rest K_star - y₀ < countGe ctx.m V₀)
    {h U V : ℕ} (hh : 1 ≤ h) (hU1 : 1 ≤ U) (hV1 : 1 ≤ V) (hUV : U + V = h + ctx.k + 1)
    (hU_le : U ≤ U₀) (hV_le : V ≤ V₀) :
    countGe ctx.n U + countGe ctx.m V +
      (K_star.card / 2 - if U ≤ ctx.k then K_star.card / 2 else
        min (K_star.card / 2) (gap2Q (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) (U - ctx.k))) ≤
      ctx.d + ctx.Δ + 1 + layerW (ctx.F_red K_star) h := by
  have hU_pos : y₀ < exactRemQKCount ctx.n (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) ctx.k U :=
    lt_of_lt_of_le hred_pos (exactRemQKCount_antitone ctx.n _ _ _ hU_le)
  have hV_pos : ctx.d + ctx.Δ_rest K_star - y₀ < countGe ctx.m V :=
    lt_of_lt_of_le hblue_pos (countGe_antitone_val ctx.m hV_le)
  have hnt : 1 ≤ exactRemQKCount ctx.n (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) ctx.k 1 :=
    lt_of_le_of_lt (Nat.zero_le y₀) (lt_of_lt_of_le hU_pos (exactRemQKCount_antitone ctx.n _ _ _ hU1))
  have hge := layerW_shiftFam_ge_of_UV (isValidSeq_exactRemQK _ _ _ _ hnt) ctx.hm (ctx.hS_rest K_star)
    hy₀ hh hU1 hV1 hUV (by rw [countGe_exactRemQK _ _ _ _ hU1]; exact hU_pos) hV_pos
  rw [countGe_exactRemQK _ _ _ _ hU1] at hge
  have hsub : countGe ctx.n U - (if U ≤ ctx.k then K_star.card / 2 else
        min (K_star.card / 2) (gap2Q (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) (U - ctx.k))) ≤
      exactRemQKCount ctx.n (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) ctx.k U := by
    by_cases hUhd : U ≤ ctx.n.headD 0
    · exact exactRemQKCount_ge_sub ctx.n (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) ctx.k le_rfl hUhd
    · have h0 : countGe ctx.n U = 0 := by
        rw [countGe_eq_card_fin, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _
        have hi0 : ctx.n[i] ≤ ctx.n[0]'(isValidSeq_length_pos ctx.hn) :=
          isValidSeq_antitone ctx.hn
            (show (⟨0, isValidSeq_length_pos ctx.hn⟩ : Fin ctx.n.length) ≤ i from Fin.mk_le_mk.mpr (Nat.zero_le _))
        have hhd := list_headD_eq_getElem0 ctx.n (isValidSeq_length_pos ctx.hn)
        omega
      omega
  have hΔ := ctx.Δ_eq_Δ_rest_add hK
  have hy_le := ctx.hS_rest K_star y₀ hy₀
  change _ ≤ layerW (ctx.F_red K_star) h at hge
  split_ifs at hsub ⊢ <;> omega
end Erdos561
end Mod130
section Mod131
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma list_sum_eq_len_add_excessSum {l : List ℕ} (hl : IsValidSeq l) :
    l.sum = l.length + excessSum l := by
  unfold excessSum
  have h1 : l.sum = ∑ r : Fin l.length, l[r] := by
    conv_lhs => rw [← List.ofFn_getElem (xs := l)]
    rw [List.sum_ofFn]; rfl
  rw [h1]
  have h2 : ∑ r : Fin l.length, l[r] = ∑ r : Fin l.length, (1 + (l[r] - 1)) :=
    Finset.sum_congr rfl (fun r _ => by
      have hr : 1 ≤ l[r] := hl.2.1 _ (List.getElem_mem r.isLt)
      omega)
  rw [h2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
lemma sum_Icc_countGe_eq_sum {l : List ℕ} (hl : IsValidSeq l) {M : ℕ}
    (hM1 : 1 ≤ M) (hle : ∀ x ∈ l, x ≤ M) :
    ∑ u ∈ Finset.Icc 1 M, countGe l u = l.sum := by
  have hsplit : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
    ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), ns_countGe_one_eq_length hl,
      ← excessAbove_eq_sum_countGe l 1 M hle, excessAbove_one_eq_excessSum,
      list_sum_eq_len_add_excessSum hl]
private lemma card_stars_hitting_set_le' {N : ℕ} (hN : 0 < N) {G : SimpleGraph (Fin N)} {l : List ℕ}
    (c : (starForestL l).Copy G) (J : Finset (Fin l.length)) (S : Finset (Fin N))
    (hhit : ∀ i ∈ J, ∃ j : Fin (l[i] + 1), c ⟨i, j⟩ ∈ S) : J.card ≤ S.card := by
  let f : Fin l.length → Fin N := fun i =>
    if hi : i ∈ J then c ⟨i, (hhit i hi).choose⟩ else ⟨0, hN⟩
  refine Finset.card_le_card_of_injOn f (fun i hi => ?_) (fun i₁ hi₁ i₂ hi₂ heq => ?_)
  · have hi' : i ∈ J := Finset.mem_coe.mp hi
    simp only [f, dif_pos hi']; exact (hhit i hi').choose_spec
  · have hi₁' : i₁ ∈ J := Finset.mem_coe.mp hi₁
    have hi₂' : i₂ ∈ J := Finset.mem_coe.mp hi₂
    simp only [f, dif_pos hi₁', dif_pos hi₂'] at heq
    exact (Sigma.mk.inj (c.injective heq)).1
private lemma card_stars_using_Ks_le' {N : ℕ} {G : SimpleGraph (Fin N)} {l : List ℕ}
    (c : (starForestL l).Copy G) (Ks_sub : Finset (Finset (Fin N))) :
    (Finset.univ.filter (fun i : Fin l.length =>
      ∃ K ∈ Ks_sub, ∃ j : Fin l[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, j.succ⟩ ∈ K)).card ≤
      ∑ K ∈ Ks_sub, K.card / 2 := by
  set J := Finset.univ.filter (fun i : Fin l.length =>
    ∃ K ∈ Ks_sub, ∃ j : Fin l[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, j.succ⟩ ∈ K)
  have hsub : J ⊆ Ks_sub.biUnion (fun K => Finset.univ.filter (fun i : Fin l.length =>
      ∃ j : Fin l[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, j.succ⟩ ∈ K)) := by
    intro i hi
    rcases (Finset.mem_filter.mp hi).2 with ⟨K, hK, j, h0, hj⟩
    exact Finset.mem_biUnion.mpr ⟨K, hK, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, h0, hj⟩⟩
  refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le ?_)
  refine Finset.sum_le_sum (fun K _ => ?_)
  set J_K := Finset.univ.filter (fun i : Fin l.length => ∃ j : Fin l[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, j.succ⟩ ∈ K)
  have h2 : 2 * J_K.card ≤ K.card := by
    let g : Fin l.length → Finset (Fin N) := fun i =>
      if hi : i ∈ J_K then {c ⟨i, 0⟩, c ⟨i, (Finset.mem_filter.mp hi).2.choose.succ⟩} else ∅
    have hdisj : (J_K : Set (Fin l.length)).PairwiseDisjoint g := by
      intro i₁ hi₁ i₂ hi₂ hne
      have hi₁' : i₁ ∈ J_K := Finset.mem_coe.mp hi₁
      have hi₂' : i₂ ∈ J_K := Finset.mem_coe.mp hi₂
      change Disjoint (g i₁) (g i₂)
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [g, dif_pos hi₁', dif_pos hi₂', Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;>
        exact hne (Sigma.mk.inj (c.injective h)).1
    have hcard_g : ∀ i ∈ J_K, (g i).card = 2 := fun i hi => by
      simp only [g, dif_pos hi]
      rw [Finset.card_pair]
      intro heq
      exact Fin.succ_ne_zero _ (eq_of_heq (Sigma.mk.inj (c.injective heq)).2).symm
    have hbiU : J_K.biUnion g ⊆ K := by
      intro x hx; rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
      simp only [g, dif_pos hi, Finset.mem_insert, Finset.mem_singleton] at hxi
      have hsp := (Finset.mem_filter.mp hi).2.choose_spec
      rcases hxi with rfl | rfl <;> [exact hsp.1; exact hsp.2]
    have hc := Finset.card_le_card hbiU
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard_g,
        Finset.sum_const, smul_eq_mul, mul_comm] at hc
    exact hc
  omega
private lemma ctx_N_pos' {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀) : 0 < ctx.N := by
  have h1 := w.hK_card
  have h2 : w.K_star.card ≤ ctx.N := by simpa using Finset.card_le_univ w.K_star
  omega
private lemma sum_drop_le_sum_subset {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) {W : ℕ}
    {J_sub : Finset (Fin l.length)} (hJ_card : J_sub.card = (l.drop W).length) :
    (l.drop W).sum ≤ ∑ i ∈ J_sub, l[i] := by
  by_cases hlen0 : (l.drop W).length = 0
  · have hnil : l.drop W = [] := List.eq_nil_of_length_eq_zero hlen0
    rw [hnil]; simp
  let e : Fin (l.drop W).length ↪o Fin l.length := J_sub.orderEmbOfFin hJ_card
  have he_le : ∀ r : Fin (l.drop W).length, (e r).val ≤ W + r.val := by
    intro r
    have hstep : ∀ d : ℕ, ∀ (q : Fin (l.drop W).length), r.val + d = q.val → (e r).val + d ≤ (e q).val := by
      intro d; induction d with
      | zero => intro q hq; have : r = q := Fin.ext (by omega); subst this; simp
      | succ d ih =>
        intro q hq
        let q' : Fin (l.drop W).length := ⟨r.val + d, by omega⟩
        have h1 := ih q' rfl
        have h2 : (e q').val < (e q).val := e.strictMono (show q' < q by simp [Fin.lt_def, q']; omega)
        omega
    let q_last : Fin (l.drop W).length := ⟨(l.drop W).length - 1, by omega⟩
    have hst := hstep ((l.drop W).length - 1 - r.val) q_last (by dsimp [q_last]; omega)
    have hlt := (e q_last).isLt
    have hlen : (l.drop W).length = l.length - W := List.length_drop ..
    omega
  have hdrop_sum : (l.drop W).sum = ∑ r : Fin (l.drop W).length, (l.drop W)[r] := by
    conv_lhs => rw [← List.ofFn_getElem (xs := l.drop W)]
    rw [List.sum_ofFn]; rfl
  rw [hdrop_sum]
  have hJ_sum : ∑ i ∈ J_sub, l[i] = ∑ r : Fin (l.drop W).length, l[e r] := by
    have himg : Finset.univ.image e = J_sub := by
      ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨r, hr⟩ => hr ▸ Finset.orderEmbOfFin_mem J_sub hJ_card r, fun hi => by
        have := Finset.range_orderEmbOfFin J_sub hJ_card
        have hm : i ∈ Set.range e := by rw [this]; exact hi
        exact hm⟩
    conv_lhs => rw [← himg]
    rw [Finset.sum_image (fun _ _ _ _ h => e.injective h)]
  rw [hJ_sum]
  refine Finset.sum_le_sum (fun r _ => ?_)
  have hltWr : W + r.val < l.length := by
    have h1 := r.isLt; have h2 : (l.drop W).length = l.length - W := List.length_drop ..; omega
  have hget : (l.drop W)[r] = l[W + r.val]'hltWr := by simp
  rw [hget]
  by_cases heq : (e r).val = W + r.val
  · exact le_of_eq (by congr 1; exact heq.symm)
  · exact List.pairwise_iff_getElem.mp hl (e r).val (W + r.val) (e r).isLt hltWr (by have := he_le r; omega)
lemma fitBdry_countGe_le_wstar_of_not_ZO {ctx : CaseIICtx} {h₀ h : ℕ} (w : TrappedWitness ctx h₀)
    (hh2 : 2 ≤ h) (hnotZO : ¬ IsZOCovered ctx h)
    (hWh : layerW ctx.F h ≤ ctx.Δ + (countGe w.b' h - (w.w_star + 1 - w.a'.length))) :
    countGe w.b' h ≤ w.w_star := by
  by_contra hgt; push Not at hgt
  obtain ⟨_, x₀, hx₀S, c₀, hc₀, ha_eq, hb_eq⟩ := mem_shiftFam_iff.mp w.hmem
  dsimp only at ha_eq hb_eq
  have hx₀d := ctx.hS x₀ hx₀S
  have hW₁_mem : w.W₁ ∈ achievableSet ctx.Ks ctx.X :=
    mem_achievableSet_iff.mpr ⟨w.Ks₁, Finset.Subset.trans w.hKs₁ (Finset.erase_subset ..), 0, Nat.zero_le _, by
      simp [TrappedWitness.W₁]⟩
  have hzx : x₀ + w.W₁ ∈ ctx.S' := mem_finsetAdd_iff.mpr ⟨x₀, hx₀S, w.W₁, hW₁_mem, rfl⟩
  have hsumΔ := w.hsumΔ
  have hrem : ctx.d + ctx.Δ - (x₀ + w.W₁) = (ctx.d - x₀) + (w.W₂ + ctx.X.card + w.w_star) := by
    dsimp only [TrappedWitness.W₁, TrappedWitness.W₂, TrappedWitness.w_star]; omega
  set a1 := dropSeqIter (ctx.n.drop (x₀ + w.W₁)) c₀
  set b1 := dropSeqIter (ctx.m.drop (ctx.d + ctx.Δ - (x₀ + w.W₁))) (ctx.k - c₀)
  have hca1 : countGe a1 1 = w.a'.length := by
    dsimp only [a1]
    rw [caseII_countGe_dropSeqIter _ c₀ 1 le_rfl, ns_countGe_drop_antitone ctx.hn.2.2]
    have h2 : w.a'.length = countGe (w.a.drop w.W₁) 1 := (ns_countGe_one_eq_length w.ha').symm
    rw [h2, ha_eq, ns_countGe_drop_antitone (by rw [← ha_eq]; exact w.ha.2.2),
        caseII_countGe_dropSeqIter _ c₀ 1 le_rfl, ns_countGe_drop_antitone ctx.hn.2.2]
    omega
  have hcb1 : countGe b1 h = countGe w.b' h - w.w_star := by
    dsimp only [b1, TrappedWitness.b']
    rw [hrem, caseII_countGe_dropSeqIter _ (ctx.k - c₀) h (by omega), ns_countGe_drop_antitone ctx.hm.2.2,
        hb_eq, ns_countGe_drop_antitone (by rw [← hb_eq]; exact w.hb.2.2),
        caseII_countGe_dropSeqIter _ (ctx.k - c₀) h (by omega), ns_countGe_drop_antitone ctx.hm.2.2]
    omega
  have ha1_ne : a1 ≠ [] := fun hnil => by
    have h0 : countGe a1 1 = 0 := by rw [hnil]; simp [countGe]
    have := isValidSeq_length_pos w.ha'; omega
  have hb1_ne : b1 ≠ [] := fun hnil => by
    have h0 : countGe b1 h = 0 := by rw [hnil]; simp [countGe]
    omega
  have hmem : (a1, b1) ∈ ctx.F' := by
    rw [CaseIICtx.F', mem_shiftFam_iff]
    exact ⟨⟨ha1_ne, hb1_ne⟩, x₀ + w.W₁, hzx, c₀, hc₀, rfl, rfl⟩
  have htau := tauAB_ge_of_arrows (ctx.hH_arr (a1, b1) hmem) (u := 1) (v := h)
    le_rfl (by omega) (by rw [hca1]; exact isValidSeq_length_pos w.ha') (by rw [hcb1]; omega)
  rw [hca1, hcb1] at htau
  simp only [Nat.sub_self] at htau
  exact hnotZO ⟨0, h - 1, by omega, Or.inl rfl, by
    have := isValidSeq_length_pos w.ha'; omega⟩
theorem fitBdry_bothFit_edge_bound_left {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card) :
    w.a'.sum + w.a'.length + w.b'.length ≤ w.K_star.card + 1 + ctx.H.edgeSet.ncard := by
  have hsumA : w.a'.sum + w.a'.length = excessSum w.a' + 2 * w.a'.length := by
    have := list_sum_eq_len_add_excessSum w.ha'; omega
  have hs_pos : 1 ≤ w.a'.length := isValidSeq_length_pos w.ha'
  obtain ⟨U_R, hUR_sub, hUR_card⟩ :=
    Finset.exists_subset_card_eq (s := w.K_star) (n := w.a'.sum + w.a'.length - 1) (by omega)
  let R : SimpleGraph (Fin ctx.N) :=
    { Adj := fun u v => ctx.G.Adj u v ∧
        ((∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K) ∨ (u ∈ U_R ∧ v ∈ U_R))
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
        rcases h2 with ⟨K, hK, hu, hv⟩ | ⟨hu, hv⟩
        · exact Or.inl ⟨K, hK, hv, hu⟩
        · exact Or.inr ⟨hv, hu⟩⟩⟩
      loopless := ⟨fun x h => ctx.G.loopless.irrefl x h.1⟩ }
  have hR_le : R ≤ ctx.G := fun _ _ h => h.1
  have hnoR : ¬ (starForestL w.a).IsContained R := by
    rintro ⟨cR⟩
    let J_K := Finset.univ.filter (fun i : Fin w.a.length =>
      ∃ K ∈ w.Ks₁, ∃ j : Fin w.a[i], cR ⟨i, 0⟩ ∈ K ∧ cR ⟨i, j.succ⟩ ∈ K)
    have hJK : J_K.card ≤ w.W₁ := card_stars_using_Ks_le' cR w.Ks₁
    let J_R := Finset.univ \ J_K
    have hJR : w.a'.length ≤ J_R.card := by
      have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J_K)
      rw [Finset.card_univ, Fintype.card_fin] at hs
      have hlen : w.a'.length = w.a.length - w.W₁ := List.length_drop ..
      dsimp only [J_R]; omega
    let V_i : Fin w.a.length → Finset (Fin ctx.N) := fun i =>
      (Finset.univ : Finset (Fin (w.a[i] + 1))).image (fun j => cR ⟨i, j⟩)
    have hV_sub : J_R.biUnion V_i ⊆ U_R := by
      intro x hx; rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
      rcases Finset.mem_image.mp hxi with ⟨j, _, rfl⟩
      have hpos : 0 < w.a[i] := w.ha.2.1 _ (List.getElem_mem _)
      by_cases hj0 : j.val = 0
      · have hj_eq : j = 0 := Fin.ext hj0; rw [hj_eq]
        let l0 : Fin w.a[i] := ⟨0, hpos⟩
        have hadj : R.Adj (cR ⟨i, 0⟩) (cR ⟨i, l0.succ⟩) :=
          cR.toHom.map_rel (starForest_adj_center_leaf (s := w.a.length) (n := fun r => w.a[r]) i l0)
        rcases hadj.2 with ⟨K, hK, h0, hl⟩ | ⟨h0, _⟩
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, l0, h0, hl⟩) (Finset.mem_sdiff.mp hi).2
        · exact h0
      · let l : Fin w.a[i] := ⟨j.val - 1, by omega⟩
        have hj_eq : j = l.succ := Fin.ext (by dsimp [l]; omega)
        rw [hj_eq]
        have hadj : R.Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) :=
          cR.toHom.map_rel (starForest_adj_center_leaf (s := w.a.length) (n := fun r => w.a[r]) i l)
        rcases hadj.2 with ⟨K, hK, h0, hl⟩ | ⟨_, hl⟩
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, l, h0, hl⟩) (Finset.mem_sdiff.mp hi).2
        · exact hl
    have hV_disj : (J_R : Set (Fin w.a.length)).PairwiseDisjoint V_i := by
      intro i₁ _ i₂ _ hne; change Disjoint (V_i i₁) (V_i i₂); rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨_, _, heq⟩
      exact hne (Sigma.mk.inj (cR.injective heq)).1.symm
    have hV_card : ∀ i ∈ J_R, (V_i i).card = w.a[i] + 1 := fun i _ => by
      dsimp only [V_i]
      have hinj_j : Function.Injective (fun j : Fin (w.a[i] + 1) => cR ⟨i, j⟩) := fun _ _ heq =>
        eq_of_heq (Sigma.mk.inj (cR.injective heq)).2
      rw [Finset.card_image_of_injective _ hinj_j, Finset.card_univ, Fintype.card_fin]
    have hsum_le : ∑ i ∈ J_R, (w.a[i] + 1) ≤ U_R.card := by
      have hc := Finset.card_le_card hV_sub
      rw [Finset.card_biUnion hV_disj, Finset.sum_congr rfl hV_card] at hc; exact hc
    obtain ⟨J_sub, hJ_sub, hJ_card⟩ := Finset.exists_subset_card_eq hJR
    have hge_drop : w.a'.sum ≤ ∑ i ∈ J_sub, w.a[i] := sum_drop_le_sum_subset w.ha.2.2 hJ_card
    have hsum_sub : w.a'.sum + w.a'.length ≤ ∑ i ∈ J_sub, (w.a[i] + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, hJ_card, smul_eq_mul, mul_one]; omega
    have hsub_le : ∑ i ∈ J_sub, (w.a[i] + 1) ≤ ∑ i ∈ J_R, (w.a[i] + 1) :=
      Finset.sum_le_sum_of_subset hJ_sub
    omega
  obtain ⟨cB⟩ : (starForestL w.b).IsContained (ctx.G \ R) := by
    rcases w.hArr R hR_le with hR | hB
    · exact absurd hR hnoR
    · exact hB
  set Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
  let J_X := Finset.univ.filter (fun i : Fin w.b.length => ∃ j : Fin (w.b[i] + 1), cB ⟨i, j⟩ ∈ ctx.X)
  let J_K2 := Finset.univ.filter (fun i : Fin w.b.length =>
    ∃ K ∈ Ks₂, ∃ j : Fin w.b[i], cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, j.succ⟩ ∈ K)
  let J_good := Finset.univ \ (J_X ∪ J_K2)
  have hJX : J_X.card ≤ ctx.X.card :=
    card_stars_hitting_set_le' (ctx_N_pos' w) cB J_X ctx.X (fun _ hi => (Finset.mem_filter.mp hi).2)
  have hJK2 : J_K2.card ≤ w.W₂ := card_stars_using_Ks_le' cB Ks₂
  have hJgood_ge : w.b'.length ≤ J_good.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (J_X ∪ J_K2))
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h2 := Finset.card_union_le J_X J_K2
    have hlen : w.b'.length = w.b.length - (w.W₂ + ctx.X.card) := List.length_drop ..
    dsimp only [J_good]; omega
  let J_KU := J_good.filter (fun i => ∃ j : Fin (w.b[i] + 1), cB ⟨i, j⟩ ∈ w.K_star \ U_R)
  let J_H := J_good \ J_KU
  have hJKU_le : J_KU.card ≤ (w.K_star \ U_R).card :=
    card_stars_hitting_set_le' (ctx_N_pos' w) cB J_KU (w.K_star \ U_R) (fun _ hi => (Finset.mem_filter.mp hi).2)
  have hJH_le : J_H.card ≤ ctx.H.edgeSet.ncard := by
    let f : Fin w.b.length → Sym2 (Fin ctx.N) := fun i =>
      s(cB ⟨i, 0⟩, cB ⟨i, (⟨0, w.hb.2.1 _ (List.getElem_mem _)⟩ : Fin w.b[i]).succ⟩)
    have hinj : Set.InjOn f (J_H : Set (Fin w.b.length)) := by
      intro i₁ _ i₂ _ heq; dsimp only [f] at heq
      have hm : cB ⟨i₁, 0⟩ ∈ s(cB ⟨i₂, 0⟩, cB ⟨i₂, (⟨0, w.hb.2.1 _ (List.getElem_mem _)⟩ : Fin w.b[i₂]).succ⟩) := by
        rw [← heq]; exact Sym2.mem_mk_left ..
      rcases Sym2.mem_iff.mp hm with h | h <;> exact congrArg Sigma.fst (cB.injective h)
    have hsub : J_H.image f ⊆ ctx.H.edgeFinset := by
      intro e he; rcases Finset.mem_image.mp he with ⟨i, hi, rfl⟩
      rw [mem_edgeFinset]
      have hi_g := (Finset.mem_sdiff.mp hi).1
      let l0 : Fin w.b[i] := ⟨0, w.hb.2.1 _ (List.getElem_mem _)⟩
      have hBadj : (ctx.G \ R).Adj (cB ⟨i, 0⟩) (cB ⟨i, l0.succ⟩) :=
        cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l0)
      have h0nX : cB ⟨i, 0⟩ ∉ ctx.X := fun hx =>
        (Finset.mem_sdiff.mp hi_g).2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hx⟩))
      have hlnX : cB ⟨i, l0.succ⟩ ∉ ctx.X := fun hx =>
        (Finset.mem_sdiff.mp hi_g).2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l0.succ, hx⟩))
      refine ⟨(delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr ⟨hBadj.1, fun K hK h => ?_⟩, h0nX, hlnX⟩
      by_cases hKe : K = w.K_star
      · subst hKe
        have h0U : cB ⟨i, 0⟩ ∈ U_R := by
          by_contra hno
          exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hi_g, 0, Finset.mem_sdiff.mpr ⟨h.1, hno⟩⟩)
        have hlU : cB ⟨i, l0.succ⟩ ∈ U_R := by
          by_contra hno
          exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hi_g, l0.succ, Finset.mem_sdiff.mpr ⟨h.2, hno⟩⟩)
        exact hBadj.2 ⟨hBadj.1, Or.inr ⟨h0U, hlU⟩⟩
      · have hKer := Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hK⟩
        by_cases h1 : K ∈ w.Ks₁
        · exact hBadj.2 ⟨hBadj.1, Or.inl ⟨K, h1, h.1, h.2⟩⟩
        · exact (Finset.mem_sdiff.mp hi_g).2 (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, Finset.mem_sdiff.mpr ⟨hKer, h1⟩, l0, h.1, h.2⟩))
    rw [← Finset.card_image_of_injOn hinj]
    have hc := Finset.card_le_card hsub
    have hnc : ctx.H.edgeFinset.card = ctx.H.edgeSet.ncard := by
      rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
    omega
  have hsd := Finset.card_sdiff_add_card_eq_card hUR_sub
  have hsplit : J_H.card + J_KU.card = J_good.card :=
    Finset.card_sdiff_add_card_eq_card
      (Finset.filter_subset (fun i => ∃ j : Fin (w.b[i] + 1), cB ⟨i, j⟩ ∈ w.K_star \ U_R) J_good)
  omega
theorem fitBdry_bothFit_edge_bound_right {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hfitB : excessSum w.b' + 2 * w.b'.length ≤ w.K_star.card) :
    w.b'.sum + w.a'.length + w.b'.length ≤ w.K_star.card + 1 + ctx.H.edgeSet.ncard := by
  have hsumB : w.b'.sum + w.b'.length = excessSum w.b' + 2 * w.b'.length := by
    have := list_sum_eq_len_add_excessSum w.hb'; omega
  have ht_pos : 1 ≤ w.b'.length := isValidSeq_length_pos w.hb'
  obtain ⟨U_B, hUB_sub, hUB_card⟩ :=
    Finset.exists_subset_card_eq (s := w.K_star) (n := w.b'.sum + w.b'.length - 1) (by omega)
  set Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
  let B : SimpleGraph (Fin ctx.N) :=
    { Adj := fun u v => ctx.G.Adj u v ∧
        ((∃ K ∈ Ks₂, u ∈ K ∧ v ∈ K) ∨ (u ∈ ctx.X ∨ v ∈ ctx.X) ∨ (u ∈ U_B ∧ v ∈ U_B))
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
        rcases h2 with ⟨K, hK, hu, hv⟩ | hX | ⟨hu, hv⟩
        · exact Or.inl ⟨K, hK, hv, hu⟩
        · exact Or.inr (Or.inl hX.symm)
        · exact Or.inr (Or.inr ⟨hv, hu⟩)⟩⟩
      loopless := ⟨fun x h => ctx.G.loopless.irrefl x h.1⟩ }
  have hB_le : B ≤ ctx.G := fun _ _ h => h.1
  have hnoB : ¬ (starForestL w.b).IsContained B := by
    rintro ⟨cB⟩
    let J_K2 := Finset.univ.filter (fun i : Fin w.b.length =>
      ∃ K ∈ Ks₂, ∃ j : Fin w.b[i], cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, j.succ⟩ ∈ K)
    let J_X := Finset.univ.filter (fun i : Fin w.b.length =>
      ∃ j : Fin (w.b[i] + 1), cB ⟨i, j⟩ ∈ ctx.X)
    have hJK2 : J_K2.card ≤ w.W₂ := card_stars_using_Ks_le' cB Ks₂
    have hJX : J_X.card ≤ ctx.X.card :=
      card_stars_hitting_set_le' (ctx_N_pos' w) cB J_X ctx.X (fun _ hi => (Finset.mem_filter.mp hi).2)
    let J_B := Finset.univ \ (J_K2 ∪ J_X)
    have hJB : w.b'.length ≤ J_B.card := by
      have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (J_K2 ∪ J_X))
      rw [Finset.card_univ, Fintype.card_fin] at hs
      have hu := Finset.card_union_le J_K2 J_X
      have hlen : w.b'.length = w.b.length - (w.W₂ + ctx.X.card) := List.length_drop ..
      dsimp only [J_B]; omega
    let V_i : Fin w.b.length → Finset (Fin ctx.N) := fun i =>
      (Finset.univ : Finset (Fin (w.b[i] + 1))).image (fun j => cB ⟨i, j⟩)
    have hV_sub : J_B.biUnion V_i ⊆ U_B := by
      intro x hx; rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
      rcases Finset.mem_image.mp hxi with ⟨j, _, rfl⟩
      have hpos : 0 < w.b[i] := w.hb.2.1 _ (List.getElem_mem _)
      by_cases hj0 : j.val = 0
      · have hj_eq : j = 0 := Fin.ext hj0; rw [hj_eq]
        let l0 : Fin w.b[i] := ⟨0, hpos⟩
        have hadj : B.Adj (cB ⟨i, 0⟩) (cB ⟨i, l0.succ⟩) :=
          cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l0)
        rcases hadj.2 with ⟨K, hK, h0, hl⟩ | (h0 | hl) | ⟨h0, _⟩
        · exact absurd (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, l0, h0, hl⟩)) (Finset.mem_sdiff.mp hi).2
        · exact absurd (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h0⟩)) (Finset.mem_sdiff.mp hi).2
        · exact absurd (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l0.succ, hl⟩)) (Finset.mem_sdiff.mp hi).2
        · exact h0
      · let l : Fin w.b[i] := ⟨j.val - 1, by omega⟩
        have hj_eq : j = l.succ := Fin.ext (by dsimp [l]; omega)
        rw [hj_eq]
        have hadj : B.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) :=
          cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l)
        rcases hadj.2 with ⟨K, hK, h0, hl⟩ | (h0 | hl) | ⟨_, hl⟩
        · exact absurd (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, l, h0, hl⟩)) (Finset.mem_sdiff.mp hi).2
        · exact absurd (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h0⟩)) (Finset.mem_sdiff.mp hi).2
        · exact absurd (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, hl⟩)) (Finset.mem_sdiff.mp hi).2
        · exact hl
    have hV_disj : (J_B : Set (Fin w.b.length)).PairwiseDisjoint V_i := by
      intro i₁ _ i₂ _ hne; change Disjoint (V_i i₁) (V_i i₂); rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨_, _, heq⟩
      exact hne (Sigma.mk.inj (cB.injective heq)).1.symm
    have hV_card : ∀ i ∈ J_B, (V_i i).card = w.b[i] + 1 := fun i _ => by
      dsimp only [V_i]
      have hinj_j : Function.Injective (fun j : Fin (w.b[i] + 1) => cB ⟨i, j⟩) := fun _ _ heq =>
        eq_of_heq (Sigma.mk.inj (cB.injective heq)).2
      rw [Finset.card_image_of_injective _ hinj_j, Finset.card_univ, Fintype.card_fin]
    have hsum_le : ∑ i ∈ J_B, (w.b[i] + 1) ≤ U_B.card := by
      have hc := Finset.card_le_card hV_sub
      rw [Finset.card_biUnion hV_disj, Finset.sum_congr rfl hV_card] at hc; exact hc
    obtain ⟨J_sub, hJ_sub, hJ_card⟩ := Finset.exists_subset_card_eq hJB
    have hge_drop : w.b'.sum ≤ ∑ i ∈ J_sub, w.b[i] := sum_drop_le_sum_subset w.hb.2.2 hJ_card
    have hsum_sub : w.b'.sum + w.b'.length ≤ ∑ i ∈ J_sub, (w.b[i] + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, hJ_card, smul_eq_mul, mul_one]; omega
    have hsub_le : ∑ i ∈ J_sub, (w.b[i] + 1) ≤ ∑ i ∈ J_B, (w.b[i] + 1) :=
      Finset.sum_le_sum_of_subset hJ_sub
    omega
  obtain ⟨cR⟩ : (starForestL w.a).IsContained (ctx.G \ B) := by
    rcases (arrows_symm w.hArr) B hB_le with hB | hR
    · exact absurd hB hnoB
    · exact hR
  let J_K1 := Finset.univ.filter (fun i : Fin w.a.length =>
    ∃ K ∈ w.Ks₁, ∃ j : Fin w.a[i], cR ⟨i, 0⟩ ∈ K ∧ cR ⟨i, j.succ⟩ ∈ K)
  let J_good := Finset.univ \ J_K1
  have hJK1 : J_K1.card ≤ w.W₁ := card_stars_using_Ks_le' cR w.Ks₁
  have hJgood_ge : w.a'.length ≤ J_good.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J_K1)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have hlen : w.a'.length = w.a.length - w.W₁ := List.length_drop ..
    dsimp only [J_good]; omega
  let J_KU := J_good.filter (fun i => ∃ j : Fin (w.a[i] + 1), cR ⟨i, j⟩ ∈ w.K_star \ U_B)
  let J_H := J_good \ J_KU
  have hJKU_le : J_KU.card ≤ (w.K_star \ U_B).card :=
    card_stars_hitting_set_le' (ctx_N_pos' w) cR J_KU (w.K_star \ U_B) (fun _ hi => (Finset.mem_filter.mp hi).2)
  have hJH_le : J_H.card ≤ ctx.H.edgeSet.ncard := by
    let f : Fin w.a.length → Sym2 (Fin ctx.N) := fun i =>
      s(cR ⟨i, 0⟩, cR ⟨i, (⟨0, w.ha.2.1 _ (List.getElem_mem _)⟩ : Fin w.a[i]).succ⟩)
    have hinj : Set.InjOn f (J_H : Set (Fin w.a.length)) := by
      intro i₁ _ i₂ _ heq; dsimp only [f] at heq
      have hm : cR ⟨i₁, 0⟩ ∈ s(cR ⟨i₂, 0⟩, cR ⟨i₂, (⟨0, w.ha.2.1 _ (List.getElem_mem _)⟩ : Fin w.a[i₂]).succ⟩) := by
        rw [← heq]; exact Sym2.mem_mk_left ..
      rcases Sym2.mem_iff.mp hm with h | h <;> exact congrArg Sigma.fst (cR.injective h)
    have hsub : J_H.image f ⊆ ctx.H.edgeFinset := by
      intro e he; rcases Finset.mem_image.mp he with ⟨i, hi, rfl⟩
      rw [mem_edgeFinset]
      have hi_g := (Finset.mem_sdiff.mp hi).1
      let l0 : Fin w.a[i] := ⟨0, w.ha.2.1 _ (List.getElem_mem _)⟩
      have hRadj : (ctx.G \ B).Adj (cR ⟨i, 0⟩) (cR ⟨i, l0.succ⟩) :=
        cR.toHom.map_rel (starForest_adj_center_leaf (s := w.a.length) (n := fun r => w.a[r]) i l0)
      have h0nX : cR ⟨i, 0⟩ ∉ ctx.X := fun hx => hRadj.2 ⟨hRadj.1, Or.inr (Or.inl (Or.inl hx))⟩
      have hlnX : cR ⟨i, l0.succ⟩ ∉ ctx.X := fun hx => hRadj.2 ⟨hRadj.1, Or.inr (Or.inl (Or.inr hx))⟩
      refine ⟨(delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr ⟨hRadj.1, fun K hK h => ?_⟩, h0nX, hlnX⟩
      by_cases hKe : K = w.K_star
      · subst hKe
        have h0U : cR ⟨i, 0⟩ ∈ U_B := by
          by_contra hno
          exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hi_g, 0, Finset.mem_sdiff.mpr ⟨h.1, hno⟩⟩)
        have hlU : cR ⟨i, l0.succ⟩ ∈ U_B := by
          by_contra hno
          exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hi_g, l0.succ, Finset.mem_sdiff.mpr ⟨h.2, hno⟩⟩)
        exact hRadj.2 ⟨hRadj.1, Or.inr (Or.inr ⟨h0U, hlU⟩)⟩
      · have hKer := Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hK⟩
        by_cases h1 : K ∈ w.Ks₁
        · exact (Finset.mem_sdiff.mp hi_g).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, h1, l0, h.1, h.2⟩)
        · exact hRadj.2 ⟨hRadj.1, Or.inl ⟨K, Finset.mem_sdiff.mpr ⟨hKer, h1⟩, h.1, h.2⟩⟩
    rw [← Finset.card_image_of_injOn hinj]
    have hc := Finset.card_le_card hsub
    have hnc : ctx.H.edgeFinset.card = ctx.H.edgeSet.ncard := by
      rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
    omega
  have hsd := Finset.card_sdiff_add_card_eq_card hUB_sub
  have hsplit : J_H.card + J_KU.card = J_good.card :=
    Finset.card_sdiff_add_card_eq_card
      (Finset.filter_subset (fun i => ∃ j : Fin (w.a[i] + 1), cR ⟨i, j⟩ ∈ w.K_star \ U_B) J_good)
  omega
end Erdos561
end Mod131
section Mod132
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private def gap2PrefixExcess (J : Finset ℕ) (u : ℕ → ℕ) : ℕ :=
  (Finset.Icc 1 J.card).sup (fun k => (J.filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card - k)
private lemma gap2_sum_countGe_le_prefixExcess (J : Finset ℕ) (u : ℕ → ℕ) (hu : ∀ h ∈ J, 1 ≤ u h)
    (a : List ℕ) : ∑ h ∈ J, countGe a (u h) ≤ gap2PrefixExcess J u * a.length + a.sum := by
  induction a with
  | nil => simp [countGe]
  | cons x xs ih =>
    have hprefix : (J.filter (fun h => u h ≤ x)).card ≤ gap2PrefixExcess J u + x := by
      rcases lt_or_ge J.card x with hx | hx
      · have := Finset.card_filter_le J (fun h => u h ≤ x)
        omega
      · have filt : J.filter (fun h => u h ≤ x) = J.filter (fun h => 1 ≤ u h ∧ u h ≤ x) := by
          exact Finset.filter_congr fun h hh => (and_iff_right (hu h hh)).symm
        rw [filt]
        cases x with
        | zero =>
          have empty (h : ℕ) : ¬ (1 ≤ u h ∧ u h ≤ 0) := by omega
          simp only [empty, Finset.filter_false, Finset.card_empty, Nat.zero_le]
        | succ x =>
          have := Finset.le_sup (s := Finset.Icc 1 J.card)
            (f := fun k => (J.filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card - k)
            (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 x, hx⟩)
          unfold gap2PrefixExcess
          omega
    have cons (h : ℕ) : countGe (x :: xs) (u h) = (if u h ≤ x then 1 else 0) + countGe xs (u h) := by
      by_cases hx : u h ≤ x <;> simp [countGe, hx, Nat.add_comm]
    simp only [cons, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, List.length_cons,
      List.sum_cons, Nat.mul_succ]
    omega
private lemma gap2_prefixExcess_add_le {J : Finset ℕ} {D : ℕ} {u v : ℕ → ℕ}
    (sub : J ⊆ Finset.Icc 1 D) (row : ∀ h ∈ J, h + 1 ≤ u h + v h) :
    gap2PrefixExcess J u + gap2PrefixExcess J v ≤ J.card - 1 := by
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · simp [gap2PrefixExcess]
  have ne : (Finset.Icc 1 J.card).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hJ.card_pos⟩⟩
  unfold gap2PrefixExcess
  obtain ⟨k, hk, ek⟩ :=
    Finset.exists_mem_eq_sup _ ne (fun k => (J.filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card - k)
  obtain ⟨l, hl, el⟩ :=
    Finset.exists_mem_eq_sup _ ne (fun l => (J.filter (fun h => 1 ≤ v h ∧ v h ≤ l)).card - l)
  rw [ek, el]
  obtain ⟨hk1, hkc⟩ := Finset.mem_Icc.mp hk
  obtain ⟨hl1, hlc⟩ := Finset.mem_Icc.mp hl
  have := gap2_prefix_sum_le (δ := 0) J sub u v (fun h hh => Or.inr (Or.inr (row h hh))) hkc hlc
  have := Finset.card_filter_le J (fun h => 1 ≤ u h ∧ u h ≤ k)
  have := Finset.card_filter_le J (fun h => 1 ≤ v h ∧ v h ≤ l)
  omega
private lemma gap2_prefixExcess_le_of_missed {J : Finset ℕ} {D r : ℕ} {u : ℕ → ℕ}
    (sub : J ⊆ Finset.Icc 1 D) (hr : r ∈ Finset.Icc 1 D) (miss : r ∈ J → u r ≠ 1) :
    gap2PrefixExcess J u ≤ D - 2 := by
  refine Finset.sup_le fun k hk => ?_
  have hk1 := (Finset.mem_Icc.mp hk).1
  by_cases one : k = 1
  · subst k
    have smaller : J.filter (fun h => 1 ≤ u h ∧ u h ≤ 1) ⊆ (Finset.Icc 1 D).erase r := by
      intro h hh
      obtain ⟨hj, ulo, uhi⟩ := Finset.mem_filter.mp hh
      refine Finset.mem_erase.mpr ⟨?_, sub hj⟩
      rintro rfl
      exact miss hj (by omega)
    have := Finset.card_le_card smaller
    rw [Finset.card_erase_of_mem hr, Nat.card_Icc] at this
    omega
  · have := Finset.card_filter_le J (fun h => 1 ≤ u h ∧ u h ≤ k)
    have bound := Finset.card_le_card sub
    rw [Nat.card_Icc] at bound
    omega
lemma fitBdry_sum_chosen_rows {D d w e : ℕ} {J : Finset ℕ} {W u v : ℕ → ℕ} {a b : List ℕ}
    (hD : 4 ≤ D) (sub : J ⊆ Finset.Icc 1 D)
    (row : ∀ h ∈ J, 1 ≤ u h ∧ 1 ≤ v h ∧ u h + v h = h + 1 ∧
      W h + w + 1 ≤ d + countGe a (u h) + countGe b (v h))
    (missA : ∃ r ∈ Finset.Icc 1 D, r ∈ J → u r ≠ 1)
    (missB : ∃ r ∈ Finset.Icc 1 D, r ∈ J → v r ≠ 1)
    (hs : a.length ≤ w) (ht : b.length ≤ w) (hst : w + 2 ≤ a.length + b.length)
    (hSa : a.sum + a.length ≤ 2 * w + 1) (hSb : b.sum + b.length ≤ 2 * w + 1)
    (hSa_e : a.sum + a.length + b.length ≤ 2 * w + 2 + e)
    (hSb_e : b.sum + a.length + b.length ≤ 2 * w + 2 + e) :
    (∑ h ∈ J, W h) + J.card * w + J.card ≤
      J.card * d + (if J.card ≤ 2 then 4 * w else D * w + e + 3) := by
  have hA := gap2_sum_countGe_le_prefixExcess J u (fun h hh => (row h hh).1) a
  have hB := gap2_sum_countGe_le_prefixExcess J v (fun h hh => (row h hh).2.1) b
  have htotal := gap2_prefixExcess_add_le sub (fun h hh => (row h hh).2.2.1.ge)
  have widths := Finset.sum_le_sum fun h hh => (row h hh).2.2.2
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at widths
  split_ifs with small
  · have charge : gap2PrefixExcess J u * a.length + gap2PrefixExcess J v * b.length ≤ w :=
      calc _ ≤ gap2PrefixExcess J u * w + gap2PrefixExcess J v * w :=
               Nat.add_le_add (Nat.mul_le_mul_left _ hs) (Nat.mul_le_mul_left _ ht)
           _ = (gap2PrefixExcess J u + gap2PrefixExcess J v) * w := (Nat.add_mul ..).symm
           _ ≤ 1 * w := Nat.mul_le_mul_right _ (by omega)
           _ = w := one_mul _
    omega
  · obtain ⟨r, hr, hu⟩ := missA
    obtain ⟨s, hs', hv⟩ := missB
    have rows := Finset.card_le_card sub
    rw [Nat.card_Icc] at rows
    have := gap2_thm33_of_four_le hD hs ht hSa hSb hSa_e hSb_e
      (gap2_prefixExcess_le_of_missed sub hr hu) (gap2_prefixExcess_le_of_missed sub hs' hv) (by omega)
    omega
lemma fitBdry_sum_with_outside {D d w e : ℕ} {J : Finset ℕ} {W : ℕ → ℕ}
    (hD : 4 ≤ D) (sub : J ⊆ Finset.Icc 1 D)
    (chosen : (∑ h ∈ J, W h) + J.card * w + J.card ≤
      J.card * d + (if J.card ≤ 2 then 4 * w else D * w + e + 3))
    (outside : ∀ h ∈ Finset.Icc 1 D \ J, W h + w ≤ d) :
    ∑ h ∈ Finset.Icc 1 D, W h ≤ D * d + e := by
  have out := Finset.sum_le_sum outside
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at out
  have split := Finset.sum_sdiff (f := W) sub
  have card := Finset.card_sdiff_add_card_eq_card sub
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at card
  have hd := congrArg (· * d) card
  have hw := congrArg (· * w) card
  simp only [Nat.add_mul] at hd hw
  split_ifs at chosen
  · have := Nat.mul_le_mul_right w hD
    omega
  · omega
lemma TrappedWitness.add_two_le_lengths {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h) :
    w.w_star + 2 ≤ w.a'.length + w.b'.length := by
  obtain ⟨gap, pos⟩ := w.hWh_sub_Δ
  have red : w.x_u ≤ w.a'.length := List.length_filter_le ..
  have blue : w.y_v ≤ w.b'.length := List.length_filter_le ..
  omega
lemma fitBdry_k0_bothFit_on_subset {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hfitB : excessSum w.b' + 2 * w.b'.length ≤ w.K_star.card)
    (J : Finset ℕ) (hJ_sub : J ⊆ Finset.Icc 1 ctx.D)
    (hJ_spec : ∀ h ∈ J, ∃ u0 v0 : ℕ, 1 ≤ u0 ∧ 1 ≤ v0 ∧ u0 + v0 = h + 1 ∧
      1 ≤ countGe w.a' u0 + countGe w.b' v0 ∧
      layerW ctx.F h + w.w_star + 1 ≤ ctx.Δ + countGe w.a' u0 + countGe w.b' v0 ∧
      (h = ctx.D → 2 ≤ u0 ∧ 2 ≤ v0)) :
    (∑ h ∈ J, layerW ctx.F h) + J.card * w.w_star + J.card ≤
      J.card * ctx.Δ + (if J.card ≤ 2 then 4 * w.w_star else ctx.D * w.w_star + ctx.H.edgeSet.ncard + 3) := by
  have hD5 := ctx.hD5
  have hKcard := w.hK_card
  set s := w.a'.length
  set t := w.b'.length
  set Sa := w.a'.sum
  set Sb := w.b'.sum
  have hs_pos : 1 ≤ s := isValidSeq_length_pos w.ha'
  have ht_pos : 1 ≤ t := isValidSeq_length_pos w.hb'
  have hSa_eq : Sa + s = excessSum w.a' + 2 * s := by have := list_sum_eq_len_add_excessSum w.ha'; omega
  have hSb_eq : Sb + t = excessSum w.b' + 2 * t := by have := list_sum_eq_len_add_excessSum w.hb'; omega
  have hs_le : s ≤ w.w_star := by omega
  have ht_le : t ≤ w.w_star := by omega
  have hSa_e : Sa + s + t ≤ 2 * w.w_star + 2 + ctx.H.edgeSet.ncard := by
    have := fitBdry_bothFit_edge_bound_left w hfitA; rw [hKcard] at this; omega
  have hSb_e : Sb + s + t ≤ 2 * w.w_star + 2 + ctx.H.edgeSet.ncard := by
    have := fitBdry_bothFit_edge_bound_right w hfitB; rw [hKcard] at this; omega
  have hst : w.w_star + 2 ≤ s + t := w.add_two_le_lengths
  choose! u v source using hJ_spec
  apply fitBdry_sum_chosen_rows (by omega) hJ_sub
    (fun h hh => ⟨(source h hh).1, (source h hh).2.1, (source h hh).2.2.1, (source h hh).2.2.2.2.1⟩)
    ?_ ?_ hs_le ht_le hst (by omega) (by omega) hSa_e hSb_e
  · exact ⟨ctx.D, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
      fun hh => Nat.ne_of_gt (((source ctx.D hh).2.2.2.2.2 rfl).1)⟩
  · exact ⟨ctx.D, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
      fun hh => Nat.ne_of_gt (((source ctx.D hh).2.2.2.2.2 rfl).2)⟩
lemma fitBdry_k0_sum_of_mixed_top {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hk0 : ctx.k = 0)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hfitB : excessSum w.b' + 2 * w.b'.length ≤ w.K_star.card)
    {I : Finset ℕ} (sub : I ⊆ Finset.Icc 1 ctx.D)
    (top : ctx.D ∈ I → ctx.Δ < layerW ctx.F ctx.D + w.w_star →
      ∀ u v : ℕ, 1 ≤ u → 1 ≤ v → u + v = ctx.D + 1 →
        layerW ctx.F ctx.D + w.w_star + 1 ≤ ctx.Δ + countGe w.a' u + countGe w.b' v →
        2 ≤ u ∧ 2 ≤ v) :
    ∑ h ∈ I, layerW ctx.F h ≤ ctx.D * ctx.Δ + ctx.H.edgeSet.ncard := by
  let J := I.filter (fun h => ctx.Δ < layerW ctx.F h + w.w_star)
  have hJI : J ⊆ I := Finset.filter_subset ..
  have hJD := hJI.trans sub
  have hw : w.w_star ≤ ctx.Δ := by have := w.hsumΔ; dsimp only [TrappedWitness.w_star]; omega
  have chosen := fitBdry_k0_bothFit_on_subset w hfitA hfitB J hJD (by
    intro h hh
    obtain ⟨mem, active⟩ := Finset.mem_filter.mp hh
    obtain ⟨u, v, hu, hv, eq, pos, bound⟩ := fitBdry_k0_active_source w hk0 w.hmem (Finset.mem_Icc.mp (sub mem)).1 active
    refine ⟨u, v, hu, hv, eq, pos, bound, ?_⟩
    rintro rfl
    exact top mem active u v hu hv eq bound)
  let W (h : ℕ) := if h ∈ I then layerW ctx.F h else 0
  have onJ : (∑ h ∈ J, layerW ctx.F h) = ∑ h ∈ J, W h :=
    Finset.sum_congr rfl fun h hh => (if_pos (hJI hh)).symm
  rw [onJ] at chosen
  have onI : (∑ h ∈ I, layerW ctx.F h) = ∑ h ∈ Finset.Icc 1 ctx.D, W h := calc
    _ = ∑ h ∈ I, W h := Finset.sum_congr rfl fun h hh => (if_pos hh).symm
    _ = _ := Finset.sum_subset sub fun h _ hn => if_neg hn
  rw [onI]
  apply fitBdry_sum_with_outside (by have := ctx.hD5; omega) hJD chosen
  intro h hh
  have hnot := (Finset.mem_sdiff.mp hh).2
  by_cases mem : h ∈ I
  · have bound : ¬ ctx.Δ < layerW ctx.F h + w.w_star := fun active => hnot (Finset.mem_filter.mpr ⟨mem, active⟩)
    simpa only [W, if_pos mem] using Nat.le_of_not_gt bound
  · simpa only [W, if_neg mem, Nat.zero_add] using hw
theorem fitBdry_k0_bothFit_below_top_sum_le {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hk0 : ctx.k = 0)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hfitB : excessSum w.b' + 2 * w.b'.length ≤ w.K_star.card) :
    ∑ h ∈ Finset.Icc 1 (ctx.D - 1), layerW ctx.F h ≤ ctx.D * ctx.Δ + ctx.H.edgeSet.ncard := by
  apply fitBdry_k0_sum_of_mixed_top w hk0 hfitA hfitB (Finset.Icc_subset_Icc_right (Nat.sub_le ..))
  intro mem
  have := (Finset.mem_Icc.mp mem).2
  have := ctx.hD5
  omega
theorem fitBdry_k0_bothFit_sum_le_of_D_ne_mid {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hk0 : ctx.k = 0)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hfitB : excessSum w.b' + 2 * w.b'.length ≤ w.K_star.card)
    (hD_case : layerW ctx.F ctx.D = 0 ∨ ctx.Δ < layerW ctx.F ctx.D) :
    ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h ≤ ctx.D * ctx.Δ + ctx.H.edgeSet.ncard := by
  have hD5 := ctx.hD5
  rcases hD_case with hD0 | hDgt
  · have hsplit : Finset.Icc 1 ctx.D = insert ctx.D (Finset.Icc 1 (ctx.D - 1)) := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hD0, zero_add]
    exact fitBdry_k0_bothFit_below_top_sum_le w hk0 hfitA hfitB
  · have hKcard := w.hK_card
    set s := w.a'.length; set t := w.b'.length; set Sa := w.a'.sum; set Sb := w.b'.sum
    have hSa_eq : Sa + s = excessSum w.a' + 2 * s := by have := list_sum_eq_len_add_excessSum w.ha'; omega
    have hSb_eq : Sb + t = excessSum w.b' + 2 * t := by have := list_sum_eq_len_add_excessSum w.hb'; omega
    have hs_le : s ≤ w.w_star := by omega
    have ht_le : t ≤ w.w_star := by omega
    have hdeg_in := (fitBdry_K_deg_props ctx w.hK).2.1
    have hD_no_bdry : ∀ u0 v0 : ℕ, 1 ≤ u0 → 1 ≤ v0 → u0 + v0 = ctx.D + 1 →
        layerW ctx.F ctx.D + w.w_star + 1 ≤ ctx.Δ + countGe w.a' u0 + countGe w.b' v0 →
        2 ≤ u0 ∧ 2 ≤ v0 := fun u0 v0 hu1 hv1 huv hle => by
      constructor
      · by_contra hlt; push Not at hlt
        have hu_eq : u0 = 1 := by omega
        have hv_eq : v0 = ctx.D := by omega
        rw [hu_eq, hv_eq, ns_countGe_one_eq_length w.ha'] at hle
        set Y := countGe w.b' ctx.D
        have hY_mul : (ctx.D + 1) * Y ≤ Sb + t := by
          have h1 : ctx.D * Y ≤ Sb := by
            have hfin : Sb = ∑ i : Fin w.b'.length, w.b'[i] := by
              dsimp only [Sb]; conv_lhs => rw [← List.ofFn_getElem (xs := w.b')]
              rw [List.sum_ofFn]; rfl
            rw [hfin]
            have hYeq : Y = (Finset.univ.filter (fun i : Fin w.b'.length => ctx.D ≤ w.b'[i])).card :=
              countGe_eq_card_fin w.b' ctx.D
            calc ctx.D * Y = ∑ _i ∈ Finset.univ.filter (fun i : Fin w.b'.length => ctx.D ≤ w.b'[i]), ctx.D := by
                    rw [Finset.sum_const, smul_eq_mul, mul_comm, hYeq]
              _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin w.b'.length => ctx.D ≤ w.b'[i]), w.b'[i] :=
                    Finset.sum_le_sum (fun _ hi => (Finset.mem_filter.mp hi).2)
              _ ≤ ∑ i : Fin w.b'.length, w.b'[i] := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
          have h2 : Y ≤ t := by
            dsimp only [Y, t]; rw [← ns_countGe_one_eq_length w.hb']; exact countGe_antitone_val w.b' (by omega)
          have : (ctx.D + 1) * Y = ctx.D * Y + Y := by ring
          omega
        have hY_fifth : Y ≤ w.K_star.card / 5 := by
          rw [Nat.le_div_iff_mul_le (by omega : 0 < 5)]
          have h6 : 6 * Y ≤ (ctx.D + 1) * Y := Nat.mul_le_mul_right Y (by omega)
          omega
        obtain ⟨U, hUK, hU_card, hunc⟩ := exists_partial_dom_set ctx.G w.K_star hdeg_in (by omega) hY_fifth
        have hU_lt : U.card < w.a'.length := by omega
        exact partial_dom_kills_top_star_blue (by omega) ctx.hdegG w.ha w.hb w.hArr ctx.hdegH hUK hU_lt hunc
      · by_contra hlt; push Not at hlt
        have hv_eq : v0 = 1 := by omega
        have hu_eq : u0 = ctx.D := by omega
        rw [hu_eq, hv_eq, ns_countGe_one_eq_length w.hb'] at hle
        set Xd := countGe w.a' ctx.D
        have hX_mul : (ctx.D + 1) * Xd ≤ Sa + s := by
          have h1 : ctx.D * Xd ≤ Sa := by
            have hfin : Sa = ∑ i : Fin w.a'.length, w.a'[i] := by
              dsimp only [Sa]; conv_lhs => rw [← List.ofFn_getElem (xs := w.a')]
              rw [List.sum_ofFn]; rfl
            rw [hfin]
            have hXeq : Xd = (Finset.univ.filter (fun i : Fin w.a'.length => ctx.D ≤ w.a'[i])).card :=
              countGe_eq_card_fin w.a' ctx.D
            calc ctx.D * Xd = ∑ _i ∈ Finset.univ.filter (fun i : Fin w.a'.length => ctx.D ≤ w.a'[i]), ctx.D := by
                    rw [Finset.sum_const, smul_eq_mul, mul_comm, hXeq]
              _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin w.a'.length => ctx.D ≤ w.a'[i]), w.a'[i] :=
                    Finset.sum_le_sum (fun _ hi => (Finset.mem_filter.mp hi).2)
              _ ≤ ∑ i : Fin w.a'.length, w.a'[i] := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
          have h2 : Xd ≤ s := by
            dsimp only [Xd, s]; rw [← ns_countGe_one_eq_length w.ha']; exact countGe_antitone_val w.a' (by omega)
          have : (ctx.D + 1) * Xd = ctx.D * Xd + Xd := by ring
          omega
        have hX_fifth : Xd ≤ w.K_star.card / 5 := by
          rw [Nat.le_div_iff_mul_le (by omega : 0 < 5)]
          have h6 : 6 * Xd ≤ (ctx.D + 1) * Xd := Nat.mul_le_mul_right Xd (by omega)
          omega
        obtain ⟨U, hUK, hU_card, hunc⟩ := exists_partial_dom_set ctx.G w.K_star hdeg_in (by omega) hX_fifth
        have hU_lt : U.card < w.b'.length := by omega
        exact partial_dom_kills_top_star_red (by omega) ctx.hdegG w.ha w.hb w.hArr w.hKs₁ ctx.hdegH hUK hU_lt hunc
    exact fitBdry_k0_sum_of_mixed_top w hk0 hfitA hfitB (Finset.Subset.refl _)
      (fun _ _ => hD_no_bdry)
end Erdos561
end Mod132
section Mod133
open Finset
namespace Erdos561
structure FitBdryOneFitOverflow {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀) : Prop where
  hu1 : w.u = 1
  hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card
  hnotZO : ¬ IsZOCovered ctx h₀
  hK_max : ∀ K ∈ ctx.Ks, K.card ≤ w.K_star.card
  hb_notfit : w.K_star.card < 2 * w.b'.length + excessSum w.b'
  ht_gt : w.w_star + 1 ≤ w.b'.length
structure FitBdryViolatingSlice {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀) (h : ℕ) where
  U : ℕ
  V : ℕ
  hh : h ∈ Icc 2 ctx.D
  hnotZO : ¬ IsZOCovered ctx h
  hgt : ctx.Δ + (countGe w.b' h - (w.w_star + 1 - w.a'.length)) < layerW ctx.F h
  hU : 2 ≤ U
  hV : 1 ≤ V
  hsum : U + V = h + 1
  hbound : layerW ctx.F h + w.w_star ≤ ctx.Δ + (countGe w.a' U + countGe w.b' V - 1)
  hend : V = 1 → countGe w.a' h = 0
end Erdos561
end Mod133
section Mod134
open Finset SimpleGraph
namespace Erdos561
private lemma matching_threshold {s t E k : ℕ} (hs : s ≤ E) (ht : t ≤ 2*E+1)
    (hk : 1 ≤ k) (hks : k ≤ s-1) (st : 1 ≤ s) :
    k+t-1+(k+t-1)/(k+1) ≤ t+E := by
  have ke : k+1 ≤ E := by linarith only [Nat.sub_add_cancel st,hks,hs]
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le ke
  have hi : 1 ≤ k+t := hk.trans (Nat.le_add_right ..)
  have cap : k+t-1 < (b+3)*(k+1) := by
    subst k E
    nlinarith only [ht,Nat.sub_add_cancel hi,Nat.zero_le (a*b)]
  have hd := (Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).mpr cap
  linarith only [hd,hb,Nat.sub_add_cancel hi]
theorem fitBdry_pair_matching_index {N : ℕ} {G : SimpleGraph (Fin N)} {A B : List ℕ}
    (a : IsValidSeq A) (b : IsValidSeq B) (arr : Arrows G (starForestL A) (starForestL B))
    (small : matchingNum G < A.length+B.length-1) :
    ∃ k, 1≤k ∧ k≤A.length-1 ∧ B.length+excessSum B < k+B.length-1+(k+B.length-1)/(k+1) := by
  have hsum : (∑ j : Fin B.length,B[j])=B.length+excessSum B := by
    calc
      _ = ∑ j : Fin B.length, (1+(B[j]-1)) := by
        apply sum_congr rfl; intro j _
        rw [Nat.add_comm]
        exact (Nat.sub_add_cancel (b.2.1 _ (List.getElem_mem j.isLt))).symm
      _ = _ := by simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one,excessSum]
  by_contra! H
  apply (Nat.not_le_of_lt small)
  apply matchingNum_ge_of_arrows (isValidSeq_length_pos a) (isValidSeq_length_pos b) G
    (fun i : Fin A.length => A[i]) (fun j : Fin B.length => B[j])
    (fun i => a.2.1 _ (List.getElem_mem i.isLt)) (fun j => b.2.1 _ (List.getElem_mem j.isLt)) _ arr
  intro k hk hks
  rw [hsum]
  exact H k hk hks
theorem fitBdry_pair_matching_obstruction {N : ℕ} {G : SimpleGraph (Fin N)} {A B : List ℕ}
    (a : IsValidSeq A) (b : IsValidSeq B) (arr : Arrows G (starForestL A) (starForestL B))
    (small : matchingNum G < A.length+B.length-1) :
    (excessSum B < A.length ∨ 2*excessSum B+1 < B.length) ∧
    (excessSum A < B.length ∨ 2*excessSum A+1 < A.length) := by
  have side {L R : List ℕ} (l : IsValidSeq L) (r : IsValidSeq R)
      (arrow : Arrows G (starForestL L) (starForestL R))
      (low : matchingNum G < L.length+R.length-1) :
      excessSum R < L.length ∨ 2*excessSum R+1 < R.length := by
    obtain ⟨k,hk,hks,fail⟩ := fitBdry_pair_matching_index l r arrow low
    by_contra! H
    exact (Nat.not_le_of_lt fail) (matching_threshold H.1 H.2 hk hks (isValidSeq_length_pos l))
  exact ⟨side a b arr small,side b a (arrows_symm arr) (by rwa [Nat.add_comm])⟩
private lemma source_length {c : CaseIICtx} (hk : c.k=0) {A B : List ℕ} (ha : (A,B) ∈ c.F) :
    A.length+B.length+c.d=c.n.length+c.m.length := by
  obtain ⟨⟨na,nb⟩,x,hx,j,hj,ea,eb⟩ := mem_shiftFam_iff.mp ha
  have je : j=0 := Nat.le_zero.mp (hk ▸ hj)
  subst j
  change A=dropSeqIter (c.n.drop x) 0 at ea
  change B=dropSeqIter (c.m.drop (c.d-x)) (c.k-0) at eb
  rw [dropSeqIter_zero (fun y hy => c.hn.2.1 y (List.mem_of_mem_drop hy))] at ea
  rw [hk,Nat.sub_zero,dropSeqIter_zero (fun y hy => c.hm.2.1 y (List.mem_of_mem_drop hy))] at eb
  have npos : 1≤A.length := List.length_pos_iff.mpr na
  have mpos : 1≤B.length := List.length_pos_iff.mpr nb
  rw [ea,List.length_drop] at npos ⊢
  rw [eb,List.length_drop] at mpos ⊢
  have nx := Nat.le_of_lt (Nat.sub_pos_iff_lt.mp npos)
  have mx := Nat.le_of_lt (Nat.sub_pos_iff_lt.mp mpos)
  linarith only [Nat.sub_add_cancel nx,Nat.sub_add_cancel mx,Nat.sub_add_cancel (c.hS x hx)]
private lemma source_matching_upper {c : CaseIICtx} (top : CaseIITopData c)
    {A B : List ℕ} (m : (A,B) ∈ c.F) : matchingNum c.G ≤ A.length+B.length-2 := by
  have ab := c.hF_val _ m
  have len : lenFam c.F ≤ A.length+B.length-1 := by
    apply Finset.sup_le
    rintro ⟨L,R⟩ h
    change L.length+R.length-1 ≤ _
    have eq := Nat.add_right_cancel ((source_length top.hk0 h).trans (source_length top.hk0 m).symm)
    rw [eq]
  have apos : 1 ≤ A.length := isValidSeq_length_pos ab.1
  have bpos : 1 ≤ B.length := isValidSeq_length_pos ab.2
  have lp : 1 ≤ lenFam c.F := le_trans (by omega : 1 ≤ A.length+B.length-1) (le_sup (f := fun p : List ℕ × List ℕ => p.1.length+p.2.length-1) m)
  have sumpos : 2 ≤ A.length+B.length := by linarith only [apos,bpos]
  linarith only [top.hnu,len,Nat.sub_add_cancel lp,Nat.sub_add_cancel sumpos,
    Nat.sub_add_cancel (le_trans (by decide : 1≤2) sumpos)]
theorem fitBdry_source_matching_obstruction {c : CaseIICtx} (top : CaseIITopData c)
    {A B : List ℕ} (m : (A,B) ∈ c.F) :
    (excessSum B < A.length ∨ 2*excessSum B+1 < B.length) ∧
    (excessSum A < B.length ∨ 2*excessSum A+1 < A.length) := by
  have ab := c.hF_val _ m
  apply fitBdry_pair_matching_obstruction ab.1 ab.2 (c.hG _ m)
  have ap : 1 ≤ A.length := isValidSeq_length_pos ab.1
  have bp : 1 ≤ B.length := isValidSeq_length_pos ab.2
  have := source_matching_upper top m
  change matchingNum c.G < A.length+B.length-1
  omega
theorem fitBdry_source_cpw_index {c : CaseIICtx} (top : CaseIITopData c)
    {A B : List ℕ} (m : (A,B) ∈ c.F) :
    ∃ k, 1≤k ∧ k≤A.length-1 ∧ 2+excessSum B ≤
      k-k/c.D+min ((k+B.length-1)/(k+1)) (1+evenCountL B) := by
  classical
  exact cpw_of_arrows_lt_len ((by decide : 3 ≤ 5).trans c.hD5) c.G c.hdegG
    (c.hF_val _ m).1 (c.hF_val _ m).2 (c.hG _ m) (source_matching_upper top m)
private lemma parity_sum {B : List ℕ} (hb : IsValidSeq B) :
    2*(∑ j : Fin B.length, (B[j]-1)/2) + evenCountL B = excessSum B := by
  classical
  have even : evenCountL B = ∑ j : Fin B.length, if Even B[j] then 1 else 0 := by
    simp only [evenCountL,← Finset.sum_filter,Finset.sum_const,smul_eq_mul,Nat.mul_one]
  rw [even,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have per (x : ℕ) (hp : 1≤x) : 2*((x-1)/2)+(if Even x then 1 else 0)=x-1 := by
    split_ifs with hi <;> rw [Nat.even_iff] at hi <;> omega
  exact per B[i] (hb.2.1 _ (List.getElem_mem i.isLt))
theorem fitBdry_source_parity_charge_index {c : CaseIICtx} (top : CaseIITopData c)
    {A B : List ℕ} (m : (A,B) ∈ c.F) :
    ∃ k, k < A.length ∧ 1+2*(∑ i : Fin B.length, (B[i]-1)/2) ≤ k-k/c.D := by
  obtain ⟨k,_,ks,cpw⟩ := fitBdry_source_cpw_index top m
  have room := min_le_right ((k+B.length-1)/(k+1)) (1+evenCountL B)
  have pos := isValidSeq_length_pos (c.hF_val _ m).1
  exact ⟨k, by linarith only [ks,Nat.sub_add_cancel pos],
    by linarith only [parity_sum (c.hF_val _ m).2,cpw,room]⟩
theorem fitBdry_source_parity_charge {c : CaseIICtx} (top : CaseIITopData c)
    {A B : List ℕ} (m : (A,B) ∈ c.F) :
    2+2*(∑ j : Fin B.length, (B[j]-1)/2) ≤ A.length := by
  obtain ⟨k,ks,charge⟩ := fitBdry_source_parity_charge_index top m
  linarith only [ks,charge,Nat.sub_le k (k/c.D)]
theorem fitBdry_source_parity_count {c : CaseIICtx} (top : CaseIITopData c)
    {A B : List ℕ} (m : (A,B) ∈ c.F) (h : ℕ) :
    2+2*((h-1)/2)*countGe B h ≤ A.length := by
  classical
  have eq : ((h-1)/2)*countGe B h = ∑ j : Fin B.length, if h≤B[j] then (h-1)/2 else 0 := by
    rw [countGe_eq_card_fin,← Finset.sum_filter,Finset.sum_const,smul_eq_mul,Nat.mul_comm]
  have le : ((h-1)/2)*countGe B h ≤ ∑ j : Fin B.length, (B[j]-1)/2 := by
    rw [eq]
    apply Finset.sum_le_sum
    intro i _
    split_ifs with hi
    · exact Nat.div_le_div_right (Nat.sub_le_sub_right hi 1)
    · exact Nat.zero_le _
  rw [Nat.mul_assoc]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left 2 le) 2).trans (fitBdry_source_parity_charge top m)
end Erdos561
end Mod134
section Mod135
open Finset SimpleGraph
open scoped Classical
namespace Erdos561
private def subsetWeight {α : Type*} [DecidableEq α] (q : ℕ) (S : Finset α) (f : Finset α → ℕ) : ℕ :=
  ∑ U ∈ S.powerset, q^(S \ U).card * f U
private lemma weight_insert {α : Type*} [DecidableEq α] (q : ℕ) (S : Finset α) {x : α}
    (hx : x ∉ S) (f : Finset α → ℕ) :
    subsetWeight q (insert x S) f = q * subsetWeight q S f + subsetWeight q S (fun U => f (insert x U)) := by
  simp only [subsetWeight, sum_powerset_insert hx, Finset.mul_sum]
  congr 1
  · apply sum_congr rfl
    intro U hU
    have out : x ∉ U := fun mem => hx (mem_powerset.mp hU mem)
    rw [insert_sdiff_of_notMem _ out, card_insert_of_notMem (fun h => hx (mem_sdiff.mp h).1),pow_succ]
    ring
  · apply sum_congr rfl
    intro U _
    have eq : S \ insert x U = S \ U := by ext y; by_cases h : y=x <;> simp_all
    rw [insert_sdiff_insert,eq]
private theorem weight_const {α : Type*} [DecidableEq α] (q : ℕ) (S : Finset α) (c : ℕ) :
    subsetWeight q S (fun _ => c) = (q+1)^S.card*c := by
  induction S using Finset.induction_on with
  | empty => simp [subsetWeight]
  | @insert x S hx ih => rw [weight_insert q S hx,ih,card_insert_of_notMem hx,pow_succ]; ring
private def fewChoices (q : ℕ) : ℕ → ℕ → ℕ
  | 0, t => if 0<t then 1 else 0
  | n+1,t => q * fewChoices q n t + fewChoices q n (t-1)
private lemma weight_few {α : Type*} [DecidableEq α] (q : ℕ) (S : Finset α) (t : ℕ) :
    subsetWeight q S (fun U => if U.card<t then 1 else 0) = fewChoices q S.card t := by
  induction S using Finset.induction_on generalizing t with
  | empty => cases t <;> simp [subsetWeight,fewChoices,filter_singleton]
  | @insert x S hx ih =>
    rw [weight_insert q S hx,card_insert_of_notMem hx,fewChoices,ih,←ih (t-1)]
    congr 1
    apply sum_congr rfl
    intro U hU
    have out : x ∉ U := fun mem => hx (mem_powerset.mp hU mem)
    dsimp only
    rw [card_insert_of_notMem out]
    split_ifs <;> omega
private lemma weight_outside {α : Type*} [DecidableEq α] (q : ℕ) (T R : Finset α)
    (disj : Disjoint R T) (f : Finset α → ℕ) :
    subsetWeight q (R ∪ T) (fun U => f (U ∩ T)) = (q+1)^R.card * subsetWeight q T f := by
  induction R using Finset.induction_on with
  | empty =>
    simp only [empty_union,card_empty,pow_zero,one_mul]
    apply sum_congr rfl
    intro U hU
    simp only [inter_eq_left.mpr (mem_powerset.mp hU)]
  | @insert x R hx ih =>
    obtain ⟨xt,rt⟩ := disjoint_insert_left.mp disj
    rw [insert_union,weight_insert q (R ∪ T) (by simpa using And.intro hx xt)]
    have drop (U : Finset α) : insert x U ∩ T = U ∩ T := by
      ext y; by_cases eq : y=x <;> simp_all
    simp only [drop,ih rt,card_insert_of_notMem hx,pow_succ]
    ring
private theorem weight_event {α : Type*} [DecidableEq α] (q t : ℕ) (K T : Finset α) {z : α}
    (zK : z∈K) (sub : T⊆K) (out : z∉T) :
    subsetWeight q K (fun U => if z∈U ∨ (U∩T).card<t then 1 else 0) =
      (q+1)^(K.card-(T.card+1)) * ((q+1)^T.card + q*fewChoices q T.card t) := by
  let L := insert z T
  let R := K \ L
  have Lsub : L⊆K := insert_subset zK sub
  let f := fun U : Finset α => if z∈U ∨ (U∩T).card<t then 1 else 0
  have loc (U : Finset α) : f (U∩L)=f U := by
    have subT : T⊆L := subset_insert ..
    simp only [f,mem_inter,show z∈L from mem_insert_self ..,and_true,inter_assoc,inter_eq_right.mpr subT]
  have wide := weight_outside q L R (Finset.sdiff_disjoint) f
  rw [show R ∪ L=K from sdiff_union_of_subset Lsub] at wide
  simp only [loc] at wide
  rw [show K.card-(T.card+1)=R.card by simp [R,L,card_sdiff_of_subset Lsub,card_insert_of_notMem out],wide]
  congr 1
  rw [show L=insert z T from rfl,weight_insert q T out]
  have zero : subsetWeight q T f = fewChoices q T.card t := by
    rw [←weight_few q T t]
    apply sum_congr rfl
    intro U hU
    have US := mem_powerset.mp hU
    simp only [f,show z∉U from fun h => out (US h),false_or,inter_eq_left.mpr US]
  simp only [zero,f,mem_insert_self,true_or,if_true,weight_const,mul_one,Nat.add_comm]
private theorem rate_twelve : 8*(3^12 + 2*fewChoices 2 12 2) ≤ 3*3^13 := by decide
private theorem sample_neighbor_relation {N n : ℕ} (R : Fin N → Fin N → Prop)
    [DecidableRel R] (irr : ∀ z, ¬R z z) (K : Finset (Fin N))
    (q t a b : ℕ) (rate : a*((q+1)^n+q*fewChoices q n t) ≤ b*(q+1)^(n+1))
    (full : ∀ z∈K, n≤(K.filter (R z)).card) :
    ∃ Q⊆K, a*Q.card≤b*K.card ∧ ∀ z∈K, z∉Q → t≤(Q.filter (R z)).card := by
  classical
  by_cases ne : K.Nonempty
  · have pick (z : Fin N) (hz : z ∈ K) :=
      exists_subset_card_eq (s:=K.filter (R z)) (full z hz)
    let T := fun z => if hz : z∈K then (pick z hz).choose else ∅
    have sub z (hz : z ∈ K) : T z ⊆ K.filter (R z) := by
      simpa only [T,dif_pos hz] using (pick z hz).choose_spec.1
    have size z (hz : z ∈ K) : (T z).card=n := by
      simpa only [T,dif_pos hz] using (pick z hz).choose_spec.2
    have out z (hz : z ∈ K) : z∉T z := fun m => irr z (mem_filter.mp (sub z hz m)).2
    let event := fun z (U : Finset (Fin N)) => z∈U ∨ (U ∩ T z).card<t
    let choice := fun U : Finset (Fin N) => K.filter (fun z => event z U)
    have bound z (hz : z ∈ K) :
        a*subsetWeight q K (fun U => if event z U then 1 else 0) ≤ b*(q+1)^K.card := by
      rw [show subsetWeight q K (fun U => if event z U then 1 else 0) = _ from
        weight_event q t K (T z) hz ((sub z hz).trans (filter_subset ..)) (out z hz),size z hz]
      have le : n+1 ≤ K.card := by
        have lt := card_le_card (insert_subset hz ((sub z hz).trans (filter_subset ..)))
        rwa [card_insert_of_notMem (out z hz),size z hz] at lt
      have E : (q+1)^K.card=(q+1)^(K.card-(n+1))*(q+1)^(n+1) := by rw [←pow_add,Nat.sub_add_cancel le]
      rw [E]
      calc
        _ = (q+1)^(K.card-(n+1)) * (a*((q+1)^n+q*fewChoices q n t)) := by ring
        _ ≤ _ := (Nat.mul_le_mul_left _ rate).trans_eq (by ring)
    have total := sum_le_sum bound
    rw [←Finset.mul_sum] at total
    have swap : (∑ z∈K, subsetWeight q K (fun U => if event z U then 1 else 0)) =
        subsetWeight q K (fun U => (choice U).card) := by
      unfold subsetWeight
      rw [sum_comm]
      apply sum_congr rfl
      intro U _
      rw [←Finset.mul_sum]
      rw [←sum_filter]; simp [choice]
    rw [swap,sum_const,nsmul_eq_mul] at total
    obtain ⟨U,mem,low⟩ : ∃ U∈K.powerset, a*(choice U).card≤b*K.card := by
      by_contra! high
      have less := sum_le_sum (s:=K.powerset) (fun U hu => Nat.mul_le_mul_left (q^(K \ U).card)
        (Nat.succ_le_of_lt (high U hu)))
      have lt : subsetWeight q K (fun _ => b*K.card+1) ≤ a * subsetWeight q K (fun U => (choice U).card) := by
        simpa only [subsetWeight,Finset.mul_sum,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using less
      rw [weight_const] at lt
      have hp : 0<(q+1)^K.card := Nat.pow_pos (by omega)
      nlinarith only [lt,total,hp]
    refine ⟨choice U,filter_subset ..,low,?_⟩
    intro z hz away
    have no : ¬event z U := fun yes => away (mem_filter.mpr ⟨hz,yes⟩)
    have large : t≤(U ∩ T z).card := Nat.le_of_not_gt fun h => no (.inr h)
    apply large.trans (card_le_card ?_)
    intro x hx
    obtain ⟨ux,tx⟩ := mem_inter.mp hx
    obtain ⟨xK,adj⟩ := mem_filter.mp (sub z hz tx)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨xK,.inl ux⟩,adj⟩
  · rw [not_nonempty_iff_eq_empty.mp ne]
    exact ⟨∅,Subset.rfl,by simp,by simp⟩
private theorem fitBdry_sample_cover {N n : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N))
    (q t a b : ℕ) (rate : a*((q+1)^n+q*fewChoices q n t) ≤ b*(q+1)^(n+1))
    (full : ∀ z∈K, n≤degIn G K z) :
    ∃ Q⊆K, a*Q.card≤b*K.card ∧ ∀ z∈K, z∉Q → t≤degIn G Q z :=
  sample_neighbor_relation G.Adj (fun z => G.loopless.irrefl z) K q t a b rate full
theorem fitBdry_two_neighbor_set_eleven {N : ℕ} (G : SimpleGraph (Fin N))
    (K : Finset (Fin N)) (large : 11≤K.card) (defect : bdryDef G 11 K≤3) :
    ∃ Q⊆K, 12*Q.card≤5*K.card+12 ∧ ∀ z∈K,z∉Q→2≤degIn G Q z := by
  classical
  let R := fun z y => if 10≤degIn G K z then G.Adj z y else y≠z
  have ir z : ¬R z z := by simp [R]
  have enough z (hz : z∈K) : 10≤(K.filter (R z)).card := by
    by_cases high : 10≤degIn G K z
    · have eq : K.filter (R z)=K.filter (G.Adj z) := by ext y; simp [R,high]
      rw [eq]
      exact high
    · have e : K.filter (R z)=K.erase z := by ext y; simp [R,high,and_comm]
      rw [e,card_erase_of_mem hz]
      omega
  obtain ⟨P,sub,size,hit⟩ := sample_neighbor_relation (n:=10) R ir K 2 2 12 5 (by decide) enough
  let bad := K.filter (fun z => degIn G K z<10)
  have loss : 2*bad.card≤bdryDef G 11 K := by
    have each := sum_le_sum (s:=bad) (f:=fun _=>2) (g:=fun z=>11-degIn G K z)
      (fun z hz => by have d := (mem_filter.mp (show z∈K.filter _ from hz)).2; omega)
    have le := sum_le_sum_of_subset_of_nonneg (f:=fun z=>11-degIn G K z) (show bad⊆K from filter_subset ..)
      (fun _ _ _=>Nat.zero_le _)
    simpa [bdryDef,mul_comm] using each.trans le
  refine ⟨P ∪ bad,union_subset sub (filter_subset ..),?_,?_⟩
  · have := card_union_le P bad
    omega
  · intro z hz away
    have high : 10≤degIn G K z := by
      by_contra! low
      exact away (mem_union_right P (mem_filter.mpr ⟨hz,low⟩))
    have cap := hit z hz (fun m=>away (mem_union_left _ m))
    simp only [R,high,if_true] at cap
    exact cap.trans (card_le_card (filter_subset_filter _ (subset_union_left (s₁:=P) (s₂:=bad))))
theorem fitBdry_two_neighbor_set {N D : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N))
    (large : 12≤D) (full : ∀ z∈K, D≤degIn G K z) :
    ∃ Q⊆K, 8*Q.card≤3*K.card ∧ ∀ z∈K,z∉Q→2≤degIn G Q z :=
  fitBdry_sample_cover (n:=12) G K 2 2 8 3 rate_twelve (fun z hz => large.trans (full z hz))
theorem fitBdry_two_neighbor_set_eight {N D : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N))
    (large : 8≤D) (full : ∀ z∈K, D≤degIn G K z) :
    ∃ Q⊆K, 15*Q.card≤7*K.card ∧ ∀ z∈K,z∉Q→2≤degIn G Q z :=
  fitBdry_sample_cover (n:=8) G K 2 2 15 7 (by decide) (fun z hz => large.trans (full z hz))
theorem fitBdry_two_neighbor_set_ten {N D : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N))
    (large : 10≤D) (full : ∀ z∈K, D≤degIn G K z) :
    ∃ Q⊆K, 12*Q.card≤5*K.card ∧ ∀ z∈K,z∉Q→2≤degIn G Q z :=
  fitBdry_sample_cover (n:=10) G K 2 2 12 5 (by decide) (fun z hz => large.trans (full z hz))
theorem fitBdry_one_neighbor_set_seven {N D : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N))
    (large : 7≤D) (full : ∀ z∈K, D≤degIn G K z) :
    ∃ Q⊆K, 8*Q.card≤3*K.card ∧ ∀ z∈K,z∉Q→1≤degIn G Q z :=
  fitBdry_sample_cover (n:=7) G K 3 1 8 3 (by decide) (fun z hz => large.trans (full z hz))
theorem fitBdry_one_neighbor_set_eight {N D : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N))
    (large : 8≤D) (full : ∀ z∈K, D≤degIn G K z) :
    ∃ Q⊆K, 3*Q.card≤K.card ∧ ∀ z∈K,z∉Q→1≤degIn G Q z := by
  simpa only [one_mul] using fitBdry_sample_cover (n:=8) G K 3 1 3 1 (by decide)
    (fun z hz => large.trans (full z hz))
end Erdos561
end Mod135
section Mod136
open SimpleGraph Finset
open scoped Classical
namespace Erdos561
theorem fitBdry_component_pure_tau {c : CaseIICtx} {h t : ℕ} (Q : Finset (Fin c.N))
    (hit : ∀ K∈c.Ks, ∀ x ∈ K, x∉Q → t≤degIn c.G Q x) (enough : c.D≤h+t) :
    tauAB c.G h 0 ≤ Q.card+c.X.card+tauAB c.H h 0 := by
  classical
  obtain ⟨Z,col,card⟩ := exists_min_tauAB c.H h 0
  have deg := (hasABColoring_zero_iff _ h).mp col
  let U := Q ∪ c.X ∪ Z
  let G' := deleteVertsEdges c.G U
  have small (x : Fin c.N) : G'.degree x ≤ h := by
    rw [←G'.card_neighborFinset_eq_degree]
    by_cases isolated : x∈U
    · have empty : G'.neighborFinset x = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        rw [mem_neighborFinset] at hy
        exact hy.2.1 isolated
      simp [empty]
    by_cases inside : ∃ K∈c.Ks, x∈K
    · obtain ⟨K,mem,inside⟩ := inside
      have disj : Disjoint (G'.neighborFinset x) (Q.filter (c.G.Adj x)) := by
        apply Finset.disjoint_left.mpr
        intro y removed kept
        rw [mem_neighborFinset] at removed
        change c.G.Adj x y ∧ x ∉ U ∧ y ∉ U at removed
        exact removed.2.2 (mem_union_left _ (mem_union_left _ (mem_filter.mp kept).1))
      have sub : G'.neighborFinset x ∪ Q.filter (c.G.Adj x) ⊆ c.G.neighborFinset x := by
        intro y hy
        rw [mem_neighborFinset]
        rcases mem_union.mp hy with keep | removed
        · rw [mem_neighborFinset] at keep
          exact keep.1
        · exact (mem_filter.mp removed).2
      have sum := card_le_card sub
      rw [card_union_of_disjoint disj,SimpleGraph.card_neighborFinset_eq_degree] at sum
      have get := hit K mem x inside (fun q => isolated (mem_union_left _ (mem_union_left _ q)))
      change t ≤ (Q.filter (c.G.Adj x)).card at get
      have dx := c.hdegG x
      rw [G'.card_neighborFinset_eq_degree]
      exact (show G'.degree x ≤ h by
        rw [c.G.card_neighborFinset_eq_degree] at sum
        omega)
    · have sub : G'.neighborFinset x ⊆ (deleteVertsEdges c.H Z).neighborFinset x := by
        intro y hy
        rw [mem_neighborFinset] at hy ⊢
        change c.G.Adj x y ∧ x ∉ U ∧ y ∉ U at hy
        obtain ⟨edge,hx,hy⟩ := hy
        simp only [U,mem_union,not_or] at hx hy
        refine ⟨⟨?_,hx.1.2,hy.1.2⟩,hx.2,hy.2⟩
        exact (delIntEdgesList_adj_iff ..).mpr ⟨edge,fun K mem xy => inside ⟨K,mem,xy.1⟩⟩
      exact
        (card_le_card sub).trans (show ((deleteVertsEdges c.H Z).neighborFinset x).card ≤ h by
          rw [card_neighborFinset_eq_degree]; exact deg x)
  have cover := tauAB_le_of_coloring ((hasABColoring_zero_iff G' h).mpr small)
  exact cover.trans ((card_union_le ..).trans (Nat.add_le_add (card_union_le ..) card.le))
theorem fitBdry_single_pure_tau {c : CaseIICtx} {j h t : ℕ} (w : TrappedWitness c j)
    (single : c.Ks.length=1) (Q : Finset (Fin c.N))
    (hit : ∀ x ∈ w.K_star, x∉Q → t≤degIn c.G Q x) (enough : c.D≤h+t) :
    tauAB c.G h 0 ≤ Q.card+c.X.card+tauAB c.H h 0 := by
  obtain ⟨K,only⟩ := List.length_eq_one_iff.mp single
  have eq : w.K_star=K := by simpa only [only,List.mem_singleton] using w.hK
  apply fitBdry_component_pure_tau Q _ enough
  intro L mem
  have : L=w.K_star := (List.mem_singleton.mp (only ▸ mem)).trans eq.symm
  exact this ▸ hit
end Erdos561
end Mod136
