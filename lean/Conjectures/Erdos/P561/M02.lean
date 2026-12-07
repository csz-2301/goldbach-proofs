import Mathlib.Order.Lattice.Nat
import Conjectures.Erdos.P561.M01
/- Adapted from github.com/rleshner/erdos-561 (1abd4cd12c3782d22916dbf41f4dfaf26c8f4cbc), MIT License, Copyright (c) 2026 Robert Leshner. -/
section Mod8
namespace Erdos561
open SimpleGraph Finset
noncomputable def halfFinset {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α β : ℕ) (v : Fin N) : Finset (GadgetVert G α β) := by
  classical
  exact Finset.univ.filter (fun x => match x with | .half u _ _ => u = v | _ => False)
lemma card_halfFinset {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α β : ℕ) (v : Fin N) : (halfFinset G α β v).card = G.degree v := by
  classical
  rw [← G.card_neighborFinset_eq_degree v]
  refine Finset.card_bij (fun x _ => match x with | .half _ w _ => w | _ => v) ?_ ?_ ?_
  · intro x hx
    cases x with
    | half u w h =>
      have hu : u = v := (Finset.mem_filter.mp hx).2
      subst u; exact (mem_neighborFinset G v w).mpr h
    | must _ _ => simp [halfFinset] at hx
    | flex _ _ => simp [halfFinset] at hx
    | parity _ => simp [halfFinset] at hx
  · intro x₁ hx₁ x₂ hx₂ heq
    cases x₁ with
    | half u₁ w₁ h₁ =>
      have hu₁ : u₁ = v := (Finset.mem_filter.mp hx₁).2; subst u₁
      cases x₂ with
      | half u₂ w₂ h₂ =>
        have hu₂ : u₂ = v := (Finset.mem_filter.mp hx₂).2; subst u₂
        dsimp at heq; subst heq; rfl
      | must _ _ => simp [halfFinset] at hx₂
      | flex _ _ => simp [halfFinset] at hx₂
      | parity _ => simp [halfFinset] at hx₂
    | must _ _ => simp [halfFinset] at hx₁
    | flex _ _ => simp [halfFinset] at hx₁
    | parity _ => simp [halfFinset] at hx₁
  · intro w hw
    have hadj : G.Adj v w := (mem_neighborFinset G v w).mp hw
    exact ⟨.half v w hadj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
noncomputable def flexAllFinset {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α β : ℕ) : Finset (GadgetVert G α β) := by
  classical
  exact Finset.univ.filter (fun x => match x with | .flex _ _ => True | .parity _ => True | _ => False)
lemma flexAllFinset_clique {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α β : ℕ) {x y : GadgetVert G α β} (hx : x ∈ flexAllFinset G α β) (hy : y ∈ flexAllFinset G α β)
    (hne : x ≠ y) : (gadgetGraph G α β).Adj x y := by
  cases x <;> cases y <;> simp only [flexAllFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  · simp only [gadgetGraph, gadgetAdj]
    rintro ⟨rfl, hj⟩
    exact hne (by congr 1; exact eq_of_heq hj)
  · simp [gadgetGraph, gadgetAdj]
  · simp [gadgetGraph, gadgetAdj]
  · exact absurd rfl hne
def belongsTo {N : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] {α β : ℕ}
    (v : Fin N) : GadgetVert G α β → Prop
  | .half u _ _ => u = v
  | .must u _ => u = v
  | .flex u _ => u = v
  | .parity _ => False
set_option maxHeartbeats 800000 in
theorem lovasz_ab_factor_criterion_deficiency
    (N : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α β : ℕ) (hα : 1 ≤ α) (hβ : 1 ≤ β)
    (hdeg : ∀ v : Fin N, G.degree v ≤ α + β)
    (hno : ¬ HasABColoring G α β) :
    ∃ (S T : Finset (Fin N)) (Cs : Finset (Finset (Fin N))),
      Disjoint S T ∧
      (∀ C ∈ Cs, C ⊆ Finset.univ \ (S ∪ T)) ∧
      (∀ C ∈ Cs, C.Nonempty) ∧
      (Cs : Set (Finset (Fin N))).PairwiseDisjoint id ∧
      (∀ C ∈ Cs, ∀ u ∈ C, ∀ w ∈ Finset.univ \ (S ∪ T), G.Adj u w → w ∈ C) ∧
      (∀ C ∈ Cs, ∀ v ∈ C, G.degree v = α + β) ∧
      lovaszA G α β S T < (Cs.card : ℤ) ∧
      (∀ C ∈ Cs, Odd (β * C.card + (crossEdges G C S).card)) ∧
      (∀ A : Finset (GadgetVert G α β),
        ((oddCompCount (gadgetGraph G α β) A : ℤ) - (A.card : ℤ)) + lovaszA G α β S T ≤
          (Cs.card : ℤ) + 1) := by
  classical
  let W := GadgetVert G α β
  let Γ : SimpleGraph W := gadgetGraph G α β
  have hnoPM : ∀ M : Γ.Subgraph, ¬ M.IsPerfectMatching := fun M hM =>
    hno (hasABColoring_of_perfectMatching G α β hdeg M hM)
  have hexViol : ∃ u : Set W, Γ.IsTutteViolator u := by
    by_contra hall
    push Not at hall
    obtain ⟨M, hM⟩ := SimpleGraph.tutte.mpr hall
    exact hnoPM M hM
  obtain ⟨u₀, hu₀⟩ := hexViol
  let defVal : Finset W → ℤ := fun U => (oddCompCount Γ U : ℤ) - (U.card : ℤ)
  obtain ⟨U_max, _, hU_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset W)) defVal Finset.univ_nonempty
  let MaxSet : Finset (Finset W) := Finset.univ.filter (fun U => defVal U = defVal U_max)
  have hMaxSet_ne : MaxSet.Nonempty := ⟨U_max, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  obtain ⟨U, hU_mem, hU_min⟩ := Finset.exists_min_image MaxSet Finset.card hMaxSet_ne
  have hU_max_eq : defVal U = defVal U_max := (Finset.mem_filter.mp hU_mem).2
  have hU_ge : ∀ U' : Finset W, defVal U' ≤ defVal U := fun U' =>
    hU_max_eq.symm ▸ hU_max U' (Finset.mem_univ _)
  have hdef_pos : (1 : ℤ) ≤ defVal U := by
    have hu₀_fin : (u₀.toFinset.card : ℤ) < (oddCompCount Γ u₀.toFinset : ℤ) := by
      unfold SimpleGraph.IsTutteViolator at hu₀
      unfold oddCompCount
      rw [Set.coe_toFinset]
      rw [Set.ncard_eq_toFinset_card'] at hu₀
      exact_mod_cast hu₀
    have hle := hU_ge u₀.toFinset
    dsimp only [defVal] at hle ⊢
    omega
  have hdef_ge2 : (U.card : ℤ) + 2 ≤ (oddCompCount Γ U : ℤ) := by
    have heven := card_gadgetVert_even G α β hdeg
    have hpar := oddCompCount_parity Γ U
    change (oddCompCount Γ U + U.card) % 2 = Fintype.card (GadgetVert G α β) % 2 at hpar
    rcases heven with ⟨k, hk⟩
    have hmod : (oddCompCount Γ U + U.card) % 2 = 0 := by omega
    dsimp only [defVal] at hdef_pos
    omega
  let Γ₁ := ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).coe
  have hΓ₁_adj : ∀ a b : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts,
      Γ₁.Adj a b ↔ Γ.Adj a.1 b.1 := by
    intro a b
    have ha := a.2; have hb := b.2
    simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
      Finset.mem_coe, true_and] at ha hb
    simp [Γ₁, ha, hb]
  have hΓ₁_ne : Nonempty Γ₁.ConnectedComponent := by
    have hpos : 0 < Γ₁.oddComponents.ncard := by
      change (U.card : ℤ) + 2 ≤ (Γ₁.oddComponents.ncard : ℤ) at hdef_ge2; omega
    obtain ⟨c, _⟩ := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hpos)
    exact ⟨c⟩
  let c₀ : Γ₁.ConnectedComponent := Classical.arbitrary _
  have hno_touch2 : ∀ x ∈ U, ¬ ∃ c₁ c₂ : Γ₁.ConnectedComponent,
      ∀ y : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts,
        Γ.Adj x y.1 → Γ₁.connectedComponentMk y = c₁ ∨ Γ₁.connectedComponentMk y = c₂ := by
    intro x hx htouch
    have her := oddCompCount_erase_ge Γ U x hx htouch
    have hcard_er : (U.erase x).card + 1 = U.card := by
      have := Finset.card_erase_of_mem hx
      have hpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨x, hx⟩
      omega
    have hdef_le : defVal U ≤ defVal (U.erase x) := by
      dsimp only [defVal]; omega
    have hdef_eq : defVal (U.erase x) = defVal U_max := le_antisymm (hU_max _ (Finset.mem_univ _)) (hU_max_eq ▸ hdef_le)
    have hmem_er : U.erase x ∈ MaxSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdef_eq⟩
    have hmin_le := hU_min (U.erase x) hmem_er
    omega
  have hFlex_comp : ∃ cFlex : Γ₁.ConnectedComponent,
      ∀ y : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts,
        y.1 ∈ flexAllFinset G α β → Γ₁.connectedComponentMk y = cFlex := by
    by_cases hex : ∃ y : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts, y.1 ∈ flexAllFinset G α β
    · obtain ⟨y₀, hy₀⟩ := hex
      refine ⟨Γ₁.connectedComponentMk y₀, fun y hy => ?_⟩
      by_cases heq : y = y₀
      · rw [heq]
      · rw [ConnectedComponent.eq]
        have hne : y.1 ≠ y₀.1 := fun h => heq (Subtype.ext h)
        exact Adj.reachable ((hΓ₁_adj y y₀).mpr (flexAllFinset_clique G α β hy hy₀ hne))
    · push Not at hex
      exact ⟨c₀, fun y hy => absurd hy (hex y)⟩
  obtain ⟨cFlex, hcFlex⟩ := hFlex_comp
  let S : Finset (Fin N) := Finset.univ.filter (fun v => coreFinset G α β v ⊆ U)
  let T : Finset (Fin N) := (Finset.univ \ S).filter (fun v => halfFinset G α β v ⊆ U)
  let Y : Finset (Fin N) := Finset.univ \ (S ∪ T)
  have hST : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro v hvS hvT
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvT).1).2 hvS
  have hparity_notU : ∀ h : Odd (α * N), GadgetVert.parity (G := G) (α := α) (β := β) h ∉ U := by
    intro h hmem
    apply hno_touch2 (.parity h) hmem
    refine ⟨cFlex, cFlex, fun y hy => Or.inl (hcFlex y ?_)⟩
    cases hy1 : y.1 with
    | flex _ _ => simp [flexAllFinset]
    | parity _ => simp [flexAllFinset]
    | half _ _ _ => rw [hy1] at hy; simp [Γ, gadgetGraph, gadgetAdj] at hy
    | must _ _ => rw [hy1] at hy; simp [Γ, gadgetGraph, gadgetAdj] at hy
  have hS_half : ∀ v ∈ S, Disjoint (halfFinset G α β v) U := by
    intro v hvS
    have hcore_sub : coreFinset G α β v ⊆ U := (Finset.mem_filter.mp hvS).2
    rw [Finset.disjoint_left]
    intro x hx hxU
    cases hx_eq : x with
    | half u w h =>
      rw [hx_eq] at hx hxU
      have hu : u = v := (Finset.mem_filter.mp hx).2; subst u
      apply hno_touch2 (.half v w h) hxU
      by_cases hwu : GadgetVert.half (G := G) (α := α) (β := β) w v h.symm ∈ U
      · refine ⟨c₀, c₀, fun y hy => ?_⟩
        exfalso
        have hy_notU : y.1 ∉ U := by
          have := y.2; simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff,
            Set.mem_univ, Finset.mem_coe, true_and] at this; exact this
        cases hy1 : y.1 with
        | half u' w' h' =>
          rw [hy1] at hy hy_notU; simp only [Γ, gadgetGraph, gadgetAdj] at hy
          rcases hy with ⟨rfl, rfl⟩; exact hy_notU hwu
        | must u' i =>
          rw [hy1] at hy hy_notU; simp only [Γ, gadgetGraph, gadgetAdj] at hy; subst hy
          exact hy_notU (hcore_sub (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))
        | flex u' j =>
          rw [hy1] at hy hy_notU; simp only [Γ, gadgetGraph, gadgetAdj] at hy; subst hy
          exact hy_notU (hcore_sub (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)))
        | parity _ => rw [hy1] at hy; simp [Γ, gadgetGraph, gadgetAdj] at hy
      · let y₀ : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts :=
          ⟨.half w v h.symm, by simp [hwu]⟩
        refine ⟨Γ₁.connectedComponentMk y₀, c₀, fun y hy => Or.inl ?_⟩
        have hy_notU : y.1 ∉ U := by
          have := y.2; simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff,
            Set.mem_univ, Finset.mem_coe, true_and] at this; exact this
        cases hy1 : y.1 with
        | half u' w' h' =>
          rw [hy1] at hy; simp only [Γ, gadgetGraph, gadgetAdj] at hy
          rcases hy with ⟨rfl, rfl⟩
          have : y = y₀ := Subtype.ext hy1
          rw [this]
        | must u' i =>
          rw [hy1] at hy hy_notU; simp only [Γ, gadgetGraph, gadgetAdj] at hy; subst hy
          exact absurd (hcore_sub (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))) hy_notU
        | flex u' j =>
          rw [hy1] at hy hy_notU; simp only [Γ, gadgetGraph, gadgetAdj] at hy; subst hy
          exact absurd (hcore_sub (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))) hy_notU
        | parity _ => rw [hy1] at hy; simp [Γ, gadgetGraph, gadgetAdj] at hy
    | must _ _ => simp [halfFinset, hx_eq] at hx
    | flex _ _ => simp [halfFinset, hx_eq] at hx
    | parity _ => simp [halfFinset, hx_eq] at hx
  have hT_core : ∀ v ∈ T, Disjoint (coreFinset G α β v) U := by
    intro v hvT
    have hhalf_sub : halfFinset G α β v ⊆ U := (Finset.mem_filter.mp hvT).2
    rw [Finset.disjoint_left]
    intro x hx hxU
    rcases Finset.mem_union.mp hx with hmust | hflex
    · rcases Finset.mem_image.mp hmust with ⟨i, _, rfl⟩
      apply hno_touch2 (.must v i) hxU
      refine ⟨c₀, c₀, fun y hy => ?_⟩
      exfalso
      have hy_notU : y.1 ∉ U := by
        have := y.2; simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff,
          Set.mem_univ, Finset.mem_coe, true_and] at this; exact this
      cases hy1 : y.1 with
      | half u' w' h' =>
        rw [hy1] at hy hy_notU; simp only [Γ, gadgetGraph, gadgetAdj] at hy; subst hy
        exact hy_notU (hhalf_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))
      | must _ _ => rw [hy1] at hy; simp [Γ, gadgetGraph, gadgetAdj] at hy
      | flex _ _ => rw [hy1] at hy; simp [Γ, gadgetGraph, gadgetAdj] at hy
      | parity _ => rw [hy1] at hy; simp [Γ, gadgetGraph, gadgetAdj] at hy
    · rcases Finset.mem_image.mp hflex with ⟨j, _, rfl⟩
      apply hno_touch2 (.flex v j) hxU
      refine ⟨cFlex, cFlex, fun y hy => Or.inl (hcFlex y ?_)⟩
      have hy_notU : y.1 ∉ U := by
        have := y.2; simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff,
          Set.mem_univ, Finset.mem_coe, true_and] at this; exact this
      cases hy1 : y.1 with
      | half u' w' h' =>
        rw [hy1] at hy hy_notU; simp only [Γ, gadgetGraph, gadgetAdj] at hy; subst hy
        exact absurd (hhalf_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)) hy_notU
      | must _ _ => rw [hy1] at hy; simp [Γ, gadgetGraph, gadgetAdj] at hy
      | flex _ _ => simp [flexAllFinset]
      | parity _ => simp [flexAllFinset]
  have hY_half : ∀ v ∈ Y, Disjoint (halfFinset G α β v) U := by
    intro v hvY
    have hvnotS : v ∉ S := fun h => (Finset.mem_sdiff.mp hvY).2 (Finset.mem_union_left _ h)
    have hvnotT : v ∉ T := fun h => (Finset.mem_sdiff.mp hvY).2 (Finset.mem_union_right _ h)
    have hex_h0 : ∃ h0 ∈ halfFinset G α β v, h0 ∉ U := by
      by_contra hall; push Not at hall
      exact hvnotT (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvnotS⟩, hall⟩)
    obtain ⟨h0, hh0_mem, hh0_notU⟩ := hex_h0
    let y_h0 : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts :=
      ⟨h0, by simp [hh0_notU]⟩
    rw [Finset.disjoint_left]
    intro x hx hxU
    cases hx_eq : x with
    | half u w h =>
      rw [hx_eq] at hx hxU
      have hu : u = v := (Finset.mem_filter.mp hx).2; subst u
      apply hno_touch2 (.half v w h) hxU
      let c_other : Γ₁.ConnectedComponent :=
        if hwu : GadgetVert.half (G := G) (α := α) (β := β) w v h.symm ∈ U then c₀
        else Γ₁.connectedComponentMk ⟨.half w v h.symm, by simp [hwu]⟩
      refine ⟨Γ₁.connectedComponentMk y_h0, c_other, fun y hy => ?_⟩
      cases hy1 : y.1 with
      | half u' w' h' =>
        right
        rw [hy1] at hy; simp only [Γ, gadgetGraph, gadgetAdj] at hy
        rcases hy with ⟨hu', hw'⟩; subst u'; subst w'
        have hwu : GadgetVert.half (G := G) (α := α) (β := β) w v h.symm ∉ U := by
          have := y.2; simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff,
            Set.mem_univ, Finset.mem_coe, true_and] at this; rwa [hy1] at this
        simp only [c_other, dif_neg hwu]
        congr 1; exact Subtype.ext hy1
      | must u' i =>
        left
        rw [hy1] at hy; simp only [Γ, gadgetGraph, gadgetAdj] at hy; subst hy
        rw [ConnectedComponent.eq]
        apply Adj.reachable
        rw [hΓ₁_adj, hy1]
        cases hh0_eq : h0 with
        | half u₀ w₀ h₀ =>
          rw [hh0_eq] at hh0_mem
          have hu₀ : u₀ = v := (Finset.mem_filter.mp hh0_mem).2; subst u₀
          simp [Γ, gadgetGraph, gadgetAdj, y_h0, hh0_eq]
        | must _ _ => simp [halfFinset, hh0_eq] at hh0_mem
        | flex _ _ => simp [halfFinset, hh0_eq] at hh0_mem
        | parity _ => simp [halfFinset, hh0_eq] at hh0_mem
      | flex u' j =>
        left
        rw [hy1] at hy; simp only [Γ, gadgetGraph, gadgetAdj] at hy; subst hy
        rw [ConnectedComponent.eq]
        apply Adj.reachable
        rw [hΓ₁_adj, hy1]
        cases hh0_eq : h0 with
        | half u₀ w₀ h₀ =>
          rw [hh0_eq] at hh0_mem
          have hu₀ : u₀ = v := (Finset.mem_filter.mp hh0_mem).2; subst u₀
          simp [Γ, gadgetGraph, gadgetAdj, y_h0, hh0_eq]
        | must _ _ => simp [halfFinset, hh0_eq] at hh0_mem
        | flex _ _ => simp [halfFinset, hh0_eq] at hh0_mem
        | parity _ => simp [halfFinset, hh0_eq] at hh0_mem
      | parity _ => rw [hy1] at hy; simp [Γ, gadgetGraph, gadgetAdj] at hy
    | must _ _ => simp [halfFinset, hx_eq] at hx
    | flex _ _ => simp [halfFinset, hx_eq] at hx
    | parity _ => simp [halfFinset, hx_eq] at hx
  have hY_core : ∀ v ∈ Y, Disjoint (coreFinset G α β v) U := by
    intro v hvY
    have hvnotS : v ∉ S := fun h => (Finset.mem_sdiff.mp hvY).2 (Finset.mem_union_left _ h)
    have hex_c0 : ∃ c ∈ coreFinset G α β v, c ∉ U := by
      by_contra hall; push Not at hall
      exact hvnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
    obtain ⟨cv, hcv_mem, hcv_notU⟩ := hex_c0
    let y_cv : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts :=
      ⟨cv, by simp [hcv_notU]⟩
    rw [Finset.disjoint_left]
    intro x hx hxU
    rcases Finset.mem_union.mp hx with hmust | hflex
    · rcases Finset.mem_image.mp hmust with ⟨i, _, rfl⟩
      apply hno_touch2 (.must v i) hxU
      refine ⟨Γ₁.connectedComponentMk y_cv, c₀, fun y hy => Or.inl ?_⟩
      cases hy1 : y.1 with
      | half u' w' h' =>
        rw [hy1] at hy; simp only [Γ, gadgetGraph, gadgetAdj] at hy; subst hy
        rw [ConnectedComponent.eq]
        apply Adj.reachable
        rw [hΓ₁_adj, hy1]
        rcases Finset.mem_union.mp hcv_mem with hm | hf
        · rcases Finset.mem_image.mp hm with ⟨i', _, rfl⟩; simp [Γ, gadgetGraph, gadgetAdj, y_cv]
        · rcases Finset.mem_image.mp hf with ⟨j', _, rfl⟩; simp [Γ, gadgetGraph, gadgetAdj, y_cv]
      | must _ _ => rw [hy1] at hy; simp [Γ, gadgetGraph, gadgetAdj] at hy
      | flex _ _ => rw [hy1] at hy; simp [Γ, gadgetGraph, gadgetAdj] at hy
      | parity _ => rw [hy1] at hy; simp [Γ, gadgetGraph, gadgetAdj] at hy
    · rcases Finset.mem_image.mp hflex with ⟨j, _, rfl⟩
      apply hno_touch2 (.flex v j) hxU
      refine ⟨Γ₁.connectedComponentMk y_cv, cFlex, fun y hy => ?_⟩
      cases hy1 : y.1 with
      | half u' w' h' =>
        left
        rw [hy1] at hy; simp only [Γ, gadgetGraph, gadgetAdj] at hy; subst hy
        rw [ConnectedComponent.eq]
        apply Adj.reachable
        rw [hΓ₁_adj, hy1]
        rcases Finset.mem_union.mp hcv_mem with hm | hf
        · rcases Finset.mem_image.mp hm with ⟨i', _, rfl⟩; simp [Γ, gadgetGraph, gadgetAdj, y_cv]
        · rcases Finset.mem_image.mp hf with ⟨j', _, rfl⟩; simp [Γ, gadgetGraph, gadgetAdj, y_cv]
      | must _ _ => rw [hy1] at hy; simp [Γ, gadgetGraph, gadgetAdj] at hy
      | flex _ _ => right; exact hcFlex y (by simp [flexAllFinset, hy1])
      | parity _ => right; exact hcFlex y (by simp [flexAllFinset, hy1])
  have hU_eq : U = S.biUnion (coreFinset G α β) ∪ T.biUnion (halfFinset G α β) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_biUnion]
    constructor
    · intro hxU
      cases hx_eq : x with
      | half u w h =>
        rw [hx_eq] at hxU
        have hx_half : GadgetVert.half (G := G) (α := α) (β := β) u w h ∈ halfFinset G α β u :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        by_cases huS : u ∈ S
        · exact absurd hxU (Finset.disjoint_left.mp (hS_half u huS) hx_half)
        · by_cases huT : u ∈ T
          · exact Or.inr ⟨u, huT, hx_half⟩
          · have huY : u ∈ Y := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [huS, huT]⟩
            exact absurd hxU (Finset.disjoint_left.mp (hY_half u huY) hx_half)
      | must v i =>
        rw [hx_eq] at hxU
        have hx_core : GadgetVert.must (G := G) (α := α) (β := β) v i ∈ coreFinset G α β v :=
          Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
        by_cases hvS : v ∈ S
        · exact Or.inl ⟨v, hvS, hx_core⟩
        · by_cases hvT : v ∈ T
          · exact absurd hxU (Finset.disjoint_left.mp (hT_core v hvT) hx_core)
          · have hvY : v ∈ Y := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hvS, hvT]⟩
            exact absurd hxU (Finset.disjoint_left.mp (hY_core v hvY) hx_core)
      | flex v j =>
        rw [hx_eq] at hxU
        have hx_core : GadgetVert.flex (G := G) (α := α) (β := β) v j ∈ coreFinset G α β v :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
        by_cases hvS : v ∈ S
        · exact Or.inl ⟨v, hvS, hx_core⟩
        · by_cases hvT : v ∈ T
          · exact absurd hxU (Finset.disjoint_left.mp (hT_core v hvT) hx_core)
          · have hvY : v ∈ Y := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hvS, hvT]⟩
            exact absurd hxU (Finset.disjoint_left.mp (hY_core v hvY) hx_core)
      | parity h =>
        rw [hx_eq] at hxU; exact absurd hxU (hparity_notU h)
    · rintro (⟨v, hvS, hx⟩ | ⟨v, hvT, hx⟩)
      · exact (Finset.mem_filter.mp hvS).2 hx
      · exact (Finset.mem_filter.mp hvT).2 hx
  have hU_card : U.card = α * S.card + ∑ v ∈ T, G.degree v := by
    have hdisj_ST_biU : Disjoint (S.biUnion (coreFinset G α β)) (T.biUnion (halfFinset G α β)) := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      rcases Finset.mem_biUnion.mp h1 with ⟨v₁, _, hx1⟩
      rcases Finset.mem_biUnion.mp h2 with ⟨v₂, _, hx2⟩
      rcases Finset.mem_union.mp hx1 with hm | hf
      · rcases Finset.mem_image.mp hm with ⟨i, _, rfl⟩; simp [halfFinset] at hx2
      · rcases Finset.mem_image.mp hf with ⟨j, _, rfl⟩; simp [halfFinset] at hx2
    have hdisj_core : Set.PairwiseDisjoint (S : Set (Fin N)) (coreFinset G α β) := by
      intro v₁ _ v₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro x h1 h2
      rcases Finset.mem_union.mp h1 with hm1 | hf1 <;> rcases Finset.mem_union.mp h2 with hm2 | hf2
      · rcases Finset.mem_image.mp hm1 with ⟨i₁, _, rfl⟩
        rcases Finset.mem_image.mp hm2 with ⟨i₂, _, h⟩; injection h with hv; exact hne hv.symm
      · rcases Finset.mem_image.mp hm1 with ⟨i₁, _, rfl⟩
        rcases Finset.mem_image.mp hf2 with ⟨j₂, _, h⟩; cases h
      · rcases Finset.mem_image.mp hf1 with ⟨j₁, _, rfl⟩
        rcases Finset.mem_image.mp hm2 with ⟨i₂, _, h⟩; cases h
      · rcases Finset.mem_image.mp hf1 with ⟨j₁, _, rfl⟩
        rcases Finset.mem_image.mp hf2 with ⟨j₂, _, h⟩; injection h with hv; exact hne hv.symm
    have hdisj_half : Set.PairwiseDisjoint (T : Set (Fin N)) (halfFinset G α β) := by
      intro v₁ _ v₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro x h1 h2
      cases x with
      | half u w h =>
        have e1 : u = v₁ := (Finset.mem_filter.mp h1).2
        have e2 : u = v₂ := (Finset.mem_filter.mp h2).2
        exact hne (e1.symm.trans e2)
      | must _ _ => simp [halfFinset] at h1
      | flex _ _ => simp [halfFinset] at h1
      | parity _ => simp [halfFinset] at h1
    rw [hU_eq, Finset.card_union_of_disjoint hdisj_ST_biU,
      Finset.card_biUnion hdisj_core, Finset.card_biUnion hdisj_half]
    congr 1
    · calc ∑ v ∈ S, (coreFinset G α β v).card = ∑ _v ∈ S, α :=
            Finset.sum_congr rfl (fun v _ => card_coreFinset G α β hdeg v)
        _ = α * S.card := by simp [mul_comm]
    · exact Finset.sum_congr rfl (fun v _ => card_halfFinset G α β v)
  let OddAll : Finset Γ₁.ConnectedComponent := Γ₁.oddComponents.toFinset
  have hOddAll_card : oddCompCount Γ U = OddAll.card := by
    unfold oddCompCount; rw [Set.ncard_eq_toFinset_card']
  let OddFlex : Finset Γ₁.ConnectedComponent := OddAll.filter (fun K => K = cFlex)
  let OddMustT : Finset Γ₁.ConnectedComponent :=
    OddAll.filter (fun K => ∃ v ∈ T, ∃ i : Fin (G.degree v - β),
      ∃ hv : GadgetVert.must (G := G) (α := α) (β := β) v i ∈ ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts,
        Γ₁.connectedComponentMk ⟨.must v i, hv⟩ = K)
  let OddHalfST : Finset Γ₁.ConnectedComponent :=
    OddAll.filter (fun K => ∃ u ∈ S, ∃ v ∈ T, ∃ h : G.Adj u v,
      ∃ hv : GadgetVert.half (G := G) (α := α) (β := β) u v h ∈ ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts,
        Γ₁.connectedComponentMk ⟨.half u v h, hv⟩ = K)
  let OddY : Finset Γ₁.ConnectedComponent := OddAll \ (OddFlex ∪ OddMustT ∪ OddHalfST)
  have hOddFlex_le : OddFlex.card ≤ 1 := by
    have hsub : OddFlex ⊆ {cFlex} := fun K hK => Finset.mem_singleton.mpr (Finset.mem_filter.mp hK).2
    exact le_trans (Finset.card_le_card hsub) (by simp)
  have hOddMustT_le : OddMustT.card ≤ ∑ v ∈ T, (G.degree v - β) := by
    let MustT : Finset W := T.biUnion (fun v => Finset.univ.image (GadgetVert.must (G := G) (α := α) (β := β) v))
    have hMustT_card : MustT.card = ∑ v ∈ T, (G.degree v - β) := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [Finset.card_image_of_injective _ (fun i₁ i₂ h => by injection h), Finset.card_univ, Fintype.card_fin]
      · intro v₁ _ v₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro x h1 h2
        rcases Finset.mem_image.mp h1 with ⟨i₁, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨i₂, _, h⟩; injection h with hv; exact hne hv.symm
    have hchoose : ∀ K : {c : Γ₁.ConnectedComponent // c ∈ OddMustT},
        ∃ x ∈ MustT, ∃ hx, Γ₁.connectedComponentMk ⟨x, hx⟩ = K.1 := by
      rintro ⟨K, hK⟩
      obtain ⟨v, hvT, i, hv, heq⟩ := (Finset.mem_filter.mp hK).2
      exact ⟨.must v i, Finset.mem_biUnion.mpr ⟨v, hvT, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩, hv, heq⟩
    choose fM hfM_mem hfM_v hfM_eq using hchoose
    have hfM_inj : Function.Injective fM := by
      intro K₁ K₂ heq
      apply Subtype.ext
      rw [← hfM_eq K₁, ← hfM_eq K₂]
      congr 1; exact Subtype.ext heq
    calc OddMustT.card = Fintype.card {c : Γ₁.ConnectedComponent // c ∈ OddMustT} := (Fintype.card_coe _).symm
      _ = (Finset.univ.image fM).card := by rw [Finset.card_image_of_injective _ hfM_inj, Finset.card_univ]
      _ ≤ MustT.card := Finset.card_le_card (fun x hx => by rcases Finset.mem_image.mp hx with ⟨K, _, rfl⟩; exact hfM_mem K)
      _ = ∑ v ∈ T, (G.degree v - β) := hMustT_card
  have hOddHalfST_le : OddHalfST.card ≤ (crossEdges G S T).card := by
    have hchoose : ∀ K : {c : Γ₁.ConnectedComponent // c ∈ OddHalfST},
        ∃ p ∈ crossEdges G S T, ∃ h : G.Adj p.1 p.2, ∃ hv, Γ₁.connectedComponentMk ⟨.half p.1 p.2 h, hv⟩ = K.1 := by
      rintro ⟨K, hK⟩
      obtain ⟨u, huS, v, hvT, h, hv, heq⟩ := (Finset.mem_filter.mp hK).2
      exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huS, hvT⟩, h⟩, h, hv, heq⟩
    choose fH hfH_mem hfH_adj hfH_v hfH_eq using hchoose
    have hfH_inj : Function.Injective fH := by
      intro K₁ K₂ heq
      apply Subtype.ext
      rw [← hfH_eq K₁, ← hfH_eq K₂]
      congr 1; apply Subtype.ext
      have h1 : (fH K₁).1 = (fH K₂).1 := congrArg Prod.fst heq
      have h2 : (fH K₁).2 = (fH K₂).2 := congrArg Prod.snd heq
      have : GadgetVert.half (G := G) (α := α) (β := β) (fH K₁).1 (fH K₁).2 (hfH_adj K₁) =
          .half (fH K₂).1 (fH K₂).2 (hfH_adj K₂) := by congr 1
      exact this
    calc OddHalfST.card = Fintype.card {c : Γ₁.ConnectedComponent // c ∈ OddHalfST} := (Fintype.card_coe _).symm
      _ = (Finset.univ.image fH).card := by rw [Finset.card_image_of_injective _ hfH_inj, Finset.card_univ]
      _ ≤ (crossEdges G S T).card := Finset.card_le_card (fun p hp => by
            rcases Finset.mem_image.mp hp with ⟨K, _, rfl⟩; exact hfH_mem K)
  let proj : Γ₁.ConnectedComponent → Finset (Fin N) := fun K =>
    Y.filter (fun w => ∃ x : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts,
      Γ₁.connectedComponentMk x = K ∧ belongsTo w x.1)
  have hY_verts_in : ∀ w ∈ Y, ∀ x : W, belongsTo w x →
      x ∈ ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts := by
    intro w hwY x hbel
    simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
      Finset.mem_coe, true_and]
    cases x with
    | half u v h =>
      have hu : u = w := hbel; subst w
      exact Finset.disjoint_left.mp (hY_half u hwY) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    | must u i =>
      have hu : u = w := hbel; subst w
      exact Finset.disjoint_left.mp (hY_core u hwY)
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
    | flex u j =>
      have hu : u = w := hbel; subst w
      exact Finset.disjoint_left.mp (hY_core u hwY)
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))
    | parity _ => exact False.elim hbel
  have hproj_deg : ∀ K ∈ OddY, ∀ w ∈ proj K, G.degree w = α + β := by
    intro K hKY w hw
    have hK_all : K ∈ OddAll := (Finset.mem_sdiff.mp hKY).1
    have hK_notFlex : K ≠ cFlex := fun h =>
      (Finset.mem_sdiff.mp hKY).2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hK_all, h⟩)))
    have hwY : w ∈ Y := (Finset.mem_filter.mp hw).1
    obtain ⟨x, hxK, hxbel⟩ := (Finset.mem_filter.mp hw).2
    by_contra hneD
    have hltD : G.degree w < α + β := lt_of_le_of_ne (hdeg w) hneD
    have hflex_pos : 0 < α - (G.degree w - β) := by omega
    let jf : Fin (α - (G.degree w - β)) := ⟨0, hflex_pos⟩
    let xf : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts :=
      ⟨.flex w jf, hY_verts_in w hwY (.flex w jf) rfl⟩
    have hxf_flex : Γ₁.connectedComponentMk xf = cFlex := hcFlex xf (by simp [flexAllFinset, xf])
    apply hK_notFlex
    rw [← hxK, ← hxf_flex]
    cases hx1 : x.1 with
    | flex u j =>
      have h1 : Γ₁.connectedComponentMk x = cFlex := hcFlex x (by simp [flexAllFinset, hx1])
      rw [h1, hxf_flex]
    | half u v h =>
      rw [hx1] at hxbel; have hu : u = w := hxbel
      rw [ConnectedComponent.eq]
      exact Adj.reachable ((hΓ₁_adj x xf).mpr (by rw [hx1]; simp [Γ, gadgetGraph, gadgetAdj, xf, hu]))
    | must u i =>
      rw [hx1] at hxbel; have hu : u = w := hxbel
      have hdeg_pos : 0 < G.degree w := by have := i.isLt; have hdegu : G.degree u = G.degree w := congrArg (fun v => G.degree v) hu; omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (G.card_neighborFinset_eq_degree w ▸ hdeg_pos)
      have hadj : G.Adj w v := (mem_neighborFinset G w v).mp hv
      let xh : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts :=
        ⟨.half w v hadj, hY_verts_in w hwY (.half w v hadj) rfl⟩
      rw [ConnectedComponent.eq]
      have h1 : Γ₁.Adj x xh := (hΓ₁_adj x xh).mpr (by rw [hx1]; simp [Γ, gadgetGraph, gadgetAdj, xh, hu])
      have h2 : Γ₁.Adj xh xf := (hΓ₁_adj xh xf).mpr (by simp [Γ, gadgetGraph, gadgetAdj, xh, xf])
      exact h1.reachable.trans h2.reachable
    | parity _ => rw [hx1] at hxbel; exact False.elim hxbel
  have hY_degD_connected : ∀ w ∈ Y, G.degree w = α + β →
      ∀ x₁ x₂ : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts,
        belongsTo w x₁.1 → belongsTo w x₂.1 →
        Γ₁.connectedComponentMk x₁ = Γ₁.connectedComponentMk x₂ := by
    intro w hwY hdegw x₁ x₂ h1 h2
    have hm_pos : 0 < G.degree w - β := by omega
    let im : Fin (G.degree w - β) := ⟨0, hm_pos⟩
    let xm : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts :=
      ⟨.must w im, hY_verts_in w hwY (.must w im) rfl⟩
    have hto_m : ∀ x : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts,
        belongsTo w x.1 → Γ₁.connectedComponentMk x = Γ₁.connectedComponentMk xm := by
      intro x hxbel
      cases hx1 : x.1 with
      | half u v h =>
        rw [hx1] at hxbel; have hu : u = w := hxbel
        rw [ConnectedComponent.eq]
        exact Adj.reachable ((hΓ₁_adj x xm).mpr (by rw [hx1]; simp [Γ, gadgetGraph, gadgetAdj, xm, hu]))
      | must u i =>
        rw [hx1] at hxbel; have hu : u = w := hxbel
        have hdeg_pos : 0 < G.degree w := by omega
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (G.card_neighborFinset_eq_degree w ▸ hdeg_pos)
        have hadj : G.Adj w v := (mem_neighborFinset G w v).mp hv
        let xh : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts :=
          ⟨.half w v hadj, hY_verts_in w hwY (.half w v hadj) rfl⟩
        rw [ConnectedComponent.eq]
        exact ((hΓ₁_adj x xh).mpr (by rw [hx1]; simp [Γ, gadgetGraph, gadgetAdj, xh, hu])).reachable.trans
          ((hΓ₁_adj xh xm).mpr (by simp [Γ, gadgetGraph, gadgetAdj, xh, xm])).reachable
      | flex u j =>
        rw [hx1] at hxbel; have hu : u = w := hxbel
        have := j.isLt; have hdegu : G.degree u = G.degree w := congrArg (fun v => G.degree v) hu; omega
      | parity _ => rw [hx1] at hxbel; exact False.elim hxbel
    exact (hto_m x₁ h1).trans (hto_m x₂ h2).symm
  have halfSS_not_odd {u v : Fin N} (hu : u ∈ S) (hv : v ∈ S) (edge : G.Adj u v)
      {x : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts} (hx : x.val = .half u v edge) :
      Γ₁.connectedComponentMk x ∉ OddAll := by
    have neighbor {i j : Fin N} (hi : i ∈ S) (ij : G.Adj i j)
        {a b : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts}
        (ha : a.val = .half i j ij) (adj : Γ₁.Adj a b) : b.val = .half j i ij.symm := by
      have hab := (hΓ₁_adj a b).mp adj
      rw [ha] at hab
      have outside : b.val ∉ U := b.property.2
      cases hb : b.val with
      | half p q pq =>
        rw [hb] at hab
        obtain ⟨rfl, rfl⟩ := hab
        rfl
      | must p k =>
        rw [hb] at hab outside
        change i = p at hab
        subst p
        exact (outside ((Finset.mem_filter.mp hi).2
          (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)))).elim
      | flex p k =>
        rw [hb] at hab outside
        change i = p at hab
        subst p
        exact (outside ((Finset.mem_filter.mp hi).2
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)))).elim
      | parity h => rw [hb] at hab; exact hab.elim
    have outside : GadgetVert.half (G := G) (α := α) (β := β) v u edge.symm ∉ U :=
      Finset.disjoint_left.mp (hS_half v hv) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    let y : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts := ⟨.half v u edge.symm, by simp [outside]⟩
    have adj : Γ₁.Adj x y := (hΓ₁_adj x y).mpr (by rw [hx]; exact ⟨rfl, rfl⟩)
    have supp : (Γ₁.connectedComponentMk x).supp = {x, y} := by
      ext z
      constructor
      · intro hz
        apply mem_of_reachable_of_adj_closed (S := {x, y}) _ (Set.mem_insert _ _)
          (ConnectedComponent.eq.mp hz).symm
        rintro a b (rfl | h) step
        · exact Or.inr (Subtype.ext (neighbor hu edge hx step))
        · obtain rfl : a = y := h
          exact Or.inl (Subtype.ext ((neighbor hv edge.symm rfl step).trans hx.symm))
      · rintro (rfl | eq)
        · rfl
        · obtain rfl : z = y := eq
          exact ConnectedComponent.eq.mpr adj.reachable.symm
    intro odd
    have ho : Odd (Γ₁.connectedComponentMk x).supp.ncard :=
      (Set.mem_toFinset.mp odd : Γ₁.connectedComponentMk x ∈ Γ₁.oddComponents)
    rw [supp, Set.ncard_pair adj.ne] at ho
    exact (by decide : ¬ Odd 2) ho
  have hproj_ne : ∀ K ∈ OddY, (proj K).Nonempty := by
    intro K hKY
    have hK_all : K ∈ OddAll := (Finset.mem_sdiff.mp hKY).1
    have hK_notFlex : K ≠ cFlex := fun h =>
      (Finset.mem_sdiff.mp hKY).2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hK_all, h⟩)))
    have hK_notMustT : K ∉ OddMustT := fun h =>
      (Finset.mem_sdiff.mp hKY).2 (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hK_notHalfST : K ∉ OddHalfST := fun h =>
      (Finset.mem_sdiff.mp hKY).2 (Finset.mem_union_right _ h)
    obtain ⟨x, rfl⟩ := K.exists_rep
    have hx_notU : x.1 ∉ U := by
      have := x.2; simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff,
        Set.mem_univ, Finset.mem_coe, true_and] at this; exact this
    cases hx1 : x.1 with
    | parity h =>
      exact absurd (hcFlex x (by simp [flexAllFinset, hx1])) hK_notFlex
    | flex v j =>
      exact absurd (hcFlex x (by simp [flexAllFinset, hx1])) hK_notFlex
    | must v i =>
      by_cases hvS : v ∈ S
      · exfalso
        have hmem : x.1 ∈ coreFinset G α β v := by
          rw [hx1]; exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
        exact hx_notU ((Finset.mem_filter.mp hvS).2 hmem)
      · by_cases hvT : v ∈ T
        · exfalso
          apply hK_notMustT
          refine Finset.mem_filter.mpr ⟨hK_all, v, hvT, i, by rw [← hx1]; exact x.2, ?_⟩
          congr 1; exact Subtype.ext hx1.symm
        · have hvY : v ∈ Y := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hvS, hvT]⟩
          exact ⟨v, Finset.mem_filter.mpr ⟨hvY, x, rfl, by rw [hx1]; rfl⟩⟩
    | half u v h =>
      by_cases huY : u ∈ Y
      · exact ⟨u, Finset.mem_filter.mpr ⟨huY, x, rfl, by rw [hx1]; rfl⟩⟩
      · by_cases huT : u ∈ T
        · exfalso
          have hmem : x.1 ∈ halfFinset G α β u := by
            rw [hx1]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          exact hx_notU ((Finset.mem_filter.mp huT).2 hmem)
        · have huS : u ∈ S := by
            by_contra hnotS
            exact huY (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hnotS, huT]⟩)
          by_cases hvT : v ∈ T
          · exfalso
            apply hK_notHalfST
            refine Finset.mem_filter.mpr ⟨hK_all, u, huS, v, hvT, h, by rw [← hx1]; exact x.2, ?_⟩
            congr 1; exact Subtype.ext hx1.symm
          · by_cases hvY : v ∈ Y
            · let y : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts :=
                ⟨.half v u h.symm, hY_verts_in v hvY (.half v u h.symm) rfl⟩
              have hxy : Γ₁.Adj x y := (hΓ₁_adj x y).mpr (by rw [hx1]; simp [Γ, gadgetGraph, gadgetAdj, y])
              exact ⟨v, Finset.mem_filter.mpr ⟨hvY, y, ConnectedComponent.eq.mpr hxy.reachable.symm, rfl⟩⟩
            · exfalso
              have hvS : v ∈ S := by
                by_contra hnotS
                exact hvY (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hnotS, hvT]⟩)
              exact halfSS_not_odd huS hvS h hx1 hK_all
  have hproj_comp : ∀ K ∈ OddY, ∀ u ∈ proj K, ∀ w ∈ Y, G.Adj u w → w ∈ proj K := by
    intro K hKY u hu w hwY hadj
    have huY : u ∈ Y := (Finset.mem_filter.mp hu).1
    have hdegu : G.degree u = α + β := hproj_deg K hKY u hu
    obtain ⟨x, hxK, hxbel⟩ := (Finset.mem_filter.mp hu).2
    let xh : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts :=
      ⟨.half u w hadj, hY_verts_in u huY (.half u w hadj) rfl⟩
    let yh : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts :=
      ⟨.half w u hadj.symm, hY_verts_in w hwY (.half w u hadj.symm) rfl⟩
    have h1 : Γ₁.connectedComponentMk xh = K := (hY_degD_connected u huY hdegu xh x rfl hxbel).trans hxK
    have h2 : Γ₁.connectedComponentMk yh = Γ₁.connectedComponentMk xh :=
      ConnectedComponent.eq.mpr ((hΓ₁_adj xh yh).mpr (by simp [Γ, gadgetGraph, gadgetAdj, xh, yh])).reachable.symm
    exact Finset.mem_filter.mpr ⟨hwY, yh, h2.trans h1, rfl⟩
  have hproj_disj : ∀ K₁ ∈ OddY, ∀ K₂ ∈ OddY, K₁ ≠ K₂ → Disjoint (proj K₁) (proj K₂) := by
    intro K₁ hK₁ K₂ hK₂ hne
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have hwY : w ∈ Y := (Finset.mem_filter.mp hw1).1
    have hdegw : G.degree w = α + β := hproj_deg K₁ hK₁ w hw1
    obtain ⟨x₁, hx₁K, hx₁bel⟩ := (Finset.mem_filter.mp hw1).2
    obtain ⟨x₂, hx₂K, hx₂bel⟩ := (Finset.mem_filter.mp hw2).2
    exact hne (hx₁K.symm.trans ((hY_degD_connected w hwY hdegw x₁ x₂ hx₁bel hx₂bel).trans hx₂K))
  let Cs : Finset (Finset (Fin N)) := OddY.image proj
  have hproj_inj : Set.InjOn proj (OddY : Set Γ₁.ConnectedComponent) := by
    intro K₁ hK₁ K₂ hK₂ heq
    by_contra hne
    have hdisj := hproj_disj K₁ hK₁ K₂ hK₂ hne
    obtain ⟨w, hw⟩ := hproj_ne K₁ hK₁
    exact Finset.disjoint_left.mp hdisj hw (heq ▸ hw)
  have hCs_card : Cs.card = OddY.card := Finset.card_image_of_injOn hproj_inj
  have hOddAll_le : OddAll.card ≤ OddFlex.card + OddMustT.card + OddHalfST.card + OddY.card := by
    have hsub : OddAll ⊆ (OddFlex ∪ OddMustT ∪ OddHalfST) ∪ OddY := by
      intro K hK
      by_cases h : K ∈ OddFlex ∪ OddMustT ∪ OddHalfST
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hK, h⟩)
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (OddFlex ∪ OddMustT ∪ OddHalfST) OddY
    have h3 := Finset.card_union_le (OddFlex ∪ OddMustT) OddHalfST
    have h4 := Finset.card_union_le OddFlex OddMustT
    omega
  have hmin_sum : ∑ v ∈ T, (min (G.degree v) β : ℤ) + ∑ v ∈ T, ((G.degree v - β : ℕ) : ℤ) =
      ∑ v ∈ T, (G.degree v : ℤ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun v _ => by omega)
  have hdef_ub : ∀ A : Finset (GadgetVert G α β),
      ((oddCompCount (gadgetGraph G α β) A : ℤ) - (A.card : ℤ)) + lovaszA G α β S T ≤
        (Cs.card : ℤ) + 1 := by
    intro A
    have hA_le : (oddCompCount (gadgetGraph G α β) A : ℤ) - (A.card : ℤ) ≤
        (OddAll.card : ℤ) - ((α * S.card + ∑ v ∈ T, G.degree v : ℕ) : ℤ) := by
      rw [← hU_card, ← hOddAll_card]; exact hU_ge A
    have hA_le' : (oddCompCount (gadgetGraph G α β) A : ℤ) - (A.card : ℤ) ≤
        (OddAll.card : ℤ) - ((α : ℤ) * (S.card : ℤ) + ∑ v ∈ T, (G.degree v : ℤ)) := by
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_sum] using hA_le
    have h2 : (OddAll.card : ℤ) ≤ 1 + ((∑ v ∈ T, (G.degree v - β) : ℕ) : ℤ) +
        ((crossEdges G S T).card : ℤ) + (Cs.card : ℤ) := by
      have : OddAll.card ≤ 1 + ∑ v ∈ T, (G.degree v - β) + (crossEdges G S T).card + Cs.card := by omega
      exact_mod_cast this
    have h2' : (OddAll.card : ℤ) ≤ 1 + ∑ v ∈ T, ((G.degree v - β : ℕ) : ℤ) +
        ((crossEdges G S T).card : ℤ) + (Cs.card : ℤ) := by
      simpa [Nat.cast_sum] using h2
    unfold lovaszA; linarith
  have hviol : lovaszA G α β S T < (Cs.card : ℤ) := by
    unfold lovaszA
    have h1 : ((α * S.card + ∑ v ∈ T, G.degree v : ℕ) : ℤ) + 2 ≤ (OddAll.card : ℤ) := by
      rw [← hU_card, ← hOddAll_card]; exact hdef_ge2
    have h2 : (OddAll.card : ℤ) ≤ 1 + ((∑ v ∈ T, (G.degree v - β) : ℕ) : ℤ) +
        ((crossEdges G S T).card : ℤ) + (Cs.card : ℤ) := by
      have : OddAll.card ≤ 1 + ∑ v ∈ T, (G.degree v - β) + (crossEdges G S T).card + Cs.card := by omega
      exact_mod_cast this
    have h1' : (α : ℤ) * (S.card : ℤ) + ∑ v ∈ T, (G.degree v : ℤ) + 2 ≤ (OddAll.card : ℤ) := by
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_sum] using h1
    have h2' : (OddAll.card : ℤ) ≤ 1 + ∑ v ∈ T, ((G.degree v - β : ℕ) : ℤ) +
        ((crossEdges G S T).card : ℤ) + (Cs.card : ℤ) := by
      simpa [Nat.cast_sum] using h2
    linarith
  have hproj_parity : ∀ K ∈ OddY, Odd (β * (proj K).card + (crossEdges G (proj K) S).card) := by
    intro K hKY
    have hK_all : K ∈ OddAll := (Finset.mem_sdiff.mp hKY).1
    have hK_notFlex : K ≠ cFlex := fun h =>
      (Finset.mem_sdiff.mp hKY).2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hK_all, h⟩)))
    have hK_notMustT : K ∉ OddMustT := fun h =>
      (Finset.mem_sdiff.mp hKY).2 (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hK_notHalfST : K ∉ OddHalfST := fun h =>
      (Finset.mem_sdiff.mp hKY).2 (Finset.mem_union_right _ h)
    have hK_odd : Odd K.supp.ncard := by
      have hm : K ∈ Γ₁.oddComponents := Set.mem_toFinset.mp hK_all
      simpa [SimpleGraph.oddComponents] using hm
    let KW : Finset W := K.supp.toFinset.image Subtype.val
    have hKW_odd : Odd KW.card := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective, ← Set.ncard_eq_toFinset_card']
      exact hK_odd
    let C := proj K
    let M_set : Finset W := C.biUnion (fun w => Finset.univ.image (GadgetVert.must (G := G) (α := α) (β := β) w))
    let H_Y : Finset W := C.biUnion (halfFinset G α β)
    let H_S : Finset W := (crossEdges G S C).attach.image
      (fun p => GadgetVert.half (G := G) (α := α) (β := β) p.1.1 p.1.2 (by have hp := p.2; simp only [crossEdges, Finset.mem_filter] at hp; exact hp.2))
    have hKW_eq : KW = (M_set ∪ H_Y) ∪ H_S := by
      ext x
      simp only [KW, Finset.mem_image, Set.mem_toFinset, ConnectedComponent.mem_supp_iff,
        Finset.mem_union, M_set, H_Y, H_S, Finset.mem_biUnion, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨x', hx'K, rfl⟩
        have hx'_notU : x'.1 ∉ U := by
          have := x'.2; simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
            Finset.mem_coe, true_and] at this; exact this
        cases hx1 : x'.1 with
        | parity h =>
          exact absurd (hx'K.symm.trans (hcFlex x' (by simp [flexAllFinset, hx1]))) hK_notFlex
        | flex v j =>
          exact absurd (hx'K.symm.trans (hcFlex x' (by simp [flexAllFinset, hx1]))) hK_notFlex
        | must v i =>
          have hvnotS : v ∉ S := fun hvS => hx'_notU ((Finset.mem_filter.mp hvS).2
            (by rw [hx1]; exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))
          have hvnotT : v ∉ T := fun hvT => hK_notMustT (Finset.mem_filter.mpr
            ⟨hK_all, v, hvT, i, by rw [← hx1]; exact x'.2, by rw [← hx'K]; congr 1; exact Subtype.ext hx1.symm⟩)
          have hvY : v ∈ Y := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hvnotS, hvnotT]⟩
          have hvC : v ∈ C := Finset.mem_filter.mpr ⟨hvY, x', hx'K, by rw [hx1]; rfl⟩
          exact Or.inl (Or.inl ⟨v, hvC, i, Finset.mem_univ _, rfl⟩)
        | half u v h =>
          have hunotT : u ∉ T := fun huT => hx'_notU ((Finset.mem_filter.mp huT).2
            (by rw [hx1]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))
          by_cases huY : u ∈ Y
          · have huC : u ∈ C := Finset.mem_filter.mpr ⟨huY, x', hx'K, by rw [hx1]; rfl⟩
            exact Or.inl (Or.inr ⟨u, huC, by simp [halfFinset]⟩)
          · have huS : u ∈ S := by
              by_contra hnotS; exact huY (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hnotS, hunotT]⟩)
            have hvnotT : v ∉ T := fun hvT => hK_notHalfST (Finset.mem_filter.mpr
              ⟨hK_all, u, huS, v, hvT, h, by rw [← hx1]; exact x'.2, by rw [← hx'K]; congr 1; exact Subtype.ext hx1.symm⟩)
            have hvY : v ∈ Y := by
              by_contra hvnotY
              have hvS : v ∈ S := by
                by_contra hnotS; exact hvnotY (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hnotS, hvnotT]⟩)
              apply halfSS_not_odd huS hvS h hx1
              rwa [hx'K]
            let y' : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts :=
              ⟨.half v u h.symm, hY_verts_in v hvY (.half v u h.symm) rfl⟩
            have hxy : Γ₁.Adj x' y' := (hΓ₁_adj x' y').mpr (by rw [hx1]; simp [Γ, gadgetGraph, gadgetAdj, y'])
            have hvC : v ∈ C := Finset.mem_filter.mpr ⟨hvY, y', (ConnectedComponent.eq.mpr hxy.reachable.symm).trans hx'K, rfl⟩
            exact Or.inr ⟨⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huS, hvC⟩, h⟩⟩, rfl⟩
      · rintro ((⟨w, hwC, i, _, rfl⟩ | ⟨w, hwC, hwH⟩) | ⟨⟨⟨u, w⟩, huw⟩, rfl⟩)
        · have hwY : w ∈ Y := (Finset.mem_filter.mp hwC).1
          obtain ⟨z, hzK, hzbel⟩ := (Finset.mem_filter.mp hwC).2
          have hx_in := hY_verts_in w hwY (.must w i) rfl
          exact ⟨⟨.must w i, hx_in⟩, (hY_degD_connected w hwY (hproj_deg K hKY w hwC) ⟨.must w i, hx_in⟩ z rfl hzbel).trans hzK, rfl⟩
        · have hwY : w ∈ Y := (Finset.mem_filter.mp hwC).1
          obtain ⟨z, hzK, hzbel⟩ := (Finset.mem_filter.mp hwC).2
          cases hx1 : x with
          | half u v h =>
            rw [hx1] at hwH; have hu : u = w := (Finset.mem_filter.mp hwH).2; subst hu
            have hx_in := hY_verts_in u hwY (.half u v h) rfl
            exact ⟨⟨.half u v h, hx_in⟩, (hY_degD_connected u hwY (hproj_deg K hKY u hwC) ⟨.half u v h, hx_in⟩ z rfl hzbel).trans hzK, rfl⟩
          | must _ _ => simp [halfFinset, hx1] at hwH
          | flex _ _ => simp [halfFinset, hx1] at hwH
          | parity _ => simp [halfFinset, hx1] at hwH
        · have huS : u ∈ S := (Finset.mem_product.mp (Finset.mem_filter.mp huw).1).1
          have hwC : w ∈ C := (Finset.mem_product.mp (Finset.mem_filter.mp huw).1).2
          have hadj : G.Adj u w := (Finset.mem_filter.mp huw).2
          have hwY : w ∈ Y := (Finset.mem_filter.mp hwC).1
          obtain ⟨z, hzK, hzbel⟩ := (Finset.mem_filter.mp hwC).2
          have hx_notU : GadgetVert.half (G := G) (α := α) (β := β) u w hadj ∉ U :=
            Finset.disjoint_left.mp (hS_half u huS) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
          let xh : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts := ⟨.half u w hadj, by simp [hx_notU]⟩
          let yh : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts :=
            ⟨.half w u hadj.symm, hY_verts_in w hwY (.half w u hadj.symm) rfl⟩
          have hxy : Γ₁.Adj xh yh := (hΓ₁_adj xh yh).mpr (by simp [Γ, gadgetGraph, gadgetAdj, xh, yh])
          have hyK : Γ₁.connectedComponentMk yh = K :=
            (hY_degD_connected w hwY (hproj_deg K hKY w hwC) yh z rfl hzbel).trans hzK
          exact ⟨xh, (ConnectedComponent.eq.mpr hxy.reachable).trans hyK, rfl⟩
    have hdisj_MH : Disjoint M_set H_Y := by
      rw [Finset.disjoint_left]; intro x h1 h2
      rcases Finset.mem_biUnion.mp h1 with ⟨w₁, _, hm⟩
      rcases Finset.mem_image.mp hm with ⟨i, _, rfl⟩
      rcases Finset.mem_biUnion.mp h2 with ⟨w₂, _, hh⟩
      simp [halfFinset] at hh
    have hdisj_MHS : Disjoint (M_set ∪ H_Y) H_S := by
      rw [Finset.disjoint_left]; intro x h1 h2
      rcases Finset.mem_image.mp h2 with ⟨⟨⟨u, w⟩, huw⟩, _, rfl⟩
      have huS : u ∈ S := (Finset.mem_product.mp (Finset.mem_filter.mp huw).1).1
      rcases Finset.mem_union.mp h1 with hM | hH
      · rcases Finset.mem_biUnion.mp hM with ⟨w₁, _, hm⟩
        rcases Finset.mem_image.mp hm with ⟨i, _, heq⟩; cases heq
      · rcases Finset.mem_biUnion.mp hH with ⟨w₂, hw₂C, hh⟩
        have hu_eq : u = w₂ := (Finset.mem_filter.mp hh).2
        have hw₂Y : w₂ ∈ Y := (Finset.mem_filter.mp hw₂C).1
        exact (Finset.mem_sdiff.mp hw₂Y).2 (Finset.mem_union_left _ (hu_eq ▸ huS))
    have hM_card : M_set.card = α * C.card := by
      rw [Finset.card_biUnion]
      · calc ∑ w ∈ C, (Finset.univ.image (GadgetVert.must (G := G) (α := α) (β := β) w)).card
            = ∑ w ∈ C, (G.degree w - β) := Finset.sum_congr rfl (fun w _ => by
                rw [Finset.card_image_of_injective _ (fun i₁ i₂ h => by injection h), Finset.card_univ, Fintype.card_fin])
          _ = ∑ _w ∈ C, α := Finset.sum_congr rfl (fun w hw => by have := hproj_deg K hKY w hw; omega)
          _ = α * C.card := by simp [mul_comm]
      · intro w₁ _ w₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro x h1 h2
        rcases Finset.mem_image.mp h1 with ⟨i₁, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨i₂, _, h⟩; injection h with hw; exact hne hw.symm
    have hHY_card : H_Y.card = (α + β) * C.card := by
      rw [Finset.card_biUnion]
      · calc ∑ w ∈ C, (halfFinset G α β w).card = ∑ w ∈ C, G.degree w := Finset.sum_congr rfl (fun w _ => card_halfFinset G α β w)
          _ = ∑ _w ∈ C, (α + β) := Finset.sum_congr rfl (fun w hw => hproj_deg K hKY w hw)
          _ = (α + β) * C.card := by simp [mul_comm]
      · intro w₁ _ w₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro x h1 h2
        cases x with
        | half u v h => exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        | must _ _ => simp [halfFinset] at h1
        | flex _ _ => simp [halfFinset] at h1
        | parity _ => simp [halfFinset] at h1
    have hHS_card : H_S.card = (crossEdges G C S).card := by
      rw [Finset.card_image_of_injective, Finset.card_attach, crossEdges_symm]
      rintro ⟨⟨u₁, w₁⟩, h1⟩ ⟨⟨u₂, w₂⟩, h2⟩ heq
      injection heq with hu hw; exact Subtype.ext (Prod.ext hu hw)
    rw [hKW_eq, Finset.card_union_of_disjoint hdisj_MHS, Finset.card_union_of_disjoint hdisj_MH,
      hM_card, hHY_card, hHS_card] at hKW_odd
    rcases hKW_odd with ⟨r, hr⟩
    dsimp only [C] at hr
    rw [Nat.add_mul] at hr
    exact ⟨r - α * (proj K).card, by omega⟩
  refine ⟨S, T, Cs, hST, ?_, ?_, ?_, ?_, ?_, hviol, ?_, hdef_ub⟩
  · intro C hC
    rcases Finset.mem_image.mp hC with ⟨K, _, rfl⟩
    exact Finset.filter_subset _ Y
  · intro C hC
    rcases Finset.mem_image.mp hC with ⟨K, hK, rfl⟩
    exact hproj_ne K hK
  · intro C₁ hC₁ C₂ hC₂ hne
    rcases Finset.mem_image.mp hC₁ with ⟨K₁, hK₁, rfl⟩
    rcases Finset.mem_image.mp hC₂ with ⟨K₂, hK₂, rfl⟩
    exact hproj_disj K₁ hK₁ K₂ hK₂ (fun h => hne (by rw [h]))
  · intro C hC u hu w hwY hadj
    rcases Finset.mem_image.mp hC with ⟨K, hK, rfl⟩
    exact hproj_comp K hK u hu w hwY hadj
  · intro C hC v hv
    rcases Finset.mem_image.mp hC with ⟨K, hK, rfl⟩
    exact hproj_deg K hK v hv
  · intro C hC
    rcases Finset.mem_image.mp hC with ⟨K, hK, rfl⟩
    exact hproj_parity K hK
theorem lovasz_ab_factor_criterion_parity
    (N : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α β : ℕ) (hα : 1 ≤ α) (hβ : 1 ≤ β)
    (hdeg : ∀ v : Fin N, G.degree v ≤ α + β)
    (hno : ¬ HasABColoring G α β) :
    ∃ (S T : Finset (Fin N)) (Cs : Finset (Finset (Fin N))),
      Disjoint S T ∧
      (∀ C ∈ Cs, C ⊆ Finset.univ \ (S ∪ T)) ∧
      (∀ C ∈ Cs, C.Nonempty) ∧
      (Cs : Set (Finset (Fin N))).PairwiseDisjoint id ∧
      (∀ C ∈ Cs, ∀ u ∈ C, ∀ w ∈ Finset.univ \ (S ∪ T), G.Adj u w → w ∈ C) ∧
      (∀ C ∈ Cs, ∀ v ∈ C, G.degree v = α + β) ∧
      lovaszA G α β S T < (Cs.card : ℤ) ∧
      (∀ C ∈ Cs, Odd (β * C.card + (crossEdges G C S).card)) := by
  obtain ⟨S, T, Cs, h1, h2, h3, h4, h5, h6, h7, h8, _⟩ :=
    lovasz_ab_factor_criterion_deficiency N G α β hα hβ hdeg hno
  exact ⟨S, T, Cs, h1, h2, h3, h4, h5, h6, h7, h8⟩
theorem lovasz_ab_factor_criterion : LovaszABFactorCriterion := by
  intro N G _ α β hα hβ hdeg hno
  obtain ⟨S, T, Cs, h1, h2, h3, h4, h5, h6, h7, _⟩ :=
    lovasz_ab_factor_criterion_parity N G α β hα hβ hdeg hno
  exact ⟨S, T, Cs, h1, h2, h3, h4, h5, h6, h7⟩
end Erdos561
end Mod8
section Mod9
namespace Erdos561
open SimpleGraph Finset
theorem hasABColoring_of_deg_lt {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α β : ℕ) (hα : 1 ≤ α) (hβ : 1 ≤ β)
    (hdeg : ∀ v : Fin N, G.degree v < α + β) :
    HasABColoring G α β := by
  by_contra hno
  obtain ⟨S, T, Cs, hST, _, hCs_ne, _, _, hCs_deg, hviol⟩ :=
    lovasz_ab_factor_criterion N G α β hα hβ (fun v => le_of_lt (hdeg v)) hno
  have hCs_empty : Cs = ∅ := by
    by_contra hne
    obtain ⟨C, hC⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    obtain ⟨v, hv⟩ := hCs_ne C hC
    have h1 := hCs_deg C hC v hv
    have h2 := hdeg v
    omega
  have hA := lovaszA_ineq G α β (fun v => le_of_lt (hdeg v)) S T hST
  have h0 : (0 : ℤ) ≤ ((α + β : ℕ) : ℤ) * lovaszA G α β S T := by
    have hα0 : (0 : ℤ) ≤ (α : ℤ) * (crossEdges G S (Finset.univ \ (S ∪ T))).card := by positivity
    have hβ0 : (0 : ℤ) ≤ (β : ℤ) * (crossEdges G T (Finset.univ \ (S ∪ T))).card := by positivity
    linarith
  have hDpos : (0 : ℤ) < ((α + β : ℕ) : ℤ) := by omega
  have hAnonneg : (0 : ℤ) ≤ lovaszA G α β S T := by nlinarith
  rw [hCs_empty, Finset.card_empty] at hviol
  omega
open scoped Classical in
theorem hasABColoring_of_deg_lt_add {N : ℕ} {H : SimpleGraph (Fin N)} {α β : ℕ}
    (hdeg : ∀ v : Fin N, H.degree v < α + β) : HasABColoring H α β := by
  by_cases hα : α = 0
  · subst α
    exact hasABColoring_left_zero H β (fun v => by have := hdeg v; omega)
  by_cases hβ : β = 0
  · subst β
    exact hasABColoring_right_zero H α (fun v => by have := hdeg v; omega)
  exact hasABColoring_of_deg_lt H α β (by omega) (by omega) hdeg
def HasMatchingOfSize {N : ℕ} (G : SimpleGraph (Fin N)) (q : ℕ) : Prop :=
  ∃ M : SimpleGraph (Fin N), M ≤ G ∧
    (∀ [DecidableRel M.Adj] (v : Fin N), M.degree v ≤ 1) ∧
    M.edgeSet.ncard = q
lemma matching_twice_card_le {N : ℕ} (M : SimpleGraph (Fin N)) [DecidableRel M.Adj]
    (hM : ∀ v : Fin N, M.degree v ≤ 1) :
    2 * M.edgeSet.ncard ≤ N := by
  have hhand : ∑ v : Fin N, M.degree v = 2 * M.edgeSet.ncard := by
    rw [M.sum_degrees_eq_twice_card_edges, ← Set.ncard_coe_finset, M.coe_edgeFinset]
  have hle : ∑ v : Fin N, M.degree v ≤ ∑ _v : Fin N, 1 := Finset.sum_le_sum (fun v _ => hM v)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hle
  omega
lemma matching_card_le_cover_add_components {N : ℕ} (G M : SimpleGraph (Fin N)) [DecidableRel M.Adj]
    (hMG : M ≤ G) (hM : ∀ v, M.degree v ≤ 1) (A U : Finset (Fin N))
    (S : Finset ((⊤ : G.Subgraph).deleteVerts (A : Set _)).coe.ConnectedComponent)
    (covered : ∀ u v, M.Adj u v → u ∈ U ∨ v ∈ U ∨
      ∃ (hu : u ∉ A) (_hv : v ∉ A),
        ((⊤ : G.Subgraph).deleteVerts (A : Set _)).coe.connectedComponentMk ⟨u, ⟨trivial, hu⟩⟩ ∈ S) :
    M.edgeSet.ncard ≤ U.card + ∑ C ∈ S, C.supp.ncard / 2 := by
  classical
  let H := ((⊤ : G.Subgraph).deleteVerts (A : Set _)).coe
  let project (C : H.ConnectedComponent) : C.supp ↪ Fin N :=
    (Function.Embedding.subtype (· ∈ C.supp)).trans (Function.Embedding.subtype _)
  let inside (C : H.ConnectedComponent) := M.comap (project C)
  let edges (C : H.ConnectedComponent) := (inside C).edgeFinset.map (project C).sym2Map
  have cover : M.edgeFinset ⊆ U.biUnion (fun u => M.incidenceFinset u) ∪ S.biUnion edges := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have adj := mem_edgeFinset.mp he
      rcases covered u v adj with hu | hv | ⟨hu, hv, hC⟩
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨u, hu,
          (M.mem_incidenceFinset ..).mpr ⟨adj, Sym2.mem_mk_left ..⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨v, hv,
          (M.mem_incidenceFinset ..).mpr ⟨adj, Sym2.mem_mk_right ..⟩⟩)
      · let x : ((⊤ : G.Subgraph).deleteVerts (A : Set _)).verts := ⟨u, ⟨trivial, hu⟩⟩
        let y : ((⊤ : G.Subgraph).deleteVerts (A : Set _)).verts := ⟨v, ⟨trivial, hv⟩⟩
        let C := H.connectedComponentMk x
        have hy : y ∈ C.supp := C.mem_supp_of_adj_mem_supp (u := x) rfl ⟨x.2, y.2, hMG adj⟩
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, hC, Finset.mem_map.mpr
          ⟨s(⟨x, rfl⟩, ⟨y, hy⟩), mem_edgeFinset.mpr adj, rfl⟩⟩)
  have cover_count : (U.biUnion (fun u => M.incidenceFinset u)).card ≤ U.card := calc
    _ ≤ ∑ u ∈ U, (M.incidenceFinset u).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ U, 1 := Finset.sum_le_sum (fun u _ => (M.card_incidenceFinset_eq_degree u) ▸ hM u)
    _ = U.card := by simp
  have inside_count (C : H.ConnectedComponent) : (edges C).card ≤ C.supp.ncard / 2 := by
    have deg (x : C.supp) : (inside C).degree x ≤ 1 := by
      rw [← card_neighborFinset_eq_degree, Finset.card_le_one]
      intro a ha b hb
      apply (project C).injective
      apply Finset.card_le_one.mp ((M.card_neighborFinset_eq_degree (project C x)) ▸ hM _)
      · exact (mem_neighborFinset ..).mpr ((mem_neighborFinset (inside C) x a).mp ha)
      · exact (mem_neighborFinset ..).mpr ((mem_neighborFinset (inside C) x b).mp hb)
    have hand := (inside C).sum_degrees_eq_twice_card_edges
    have bound : ∑ x : C.supp, (inside C).degree x ≤ C.supp.ncard := calc
      _ ≤ ∑ _x : C.supp, 1 := Finset.sum_le_sum (fun x _ => deg x)
      _ = _ := by rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]; simp
    simp only [edges, Finset.card_map]
    omega
  rw [← M.coe_edgeFinset, Set.ncard_coe_finset]
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add cover_count (Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun C _ => inside_count C)))))
open Classical in
lemma twice_component_half_sum_add_odd {N : ℕ} (G : SimpleGraph (Fin N)) (U : Finset (Fin N)) :
    2 * (∑ C : ((⊤ : G.Subgraph).deleteVerts (U : Set _)).coe.ConnectedComponent, C.supp.ncard / 2)
      + oddCompCount G U = N - U.card := by
  classical
  let H := ((⊤ : G.Subgraph).deleteVerts (U : Set _)).coe
  have total : ∑ C : H.ConnectedComponent, C.supp.ncard = N - U.card := by
    have partition : (Finset.univ : Finset H.ConnectedComponent).biUnion (fun C => C.supp.toFinset) =
        Finset.univ := by ext v; simp [ConnectedComponent.mem_supp_iff]
    have count := congrArg Finset.card partition
    rw [Finset.card_biUnion (fun A _ B _ ne => Set.disjoint_toFinset.mpr
      (pairwise_disjoint_supp_connectedComponent H ne)), Finset.card_univ] at count
    simp only [← Set.ncard_eq_toFinset_card'] at count
    rw [count, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    change (Set.univ \ (U : Set (Fin N))).ncard = _
    rw [Set.ncard_sdiff (Set.subset_univ _) (Set.toFinite _), Set.ncard_univ, Nat.card_fin,
      Set.ncard_coe_finset]
  have odd_count : ∑ C : H.ConnectedComponent, (if Odd C.supp.ncard then 1 else 0) = oddCompCount G U := by
    unfold oddCompCount
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, Set.ncard_eq_toFinset_card']
    congr 1; ext C; simp [SimpleGraph.oddComponents]
  rw [← odd_count, Finset.mul_sum, ← Finset.sum_add_distrib, ← total]
  exact Finset.sum_congr rfl (fun C _ => by split_ifs <;> simp_all only [Nat.odd_iff] <;> omega)
lemma matching_card_add_oddCompCount_le {N : ℕ} (G M : SimpleGraph (Fin N)) [DecidableRel M.Adj]
    (hMG : M ≤ G) (hM : ∀ v : Fin N, M.degree v ≤ 1) (U : Finset (Fin N)) :
    2 * M.edgeSet.ncard + oddCompCount G U ≤ N + U.card := by
  classical
  have cover := matching_card_le_cover_add_components G M hMG hM U U Finset.univ (by
    intro u v _
    by_cases hu : u ∈ U
    · exact Or.inl hu
    by_cases hv : v ∈ U
    · exact Or.inr (Or.inl hv)
    exact Or.inr (Or.inr ⟨hu, hv, Finset.mem_univ _⟩))
  have paired := twice_component_half_sum_add_odd G U
  have size : U.card ≤ N := by simpa using Finset.card_le_univ U
  omega
lemma oddComponents_ncard_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (iso : G₁ ≃g G₂) :
    G₁.oddComponents.ncard = G₂.oddComponents.ncard := by
  classical
  have card (C : G₁.ConnectedComponent) : C.supp.ncard =
      (iso.connectedComponentEquiv C).supp.ncard := by
    simpa only [← Nat.card_coe_set_eq] using Nat.card_congr (ConnectedComponent.isoEquivSupp iso C)
  exact Set.ncard_congr (fun C _ => iso.connectedComponentEquiv C)
    (fun C h => (card C ▸ h : Odd (iso.connectedComponentEquiv C).supp.ncard))
    (fun _ _ _ _ h => iso.connectedComponentEquiv.injective h) (by
      intro C hC
      obtain ⟨B, rfl⟩ := iso.connectedComponentEquiv.surjective C
      refine ⟨B, ?_, rfl⟩
      change Odd B.supp.ncard
      rw [card B]
      exact hC)
end Erdos561
end Mod9
section Mod10
namespace Erdos561
open SimpleGraph Finset
noncomputable def matchingNum {N : ℕ} (G : SimpleGraph (Fin N)) : ℕ := by
  classical
  exact ((Finset.range (N + 1)).filter (fun q => HasMatchingOfSize G q)).sup id
lemma hasMatchingOfSize_zero {N : ℕ} (G : SimpleGraph (Fin N)) : HasMatchingOfSize G 0 :=
  ⟨⊥, bot_le, fun v => by simp, by simp⟩
lemma hasMatchingOfSize_le_N {N q : ℕ} {G : SimpleGraph (Fin N)} (h : HasMatchingOfSize G q) :
    q ≤ N := by
  classical
  obtain ⟨M, _, hMdeg, hMcard⟩ := h
  have := matching_twice_card_le M hMdeg
  omega
lemma le_matchingNum_of_hasMatchingOfSize {N q : ℕ} {G : SimpleGraph (Fin N)}
    (h : HasMatchingOfSize G q) : q ≤ matchingNum G := by
  classical
  unfold matchingNum
  have hmem : q ∈ (Finset.range (N + 1)).filter (fun k => HasMatchingOfSize G k) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hasMatchingOfSize_le_N h)), h⟩
  exact Finset.le_sup (f := id) hmem
lemma hasMatchingOfSize_matchingNum {N : ℕ} (G : SimpleGraph (Fin N)) :
    HasMatchingOfSize G (matchingNum G) := by
  classical
  let S := (Finset.range (N + 1)).filter (fun k => HasMatchingOfSize G k)
  have hne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ N),
    hasMatchingOfSize_zero G⟩⟩
  obtain ⟨q, hqS, hqmax⟩ := Finset.exists_mem_eq_sup S hne id
  have hEq : matchingNum G = q := by
    unfold matchingNum
    simpa [S] using hqmax
  rw [hEq]
  exact (Finset.mem_filter.mp hqS).2
lemma not_hasMatchingOfSize_succ_matchingNum {N : ℕ} (G : SimpleGraph (Fin N)) :
    ¬ HasMatchingOfSize G (matchingNum G + 1) := by
  intro h
  have := le_matchingNum_of_hasMatchingOfSize h
  omega
lemma hasMatchingOfSize_of_le {N q₁ q₂ : ℕ} {G : SimpleGraph (Fin N)}
    (hle : q₁ ≤ q₂) (h : HasMatchingOfSize G q₂) : HasMatchingOfSize G q₁ := by
  classical
  obtain ⟨M, hMG, hMdeg, hMcard⟩ := h
  have hcard : q₁ ≤ M.edgeFinset.card := by
    rw [← Set.ncard_coe_finset, M.coe_edgeFinset, hMcard]; exact hle
  obtain ⟨E', hE'sub, hE'card⟩ := Finset.exists_subset_card_eq hcard
  let M' : SimpleGraph (Fin N) := SimpleGraph.fromEdgeSet (E' : Set (Sym2 (Fin N)))
  have hM'_adj : ∀ u v : Fin N, M'.Adj u v ↔ s(u, v) ∈ E' := by
    intro u v; simp only [M', fromEdgeSet_adj, Finset.mem_coe]
    exact ⟨fun h => h.1, fun h => ⟨h, M.ne_of_adj (mem_edgeFinset.mp (hE'sub h))⟩⟩
  have hM'le : M' ≤ M := fun u v h => mem_edgeFinset.mp (hE'sub ((hM'_adj u v).mp h))
  refine ⟨M', le_trans hM'le hMG, fun v => ?_, ?_⟩
  · exact le_trans (Finset.card_le_card (fun w hw => by
      rw [mem_neighborFinset] at hw ⊢; exact hM'le hw)) (hMdeg v)
  · have heq : M'.edgeSet = (E' : Set (Sym2 (Fin N))) := by
      ext e; induction e using Sym2.ind with | _ u v => rw [mem_edgeSet, Finset.mem_coe, hM'_adj]
    rw [heq, Set.ncard_coe_finset, hE'card]
lemma matchingNum_mono {N : ℕ} {H G : SimpleGraph (Fin N)} (hHG : H ≤ G) :
    matchingNum H ≤ matchingNum G := by
  obtain ⟨M, hMH, hMdeg, hMcard⟩ := hasMatchingOfSize_matchingNum H
  exact le_matchingNum_of_hasMatchingOfSize ⟨M, le_trans hMH hHG, hMdeg, hMcard⟩
lemma matchingNum_deleteVertexEdges_le {N : ℕ} (G : SimpleGraph (Fin N)) (v : Fin N) :
    matchingNum (deleteVertexEdges G v) ≤ matchingNum G :=
  matchingNum_mono (deleteVertexEdges_le G v)
lemma matchingNum_le_deleteVertexEdges_succ {N : ℕ} (G : SimpleGraph (Fin N)) (v : Fin N) :
    matchingNum G ≤ matchingNum (deleteVertexEdges G v) + 1 := by
  classical
  obtain ⟨M, hMG, hMdeg, hMcard⟩ := hasMatchingOfSize_matchingNum G
  let M' := deleteVertexEdges M v
  have hM'le : M' ≤ deleteVertexEdges G v := fun a b ⟨hab, ha, hb⟩ => ⟨hMG hab, ha, hb⟩
  have hM'deg : ∀ [DecidableRel M'.Adj] (w : Fin N), M'.degree w ≤ 1 := by
    intro _ w
    exact le_trans (Finset.card_le_card (fun z hz => by
      rw [mem_neighborFinset] at hz ⊢; exact hz.1)) (hMdeg w)
  have hpart : M.edgeSet.ncard = M.degree v + M'.edgeSet.ncard := edgeSet_ncard_eq_degree_add_deleteVertexEdges M v
  have hv_le := hMdeg v
  have hM'_ge : matchingNum G - 1 ≤ M'.edgeSet.ncard := by omega
  have hhas : HasMatchingOfSize (deleteVertexEdges G v) (matchingNum G - 1) :=
    hasMatchingOfSize_of_le hM'_ge ⟨M', hM'le, hM'deg, rfl⟩
  have hle := le_matchingNum_of_hasMatchingOfSize hhas
  omega
theorem tutte_berge_upper_bound {N : ℕ} (G : SimpleGraph (Fin N)) (U : Finset (Fin N)) :
    2 * matchingNum G + oddCompCount G U ≤ N + U.card := by
  classical
  obtain ⟨M, hMG, hMdeg, hMcard⟩ := hasMatchingOfSize_matchingNum G
  have h := matching_card_add_oddCompCount_le G M hMG hMdeg U
  omega
set_option maxHeartbeats 600000 in
theorem exists_tutte_berge_barrier {N : ℕ} (G : SimpleGraph (Fin N)) :
    ∃ A : Finset (Fin N), 2 * matchingNum G + oddCompCount G A = N + A.card := by
  classical
  set q := matchingNum G
  have hhas : HasMatchingOfSize G q := hasMatchingOfSize_matchingNum G
  have hno : ¬ HasMatchingOfSize G (q + 1) := not_hasMatchingOfSize_succ_matchingNum G
  obtain ⟨M₀, hM₀le, hM₀deg, hM₀card⟩ := hhas
  have h2q_le : 2 * q ≤ N := by rw [← hM₀card]; exact matching_twice_card_le M₀ hM₀deg
  set k := N - 2 * q
  by_cases hk0 : k = 0
  · refine ⟨∅, ?_⟩
    have hle := tutte_berge_upper_bound G ∅
    simp only [Finset.card_empty, add_zero] at hle ⊢
    omega
  by_cases hk1 : k = 1
  · refine ⟨∅, ?_⟩
    have hle := tutte_berge_upper_bound G ∅
    have hpar := oddCompCount_parity G ∅
    rw [Finset.card_empty, add_zero] at hle hpar
    rw [Fintype.card_fin] at hpar
    simp only [Finset.card_empty, add_zero]
    omega
  have hk2 : 2 ≤ k := by omega
  let V' := Fin N ⊕ Fin (k - 2)
  let G' : SimpleGraph V' :=
    { Adj := fun x y => match x, y with
        | .inl u, .inl v => G.Adj u v
        | .inl _, .inr _ => True
        | .inr _, .inl _ => True
        | .inr i, .inr j => i ≠ j
      symm := ⟨by
        rintro (u | i) (v | j) h
        · exact h.symm
        · trivial
        · trivial
        · exact h.symm⟩
      loopless := ⟨by
        rintro (u | i) h
        · exact G.loopless.irrefl u h
        · exact h rfl⟩ }
  have hnoPM : ∀ M : G'.Subgraph, ¬ M.IsPerfectMatching := by
    intro M hM
    let M_G : SimpleGraph (Fin N) :=
      { Adj := fun u v => M.Adj (.inl u) (.inl v)
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun u h => M.loopless.irrefl _ h⟩ }
    have hMG_le : M_G ≤ G := fun u v h => by
      have := M.adj_sub h; simpa [G'] using this
    have hMG_deg : ∀ v : Fin N, M_G.degree v ≤ 1 := by
      intro v
      rw [← M_G.card_neighborFinset_eq_degree v]
      by_contra hgt; push Not at hgt
      obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.mp hgt
      rw [mem_neighborFinset] at hw₁ hw₂
      obtain ⟨y, _, hyuniq⟩ := hM.1 (hM.2 (.inl v))
      have h1 : Sum.inl w₁ = y := hyuniq _ hw₁
      have h2 : Sum.inl w₂ = y := hyuniq _ hw₂
      exact hne (Sum.inl.inj (h1.trans h2.symm))
    let Cross : Finset (Fin N) := Finset.univ.filter (fun u => ∃ i : Fin (k - 2), M.Adj (.inl u) (.inr i))
    have hCross_le : Cross.card ≤ k - 2 := by
      have hch : ∀ u : {u : Fin N // u ∈ Cross}, ∃ i : Fin (k - 2), M.Adj (.inl u.1) (.inr i) :=
        fun u => (Finset.mem_filter.mp u.2).2
      choose f hf using hch
      have hf_inj : Function.Injective f := by
        intro u₁ u₂ heq
        obtain ⟨y, _, hyuniq⟩ := hM.1 (hM.2 (.inr (f u₁)))
        have h1 : Sum.inl u₁.1 = y := hyuniq _ (hf u₁).symm
        have h2 : Sum.inl u₂.1 = y := hyuniq _ (heq ▸ (hf u₂).symm)
        exact Subtype.ext (Sum.inl.inj (h1.trans h2.symm))
      calc Cross.card = Fintype.card {u : Fin N // u ∈ Cross} := (Fintype.card_coe _).symm
        _ = (Finset.univ.image f).card := by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ]
        _ ≤ (Finset.univ : Finset (Fin (k - 2))).card := Finset.card_le_card (Finset.subset_univ _)
        _ = k - 2 := by simp
    have hdeg_in : ∀ u : Fin N, u ∉ Cross → M_G.degree u = 1 := by
      intro u hu
      obtain ⟨y, hy, _⟩ := hM.1 (hM.2 (.inl u))
      cases y with
      | inr i => exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hy⟩) hu
      | inl w =>
        have h1 : 1 ≤ M_G.degree u := by
          rw [← M_G.card_neighborFinset_eq_degree u]
          exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset _ _ _).mpr hy⟩
        have h2 := hMG_deg u
        omega
    have hMG_card_ge : q + 1 ≤ M_G.edgeSet.ncard := by
      have hhand : 2 * M_G.edgeSet.ncard = ∑ u : Fin N, M_G.degree u := by
        rw [M_G.sum_degrees_eq_twice_card_edges, ← Set.ncard_coe_finset, M_G.coe_edgeFinset]
      have hsum : (Finset.univ \ Cross).card ≤ ∑ u : Fin N, M_G.degree u := by
        calc (Finset.univ \ Cross).card = ∑ _u ∈ Finset.univ \ Cross, 1 := by simp
          _ = ∑ u ∈ Finset.univ \ Cross, M_G.degree u :=
              Finset.sum_congr rfl (fun u hu => (hdeg_in u (Finset.mem_sdiff.mp hu).2).symm)
          _ ≤ ∑ u : Fin N, M_G.degree u := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      have hcard_diff : (Finset.univ \ Cross).card + Cross.card = N := by
        rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    exact hno (hasMatchingOfSize_of_le hMG_card_ge ⟨M_G, hMG_le, fun v => by convert hMG_deg v, rfl⟩)
  have hexViol : ∃ W : Set V', G'.IsTutteViolator W := by
    by_contra hall; push Not at hall
    obtain ⟨M, hM⟩ := SimpleGraph.tutte.mpr hall
    exact hnoPM M hM
  obtain ⟨W, hW⟩ := hexViol
  let Wf : Finset V' := W.toFinset
  have hWf_viol : Wf.card < oddCompCount G' Wf := by
    unfold SimpleGraph.IsTutteViolator at hW
    unfold oddCompCount
    have hWf_coe : (Wf : Set V') = W := Set.coe_toFinset W
    rw [hWf_coe]
    rwa [Set.ncard_eq_toFinset_card'] at hW
  have hall_inr : ∀ i : Fin (k - 2), Sum.inr i ∈ Wf := by
    intro i
    by_contra hnot
    let Γ := ((⊤ : G'.Subgraph).deleteVerts (Wf : Set V')).coe
    let x₀ : ((⊤ : G'.Subgraph).deleteVerts (Wf : Set V')).verts := ⟨.inr i, by simp [hnot]⟩
    have hconn : ∀ y : ((⊤ : G'.Subgraph).deleteVerts (Wf : Set V')).verts,
        Γ.connectedComponentMk y = Γ.connectedComponentMk x₀ := by
      intro y
      by_cases heq : y = x₀
      · rw [heq]
      · rw [ConnectedComponent.eq]
        apply Adj.reachable
        have hadj : G'.Adj y.1 (.inr i) := by
          cases hy1 : y.1 with
          | inl u => trivial
          | inr j => intro hEq; apply heq; apply Subtype.ext; rw [hy1, hEq]
        exact ⟨y.2, x₀.2, hadj⟩
    have hodd_le1 : oddCompCount G' Wf ≤ 1 := by
      unfold oddCompCount
      have hsub : Γ.oddComponents ⊆ {Γ.connectedComponentMk x₀} := by
        intro C _; obtain ⟨y, rfl⟩ := C.exists_rep; exact Set.mem_singleton_iff.mpr (hconn y)
      exact le_trans (Set.ncard_le_ncard hsub (Set.finite_singleton _)) (by simp)
    have hWf_empty : Wf = ∅ := Finset.card_eq_zero.mp (by omega)
    have hpar := oddCompCount_parity G' Wf
    rw [hWf_empty] at hpar hWf_viol hodd_le1
    rw [Finset.card_empty, add_zero] at hpar
    rw [Finset.card_empty] at hWf_viol
    have hcardV' : Fintype.card V' = N + (k - 2) := by simp [V']
    rw [hcardV'] at hpar
    omega
  let A : Finset (Fin N) := Finset.univ.filter (fun u => Sum.inl u ∈ Wf)
  have hWf_card : Wf.card = A.card + (k - 2) := by
    have heq : Wf = A.image Sum.inl ∪ (Finset.univ : Finset (Fin (k - 2))).image Sum.inr := by
      ext x; cases x with
      | inl u =>
        simp only [A, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and, reduceCtorEq]
        exact ⟨fun h => Or.inl ⟨u, h, rfl⟩,
          fun h => h.elim (fun ⟨_, ha, he⟩ => Sum.inl.inj he ▸ ha) (fun ⟨_, he⟩ => False.elim he)⟩
      | inr i => simp [hall_inr i]
    have hdisj : Disjoint (A.image Sum.inl) ((Finset.univ : Finset (Fin (k - 2))).image Sum.inr) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
    rw [heq, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
  have hodd_iso : oddCompCount G' Wf = oddCompCount G A := by
    unfold oddCompCount
    let Γ₁ := ((⊤ : G'.Subgraph).deleteVerts (Wf : Set V')).coe
    let Γ₂ := ((⊤ : G.Subgraph).deleteVerts (A : Set (Fin N))).coe
    let eV : ((⊤ : G'.Subgraph).deleteVerts (Wf : Set V')).verts ≃
        ((⊤ : G.Subgraph).deleteVerts (A : Set (Fin N))).verts :=
      { toFun := fun x =>
          match hx : x.1 with
          | .inl u => ⟨u, by
              have := x.2; simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top,
                Set.mem_sdiff, Set.mem_univ, Finset.mem_coe, true_and, hx] at this ⊢
              simpa [A] using this⟩
          | .inr i => absurd (hall_inr i) (by
              have := x.2; simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top,
                Set.mem_sdiff, Set.mem_univ, Finset.mem_coe, true_and, hx] at this; exact this)
        invFun := fun u => ⟨.inl u.1, by
          have := u.2; simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top,
            Set.mem_sdiff, Set.mem_univ, Finset.mem_coe, true_and] at this ⊢
          simpa [A] using this⟩
        left_inv := fun ⟨x, hx⟩ => by
          cases x with
          | inl u => rfl
          | inr i =>
            exfalso; simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top,
              Set.mem_sdiff, Set.mem_univ, Finset.mem_coe, true_and] at hx
            exact hx (hall_inr i)
        right_inv := fun ⟨_, _⟩ => rfl }
    let iso : Γ₁ ≃g Γ₂ :=
      { toEquiv := eV
        map_rel_iff' := by
          rintro ⟨xa, hxa⟩ ⟨xb, hxb⟩
          cases xa with
          | inr i =>
            exfalso; simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top,
              Set.mem_sdiff, Set.mem_univ, Finset.mem_coe, true_and] at hxa
            exact hxa (hall_inr i)
          | inl u =>
            cases xb with
            | inr j =>
              exfalso; simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top,
                Set.mem_sdiff, Set.mem_univ, Finset.mem_coe, true_and] at hxb
              exact hxb (hall_inr j)
            | inl v =>
              simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff,
                Set.mem_univ, Finset.mem_coe, true_and] at hxa hxb
              simp [Γ₁, Γ₂, eV, hxa, hxb, A, G'] }
    exact oddComponents_ncard_eq_of_iso iso
  have hA_ge : A.card + k ≤ oddCompCount G A := by
    have hpar := oddCompCount_parity G A
    rw [Fintype.card_fin] at hpar
    omega
  have hA_le := tutte_berge_upper_bound G A
  exact ⟨A, by omega⟩
noncomputable def gallaiD {N : ℕ} (G : SimpleGraph (Fin N)) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun v => matchingNum (deleteVertexEdges G v) = matchingNum G)
noncomputable def gallaiA {N : ℕ} (G : SimpleGraph (Fin N)) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun v => v ∉ gallaiD G ∧ ∃ u ∈ gallaiD G, G.Adj u v)
noncomputable def gallaiC {N : ℕ} (G : SimpleGraph (Fin N)) : Finset (Fin N) := by
  classical
  exact Finset.univ \ (gallaiD G ∪ gallaiA G)
lemma oddCompCount_deleteVertexEdges_erase_ge {N : ℕ} (G : SimpleGraph (Fin N))
    (A : Finset (Fin N)) (u : Fin N) (hu : u ∈ A) :
    oddCompCount G A + 1 ≤ oddCompCount (deleteVertexEdges G u) (A.erase u) := by
  classical
  let H := ((⊤ : G.Subgraph).deleteVerts (A : Set (Fin N))).coe
  let H' := ((⊤ : (deleteVertexEdges G u).Subgraph).deleteVerts ((A.erase u : Finset _) : Set _)).coe
  let incl : H →g H' :=
    { toFun a := ⟨a.val, by
        have ha : a.val ∉ A := a.property.2
        simp [ha]⟩
      map_rel' := by
        intro a b adj
        exact ⟨⟨trivial, fun h => a.2.2 (Finset.mem_erase.mp h).2⟩,
          ⟨trivial, fun h => b.2.2 (Finset.mem_erase.mp h).2⟩, adj.2.2,
          fun eq => a.property.2 (eq ▸ hu), fun eq => b.property.2 (eq ▸ hu)⟩ }
  have inj : Function.Injective incl := fun _ _ eq => Subtype.ext (congrArg (fun z : ((⊤ : (deleteVertexEdges G u).Subgraph).deleteVerts ((A.erase u : Finset _) : Set _)).verts => z.val) eq)
  have bound := oddComponents_ncard_le_add_exceptions incl inj ∅ (by
    intro C _ a b ha adj
    have outside : b.val ∉ A := fun hb => b.property.2
      (Finset.mem_erase.mpr ⟨adj.2.2.2.2, hb⟩)
    let z : ((⊤ : G.Subgraph).deleteVerts (A : Set _)).verts := ⟨b.val, by simp [outside]⟩
    exact ⟨z, C.mem_supp_of_adj_mem_supp ha ⟨a.property, z.property, adj.2.2.1⟩, Subtype.ext rfl⟩)
  change oddCompCount G A ≤ oddCompCount (deleteVertexEdges G u) (A.erase u) + 0 at bound
  have before := oddCompCount_parity G A
  have after := oddCompCount_parity (deleteVertexEdges G u) (A.erase u)
  have erased := Finset.card_erase_of_mem hu
  have positive := Finset.card_pos.mpr ⟨u, hu⟩
  omega
theorem tutte_berge_barrier_disjoint_gallaiD {N : ℕ} (G : SimpleGraph (Fin N))
    (A : Finset (Fin N)) (hA : 2 * matchingNum G + oddCompCount G A = N + A.card) :
    Disjoint A (gallaiD G) := by
  classical
  rw [Finset.disjoint_left]
  intro u huA huD
  have hEq : matchingNum (deleteVertexEdges G u) = matchingNum G := by
    unfold gallaiD at huD; exact (Finset.mem_filter.mp huD).2
  have hle := tutte_berge_upper_bound (deleteVertexEdges G u) (A.erase u)
  have hodd := oddCompCount_deleteVertexEdges_erase_ge G A u huA
  have hcard : (A.erase u).card + 1 = A.card := by
    have := Finset.card_erase_of_mem huA
    have hpos : 1 ≤ A.card := Finset.card_pos.mpr ⟨u, huA⟩
    omega
  omega
theorem matchingNum_deleteVertexEdges_of_mem_barrier {N : ℕ} (G : SimpleGraph (Fin N))
    (A : Finset (Fin N)) (hA : 2 * matchingNum G + oddCompCount G A = N + A.card)
    (u : Fin N) (hu : u ∈ A) :
    matchingNum (deleteVertexEdges G u) + 1 = matchingNum G := by
  classical
  have hnotD : u ∉ gallaiD G := Finset.disjoint_left.mp (tutte_berge_barrier_disjoint_gallaiD G A hA) hu
  have hne : matchingNum (deleteVertexEdges G u) ≠ matchingNum G := by
    intro hEq; apply hnotD; unfold gallaiD; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩
  have hle1 := matchingNum_deleteVertexEdges_le G u
  have hle2 := matchingNum_le_deleteVertexEdges_succ G u
  omega
open Classical in
theorem tutte_berge_component_sum {N : ℕ} (G : SimpleGraph (Fin N))
    (A : Finset (Fin N)) (hA : 2 * matchingNum G + oddCompCount G A = N + A.card) :
    (∑ C : ((⊤ : G.Subgraph).deleteVerts (A : Set (Fin N))).coe.ConnectedComponent,
      C.supp.ncard / 2) + A.card = matchingNum G := by
  have paired := twice_component_half_sum_add_odd G A
  have size : A.card ≤ N := by simpa using Finset.card_le_univ A
  omega
end Erdos561
end Mod10
section Mod11
namespace Erdos561
open SimpleGraph Finset
section MultiLovasz
def deleteVertsEdges {N : ℕ} (G : SimpleGraph (Fin N)) (U : Finset (Fin N)) : SimpleGraph (Fin N) where
  Adj u v := G.Adj u v ∧ u ∉ U ∧ v ∉ U
  symm := ⟨fun _ _ ⟨h, hu, hv⟩ => ⟨h.symm, hv, hu⟩⟩
  loopless := ⟨fun u ⟨h, _⟩ => G.loopless.irrefl u h⟩
lemma deleteVertsEdges_le {N : ℕ} (G : SimpleGraph (Fin N)) (U : Finset (Fin N)) :
    deleteVertsEdges G U ≤ G := fun _ _ h => h.1
lemma deleteVertsEdges_insert {N : ℕ} (G : SimpleGraph (Fin N)) (U : Finset (Fin N)) (v : Fin N) :
    deleteVertsEdges G (insert v U) = deleteVertexEdges (deleteVertsEdges G U) v := by
  ext x y; simp only [deleteVertsEdges, deleteVertexEdges, Finset.mem_insert, not_or]; tauto
lemma deleteVertsEdges_insert_left {N : ℕ} (G : SimpleGraph (Fin N)) (v : Fin N) (U : Finset (Fin N)) :
    deleteVertsEdges G (insert v U) = deleteVertsEdges (deleteVertexEdges G v) U := by
  ext x y; simp only [deleteVertsEdges, deleteVertexEdges, Finset.mem_insert, not_or]; tauto
lemma deleteVertsEdges_empty {N : ℕ} (G : SimpleGraph (Fin N)) :
    deleteVertsEdges G ∅ = G := by
  ext x y; simp [deleteVertsEdges]
lemma deleteVertsEdges_degree_le {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (U : Finset (Fin N)) [DecidableRel (deleteVertsEdges G U).Adj] (x : Fin N) :
    (deleteVertsEdges G U).degree x ≤ G.degree x :=
  Finset.card_le_card (fun y hy => by rw [mem_neighborFinset] at hy ⊢; exact (deleteVertsEdges_le G U) hy)
end MultiLovasz
end Erdos561
end Mod11
section Mod12
namespace Erdos561
open SimpleGraph Finset
section GeneralLovaszParity
open Classical
lemma crossEdges_self_even {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (C : Finset (Fin N)) :
    Even (crossEdges G C C).card := by
  let GC : SimpleGraph C :=
    { Adj := fun a b => G.Adj a.1 b.1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun a h => G.loopless.irrefl _ h⟩ }
  have hhand := GC.sum_degrees_eq_twice_card_edges
  have hsum : ∑ a : C, GC.degree a = (crossEdges G C C).card := by
    rw [card_crossEdges_eq_sum, ← Finset.sum_attach C (fun x => (C.filter (fun y => G.Adj x y)).card)]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← GC.card_neighborFinset_eq_degree a]
    refine Finset.card_bij (fun b _ => b.1) ?_ ?_ ?_
    · intro b hb; rw [mem_neighborFinset] at hb; exact Finset.mem_filter.mpr ⟨b.2, hb⟩
    · intro b₁ _ b₂ _ h; exact Subtype.ext h
    · intro y hy; rw [Finset.mem_filter] at hy; exact ⟨⟨y, hy.1⟩, (mem_neighborFinset GC a ⟨y, hy.1⟩).mpr hy.2, rfl⟩
  exact ⟨GC.edgeFinset.card, by omega⟩
lemma hasABColoring_mono {N : ℕ} {G₁ G₂ : SimpleGraph (Fin N)} (hle : G₁ ≤ G₂) {α β : ℕ}
    (hcol : HasABColoring G₂ α β) : HasABColoring G₁ α β := by
  obtain ⟨R, _, red, blue⟩ := hcol
  refine ⟨G₁ ⊓ R, inf_le_left, fun v => ?_, fun v => ?_⟩
  · exact (degree_le_of_le (show G₁ ⊓ R ≤ R from inf_le_right)).trans (red v)
  · refine le_trans (degree_le_of_le ?_) (blue v)
    exact fun x y h => ⟨hle h.1, fun hR => h.2 ⟨h.1, hR⟩⟩
lemma hasABColoring_comm {N : ℕ} (G : SimpleGraph (Fin N)) (α β : ℕ) :
    HasABColoring G α β ↔ HasABColoring G β α := by
  have hdir : ∀ a b, HasABColoring G a b → HasABColoring G b a := by
    intro a b ⟨R, hRle, hRa, hBb⟩
    refine ⟨G \ R, sdiff_le, hBb, ?_⟩
    rw [sdiff_sdiff_eq_self hRle]
    exact @hRa
  exact ⟨hdir α β, hdir β α⟩
def IsOddDRegComp {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (D : ℕ)
    (C : G.ConnectedComponent) : Prop :=
  Odd C.supp.ncard ∧ ∀ v ∈ C.supp, G.degree v = D
lemma oddDRegComp_card_ge {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (D : ℕ)
    (C : G.ConnectedComponent) (hC : IsOddDRegComp G D C) : D + 1 ≤ C.supp.ncard := by
  obtain ⟨v, hv⟩ := C.exists_rep
  have hvC : v ∈ C.supp := by rw [ConnectedComponent.mem_supp_iff]; exact hv
  have hdegv : G.degree v = D := hC.2 v hvC
  have hsub : insert v (G.neighborFinset v) ⊆ C.supp.toFinset := by
    intro w hw; rw [Set.mem_toFinset, ConnectedComponent.mem_supp_iff]
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact hv
    · rw [mem_neighborFinset] at hw'
      exact (ConnectedComponent.eq.mpr hw'.reachable.symm).trans hv
  have hv_not : v ∉ G.neighborFinset v := fun h => G.loopless.irrefl v ((mem_neighborFinset _ _ _).mp h)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hv_not, G.card_neighborFinset_eq_degree v, hdegv,
    ← Set.ncard_eq_toFinset_card'] at hcard
  exact hcard
lemma compEdgeFinset_twice_card_of_regular {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (D : ℕ) (C : G.ConnectedComponent) (regular : ∀ v ∈ C.supp, G.degree v = D) :
    2 * (compEdgeFinset G C).card = D * C.supp.ncard := by
  classical
  rw [compEdgeFinset_card_eq_induce, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  have deg (v : C.supp) : (G.induce C.supp).degree v = D :=
    (degree_induce_component G C v).trans (regular v v.2)
  trans ∑ _ : C.supp, D
  · apply Finset.sum_congr
    · ext v; simp
    · intro v _
      convert deg v
  · rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
lemma compEdgeFinset_twice_card_of_oddDRegComp {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (D : ℕ) (C : G.ConnectedComponent) (hC : IsOddDRegComp G D C) :
    2 * (compEdgeFinset G C).card = D * C.supp.ncard := by
  exact compEdgeFinset_twice_card_of_regular G D C hC.2
theorem lovasz_even_D_dichotomy {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α β : ℕ) (hα1 : 1 ≤ α) (hβ1 : 1 ≤ β) (hα_odd : Odd α) (hβ_odd : Odd β) (hle : α ≤ β)
    (hdeg : ∀ v : Fin N, G.degree v ≤ α + β)
    (hnoCol : ¬ HasABColoring G α β) :
    (∃ C : G.ConnectedComponent, IsOddDRegComp G (α + β) C) ∨
    (α < β ∧ ∃ k : ℕ, α + β ≤ (β - α) * k ∧ k * ((α + β) * (α + β + 1) + 2) ≤ 2 * G.edgeSet.ncard) := by
  classical
  set D : ℕ := α + β
  have hD_even : Even D := by rcases hα_odd with ⟨a, ha⟩; rcases hβ_odd with ⟨b, hb⟩; exact ⟨a + b + 1, by omega⟩
  obtain ⟨S, T, Cs, hST, hCs_sub, hCs_ne, hCs_disj, hCs_comp, hCs_deg, hviol, hCs_par⟩ :=
    lovasz_ab_factor_criterion_parity N G α β hα1 hβ1 hdeg hnoCol
  set Y : Finset (Fin N) := Finset.univ \ (S ∪ T)
  have hA_le : lovaszA G α β S T ≤ (Cs.card : ℤ) - 1 := by omega
  have hA_ineq := lovaszA_ineq G α β hdeg S T hST
  have hbdry_eq : ∀ C ∈ Cs,
      (crossEdges G C (Finset.univ \ C)).card = (crossEdges G C S).card + (crossEdges G C T).card := by
    intro C hC
    have hsub : S ∪ T ⊆ Finset.univ \ C := fun x hx =>
      mem_sdiff.mpr ⟨mem_univ x, fun hxC => (mem_sdiff.mp (hCs_sub C hC hxC)).2 hx⟩
    rw [← crossEdges_union_right G C S T hST]
    congr 1; ext ⟨u, w⟩
    simp only [crossEdges, mem_filter, mem_product, mem_sdiff, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hu, hwnotC⟩, hadj⟩
      refine ⟨⟨hu, ?_⟩, hadj⟩
      by_contra hwY
      exact hwnotC (hCs_comp C hC u hu w (mem_sdiff.mpr ⟨mem_univ w, hwY⟩) hadj)
    · rintro ⟨⟨hu, hwST⟩, hadj⟩
      exact ⟨⟨hu, (mem_sdiff.mp (hsub hwST)).2⟩, hadj⟩
  by_cases hex_iso : ∃ C₀ ∈ Cs, (crossEdges G C₀ (Finset.univ \ C₀)).card = 0
  · left
    obtain ⟨C₀, hC₀_mem, hC₀_b0⟩ := hex_iso
    have hC₀_iso : ∀ u ∈ C₀, ∀ w : Fin N, G.Adj u w → w ∈ C₀ := by
      intro u hu w hadj; by_contra hnot
      have hmem : (u, w) ∈ crossEdges G C₀ (Finset.univ \ C₀) :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩⟩, hadj⟩
      have hpos := Finset.card_pos.mpr ⟨(u, w), hmem⟩; omega
    have hC₀_odd : Odd C₀.card := by
      have hpar := hCs_par C₀ hC₀_mem
      have hCS0 : (crossEdges G C₀ S).card = 0 := by have := hbdry_eq C₀ hC₀_mem; omega
      rw [hCS0, add_zero] at hpar
      exact (Nat.odd_mul.mp hpar).2
    let Comps : Finset G.ConnectedComponent := C₀.image G.connectedComponentMk
    have hK_sub : ∀ K ∈ Comps, K.supp.toFinset ⊆ C₀ := by
      intro K hK v hv
      rcases Finset.mem_image.mp hK with ⟨u, huC, rfl⟩
      rw [Set.mem_toFinset, ConnectedComponent.mem_supp_iff] at hv
      obtain ⟨p⟩ := ConnectedComponent.eq.mp hv.symm
      have hwalk : ∀ {a b : Fin N} (q : G.Walk a b), a ∈ C₀ → b ∈ C₀ := by
        intro a b q; induction q with
        | nil => exact id
        | @cons a b c hab _ ihq => intro ha; exact ihq (hC₀_iso a ha b hab)
      exact hwalk p huC
    have hpart : C₀ = Comps.biUnion (fun K => K.supp.toFinset) := by
      ext v; simp only [Finset.mem_biUnion, Set.mem_toFinset, ConnectedComponent.mem_supp_iff]
      exact ⟨fun hv => ⟨G.connectedComponentMk v, Finset.mem_image.mpr ⟨v, hv, rfl⟩, rfl⟩,
        fun ⟨K, hK, hKv⟩ => hK_sub K hK (Set.mem_toFinset.mpr ((ConnectedComponent.mem_supp_iff _ _).mpr hKv))⟩
    have hdisj : (Comps : Set G.ConnectedComponent).PairwiseDisjoint (fun K => K.supp.toFinset) := by
      intro K₁ _ K₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro v h1 h2; rw [Set.mem_toFinset, ConnectedComponent.mem_supp_iff] at h1 h2
      exact hne (h1.symm.trans h2)
    have hsum_odd : Odd (∑ K ∈ Comps, K.supp.ncard) := by
      have heq : ∑ K ∈ Comps, K.supp.ncard = C₀.card := by
        conv_rhs => rw [hpart, Finset.card_biUnion hdisj]
        exact Finset.sum_congr rfl (fun K _ => Set.ncard_eq_toFinset_card' _)
      rwa [heq]
    have hex_K : ∃ K ∈ Comps, Odd K.supp.ncard := by
      by_contra hall; push Not at hall
      have hEvenSum : ∀ (S' : Finset G.ConnectedComponent), (∀ K ∈ S', Even K.supp.ncard) → Even (∑ K ∈ S', K.supp.ncard) := by
        intro S'; induction S' using Finset.induction_on with
        | empty => intro _; simp
        | @insert K S' hnot ih =>
          intro hS'; rw [Finset.sum_insert hnot]
          exact (hS' K (Finset.mem_insert_self _ _)).add (ih (fun K' hK' => hS' K' (Finset.mem_insert_of_mem hK')))
      exact (Nat.not_even_iff_odd.mpr hsum_odd) (hEvenSum Comps (fun K hK => hall K hK))
    obtain ⟨K, hK_mem, hK_odd⟩ := hex_K
    exact ⟨K, hK_odd, fun v hv => hCs_deg C₀ hC₀_mem v (hK_sub K hK_mem (Set.mem_toFinset.mpr hv))⟩
  right
  push Not at hex_iso
  have hb_ge2 : ∀ C ∈ Cs, 2 ≤ (crossEdges G C S).card + (crossEdges G C T).card := by
    intro C hC
    have hne0 := hex_iso C hC
    have h1 : (Finset.univ : Finset (Fin N)) = C ∪ (Finset.univ \ C) := by ext v; simp
    have h2 := sum_degree_eq_crossEdges_univ G C
    conv_rhs at h2 => rw [h1, crossEdges_union_right G C C (Finset.univ \ C) disjoint_sdiff]
    have h3 : ∑ v ∈ C, G.degree v = C.card * D := by
      calc ∑ v ∈ C, G.degree v = ∑ _v ∈ C, D := Finset.sum_congr rfl (hCs_deg C hC)
        _ = C.card * D := by simp
    have hev := crossEdges_self_even G C
    rw [hbdry_eq C hC] at h2 hne0
    rcases hD_even with ⟨d', hd'⟩; rcases hev with ⟨q, hq⟩
    have hmul : C.card * D = 2 * (C.card * d') := by rw [hd']; ring
    omega
  have hsum_CS : ∑ C ∈ Cs, (crossEdges G C S).card ≤ (crossEdges G S Y).card := by
    rw [crossEdges_symm G S Y]
    have hbiU_sub : Cs.biUnion id ⊆ Y := fun x hx => by
      rcases Finset.mem_biUnion.mp hx with ⟨C, hC, hxC⟩; exact hCs_sub C hC hxC
    calc ∑ C ∈ Cs, (crossEdges G C S).card
        = (crossEdges G (Cs.biUnion id) S).card := by
          rw [card_crossEdges_eq_sum, Finset.sum_biUnion hCs_disj]
          exact Finset.sum_congr rfl (fun C _ => card_crossEdges_eq_sum G C S)
      _ ≤ (crossEdges G Y S).card := Finset.card_le_card (fun ⟨u, w⟩ hp => by
          simp only [crossEdges, mem_filter, mem_product] at hp ⊢; exact ⟨⟨hbiU_sub hp.1.1, hp.1.2⟩, hp.2⟩)
  have hsum_CT : ∑ C ∈ Cs, (crossEdges G C T).card ≤ (crossEdges G T Y).card := by
    rw [crossEdges_symm G T Y]
    have hbiU_sub : Cs.biUnion id ⊆ Y := fun x hx => by
      rcases Finset.mem_biUnion.mp hx with ⟨C, hC, hxC⟩; exact hCs_sub C hC hxC
    calc ∑ C ∈ Cs, (crossEdges G C T).card
        = (crossEdges G (Cs.biUnion id) T).card := by
          rw [card_crossEdges_eq_sum, Finset.sum_biUnion hCs_disj]
          exact Finset.sum_congr rfl (fun C _ => card_crossEdges_eq_sum G C T)
      _ ≤ (crossEdges G Y T).card := Finset.card_le_card (fun ⟨u, w⟩ hp => by
          simp only [crossEdges, mem_filter, mem_product] at hp ⊢; exact ⟨⟨hbiU_sub hp.1.1, hp.1.2⟩, hp.2⟩)
  let wt : Finset (Fin N) → ℕ := fun C => α * (crossEdges G C S).card + β * (crossEdges G C T).card
  let Small : Finset (Finset (Fin N)) := Cs.filter (fun C => wt C < D)
  have hwt_ge : ∀ C ∈ Cs, 2 * α ≤ wt C := by
    intro C hC; have hb := hb_ge2 C hC; dsimp only [wt]
    have h1 : α * (crossEdges G C T).card ≤ β * (crossEdges G C T).card := Nat.mul_le_mul_right _ hle
    have h2 : 2 * α ≤ α * ((crossEdges G C S).card + (crossEdges G C T).card) := by
      rw [mul_comm 2 α]; exact Nat.mul_le_mul_left α hb
    rw [mul_add] at h2; omega
  have hsum_wt_ub : ((∑ C ∈ Cs, wt C : ℕ) : ℤ) ≤ (D : ℤ) * ((Cs.card : ℤ) - 1) := by
    have h1 : ∑ C ∈ Cs, wt C ≤ α * (crossEdges G S Y).card + β * (crossEdges G T Y).card := by
      dsimp only [wt]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have h1' := Nat.mul_le_mul_left α hsum_CS
      have h2' := Nat.mul_le_mul_left β hsum_CT
      omega
    have h1z : ((∑ C ∈ Cs, wt C : ℕ) : ℤ) ≤ (α : ℤ) * (crossEdges G S Y).card + (β : ℤ) * (crossEdges G T Y).card := by
      exact_mod_cast h1
    have hD0 : (0 : ℤ) ≤ (D : ℤ) := Nat.cast_nonneg D
    change (α : ℤ) * (crossEdges G S Y).card + (β : ℤ) * (crossEdges G T Y).card ≤ (D : ℤ) * lovaszA G α β S T at hA_ineq
    nlinarith only [h1z, hA_ineq, hA_le, hD0]
  have hsum_wt_lb : 2 * α * Small.card + D * (Cs.card - Small.card) ≤ ∑ C ∈ Cs, wt C := by
    have hsplit : ∑ C ∈ Cs, wt C = ∑ C ∈ Small, wt C + ∑ C ∈ Cs \ Small, wt C := by
      rw [add_comm, Finset.sum_sdiff (Finset.filter_subset _ _)]
    have h1 : 2 * α * Small.card ≤ ∑ C ∈ Small, wt C := by
      calc 2 * α * Small.card = ∑ _C ∈ Small, (2 * α) := by simp [mul_comm]
        _ ≤ ∑ C ∈ Small, wt C := Finset.sum_le_sum (fun C hC => hwt_ge C (Finset.mem_filter.mp hC).1)
    have h2 : D * (Cs.card - Small.card) ≤ ∑ C ∈ Cs \ Small, wt C := by
      have hcard : (Cs \ Small).card = Cs.card - Small.card := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun C => wt C < D) Cs)
        change (Cs \ Small).card + Small.card = Cs.card at this; omega
      calc D * (Cs.card - Small.card) = ∑ _C ∈ Cs \ Small, D := by rw [← hcard]; simp [mul_comm]
        _ ≤ ∑ C ∈ Cs \ Small, wt C := Finset.sum_le_sum (fun C hC => by
            have hnot : ¬ (wt C < D) := fun h => (Finset.mem_sdiff.mp hC).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hC).1, h⟩)
            omega)
    omega
  have hsub_le : Small.card ≤ Cs.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hsum_wt_lb_z : (2 * α : ℤ) * (Small.card : ℤ) + (D : ℤ) * ((Cs.card : ℤ) - (Small.card : ℤ)) ≤ ((∑ C ∈ Cs, wt C : ℕ) : ℤ) := by
    have hz : ((2 * α * Small.card + D * (Cs.card - Small.card) : ℕ) : ℤ) ≤ ((∑ C ∈ Cs, wt C : ℕ) : ℤ) := by exact_mod_cast hsum_wt_lb
    zify [hsub_le] at hz; simpa [Nat.cast_sum] using hz
  have hDeq : (D : ℤ) = (α : ℤ) + (β : ℤ) := by dsimp only [D]; push_cast; ring
  have hcount_z : (D : ℤ) ≤ ((β : ℤ) - (α : ℤ)) * (Small.card : ℤ) := by nlinarith only [hsum_wt_ub, hsum_wt_lb_z, hDeq]
  have hα_lt_β : α < β := by
    by_contra hnot
    have hEq : α = β := by omega
    subst hEq; simp at hcount_z; omega
  have hSmall_count : D ≤ (β - α) * Small.card := by
    have hz : (D : ℤ) ≤ ((β - α : ℕ) : ℤ) * (Small.card : ℤ) := by zify [hle]; exact hcount_z
    exact_mod_cast hz
  refine ⟨hα_lt_β, Small.card, hSmall_count, ?_⟩
  have hSmall_card_ge : ∀ C ∈ Small, D + 1 ≤ C.card := by
    intro C hC
    have hCmem : C ∈ Cs := (Finset.mem_filter.mp hC).1
    have hwt : α * (crossEdges G C S).card + β * (crossEdges G C T).card < D := (Finset.mem_filter.mp hC).2
    have hbdry_lt : (crossEdges G C (Finset.univ \ C)).card < D := by
      rw [hbdry_eq C hCmem]
      have h1 : (crossEdges G C S).card ≤ α * (crossEdges G C S).card := Nat.le_mul_of_pos_left _ hα1
      have h2 : (crossEdges G C T).card ≤ β * (crossEdges G C T).card := Nat.le_mul_of_pos_left _ hβ1
      omega
    exact component_card_ge_of_boundary_lt G D C (hCs_ne C hCmem) (hCs_deg C hCmem) hbdry_lt
  have hdisj_STY : Disjoint (S ∪ T) (Small.biUnion id) := by
    rw [Finset.disjoint_left]; intro v hvST hvU
    rcases Finset.mem_biUnion.mp hvU with ⟨C, hC, hvC⟩
    exact (mem_sdiff.mp (hCs_sub C (Finset.mem_filter.mp hC).1 hvC)).2 hvST
  have hdeg_Small : Small.card * (D * (D + 1)) ≤ ∑ v ∈ Small.biUnion id, G.degree v := by
    rw [Finset.sum_biUnion (hCs_disj.subset (Finset.filter_subset _ _))]
    calc Small.card * (D * (D + 1)) = ∑ _C ∈ Small, D * (D + 1) := by simp
      _ ≤ ∑ C ∈ Small, ∑ v ∈ C, G.degree v := Finset.sum_le_sum (fun C hC => by
          have hCge := hSmall_card_ge C hC
          have hCmem : C ∈ Cs := (Finset.mem_filter.mp hC).1
          calc D * (D + 1) ≤ D * C.card := Nat.mul_le_mul_left D hCge
            _ = ∑ _v ∈ C, D := by simp [mul_comm]
            _ = ∑ v ∈ C, G.degree v := (Finset.sum_congr rfl (hCs_deg C hCmem)).symm)
  have hdeg_ST : 2 * Small.card ≤ ∑ v ∈ S ∪ T, G.degree v := by
    have h1 : 2 * Small.card ≤ ∑ C ∈ Small, ((crossEdges G C S).card + (crossEdges G C T).card) := by
      calc 2 * Small.card = ∑ _C ∈ Small, 2 := by simp [mul_comm]
        _ ≤ ∑ C ∈ Small, ((crossEdges G C S).card + (crossEdges G C T).card) :=
            Finset.sum_le_sum (fun C hC => hb_ge2 C (Finset.mem_filter.mp hC).1)
    have h2 : ∑ C ∈ Small, ((crossEdges G C S).card + (crossEdges G C T).card) ≤
        ∑ C ∈ Cs, ((crossEdges G C S).card + (crossEdges G C T).card) :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have h3 : (crossEdges G S Y).card + (crossEdges G T Y).card ≤ ∑ v ∈ S ∪ T, G.degree v := by
      rw [Finset.sum_union hST, sum_degree_partition G S T hST, sum_degree_partition G T S hST.symm]
      have hY : Finset.univ \ (T ∪ S) = Y := by simp [Y, Finset.union_comm]
      rw [hY]; dsimp only [Y]; omega
    rw [Finset.sum_add_distrib] at h1
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h2
    omega
  have htot : ∑ v ∈ (S ∪ T) ∪ Small.biUnion id, G.degree v ≤ 2 * G.edgeSet.ncard := by
    have hhand : ∑ v : Fin N, G.degree v = 2 * G.edgeSet.ncard := by
      rw [G.sum_degrees_eq_twice_card_edges, ← Set.ncard_coe_finset, G.coe_edgeFinset]
    rw [← hhand]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [Finset.sum_union hdisj_STY] at htot
  dsimp only [D] at hdeg_Small ⊢
  nlinarith only [hdeg_Small, hdeg_ST, htot]
theorem lovasz_even_D_dichotomy_symm {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α β : ℕ) (hα1 : 1 ≤ α) (hβ1 : 1 ≤ β) (hα_odd : Odd α) (hβ_odd : Odd β)
    (hdeg : ∀ v : Fin N, G.degree v ≤ α + β)
    (hnoCol : ¬ HasABColoring G α β) :
    (∃ C : G.ConnectedComponent, IsOddDRegComp G (α + β) C) ∨
    (α ≠ β ∧ ∃ k : ℕ, α + β ≤ (max α β - min α β) * k ∧ k * ((α + β) * (α + β + 1) + 2) ≤ 2 * G.edgeSet.ncard) := by
  by_cases hle : α ≤ β
  · rcases lovasz_even_D_dichotomy G α β hα1 hβ1 hα_odd hβ_odd hle hdeg hnoCol with h1 | ⟨hlt, k, hk1, hk2⟩
    · exact Or.inl h1
    · right; refine ⟨by omega, k, ?_, hk2⟩
      rw [max_eq_right hle, min_eq_left hle]; exact hk1
  · have hle' : β ≤ α := by omega
    have hnoCol' : ¬ HasABColoring G β α := fun h => hnoCol ((hasABColoring_comm G α β).mpr h)
    rcases lovasz_even_D_dichotomy G β α hβ1 hα1 hβ_odd hα_odd hle' (fun v => by have := hdeg v; omega) hnoCol' with h1 | ⟨hlt, k, hk1, hk2⟩
    · left; rcases h1 with ⟨C, hC⟩; exact ⟨C, by rw [add_comm]; exact hC⟩
    · right; refine ⟨by omega, k, ?_, ?_⟩
      · rw [max_eq_left hle', min_eq_right hle', add_comm]; exact hk1
      · rw [add_comm α β]; exact hk2
theorem even_D_peel_decomposition {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α β : ℕ) (hα1 : 1 ≤ α) (hβ1 : 1 ≤ β) (hα_odd : Odd α) (hβ_odd : Odd β)
    (hdeg : ∀ v : Fin N, G.degree v ≤ α + β) :
    let IsoC := Finset.univ.filter (fun C : G.ConnectedComponent => IsOddDRegComp G (α + β) C)
    let H := compSubgraph G (Finset.univ \ IsoC)
    HasABColoring H α β ∨
      (α ≠ β ∧ ∃ k : ℕ, α + β ≤ (max α β - min α β) * k ∧ k * ((α + β) * (α + β + 1) + 2) ≤ 2 * H.edgeSet.ncard) := by
  classical
  intro IsoC H
  by_cases hcol : HasABColoring H α β
  · exact Or.inl hcol
  · right
    have hHdeg : ∀ v : Fin N, H.degree v ≤ α + β := fun v =>
      le_trans (Finset.card_le_card (fun w hw => by rw [mem_neighborFinset] at hw ⊢; exact (compSubgraph_le G _) hw)) (hdeg v)
    rcases lovasz_even_D_dichotomy_symm H α β hα1 hβ1 hα_odd hβ_odd hHdeg hcol with ⟨K, hK⟩ | hCaseA
    · exfalso
      obtain ⟨v, hv⟩ := K.exists_rep
      have hvK : v ∈ K.supp := by rw [ConnectedComponent.mem_supp_iff]; exact hv
      have hdegv : H.degree v = α + β := hK.2 v hvK
      have hv_pos : 0 < (H.neighborFinset v).card := by rw [H.card_neighborFinset_eq_degree]; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hv_pos
      have hv_notIso : G.connectedComponentMk v ∉ IsoC :=
        (Finset.mem_sdiff.mp ((mem_neighborFinset _ _ _).mp hw).2).2
      have hK_eq : K.supp = (G.connectedComponentMk v).supp := by
        ext z; simp only [ConnectedComponent.mem_supp_iff]
        constructor
        · intro hz; exact ConnectedComponent.eq.mpr ((ConnectedComponent.eq.mp (hz.trans hv.symm)).mono (compSubgraph_le G _))
        · intro hz
          obtain ⟨p⟩ := ConnectedComponent.eq.mp hz
          have hwalk : ∀ {a b : Fin N} (q : G.Walk a b), a ∈ K.supp → b ∈ K.supp := by
            intro a b q; induction q with
            | nil => exact id
            | @cons a b c hab _ ihq =>
              intro ha
              have h1 := hK.2 a ha; have h2 := hdeg a
              have hnb : H.neighborFinset a = G.neighborFinset a :=
                Finset.eq_of_subset_of_card_le
                  (fun y hy => by rw [mem_neighborFinset] at hy ⊢; exact (compSubgraph_le G _) hy)
                  (by rw [H.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree]; omega)
              have hab' : H.Adj a b := (mem_neighborFinset _ _ _).mp (hnb.symm ▸ (mem_neighborFinset _ _ _).mpr hab)
              exact ihq (by rw [ConnectedComponent.mem_supp_iff] at ha ⊢; exact (ConnectedComponent.eq.mpr hab'.reachable.symm).trans ha)
          have hz' := hwalk p.reverse hvK
          rw [ConnectedComponent.mem_supp_iff] at hz'; exact hz'
      apply hv_notIso
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK_eq ▸ hK.1, fun z hz => ?_⟩
      rw [← hK_eq] at hz
      have h1 := hK.2 z hz; have h2 := hdeg z
      have h3 : H.degree z ≤ G.degree z :=
        Finset.card_le_card (fun y hy => by rw [mem_neighborFinset] at hy ⊢; exact (compSubgraph_le G _) hy)
      omega
    · exact hCaseA
end GeneralLovaszParity
end Erdos561
end Mod12
section Mod13
namespace Erdos561
open SimpleGraph Finset
section GeneralLovaszPeel
open Classical
theorem compSubgraph_deleteVerts_no_oddDRegComp {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (D : ℕ) (hD : 1 ≤ D) (C : G.ConnectedComponent) (hC : IsOddDRegComp G D C)
    (U : Finset (Fin N)) (hU_ne : U.Nonempty) (hU_sub : ∀ u ∈ U, u ∈ C.supp) :
    ∀ K : (deleteVertsEdges (compSubgraph G {C}) U).ConnectedComponent,
      ¬ IsOddDRegComp (deleteVertsEdges (compSubgraph G {C}) U) D K := by
  intro K hK
  let GC := compSubgraph G {C}
  let G' := deleteVertsEdges GC U
  have hGC_deg : ∀ v ∈ C.supp, GC.degree v = D := by
    intro v hv
    have hnb : GC.neighborFinset v = G.neighborFinset v := by
      ext w; rw [mem_neighborFinset, mem_neighborFinset]
      simp only [GC, compSubgraph, Finset.mem_singleton]
      exact ⟨And.left, fun h => ⟨h, (ConnectedComponent.mem_supp_iff _ _).mp hv⟩⟩
    rw [← GC.card_neighborFinset_eq_degree, hnb, G.card_neighborFinset_eq_degree]
    exact hC.2 v hv
  obtain ⟨v, hv⟩ := K.exists_rep
  have hvK : v ∈ K.supp := by rw [ConnectedComponent.mem_supp_iff]; exact hv
  have hdegv : G'.degree v = D := hK.2 v hvK
  have hv_pos : 0 < (G'.neighborFinset v).card := by rw [G'.card_neighborFinset_eq_degree]; omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hv_pos
  have hvC : v ∈ C.supp := by
    have hadj := (mem_neighborFinset _ _ _).mp hw
    exact (ConnectedComponent.mem_supp_iff _ _).mpr (Finset.mem_singleton.mp hadj.1.2)
  obtain ⟨u, huU⟩ := hU_ne
  have huC : u ∈ C.supp := hU_sub u huU
  have hreach : G.Reachable v u :=
    ConnectedComponent.eq.mp (((ConnectedComponent.mem_supp_iff _ _).mp hvC).trans ((ConnectedComponent.mem_supp_iff _ _).mp huC).symm)
  obtain ⟨p⟩ := hreach
  have hwalk : ∀ {a b : Fin N} (q : G.Walk a b), a ∈ K.supp → a ∈ C.supp → b ∈ K.supp ∧ b ∈ C.supp := by
    intro a b q; induction q with
    | nil => exact fun h1 h2 => ⟨h1, h2⟩
    | @cons a b c hab _ ihq =>
      intro haK haC
      have ha_deg : G'.degree a = D := hK.2 a haK
      have ha_GC : GC.degree a = D := hGC_deg a haC
      have hnb : G'.neighborFinset a = GC.neighborFinset a :=
        Finset.eq_of_subset_of_card_le
          (fun y hy => by rw [mem_neighborFinset] at hy ⊢; exact (deleteVertsEdges_le GC U) hy)
          (by rw [G'.card_neighborFinset_eq_degree, GC.card_neighborFinset_eq_degree]; omega)
      have hab_GC : GC.Adj a b := ⟨hab, Finset.mem_singleton.mpr ((ConnectedComponent.mem_supp_iff _ _).mp haC)⟩
      have hab' : G'.Adj a b := (mem_neighborFinset _ _ _).mp (hnb.symm ▸ (mem_neighborFinset _ _ _).mpr hab_GC)
      have hbK : b ∈ K.supp := by
        rw [ConnectedComponent.mem_supp_iff] at haK ⊢
        exact (ConnectedComponent.eq.mpr hab'.reachable.symm).trans haK
      have hbC : b ∈ C.supp := by
        rw [ConnectedComponent.mem_supp_iff] at haC ⊢
        exact (ConnectedComponent.eq.mpr hab.reachable.symm).trans haC
      exact ihq hbK hbC
  have huK : u ∈ K.supp := (hwalk p hvK hvC).1
  have hdegu : G'.degree u = D := hK.2 u huK
  have hdegu0 : G'.degree u = 0 := by
    rw [← G'.card_neighborFinset_eq_degree, Finset.card_eq_zero]
    ext y; simp only [mem_neighborFinset, Finset.notMem_empty, iff_false]
    exact fun h => h.2.1 huU
  omega
theorem compSubgraph_deleteVerts_edges_le {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (D : ℕ) (C : G.ConnectedComponent) (hC_deg : ∀ v ∈ C.supp, G.degree v = D)
    (U : Finset (Fin N)) (hU_sub : U ⊆ C.supp.toFinset) :
    2 * (deleteVertsEdges (compSubgraph G {C}) U).edgeSet.ncard + 2 * U.card * D ≤
      D * C.supp.ncard + U.card * min (U.card - 1) D := by
  let GC := compSubgraph G {C}
  let G' := deleteVertsEdges GC U
  let V : Finset (Fin N) := C.supp.toFinset
  have hGC_deg : ∀ v ∈ V, GC.degree v = D := by
    intro v hv
    have hvC : v ∈ C.supp := Set.mem_toFinset.mp hv
    have hnb : GC.neighborFinset v = G.neighborFinset v := by
      ext w; rw [mem_neighborFinset, mem_neighborFinset]
      simp only [GC, compSubgraph, Finset.mem_singleton]
      exact ⟨And.left, fun h => ⟨h, (ConnectedComponent.mem_supp_iff _ _).mp hvC⟩⟩
    rw [← GC.card_neighborFinset_eq_degree, hnb, G.card_neighborFinset_eq_degree]
    exact hC_deg v hvC
  have hGC_adj_in : ∀ u v : Fin N, GC.Adj u v → u ∈ V ∧ v ∈ V := by
    intro u v h
    have hu : u ∈ C.supp := (ConnectedComponent.mem_supp_iff _ _).mpr (Finset.mem_singleton.mp h.2)
    have hv : v ∈ C.supp := by
      rw [ConnectedComponent.mem_supp_iff] at hu ⊢
      exact (ConnectedComponent.eq.mpr h.1.reachable.symm).trans hu
    exact ⟨Set.mem_toFinset.mpr hu, Set.mem_toFinset.mpr hv⟩
  have hhand : 2 * G'.edgeSet.ncard = ∑ v ∈ V \ U, G'.degree v := by
    have h1 := G'.sum_degrees_eq_twice_card_edges
    rw [← Set.ncard_coe_finset G'.edgeFinset, G'.coe_edgeFinset] at h1
    rw [← h1]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) (fun v _ hv_not => ?_)
    rw [← G'.card_neighborFinset_eq_degree, Finset.card_eq_zero]
    ext w; simp only [mem_neighborFinset, Finset.notMem_empty, iff_false]
    intro hadj
    exact hv_not (Finset.mem_sdiff.mpr ⟨(hGC_adj_in v w hadj.1).1, hadj.2.1⟩)
  have hdeg_split : ∀ v ∈ V \ U, G'.degree v + (U.filter (fun u => GC.Adj v u)).card = D := by
    intro v hv
    have hvV : v ∈ V := (Finset.mem_sdiff.mp hv).1
    have hvU : v ∉ U := (Finset.mem_sdiff.mp hv).2
    rw [← G'.card_neighborFinset_eq_degree, ← hGC_deg v hvV, ← GC.card_neighborFinset_eq_degree]
    have hdisj : Disjoint (G'.neighborFinset v) (U.filter (fun u => GC.Adj v u)) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      exact ((mem_neighborFinset _ _ _).mp h1).2.2 (Finset.mem_filter.mp h2).1
    have hunion : G'.neighborFinset v ∪ U.filter (fun u => GC.Adj v u) = GC.neighborFinset v := by
      ext w; simp only [Finset.mem_union, mem_neighborFinset, Finset.mem_filter]
      simp only [G', deleteVertsEdges]
      constructor
      · exact fun h => h.elim And.left And.right
      · intro h; by_cases hw : w ∈ U; exact Or.inr ⟨hw, h⟩; exact Or.inl ⟨h, hvU, hw⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hsum_V : ∑ v ∈ V \ U, G'.degree v + ∑ v ∈ V \ U, (U.filter (fun u => GC.Adj v u)).card = (V \ U).card * D := by
    rw [← Finset.sum_add_distrib]
    calc ∑ v ∈ V \ U, (G'.degree v + (U.filter (fun u => GC.Adj v u)).card)
        = ∑ _v ∈ V \ U, D := Finset.sum_congr rfl hdeg_split
      _ = (V \ U).card * D := by simp
  have hdouble : ∑ v ∈ V \ U, (U.filter (fun u => GC.Adj v u)).card =
      ∑ u ∈ U, ((V \ U).filter (fun v => GC.Adj u v)).card := by
    have h1 := card_crossEdges_eq_sum GC (V \ U) U
    have h2 := card_crossEdges_eq_sum GC U (V \ U)
    have h3 := crossEdges_symm GC (V \ U) U
    omega
  have hu_split : ∀ u ∈ U, ((V \ U).filter (fun v => GC.Adj u v)).card + (U.filter (fun v => GC.Adj u v)).card = D := by
    intro u hu
    rw [← hGC_deg u (hU_sub hu), ← GC.card_neighborFinset_eq_degree]
    have hdisj : Disjoint ((V \ U).filter (fun v => GC.Adj u v)) (U.filter (fun v => GC.Adj u v)) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
    have hunion : (V \ U).filter (fun v => GC.Adj u v) ∪ U.filter (fun v => GC.Adj u v) = GC.neighborFinset u := by
      ext w; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, mem_neighborFinset]
      constructor
      · exact fun h => h.elim And.right And.right
      · intro h; by_cases hw : w ∈ U; exact Or.inr ⟨hw, h⟩; exact Or.inl ⟨⟨(hGC_adj_in u w h).2, hw⟩, h⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hsum_U : ∑ u ∈ U, ((V \ U).filter (fun v => GC.Adj u v)).card + ∑ u ∈ U, (U.filter (fun v => GC.Adj u v)).card = U.card * D := by
    rw [← Finset.sum_add_distrib]
    calc ∑ u ∈ U, (((V \ U).filter (fun v => GC.Adj u v)).card + (U.filter (fun v => GC.Adj u v)).card)
        = ∑ _u ∈ U, D := Finset.sum_congr rfl hu_split
      _ = U.card * D := by simp
  have hU_internal : ∑ u ∈ U, (U.filter (fun v => GC.Adj u v)).card ≤ U.card * min (U.card - 1) D := by
    calc ∑ u ∈ U, (U.filter (fun v => GC.Adj u v)).card
        ≤ ∑ _u ∈ U, min (U.card - 1) D := Finset.sum_le_sum (fun u hu => by
          apply le_min
          · have hsub : U.filter (fun v => GC.Adj u v) ⊆ U.erase u := fun v hv =>
              Finset.mem_erase.mpr ⟨(GC.ne_of_adj (Finset.mem_filter.mp hv).2).symm, (Finset.mem_filter.mp hv).1⟩
            have h1 := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem hu] at h1; exact h1
          · have hsub : U.filter (fun v => GC.Adj u v) ⊆ GC.neighborFinset u := fun v hv =>
              (mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hv).2
            have h1 := Finset.card_le_card hsub
            rw [GC.card_neighborFinset_eq_degree, hGC_deg u (hU_sub hu)] at h1; exact h1)
      _ = U.card * min (U.card - 1) D := by simp
  have hcard_sdiff : (V \ U).card + U.card = V.card := Finset.card_sdiff_add_card_eq_card hU_sub
  have hV_card : V.card = C.supp.ncard := (Set.ncard_eq_toFinset_card' C.supp).symm
  have hmul_sdiff : (V \ U).card * D + U.card * D = D * C.supp.ncard := by
    rw [← add_mul, hcard_sdiff, hV_card, mul_comm]
  have h2UD : 2 * U.card * D = U.card * D + U.card * D := by ring
  rw [← hhand] at hsum_V
  have hG'_eq : G'.edgeSet.ncard = (deleteVertsEdges (compSubgraph G {C}) U).edgeSet.ncard := rfl
  omega
theorem exists_peel_coloring_of_oddDRegComp {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α β k : ℕ) (hα1 : 1 ≤ α) (hβ1 : 1 ≤ β) (hα_odd : Odd α) (hβ_odd : Odd β)
    (C : G.ConnectedComponent) (hC : IsOddDRegComp G (α + β) C)
    (hk1 : 1 ≤ k) (hk_le : k ≤ C.supp.ncard)
    (hcrit : α = β ∨ ∀ m : ℕ, α + β ≤ (max α β - min α β) * m →
      (α + β) * C.supp.ncard + k * min (k - 1) (α + β) <
        2 * k * (α + β) + m * ((α + β) * (α + β + 1) + 2)) :
    ∃ U : Finset (Fin N), U ⊆ C.supp.toFinset ∧ U.card = k ∧
      HasABColoring (deleteVertsEdges (compSubgraph G {C}) U) α β := by
  have hk' : k ≤ C.supp.toFinset.card := by rwa [← Set.ncard_eq_toFinset_card']
  obtain ⟨U, hU_sub, hU_card⟩ := Finset.exists_subset_card_eq hk'
  refine ⟨U, hU_sub, hU_card, ?_⟩
  by_contra hnoCol
  have hG'_deg : ∀ v : Fin N, (deleteVertsEdges (compSubgraph G {C}) U).degree v ≤ α + β := by
    intro v
    have h1 := deleteVertsEdges_degree_le (compSubgraph G {C}) U v
    by_cases hvC : v ∈ C.supp
    · have hnb : (compSubgraph G {C}).neighborFinset v = G.neighborFinset v := by
        ext w; rw [mem_neighborFinset, mem_neighborFinset]
        simp only [compSubgraph, Finset.mem_singleton]
        exact ⟨And.left, fun h => ⟨h, (ConnectedComponent.mem_supp_iff _ _).mp hvC⟩⟩
      rw [← (compSubgraph G {C}).card_neighborFinset_eq_degree, hnb, G.card_neighborFinset_eq_degree] at h1
      have := hC.2 v hvC; omega
    · have h0 : (compSubgraph G {C}).degree v = 0 := by
        rw [← (compSubgraph G {C}).card_neighborFinset_eq_degree, Finset.card_eq_zero]
        ext w; simp only [mem_neighborFinset, Finset.notMem_empty, iff_false]
        exact fun h => hvC ((ConnectedComponent.mem_supp_iff _ _).mpr (Finset.mem_singleton.mp h.2))
      omega
  rcases lovasz_even_D_dichotomy_symm (deleteVertsEdges (compSubgraph G {C}) U) α β
      hα1 hβ1 hα_odd hβ_odd hG'_deg hnoCol with ⟨K, hK⟩ | ⟨hne, m, hm1, hm2⟩
  · exact compSubgraph_deleteVerts_no_oddDRegComp G (α + β) (by omega) C hC U
      (Finset.card_pos.mp (by omega)) (fun u hu => Set.mem_toFinset.mp (hU_sub hu)) K hK
  · rcases hcrit with heq | hlt
    · exact hne heq
    · have hbound := compSubgraph_deleteVerts_edges_le G (α + β) C hC.2 U hU_sub
      rw [hU_card] at hbound
      have hlt' := hlt m hm1
      omega
theorem even_D_peel_strategy1_contradiction {N s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (G : SimpleGraph (Fin N)) (n : Fin s → ℕ) (m : Fin t → ℕ)
    (hn0 : 2 ≤ n ⟨0, hs⟩) (hm0 : 2 ≤ m ⟨0, ht⟩)
    (IsoC I : Finset G.ConnectedComponent) (hI_sub : I ⊆ IsoC)
    (hHcol : HasABColoring (compSubgraph G (Finset.univ \ IsoC)) (n ⟨0, hs⟩ - 1) (m ⟨0, ht⟩ - 1))
    (capR capB : G.ConnectedComponent → ℕ)
    (hR_spec : ∀ C ∈ I,
      capR C = C.supp.ncard / (n ⟨0, hs⟩ + 1) ∨
      ∃ U : Finset (Fin N), U ⊆ C.supp.toFinset ∧ U.card = capR C ∧
        HasABColoring (deleteVertsEdges (compSubgraph G {C}) U) (n ⟨0, hs⟩ - 1) (m ⟨0, ht⟩ - 1))
    (hB_spec : ∀ C ∈ IsoC \ I,
      capB C = C.supp.ncard / (m ⟨0, ht⟩ + 1) ∨
      ∃ U : Finset (Fin N), U ⊆ C.supp.toFinset ∧ U.card = capB C ∧
        HasABColoring (deleteVertsEdges (compSubgraph G {C}) U) (n ⟨0, hs⟩ - 1) (m ⟨0, ht⟩ - 1))
    (hcapR : ∑ C ∈ I, capR C < (Finset.univ.filter (fun i : Fin s => n i = n ⟨0, hs⟩)).card)
    (hcapB : ∑ C ∈ IsoC \ I, capB C < (Finset.univ.filter (fun j : Fin t => m j = m ⟨0, ht⟩)).card) :
    ¬ Arrows G (starForest s n) (starForest t m) := by
  obtain ⟨R_H, hRH_le, hRH_deg, hBH_deg⟩ := hHcol
  have hcomp_R : ∀ C : G.ConnectedComponent,
      ∃ (RC : SimpleGraph (Fin N)),
        RC ≤ compSubgraph G {C} ∧
        (C ∈ I → (∀ v : Fin N, (compSubgraph G {C} \ RC).degree v ≤ m ⟨0, ht⟩ - 1) ∧
          (capR C = C.supp.ncard / (n ⟨0, hs⟩ + 1) ∨
           ∃ U : Finset (Fin N), U ⊆ C.supp.toFinset ∧ U.card = capR C ∧
             ∀ v : Fin N, (deleteVertsEdges RC U).degree v ≤ n ⟨0, hs⟩ - 1)) ∧
        (C ∈ IsoC \ I → (∀ v : Fin N, RC.degree v ≤ n ⟨0, hs⟩ - 1) ∧
          (capB C = C.supp.ncard / (m ⟨0, ht⟩ + 1) ∨
           ∃ U : Finset (Fin N), U ⊆ C.supp.toFinset ∧ U.card = capB C ∧
             ∀ v : Fin N, (deleteVertsEdges (compSubgraph G {C} \ RC) U).degree v ≤ m ⟨0, ht⟩ - 1)) ∧
        (C ∉ IsoC → RC = compSubgraph G {C} ⊓ R_H) := by
    intro C
    by_cases hCI : C ∈ I
    · rcases hR_spec C hCI with hmono | ⟨U, hU_sub, hU_card, R', hR'_le, hR'_deg, hB'_deg⟩
      · refine ⟨compSubgraph G {C}, le_rfl, fun _ => ⟨fun v => ?_, Or.inl hmono⟩,
          fun h => absurd hCI (Finset.mem_sdiff.mp h).2, fun h => absurd (hI_sub hCI) h⟩
        have h0 : (compSubgraph G {C} \ compSubgraph G {C}).degree v = 0 := by
          rw [← (compSubgraph G {C} \ compSubgraph G {C}).card_neighborFinset_eq_degree, Finset.card_eq_zero]
          ext w; simp
        omega
      · let IncU : SimpleGraph (Fin N) :=
          { Adj := fun x y => (compSubgraph G {C}).Adj x y ∧ (x ∈ U ∨ y ∈ U)
            symm := ⟨fun _ _ ⟨h, hu⟩ => ⟨h.symm, hu.symm⟩⟩
            loopless := ⟨fun x ⟨h, _⟩ => (compSubgraph G {C}).loopless.irrefl x h⟩ }
        refine ⟨R' ⊔ IncU, sup_le (le_trans hR'_le (deleteVertsEdges_le _ _)) (fun _ _ h => h.1),
          fun _ => ⟨fun v => ?_, Or.inr ⟨U, hU_sub, hU_card, fun v => ?_⟩⟩,
          fun h => absurd hCI (Finset.mem_sdiff.mp h).2, fun h => absurd (hI_sub hCI) h⟩
        · refine le_trans ?_ (hB'_deg v)
          rw [← (compSubgraph G {C} \ (R' ⊔ IncU)).card_neighborFinset_eq_degree,
              ← (deleteVertsEdges (compSubgraph G {C}) U \ R').card_neighborFinset_eq_degree]
          refine Finset.card_le_card (fun w hw => ?_)
          rw [mem_neighborFinset] at hw ⊢
          exact ⟨⟨hw.1, fun hvU => hw.2 (Or.inr ⟨hw.1, Or.inl hvU⟩),
            fun hwU => hw.2 (Or.inr ⟨hw.1, Or.inr hwU⟩)⟩, fun hR' => hw.2 (Or.inl hR')⟩
        · have hsub : (deleteVertsEdges (R' ⊔ IncU) U).neighborFinset v ⊆ R'.neighborFinset v := by
            intro w hw; rw [mem_neighborFinset] at hw ⊢
            rcases hw.1 with hR' | hInc
            · exact hR'
            · rcases hInc.2 with hvU | hwU
              · exact absurd hvU hw.2.1
              · exact absurd hwU hw.2.2
          have hcard := Finset.card_le_card hsub
          rw [(deleteVertsEdges (R' ⊔ IncU) U).card_neighborFinset_eq_degree, R'.card_neighborFinset_eq_degree] at hcard
          exact le_trans hcard (hR'_deg v)
    · by_cases hCIso : C ∈ IsoC
      · have hCJ : C ∈ IsoC \ I := Finset.mem_sdiff.mpr ⟨hCIso, hCI⟩
        rcases hB_spec C hCJ with hmono | ⟨U, hU_sub, hU_card, R', hR'_le, hR'_deg, hB'_deg⟩
        · refine ⟨⊥, bot_le, fun h => absurd h hCI, fun _ => ⟨fun v => by simp, Or.inl hmono⟩,
            fun h => absurd hCIso h⟩
        · refine ⟨R', le_trans hR'_le (deleteVertsEdges_le _ _), fun h => absurd h hCI,
            fun _ => ⟨hR'_deg, Or.inr ⟨U, hU_sub, hU_card, fun v => ?_⟩⟩, fun h => absurd hCIso h⟩
          have hsub : (deleteVertsEdges (compSubgraph G {C} \ R') U).neighborFinset v ⊆
              (deleteVertsEdges (compSubgraph G {C}) U \ R').neighborFinset v := by
            intro w hw; rw [mem_neighborFinset] at hw ⊢
            exact ⟨⟨hw.1.1, hw.2.1, hw.2.2⟩, hw.1.2⟩
          have hcard := Finset.card_le_card hsub
          rw [(deleteVertsEdges (compSubgraph G {C} \ R') U).card_neighborFinset_eq_degree,
              (deleteVertsEdges (compSubgraph G {C}) U \ R').card_neighborFinset_eq_degree] at hcard
          exact le_trans hcard (hB'_deg v)
      · exact ⟨compSubgraph G {C} ⊓ R_H, inf_le_left, fun h => absurd (hI_sub h) hCIso,
          fun h => absurd (Finset.mem_sdiff.mp h).1 hCIso, fun _ => rfl⟩
  choose RC hRC_le hRC_I hRC_J hRC_H using hcomp_R
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => (RC (G.connectedComponentMk x)).Adj x y
      symm := ⟨fun x y h => by
        have hG : G.Adj x y := (hRC_le _ h).1
        have hcomp : G.connectedComponentMk y = G.connectedComponentMk x := ConnectedComponent.eq.mpr hG.reachable.symm
        rw [hcomp]; exact (RC _).adj_symm h⟩
      loopless := ⟨fun x h => (RC _).loopless.irrefl x h⟩ }
  have hRle : R ≤ G := fun x y h => (hRC_le _ h).1
  have hcount_stars : ∀ {r d : ℕ} (seq : Fin r → ℕ) (hd : 1 ≤ d)
      (F : SimpleGraph (Fin N)) (hFle : F ≤ G)
      (S : Finset G.ConnectedComponent) (cap : G.ConnectedComponent → ℕ)
      (hF_out : ∀ C ∉ S, ∀ v ∈ C.supp, F.degree v ≤ d - 1)
      (hF_in : ∀ C ∈ S, cap C = C.supp.ncard / (d + 1) ∨
        ∃ U : Finset (Fin N), U ⊆ C.supp.toFinset ∧ U.card = cap C ∧
          ∀ v ∈ C.supp, (deleteVertsEdges F U).degree v ≤ d - 1),
      (starForest r seq).IsContained F →
      (Finset.univ.filter (fun i : Fin r => seq i = d)).card ≤ ∑ C ∈ S, cap C := by
    intro r d seq hd F hFle S cap hF_out hF_in ⟨c⟩
    let Top := Finset.univ.filter (fun i : Fin r => seq i = d)
    let compOf : Fin r → G.ConnectedComponent := fun i => G.connectedComponentMk (c ⟨i, 0⟩)
    have hTop_in_S : ∀ i ∈ Top, compOf i ∈ S := by
      intro i hi
      have hdi : seq i = d := (Finset.mem_filter.mp hi).2
      by_contra hnotS
      have hsub : (Finset.univ : Finset (Fin (seq i))).image (fun l => c ⟨i, l.succ⟩) ⊆ F.neighborFinset (c ⟨i, 0⟩) := by
        intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
        exact (mem_neighborFinset _ _ _).mpr (c.toHom.map_rel (starForest_adj_center_leaf i l))
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective] at hcard
      · simp only [Finset.card_univ, Fintype.card_fin, F.card_neighborFinset_eq_degree] at hcard
        have := hF_out (compOf i) hnotS (c ⟨i, 0⟩) ((ConnectedComponent.mem_supp_iff _ _).mpr rfl)
        omega
      · intro l₁ l₂ h; exact Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
    have hcapC : ∀ C ∈ S, (Top.filter (fun i => compOf i = C)).card ≤ cap C := by
      intro C hC
      let S_C := Top.filter (fun i => compOf i = C)
      rcases hF_in C hC with hmono | ⟨U, _, hU_card, hFU_deg⟩
      · rw [hmono]
        let Dom : Finset (Σ i : Fin r, Fin (seq i + 1)) := S_C.sigma (fun _ => Finset.univ)
        have hsub : Dom.image c ⊆ C.supp.toFinset := by
          intro v hv; rcases Finset.mem_image.mp hv with ⟨⟨i, k⟩, hx, rfl⟩
          have hiC : compOf i = C := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).1).2
          rw [Set.mem_toFinset, ConnectedComponent.mem_supp_iff, ← hiC]
          by_cases hk0 : k.val = 0
          · have hk : k = 0 := Fin.ext hk0; subst hk; rfl
          · have hadj := c.toHom.map_rel (starForest_adj_center_leaf i ⟨k.val - 1, by have := k.isLt; omega⟩)
            have hsucc : (⟨k.val - 1, by have := k.isLt; omega⟩ : Fin (seq i)).succ = k := Fin.ext (by dsimp; omega)
            rw [hsucc] at hadj
            exact ConnectedComponent.eq.mpr (hFle hadj).reachable.symm
        have h1 := Finset.card_le_card hsub
        have hinj : Function.Injective (fun x : Σ i : Fin r, Fin (seq i + 1) => c x) := fun x y h => c.injective h
        rw [Finset.card_image_of_injective _ hinj, Finset.card_sigma, ← Set.ncard_eq_toFinset_card'] at h1
        have hsum : ∑ i ∈ S_C, (Finset.univ : Finset (Fin (seq i + 1))).card = S_C.card * (d + 1) := by
          calc ∑ i ∈ S_C, (Finset.univ : Finset (Fin (seq i + 1))).card
              = ∑ i ∈ S_C, (seq i + 1) := by simp
            _ = ∑ _i ∈ S_C, (d + 1) := Finset.sum_congr rfl (fun i hi => by
                have := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2; omega)
            _ = S_C.card * (d + 1) := by simp
        rw [hsum] at h1
        exact (Nat.le_div_iff_mul_le (by omega)).mpr h1
      ·
        have hhit : ∀ i ∈ S_C, ∃ k : Fin (seq i + 1), c ⟨i, k⟩ ∈ U := by
          intro i hi
          have hiTop : i ∈ Top := (Finset.mem_filter.mp hi).1
          have hdi : seq i = d := (Finset.mem_filter.mp hiTop).2
          have hiC : compOf i = C := (Finset.mem_filter.mp hi).2
          by_contra hno; push Not at hno
          have hsub : (Finset.univ : Finset (Fin (seq i))).image (fun l => c ⟨i, l.succ⟩) ⊆
              (deleteVertsEdges F U).neighborFinset (c ⟨i, 0⟩) := by
            intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
            exact (mem_neighborFinset _ _ _).mpr ⟨c.toHom.map_rel (starForest_adj_center_leaf i l), hno 0, hno l.succ⟩
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective] at hcard
          · simp only [Finset.card_univ, Fintype.card_fin, (deleteVertsEdges F U).card_neighborFinset_eq_degree] at hcard
            have := hFU_deg (c ⟨i, 0⟩) ((ConnectedComponent.mem_supp_iff _ _).mpr hiC)
            omega
          · intro l₁ l₂ h; exact Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
        choose kOf hkOf using hhit
        have hinj : Set.InjOn (fun i => if h : i ∈ S_C then c ⟨i, kOf i h⟩ else c ⟨i, 0⟩) S_C := by
          intro i₁ h1 i₂ h2 heq
          have h1' : i₁ ∈ S_C := h1; have h2' : i₂ ∈ S_C := h2
          simp only [dif_pos h1', dif_pos h2'] at heq
          exact congrArg Sigma.fst (c.injective heq)
        have him : S_C.image (fun i => if h : i ∈ S_C then c ⟨i, kOf i h⟩ else c ⟨i, 0⟩) ⊆ U := by
          intro v hv; rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
          simp only [dif_pos hi]; exact hkOf i hi
        have h1 := Finset.card_le_card him
        rw [Finset.card_image_of_injOn hinj, hU_card] at h1; exact h1
    have hpart : Top.card = ∑ C ∈ S, (Top.filter (fun i => compOf i = C)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext i; simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun hi => ⟨compOf i, hTop_in_S i hi, hi, rfl⟩, fun ⟨_, _, hi, _⟩ => hi⟩
      · intro C₁ _ C₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro i h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart]; exact Finset.sum_le_sum hcapC
  have hR_nb : ∀ C (v : Fin N), v ∈ C.supp → R.neighborFinset v = (RC C).neighborFinset v := by
    intro C v hv; ext w; simp only [mem_neighborFinset, R]
    rw [(ConnectedComponent.mem_supp_iff _ _).mp hv]
  have hB_nb : ∀ C (v : Fin N), v ∈ C.supp → (G \ R).neighborFinset v = (compSubgraph G {C} \ RC C).neighborFinset v := by
    intro C v hv; ext w; rw [mem_neighborFinset, mem_neighborFinset]
    simp only [sdiff_adj, R, compSubgraph, Finset.mem_singleton]
    have hvC : G.connectedComponentMk v = C := (ConnectedComponent.mem_supp_iff _ _).mp hv
    rw [hvC]; exact ⟨fun ⟨hG, hnot⟩ => ⟨⟨hG, rfl⟩, hnot⟩, fun ⟨⟨hG, _⟩, hnot⟩ => ⟨hG, hnot⟩⟩
  intro hArr
  rcases hArr R hRle with hred | hblue
  · have h1 := hcount_stars (d := n ⟨0, hs⟩) n (by omega) R hRle I capR
      (fun C hnotI v hv => by
        rw [← R.card_neighborFinset_eq_degree, hR_nb C v hv, (RC C).card_neighborFinset_eq_degree]
        by_cases hCIso : C ∈ IsoC
        · exact (hRC_J C (Finset.mem_sdiff.mpr ⟨hCIso, hnotI⟩)).1 v
        · refine le_trans ?_ (hRH_deg v)
          rw [← (RC C).card_neighborFinset_eq_degree, ← R_H.card_neighborFinset_eq_degree]
          exact Finset.card_le_card (fun w hw => by
            rw [mem_neighborFinset] at hw ⊢; rw [hRC_H C hCIso] at hw; exact hw.2))
      (fun C hCI => by
        rcases (hRC_I C hCI).2 with hmono | ⟨U, hU_sub, hU_card, hdegU⟩
        · exact Or.inl hmono
        · refine Or.inr ⟨U, hU_sub, hU_card, fun v hv => ?_⟩
          have hnb : (deleteVertsEdges R U).neighborFinset v = (deleteVertsEdges (RC C) U).neighborFinset v := by
            ext w; rw [mem_neighborFinset, mem_neighborFinset]
            simp only [deleteVertsEdges, R, (ConnectedComponent.mem_supp_iff _ _).mp hv]
          rw [← (deleteVertsEdges R U).card_neighborFinset_eq_degree, hnb, (deleteVertsEdges (RC C) U).card_neighborFinset_eq_degree]
          exact hdegU v)
      hred
    omega
  · have h1 := hcount_stars (d := m ⟨0, ht⟩) m (by omega) (G \ R) sdiff_le (IsoC \ I) capB
      (fun C hnotJ v hv => by
        by_cases hCI : C ∈ I
        · refine le_trans ?_ ((hRC_I C hCI).1 v)
          rw [← (G \ R).card_neighborFinset_eq_degree, ← (compSubgraph G {C} \ RC C).card_neighborFinset_eq_degree]
          exact Finset.card_le_card (fun w hw => by
            rw [mem_neighborFinset] at hw ⊢
            have hvC : G.connectedComponentMk v = C := (ConnectedComponent.mem_supp_iff _ _).mp hv
            exact ⟨⟨hw.1, Finset.mem_singleton.mpr hvC⟩, by simpa [R, hvC] using hw.2⟩)
        · have hnotIso : C ∉ IsoC := fun h => hnotJ (Finset.mem_sdiff.mpr ⟨h, hCI⟩)
          refine le_trans ?_ (hBH_deg v)
          rw [← (G \ R).card_neighborFinset_eq_degree, ← (compSubgraph G (Finset.univ \ IsoC) \ R_H).card_neighborFinset_eq_degree]
          exact Finset.card_le_card (fun w hw => by
            rw [mem_neighborFinset] at hw ⊢
            have hvC : G.connectedComponentMk v = C := (ConnectedComponent.mem_supp_iff _ _).mp hv
            refine ⟨⟨hw.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvC ▸ hnotIso⟩⟩, fun hRH => hw.2 ?_⟩
            show (RC (G.connectedComponentMk v)).Adj v w
            rw [hvC, hRC_H C hnotIso]
            exact ⟨⟨hw.1, Finset.mem_singleton.mpr hvC⟩, hRH⟩))
      (fun C hCJ => by
        rcases (hRC_J C hCJ).2 with hmono | ⟨U, hU_sub, hU_card, hdegU⟩
        · exact Or.inl hmono
        · refine Or.inr ⟨U, hU_sub, hU_card, fun v hv => ?_⟩
          have hnb : (deleteVertsEdges (G \ R) U).neighborFinset v =
              (deleteVertsEdges (compSubgraph G {C} \ RC C) U).neighborFinset v := by
            ext w; rw [mem_neighborFinset, mem_neighborFinset]
            simp only [deleteVertsEdges, sdiff_adj, R, compSubgraph, Finset.mem_singleton]
            rw [(ConnectedComponent.mem_supp_iff _ _).mp hv]
            exact ⟨fun ⟨⟨hG, hnot⟩, h1, h2⟩ => ⟨⟨⟨hG, rfl⟩, hnot⟩, h1, h2⟩,
              fun ⟨⟨⟨hG, _⟩, hnot⟩, h1, h2⟩ => ⟨⟨hG, hnot⟩, h1, h2⟩⟩
          rw [← (deleteVertsEdges (G \ R) U).card_neighborFinset_eq_degree, hnb,
              (deleteVertsEdges (compSubgraph G {C} \ RC C) U).card_neighborFinset_eq_degree]
          exact hdegU v)
      hblue
    omega
end GeneralLovaszPeel
end Erdos561
end Mod13
section Mod14
namespace Erdos561
open SimpleGraph Finset
lemma targetL_zero_swap {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (a : Fin s → ℕ) (b : Fin t → ℕ) :
    targetL s t a b 0 = targetL t s b a 0 := by
  unfold targetL
  have hcomm : s + t = t + s := add_comm s t
  rw [hcomm]
  refine Finset.sum_congr rfl (fun k hk => ?_); rw [Finset.mem_Icc] at hk
  apply le_antisymm
  · obtain ⟨i, j, hij, heq⟩ := ell_achieved hs ht (n := a) (m := b) (k := k) hk.1 (by omega)
    rw [heq]; have := le_ell_of_add (s := t) (t := s) (n := b) (m := a) (k := k) j i (by omega); omega
  · obtain ⟨j, i, hij, heq⟩ := ell_achieved ht hs (n := b) (m := a) (k := k) hk.1 hk.2
    rw [heq]; have := le_ell_of_add (s := s) (t := t) (n := a) (m := b) (k := k) i j (by omega); omega
end Erdos561
end Mod14
