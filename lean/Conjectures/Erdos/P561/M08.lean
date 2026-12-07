import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Conjectures.Erdos.P561.M01
import Conjectures.Erdos.P561.M05
import Conjectures.Erdos.P561.M07
/- Adapted from github.com/rleshner/erdos-561 (1abd4cd12c3782d22916dbf41f4dfaf26c8f4cbc), MIT License, Copyright (c) 2026 Robert Leshner. -/
section Mod27
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
structure OddDegDComp {N : ℕ} (G : SimpleGraph (Fin N)) (D : ℕ) (K : Finset (Fin N)) : Prop where
  hconn : IsConnOn G K
  hodd : Odd K.card
  hge : D + 1 ≤ K.card
  hge_odd : Odd D → D + 2 ≤ K.card
  hdeg_G : ∀ v ∈ K, G.degree v = D
  hb_le : bdryDef G D K ≤ D - 2
  hb_par : (D - bdryDef G D K) % 2 = 0
lemma oddDegDComp_card_eq {N D : ℕ} {G : SimpleGraph (Fin N)} {K : Finset (Fin N)}
    (hK : OddDegDComp G D K) : K.card = 2 * ((K.card - 1) / 2) + 1 := by
  rcases hK.hodd with ⟨w, hw⟩; omega
lemma oddDegDComp_edges {N D : ℕ} {G : SimpleGraph (Fin N)} {K : Finset (Fin N)}
    (hK : OddDegDComp G D K) :
    (inducedOn G K).edgeSet.ncard = D * ((K.card - 1) / 2) + (D - bdryDef G D K) / 2 := by
  have h2 := inducedOn_twice_edges G K
  have hdeg_le : ∀ v ∈ K, degIn G K v ≤ D := fun v hv => by
    have hle : degIn G K v ≤ G.degree v := by
      rw [← G.card_neighborFinset_eq_degree]; unfold degIn
      exact Finset.card_le_card (fun w hw => by rw [mem_neighborFinset]; exact (Finset.mem_filter.mp hw).2)
    rw [hK.hdeg_G v hv] at hle; exact hle
  have hsum : ∑ v ∈ K, degIn G K v + bdryDef G D K = D * K.card := by
    unfold bdryDef
    rw [← Finset.sum_add_distrib]
    calc ∑ v ∈ K, (degIn G K v + (D - degIn G K v)) = ∑ _v ∈ K, D :=
          Finset.sum_congr rfl (fun v hv => by have := hdeg_le v hv; omega)
      _ = D * K.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hcard := oddDegDComp_card_eq hK
  rw [hcard] at hsum
  have hpar := hK.hb_par
  have hble := hK.hb_le
  have hmul : D * (2 * ((K.card - 1) / 2) + 1) = 2 * (D * ((K.card - 1) / 2)) + D := by ring
  omega
lemma inducedOn_delIntEdges_of_disjoint {N : ℕ} (G : SimpleGraph (Fin N))
    {K₁ K₂ : Finset (Fin N)} (hd : Disjoint K₁ K₂) :
    inducedOn (delIntEdges G K₁) K₂ = inducedOn G K₂ := by
  ext u v
  simp only [inducedOn_adj, delIntEdges_adj]
  refine ⟨fun ⟨hu, hv, hG, _⟩ => ⟨hu, hv, hG⟩, fun ⟨hu, hv, hG⟩ => ⟨hu, hv, hG, ?_⟩⟩
  rintro ⟨hu1, _⟩
  exact Finset.disjoint_left.mp hd hu1 hu
lemma delIntEdgesList_edges_sum {N : ℕ} (G : SimpleGraph (Fin N))
    (Ks : List (Finset (Fin N))) (hdisj : Ks.Pairwise Disjoint) :
    G.edgeSet.ncard = (Ks.map (fun K => (inducedOn G K).edgeSet.ncard)).sum +
      (delIntEdgesList G Ks).edgeSet.ncard := by
  induction Ks generalizing G with
  | nil => simp [delIntEdgesList]
  | cons K L ih =>
    rw [List.pairwise_cons] at hdisj
    have hstep := delIntEdges_edges G K
    have hih := ih (delIntEdges G K) hdisj.2
    have hmap : L.map (fun C => (inducedOn (delIntEdges G K) C).edgeSet.ncard) =
        L.map (fun C => (inducedOn G C).edgeSet.ncard) :=
      List.map_congr_left (fun C hC => by rw [inducedOn_delIntEdges_of_disjoint G (hdisj.1 C hC)])
    rw [hmap] at hih
    simp only [delIntEdgesList, List.map_cons, List.sum_cons]
    omega
lemma delIntEdgesList_le_delIntEdges_mem {N : ℕ} (G : SimpleGraph (Fin N))
    (Ks : List (Finset (Fin N))) {K : Finset (Fin N)} (hK : K ∈ Ks) :
    delIntEdgesList G Ks ≤ delIntEdges G K := by
  induction Ks generalizing G with
  | nil => cases hK
  | cons K' L ih =>
    simp only [delIntEdgesList]
    rcases List.mem_cons.mp hK with rfl | hmem
    · exact delIntEdgesList_le (delIntEdges G K) L
    · exact le_trans (ih (delIntEdges G K') hmem) (fun u v h => by
        rw [delIntEdges_adj] at h ⊢; exact ⟨(delIntEdges_le G K') h.1, h.2⟩)
lemma delIntEdgesList_deg_le_bdry {N D : ℕ} {G : SimpleGraph (Fin N)}
    (Ks : List (Finset (Fin N))) {K : Finset (Fin N)} (hK : K ∈ Ks)
    (hdegG : ∀ v ∈ K, G.degree v = D) {v : Fin N} (hv : v ∈ K) :
    (delIntEdgesList G Ks).degree v ≤ bdryDef G D K := by
  have hle1 : (delIntEdgesList G Ks).degree v ≤ (delIntEdges G K).degree v := by
    rw [← (delIntEdgesList G Ks).card_neighborFinset_eq_degree, ← (delIntEdges G K).card_neighborFinset_eq_degree]
    exact Finset.card_le_card (fun w hw => by
      rw [mem_neighborFinset] at hw ⊢; exact delIntEdgesList_le_delIntEdges_mem G Ks hK hw)
  have hdeg_in := delIntEdges_degree_inside G K v hv
  have hvG := hdegG v hv
  have hle2 : D - degIn G K v ≤ bdryDef G D K :=
    Finset.single_le_sum (f := fun u => D - degIn G K u) (fun _ _ => Nat.zero_le _) hv
  omega
lemma tauAB_le_vd_uncovered {N D : ℕ} (hD : 1 ≤ D) {G M : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    (hMG : M ≤ G) (hMdeg : ∀ v : Fin N, M.degree v ≤ 1) :
    tauAB G 1 (D - 1) ≤ (Finset.univ.filter (fun v : Fin N => G.degree v = D ∧ M.degree v = 0)).card := by
  let U : Finset (Fin N) := Finset.univ.filter (fun v : Fin N => G.degree v = D ∧ M.degree v = 0)
  have hMle : M ≤ deleteVertsEdges G U := by
    intro u v huv
    have hu0 : M.degree u ≠ 0 := by
      rw [← M.card_neighborFinset_eq_degree]
      exact Finset.card_ne_zero.mpr ⟨v, (mem_neighborFinset _ _ _).mpr huv⟩
    have hv0 : M.degree v ≠ 0 := by
      rw [← M.card_neighborFinset_eq_degree]
      exact Finset.card_ne_zero.mpr ⟨u, (mem_neighborFinset _ _ _).mpr huv.symm⟩
    refine ⟨hMG huv, ?_, ?_⟩
    · intro hu; exact hu0 (Finset.mem_filter.mp hu).2.2
    · intro hv; exact hv0 (Finset.mem_filter.mp hv).2.2
  have hcol : HasABColoring (deleteVertsEdges G U) 1 (D - 1) := by
    refine ⟨M, hMle, fun v => by convert hMdeg v, fun v => ?_⟩
    have hsplit : (deleteVertsEdges G U \ M).degree v + M.degree v = (deleteVertsEdges G U).degree v := by
      rw [← (deleteVertsEdges G U \ M).card_neighborFinset_eq_degree,
          ← M.card_neighborFinset_eq_degree,
          ← (deleteVertsEdges G U).card_neighborFinset_eq_degree]
      have hdisj : Disjoint ((deleteVertsEdges G U \ M).neighborFinset v) (M.neighborFinset v) := by
        rw [Finset.disjoint_left]; intro w h1 h2
        rw [mem_neighborFinset, sdiff_adj] at h1; rw [mem_neighborFinset] at h2
        exact h1.2 h2
      have hunion : (deleteVertsEdges G U \ M).neighborFinset v ∪ M.neighborFinset v =
          (deleteVertsEdges G U).neighborFinset v := by
        ext w; simp only [Finset.mem_union, mem_neighborFinset, sdiff_adj]
        exact ⟨fun h => h.elim (fun h1 => h1.1) (fun h2 => hMle h2),
          fun h => by by_cases hm : M.Adj v w; exact Or.inr hm; exact Or.inl ⟨h, hm⟩⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hGU_le : (deleteVertsEdges G U).degree v ≤ G.degree v := by
      rw [← (deleteVertsEdges G U).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
      exact Finset.card_le_card (fun w hw => by rw [mem_neighborFinset] at hw ⊢; exact hw.1)
    have hGv := hdeg v
    by_cases hvD : G.degree v = D
    · by_cases hvM : M.degree v = 0
      · have hvU : v ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvD, hvM⟩
        have hGU0 : (deleteVertsEdges G U).degree v = 0 := by
          rw [← (deleteVertsEdges G U).card_neighborFinset_eq_degree, Finset.card_eq_zero,
              Finset.eq_empty_iff_forall_notMem]
          intro w hw; rw [mem_neighborFinset] at hw; exact hw.2.1 hvU
        omega
      · omega
    · omega
  exact tauAB_le_of_coloring hcol
abbrev VDGadgetVert (N : ℕ) := (Bool × Fin N) ⊕ Fin (4 * N)
def vdGadget {N : ℕ} (G : SimpleGraph (Fin N)) (D : ℕ) : SimpleGraph (VDGadgetVert N) where
  Adj x y := match x, y with
    | .inl (b₁, u), .inl (b₂, v) => b₁ = b₂ ∧ G.Adj u v
    | .inl (_, u), .inr _ => G.degree u < D
    | .inr _, .inl (_, v) => G.degree v < D
    | .inr z₁, .inr z₂ => z₁ ≠ z₂
  symm := ⟨by
    rintro (⟨b₁, u⟩ | z₁) (⟨b₂, v⟩ | z₂) h
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (⟨b, u⟩ | z) h
    · exact G.loopless.irrefl u h.2
    · exact h rfl⟩
noncomputable def vdOddComps {N : ℕ} (G : SimpleGraph (Fin N)) (D : ℕ) (S : Finset (Fin N)) :
    Finset (Finset (Fin N)) :=
  let Γ := ((⊤ : G.Subgraph).deleteVerts (S : Set (Fin N))).coe
  (Γ.oddComponents.toFinset.image (fun c => c.supp.toFinset.image Subtype.val)).filter
    (fun K => ∀ v ∈ K, G.degree v = D)
private lemma oddCompCount_add_card_le {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (A : Finset W) :
    oddCompCount H A + A.card ≤ Fintype.card W := by
  let Γ := ((⊤ : H.Subgraph).deleteVerts (A : Set W)).coe
  let OddC : Finset Γ.ConnectedComponent := Γ.oddComponents.toFinset
  have hcard : oddCompCount H A = OddC.card := by
    unfold oddCompCount; rw [Set.ncard_eq_toFinset_card']
  choose f hf using fun c : {c // c ∈ OddC} => c.1.exists_rep
  have hinj : Function.Injective (fun c => (f c).1) := fun c₁ c₂ hEq => by
    apply Subtype.ext
    rw [← hf c₁, ← hf c₂]
    exact congrArg Γ.connectedComponentMk (Subtype.ext hEq)
  have hsub : Finset.univ.image (fun c => (f c).1) ⊆ Finset.univ \ A := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨c, _, rfl⟩
    have hxV := (f c).2
    simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
      Finset.mem_coe, true_and] at hxV
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxV⟩
  have hle : OddC.card ≤ (Finset.univ \ A).card := by
    calc OddC.card = Fintype.card {c // c ∈ OddC} := (Fintype.card_coe _).symm
      _ = (Finset.univ.image (fun c => (f c).1)).card := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
      _ ≤ (Finset.univ \ A).card := Finset.card_le_card hsub
  have hsdiff : (Finset.univ \ A).card + A.card = Fintype.card W := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
  omega
private lemma exists_tutte_berge_fintype {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) :
    ∃ (A : Finset W) (M : SimpleGraph W),
      M ≤ H ∧ (∀ x : W, M.degree x ≤ 1) ∧
      2 * M.edgeSet.ncard + oddCompCount H A = Fintype.card W + A.card := by
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let H' : SimpleGraph (Fin (Fintype.card W)) := H.comap e.symm
  obtain ⟨A', hA'⟩ := exists_tutte_berge_barrier H'
  obtain ⟨M', hM'le, hM'deg, hM'card⟩ := hasMatchingOfSize_matchingNum H'
  let A : Finset W := A'.image e.symm
  let M : SimpleGraph W := M'.comap e
  have hA_card : A.card = A'.card := Finset.card_image_of_injective _ e.symm.injective
  have hM_le : M ≤ H := fun u v h => by
    have h1 := hM'le h
    simpa [H'] using h1
  have hM_deg : ∀ x : W, M.degree x ≤ 1 := fun x => by
    rw [← M.card_neighborFinset_eq_degree]
    have hle : (M.neighborFinset x).card ≤ (M'.neighborFinset (e x)).card := by
      rw [← Finset.card_image_of_injective (M.neighborFinset x) e.injective]
      exact Finset.card_le_card (fun y hy => by
        rcases Finset.mem_image.mp hy with ⟨w, hw, rfl⟩
        exact (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset M x w).mp hw))
    rw [M'.card_neighborFinset_eq_degree] at hle
    exact le_trans hle (hM'deg (e x))
  have hM_card : M.edgeSet.ncard = M'.edgeSet.ncard := by
    let iso : M ≃g M' := { toEquiv := e, map_rel_iff' := fun {_ _} => Iff.rfl }
    rw [← M.coe_edgeFinset, Set.ncard_coe_finset, ← M'.coe_edgeFinset, Set.ncard_coe_finset]
    refine Finset.card_bij (fun s _ => s.map e) ?_ ?_ ?_
    · intro s hs
      induction s using Sym2.ind with | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet] at hs
      rw [mem_edgeFinset, Sym2.map_mk, mem_edgeSet]; exact hs
    · intro s₁ _ s₂ _ hEq
      exact (Sym2.map.injective e.injective) hEq
    · intro s' hs'
      induction s' using Sym2.ind with | _ a b =>
      rw [mem_edgeFinset, mem_edgeSet] at hs'
      refine ⟨s(e.symm a, e.symm b), ?_, by simp⟩
      rw [mem_edgeFinset, mem_edgeSet]; simpa [M] using hs'
  have hodd_eq : oddCompCount H A = oddCompCount H' A' := by
    unfold oddCompCount
    let Γ := ((⊤ : H.Subgraph).deleteVerts (A : Set W)).coe
    let Γ' := ((⊤ : H'.Subgraph).deleteVerts (A' : Set (Fin (Fintype.card W)))).coe
    have hmemA : ∀ x : W, x ∈ A ↔ e x ∈ A' := fun x => by
      simp only [A, Finset.mem_image]
      exact ⟨fun ⟨y, hy, hEq⟩ => by rw [← hEq, e.apply_symm_apply]; exact hy,
             fun h => ⟨e x, h, e.symm_apply_apply x⟩⟩
    let iso : Γ ≃g Γ' :=
      { toFun := fun x => ⟨e x.1, by
          have hx := x.2; simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff,
            Set.mem_univ, Finset.mem_coe, true_and] at hx ⊢; rwa [← hmemA]⟩
        invFun := fun y => ⟨e.symm y.1, by
          have hy := y.2; simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff,
            Set.mem_univ, Finset.mem_coe, true_and] at hy ⊢; rw [hmemA, e.apply_symm_apply]; exact hy⟩
        left_inv := fun ⟨x, _⟩ => Subtype.ext (e.symm_apply_apply x)
        right_inv := fun ⟨y, _⟩ => Subtype.ext (e.apply_symm_apply y)
        map_rel_iff' := by
          rintro ⟨x, hx⟩ ⟨y, hy⟩
          simp only [Γ, Γ', Subgraph.coe_adj, Subgraph.deleteVerts_adj, Subgraph.top_adj,
            Finset.mem_coe, H', comap_adj]
          have hx' : x ∉ A := by simpa using hx
          have hy' : y ∉ A := by simpa using hy
          have hxe : e x ∉ A' := by rwa [← hmemA]
          have hye : e y ∉ A' := by rwa [← hmemA]
          simp [hx', hy', hxe, hye] }
    exact oddComponents_ncard_eq_of_iso iso
  exact ⟨A, M, hM_le, hM_deg, by omega⟩
private lemma oddRestCopy_card_le {N D : ℕ} {G : SimpleGraph (Fin N)}
    (Ap : Finset (VDGadgetVert N)) (b : Bool)
    (S_c : Finset ((⊤ : (vdGadget G D).Subgraph).deleteVerts (Ap : Set (VDGadgetVert N))).coe.ConnectedComponent)
    (hodd : ∀ c ∈ S_c, c ∈ ((⊤ : (vdGadget G D).Subgraph).deleteVerts (Ap : Set (VDGadgetVert N))).coe.oddComponents)
    (hcopy : ∀ c ∈ S_c, ∀ x, x ∈ c.supp → ∃ v : Fin N, x.1 = Sum.inl (b, v) ∧ G.degree v = D) :
    S_c.card ≤ (vdOddComps G D (Finset.univ.filter (fun v : Fin N => Sum.inl (b, v) ∈ Ap))).card := by
  let Gp := vdGadget G D
  let Γp := ((⊤ : Gp.Subgraph).deleteVerts (Ap : Set (VDGadgetVert N))).coe
  let Ab : Finset (Fin N) := Finset.univ.filter (fun v : Fin N => Sum.inl (b, v) ∈ Ap)
  let Γb := ((⊤ : G.Subgraph).deleteVerts (Ab : Set (Fin N))).coe
  let toSet : Γp.ConnectedComponent → Finset (Fin N) := fun c =>
    (c.supp.toFinset.image Subtype.val).biUnion (fun x => match x with
      | .inl (b', v) => if b' = b then {v} else ∅
      | .inr _ => ∅)
  have hmem_toSet : ∀ c ∈ S_c, ∀ v : Fin N,
      v ∈ toSet c ↔ ∃ x : ((⊤ : Gp.Subgraph).deleteVerts (Ap : Set (VDGadgetVert N))).verts,
        x ∈ c.supp ∧ x.1 = Sum.inl (b, v) := by
    intro c _ v
    simp only [toSet, Finset.mem_biUnion, Finset.mem_image, Set.mem_toFinset]
    constructor
    · rintro ⟨x, ⟨xv, hxv, rfl⟩, hv⟩
      rcases hx : xv.1 with ⟨b', u⟩ | z
      · simp only [hx] at hv
        split_ifs at hv with hb
        · subst hb; rw [Finset.mem_singleton] at hv; subst hv; exact ⟨xv, hxv, hx⟩
        · simp at hv
      · simp [hx] at hv
    · rintro ⟨xv, hxv, hEq⟩
      exact ⟨xv.1, ⟨xv, hxv, rfl⟩, by simp [hEq]⟩
  have himg_sub : S_c.image toSet ⊆ vdOddComps G D Ab := by
    intro K hK
    rcases Finset.mem_image.mp hK with ⟨c, hc, rfl⟩
    obtain ⟨x₀, hx₀⟩ := c.exists_rep
    have hx₀s : x₀ ∈ c.supp := by rw [ConnectedComponent.mem_supp_iff]; exact hx₀
    obtain ⟨v₀, hv₀Eq, _⟩ := hcopy c hc x₀ hx₀s
    have hv₀_notAb : v₀ ∉ Ab := fun h => by
      have hAp' := (Finset.mem_filter.mp h).2; rw [← hv₀Eq] at hAp'
      have hxV := x₀.2; simp at hxV; exact hxV hAp'
    let v₀g : ((⊤ : G.Subgraph).deleteVerts (Ab : Set (Fin N))).verts := ⟨v₀, by simp [hv₀_notAb]⟩
    let cb : Γb.ConnectedComponent := Γb.connectedComponentMk v₀g
    have hsupp_eq : toSet c = cb.supp.toFinset.image Subtype.val := by
      ext v
      rw [hmem_toSet c hc v, Finset.mem_image]
      constructor
      · rintro ⟨xv, hxv, hEq⟩
        have hv_notAb : v ∉ Ab := fun h => by
          have hAp' := (Finset.mem_filter.mp h).2; rw [← hEq] at hAp'
          have hxV := xv.2; simp at hxV; exact hxV hAp'
        let vg : ((⊤ : G.Subgraph).deleteVerts (Ab : Set (Fin N))).verts := ⟨v, by simp [hv_notAb]⟩
        refine ⟨vg, Set.mem_toFinset.mpr ?_, rfl⟩
        rw [ConnectedComponent.mem_supp_iff]
        have hreach : Γp.Reachable x₀ xv := ConnectedComponent.eq.mp
          (hx₀.trans ((ConnectedComponent.mem_supp_iff c xv).mp hxv).symm)
        rcases hreach with ⟨w⟩
        have hwalk : ∀ {a d : ((⊤ : Gp.Subgraph).deleteVerts (Ap : Set (VDGadgetVert N))).verts},
            Γp.Walk a d → a ∈ c.supp →
            ∀ (ag dg : ((⊤ : G.Subgraph).deleteVerts (Ab : Set (Fin N))).verts),
              a.1 = Sum.inl (b, ag.1) → d.1 = Sum.inl (b, dg.1) → Γb.Reachable ag dg := by
          intro a d w'
          induction w' with
          | nil =>
            intro _ ag dg ha hd
            have hEq' : ag.1 = dg.1 := by
              have h1 := Sum.inl.inj (ha.symm.trans hd); exact congrArg Prod.snd h1
            rw [Subtype.ext hEq']
          | @cons u y _ huy _ ih =>
            intro hu ag dg ha hd
            have hy : y ∈ c.supp := by
              rw [ConnectedComponent.mem_supp_iff] at hu ⊢
              exact (ConnectedComponent.eq.mpr huy.reachable.symm).trans hu
            obtain ⟨yv, hyvEq, _⟩ := hcopy c hc y hy
            have hyv_notAb : yv ∉ Ab := fun h => by
              have hAp' := (Finset.mem_filter.mp h).2; rw [← hyvEq] at hAp'
              have hyV := y.2; simp at hyV; exact hyV hAp'
            let yg : ((⊤ : G.Subgraph).deleteVerts (Ab : Set (Fin N))).verts := ⟨yv, by simp [hyv_notAb]⟩
            have hadj : Γb.Adj ag yg := by
              refine ⟨ag.2, yg.2, ?_⟩
              have hGp : Gp.Adj (Sum.inl (b, ag.1)) (Sum.inl (b, yg.1)) := by
                rw [← ha, ← hyvEq]; exact huy.2.2
              exact hGp.2
            exact hadj.reachable.trans (ih hy yg dg hyvEq hd)
        exact (ConnectedComponent.eq.mpr (hwalk w hx₀s v₀g vg hv₀Eq hEq)).symm
      · rintro ⟨vg, hvg, rfl⟩
        have hvg_supp : vg ∈ cb.supp := Set.mem_toFinset.mp hvg
        have hreach : Γb.Reachable v₀g vg := ConnectedComponent.eq.mp
          ((ConnectedComponent.mem_supp_iff cb vg).mp hvg_supp).symm
        rcases hreach with ⟨w⟩
        have hwalkp : ∀ {ag dg : ((⊤ : G.Subgraph).deleteVerts (Ab : Set (Fin N))).verts},
            Γb.Walk ag dg →
            ∃ (dv : ((⊤ : Gp.Subgraph).deleteVerts (Ap : Set (VDGadgetVert N))).verts),
              dv.1 = Sum.inl (b, dg.1) ∧
              ∀ (av : ((⊤ : Gp.Subgraph).deleteVerts (Ap : Set (VDGadgetVert N))).verts),
                av.1 = Sum.inl (b, ag.1) → Γp.Reachable av dv := by
          intro ag dg w'
          induction w' with
          | @nil ug =>
            have hnotAp : Sum.inl (b, ug.1) ∉ Ap := fun h => by
              have hA := ug.2; simp [Ab] at hA; exact hA h
            refine ⟨⟨Sum.inl (b, ug.1), by simp [hnotAp]⟩, rfl, fun av hav => ?_⟩
            have hEq : av = ⟨Sum.inl (b, ug.1), by simp [hnotAp]⟩ := Subtype.ext hav
            rw [hEq]
          | @cons ug yg _ huy _ ih =>
            obtain ⟨dv, hdv, hih⟩ := ih
            have hy_notAp : Sum.inl (b, yg.1) ∉ Ap := fun h => by
              have hY := yg.2; simp [Ab] at hY; exact hY h
            let yv : ((⊤ : Gp.Subgraph).deleteVerts (Ap : Set (VDGadgetVert N))).verts :=
              ⟨Sum.inl (b, yg.1), by simp [hy_notAp]⟩
            refine ⟨dv, hdv, fun av hav => ?_⟩
            have hadjp : Γp.Adj av yv := by
              refine ⟨av.2, yv.2, ?_⟩
              rw [hav]; exact ⟨rfl, huy.2.2⟩
            exact hadjp.reachable.trans (hih yv rfl)
        obtain ⟨dv, hdv, hreachp⟩ := hwalkp w
        have hdv_supp : dv ∈ c.supp := by
          rw [ConnectedComponent.mem_supp_iff]
          exact (ConnectedComponent.eq.mpr (hreachp x₀ hv₀Eq)).symm.trans hx₀
        exact ⟨dv, hdv_supp, hdv⟩
    have hcard_eq : (toSet c).card = c.supp.ncard := by
      rw [Set.ncard_eq_toFinset_card']
      refine Finset.card_bij (fun v hv => Classical.choose ((hmem_toSet c hc v).mp hv)) ?_ ?_ ?_
      · intro v hv; exact Set.mem_toFinset.mpr (Classical.choose_spec ((hmem_toSet c hc v).mp hv)).1
      · intro v₁ hv₁ v₂ hv₂ hEq
        have h1 := (Classical.choose_spec ((hmem_toSet c hc v₁).mp hv₁)).2
        have h2 := (Classical.choose_spec ((hmem_toSet c hc v₂).mp hv₂)).2
        exact congrArg Prod.snd (Sum.inl.inj (h1.symm.trans ((congrArg Subtype.val hEq).trans h2)))
      · intro xv hxv
        have hxs : xv ∈ c.supp := Set.mem_toFinset.mp hxv
        obtain ⟨v, hvEq, _⟩ := hcopy c hc xv hxs
        have hv : v ∈ toSet c := (hmem_toSet c hc v).mpr ⟨xv, hxs, hvEq⟩
        refine ⟨v, hv, Subtype.ext ?_⟩
        exact (Classical.choose_spec ((hmem_toSet c hc v).mp hv)).2.trans hvEq.symm
    have hcb_odd : cb ∈ Γb.oddComponents := by
      have hc_odd : Odd c.supp.ncard := hodd c hc
      have hcb_card : cb.supp.ncard = (toSet c).card := by
        rw [hsupp_eq, Finset.card_image_of_injective _ Subtype.val_injective, ← Set.ncard_eq_toFinset_card']
      change Odd cb.supp.ncard; rw [hcb_card, hcard_eq]; exact hc_odd
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨cb, Set.mem_toFinset.mpr hcb_odd, hsupp_eq.symm⟩, ?_⟩
    intro v hv
    obtain ⟨xv, hxv, hEq⟩ := (hmem_toSet c hc v).mp hv
    obtain ⟨v', hv'Eq, hdeg'⟩ := hcopy c hc xv hxv
    have hvEq : v' = v := congrArg Prod.snd (Sum.inl.inj (hv'Eq.symm.trans hEq))
    rwa [← hvEq]
  have hinj : Set.InjOn toSet (S_c : Set Γp.ConnectedComponent) := by
    intro c₁ hc₁ c₂ hc₂ hEq
    obtain ⟨x₁, hx₁⟩ := c₁.exists_rep
    have hx₁s : x₁ ∈ c₁.supp := by rw [ConnectedComponent.mem_supp_iff]; exact hx₁
    obtain ⟨v₁, hv₁Eq, _⟩ := hcopy c₁ hc₁ x₁ hx₁s
    have hv₁ : v₁ ∈ toSet c₁ := (hmem_toSet c₁ hc₁ v₁).mpr ⟨x₁, hx₁s, hv₁Eq⟩
    rw [hEq] at hv₁
    obtain ⟨x₂, hx₂s, hx₂Eq⟩ := (hmem_toSet c₂ hc₂ v₁).mp hv₁
    have hx12 : x₁ = x₂ := Subtype.ext (hv₁Eq.trans hx₂Eq.symm)
    have hmk1 : Γp.connectedComponentMk x₁ = c₁ := hx₁
    have hmk2 : Γp.connectedComponentMk x₂ = c₂ := (ConnectedComponent.mem_supp_iff c₂ x₂).mp hx₂s
    exact hmk1.symm.trans ((congrArg Γp.connectedComponentMk hx12).trans hmk2)
  calc S_c.card = (S_c.image toSet).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (vdOddComps G D Ab).card := Finset.card_le_card himg_sub
theorem exists_vd_tutte_berge_barrier {N D : ℕ} (hD : 1 ≤ D) {G : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, G.degree v ≤ D) (htau_pos : 1 ≤ tauAB G 1 (D - 1)) :
    ∃ S : Finset (Fin N), tauAB G 1 (D - 1) + S.card ≤ (vdOddComps G D S).card := by
  have hN_pos : 1 ≤ N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    subst hN0
    have hle := tauAB_le_of_coloring (hasABColoring_deleteVertsEdges_univ G 1 (D - 1))
    have h0' : (Finset.univ : Finset (Fin 0)).card = 0 := rfl
    omega
  let Gp := vdGadget G D
  obtain ⟨Ap, M, hMG, hMdeg, hTB⟩ := exists_tutte_berge_fintype Gp
  have hcardW : Fintype.card (VDGadgetVert N) = 6 * N := by simp [VDGadgetVert]; ring
  rw [hcardW] at hTB
  let M_copy : Bool → SimpleGraph (Fin N) := fun b =>
    { Adj := fun u v => M.Adj (.inl (b, u)) (.inl (b, v))
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun u h => M.loopless.irrefl _ h⟩ }
  have hU_bound : ∀ b : Bool,
      let Ub := Finset.univ.filter (fun v : Fin N => G.degree v = D ∧ (M_copy b).degree v = 0)
      tauAB G 1 (D - 1) ≤ Ub.card ∧ ∀ v ∈ Ub, M.degree (.inl (b, v)) = 0 := by
    intro b Ub
    have hMb_le : M_copy b ≤ G := fun u v h => (hMG h).2
    have hMb_deg : ∀ v : Fin N, (M_copy b).degree v ≤ 1 := fun v => by
      rw [← (M_copy b).card_neighborFinset_eq_degree]
      let f : Fin N → VDGadgetVert N := fun w => .inl (b, w)
      have hf : Function.Injective f := fun _ _ h => congrArg Prod.snd (Sum.inl.inj h)
      have hle : ((M_copy b).neighborFinset v).card ≤ (M.neighborFinset (f v)).card := by
        rw [← Finset.card_image_of_injective _ hf]
        exact Finset.card_le_card (fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
          exact (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset (M_copy b) v w).mp hw))
      rw [M.card_neighborFinset_eq_degree] at hle
      exact le_trans hle (hMdeg (f v))
    refine ⟨tauAB_le_vd_uncovered hD hdeg hMb_le hMb_deg, fun v hv => ?_⟩
    rcases (Finset.mem_filter.mp hv).2 with ⟨hvD, hvMb⟩
    rw [← M.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro y hy; rw [mem_neighborFinset] at hy
    have hgy := hMG hy
    rcases y with ⟨b', w⟩ | z
    · rcases hgy with ⟨rfl, _⟩
      have hpos : 0 < (M_copy b).degree v := by
        rw [← (M_copy b).card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset _ _ _).mpr hy⟩
      omega
    · dsimp only [Gp, vdGadget] at hgy; omega
  let U0 := Finset.univ.filter (fun v : Fin N => G.degree v = D ∧ (M_copy false).degree v = 0)
  let U1 := Finset.univ.filter (fun v : Fin N => G.degree v = D ∧ (M_copy true).degree v = 0)
  let Z0 : Finset (VDGadgetVert N) :=
    U0.image (fun v => (Sum.inl (false, v) : VDGadgetVert N)) ∪
    U1.image (fun v => (Sum.inl (true, v) : VDGadgetVert N))
  have hZ0_card : Z0.card = U0.card + U1.card := by
    have hdisj : Disjoint (U0.image (fun v => (Sum.inl (false, v) : VDGadgetVert N)))
        (U1.image (fun v => (Sum.inl (true, v) : VDGadgetVert N))) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩; simp at hEq
    rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd (Sum.inl.inj h)),
        Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd (Sum.inl.inj h))]
  have hM_bound : 2 * M.edgeSet.ncard + 2 * tauAB G 1 (D - 1) ≤ 6 * N := by
    have hhand : 2 * M.edgeSet.ncard = ∑ x : VDGadgetVert N, M.degree x := by
      rw [M.sum_degrees_eq_twice_card_edges, ← Set.ncard_coe_finset, M.coe_edgeFinset]
    have hZ0_zero : ∑ x ∈ Z0, M.degree x = 0 := Finset.sum_eq_zero (fun x hx => by
      rcases Finset.mem_union.mp hx with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨v, hv, rfl⟩; exact (hU_bound false).2 v hv
      · rcases Finset.mem_image.mp h2 with ⟨v, hv, rfl⟩; exact (hU_bound true).2 v hv)
    have hsplit : ∑ x : VDGadgetVert N, M.degree x =
        ∑ x ∈ Finset.univ \ Z0, M.degree x + ∑ x ∈ Z0, M.degree x := by
      rw [← Finset.sum_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset (Finset.subset_univ _)]
    have hsum_le : ∑ x ∈ Finset.univ \ Z0, M.degree x ≤ (Finset.univ \ Z0).card := by
      calc ∑ x ∈ Finset.univ \ Z0, M.degree x ≤ ∑ _x ∈ Finset.univ \ Z0, 1 := Finset.sum_le_sum (fun x _ => hMdeg x)
        _ = (Finset.univ \ Z0).card := by simp
    have hsdiff : (Finset.univ \ Z0).card + Z0.card = 6 * N := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ, hcardW]
    have ht0 : tauAB G 1 (D - 1) ≤ U0.card := (hU_bound false).1
    have ht1 : tauAB G 1 (D - 1) ≤ U1.card := (hU_bound true).1
    omega
  have hodd_le := oddCompCount_add_card_le Gp Ap
  rw [hcardW] at hodd_le
  let Z : Finset (VDGadgetVert N) := (Finset.univ : Finset (Fin (4 * N))).image Sum.inr
  have hZ_card : Z.card = 4 * N := by
    rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
  have hZ_not_sub : ¬ (Z ⊆ Ap) := fun hsub => by
    have hle : Z.card ≤ Ap.card := Finset.card_le_card hsub
    omega
  obtain ⟨z₀_raw, hz₀Z, hz₀_notAp⟩ := Finset.not_subset.mp hZ_not_sub
  rcases Finset.mem_image.mp hz₀Z with ⟨z₀, _, rfl⟩
  let Γp := ((⊤ : Gp.Subgraph).deleteVerts (Ap : Set (VDGadgetVert N))).coe
  let z₀v : ((⊤ : Gp.Subgraph).deleteVerts (Ap : Set (VDGadgetVert N))).verts :=
    ⟨.inr z₀, by simp [hz₀_notAp]⟩
  let c₀ : Γp.ConnectedComponent := Γp.connectedComponentMk z₀v
  have hreach_c0 : ∀ x : ((⊤ : Gp.Subgraph).deleteVerts (Ap : Set (VDGadgetVert N))).verts,
      (match x.1 with | .inr _ => True | .inl (_, v) => G.degree v < D) →
      Γp.connectedComponentMk x = c₀ := by
    intro x hx
    by_cases hEq : x = z₀v
    · rw [hEq]
    · rw [ConnectedComponent.eq]; apply Adj.reachable; refine ⟨x.2, z₀v.2, ?_⟩
      rcases h1 : x.1 with ⟨b, v⟩ | z
      · simp only [h1] at hx; exact hx
      · exact fun h => hEq (Subtype.ext (by rw [h1, h]))
  let OddRest : Finset Γp.ConnectedComponent := Γp.oddComponents.toFinset.erase c₀
  have hOddRest_card : oddCompCount Gp Ap ≤ OddRest.card + 1 := by
    have h1 : oddCompCount Gp Ap = Γp.oddComponents.toFinset.card := by
      unfold oddCompCount; rw [Set.ncard_eq_toFinset_card']
    by_cases hc : c₀ ∈ Γp.oddComponents.toFinset
    · have := Finset.card_erase_add_one hc; dsimp only [OddRest] at *; omega
    · dsimp only [OddRest]; rw [Finset.erase_eq_of_notMem hc]; omega
  have hc_vd : ∀ c ∈ OddRest, ∀ x, x ∈ c.supp → ∃ b v, x.1 = Sum.inl (b, v) ∧ G.degree v = D := by
    intro c hc x hx
    have hc_ne : c ≠ c₀ := (Finset.mem_erase.mp hc).1
    have hmk : Γp.connectedComponentMk x = c := (ConnectedComponent.mem_supp_iff c x).mp hx
    rcases h1 : x.1 with ⟨b, v⟩ | z
    · refine ⟨b, v, rfl, ?_⟩
      have hle := hdeg v; by_contra hne
      exact hc_ne (hmk.symm.trans (hreach_c0 x (by simp [h1]; omega)))
    · exact absurd (hmk.symm.trans (hreach_c0 x (by simp [h1]))) hc_ne
  have hc_copy : ∀ c ∈ OddRest, ∃ b : Bool, ∀ x, x ∈ c.supp → ∃ v, x.1 = Sum.inl (b, v) ∧ G.degree v = D := by
    intro c hc
    obtain ⟨x₀, hx₀⟩ := c.exists_rep
    have hx₀s : x₀ ∈ c.supp := (ConnectedComponent.mem_supp_iff c x₀).mpr hx₀
    obtain ⟨b₀, v₀, hv₀, _⟩ := hc_vd c hc x₀ hx₀s
    refine ⟨b₀, fun x hx => ?_⟩
    obtain ⟨bx, vx, hvx, hdegx⟩ := hc_vd c hc x hx
    have hreach : Γp.Reachable x₀ x := ConnectedComponent.eq.mp
      (hx₀.trans ((ConnectedComponent.mem_supp_iff c x).mp hx).symm)
    rcases hreach with ⟨w⟩
    have hsame : ∀ {a d : ((⊤ : Gp.Subgraph).deleteVerts (Ap : Set (VDGadgetVert N))).verts},
        Γp.Walk a d → a ∈ c.supp → ∀ ba va bd vd,
        a.1 = Sum.inl (ba, va) → d.1 = Sum.inl (bd, vd) → ba = bd := by
      intro a d w'
      induction w' with
      | nil => intro _ ba va bd vd ha hd; exact congrArg Prod.fst (Sum.inl.inj (ha.symm.trans hd))
      | @cons u y _ huy _ ih =>
        intro hu ba va bd vd ha hd
        have hy : y ∈ c.supp := by
          rw [ConnectedComponent.mem_supp_iff] at hu ⊢
          exact (ConnectedComponent.eq.mpr huy.reachable.symm).trans hu
        obtain ⟨by_, vy, hvy, _⟩ := hc_vd c hc y hy
        have hadj : Gp.Adj (Sum.inl (ba, va)) (Sum.inl (by_, vy)) := by
          rw [← ha, ← hvy]; exact huy.2.2
        exact hadj.1.trans (ih hy by_ vy bd vd hvy hd)
    have hbeq := hsame w hx₀s b₀ v₀ bx vx hv₀ hvx
    exact ⟨vx, by rw [hvx, ← hbeq], hdegx⟩
  let OR_f := OddRest.filter (fun c => ∀ x, x ∈ c.supp → ∃ v, x.1 = Sum.inl (false, v) ∧ G.degree v = D)
  let OR_t := OddRest.filter (fun c => ∀ x, x ∈ c.supp → ∃ v, x.1 = Sum.inl (true, v) ∧ G.degree v = D)
  have hOR_le : OddRest.card ≤ OR_f.card + OR_t.card := by
    have hsub : OddRest ⊆ OR_f ∪ OR_t := fun c hc => by
      obtain ⟨b, hb⟩ := hc_copy c hc
      cases b
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hc, hb⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hc, hb⟩)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  let Af : Finset (Fin N) := Finset.univ.filter (fun v => Sum.inl (false, v) ∈ Ap)
  let At : Finset (Fin N) := Finset.univ.filter (fun v => Sum.inl (true, v) ∈ Ap)
  have hAft_le : Af.card + At.card ≤ Ap.card := by
    let ff : Fin N → VDGadgetVert N := fun v => Sum.inl (false, v)
    let ft : Fin N → VDGadgetVert N := fun v => Sum.inl (true, v)
    have hdisj : Disjoint (Af.image ff) (At.image ft) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩; simp [ff, ft] at hEq
    have hsub : Af.image ff ∪ At.image ft ⊆ Ap :=
      Finset.union_subset
        (fun x hx => by rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩; exact (Finset.mem_filter.mp hv).2)
        (fun x hx => by rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩; exact (Finset.mem_filter.mp hv).2)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd (Sum.inl.inj h)),
        Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd (Sum.inl.inj h))] at hle
    exact hle
  have hf_le : OR_f.card ≤ (vdOddComps G D Af).card :=
    oddRestCopy_card_le Ap false OR_f
      (fun c hc => Set.mem_toFinset.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hc).1).2)
      (fun c hc => (Finset.mem_filter.mp hc).2)
  have ht_le : OR_t.card ≤ (vdOddComps G D At).card :=
    oddRestCopy_card_le Ap true OR_t
      (fun c hc => Set.mem_toFinset.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hc).1).2)
      (fun c hc => (Finset.mem_filter.mp hc).2)
  by_cases h1 : tauAB G 1 (D - 1) + Af.card ≤ (vdOddComps G D Af).card
  · exact ⟨Af, h1⟩
  · exact ⟨At, by omega⟩
end Erdos561
end Mod27
section Mod28
open Finset SimpleGraph
open scoped Classical
namespace Erdos561
theorem vd_component_inside_odd_closed {N D : ℕ} {G : SimpleGraph (Fin N)}
    (U : Finset (Fin N)) (hodd : Odd U.card) (hdeg : ∀ v ∈ U, G.degree v = D)
    (hclosed : ∀ u ∈ U, ∀ v, G.Adj u v → v ∈ U) :
    ∃ K ∈ vdOddComps G D ∅, K ⊆ U ∧ K.Nonempty := by
  let H := (⊤ : G.Subgraph).deleteVerts ((∅ : Finset (Fin N)) : Set (Fin N))
  let lift (u : Fin N) : H.verts := ⟨u, by simp [H]⟩
  let Cs := U.image (fun u => H.coe.connectedComponentMk (lift u))
  let supp (c : H.coe.ConnectedComponent) := c.supp.toFinset.image Subtype.val
  have hsubset (c) (hc : c ∈ Cs) : supp c ⊆ U := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hc
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    have heq := (ConnectedComponent.mem_supp_iff _ _).mp (Set.mem_toFinset.mp hw)
    obtain ⟨p⟩ := ConnectedComponent.eq.mp heq.symm
    have hwk {a b : H.verts} (q : H.coe.Walk a b) : a.val ∈ U → b.val ∈ U := by
      induction q with
      | nil => exact id
      | cons e _ ih => exact fun ha => ih (hclosed _ ha _ (H.adj_sub e))
    exact hwk p hu
  have hpart : Cs.biUnion supp = U := by
    apply Finset.Subset.antisymm (Finset.biUnion_subset.mpr hsubset)
    intro u hu
    refine Finset.mem_biUnion.mpr ⟨_, Finset.mem_image_of_mem _ hu, ?_⟩
    exact Finset.mem_image.mpr ⟨lift u, Set.mem_toFinset.mpr ((ConnectedComponent.mem_supp_iff _ _).mpr rfl), rfl⟩
  have hd : (Cs : Set H.coe.ConnectedComponent).PairwiseDisjoint supp := by
    intro c _ e _ hne
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hw
    have hab' : b = a := Subtype.ext hab
    subst b
    exact hne (((ConnectedComponent.mem_supp_iff _ _).mp (Set.mem_toFinset.mp ha)).symm.trans
      ((ConnectedComponent.mem_supp_iff _ _).mp (Set.mem_toFinset.mp hb)))
  have hcard (c) : (supp c).card = c.supp.ncard := by
    change (c.supp.toFinset.image Subtype.val).card = _
    rw [Finset.card_image_of_injective _ Subtype.val_injective, Set.ncard_eq_toFinset_card']
  have hex : ∃ c ∈ Cs, Odd (supp c).card := by
    by_contra! he
    have hsum : Even (∑ c ∈ Cs, (supp c).card) := Finset.even_sum _ (fun c hc => he c hc)
    rw [← Finset.card_biUnion hd, hpart] at hsum
    exact (Nat.not_even_iff_odd.mpr hodd) hsum
  obtain ⟨c, hc, hodd'⟩ := hex
  refine ⟨supp c, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨c, Set.mem_toFinset.mpr ?_, rfl⟩,
    fun v hv => hdeg v (hsubset _ hc hv)⟩, hsubset _ hc, Finset.card_pos.mp (by obtain ⟨z,hz⟩ := hodd'; omega)⟩
  change Odd c.supp.ncard
  rwa [← hcard c]
theorem separator_closed_of_saturation {N D : ℕ} {G : SimpleGraph (Fin N)} {S U : Finset (Fin N)}
    (hdeg : ∀ v, G.degree v ≤ D)
    (hsum : D * S.card ≤ ∑ u ∈ S, (U.filter (G.Adj u)).card) :
    ∀ u ∈ S, G.degree u = D ∧ ∀ v, G.Adj u v → v ∈ U := by
  have hsub (u) : U.filter (G.Adj u) ⊆ G.neighborFinset u :=
    fun v hv => (mem_neighborFinset ..).mpr (Finset.mem_filter.mp hv).2
  have hle (u) : (U.filter (G.Adj u)).card ≤ D :=
    (Finset.card_le_card (hsub u)).trans ((G.card_neighborFinset_eq_degree u) ▸ hdeg u)
  have heq : ∑ u ∈ S, (U.filter (G.Adj u)).card = ∑ _u ∈ S, D := by
    apply le_antisymm (Finset.sum_le_sum fun u _ => hle u)
    simpa only [Finset.sum_const, smul_eq_mul, mul_comm] using hsum
  intro u hu
  have he := (Finset.sum_eq_sum_iff_of_le (fun a (_ : a ∈ S) => hle a)).mp heq u hu
  have hsize := Finset.card_le_card (hsub u)
  rw [G.card_neighborFinset_eq_degree] at hsize
  have hd : G.degree u = D := by have := hdeg u; omega
  refine ⟨hd, fun v hv => ?_⟩
  have hh := Finset.eq_of_subset_of_card_le (hsub u) (by rw [G.card_neighborFinset_eq_degree, hd, he])
  exact (Finset.mem_filter.mp (hh ▸ (mem_neighborFinset ..).mpr hv)).1
lemma vdOddComps_properties {N : ℕ} (G : SimpleGraph (Fin N)) (D : ℕ) (S : Finset (Fin N)) :
    ∀ K ∈ vdOddComps G D S,
      Disjoint K S ∧ Odd K.card ∧ IsConnOn G K ∧ (∀ v ∈ K, G.degree v = D) ∧
      (∀ u ∈ K, ∀ w : Fin N, G.Adj u w → w ∉ K → w ∈ S) := by
  let Γ := ((⊤ : G.Subgraph).deleteVerts (S : Set (Fin N))).coe
  intro K hK
  rcases Finset.mem_filter.mp hK with ⟨himg, hdegK⟩
  rcases Finset.mem_image.mp himg with ⟨c, hc, rfl⟩
  have hc_mem : c ∈ Γ.oddComponents := Set.mem_toFinset.mp hc
  have hc_odd : Odd c.supp.ncard := hc_mem
  have hK_card : (c.supp.toFinset.image Subtype.val).card = c.supp.ncard := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective, Set.ncard_eq_toFinset_card']
  have hdisjS : Disjoint (c.supp.toFinset.image Subtype.val) S := by
    rw [Finset.disjoint_left]; intro u hu huS
    rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩
    have hxV := x.2; simp at hxV; exact hxV huS
  have hconn : IsConnOn G (c.supp.toFinset.image Subtype.val) := by
    intro A B hAB hdisjAB hAne hBne
    obtain ⟨u, huA⟩ := hAne; obtain ⟨v, hvB⟩ := hBne
    rcases Finset.mem_image.mp (hAB ▸ Finset.mem_union_left B huA) with ⟨xu, hxu, rfl⟩
    rcases Finset.mem_image.mp (hAB ▸ Finset.mem_union_right A hvB) with ⟨xv, hxv, rfl⟩
    rcases ConnectedComponent.eq.mp (((ConnectedComponent.mem_supp_iff c xu).mp (Set.mem_toFinset.mp hxu)).trans
       ((ConnectedComponent.mem_supp_iff c xv).mp (Set.mem_toFinset.mp hxv)).symm) with ⟨w⟩
    have hstep : ∀ {a b : ((⊤ : G.Subgraph).deleteVerts (S : Set (Fin N))).verts},
        Γ.Walk a b → a ∈ c.supp → a.1 ∈ A → b.1 ∈ B → ∃ x ∈ A, ∃ y ∈ B, G.Adj x y := by
      intro a b w'; induction w' with
      | nil => intro _ ha hb; exact absurd hb (Finset.disjoint_left.mp hdisjAB ha)
      | @cons x y _ hxy _ ih =>
        intro hx hxA hbB
        have hy : y ∈ c.supp := by
          rw [ConnectedComponent.mem_supp_iff] at hx ⊢
          exact (ConnectedComponent.eq.mpr hxy.reachable.symm).trans hx
        rcases Finset.mem_union.mp (hAB ▸ Finset.mem_image.mpr ⟨y, Set.mem_toFinset.mpr hy, rfl⟩) with hyA | hyB
        · exact ih hy hyA hbB
        · exact ⟨x.1, hxA, y.1, hyB, hxy.2.2⟩
    exact hstep w (Set.mem_toFinset.mp hxu) huA hvB
  have hclosed : ∀ u ∈ c.supp.toFinset.image Subtype.val, ∀ w : Fin N,
      G.Adj u w → w ∉ c.supp.toFinset.image Subtype.val → w ∈ S := by
    intro u hu w huw hw_notK; by_contra hw_notS
    rcases Finset.mem_image.mp hu with ⟨xu, hxu, rfl⟩
    let xw : ((⊤ : G.Subgraph).deleteVerts (S : Set (Fin N))).verts := ⟨w, by simp [hw_notS]⟩
    have hadj : Γ.Adj xu xw := ⟨xu.2, xw.2, huw⟩
    have hxw : xw ∈ c.supp := by
      rw [ConnectedComponent.mem_supp_iff]
      exact (ConnectedComponent.eq.mpr hadj.reachable.symm).trans
        ((ConnectedComponent.mem_supp_iff c xu).mp (Set.mem_toFinset.mp hxu))
    exact hw_notK (Finset.mem_image.mpr ⟨xw, Set.mem_toFinset.mpr hxw, rfl⟩)
  exact ⟨hdisjS, hK_card.symm ▸ hc_odd, hconn, hdegK, hclosed⟩
lemma vdOddComps_pairwiseDisjoint {N : ℕ} (G : SimpleGraph (Fin N)) (D : ℕ) (S : Finset (Fin N)) :
    (vdOddComps G D S : Set (Finset (Fin N))).PairwiseDisjoint id := by
  intro K₁ hK₁ K₂ hK₂ hne
  rcases Finset.mem_image.mp (Finset.mem_filter.mp hK₁).1 with ⟨c₁, _, rfl⟩
  rcases Finset.mem_image.mp (Finset.mem_filter.mp hK₂).1 with ⟨c₂, _, rfl⟩
  rw [Function.onFun, Finset.disjoint_left]; intro v hv₁ hv₂
  rcases Finset.mem_image.mp hv₁ with ⟨x₁, hx₁, rfl⟩
  rcases Finset.mem_image.mp hv₂ with ⟨x₂, hx₂, hEq⟩
  exact hne (by
    have hc12 : c₁ = c₂ := ((ConnectedComponent.mem_supp_iff c₁ x₁).mp (Set.mem_toFinset.mp hx₁)).symm.trans
      ((Subtype.ext hEq.symm : x₁ = x₂) ▸ (ConnectedComponent.mem_supp_iff c₂ x₂).mp (Set.mem_toFinset.mp hx₂))
    rw [hc12])
lemma vdOddComps_bdry_eq {N : ℕ} (G : SimpleGraph (Fin N)) (D : ℕ) (S : Finset (Fin N)) :
    ∀ K ∈ vdOddComps G D S, bdryDef G D K = ∑ v ∈ K, (S.filter (G.Adj v)).card := by
  intro K hK; rcases vdOddComps_properties G D S K hK with ⟨hdisjS, _, _, hdegK, hclosed⟩
  unfold bdryDef; refine Finset.sum_congr rfl (fun v hv => ?_)
  have hvD := hdegK v hv; rw [← G.card_neighborFinset_eq_degree] at hvD
  have hdisj_nb : Disjoint (K.filter (G.Adj v)) (S.filter (G.Adj v)) :=
    Finset.disjoint_left.mpr (fun w h1 h2 =>
      Finset.disjoint_left.mp hdisjS (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1)
  have hunion_nb : K.filter (G.Adj v) ∪ S.filter (G.Adj v) = G.neighborFinset v := by
    ext w; simp only [Finset.mem_union, Finset.mem_filter, mem_neighborFinset]
    refine ⟨fun h => h.elim (fun h1 => h1.2) (fun h2 => h2.2), fun hvw => ?_⟩
    by_cases hwK : w ∈ K
    · exact Or.inl ⟨hwK, hvw⟩
    · exact Or.inr ⟨hclosed v hv w hvw hwK, hvw⟩
  have hcard : (K.filter (G.Adj v)).card + (S.filter (G.Adj v)).card = (G.neighborFinset v).card := by
    rw [← Finset.card_union_of_disjoint hdisj_nb, hunion_nb]
  change degIn G K v + (S.filter (G.Adj v)).card = (G.neighborFinset v).card at hcard; omega
lemma vdOddComps_sum_bdry_eq {N : ℕ} (G : SimpleGraph (Fin N)) (D : ℕ) (S : Finset (Fin N)) :
    ∑ K ∈ vdOddComps G D S, bdryDef G D K =
      ∑ u ∈ S, (((vdOddComps G D S).biUnion id).filter (G.Adj u)).card := by
  let Cs := vdOddComps G D S
  rw [show ∑ K ∈ Cs, bdryDef G D K = ∑ v ∈ Cs.biUnion id, (S.filter (G.Adj v)).card by
    rw [Finset.sum_biUnion (vdOddComps_pairwiseDisjoint G D S)]
    exact Finset.sum_congr rfl (vdOddComps_bdry_eq G D S)]
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => by simp only [G.adj_comm v u]))
lemma vdOddComps_sum_bdry_le {N : ℕ} (G : SimpleGraph (Fin N)) (D : ℕ) (S : Finset (Fin N))
    (hdeg : ∀ v, G.degree v ≤ D) : ∑ K ∈ vdOddComps G D S, bdryDef G D K ≤ D * S.card := by
  let Cs := vdOddComps G D S
  rw [vdOddComps_sum_bdry_eq]
  calc ∑ u ∈ S, ((Cs.biUnion id).filter (G.Adj u)).card
      ≤ ∑ u ∈ S, G.degree u := Finset.sum_le_sum (fun u _ => by
          rw [← G.card_neighborFinset_eq_degree]
          exact Finset.card_le_card (fun v hv => by rw [mem_neighborFinset]; exact (Finset.mem_filter.mp hv).2))
    _ ≤ ∑ _u ∈ S, D := Finset.sum_le_sum (fun u _ => hdeg u)
    _ = D * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
theorem vd_empty_maximizes_six_profile {N : ℕ} {G : SimpleGraph (Fin N)}
    (hdeg : ∀ v, G.degree v ≤ 6) (S : Finset (Fin N))
    (hmax : ∀ T : Finset (Fin N), (vdOddComps G 6 T).card + N - T.card ≤
        (vdOddComps G 6 S).card + N - S.card)
    (hgap : 2 + S.card ≤ (vdOddComps G 6 S).card)
    (hthree : ((vdOddComps G 6 S).filter (fun K => bdryDef G 6 K < 6)).card = 3)
    (hsix : ∑ K ∈ (vdOddComps G 6 S).filter (fun K => bdryDef G 6 K < 6), bdryDef G 6 K = 6)
    (hzero : ∃ K ∈ vdOddComps G 6 S, bdryDef G 6 K = 0) :
    ∀ T : Finset (Fin N), (vdOddComps G 6 T).card + N - T.card ≤
      (vdOddComps G 6 ∅).card + N := by
  let Cs := vdOddComps G 6 S
  have hK_props := vdOddComps_properties G 6 S
  have hCs_disj := vdOddComps_pairwiseDisjoint G 6 S
  have hbdry_eq_cross := vdOddComps_bdry_eq G 6 S
  have hbdry_sum_le : ∑ K ∈ Cs, bdryDef G 6 K ≤ 6 * S.card :=
    vdOddComps_sum_bdry_le G 6 S hdeg
  let Csmall := Cs.filter (fun K => bdryDef G 6 K < 6)
  let Cbig := Cs.filter (fun K => ¬ bdryDef G 6 K < 6)
  have hCs_part : Csmall.card + Cbig.card = Cs.card := Finset.card_filter_add_card_filter_not _
  have hsum_part : ∑ K ∈ Csmall, bdryDef G 6 K + ∑ K ∈ Cbig, bdryDef G 6 K = ∑ K ∈ Cs, bdryDef G 6 K :=
    Finset.sum_filter_add_sum_filter_not Cs _ _
  have hbig_ge : 6 * Cbig.card ≤ ∑ K ∈ Cbig, bdryDef G 6 K := by
    calc 6 * Cbig.card = ∑ _K ∈ Cbig, 6 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ K ∈ Cbig, bdryDef G 6 K := Finset.sum_le_sum (fun K hK => by have := (Finset.mem_filter.mp hK).2; omega)
  change 2 + S.card ≤ Cs.card at hgap
  change Csmall.card = 3 at hthree
  change ∑ K ∈ Csmall, bdryDef G 6 K = 6 at hsix
  have hcount : Cs.card = S.card + 2 := by omega
  have htight : ∑ K ∈ Cs, bdryDef G 6 K = 6 * S.card := by omega
  let U := Cs.biUnion id
  have hcross : 6 * S.card = ∑ u ∈ S, (U.filter (G.Adj u)).card :=
    htight.symm.trans (vdOddComps_sum_bdry_eq G 6 S)
  have hSsat := separator_closed_of_saturation hdeg hcross.le
  let V := S ∪ U
  have hSU : Disjoint S U := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨K, hK, hk⟩ := Finset.mem_biUnion.mp hw
    exact Finset.disjoint_left.mp (hK_props K hK).1 hk hv
  have hVdeg (v) (hv : v ∈ V) : G.degree v = 6 := by
    rcases Finset.mem_union.mp hv with hs | hu
    · exact (hSsat v hs).1
    obtain ⟨K, hK, hk⟩ := Finset.mem_biUnion.mp hu
    exact (hK_props K hK).2.2.2.1 v hk
  have hVcl (v) (hv : v ∈ V) (w) (hadj : G.Adj v w) : w ∈ V := by
    rcases Finset.mem_union.mp hv with hs | hu
    · exact Finset.mem_union_right _ ((hSsat v hs).2 w hadj)
    obtain ⟨K, hK, hk⟩ := Finset.mem_biUnion.mp hu
    by_cases hw : w ∈ K
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨K, hK, hw⟩)
    exact Finset.mem_union_left _ ((hK_props K hK).2.2.2.2 v hk w hadj hw)
  have hUcard : U.card = 2 * (∑ K ∈ Cs, K.card / 2) + Cs.card := by
    dsimp only [U]; rw [Finset.card_biUnion hCs_disj, Finset.mul_sum]
    calc ∑ K ∈ Cs, (id K).card = ∑ K ∈ Cs, (2*(K.card/2)+1) := by
           apply Finset.sum_congr rfl
           intro K hK
           obtain ⟨j,hj⟩ := (hK_props K hK).2.1
           change K.card = _
           omega
         _ = _ := by simp [Finset.sum_add_distrib]
  obtain ⟨Z, hZ, hbZ⟩ := hzero
  change Z ∈ Cs at hZ
  have hZU : Z ⊆ U := fun _ hv => Finset.mem_biUnion.mpr ⟨Z,hZ,hv⟩
  have hZV : Z ⊆ V := hZU.trans Finset.subset_union_right
  have hZodd := (hK_props Z hZ).2.1
  have hZcl (u) (hu : u ∈ Z) (v) (hadj : G.Adj u v) : v ∈ Z := by
    by_contra hnot
    have hvS := (hK_props Z hZ).2.2.2.2 u hu v hadj hnot
    have hp := Finset.card_pos.mpr ⟨v,Finset.mem_filter.mpr ⟨hvS,hadj⟩⟩
    have hle := Finset.single_le_sum (f := fun v => (S.filter (G.Adj v)).card)
      (fun _ _ => Nat.zero_le _) hu
    have := hbdry_eq_cross Z hZ
    omega
  have hoddRem : Odd (V \ Z).card := by
    have hvc : V.card = S.card + U.card := Finset.card_union_of_disjoint hSU
    have hs := Finset.card_sdiff_add_card_eq_card hZV
    obtain ⟨j,hj⟩ := hZodd
    exact Nat.odd_iff.mpr (by omega)
  obtain ⟨K,hK,hKsub,hKne⟩ := vd_component_inside_odd_closed Z hZodd
    (fun v hv => hVdeg v (hZV hv)) hZcl
  obtain ⟨L,hL,hLsub,_⟩ := vd_component_inside_odd_closed (V \ Z) hoddRem
    (fun v hv => hVdeg v (Finset.mem_sdiff.mp hv).1) (by
      intro v hv w hadj
      obtain ⟨hvV,hvZ⟩ := Finset.mem_sdiff.mp hv
      exact Finset.mem_sdiff.mpr ⟨hVcl v hvV w hadj, fun hw => hvZ (hZcl w hw v hadj.symm)⟩)
  have hne : K ≠ L := by
    rintro rfl
    obtain ⟨v,hv⟩ := hKne
    exact (Finset.mem_sdiff.mp (hLsub hv)).2 (hKsub hv)
  have htwo : 2 ≤ (vdOddComps G 6 ∅).card := by
    have h := Finset.card_le_card (show {K,L} ⊆ vdOddComps G 6 ∅ by
      intro Q hQ; rcases Finset.mem_insert.mp hQ with rfl | hq
      · exact hK
      · rw [Finset.mem_singleton.mp hq]; exact hL)
    simpa only [Finset.card_pair hne] using h
  intro T
  have hm := hmax T
  change _ ≤ Cs.card + N - S.card at hm
  omega
end Erdos561
end Mod28
section Mod29
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private lemma card_ge_D_add_one_of_bdry_le_nu {N D : ℕ} {G : SimpleGraph (Fin N)}
    {K : Finset (Fin N)} (hK_ne : K.Nonempty) (hb_le : bdryDef G D K ≤ D - 2) :
    D + 1 ≤ K.card := by
  by_contra hlt
  have hK_le : K.card ≤ D := by omega
  have hK_pos : 1 ≤ K.card := Finset.card_pos.mpr hK_ne
  have hdeg_le : ∀ v ∈ K, degIn G K v ≤ K.card - 1 := fun v hv => by
    unfold degIn
    have hsub : K.filter (G.Adj v) ⊆ K.erase v := fun w hw => by
      rcases Finset.mem_filter.mp hw with ⟨hwK, hvw⟩
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hvw).symm, hwK⟩
    exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_erase_of_mem hv])
  have hbdry_ge : K.card * (D - (K.card - 1)) ≤ bdryDef G D K := by
    unfold bdryDef
    calc K.card * (D - (K.card - 1)) = ∑ _v ∈ K, (D - (K.card - 1)) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ K, (D - degIn G K v) := Finset.sum_le_sum (fun v hv => Nat.sub_le_sub_left (hdeg_le v hv) D)
  have hprod_ge : D ≤ K.card * (D - (K.card - 1)) := by
    have hmul : (K.card - 1) * (D - K.card) + D = K.card * (D - (K.card - 1)) := by
      zify [hK_pos, hK_le, show K.card - 1 ≤ D by omega]; ring
    omega
  omega
private lemma matchingNum_inducedOn_le_half {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N)) :
    matchingNum (inducedOn G K) ≤ K.card / 2 := by
  obtain ⟨M, hMG, hMdeg, hMcard⟩ := hasMatchingOfSize_matchingNum (inducedOn G K)
  have hsum : ∑ v ∈ K, M.degree v = 2 * M.edgeFinset.card := by
    have hhs := M.sum_degrees_eq_twice_card_edges
    have hzero : ∀ v ∉ K, M.degree v = 0 := fun v hv => by
      rw [← M.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw; rw [mem_neighborFinset] at hw; exact hv (hMG hw).1
    have hpart : ∑ v ∈ Finset.univ \ K, M.degree v + ∑ v ∈ K, M.degree v = ∑ v : Fin N, M.degree v :=
      Finset.sum_sdiff (Finset.subset_univ K)
    have hz2 : ∑ v ∈ Finset.univ \ K, M.degree v = 0 :=
      Finset.sum_eq_zero (fun v hv => hzero v (Finset.mem_sdiff.mp hv).2)
    omega
  have hle : ∑ v ∈ K, M.degree v ≤ K.card := by
    calc ∑ v ∈ K, M.degree v ≤ ∑ _v ∈ K, 1 := Finset.sum_le_sum (fun v _ => hMdeg v)
      _ = K.card := by simp
  have heq : M.edgeFinset.card = M.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, M.coe_edgeFinset]
  omega
private lemma walk_lift_subset {N : ℕ} {G : SimpleGraph (Fin N)} {S S' : Finset (Fin N)}
    (hsub : S ⊆ S') :
    let Γ := ((⊤ : G.Subgraph).deleteVerts (S : Set (Fin N))).coe
    let Γ' := ((⊤ : G.Subgraph).deleteVerts (S' : Set (Fin N))).coe
    ∀ (a b : ((⊤ : G.Subgraph).deleteVerts (S' : Set (Fin N))).verts),
      Γ'.Walk a b →
      Γ.Reachable ⟨a.1, by have h := a.2; simp at h ⊢; exact fun hS => h (hsub hS)⟩
                  ⟨b.1, by have h := b.2; simp at h ⊢; exact fun hS => h (hsub hS)⟩ := by
  intro Γ Γ' a b w
  induction w with
  | nil => exact Reachable.refl _
  | @cons u y _ huy _ ih =>
    exact Reachable.trans (Adj.reachable ⟨by have h := u.2; simp at h ⊢; exact fun hS => h (hsub hS),
      by have h := y.2; simp at h ⊢; exact fun hS => h (hsub hS), huy.2.2⟩) ih
private lemma walk_lift_comp {N : ℕ} {G : SimpleGraph (Fin N)} {S S' : Finset (Fin N)}
    (c' : ((⊤ : G.Subgraph).deleteVerts (S : Set (Fin N))).coe.ConnectedComponent)
    (hnotS' : ∀ y : ((⊤ : G.Subgraph).deleteVerts (S : Set (Fin N))).verts,
      ((⊤ : G.Subgraph).deleteVerts (S : Set (Fin N))).coe.connectedComponentMk y = c' → y.1 ∉ S') :
    let Γ := ((⊤ : G.Subgraph).deleteVerts (S : Set (Fin N))).coe
    let Γ' := ((⊤ : G.Subgraph).deleteVerts (S' : Set (Fin N))).coe
    ∀ (a b : ((⊤ : G.Subgraph).deleteVerts (S : Set (Fin N))).verts) (w : Γ.Walk a b)
      (ha : Γ.connectedComponentMk a = c'),
      Γ'.Reachable ⟨a.1, by simp [hnotS' a ha]⟩
                   ⟨b.1, by simp [hnotS' b ((ConnectedComponent.eq.mpr ⟨w⟩).symm.trans ha)]⟩ := by
  intro Γ Γ' a b w
  induction w with
  | nil => intro ha; exact Reachable.refl _
  | @cons u y _ huy w' ih =>
    intro hu
    have hy : Γ.connectedComponentMk y = c' := (ConnectedComponent.eq.mpr huy.reachable.symm).trans hu
    exact Reachable.trans (Adj.reachable ⟨by simp [hnotS' u hu], by simp [hnotS' y hy], huy.2.2⟩) (ih hy)
private lemma walk_in_K_closed {N : ℕ} {G : SimpleGraph (Fin N)} {S A₀ : Finset (Fin N)}
    {K : Finset (Fin N)} (hK_closed : ∀ u ∈ K, ∀ w : Fin N, G.Adj u w → w ∉ K → w ∈ S) :
    let S' := S ∪ (A₀ ∩ K)
    let Γ' := ((⊤ : G.Subgraph).deleteVerts (S' : Set (Fin N))).coe
    ∀ (a b : ((⊤ : G.Subgraph).deleteVerts (S' : Set (Fin N))).verts),
      Γ'.Walk a b → a.1 ∈ K → b.1 ∈ K := by
  intro S' Γ' a b w
  induction w with
  | nil => intro ha; exact ha
  | @cons u y _ huy _ ih =>
    intro huK
    have hyK : y.1 ∈ K := by
      by_contra hy_notK
      have hyS := hK_closed u.1 huK y.1 huy.2.2 hy_notK
      have hy_not := y.2; simp [S'] at hy_not; exact hy_not.1 hyS
    exact ih hyK
private lemma walk_lift_G_to_GK {N : ℕ} {G : SimpleGraph (Fin N)} {S A₀ : Finset (Fin N)}
    {K : Finset (Fin N)} (hK_closed : ∀ u ∈ K, ∀ w : Fin N, G.Adj u w → w ∉ K → w ∈ S) :
    let S' := S ∪ (A₀ ∩ K)
    let Γ' := ((⊤ : G.Subgraph).deleteVerts (S' : Set (Fin N))).coe
    let ΓK := ((⊤ : (inducedOn G K).Subgraph).deleteVerts (A₀ : Set (Fin N))).coe
    ∀ (a b : ((⊤ : G.Subgraph).deleteVerts (S' : Set (Fin N))).verts) (w : Γ'.Walk a b) (ha : a.1 ∈ K),
      let hb : b.1 ∈ K := walk_in_K_closed hK_closed a b w ha
      ΓK.Reachable ⟨a.1, by have h := a.2; simp [S'] at h ⊢; exact fun hA0 => h.2 hA0 ha⟩
                   ⟨b.1, by have h := b.2; simp [S'] at h ⊢; exact fun hA0 => h.2 hA0 hb⟩ := by
  intro S' Γ' ΓK a b w
  induction w with
  | nil => intro ha; exact Reachable.refl _
  | @cons u y _ huy w' ih =>
    intro huK
    have hyK : y.1 ∈ K := by
      by_contra hy_notK
      have hyS := hK_closed u.1 huK y.1 huy.2.2 hy_notK
      have hy_not := y.2; simp [S'] at hy_not; exact hy_not.1 hyS
    exact Reachable.trans
      (Adj.reachable ⟨by have h := u.2; simp [S'] at h ⊢; exact fun hA0 => h.2 hA0 huK,
                      by have h := y.2; simp [S'] at h ⊢; exact fun hA0 => h.2 hA0 hyK,
                      ⟨huK, hyK, huy.2.2⟩⟩) (ih hyK)
private lemma walk_in_GK_mem_K {N : ℕ} {G : SimpleGraph (Fin N)} {A₀ K : Finset (Fin N)} :
    let ΓK := ((⊤ : (inducedOn G K).Subgraph).deleteVerts (A₀ : Set (Fin N))).coe
    ∀ (a b : ((⊤ : (inducedOn G K).Subgraph).deleteVerts (A₀ : Set (Fin N))).verts),
      ΓK.Walk a b → a.1 ∈ K → b.1 ∈ K := by
  intro ΓK a b w
  induction w with
  | nil => intro ha; exact ha
  | @cons _ _ _ huy _ ih => intro _; exact ih huy.2.2.2.1
private lemma walk_lift_GK_to_G {N : ℕ} {G : SimpleGraph (Fin N)} {S A₀ K : Finset (Fin N)}
    (hK_disjS : Disjoint K S) :
    let S' := S ∪ (A₀ ∩ K)
    let Γ' := ((⊤ : G.Subgraph).deleteVerts (S' : Set (Fin N))).coe
    let ΓK := ((⊤ : (inducedOn G K).Subgraph).deleteVerts (A₀ : Set (Fin N))).coe
    ∀ (a b : ((⊤ : (inducedOn G K).Subgraph).deleteVerts (A₀ : Set (Fin N))).verts)
      (w : ΓK.Walk a b) (ha : a.1 ∈ K),
      let hb : b.1 ∈ K := walk_in_GK_mem_K a b w ha
      Γ'.Reachable ⟨a.1, by have h := a.2; simp [S'] at h ⊢; exact ⟨fun hS => Finset.disjoint_left.mp hK_disjS ha hS, fun hA0 _ => h hA0⟩⟩
                   ⟨b.1, by have h := b.2; simp [S'] at h ⊢; exact ⟨fun hS => Finset.disjoint_left.mp hK_disjS hb hS, fun hA0 _ => h hA0⟩⟩ := by
  intro S' Γ' ΓK a b w
  induction w with
  | nil => intro ha; exact Reachable.refl _
  | @cons u y _ huy w' ih =>
    intro huK
    have hyK : y.1 ∈ K := huy.2.2.2.1
    exact Reachable.trans
      (Adj.reachable ⟨by have h := u.2; simp [S'] at h ⊢; exact ⟨fun hS => Finset.disjoint_left.mp hK_disjS huK hS, fun hA0 _ => h hA0⟩,
                      by have h := y.2; simp [S'] at h ⊢; exact ⟨fun hS => Finset.disjoint_left.mp hK_disjS hyK hS, fun hA0 _ => h hA0⟩,
                      huy.2.2.2.2⟩) (ih hyK)
private lemma vdOddComps_maximizer_matchingNum {N D : ℕ} {G : SimpleGraph (Fin N)}
    (S : Finset (Fin N))
    (hmax : ∀ S' : Finset (Fin N), (vdOddComps G D S').card + N - S'.card ≤
      (vdOddComps G D S).card + N - S.card)
    {K : Finset (Fin N)} (hK : K ∈ vdOddComps G D S) :
    matchingNum (inducedOn G K) = (K.card - 1) / 2 := by
  have hK_mem_img := (Finset.mem_filter.mp hK).1
  have hK_deg := (Finset.mem_filter.mp hK).2
  let Γ := ((⊤ : G.Subgraph).deleteVerts (S : Set (Fin N))).coe
  rcases Finset.mem_image.mp hK_mem_img with ⟨cK, hcK, hK_eq⟩
  have hcK_mem : cK ∈ Γ.oddComponents := Set.mem_toFinset.mp hcK
  have hcK_odd : Odd cK.supp.ncard := hcK_mem
  have hK_card : K.card = cK.supp.ncard := by
    rw [← hK_eq, Finset.card_image_of_injective _ Subtype.val_injective, Set.ncard_eq_toFinset_card']
  have hK_odd : Odd K.card := hK_card.symm ▸ hcK_odd
  have hle_half : matchingNum (inducedOn G K) ≤ (K.card - 1) / 2 := by
    have := matchingNum_inducedOn_le_half G K; rcases hK_odd with ⟨w, hw⟩; omega
  apply le_antisymm hle_half
  by_contra hlt; push Not at hlt
  have hK_disjS : Disjoint K S := by
    rw [← hK_eq, Finset.disjoint_left]; intro u hu huS
    rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩
    have hxV := x.2; simp at hxV; exact hxV huS
  have hK_closed : ∀ u ∈ K, ∀ w : Fin N, G.Adj u w → w ∉ K → w ∈ S := by
    intro u hu w huw hw_notK; by_contra hw_notS
    rw [← hK_eq] at hu hw_notK
    rcases Finset.mem_image.mp hu with ⟨xu, hxu, rfl⟩
    let xw : ((⊤ : G.Subgraph).deleteVerts (S : Set (Fin N))).verts := ⟨w, by simp [hw_notS]⟩
    have hadj : Γ.Adj xu xw := ⟨xu.2, xw.2, huw⟩
    have hxw : xw ∈ cK.supp := by
      rw [ConnectedComponent.mem_supp_iff]
      exact (ConnectedComponent.eq.mpr hadj.reachable.symm).trans
        ((ConnectedComponent.mem_supp_iff cK xu).mp (Set.mem_toFinset.mp hxu))
    exact hw_notK (Finset.mem_image.mpr ⟨xw, Set.mem_toFinset.mpr hxw, rfl⟩)
  set GK := inducedOn G K
  obtain ⟨A₀, hA₀⟩ := exists_tutte_berge_barrier GK
  set A := A₀ ∩ K
  let ΓK := ((⊤ : GK.Subgraph).deleteVerts (A₀ : Set (Fin N))).coe
  let oddK := ΓK.oddComponents.toFinset.filter (fun c => ∃ x ∈ c.supp, x.1 ∈ K)
  let oddOut := ΓK.oddComponents.toFinset.filter (fun c => ∀ x ∈ c.supp, x.1 ∉ K)
  have hpart : oddK.card + oddOut.card = oddCompCount GK A₀ := by
    have hdisj : Disjoint oddK oddOut := Finset.disjoint_left.mpr (fun c h1 h2 => by
      obtain ⟨x, hx, hxK⟩ := (Finset.mem_filter.mp h1).2
      exact (Finset.mem_filter.mp h2).2 x hx hxK)
    have hun : oddK ∪ oddOut = ΓK.oddComponents.toFinset := by
      ext c; simp only [oddK, oddOut, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
      · intro hc
        by_cases hex : ∃ x ∈ c.supp, x.1 ∈ K
        · exact Or.inl ⟨hc, hex⟩
        · push Not at hex; exact Or.inr ⟨hc, hex⟩
    rw [← Finset.card_union_of_disjoint hdisj, hun]
    unfold oddCompCount; rw [Set.ncard_eq_toFinset_card']
  have hoddOut_le : oddOut.card ≤ (Finset.univ \ (K ∪ A₀)).card := by
    have hex_rep : ∀ c : {c // c ∈ oddOut}, ∃ x, x ∈ c.1.supp := fun c => by
      obtain ⟨x, hx⟩ := c.1.exists_rep; exact ⟨x, (ConnectedComponent.mem_supp_iff c.1 x).mpr hx⟩
    choose frep hfrep using hex_rep
    let g : {c // c ∈ oddOut} → Fin N := fun c => (frep c).1
    have hginj : Function.Injective g := fun c₁ c₂ hEq => by
      have hxEq : frep c₁ = frep c₂ := Subtype.ext hEq
      have h1 := (ConnectedComponent.mem_supp_iff c₁.1 (frep c₁)).mp (hfrep c₁)
      have h2 := (ConnectedComponent.mem_supp_iff c₂.1 (frep c₂)).mp (hfrep c₂)
      exact Subtype.ext (h1.symm.trans (hxEq ▸ h2))
    calc oddOut.card = Fintype.card {c // c ∈ oddOut} := (Fintype.card_coe _).symm
      _ = (Finset.univ.image g).card := by rw [Finset.card_image_of_injective _ hginj, Finset.card_univ]
      _ ≤ (Finset.univ \ (K ∪ A₀)).card := Finset.card_le_card (fun v hv => by
          rcases Finset.mem_image.mp hv with ⟨c, _, rfl⟩
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hKU => ?_⟩
          rcases Finset.mem_union.mp hKU with h1 | h2
          · exact (Finset.mem_filter.mp c.2).2 (frep c) (hfrep c) h1
          · have hnotA := (frep c).2; simp at hnotA; exact hnotA h2)
  have hKA_card : (Finset.univ \ (K ∪ A₀)).card = N - (K.card + A₀.card - A.card) := by
    have h1 := Finset.card_sdiff_of_subset (Finset.subset_univ (K ∪ A₀))
    have h2 := Finset.card_union_add_card_inter K A₀
    have h3 : (Finset.univ : Finset (Fin N)).card = N := by simp
    have h4 : (K ∩ A₀).card = A.card := by rw [Finset.inter_comm]
    omega
  have hoddK_ge : A.card + 3 ≤ oddK.card := by
    have hA_le_K : A.card ≤ K.card := Finset.card_le_card Finset.inter_subset_right
    have hA_le_A0 : A.card ≤ A₀.card := Finset.card_le_card Finset.inter_subset_left
    have hKA_le_N : K.card + A₀.card - A.card ≤ N := by
      have h2 := Finset.card_union_add_card_inter K A₀
      have hle : (K ∪ A₀).card ≤ N := by simpa using Finset.card_le_univ (K ∪ A₀)
      have h4 : (K ∩ A₀).card = A.card := by rw [Finset.inter_comm]
      omega
    rcases hK_odd with ⟨w, hw⟩; omega
  let S' := S ∪ A
  have hS'_card : S'.card = S.card + A.card :=
    Finset.card_union_of_disjoint (Disjoint.mono_right Finset.inter_subset_right hK_disjS.symm)
  let Γ' := ((⊤ : G.Subgraph).deleteVerts (S' : Set (Fin N))).coe
  have hsurv_old : (vdOddComps G D S).erase K ⊆ vdOddComps G D S' := by
    intro K' hK'
    have hne : K' ≠ K := (Finset.mem_erase.mp hK').1
    have hK'S := (Finset.mem_erase.mp hK').2
    have hK'deg := (Finset.mem_filter.mp hK'S).2
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hK'S).1 with ⟨c', hc', hK'_eq⟩
    have hdisjKK' : Disjoint K K' := by
      rw [← hK_eq, ← hK'_eq, Finset.disjoint_left]; intro v hv1 hv2
      rcases Finset.mem_image.mp hv1 with ⟨x1, hx1, rfl⟩
      rcases Finset.mem_image.mp hv2 with ⟨x2, hx2, hEq⟩
      have hcEq : cK = c' :=
        ((ConnectedComponent.mem_supp_iff cK x1).mp (Set.mem_toFinset.mp hx1)).symm.trans
          ((Subtype.ext hEq.symm : x1 = x2) ▸ (ConnectedComponent.mem_supp_iff c' x2).mp (Set.mem_toFinset.mp hx2))
      exact hne (by rw [← hK_eq, ← hK'_eq, hcEq])
    have hnotS' : ∀ y : ((⊤ : G.Subgraph).deleteVerts (S : Set (Fin N))).verts,
        Γ.connectedComponentMk y = c' → y.1 ∉ S' := fun y hy hyS' => by
      rcases Finset.mem_union.mp hyS' with h1 | h2
      · have := y.2; simp at this; exact this h1
      · have hyK' : y.1 ∈ K' := by rw [← hK'_eq]; exact Finset.mem_image.mpr ⟨y, Set.mem_toFinset.mpr ((ConnectedComponent.mem_supp_iff c' y).mpr hy), rfl⟩
        exact Finset.disjoint_left.mp hdisjKK' (Finset.mem_inter.mp h2).2 hyK'
    obtain ⟨x0, hx0⟩ := c'.exists_rep
    let x0' : ((⊤ : G.Subgraph).deleteVerts (S' : Set (Fin N))).verts := ⟨x0.1, by simp [hnotS' x0 hx0]⟩
    let c'' := Γ'.connectedComponentMk x0'
    have hsupp_eq : c''.supp.toFinset.image Subtype.val = K' := by
      ext v; simp only [Finset.mem_image, Set.mem_toFinset, ConnectedComponent.mem_supp_iff]
      constructor
      · rintro ⟨xv, hxv, rfl⟩
        rcases ConnectedComponent.eq.mp hxv.symm with ⟨w⟩
        have hreach0 := walk_lift_subset Finset.subset_union_left x0' xv w
        rw [← hK'_eq]
        exact Finset.mem_image.mpr ⟨⟨xv.1, by have h := xv.2; simp [S'] at h ⊢; exact h.1⟩,
          Set.mem_toFinset.mpr ((ConnectedComponent.mem_supp_iff c' _).mpr ((ConnectedComponent.eq.mpr hreach0.symm).trans hx0)), rfl⟩
      · intro hvK'; rw [← hK'_eq] at hvK'
        rcases Finset.mem_image.mp hvK' with ⟨xv, hxv, rfl⟩
        have hxv_eq : Γ.connectedComponentMk xv = c' := (ConnectedComponent.mem_supp_iff c' xv).mp (Set.mem_toFinset.mp hxv)
        rcases ConnectedComponent.eq.mp (hx0.trans hxv_eq.symm) with ⟨w⟩
        have hreach' := walk_lift_comp c' hnotS' x0 xv w hx0
        exact ⟨⟨xv.1, by simp [hnotS' xv hxv_eq]⟩, ConnectedComponent.eq.mpr hreach'.symm, rfl⟩
    have hc''_odd : Odd c''.supp.ncard := by
      have h1 : (c''.supp.toFinset.image Subtype.val).card = c''.supp.ncard := by
        rw [Finset.card_image_of_injective _ Subtype.val_injective, Set.ncard_eq_toFinset_card']
      have h2 : K'.card = c'.supp.ncard := by
        rw [← hK'_eq, Finset.card_image_of_injective _ Subtype.val_injective, Set.ncard_eq_toFinset_card']
      have hc'_mem : c' ∈ Γ.oddComponents := Set.mem_toFinset.mp hc'
      have hc'_odd : Odd c'.supp.ncard := hc'_mem
      rw [hsupp_eq, h2] at h1; rw [← h1]; exact hc'_odd
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨c'', Set.mem_toFinset.mpr hc''_odd, hsupp_eq⟩, hK'deg⟩
  let newComps : Finset (Finset (Fin N)) := oddK.image (fun c => c.supp.toFinset.image Subtype.val)
  have hnew_card : newComps.card = oddK.card := by
    refine Finset.card_image_of_injOn (fun c₁ hc₁ c₂ hc₂ hEq => ?_)
    obtain ⟨x₁, hx₁, _⟩ := (Finset.mem_filter.mp hc₁).2
    have hmem2 : x₁.1 ∈ c₂.supp.toFinset.image Subtype.val :=
      hEq ▸ Finset.mem_image.mpr ⟨x₁, Set.mem_toFinset.mpr hx₁, rfl⟩
    rcases Finset.mem_image.mp hmem2 with ⟨x₂, hx₂, hxEq⟩
    exact ((ConnectedComponent.mem_supp_iff c₁ x₁).mp hx₁).symm.trans
      ((Subtype.ext hxEq.symm : x₁ = x₂) ▸ (ConnectedComponent.mem_supp_iff c₂ x₂).mp (Set.mem_toFinset.mp hx₂))
  have hnew_sub : newComps ⊆ vdOddComps G D S' := by
    intro C hC; rcases Finset.mem_image.mp hC with ⟨c, hc, rfl⟩
    have hc_mem : c ∈ ΓK.oddComponents := Set.mem_toFinset.mp (Finset.mem_filter.mp hc).1
    have hc_odd : Odd c.supp.ncard := hc_mem
    obtain ⟨x0, hx0, hx0K⟩ := (Finset.mem_filter.mp hc).2
    have hC_subK : ∀ x ∈ c.supp, x.1 ∈ K := fun x hx => by
      rcases ConnectedComponent.eq.mp (((ConnectedComponent.mem_supp_iff c x0).mp hx0).trans
        ((ConnectedComponent.mem_supp_iff c x).mp hx).symm) with ⟨w⟩
      exact walk_in_GK_mem_K x0 x w hx0K
    have hx0_notS' : x0.1 ∉ S' := fun h => by
      rcases Finset.mem_union.mp h with h1 | h2
      · exact Finset.disjoint_left.mp hK_disjS hx0K h1
      · have hnotA0 := x0.2; simp at hnotA0; exact hnotA0 (Finset.mem_inter.mp h2).1
    let x0' : ((⊤ : G.Subgraph).deleteVerts (S' : Set (Fin N))).verts := ⟨x0.1, by simp [hx0_notS']⟩
    let c' := Γ'.connectedComponentMk x0'
    have hsupp_eq : c'.supp.toFinset.image Subtype.val = c.supp.toFinset.image Subtype.val := by
      ext v; simp only [Finset.mem_image, Set.mem_toFinset, ConnectedComponent.mem_supp_iff]
      constructor
      · rintro ⟨xv, hxv, rfl⟩
        rcases ConnectedComponent.eq.mp hxv.symm with ⟨w⟩
        have hvK := walk_in_K_closed hK_closed x0' xv w hx0K
        have hrv := walk_lift_G_to_GK hK_closed x0' xv w hx0K
        refine ⟨⟨xv.1, by have h := xv.2; simp [S', A] at h ⊢; exact fun hA0 => h.2 hA0 hvK⟩, ?_, rfl⟩
        exact (ConnectedComponent.eq.mpr hrv.symm).trans ((ConnectedComponent.mem_supp_iff c x0).mp hx0)
      · rintro ⟨xv, hxv, rfl⟩
        rcases ConnectedComponent.eq.mp (((ConnectedComponent.mem_supp_iff c x0).mp hx0).trans hxv.symm) with ⟨w⟩
        have hvK := walk_in_GK_mem_K x0 xv w hx0K
        have hrv := walk_lift_GK_to_G hK_disjS x0 xv w hx0K
        refine ⟨⟨xv.1, by have h := xv.2; simp [S', A] at h ⊢; exact ⟨fun hS => Finset.disjoint_left.mp hK_disjS hvK hS, fun hA0 _ => h hA0⟩⟩, ?_, rfl⟩
        exact ConnectedComponent.eq.mpr hrv.symm
    have hc'_odd : Odd c'.supp.ncard := by
      have h1 : (c'.supp.toFinset.image Subtype.val).card = c'.supp.ncard := by
        rw [Finset.card_image_of_injective _ Subtype.val_injective, Set.ncard_eq_toFinset_card']
      have h2 : (c.supp.toFinset.image Subtype.val).card = c.supp.ncard := by
        rw [Finset.card_image_of_injective _ Subtype.val_injective, Set.ncard_eq_toFinset_card']
      rw [hsupp_eq, h2] at h1; rw [← h1]; exact hc_odd
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨c', Set.mem_toFinset.mpr hc'_odd, hsupp_eq⟩, fun v hv => ?_⟩
    rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
    exact hK_deg x.1 (hC_subK x (Set.mem_toFinset.mp hx))
  have hdisj_un : Disjoint ((vdOddComps G D S).erase K) newComps := by
    rw [Finset.disjoint_left]; intro C hC1 hC2
    have hne : C ≠ K := (Finset.mem_erase.mp hC1).1
    rcases Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hC1).2).1 with ⟨c1, _, hC1_eq⟩
    rcases Finset.mem_image.mp hC2 with ⟨c2, hc2, hC2_eq⟩
    obtain ⟨x0, hx0, hx0K⟩ := (Finset.mem_filter.mp hc2).2
    have hx0_inC : x0.1 ∈ C := by rw [← hC2_eq]; exact Finset.mem_image.mpr ⟨x0, Set.mem_toFinset.mpr hx0, rfl⟩
    rw [← hC1_eq] at hx0_inC; rcases Finset.mem_image.mp hx0_inC with ⟨x1, hx1, hx1Eq⟩
    rw [← hK_eq] at hx0K; rcases Finset.mem_image.mp hx0K with ⟨xK, hxK, hxKEq⟩
    have hcEq : c1 = cK :=
      ((ConnectedComponent.mem_supp_iff c1 x1).mp (Set.mem_toFinset.mp hx1)).symm.trans
        ((Subtype.ext (hx1Eq.trans hxKEq.symm) : x1 = xK) ▸ (ConnectedComponent.mem_supp_iff cK xK).mp (Set.mem_toFinset.mp hxK))
    exact hne (by rw [← hC1_eq, ← hK_eq, hcEq])
  have hcard_S' : ((vdOddComps G D S).erase K).card + newComps.card ≤ (vdOddComps G D S').card := by
    rw [← Finset.card_union_of_disjoint hdisj_un]
    exact Finset.card_le_card (Finset.union_subset hsurv_old hnew_sub)
  have herase := Finset.card_erase_add_one hK
  have hS'_le_N : S'.card ≤ N := by simpa using Finset.card_le_univ S'
  have hS_le_N : S.card ≤ N := by simpa using Finset.card_le_univ S
  have hmax' := hmax S'
  omega
theorem exists_vd_small_comps_nu_no_six {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, G.degree v ≤ D) (htau_pos : 1 ≤ tauAB G 1 (D - 1)) :
    ∃ Ks : List (Finset (Fin N)),
      Ks.Nodup ∧ Ks.Pairwise Disjoint ∧ Ks ≠ [] ∧
      (∀ K ∈ Ks, OddDegDComp G D K) ∧
      (∀ K ∈ Ks, matchingNum (inducedOn G K) = (K.card - 1) / 2) ∧
      G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
        (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard ∧
      (∀ K ∈ Ks, ∀ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K) ∧
      D * tauAB G 1 (D - 1) ≤ 2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum ∧
      ¬ (D = 6 ∧ 2 ≤ tauAB G 1 (D - 1) ∧ Ks.length = 3 ∧
        ∃ C ∈ Ks, ∃ A ∈ Ks, ∃ B ∈ Ks, bdryDef G D C = 4 ∧ bdryDef G D A = 2 ∧ bdryDef G D B = 0) := by
  obtain ⟨S₀, hS₀⟩ := exists_vd_tutte_berge_barrier (by omega) hdeg htau_pos
  obtain ⟨S₁, _, hS₁max⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset (Fin N)))
    (fun T => (vdOddComps G D T).card + N - T.card) ⟨S₀, Finset.mem_univ _⟩
  let EmptyMax := ∀ T : Finset (Fin N), (vdOddComps G D T).card + N - T.card ≤
      (vdOddComps G D ∅).card + N
  let S : Finset (Fin N) := if EmptyMax then ∅ else S₁
  have hSmax (T : Finset (Fin N)) (_hT : T ∈ (Finset.univ : Finset (Finset (Fin N)))) :
      (vdOddComps G D T).card + N - T.card ≤ (vdOddComps G D S).card + N - S.card := by
    by_cases hem : EmptyMax
    · simpa [S,hem] using hem T
    · simpa [S,hem] using hS₁max T (Finset.mem_univ _)
  have hS : tauAB G 1 (D - 1) + S.card ≤ (vdOddComps G D S).card := by
    have h1 := hSmax S₀ (Finset.mem_univ _)
    have hle1 : S.card ≤ N := by simpa using Finset.card_le_univ S
    have hle2 : S₀.card ≤ N := by simpa using Finset.card_le_univ S₀
    omega
  let Cs := vdOddComps G D S
  have hK_props := vdOddComps_properties G D S
  have hCs_disj := vdOddComps_pairwiseDisjoint G D S
  have hbdry_eq_cross := vdOddComps_bdry_eq G D S
  have hbdry_sum_le : ∑ K ∈ Cs, bdryDef G D K ≤ D * S.card :=
    vdOddComps_sum_bdry_le G D S hdeg
  let Csmall := Cs.filter (fun K => bdryDef G D K < D)
  let Cbig := Cs.filter (fun K => ¬ bdryDef G D K < D)
  have hCs_part : Csmall.card + Cbig.card = Cs.card := Finset.card_filter_add_card_filter_not _
  have hsum_part : ∑ K ∈ Csmall, bdryDef G D K + ∑ K ∈ Cbig, bdryDef G D K = ∑ K ∈ Cs, bdryDef G D K :=
    Finset.sum_filter_add_sum_filter_not Cs _ _
  have hbig_ge : D * Cbig.card ≤ ∑ K ∈ Cbig, bdryDef G D K := by
    calc D * Cbig.card = ∑ _K ∈ Cbig, D := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ K ∈ Cbig, bdryDef G D K := Finset.sum_le_sum (fun K hK => by have := (Finset.mem_filter.mp hK).2; omega)
  have hsmall_comp : ∀ K ∈ Csmall, OddDegDComp G D K := by
    intro K hK; have hKCs := (Finset.mem_filter.mp hK).1; have hblt := (Finset.mem_filter.mp hK).2
    rcases hK_props K hKCs with ⟨_, ⟨w, hw⟩, hconn, hdegK, _⟩
    have h2 := inducedOn_twice_edges G K
    have hsum_deg : ∑ v ∈ K, degIn G K v + bdryDef G D K = D * K.card := by
      unfold bdryDef; rw [← Finset.sum_add_distrib]
      calc ∑ v ∈ K, (degIn G K v + (D - degIn G K v)) = ∑ _v ∈ K, D :=
            Finset.sum_congr rfl (fun v hv => by
              have hle : degIn G K v ≤ G.degree v := by
                rw [← G.card_neighborFinset_eq_degree]; unfold degIn
                exact Finset.card_le_card (fun w' hw' => by rw [mem_neighborFinset]; exact (Finset.mem_filter.mp hw').2)
              have := hdegK v hv; omega)
        _ = D * K.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hw, ← h2] at hsum_deg
    have hmul : D * (2 * w + 1) = 2 * (D * w) + D := by ring
    have hb_par : (D - bdryDef G D K) % 2 = 0 := by omega
    have hb_le : bdryDef G D K ≤ D - 2 := by omega
    have hKge := card_ge_D_add_one_of_bdry_le_nu (Finset.card_pos.mp (by omega)) hb_le
    refine ⟨hconn, ⟨w, hw⟩, hKge, fun ⟨t, ht⟩ => by omega, hdegK, hb_le, hb_par⟩
  have hkey : D * tauAB G 1 (D - 1) ≤ ∑ K ∈ Csmall, (D - bdryDef G D K) := by
    have h1 : D * (tauAB G 1 (D - 1) + S.card) ≤ D * (Csmall.card + Cbig.card) :=
      Nat.mul_le_mul_left D (hCs_part.symm ▸ hS)
    have hadd : ∑ K ∈ Csmall, (D - bdryDef G D K) + ∑ K ∈ Csmall, bdryDef G D K = D * Csmall.card := by
      rw [← Finset.sum_add_distrib]
      calc ∑ K ∈ Csmall, ((D - bdryDef G D K) + bdryDef G D K) = ∑ _K ∈ Csmall, D :=
            Finset.sum_congr rfl (fun K hK => by have := (Finset.mem_filter.mp hK).2; omega)
        _ = D * Csmall.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hmul1 : D * (tauAB G 1 (D - 1) + S.card) = D * tauAB G 1 (D - 1) + D * S.card := Nat.mul_add ..
    have hmul2 : D * (Csmall.card + Cbig.card) = D * Csmall.card + D * Cbig.card := Nat.mul_add ..
    omega
  let Ks : List (Finset (Fin N)) := Csmall.toList
  have hnd : Ks.Nodup := Finset.nodup_toList Csmall
  have hmem_Ks : ∀ K, K ∈ Ks ↔ K ∈ Csmall := fun K => Finset.mem_toList
  have hdisj : Ks.Pairwise Disjoint := by
    rw [List.pairwise_iff_getElem]; intro i j hi hj hij
    have hne : Ks[i] ≠ Ks[j] := fun hEq => by
      have hinj := List.nodup_iff_injective_getElem.mp hnd
      have hfin : (⟨i, hi⟩ : Fin Ks.length) = ⟨j, hj⟩ := hinj hEq
      exact Nat.ne_of_lt hij (congrArg Fin.val hfin)
    exact hCs_disj (Finset.mem_filter.mp ((hmem_Ks _).mp (List.getElem_mem hi))).1
      (Finset.mem_filter.mp ((hmem_Ks _).mp (List.getElem_mem hj))).1 hne
  have hcomp_Ks : ∀ K ∈ Ks, OddDegDComp G D K := fun K hK => hsmall_comp K ((hmem_Ks K).mp hK)
  have hnu_Ks : ∀ K ∈ Ks, matchingNum (inducedOn G K) = (K.card - 1) / 2 := fun K hK =>
    vdOddComps_maximizer_matchingNum S (fun S' => hSmax S' (Finset.mem_univ _))
      (Finset.mem_filter.mp ((hmem_Ks K).mp hK)).1
  have he_const_twice : 2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum =
      ∑ K ∈ Csmall, (D - bdryDef G D K) := by
    have htoF : Ks.toFinset = Csmall := by ext K; simp [hmem_Ks]
    rw [show (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum = ∑ K ∈ Csmall, (D - bdryDef G D K) / 2 by
      rw [← htoF, List.sum_toFinset _ hnd], Finset.mul_sum]
    exact Finset.sum_congr rfl (fun K hK => by have := (hsmall_comp K hK).hb_par; omega)
  have hkey_Ks : D * tauAB G 1 (D - 1) ≤ 2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum := by omega
  have hKne : Ks ≠ [] := fun hemp => by rw [hemp] at hkey_Ks; simp at hkey_Ks; omega
  have he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard := by
    have h1 := delIntEdgesList_edges_sum G Ks hdisj
    have hsum_eq : ∀ L : List (Finset (Fin N)), (∀ K ∈ L, OddDegDComp G D K) →
        (L.map (fun K => (inducedOn G K).edgeSet.ncard)).sum =
          D * (L.map (fun K => (K.card - 1) / 2)).sum +
          (L.map (fun K => (D - bdryDef G D K) / 2)).sum := by
      intro L; induction L with
      | nil => intro _; simp
      | cons K L' ih =>
        intro hL; simp only [List.map_cons, List.sum_cons]
        have hK := oddDegDComp_edges (hL K (List.mem_cons_self ..))
        have hih := ih (fun C hC => hL C (List.mem_cons_of_mem _ hC))
        have hmul : D * ((K.card - 1) / 2 + (L'.map (fun C => (C.card - 1) / 2)).sum) =
            D * ((K.card - 1) / 2) + D * (L'.map (fun C => (C.card - 1) / 2)).sum := Nat.mul_add ..
        omega
    rw [hsum_eq Ks hcomp_Ks] at h1; exact h1
  refine ⟨Ks, hnd, hdisj, hKne, hcomp_Ks, hnu_Ks, he_del,
    fun K hK v hv => delIntEdgesList_deg_le_bdry Ks hK (hcomp_Ks K hK).hdeg_G hv, hkey_Ks, ?_⟩
  rintro ⟨rfl, htau, hlen, C, hC, A, hA, B, hB, hC4, hA2, hB0⟩
  have hCA : C ≠ A := by rintro rfl; omega
  have hAB : A ≠ B := by rintro rfl; omega
  have hCB : C ≠ B := by rintro rfl; omega
  have hthree : Csmall.card = 3 := by simpa [Ks] using hlen
  have hsub : {C,A,B} ⊆ Csmall := by
    intro K hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact (hmem_Ks _).mp hC
    · exact (hmem_Ks _).mp hA
    · exact (hmem_Ks _).mp hB
  have heq : {C,A,B} = Csmall := Finset.eq_of_subset_of_card_le hsub (by
    simp [hthree, hCA, hAB, hCB])
  have hsix : ∑ K ∈ Csmall, bdryDef G 6 K = 6 := by
    rw [← heq]
    simp [hCA,hAB,hCB,hC4,hA2,hB0]
  have hem : EmptyMax := vd_empty_maximizes_six_profile hdeg S (fun T => hSmax T (Finset.mem_univ _))
    (by omega) hthree hsix ⟨B, (Finset.mem_filter.mp ((hmem_Ks _).mp hB)).1, hB0⟩
  have hse : S = ∅ := by simp [S,hem]
  have hc := hbdry_eq_cross C (Finset.mem_filter.mp ((hmem_Ks _).mp hC)).1
  simp only [hse,Finset.filter_empty,Finset.card_empty,Finset.sum_const_zero] at hc
  omega
theorem exists_vd_small_comps_nu {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, G.degree v ≤ D) (htau_pos : 1 ≤ tauAB G 1 (D - 1)) :
    ∃ Ks : List (Finset (Fin N)),
      Ks.Nodup ∧ Ks.Pairwise Disjoint ∧ Ks ≠ [] ∧
      (∀ K ∈ Ks, OddDegDComp G D K) ∧
      (∀ K ∈ Ks, matchingNum (inducedOn G K) = (K.card - 1) / 2) ∧
      G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
        (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard ∧
      (∀ K ∈ Ks, ∀ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K) ∧
      D * tauAB G 1 (D - 1) ≤ 2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum := by
  obtain ⟨Ks, hn, hd, hne, hc, hm, he, hde, hcredit, _⟩ :=
    exists_vd_small_comps_nu_no_six hD hdeg htau_pos
  exact ⟨Ks, hn, hd, hne, hc, hm, he, hde, hcredit⟩
private lemma selective_drop_arith {D W ec ek : ℕ} (hD : 3 ≤ D) (hW : 2 ≤ W)
    (h1 : D * W ≤ 2 * ec) (h2 : 2 * ek ≤ D) (h3 : D = 3 → ek ≤ 1) (hek_le : ek ≤ ec) :
    W ≤ ec - ek := by
  by_cases hD3 : D = 3
  · subst hD3; have := h3 rfl; omega
  · have hD4 : 4 ≤ D := by omega
    have hmul : 4 * (W - 1) ≤ D * (W - 1) := Nat.mul_le_mul_right (W - 1) hD4
    have hdist : D * (W - 1) + D = D * W := by
      have : (W - 1) + 1 = W := by omega
      conv_rhs => rw [← this, Nat.mul_add, mul_one]
    omega
theorem selective_drop_Kstar {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {W_top : ℕ} (hW : 2 ≤ W_top)
    (he_tau : D * W_top ≤ 2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks) :
    W_top ≤ ((Ks.erase K_star).map (fun K => (D - bdryDef G D K) / 2)).sum := by
  have hsum : (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum =
      (D - bdryDef G D K_star) / 2 + ((Ks.erase K_star).map (fun K => (D - bdryDef G D K) / 2)).sum := by
    have htf1 := List.sum_toFinset (fun K => (D - bdryDef G D K) / 2) hnd
    have htf2 := List.sum_toFinset (fun K => (D - bdryDef G D K) / 2) (hnd.erase K_star)
    have htoF : (Ks.erase K_star).toFinset = Ks.toFinset.erase K_star := by
      ext K; simp [hnd.mem_erase_iff]
    rw [htoF] at htf2
    have hadd := Finset.add_sum_erase Ks.toFinset (fun K => (D - bdryDef G D K) / 2) (List.mem_toFinset.mpr hK)
    omega
  have hKcomp := hcomp K_star hK
  have h2 : 2 * ((D - bdryDef G D K_star) / 2) ≤ D := by omega
  have h3 : D = 3 → (D - bdryDef G D K_star) / 2 ≤ 1 := fun hD3 => by
    subst hD3; have := hKcomp.hb_par; have := hKcomp.hb_le; omega
  have hres := selective_drop_arith hD hW he_tau h2 h3 (by omega)
  omega
end Erdos561
end Mod29
section Mod30
open SimpleGraph Finset
open scoped Classical
namespace Erdos561
theorem tauAB_le_sum_max_one_bdry {N D α β : ℕ} {G : SimpleGraph (Fin N)}
    (Ks : List (Finset (Fin N))) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, LovaszComp G D α β K)
    (hrem_col : HasABColoring (delIntEdgesList G Ks) α β) :
    tauAB G α β ≤ (Ks.map (fun K => max 1 (bdryDef G D K))).sum := by
  set G_rem := delIntEdgesList G Ks
  have hGrem_deg : ∀ K ∈ Ks, ∀ v ∈ K, G_rem.degree v = D - degIn G K v := by
    intro K hK v hv
    rw [degree_delIntEdgesList_of_mem G hdisj hK hv, (hcomp K hK).hdeg_G v hv]
  have hex_UK : ∀ K : {K // K ∈ Ks}, ∃ U_K : Finset (Fin N),
      U_K ⊆ K.1 ∧ U_K.card ≤ max 1 (bdryDef G D K.1) ∧
      (∀ v ∈ K.1, 1 ≤ G_rem.degree v → v ∈ U_K) ∧
      HasABColoring (deleteVertsEdges (inducedOn G K.1) U_K) α β := by
    rintro ⟨K, hK⟩
    have hKc := hcomp K hK
    by_cases hb0 : bdryDef G D K = 0
    · obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by rw [lovaszComp_card_eq hKc]; omega : 0 < K.card)
      refine ⟨{v₀}, Finset.singleton_subset_iff.mpr hv₀, by simp, fun v hv hpos => ?_, hKc.hcol_b0 hb0 v₀ hv₀⟩
      have hdv := hGrem_deg K hK v hv
      have hle : D - degIn G K v ≤ bdryDef G D K :=
        Finset.single_le_sum (f := fun x => D - degIn G K x) (fun _ _ => Nat.zero_le _) hv
      omega
    · let U_K := K.filter (fun v => 1 ≤ G_rem.degree v)
      have hUK_card : U_K.card ≤ bdryDef G D K := by
        calc U_K.card = ∑ _v ∈ U_K, 1 := by simp
          _ ≤ ∑ v ∈ U_K, G_rem.degree v := Finset.sum_le_sum (fun v hv => (Finset.mem_filter.mp hv).2)
          _ ≤ ∑ v ∈ K, G_rem.degree v := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ = bdryDef G D K := Finset.sum_congr rfl (fun v hv => hGrem_deg K hK v hv)
      refine ⟨U_K, Finset.filter_subset _ _, le_trans hUK_card (le_max_right _ _),
        fun v hv hpos => Finset.mem_filter.mpr ⟨hv, hpos⟩,
        hasABColoring_mono (deleteVertsEdges_le _ _) (hKc.hcol_bpos (by omega))⟩
  choose fU hfU_sub hfU_card hfU_bdry hfU_col using hex_UK
  let U : Finset (Fin N) := Ks.toFinset.attach.biUnion (fun K => fU ⟨K.1, List.mem_toFinset.mp K.2⟩)
  have hU_card : U.card ≤ (Ks.map (fun K => max 1 (bdryDef G D K))).sum := by
    have haux : ∀ (L : List (Finset (Fin N))) (hL : ∀ K ∈ L, K ∈ Ks),
        (L.toFinset.attach.biUnion (fun K => fU ⟨K.1, hL K.1 (List.mem_toFinset.mp K.2)⟩)).card ≤
          (L.map (fun K => max 1 (bdryDef G D K))).sum := by
      intro L; induction L with
      | nil => intro _; simp
      | cons K L' ihL =>
        intro hL
        have hsub : ((K :: L').toFinset.attach.biUnion (fun C => fU ⟨C.1, hL C.1 (List.mem_toFinset.mp C.2)⟩)) ⊆
            fU ⟨K, hL K (List.mem_cons_self ..)⟩ ∪
              (L'.toFinset.attach.biUnion (fun C => fU ⟨C.1, hL C.1 (List.mem_cons_of_mem _ (List.mem_toFinset.mp C.2))⟩)) := by
          intro v hv
          rcases Finset.mem_biUnion.mp hv with ⟨⟨C, hC⟩, _, hvU⟩
          rw [List.mem_toFinset] at hC
          rcases List.mem_cons.mp hC with rfl | hCL'
          · exact Finset.mem_union_left _ hvU
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨C, List.mem_toFinset.mpr hCL'⟩, Finset.mem_attach _ _, hvU⟩)
        have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        have hcK : (fU ⟨K, hL K (List.mem_cons_self ..)⟩).card ≤ max 1 (bdryDef G D K) :=
          hfU_card ⟨K, hL K (List.mem_cons_self ..)⟩
        have hih := ihL (fun C hC => hL C (List.mem_cons_of_mem _ hC))
        rw [List.map_cons, List.sum_cons]; omega
    exact haux Ks (fun _ h => h)
  obtain ⟨R_rem, hRrem_le, hRrem_deg, hBrem_deg⟩ := hrem_col
  have hex_RK : ∀ K : {K // K ∈ Ks}, ∃ R_K : SimpleGraph (Fin N),
      R_K ≤ deleteVertsEdges (inducedOn G K.1) (fU K) ∧
      (∀ v : Fin N, R_K.degree v ≤ α) ∧
      (∀ v : Fin N, (deleteVertsEdges (inducedOn G K.1) (fU K) \ R_K).degree v ≤ β) := fun K => by
    obtain ⟨R_K, h1, h2, h3⟩ := hfU_col K
    exact ⟨R_K, h1, fun v => h2 v, fun v => h3 v⟩
  choose fR hfR_le hfR_deg hfB_deg using hex_RK
  set G' := deleteVertsEdges G U
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => G'.Adj x y ∧
        ((G_rem.Adj x y ∧ R_rem.Adj x y) ∨
          (∃ (K : {K // K ∈ Ks}), (fR K).Adj x y))
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.imp (fun ⟨a, b⟩ => ⟨a.symm, b.symm⟩)
        (fun ⟨K, hK⟩ => ⟨K, hK.symm⟩)⟩⟩
      loopless := ⟨fun x ⟨h1, _⟩ => G'.loopless.irrefl x h1⟩ }
  have hRle : R ≤ G' := fun _ _ h => h.1
  have hpw_disj : ∀ K₁ ∈ Ks, ∀ K₂ ∈ Ks, K₁ ≠ K₂ → Disjoint K₁ K₂ := by
    exact fun _ h₁ _ h₂ hne => hdisj.forall h₁ h₂ hne
  have hno_Grem_in_K : ∀ K ∈ Ks, ∀ v ∈ K, v ∉ U → ∀ w : Fin N, ¬ G_rem.Adj v w := by
    intro K hK v hv hvU w hadj
    have hpos : 1 ≤ G_rem.degree v := by
      rw [← G_rem.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset _ _ _).mpr hadj⟩
    have hvUK : v ∈ fU ⟨K, hK⟩ := hfU_bdry ⟨K, hK⟩ v hv hpos
    exact hvU (Finset.mem_biUnion.mpr ⟨⟨K, List.mem_toFinset.mpr hK⟩, Finset.mem_attach _ _, hvUK⟩)
  have hcol : HasABColoring G' α β := by
    refine ⟨R, hRle, fun v => ?_, fun v => ?_⟩
    · by_cases hvU : v ∈ U
      · have h0 : R.degree v = 0 := by
          rw [← R.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw; exact ((mem_neighborFinset _ _ _).mp hw).1.2.1 hvU
        omega
      · by_cases hvK : ∃ K ∈ Ks, v ∈ K
        · obtain ⟨K, hK, hvK⟩ := hvK
          have hsub : R.neighborFinset v ⊆ (fR ⟨K, hK⟩).neighborFinset v := fun w hw => by
            rw [mem_neighborFinset] at hw ⊢
            rcases hw.2 with ⟨hrem, _⟩ | ⟨K', hRK'⟩
            · exact absurd hrem (hno_Grem_in_K K hK v hvK hvU w)
            · have hvK' : v ∈ K'.1 := (hfR_le K' hRK').1.1
              have hEq : K' = ⟨K, hK⟩ := Subtype.ext (by
                by_contra hne; exact Finset.disjoint_left.mp (hpw_disj K hK K'.1 K'.2 (Ne.symm hne)) hvK hvK')
              rw [← hEq]; exact hRK'
          calc R.degree v = (R.neighborFinset v).card := (R.card_neighborFinset_eq_degree v).symm
            _ ≤ ((fR ⟨K, hK⟩).neighborFinset v).card := Finset.card_le_card hsub
            _ = (fR ⟨K, hK⟩).degree v := (fR ⟨K, hK⟩).card_neighborFinset_eq_degree v
            _ ≤ α := hfR_deg ⟨K, hK⟩ v
        · push Not at hvK
          have hsub : R.neighborFinset v ⊆ R_rem.neighborFinset v := fun w hw => by
            rw [mem_neighborFinset] at hw ⊢
            rcases hw.2 with ⟨_, hRr⟩ | ⟨K', hRK'⟩
            · exact hRr
            · exact absurd (hfR_le K' hRK').1.1 (hvK K'.1 K'.2)
          calc R.degree v = (R.neighborFinset v).card := (R.card_neighborFinset_eq_degree v).symm
            _ ≤ (R_rem.neighborFinset v).card := Finset.card_le_card hsub
            _ = R_rem.degree v := R_rem.card_neighborFinset_eq_degree v
            _ ≤ α := hRrem_deg v
    · by_cases hvU : v ∈ U
      · have h0 : (G' \ R).degree v = 0 := by
          rw [← (G' \ R).card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw; exact ((mem_neighborFinset _ _ _).mp hw).1.2.1 hvU
        omega
      · by_cases hvK : ∃ K ∈ Ks, v ∈ K
        · obtain ⟨K, hK, hvK⟩ := hvK
          have hsub : (G' \ R).neighborFinset v ⊆ (deleteVertsEdges (inducedOn G K) (fU ⟨K, hK⟩) \ fR ⟨K, hK⟩).neighborFinset v := fun w hw => by
            rw [mem_neighborFinset] at hw ⊢
            have hGvw : G.Adj v w := hw.1.1
            have hnot_rem : ¬ G_rem.Adj v w := hno_Grem_in_K K hK v hvK hvU w
            obtain ⟨_, K', hK', hvK', hwK'⟩ := adj_sdiff_delIntEdgesList ⟨hGvw, hnot_rem⟩
            have hEq : K' = K := by
              by_contra hne; exact Finset.disjoint_left.mp (hpw_disj K hK K' hK' (Ne.symm hne)) hvK hvK'
            rw [hEq] at hvK' hwK'
            have hv_notfU : v ∉ fU ⟨K, hK⟩ := fun h => hvU (Finset.mem_biUnion.mpr ⟨⟨K, List.mem_toFinset.mpr hK⟩, Finset.mem_attach _ _, h⟩)
            have hw_notfU : w ∉ fU ⟨K, hK⟩ := fun h => hw.1.2.2 (Finset.mem_biUnion.mpr ⟨⟨K, List.mem_toFinset.mpr hK⟩, Finset.mem_attach _ _, h⟩)
            refine ⟨⟨⟨hvK', hwK', hGvw⟩, hv_notfU, hw_notfU⟩, fun hRK => hw.2 ⟨hw.1, Or.inr ⟨⟨K, hK⟩, hRK⟩⟩⟩
          calc (G' \ R).degree v = ((G' \ R).neighborFinset v).card := ((G' \ R).card_neighborFinset_eq_degree v).symm
            _ ≤ ((deleteVertsEdges (inducedOn G K) (fU ⟨K, hK⟩) \ fR ⟨K, hK⟩).neighborFinset v).card := Finset.card_le_card hsub
            _ = (deleteVertsEdges (inducedOn G K) (fU ⟨K, hK⟩) \ fR ⟨K, hK⟩).degree v :=
                (deleteVertsEdges (inducedOn G K) (fU ⟨K, hK⟩) \ fR ⟨K, hK⟩).card_neighborFinset_eq_degree v
            _ ≤ β := hfB_deg ⟨K, hK⟩ v
        · push Not at hvK
          have hsub : (G' \ R).neighborFinset v ⊆ (G_rem \ R_rem).neighborFinset v := fun w hw => by
            rw [mem_neighborFinset] at hw ⊢
            have hGvw : G.Adj v w := hw.1.1
            have hrem : G_rem.Adj v w := by
              by_contra hnot_rem
              obtain ⟨_, K', hK', hvK', _⟩ := adj_sdiff_delIntEdgesList ⟨hGvw, hnot_rem⟩
              exact hvK K' hK' hvK'
            exact ⟨hrem, fun hRr => hw.2 ⟨hw.1, Or.inl ⟨hrem, hRr⟩⟩⟩
          calc (G' \ R).degree v = ((G' \ R).neighborFinset v).card := ((G' \ R).card_neighborFinset_eq_degree v).symm
            _ ≤ ((G_rem \ R_rem).neighborFinset v).card := Finset.card_le_card hsub
            _ = (G_rem \ R_rem).degree v := (G_rem \ R_rem).card_neighborFinset_eq_degree v
            _ ≤ β := hBrem_deg v
  exact le_trans (tauAB_le_of_coloring hcol) hU_card
end Erdos561
end Mod30
section Mod31
open SimpleGraph Finset
open scoped Classical
namespace Erdos561
section Step3Foundations
lemma greedyAbsorbCount_le_c (L : List ℕ) (v c : ℕ) : greedyAbsorbCount L v c ≤ c :=
  greedyAbsorbCount_le_cap L v c
lemma greedyAbsorbCount_le_div {L : List ℕ} {z : ℕ} (hL : ∀ s ∈ L, z ≤ s) (v c : ℕ) :
    greedyAbsorbCount L v c * (z + 1) ≤ v := by
  induction L generalizing v c with
  | nil => simp [greedyAbsorbCount]
  | cons s rest ih =>
    cases c with
    | zero => simp [greedyAbsorbCount]
    | succ c =>
      simp only [greedyAbsorbCount]; split_ifs with h
      · have hs : z ≤ s := hL s (List.mem_cons_self ..)
        have hih := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)) (v - (s + 1)) c
        have hmul : (1 + greedyAbsorbCount rest (v - (s + 1)) c) * (z + 1) =
            greedyAbsorbCount rest (v - (s + 1)) c * (z + 1) + (z + 1) := by ring
        omega
      · simp
lemma remCountAt_ge_sub_c (a : List ℕ) (v c D z : ℕ) (hza : z ≤ a.headD 0) :
    countGe a z - c ≤ remCountAt a v c D 0 z := by
  unfold remCountAt
  have hmem : z ∈ Finset.Icc z (a.headD 0) := Finset.mem_Icc.mpr ⟨le_rfl, hza⟩
  have hle := Finset.le_sup (f := fun u => countGe a u - greedyAbsorbCount (eligList a u D 0) v c) hmem
  have hc := greedyAbsorbCount_le_c (eligList a z D 0) v c
  omega
lemma remCountAt_ge_sub_div (a : List ℕ) (v c D z : ℕ) (hza : z ≤ a.headD 0) :
    countGe a z - v / (z + 1) ≤ remCountAt a v c D 0 z := by
  unfold remCountAt
  have hmem : z ∈ Finset.Icc z (a.headD 0) := Finset.mem_Icc.mpr ⟨le_rfl, hza⟩
  have hle := Finset.le_sup (f := fun u => countGe a u - greedyAbsorbCount (eligList a u D 0) v c) hmem
  have hge_z : ∀ s ∈ eligList a z D 0, z ≤ s := fun s hs => by
    unfold eligList at hs
    have hp := (List.mergeSort_perm _ _).subset hs
    rw [List.mem_append] at hp
    rcases hp with h1 | h2
    · have h1' := (List.mergeSort_perm _ _).subset h1
      have := (List.mem_filter.mp h1').2; simp only [decide_eq_true_eq] at this; exact this.1
    · have h2' := (List.mergeSort_perm _ _).subset (List.mem_of_mem_take h2)
      have := (List.mem_filter.mp h2').2; simp only [decide_eq_true_eq] at this; exact this.1
  have hmul := greedyAbsorbCount_le_div hge_z v c
  have hdiv : greedyAbsorbCount (eligList a z D 0) v c ≤ v / (z + 1) :=
    Nat.le_div_iff_mul_le (Nat.succ_pos z) |>.mpr hmul
  omega
lemma layerW_singleton_ge_of_countGe {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    {u v : ℕ} (hu : 1 ≤ countGe a u) (hv : 1 ≤ countGe b v) :
    countGe a u + countGe b v - 1 ≤ layerW ({(a, b)} : Finset (List ℕ × List ℕ)) (u + v - 1) := by
  have hlenA : countGe a u ≤ a.length := List.length_filter_le _ _
  have hlenB : countGe b v ≤ b.length := List.length_filter_le _ _
  by_cases positive : 1 ≤ u + v - 1
  · let i : Fin a.length := ⟨countGe a u - 1, by omega⟩
    let j : Fin b.length := ⟨countGe b v - 1, by omega⟩
    have hi : u ≤ a[i] := (getElem_ge_iff_lt_countGe ha.2.2 i.isLt u).2 (by dsimp [i]; omega)
    have hj : v ≤ b[j] := (getElem_ge_iff_lt_countGe hb.2.2 j.isLt v).2 (by dsimp [j]; omega)
    apply (le_layerW_iff (isValidFam_singleton ⟨ha, hb⟩) positive (by omega)).2
    simp only [ellFam, Finset.sup_singleton]
    exact (Nat.sub_le_sub_right (Nat.add_le_add hi hj) 1).trans
      (le_ell_of_add (n := fun x => a[x]) (m := fun y => b[y]) i j (by dsimp [i, j]; omega))
  · simp [show u + v - 1 = 0 by omega, layerW, lenFam, Nat.card_Icc]
    omega
lemma layerW_singleton_achieved {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b) {h : ℕ}
    (hh : 1 ≤ h) (hpos : 1 ≤ layerW ({(a, b)} : Finset (List ℕ × List ℕ)) h) :
    ∃ u v : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ u + v = h + 1 ∧
      1 ≤ countGe a u ∧ 1 ≤ countGe b v ∧
      layerW ({(a, b)} : Finset (List ℕ × List ℕ)) h = countGe a u + countGe b v - 1 := by
  let kmax := layerW {(a, b)} h + 1
  have hW_eq : layerW {(a, b)} h = kmax - 1 := by simp [kmax]
  have hkmax_2 : 2 ≤ kmax := by dsimp [kmax]; omega
  have hkmax_ell : h ≤ ellPair a b kmax := by
    simpa [ellFam, kmax] using (le_layerW_iff (isValidFam_singleton ⟨ha, hb⟩) hh hpos).mp le_rfl
  have hkmax_len : kmax ≤ a.length + b.length := by
    by_contra! short
    rw [ellPair_eq_zero_of_gt short] at hkmax_ell
    omega
  obtain ⟨i, j, hij, heq⟩ := ell_achieved (isValidSeq_length_pos ha) (isValidSeq_length_pos hb)
    (n := fun r => a[r]) (m := fun r => b[r]) hkmax_2 hkmax_len
  set u := a[i]; set v := b[j]
  have heq' : ellPair a b kmax = u + v - 1 := heq
  have hu1 : 1 ≤ u := isValidSeq_pos ha i
  have hv1 : 1 ≤ v := isValidSeq_pos hb j
  set u' := min u h
  set v' := h + 1 - u'
  have hu'1 : 1 ≤ u' := by dsimp only [u']; omega
  have hv'1 : 1 ≤ v' := by dsimp only [u', v']; omega
  have huv' : u' + v' = h + 1 := by dsimp only [u', v']; omega
  have hu'_le : u' ≤ u := min_le_left _ _
  have hv'_le : v' ≤ v := by dsimp only [u', v']; omega
  have hAu_ge := (getElem_ge_iff_lt_countGe ha.2.2 i.isLt u').mp hu'_le
  have hBv_ge := (getElem_ge_iff_lt_countGe hb.2.2 j.isLt v').mp hv'_le
  have hAu1 : 1 ≤ countGe a u' := by omega
  have hBv1 : 1 ≤ countGe b v' := by omega
  have hle_W := layerW_singleton_ge_of_countGe ha hb hAu1 hBv1
  have heq_h : u' + v' - 1 = h := by omega
  rw [heq_h] at hle_W
  refine ⟨u', v', hu'1, hv'1, huv', hAu1, hBv1, ?_⟩
  omega
end Step3Foundations
end Erdos561
end Mod31
section Mod32
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma shiftFam_range_eq_dkFam (n m : List ℕ) (d k : ℕ) :
    shiftFam n m d (Finset.range (d + 1)) k = dkFam n m d k := rfl
lemma shiftFam_mono_S {n m : List ℕ} {d k : ℕ} {S₁ S₂ : Finset ℕ} (hsub : S₁ ⊆ S₂) :
    shiftFam n m d S₁ k ⊆ shiftFam n m d S₂ k := by
  intro p hp
  rcases mem_shiftFam_iff.mp hp with ⟨hne, x, hx, c, hc, h1, h2⟩
  exact mem_shiftFam_iff.mpr ⟨hne, x, hsub hx, c, hc, h1, h2⟩
lemma shiftFam_zero_singleton {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) :
    shiftFam n m 0 {0} 0 = {(n, m)} := by
  have hrange : ({0} : Finset ℕ) = Finset.range 1 := by ext x; simp
  rw [hrange, shiftFam_range_eq_dkFam]
  exact dkFam_zero_zero hn hm
def finsetAdd (S T : Finset ℕ) : Finset ℕ :=
  S.biUnion (fun x => T.image (fun w => x + w))
lemma mem_finsetAdd_iff {S T : Finset ℕ} {z : ℕ} :
    z ∈ finsetAdd S T ↔ ∃ x ∈ S, ∃ w ∈ T, x + w = z := by
  unfold finsetAdd; simp only [Finset.mem_biUnion, Finset.mem_image]
lemma finsetAdd_range_one (S : Finset ℕ) : finsetAdd S (Finset.range 1) = S := by
  ext z; simp only [mem_finsetAdd_iff, Finset.mem_range]
  constructor
  · rintro ⟨x, hx, w, hw, rfl⟩
    have hw0 : w = 0 := by omega
    subst hw0; simpa using hx
  · intro hz; exact ⟨z, hz, 0, by omega, by omega⟩
lemma finsetAdd_range_succ (S : Finset ℕ) (Δ : ℕ) :
    finsetAdd S (Finset.range (Δ + 2)) =
      finsetAdd S (Finset.range (Δ + 1)) ∪ (finsetAdd S (Finset.range (Δ + 1))).image (· + 1) := by
  ext z
  simp only [Finset.mem_union, Finset.mem_image, mem_finsetAdd_iff, Finset.mem_range]
  constructor
  · rintro ⟨x, hx, w, hw, rfl⟩
    by_cases hw0 : w = 0
    · left; exact ⟨x, hx, 0, by omega, by omega⟩
    · right; exact ⟨x + (w - 1), ⟨x, hx, w - 1, by omega, rfl⟩, by omega⟩
  · rintro (⟨x, hx, w, hw, rfl⟩ | ⟨y, ⟨x, hx, w, hw, rfl⟩, rfl⟩)
    · exact ⟨x, hx, w, by omega, rfl⟩
    · exact ⟨x, hx, w + 1, by omega, by omega⟩
lemma ellFam_shiftFam_full_shift {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d k : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d) (t : ℕ) :
    ∀ i, 2 ≤ i → ellFam (shiftFam n m (d + t) (finsetAdd S (Finset.range (t + 1))) k) i =
      ellFam (shiftFam n m d S k) (i + t) := by
  have hS_t : ∀ t, ∀ z ∈ finsetAdd S (Finset.range (t + 1)), z ≤ d + t := by
    intro t z hz
    rcases mem_finsetAdd_iff.mp hz with ⟨x, hx, w, hw, rfl⟩
    have := hS x hx; have := Finset.mem_range.mp hw; omega
  induction t with
  | zero => intro r _; simp only [Nat.add_zero, Nat.zero_add, finsetAdd_range_one]
  | succ t iht =>
    intro r hr
    have hstep := step1Fam_shiftFam hn hm (k := k) (hS_t t)
    have hval := isValidFam_shiftFam hn hm (d + t) (finsetAdd S (Finset.range (t + 1))) k
    rw [show d + (t + 1) = (d + t) + 1 by omega, finsetAdd_range_succ, ← hstep,
        ellFam_step1Fam hval hr, iht (r + 1) (by omega)]
    congr 1; omega
lemma layerW_shiftFam_full_shift {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d k : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d) (t : ℕ) {h : ℕ} (hh : 1 ≤ h) :
    layerW (shiftFam n m (d + t) (finsetAdd S (Finset.range (t + 1))) k) h =
      layerW (shiftFam n m d S k) h - t :=
  layerW_of_shifted_rows (isValidFam_shiftFam hn hm _ _ _) (isValidFam_shiftFam hn hm _ _ _)
    (ellFam_shiftFam_full_shift hn hm hS t) hh
theorem targetLFam_shiftFam_full_shift {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    (d k : ℕ) {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d) (Δ : ℕ) :
    targetLFam (shiftFam n m (d + Δ) (finsetAdd S (Finset.range (Δ + 1))) k) =
      ∑ h ∈ Finset.Icc 1 (ellFam (shiftFam n m d S k) 2),
        (layerW (shiftFam n m d S k) h - Δ) :=
  targetLFam_of_shifted_rows (isValidFam_shiftFam hn hm _ _ _) (isValidFam_shiftFam hn hm _ _ _)
    (ellFam_shiftFam_full_shift hn hm hS Δ)
def IH_shift (L_bound : ℕ) : Prop :=
  ∀ {N : ℕ} {G : SimpleGraph (Fin N)} {n m : List ℕ} {d k : ℕ} {S : Finset ℕ},
    IsValidSeq n → IsValidSeq m → (∀ x ∈ S, x ≤ d) →
    ArrowsFam G (shiftFam n m d S k) →
    targetLFam (shiftFam n m d S k) < L_bound →
    targetLFam (shiftFam n m d S k) ≤ G.edgeSet.ncard
end Erdos561
end Mod32
section Mod33
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
def IH_dk (L_bound : ℕ) : Prop :=
  ∀ {N : ℕ} {G : SimpleGraph (Fin N)} {n m : List ℕ} {d k : ℕ},
    IsValidSeq n → IsValidSeq m →
    ArrowsFam G (dkFam n m d k) →
    targetLFam (dkFam n m d k) < L_bound →
    targetLFam (dkFam n m d k) ≤ G.edgeSet.ncard
lemma hasABColoring_symm {N : ℕ} {G : SimpleGraph (Fin N)} {α β : ℕ}
    (h : HasABColoring G α β) : HasABColoring G β α :=
  (hasABColoring_comm G α β).mp h
lemma targetLFam_eq_sum_layerW_D {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F) {D : ℕ}
    (hell : ellFam F 2 = D + 1) :
    targetLFam F = ∑ h ∈ Finset.Icc 1 (D + 1), layerW F h := by
  rw [targetLFam_eq_sum_layerW hF, hell]
lemma sum_layerW_min_bounds {F : Finset (List ℕ × List ℕ)} {D Δ : ℕ} (hD : 2 ≤ D) :
    (∑ h ∈ Finset.Icc 1 (D + 1), min (layerW F h) Δ ≤
      (D - 1) * Δ + min (layerW F D) Δ + min (layerW F (D + 1)) Δ) ∧
    (∑ h ∈ Finset.Icc 1 (D + 1), min (layerW F h) Δ ≤
      D * Δ + min (layerW F (D + 1)) Δ) := by
  have hsplit1 : Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot1 : D + 1 ∉ Finset.Icc 1 D := by simp
  have hsplit2 : Finset.Icc 1 D = insert D (Finset.Icc 1 (D - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot2 : D ∉ Finset.Icc 1 (D - 1) := by simp; omega
  have hle_D : ∑ h ∈ Finset.Icc 1 D, min (layerW F h) Δ ≤ D * Δ := by
    calc ∑ h ∈ Finset.Icc 1 D, min (layerW F h) Δ
        ≤ ∑ _h ∈ Finset.Icc 1 D, Δ := Finset.sum_le_sum (fun _ _ => min_le_right _ _)
      _ = D * Δ := by simp [Nat.card_Icc]
  have hle_Dm1 : ∑ h ∈ Finset.Icc 1 (D - 1), min (layerW F h) Δ ≤ (D - 1) * Δ := by
    calc ∑ h ∈ Finset.Icc 1 (D - 1), min (layerW F h) Δ
        ≤ ∑ _h ∈ Finset.Icc 1 (D - 1), Δ := Finset.sum_le_sum (fun _ _ => min_le_right _ _)
      _ = (D - 1) * Δ := by simp [Nat.card_Icc]
  rw [hsplit1, Finset.sum_insert hnot1]
  constructor
  · rw [hsplit2, Finset.sum_insert hnot2]; omega
  · omega
end Erdos561
end Mod33
section Mod34
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
theorem no_b1_D3_D4_of_arrows_fam {N D : ℕ} (hD : D = 3 ∨ D = 4) {G : SimpleGraph (Fin N)}
    {F : Finset (List ℕ × List ℕ)} (hG : ArrowsFam G F)
    (hdeg : ∀ v : Fin N, G.degree v ≤ D) :
    ∀ p ∈ F, ∀ (h1 : 0 < p.1.length) (h2 : 0 < p.2.length),
      p.1[0]'h1 + p.2[0]'h2 = D + 2 → ¬ (3 ≤ p.1[0]'h1 ∧ 3 ≤ p.2[0]'h2) := by
  intro p hp h1 h2 hsum ⟨hx, hy⟩
  have h4 : D = 4 ∧ p.1[0]'h1 = 3 ∧ p.2[0]'h2 = 3 := by omega
  rcases h4 with ⟨rfl, hx3, hy3⟩
  have hAu : 1 ≤ countGe p.1 3 := by
    rw [countGe_eq_card_fin]
    exact Finset.card_pos.mpr ⟨⟨0, h1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
  have hBv : 1 ≤ countGe p.2 3 := by
    rw [countGe_eq_card_fin]
    exact Finset.card_pos.mpr ⟨⟨0, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
  have htau := tauAB_ge_of_arrows (hG p hp) (u := 3) (v := 3) (by omega) (by omega) hAu hBv
  have hcol : HasABColoring G 2 2 :=
    hasABColoring_even_even G 1 1 (fun v => by have := hdeg v; linarith)
  have h0 : tauAB G 2 2 = 0 := by
    have hle : tauAB G 2 2 ≤ (∅ : Finset (Fin N)).card := by
      apply tauAB_le_of_coloring; simpa [deleteVertsEdges] using hcol
    simp at hle; exact hle
  change countGe p.1 3 + countGe p.2 3 - 1 ≤ tauAB G 2 2 at htau
  omega
theorem exists_top_layer_achiever_fam {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F) (hG : ArrowsFam G F)
    (hell : ellFam F 2 = D + 1) (hdeg : ∀ v : Fin N, G.degree v ≤ D) :
    ∃ (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ F),
      let ha := isValidSeq_length_pos (hF _ hmem).1
      let hb := isValidSeq_length_pos (hF _ hmem).2
      a_top[0]'ha + b_top[0]'hb = D + 2 ∧
      2 ≤ a_top[0]'ha ∧ a_top[0]'ha ≤ D ∧
      2 ≤ b_top[0]'hb ∧ b_top[0]'hb ≤ D ∧
      layerW F (D + 1) ≤ countGe a_top (a_top[0]'ha) + countGe b_top (b_top[0]'hb) - 1 ∧
      layerW F (D + 1) ≤ tauAB G (a_top[0]'ha - 1) (b_top[0]'hb - 1) := by
  have hFne : F.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : ellFam F 2 = 0 := by simp [hemp, ellFam]
    omega
  obtain ⟨p, hp, hpmax⟩ := Finset.exists_mem_eq_sup F hFne (fun q => layerW ({q} : Finset (List ℕ × List ℕ)) (D + 1))
  rcases p with ⟨a_top, b_top⟩
  have hW_eq : layerW F (D + 1) = layerW ({(a_top, b_top)} : Finset (List ℕ × List ℕ)) (D + 1) := by
    rw [layerW_eq_sup_singleton hF (D + 1) (by omega), hpmax]
  have hW_pos : 1 ≤ layerW F (D + 1) := by
    obtain ⟨q, hq⟩ := hFne
    have h1 := isValidSeq_length_pos (hF q hq).1; have h2 := isValidSeq_length_pos (hF q hq).2
    have hle := Finset.le_sup (f := fun r : List ℕ × List ℕ => r.1.length + r.2.length - 1) hq
    change q.1.length + q.2.length - 1 ≤ lenFam F at hle
    exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by omega⟩⟩
  have ha_v : IsValidSeq a_top := (hF (a_top, b_top) hp).1
  have hb_v : IsValidSeq b_top := (hF (a_top, b_top) hp).2
  have ha := isValidSeq_length_pos ha_v; have hb := isValidSeq_length_pos hb_v
  obtain ⟨haD, hbD⟩ := head_le_of_arrows_deg_le ha_v hb_v hdeg (hG (a_top, b_top) hp)
  have hsum_le : a_top[0]'ha + b_top[0]'hb ≤ D + 2 := by
    have hle : ellPair a_top b_top 2 ≤ ellFam F 2 :=
      Finset.le_sup (f := fun r : List ℕ × List ℕ => ellPair r.1 r.2 2) hp
    have hge : a_top[0]'ha + b_top[0]'hb - 1 ≤ ellPair a_top b_top 2 :=
      le_ell_of_add (n := fun i => a_top[i]) (m := fun j => b_top[j]) ⟨0, ha⟩ ⟨0, hb⟩ rfl
    omega
  obtain ⟨u, v, hu1, hv1, huv, hAu, hBv, hWeq⟩ :=
    layerW_singleton_achieved ha_v hb_v (by omega) (hW_eq ▸ hW_pos)
  have hu_le : u ≤ a_top[0]'ha := by
    have hAu' := countGe_eq_card_fin a_top u ▸ hAu
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hAu'
    exact le_trans (Finset.mem_filter.mp hi).2
      (isValidSeq_antitone ha_v (show (⟨0, ha⟩ : Fin a_top.length) ≤ i from Fin.mk_le_mk.mpr (Nat.zero_le _)))
  have hv_le : v ≤ b_top[0]'hb := by
    have hBv' := countGe_eq_card_fin b_top v ▸ hBv
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hBv'
    exact le_trans (Finset.mem_filter.mp hj).2
      (isValidSeq_antitone hb_v (show (⟨0, hb⟩ : Fin b_top.length) ≤ j from Fin.mk_le_mk.mpr (Nat.zero_le _)))
  have hsum : a_top[0]'ha + b_top[0]'hb = D + 2 := by omega
  have hu_eq : u = a_top[0]'ha := by omega
  have hv_eq : v = b_top[0]'hb := by omega
  subst hu_eq; subst hv_eq
  have htau := tauAB_ge_of_arrows (hG (a_top, b_top) hp) (by omega) (by omega) hAu hBv
  have hW_cg : layerW F (D + 1) ≤ countGe a_top (a_top[0]'ha) + countGe b_top (b_top[0]'hb) - 1 := by
    rw [hW_eq, hWeq]
  exact ⟨a_top, b_top, hp, hsum, by omega, haD, by omega, hbD, hW_cg, le_trans hW_cg htau⟩
lemma countGe_dropSeqIter (L : List ℕ) (r u : ℕ) (hu : 1 ≤ u) :
    countGe (dropSeqIter L r) u = countGe L (u + r) := by
  induction L with
  | nil => simp [dropSeqIter, countGe]
  | cons y ys ih =>
    unfold dropSeqIter countGe at ih ⊢
    simp only [List.filterMap_cons, List.filter_cons]
    by_cases hy : r + 1 ≤ y
    · simp only [hy, ↓reduceIte, List.filter_cons]
      by_cases huy : u + r ≤ y
      · simp only [show u ≤ y - r by omega, huy, decide_true]; exact congrArg (· + 1) ih
      · simp only [show ¬ (u ≤ y - r) by omega, huy, decide_false]; exact ih
    · simp only [hy, ↓reduceIte, show ¬ (u + r ≤ y) by omega, decide_false]; exact ih
def achievableSet {N : ℕ} (Ks : List (Finset (Fin N))) (X : Finset (Fin N)) : Finset ℕ :=
  finsetAdd (Ks.toFinset.powerset.image (fun Ks_R => ∑ K ∈ Ks_R, K.card / 2))
    (Finset.range (X.card + 1))
lemma mem_achievableSet_iff {N : ℕ} {Ks : List (Finset (Fin N))} {X : Finset (Fin N)} {w : ℕ} :
    w ∈ achievableSet Ks X ↔
      ∃ Ks_R ⊆ Ks.toFinset, ∃ r₁ ≤ X.card, (∑ K ∈ Ks_R, K.card / 2) + r₁ = w := by
  unfold achievableSet
  simp only [mem_finsetAdd_iff, Finset.mem_image, Finset.mem_powerset, Finset.mem_range]
  constructor
  · rintro ⟨_, ⟨Ks_R, hsub, rfl⟩, r₁, hr₁, rfl⟩; exact ⟨Ks_R, hsub, r₁, by omega, rfl⟩
  · rintro ⟨Ks_R, hsub, r₁, hr₁, rfl⟩; exact ⟨_, ⟨Ks_R, hsub, rfl⟩, r₁, by omega, rfl⟩
lemma achievableSet_le_delta {N : ℕ} {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup)
    {X : Finset (Fin N)} {w : ℕ} (hw : w ∈ achievableSet Ks X) :
    w ≤ (Ks.map (fun K => K.card / 2)).sum + X.card := by
  rcases mem_achievableSet_iff.mp hw with ⟨Ks_R, hsub, r₁, hr₁, rfl⟩
  have hle : ∑ K ∈ Ks_R, K.card / 2 ≤ ∑ K ∈ Ks.toFinset, K.card / 2 :=
    Finset.sum_le_sum_of_subset hsub
  rw [List.sum_toFinset _ hnd] at hle; omega
theorem arrowsFam_shiftFam_of_oddDegD_extract {N : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S k))
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (X : Finset (Fin N)) :
    let Δ := (Ks.map (fun K => K.card / 2)).sum + X.card
    ArrowsFam (deleteVertsEdges (delIntEdgesList G Ks) X)
      (shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) k) := by
  intro Δ p hp
  rcases mem_shiftFam_iff.mp hp with ⟨⟨hne1, hne2⟩, x', hx', c, hc, hp1, hp2⟩
  rcases mem_finsetAdd_iff.mp hx' with ⟨x₀, hx₀S, w, hwA, rfl⟩
  rcases mem_achievableSet_iff.mp hwA with ⟨Ks_R, hKsR_sub, r₁, hr₁X, rfl⟩
  have hx₀d := hS x₀ hx₀S
  have hsum_all : ∑ K ∈ Ks_R, K.card / 2 + ∑ K ∈ Ks.toFinset \ Ks_R, K.card / 2 =
      (Ks.map (fun K => K.card / 2)).sum := by
    rw [add_comm, Finset.sum_sdiff hKsR_sub, List.sum_toFinset _ hnd]
  obtain ⟨X_R, hXR_sub, hXR_card⟩ := Finset.exists_subset_card_eq hr₁X
  have hXB_card : (X \ X_R).card = X.card - r₁ := by rw [Finset.card_sdiff_of_subset hXR_sub, hXR_card]
  set rR := (∑ K ∈ Ks_R, K.card / 2) + X_R.card
  set rB := (∑ K ∈ Ks.toFinset \ Ks_R, K.card / 2) + (X \ X_R).card
  set a := dropSeqIter (n.drop x₀) c
  set b := dropSeqIter (m.drop (d - x₀)) (k - c)
  have hp1_eq : p.1 = a.drop rR := by
    dsimp only [a, rR]
    rw [hp1, ← dropSeqIter_drop_comm hn.2.2, ← dropSeqIter_drop_comm hn.2.2 (x := x₀), List.drop_drop]
    congr 2; omega
  have hp2_eq : p.2 = b.drop rB := by
    dsimp only [b, rB]
    rw [hp2, ← dropSeqIter_drop_comm hm.2.2, ← dropSeqIter_drop_comm hm.2.2 (x := d - x₀), List.drop_drop]
    congr 2; omega
  have hrR_lt : rR < a.length := by
    by_contra hge; push Not at hge
    exact hne1 (by rw [hp1_eq, List.drop_eq_nil_iff]; omega)
  have hrB_lt : rB < b.length := by
    by_contra hge; push Not at hge
    exact hne2 (by rw [hp2_eq, List.drop_eq_nil_iff]; omega)
  have ha_ne : a ≠ [] := List.length_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) hrR_lt)
  have hb_ne : b ≠ [] := List.length_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) hrB_lt)
  have hq_mem : (a, b) ∈ shiftFam n m d S k :=
    mem_shiftFam_iff.mpr ⟨⟨ha_ne, hb_ne⟩, x₀, hx₀S, c, hc, rfl, rfl⟩
  have hqa : IsValidSeq a := (isValidFam_shiftFam hn hm d S k (a, b) hq_mem).1
  have hqb : IsValidSeq b := (isValidFam_shiftFam hn hm d S k (a, b) hq_mem).2
  have hres := arrows_of_comp_bipartition hqa hqb (hG (a, b) hq_mem) Ks hdisj X Ks_R hKsR_sub X_R hXR_sub hrR_lt hrB_lt
  rcases p with ⟨p1, p2⟩
  dsimp only at hp1_eq hp2_eq ⊢
  rw [hp1_eq, hp2_eq]; exact hres
private lemma sf_greedy_pack_finset {α : Type*} [DecidableEq α] (f : α → ℕ)
    (T : Finset α) (r : ℕ) (target : ℕ)
    (hmax : ∀ x ∈ T, f x ≤ r + 1) (htarget : target ≤ (∑ x ∈ T, f x) + r) :
    ∃ A ⊆ T, ∑ x ∈ A, f x ≤ target ∧ target ≤ (∑ x ∈ A, f x) + r := by
  induction T using Finset.induction_on generalizing target with
  | empty => exact ⟨∅, Finset.Subset.refl _, Nat.zero_le _, by simpa using htarget⟩
  | @insert a s ha ih =>
    have hsum_ins : ∑ x ∈ insert a s, f x = f a + ∑ x ∈ s, f x := Finset.sum_insert ha
    have hmax_s : ∀ x ∈ s, f x ≤ r + 1 := fun x hx => hmax x (Finset.mem_insert_of_mem hx)
    by_cases hfa : f a ≤ target
    · obtain ⟨A, hAs, hle, hge⟩ := ih (target - f a) hmax_s (by omega)
      have ha_notA : a ∉ A := fun h => ha (hAs h)
      exact ⟨insert a A, Finset.insert_subset_insert a hAs,
        by rw [Finset.sum_insert ha_notA]; omega, by rw [Finset.sum_insert ha_notA]; omega⟩
    · have hfa_le := hmax a (Finset.mem_insert_self a s)
      exact ⟨∅, Finset.empty_subset _, Nat.zero_le _, by simp; omega⟩
lemma achievableSet_eq_range_of_hshift {N : ℕ} (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup)
    (X : Finset (Fin N))
    (hshift : (∀ K ∈ Ks, K.card / 2 ≤ X.card + 1) ∨
      (∃ K₁ ∈ Ks, 2 * (K₁.card / 2) ≤ (Ks.map (fun K => K.card / 2)).sum + X.card + 1 ∧
        ∀ K ∈ Ks, K ≠ K₁ → K.card / 2 ≤ X.card + 1)) :
    achievableSet Ks X = Finset.range ((Ks.map (fun K => K.card / 2)).sum + X.card + 1) := by
  set w_tot := (Ks.map (fun K => K.card / 2)).sum
  set r := X.card
  have hsum_finset : ∑ K ∈ Ks.toFinset, K.card / 2 = w_tot := List.sum_toFinset _ hnd
  ext w; rw [mem_achievableSet_iff, Finset.mem_range]
  constructor
  · rintro ⟨Ks_R, hsub, r₁, hr₁, rfl⟩
    have := achievableSet_le_delta hnd (mem_achievableSet_iff.mpr ⟨Ks_R, hsub, r₁, hr₁, rfl⟩); omega
  · intro hw
    have hex : ∃ Ks_R ⊆ Ks.toFinset, ∑ K ∈ Ks_R, K.card / 2 ≤ w ∧ w ≤ (∑ K ∈ Ks_R, K.card / 2) + r := by
      rcases hshift with hw1 | ⟨K₁, hK₁, h2w1, hw2⟩
      · exact sf_greedy_pack_finset (fun K => K.card / 2) Ks.toFinset r w
          (fun K hK => hw1 K (List.mem_toFinset.mp hK)) (by rw [hsum_finset]; omega)
      · have hK₁_mem : K₁ ∈ Ks.toFinset := List.mem_toFinset.mpr hK₁
        have hrest_sum : K₁.card / 2 + ∑ K ∈ Ks.toFinset.erase K₁, K.card / 2 = w_tot := by
          rw [Finset.add_sum_erase _ (fun K : Finset (Fin N) => K.card / 2) hK₁_mem, hsum_finset]
        by_cases hw_ge : K₁.card / 2 ≤ w
        · obtain ⟨S₁, hS₁, hle, hge⟩ := sf_greedy_pack_finset (fun K => K.card / 2) (Ks.toFinset.erase K₁)
            r (w - K₁.card / 2)
            (fun K hK => hw2 K (List.mem_toFinset.mp (Finset.mem_of_mem_erase hK)) (Finset.ne_of_mem_erase hK))
            (by omega)
          have hnot : K₁ ∉ S₁ := fun h => (Finset.notMem_erase K₁ Ks.toFinset) (hS₁ h)
          exact ⟨insert K₁ S₁, Finset.insert_subset hK₁_mem (Subset.trans hS₁ (Finset.erase_subset _ _)),
            by rw [Finset.sum_insert hnot]; omega, by rw [Finset.sum_insert hnot]; omega⟩
        · set w2 := w_tot + r - w
          obtain ⟨S₂, hS₂, hle, hge⟩ := sf_greedy_pack_finset (fun K => K.card / 2) (Ks.toFinset.erase K₁)
            r (w2 - K₁.card / 2)
            (fun K hK => hw2 K (List.mem_toFinset.mp (Finset.mem_of_mem_erase hK)) (Finset.ne_of_mem_erase hK))
            (by omega)
          have hnot : K₁ ∉ S₂ := fun h => (Finset.notMem_erase K₁ Ks.toFinset) (hS₂ h)
          set Ks_B := insert K₁ S₂
          have hKsB : Ks_B ⊆ Ks.toFinset := Finset.insert_subset hK₁_mem (Subset.trans hS₂ (Finset.erase_subset _ _))
          have hsum_B : ∑ K ∈ Ks_B, K.card / 2 = K₁.card / 2 + ∑ K ∈ S₂, K.card / 2 := Finset.sum_insert hnot
          have hsum_R : ∑ K ∈ Ks.toFinset \ Ks_B, K.card / 2 + ∑ K ∈ Ks_B, K.card / 2 = w_tot := by
            rw [Finset.sum_sdiff hKsB, hsum_finset]
          exact ⟨Ks.toFinset \ Ks_B, Finset.sdiff_subset, by omega, by omega⟩
    obtain ⟨Ks_R, hsub, hle, hge⟩ := hex
    exact ⟨Ks_R, hsub, w - ∑ K ∈ Ks_R, K.card / 2, by omega, by omega⟩
def IH_shift_le (k_max L_bound : ℕ) : Prop :=
  ∀ {N : ℕ} {G : SimpleGraph (Fin N)} {n m : List ℕ} {d k : ℕ} {S : Finset ℕ},
    k ≤ k_max →
    IsValidSeq n → IsValidSeq m → (∀ x ∈ S, x ≤ d) →
    ArrowsFam G (shiftFam n m d S k) →
    targetLFam (shiftFam n m d S k) < L_bound →
    targetLFam (shiftFam n m d S k) ≤ G.edgeSet.ncard
theorem shiftFam_close_of_full_effective_shifts {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S k))
    (hell : ellFam (shiftFam n m d S k) 2 = D + 1)
    (hIH : IH_shift_le k (targetLFam (shiftFam n m d S k)))
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint) (hKne : Ks ≠ [])
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (hWtop_le : layerW (shiftFam n m d S k) (D + 1) ≤
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (X : Finset (Fin N))
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (full : let Δ := (Ks.map (fun K => K.card/2)).sum+X.card
      shiftFam n m (d+Δ) (finsetAdd S (achievableSet Ks X)) k =
        shiftFam n m (d+Δ) (finsetAdd S (range (Δ+1))) k) :
    targetLFam (shiftFam n m d S k) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S k
  set w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
  set e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
  set Δ := w_tot + X.card
  have hw_eq : (Ks.map (fun K => K.card / 2)).sum = w_tot := by
    congr 1; refine List.map_congr_left (fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega)
  have hw_pos : 1 ≤ w_tot := by
    cases Ks with
    | nil => exact absurd rfl hKne
    | cons K L => simp only [w_tot, List.map_cons, List.sum_cons]; have := (hcomp K (List.mem_cons_self ..)).hge; omega
  have hArrH : ArrowsFam (deleteVertsEdges (delIntEdgesList G Ks) X)
      (shiftFam n m (d + Δ) (finsetAdd S (Finset.range (Δ + 1))) k) := by
    have h := arrowsFam_shiftFam_of_oddDegD_extract hn hm hS hG Ks hnd hdisj X
    dsimp only at h
    dsimp only at full
    rw [full, hw_eq] at h
    exact h
  have hS' : ∀ z ∈ finsetAdd S (Finset.range (Δ + 1)), z ≤ d + Δ := fun z hz => by
    rcases mem_finsetAdd_iff.mp hz with ⟨x, hx, w, hw, rfl⟩
    have := hS x hx; have := Finset.mem_range.mp hw; omega
  have hL_shift : targetLFam (shiftFam n m (d + Δ) (finsetAdd S (Finset.range (Δ + 1))) k) =
      ∑ h ∈ Finset.Icc 1 (D + 1), (layerW F h - Δ) := by
    have h := targetLFam_shiftFam_full_shift hn hm d k hS Δ
    change targetLFam (shiftFam n m (d + Δ) (finsetAdd S (Finset.range (Δ + 1))) k) =
      ∑ h ∈ Finset.Icc 1 (ellFam F 2), (layerW F h - Δ) at h
    rw [hell] at h; exact h
  have hFne : F.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : ellFam F 2 = 0 := by simp [hemp, ellFam]
    omega
  have hW1_pos : 1 ≤ layerW F 1 := by
    obtain ⟨p, hp⟩ := hFne
    have hF := isValidFam_shiftFam hn hm d S k
    have h1 := isValidSeq_length_pos (hF p hp).1; have h2 := isValidSeq_length_pos (hF p hp).2
    have hle := Finset.le_sup (f := fun q : List ℕ × List ℕ => q.1.length + q.2.length - 1) hp
    change p.1.length + p.2.length - 1 ≤ lenFam F at hle
    exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by omega⟩⟩
  have hsum_add : (∑ h ∈ Finset.Icc 1 (D + 1), (layerW F h - Δ)) +
      (∑ h ∈ Finset.Icc 1 (D + 1), min (layerW F h) Δ) = targetLFam F := by
    rw [← Finset.sum_add_distrib, targetLFam_eq_sum_layerW_D (isValidFam_shiftFam hn hm d S k) hell]
    exact Finset.sum_congr rfl (fun _ _ => by dsimp only [F]; omega)
  have hmin1_pos : 1 ≤ ∑ h ∈ Finset.Icc 1 (D + 1), min (layerW F h) Δ := by
    have hmem : 1 ∈ Finset.Icc 1 (D + 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hle := Finset.single_le_sum (f := fun h => min (layerW F h) Δ) (fun _ _ => Nat.zero_le _) hmem
    omega
  have hlt : targetLFam (shiftFam n m (d + Δ) (finsetAdd S (Finset.range (Δ + 1))) k) < targetLFam F := by omega
  have hH_lb := hIH le_rfl hn hm hS' hArrH hlt
  have hsum_le : ∑ h ∈ Finset.Icc 1 (D + 1), min (layerW F h) Δ ≤ D * Δ + e_const := by
    have h1 := (sum_layerW_min_bounds (F := F) (D := D) (Δ := Δ) (by omega)).2
    have h2 : min (layerW F (D + 1)) Δ ≤ layerW F (D + 1) := min_le_left _ _
    omega
  have hDmul : D * Δ = D * w_tot + D * X.card := Nat.mul_add D w_tot X.card
  omega
theorem exists_gap_partition_of_not_achievable {N : ℕ} (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup)
    (X : Finset (Fin N)) {t_val : ℕ}
    (hle : t_val ≤ (Ks.map (fun K => K.card / 2)).sum + X.card)
    (hnot : t_val ∉ achievableSet Ks X) :
    ∃ K_star ∈ Ks, ∃ Ks₁ ⊆ Ks.toFinset.erase K_star,
      let w_star := K_star.card / 2
      let W₁ := ∑ K ∈ Ks₁, K.card / 2
      X.card + 2 ≤ w_star ∧ W₁ + X.card < t_val ∧ t_val < W₁ + w_star := by
  set S_all := Ks.toFinset
  set w_tot := (Ks.map (fun K => K.card / 2)).sum
  set cands := S_all.powerset.filter (fun A => ∑ K ∈ A, K.card / 2 ≤ t_val)
  have hcne : cands.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp⟩⟩
  obtain ⟨Ks₁, hKs₁_mem, hKs₁_max⟩ := Finset.exists_max_image cands (fun A => ∑ K ∈ A, K.card / 2) hcne
  have hKs₁_sub : Ks₁ ⊆ S_all := Finset.mem_powerset.mp (Finset.mem_filter.mp hKs₁_mem).1
  have hW1_le : ∑ K ∈ Ks₁, K.card / 2 ≤ t_val := (Finset.mem_filter.mp hKs₁_mem).2
  have hW1_lt : (∑ K ∈ Ks₁, K.card / 2) + X.card < t_val := by
    by_contra hge; push Not at hge
    exact hnot (mem_achievableSet_iff.mpr ⟨Ks₁, hKs₁_sub, t_val - ∑ K ∈ Ks₁, K.card / 2, by omega, by omega⟩)
  have hsum_all : ∑ K ∈ S_all, K.card / 2 = w_tot := List.sum_toFinset _ hnd
  have hrem_ne : ((S_all \ Ks₁).filter (fun K => 1 ≤ K.card / 2)).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hzero : ∑ K ∈ S_all \ Ks₁, K.card / 2 = 0 := Finset.sum_eq_zero (fun K hK => by
      by_contra hne
      have hmem : K ∈ (S_all \ Ks₁).filter (fun K => 1 ≤ K.card / 2) :=
        Finset.mem_filter.mpr ⟨hK, by omega⟩
      rw [hemp] at hmem; simp at hmem)
    have hsplit : ∑ K ∈ S_all \ Ks₁, K.card / 2 + ∑ K ∈ Ks₁, K.card / 2 = w_tot := by
      rw [Finset.sum_sdiff hKs₁_sub, hsum_all]
    omega
  obtain ⟨K_star, hK_flt⟩ := hrem_ne
  have hK_rem := (Finset.mem_filter.mp hK_flt).1
  have hK_pos : 1 ≤ K_star.card / 2 := (Finset.mem_filter.mp hK_flt).2
  have hK_all : K_star ∈ S_all := (Finset.mem_sdiff.mp hK_rem).1
  have hK_not1 : K_star ∉ Ks₁ := (Finset.mem_sdiff.mp hK_rem).2
  have hgt : t_val < (∑ K ∈ Ks₁, K.card / 2) + K_star.card / 2 := by
    by_contra hle'; push Not at hle'
    have hins_mem : insert K_star Ks₁ ∈ cands :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hK_all hKs₁_sub),
        by rw [Finset.sum_insert hK_not1]; omega⟩
    have hmax := hKs₁_max (insert K_star Ks₁) hins_mem
    rw [Finset.sum_insert hK_not1] at hmax
    omega
  exact ⟨K_star, List.mem_toFinset.mp hK_all, Ks₁,
    fun K hK => Finset.mem_erase.mpr ⟨fun hEq => hK_not1 (hEq ▸ hK), hKs₁_sub hK⟩,
    by omega, hW1_lt, hgt⟩
end Erdos561
end Mod34
section Mod35
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
def starForest_iso_starForestL {s : ℕ} (n : Fin s → ℕ) :
    starForest s n ≃g starForestL (List.ofFn n) where
  toFun := fun u =>
    have hi : u.1.val < (List.ofFn n).length := by rw [List.length_ofFn]; exact u.1.isLt
    ⟨⟨u.1.val, hi⟩, ⟨u.2.val, by simpa [List.getElem_ofFn] using u.2.isLt⟩⟩
  invFun := fun u =>
    have hi : u.1.val < s := lt_of_lt_of_eq u.1.isLt List.length_ofFn
    ⟨⟨u.1.val, hi⟩, ⟨u.2.val, by have h := u.2.isLt; simpa [List.getElem_ofFn] using h⟩⟩
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  map_rel_iff' := by
    intro u v
    simp only [starForestL, starForest_adj, ne_eq]
    constructor
    · rintro ⟨hne, h1, h2⟩
      refine ⟨?_, Fin.ext (congrArg (fun x : Fin (List.ofFn n).length => x.val) h1), h2⟩
      intro h; subst h; exact hne rfl
    · rintro ⟨hne, h1, h2⟩
      refine ⟨?_, Fin.ext (congrArg (fun x : Fin s => x.val) h1), h2⟩
      intro h; apply hne
      rcases u with ⟨i, ui⟩; rcases v with ⟨j, vj⟩
      have hij : i = j := Fin.ext (congrArg (fun x => x.1.val) h)
      subst hij
      exact congrArg (Sigma.mk i) (Fin.ext (congrArg (fun x => x.2.val) h))
lemma arrows_starForestL_of_starForest {V : Type*} {G : SimpleGraph V}
    {s t : ℕ} {n : Fin s → ℕ} {m : Fin t → ℕ}
    (hG : Arrows G (starForest s n) (starForest t m)) :
    Arrows G (starForestL (List.ofFn n)) (starForestL (List.ofFn m)) := by
  intro R hR
  rcases hG R hR with h1 | h2
  · left; obtain ⟨c⟩ := h1
    exact ⟨c.comp (starForest_iso_starForestL n).symm.toCopy⟩
  · right; obtain ⟨c⟩ := h2
    exact ⟨c.comp (starForest_iso_starForestL m).symm.toCopy⟩
lemma isValidSeq_ofFn {s : ℕ} {n : Fin s → ℕ}
    (hs : 1 ≤ s) (hn : Antitone n) (hn1 : ∀ i, 1 ≤ n i) :
    IsValidSeq (List.ofFn n) := by
  refine ⟨?_, ?_, ?_⟩
  · exact List.length_pos_iff.mp (by rw [List.length_ofFn]; omega)
  · intro x hx
    rw [List.mem_ofFn] at hx
    rcases hx with ⟨i, rfl⟩
    exact hn1 i
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn]
    exact hn (Fin.mk_le_mk.mpr (le_of_lt hij))
lemma targetLFam_dkFam_zero_zero_eq_targetL {s t : ℕ}
    (hs : 1 ≤ s) (ht : 1 ≤ t) {n : Fin s → ℕ} {m : Fin t → ℕ}
    (hn : Antitone n) (hm : Antitone m) (hn1 : ∀ i, 1 ≤ n i) (hm1 : ∀ j, 1 ≤ m j) :
    targetLFam (dkFam (List.ofFn n) (List.ofFn m) 0 0) = targetL s t n m 0 := by
  have hvn := isValidSeq_ofFn hs hn hn1
  have hvm := isValidSeq_ofFn ht hm hm1
  rw [dkFam_zero_zero hvn hvm, targetLFam_singleton hvn hvm]
  unfold targetL
  refine Finset.sum_congr (by rw [List.length_ofFn, List.length_ofFn]) (fun k _ => ?_)
  apply le_antisymm
  · refine Finset.sup_le (fun ⟨i, j⟩ hij => ?_)
    have hsum : (i.val + 1) + (j.val + 1) = k := (Finset.mem_filter.mp hij).2
    have hi : i.val < s := lt_of_lt_of_eq i.isLt List.length_ofFn
    have hj : j.val < t := lt_of_lt_of_eq j.isLt List.length_ofFn
    have hle := le_ell_of_add (n := n) (m := m) ⟨i.val, hi⟩ ⟨j.val, hj⟩ hsum
    change (List.ofFn n)[i] + (List.ofFn m)[j] - 1 ≤ ell s t n m k
    simpa [List.getElem_ofFn] using hle
  · refine Finset.sup_le (fun ⟨i, j⟩ hij => ?_)
    have hsum : (i.val + 1) + (j.val + 1) = k := (Finset.mem_filter.mp hij).2
    have hi : i.val < (List.ofFn n).length := by rw [List.length_ofFn]; exact i.isLt
    have hj : j.val < (List.ofFn m).length := by rw [List.length_ofFn]; exact j.isLt
    have hle := le_ell_of_add (n := fun r : Fin (List.ofFn n).length => (List.ofFn n)[r])
      (m := fun r : Fin (List.ofFn m).length => (List.ofFn m)[r]) ⟨i.val, hi⟩ ⟨j.val, hj⟩ hsum
    change n i + m j - 1 ≤
      ell (List.ofFn n).length (List.ofFn m).length
        (fun r => (List.ofFn n)[r]) (fun r => (List.ofFn m)[r]) k
    simpa [List.getElem_ofFn] using hle
lemma sizeRamsey_eq_of_dkFam_zero {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    {n : Fin s → ℕ} {m : Fin t → ℕ} (hn : Antitone n) (hm : Antitone m)
    (hn1 : ∀ i, 1 ≤ n i) (hm1 : ∀ j, 1 ≤ m j)
    (hLB : ∀ {N : ℕ} {G : SimpleGraph (Fin N)},
      ArrowsFam G (dkFam (List.ofFn n) (List.ofFn m) 0 0) →
      targetLFam (dkFam (List.ofFn n) (List.ofFn m) 0 0) ≤ G.edgeSet.ncard) :
    sizeRamsey (starForest s n) (starForest t m) = targetL s t n m 0 := by
  apply le_antisymm
  · exact erdos_561_upper_bound s t hs ht n m hn hm
  · refine le_sizeRamsey_of_forall_arrows (exists_host_arrows s t hs ht n m hn hm) ?_
    intro N F hF
    have hvn := isValidSeq_ofFn hs hn hn1
    have hvm := isValidSeq_ofFn ht hm hm1
    have hArrFam : ArrowsFam F (dkFam (List.ofFn n) (List.ofFn m) 0 0) := by
      intro p hp
      rw [dkFam_zero_zero hvn hvm, Finset.mem_singleton] at hp
      rw [hp]
      exact arrows_starForestL_of_starForest hF
    have hbound := hLB hArrFam
    rwa [targetLFam_dkFam_zero_zero_eq_targetL hs ht hn hm hn1 hm1] at hbound
end Erdos561
end Mod35
section Mod36
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma not_even_even_of_not_hasABColoring {N D α β : ℕ} {G : SimpleGraph (Fin N)}
    (hsum : α + β = D) (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    (hnoCol : ¬ HasABColoring G α β) :
    ¬ (Even α ∧ Even β) := by
  rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
  have hcol : HasABColoring G (2 * p) (2 * q) :=
    hasABColoring_even_even G p q (fun v => by have := hdeg v; omega)
  have hα : 2 * p = α := by omega
  have hβ : 2 * q = β := by omega
  rw [hα, hβ] at hcol
  exact hnoCol hcol
lemma branch1_lovaszComp_bounds {N D α β : ℕ} (hD : 5 ≤ D) (hα : 3 ≤ α)
    {G : SimpleGraph (Fin N)} {K : Finset (Fin N)}
    (hK : LovaszComp G D α β K) :
    3 * bdryDef G D K < D ∧
    max 1 (bdryDef G D K) + 1 ≤ (D - bdryDef G D K) / 2 ∧
    2 ≤ (D - bdryDef G D K) / 2 ∧
    3 ≤ (K.card - 1) / 2 := by
  have hb_lt : 3 * bdryDef G D K < D := lt_of_le_of_lt (Nat.mul_le_mul_right _ hα) hK.hab_lt
  have hpar := hK.hb_par
  have hmax : max 1 (bdryDef G D K) + 1 ≤ (D - bdryDef G D K) / 2 := by
    by_cases hb0 : bdryDef G D K = 0
    · rw [hb0, Nat.sub_zero, max_eq_left (Nat.zero_le 1)]
      omega
    · rw [max_eq_right (by omega : 1 ≤ bdryDef G D K)]
      omega
  have he2 : 2 ≤ (D - bdryDef G D K) / 2 := by omega
  have hw3 : 3 ≤ (K.card - 1) / 2 := by
    have hcard := lovaszComp_card_eq hK
    have hge := hK.hge
    by_cases hodd : Odd D
    · have := hK.hge_odd hodd; omega
    · omega
  exact ⟨hb_lt, hmax, he2, hw3⟩
lemma branch1_Ks_sum_bounds {N D α β : ℕ} (hD : 5 ≤ D) (hα : 3 ≤ α)
    {G : SimpleGraph (Fin N)} (Ks : List (Finset (Fin N)))
    (hcomp : ∀ K ∈ Ks, LovaszComp G D α β K) :
    (Ks.map (fun K => max 1 (bdryDef G D K))).sum + Ks.length ≤
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum ∧
    2 * Ks.length ≤ (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum ∧
    3 * Ks.length ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum := by
  induction Ks with
  | nil => simp
  | cons K L ih =>
    have hK := branch1_lovaszComp_bounds hD hα (hcomp K (List.mem_cons_self ..))
    have hih := ih (fun C hC => hcomp C (List.mem_cons_of_mem _ hC))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega
lemma tauAB_even_even_le_tauK {N : ℕ} (H : SimpleGraph (Fin N)) (p q : ℕ) :
    tauAB H (2 * p) (2 * q) ≤ tauK H (2 * p + 2 * q) := by
  obtain ⟨U, hUcol, hUcard⟩ := exists_min_tauAB H (2 * p + 2 * q) 0
  unfold tauK
  rw [← hUcard]
  have hdeg : ∀ v : Fin N, (deleteVertsEdges H U).degree v ≤ 2 * p + 2 * q :=
    (hasABColoring_zero_iff (deleteVertsEdges H U) (2 * p + 2 * q)).mp hUcol
  exact tauAB_le_of_coloring (hasABColoring_even_even (deleteVertsEdges H U) p q hdeg)
end Erdos561
end Mod36
section Mod37
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma ns_countGe_drop_antitone {a : List ℕ} (ha : a.Pairwise (· ≥ ·)) (k u : ℕ) :
    countGe (a.drop k) u = countGe a u - k := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    cases a with
    | nil => simp [countGe]
    | cons x xs =>
      have hxs : xs.Pairwise (· ≥ ·) := (List.pairwise_cons.mp ha).2
      have hxge : ∀ y ∈ xs, x ≥ y := (List.pairwise_cons.mp ha).1
      rw [List.drop_succ_cons, ih hxs]
      simp only [countGe, List.filter_cons]
      by_cases hux : u ≤ x
      · simp only [hux, decide_true, ↓reduceIte, List.length_cons]
        omega
      · simp only [hux, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hzero : (xs.filter (fun y => decide (u ≤ y))).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro y hy
          have := hxge y hy
          simp only [decide_eq_true_eq]; omega
        omega
lemma tauK_le_card_add_deleteVertsEdges {N : ℕ} (G : SimpleGraph (Fin N)) (X : Finset (Fin N)) (k : ℕ) :
    tauK G k ≤ X.card + tauK (deleteVertsEdges G X) k := by
  induction X using Finset.induction with
  | empty =>
    have h0 : deleteVertsEdges G ∅ = G := by ext u v; simp [deleteVertsEdges]
    rw [h0]; simp
  | @insert v S hvS ih =>
    rw [Finset.card_insert_of_notMem hvS, deleteVertsEdges_insert]
    have h1 := tauK_deleteVertex_le (deleteVertsEdges G S) v k
    omega
lemma ns_countGe_one_eq_length {b : List ℕ} (hb : IsValidSeq b) : countGe b 1 = b.length := by
  rw [countGe_eq_card_fin]
  have : Finset.univ.filter (fun j : Fin b.length => 1 ≤ b[j]) = Finset.univ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact isValidSeq_pos hb j
  rw [this, Finset.card_univ, Fintype.card_fin]
lemma ns_countGe_antitone (b : List ℕ) {u v : ℕ} (huv : u ≤ v) : countGe b v ≤ countGe b u := by
  rw [countGe_eq_card_fin, countGe_eq_card_fin]
  exact Finset.card_le_card (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans huv (Finset.mem_filter.mp hj).2⟩)
end Erdos561
end Mod37
section Mod38
namespace Erdos561
open Finset
private def prefSum (c : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => prefSum c k + c k
private lemma prefSum_eq_sum_range (c : ℕ → ℕ) (k : ℕ) :
    prefSum c k = ∑ j ∈ Finset.range k, c j := by
  induction k with
  | zero => simp [prefSum]
  | succ k ih => rw [prefSum, ih, Finset.sum_range_succ]
private lemma prefSum_mono (c : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) :
    prefSum c a ≤ prefSum c b := by
  rw [prefSum_eq_sum_range, prefSum_eq_sum_range]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)
private lemma abel_nondecreasing_le (w c : ℕ → ℕ) (m : ℕ)
    (hmono : ∀ i j : ℕ, i ≤ j → j < m → w i ≤ w j)
    (hgood : ∀ t < m, 2 * (prefSum c m - prefSum c t) ≤ ∑ i ∈ Finset.Ico t m, prefSum c (i + 1)) :
    ∑ j ∈ Finset.range m, c j * (2 * w j) ≤
      ∑ i ∈ Finset.range m, prefSum c (i + 1) * w i := by
  let δ : ℕ → ℕ := fun t => if t = 0 then w 0 else w t - w (t - 1)
  have hw_eq : ∀ i < m, w i = ∑ t ∈ Finset.range (i + 1), δ t := by
    intro i hi
    induction i with
    | zero => simp [δ]
    | succ i ih =>
      rw [Finset.sum_range_succ, ← ih (by omega)]
      have hle : w i ≤ w (i + 1) := hmono i (i + 1) (by omega) hi
      simp only [δ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      omega
  have hlhs : ∑ j ∈ Finset.range m, c j * (2 * w j) =
      ∑ t ∈ Finset.range m, δ t * (2 * (prefSum c m - prefSum c t)) := by
    have h1 : ∑ j ∈ Finset.range m, c j * (2 * w j) =
        ∑ j ∈ Finset.range m, ∑ t ∈ Finset.range (j + 1), δ t * (2 * c j) := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [hw_eq j (Finset.mem_range.mp hj), Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t _ => by ring)
    rw [h1]
    have h2 : ∑ j ∈ Finset.range m, ∑ t ∈ Finset.range (j + 1), δ t * (2 * c j) =
        ∑ j ∈ Finset.range m, ∑ t ∈ Finset.range m, if t ≤ j then δ t * (2 * c j) else 0 := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hjm : j < m := Finset.mem_range.mp hj
      rw [← Finset.sum_filter]
      have hf : (Finset.range m).filter (fun t => t ≤ j) = Finset.range (j + 1) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hf]
    rw [h2, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun t ht => ?_)
    have htm : t < m := Finset.mem_range.mp ht
    rw [← Finset.sum_filter]
    have hf : (Finset.range m).filter (fun j => t ≤ j) = Finset.Ico t m := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hf, ← Finset.mul_sum]
    congr 1
    rw [← Finset.mul_sum]
    congr 1
    have hsplit : Finset.range m = Finset.range t ∪ Finset.Ico t m := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range t) (Finset.Ico t m) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    have hsum_eq : prefSum c m = prefSum c t + ∑ j ∈ Finset.Ico t m, c j := by
      rw [prefSum_eq_sum_range, prefSum_eq_sum_range, hsplit, Finset.sum_union hdisj]
    omega
  have hrhs : ∑ i ∈ Finset.range m, prefSum c (i + 1) * w i =
      ∑ t ∈ Finset.range m, δ t * (∑ i ∈ Finset.Ico t m, prefSum c (i + 1)) := by
    have h1 : ∑ i ∈ Finset.range m, prefSum c (i + 1) * w i =
        ∑ i ∈ Finset.range m, ∑ t ∈ Finset.range (i + 1), δ t * prefSum c (i + 1) := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [hw_eq i (Finset.mem_range.mp hi), Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t _ => by ring)
    rw [h1]
    have h2 : ∑ i ∈ Finset.range m, ∑ t ∈ Finset.range (i + 1), δ t * prefSum c (i + 1) =
        ∑ i ∈ Finset.range m, ∑ t ∈ Finset.range m, if t ≤ i then δ t * prefSum c (i + 1) else 0 := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have him : i < m := Finset.mem_range.mp hi
      rw [← Finset.sum_filter]
      have hf : (Finset.range m).filter (fun t => t ≤ i) = Finset.range (i + 1) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hf]
    rw [h2, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun t ht => ?_)
    have htm : t < m := Finset.mem_range.mp ht
    rw [← Finset.sum_filter]
    have hf : (Finset.range m).filter (fun i => t ≤ i) = Finset.Ico t m := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hf, ← Finset.mul_sum]
  rw [hlhs, hrhs]
  exact Finset.sum_le_sum (fun t ht => Nat.mul_le_mul_left _ (hgood t (Finset.mem_range.mp ht)))
private lemma sum_pow_two_range (k : ℕ) :
    ∑ j ∈ Finset.range k, 2 ^ j = 2 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    omega
theorem greedy_peel_abel_exp_arith {M q S E : ℕ} (_hM1 : 1 ≤ M)
    (w e c : ℕ → ℕ)
    (hmono : ∀ i j : ℕ, i ≤ j → j < q → w i ≤ w j)
    (hc_sum : ∑ j ∈ Finset.range q, c j ≤ M)
    (hpre : ∀ m ≤ q,
      S + ∑ i ∈ Finset.range m, ((∑ j ∈ Finset.range (i + 1), c j) * w i + e i) ≤
        (∑ j ∈ Finset.range m, c j * (2 * w j - 1)) + E) :
    ∃ m ≤ q, S + ∑ i ∈ Finset.range m, e i ≤ E ∧ (m = q ∨ q - m ≤ Nat.log 2 M + 1) := by
  let Good : ℕ → Prop := fun m =>
    ∀ t < m, 2 * (prefSum c m - prefSum c t) ≤ ∑ i ∈ Finset.Ico t m, prefSum c (i + 1)
  have hbank : ∀ m ≤ q, Good m → S + ∑ i ∈ Finset.range m, e i ≤ E := by
    intro m hm hgm
    have h1 := hpre m hm
    rw [Finset.sum_add_distrib] at h1
    have h2 : ∑ i ∈ Finset.range m, (∑ j ∈ Finset.range (i + 1), c j) * w i =
        ∑ i ∈ Finset.range m, prefSum c (i + 1) * w i :=
      Finset.sum_congr rfl (fun i _ => by rw [prefSum_eq_sum_range])
    have h3 : ∑ j ∈ Finset.range m, c j * (2 * w j - 1) ≤ ∑ j ∈ Finset.range m, c j * (2 * w j) :=
      Finset.sum_le_sum (fun j _ => Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have h4 := abel_nondecreasing_le w c m (fun i j hij hj => hmono i j hij (lt_of_lt_of_le hj hm)) hgm
    omega
  let Gset := (Finset.range (q + 1)).filter Good
  have h0_mem : 0 ∈ Gset := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun t ht => by omega⟩
  set m := Gset.max' ⟨0, h0_mem⟩
  have hm_mem : m ∈ Gset := Finset.max'_mem Gset ⟨0, h0_mem⟩
  have hm_le : m ≤ q := by have := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1; omega
  have hm_good : Good m := (Finset.mem_filter.mp hm_mem).2
  by_cases hmq : m = q
  · exact ⟨m, hm_le, hbank m hm_le hm_good, Or.inl hmq⟩
  · refine ⟨m, hm_le, hbank m hm_le hm_good, Or.inr ?_⟩
    let A : ℕ → ℕ := fun r => prefSum c (m + r) - prefSum c m
    have hA_exp : ∀ r : ℕ, 1 ≤ r → r ≤ q - m → 2 ^ (r - 1) ≤ A r := by
      intro r
      induction r using Nat.strongRecOn with
      | ind r ihr =>
        intro hr1 hrle
        have hnotG : ¬ Good (m + r) := by
          intro hG
          have hmem : m + r ∈ Gset := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hG⟩
          have := Finset.le_max' Gset (m + r) hmem
          omega
        dsimp only [Good] at hnotG
        push Not at hnotG
        obtain ⟨t, ht_lt, hlt⟩ := hnotG
        have hstep : ∃ t' < r, A r > 2 * A t' + ∑ j ∈ Finset.Ico (t' + 1) r, A j := by
          by_cases htm : t < m
          · have hgm := hm_good t htm
            have hIco_split : Finset.Ico t (m + r) = Finset.Ico t m ∪ Finset.Ico m (m + r) := by
              ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
            have hIco_disj : Disjoint (Finset.Ico t m) (Finset.Ico m (m + r)) := by
              rw [Finset.disjoint_left]; intro x h1 h2
              simp only [Finset.mem_Ico] at h1 h2; omega
            rw [hIco_split, Finset.sum_union hIco_disj] at hlt
            have hpm1 : prefSum c t ≤ prefSum c m := prefSum_mono c (le_of_lt htm)
            have hpm2 : prefSum c m ≤ prefSum c (m + r) := prefSum_mono c (by omega)
            have hlt_tail : ∑ i ∈ Finset.Ico m (m + r), prefSum c (i + 1) <
                2 * (prefSum c (m + r) - prefSum c m) := by omega
            have hge_A : ∑ j ∈ Finset.Ico 1 (r + 1), A j ≤
                ∑ i ∈ Finset.Ico m (m + r), prefSum c (i + 1) := by
              have hbij : ∑ j ∈ Finset.Ico 1 (r + 1), A j =
                  ∑ i ∈ Finset.Ico m (m + r), (prefSum c (i + 1) - prefSum c m) := by
                refine Finset.sum_bij (fun j _ => m + j - 1) ?_ ?_ ?_ ?_
                · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
                · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_Ico] at hj₁ hj₂; omega
                · intro i hi; simp only [Finset.mem_Ico] at hi
                  exact ⟨i - m + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
                · intro j hj; simp only [Finset.mem_Ico] at hj
                  dsimp only [A]; congr 2; omega
              rw [hbij]
              exact Finset.sum_le_sum (fun i _ => Nat.sub_le _ _)
            have hsplit_r : ∑ j ∈ Finset.Ico 1 (r + 1), A j =
                (∑ j ∈ Finset.Ico 1 r, A j) + A r := by
              have h1 : Finset.Ico 1 (r + 1) = insert r (Finset.Ico 1 r) := by
                ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
              rw [h1, Finset.sum_insert (by simp), add_comm]
            have hlt_tail' : ∑ i ∈ Finset.Ico m (m + r), prefSum c (i + 1) < 2 * A r := hlt_tail
            rw [hsplit_r] at hge_A
            have hA0 : A 0 = 0 := by simp [A]
            refine ⟨0, by omega, ?_⟩
            rw [hA0, mul_zero, zero_add]; simp only [zero_add]; omega
          · let t' := t - m
            have ht'_lt : t' < r := by omega
            have ht_eq : m + t' = t := by omega
            have hpm1 : prefSum c m ≤ prefSum c t := prefSum_mono c (by omega)
            have hpm2 : prefSum c t ≤ prefSum c (m + r) := prefSum_mono c (by omega)
            have hge_A : ∑ j ∈ Finset.Ico (t' + 1) (r + 1), A j ≤
                ∑ i ∈ Finset.Ico t (m + r), prefSum c (i + 1) := by
              have hbij : ∑ j ∈ Finset.Ico (t' + 1) (r + 1), A j =
                  ∑ i ∈ Finset.Ico t (m + r), (prefSum c (i + 1) - prefSum c m) := by
                refine Finset.sum_bij (fun j _ => m + j - 1) ?_ ?_ ?_ ?_
                · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
                · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_Ico] at hj₁ hj₂; omega
                · intro i hi; simp only [Finset.mem_Ico] at hi
                  exact ⟨i - m + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
                · intro j hj; simp only [Finset.mem_Ico] at hj
                  dsimp only [A]; congr 2; omega
              rw [hbij]
              exact Finset.sum_le_sum (fun i _ => Nat.sub_le _ _)
            have hsplit_r : ∑ j ∈ Finset.Ico (t' + 1) (r + 1), A j =
                (∑ j ∈ Finset.Ico (t' + 1) r, A j) + A r := by
              have h1 : Finset.Ico (t' + 1) (r + 1) = insert r (Finset.Ico (t' + 1) r) := by
                ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
              rw [h1, Finset.sum_insert (by simp), add_comm]
            have hsub_eq : prefSum c (m + r) - prefSum c t = A r - A t' := by
              dsimp only [A]; rw [ht_eq]; omega
            refine ⟨t', ht'_lt, ?_⟩
            omega
        rcases hstep with ⟨t', ht'_lt, hAr_gt⟩
        by_cases ht'0 : t' = 0
        · subst ht'0
          have hsum_ge : 2 ^ (r - 1) - 1 ≤ ∑ j ∈ Finset.Ico 1 r, A j := by
            have h1 : ∑ j ∈ Finset.range (r - 1), 2 ^ j ≤ ∑ j ∈ Finset.Ico 1 r, A j := by
              have hbij : ∑ j ∈ Finset.range (r - 1), 2 ^ j =
                  ∑ j ∈ Finset.Ico 1 r, 2 ^ (j - 1) := by
                refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
                · intro j hj; simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢; omega
                · intro j₁ _ j₂ _ heq; omega
                · intro j hj; simp only [Finset.mem_Ico] at hj
                  exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
                · intro j _; simp
              rw [hbij]
              exact Finset.sum_le_sum (fun j hj => ihr j (Finset.mem_Ico.mp hj).2
                (Finset.mem_Ico.mp hj).1 (by have := (Finset.mem_Ico.mp hj).2; omega))
            rw [sum_pow_two_range] at h1; exact h1
          have hA0 : A 0 = 0 := by simp [A]
          have hpow1 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow (r - 1) 2 (by omega)
          rw [hA0] at hAr_gt
          simp only [mul_zero, zero_add] at hAr_gt
          omega
        · have ht'1 : 1 ≤ t' := by omega
          have hAt' : 2 ^ (t' - 1) ≤ A t' := ihr t' ht'_lt ht'1 (by omega)
          have hsum_ge : 2 ^ (r - 1) - 2 ^ t' ≤ ∑ j ∈ Finset.Ico (t' + 1) r, A j := by
            have hbij : ∑ j ∈ Finset.Ico t' (r - 1), 2 ^ j =
                ∑ j ∈ Finset.Ico (t' + 1) r, 2 ^ (j - 1) := by
              refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
              · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
              · intro j₁ _ j₂ _ heq; omega
              · intro j hj; simp only [Finset.mem_Ico] at hj
                exact ⟨j - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro j _; simp
            have hle1 : ∑ j ∈ Finset.Ico t' (r - 1), 2 ^ j ≤ ∑ j ∈ Finset.Ico (t' + 1) r, A j := by
              rw [hbij]
              exact Finset.sum_le_sum (fun j hj => ihr j (Finset.mem_Ico.mp hj).2
                (by have := (Finset.mem_Ico.mp hj).1; omega) (by have := (Finset.mem_Ico.mp hj).2; omega))
            have hsplit : Finset.range (r - 1) = Finset.range t' ∪ Finset.Ico t' (r - 1) := by
              ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
            have hdisj : Disjoint (Finset.range t') (Finset.Ico t' (r - 1)) := by
              rw [Finset.disjoint_left]; intro x h1 h2
              simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
            have hsum_tot := sum_pow_two_range (r - 1)
            rw [hsplit, Finset.sum_union hdisj, sum_pow_two_range t'] at hsum_tot
            have hpow_le : 2 ^ t' ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
            have h1 : 1 ≤ 2 ^ t' := Nat.one_le_pow t' 2 (by omega)
            omega
          have hpow_eq : 2 * 2 ^ (t' - 1) = 2 ^ t' := by
            have : t' = (t' - 1) + 1 := by omega
            conv_rhs => rw [this, pow_succ, mul_comm]
          have hpow_le : 2 ^ t' ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          have hpow1 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow (r - 1) 2 (by omega)
          omega
    have hpow_le_M : 2 ^ (q - m - 1) ≤ M := by
      have h1 := hA_exp (q - m) (by omega) le_rfl
      have h2 : m + (q - m) = q := by omega
      dsimp only [A] at h1
      rw [h2, prefSum_eq_sum_range] at h1
      omega
    have hlog := Nat.le_log_of_pow_le (by omega : 1 < 2) hpow_le_M
    omega
end Erdos561
end Mod38
section Mod39
open Finset
namespace Erdos561
lemma fitBdry_k0_shift_cancel {x₀ x₁ d a b : ℕ}
    (hx₀ : x₀ ≤ d) (hx₁ : x₁ ≤ d) (ha : x₁ < a) (hb : d - x₁ < b) :
    (a - x₁) + (b - (d - x₁)) ≤ (a - x₀) + (b - (d - x₀)) := by
  omega
lemma fitBdry_maxcut_deg_bound {d_same d_in d_bdry D bstar h : ℕ}
    (hsame : 2 * d_same ≤ d_in) (hdeg : d_in + d_bdry ≤ D)
    (hbdry : d_bdry ≤ bstar) (h2h : D + bstar < 2 * h) :
    d_same + d_bdry < h := by
  omega
end Erdos561
end Mod39
section Mod40
namespace Erdos561
lemma open_A1 {w b s t x2 x3 y2 y3 B e0 z2 z3 ktri S4 Z4 Y4 T4c f2 f3 fM : ℕ}
    (h3b : 3 * b + 1 ≤ 2 * w) (hx3 : x3 ≤ x2)
    (hy2q : 3 * y2 ≤ 2 * w + 1 + b) (hwx3y2 : w + 2 ≤ x3 + y2) (hY4 : Y4 ≤ S4 + Z4)
    (hZ : 2 * (t - w + x2 - 1) + (y3 - z3) + S4 ≤ 2 * z2 + 1 + (b - 2 * (x2 - 1)))
    (hfM : fM + s + x2 + 1 ≤ y2)
    (hacc1 : 2 * (s + t - 1) + (y2 - (z2 - min (s - 1) z2)) + (y3 - z3) + S4 + 2 * ktri ≤
      2 * w + 1 + 2 * (e0 + z2))
    (hfs : e0 + 2 * z2 + z3 + Z4 + B + w + 1 + T4c < s + t + f2 + f3 + fM + Y4)
    (hf2 : f2 + w + 1 ≤ t + x2) (hf3 : f3 ≤ z3) (ht : w + 1 ≤ t) (hx2 : 1 ≤ x2) (hs1 : 1 ≤ s)
    (hT4c : w + 1 ≤ T4c + s) : False := by
  have h3 : (t - w + x2 - 1) + w + 1 = t + x2 := by omega
  have hst : (s + t - 1) + 1 = s + t := by omega
  have hbb : (b - 2 * (x2 - 1)) + 2 * x2 = b + 2 ∨ (b - 2 * (x2 - 1) = 0 ∧ b + 2 ≤ 2 * x2) := by omega
  generalize t - w + x2 - 1 = TT at hZ h3
  generalize s + t - 1 = ST at hacc1 hst
  generalize y3 - z3 = U3 at hZ hacc1
  generalize y2 - (z2 - min (s - 1) z2) = U2 at hacc1
  generalize b - 2 * (x2 - 1) = BB at hZ hbb
  rcases hbb with hbb | ⟨hbb, hbb'⟩
  · linarith only [h3b, hx3, hy2q, hwx3y2, hY4, hZ, hfM, hacc1, hfs, hf2, hf3, h3, hst, hT4c, hbb]
  · linarith only [hy2q, hY4, hZ, hfM, hacc1, hfs, hf2, hf3, h3, hst, hT4c, hbb, hbb']
lemma open_A2 {w b s t x2 y2 y3 y4 B e0 z2 z3 ktri S4 Z4 Y4 T4c f2 f3 fM : ℕ}
    (hy2q : 3 * y2 ≤ 2 * w + 1 + b) (hy32 : y3 ≤ y2) (hy43 : y4 ≤ y3)
    (hY4 : Y4 ≤ S4 + Z4) (hY4T : 5 * Y4 ≤ 12 * T4c)
    (hZ : 2 * (t - w + x2 - 1) + (y3 - z3) + S4 ≤ 2 * z2 + 1 + (b - 2 * (x2 - 1)))
    (hfM : fM + s + x2 + 1 ≤ y2)
    (hacc1 : 2 * (s + t - 1) + (y2 - (z2 - min (s - 1) z2)) + (y3 - z3) + S4 + 2 * ktri ≤
      2 * w + 1 + 2 * (e0 + z2))
    (hfs : e0 + 2 * z2 + z3 + Z4 + B + w + 1 + T4c < s + t + f2 + f3 + fM + Y4)
    (hsZ : s - 1 ≤ z2) (hf2 : f2 + w + 1 ≤ t + x2) (hf3 : f3 ≤ z3)
    (hwsy4 : w + 2 ≤ s + y4) (hb : b < 2 * (s - 1)) (ht : w + 1 ≤ t) (hx2 : 1 ≤ x2)
    (hneg : t + 1 < x2 + y2) : False := by
  have hb' : b + 3 ≤ 2 * s := by omega
  have h1 : y2 + s ≤ (y2 - (z2 - min (s - 1) z2)) + z2 + 1 := by rw [min_eq_left hsZ]; omega
  have h3 : (t - w + x2 - 1) + w + 1 = t + x2 := by omega
  have hst : (s + t - 1) + 1 = s + t := by omega
  have hbb : (b - 2 * (x2 - 1)) + 2 * x2 = b + 2 ∨ (b - 2 * (x2 - 1) = 0 ∧ b + 2 ≤ 2 * x2) := by omega
  generalize t - w + x2 - 1 = TT at hZ h3
  generalize s + t - 1 = ST at hacc1 hst
  generalize y3 - z3 = U3 at hZ hacc1
  generalize y2 - (z2 - min (s - 1) z2) = U2 at hacc1 h1
  generalize b - 2 * (x2 - 1) = BB at hZ hbb
  rcases hbb with hbb | ⟨hbb, hbb'⟩
  · linarith only [hy2q, hY4, hY4T, hZ, hfM, hacc1, hfs, hf2, hf3, hb', h1, h3, hst, ht, hneg, hbb]
  · linarith only [hy2q, hy32, hy43, hY4, hY4T, hZ, hfM, hacc1, hfs, hf2, hf3, hwsy4, hb', h1, h3,
      hst, hneg, hbb, hbb']
lemma open_A3 {w b s t x2 x3 y2 y3 y4 B e0 z2 z3 ktri S4 Z4 Y4 T4c f2 f3 fM : ℕ}
    (hx3 : x3 ≤ x2) (hsEa : s + x2 + x3 ≤ w) (hy4q : 5 * y4 ≤ 2 * w + 1 + b)
    (hy43 : y4 ≤ y3) (hY4 : Y4 ≤ S4 + Z4) (hfM : fM + s + x2 + 1 ≤ y2)
    (hacc3 : s + t - 1 + 2 * (y2 - (z2 - min (s - 1) z2)) + (y3 - z3) + S4 + ktri ≤
      2 * w + 1 + e0 + z2)
    (hfs : e0 + 2 * z2 + z3 + Z4 + B + w + 1 + T4c < s + t + f2 + f3 + fM + Y4)
    (hf2 : f2 + w + 1 ≤ t + x2) (hf3t : f3 + w + 1 ≤ x3 + t)
    (hb : b < 2 * (s - 1)) (hsZ : s - 1 ≤ z2) (ht : w + 1 ≤ t)
    (hneg : t + 1 < s + y4) : False := by
  have hb' : b + 3 ≤ 2 * s := by omega
  have h1 : y2 + s ≤ (y2 - (z2 - min (s - 1) z2)) + z2 + 1 := by rw [min_eq_left hsZ]; omega
  have h2 : y3 ≤ (y3 - z3) + z3 := by omega
  have hst : (s + t - 1) + 1 = s + t := by omega
  generalize s + t - 1 = ST at hacc3 hst
  generalize y3 - z3 = U3 at hacc3 h2
  generalize y2 - (z2 - min (s - 1) z2) = U2 at hacc3 h1
  linarith only [hx3, hsEa, hy4q, hy43, hY4, hfM, hacc3, hfs, hf2, hf3t, hb', h1, h2, hst, ht, hneg]
lemma open_A4 {w b s y2 B f hs xU tau : ℕ}
    (h3b : 3 * b + 1 ≤ 2 * w) (hB2 : 2 ≤ B) (hy2q : 3 * y2 ≤ 2 * w + 1 + b) (hb : b < 2 * (s - 1))
    (hhs : 4 ≤ hs) (hxU : 1 ≤ xU) (hf1 : 1 ≤ f) (hf : f + w + 1 ≤ xU + y2)
    (hP : (hs - 2) * xU + s ≤ w)
    (hcap : y2 ≤ (2 * w + 1 - (xU - 1) + (b - (xU - 1))) / 3 + tau) :
    f + (Nat.log 2 (hs - 1) + 1) ≤ tau + B := by
  have hb' : b + 3 ≤ 2 * s := by omega
  have hP2 : 2 * xU ≤ (hs - 2) * xU := Nat.mul_le_mul_right xU (by omega)
  have hxw : xU ≤ w := by linarith only [hP, hP2]
  set c3 := (2 * w + 1 - (xU - 1) + (b - (xU - 1))) / 3 with hc3_def
  have hc3 : 3 * c3 ≤ 2 * w + 1 - (xU - 1) + (b - (xU - 1)) := by
    rw [hc3_def, mul_comm]; exact Nat.div_mul_le_self _ 3
  have hnum : 3 * c3 + 2 * xU ≤ 2 * w + 3 + b ∨ (b + 2 ≤ xU ∧ 3 * c3 + xU ≤ 2 * w + 2) := by omega
  clear_value c3
  by_cases h8 : 8 ≤ hs
  · have hP6 : 6 * xU ≤ (hs - 2) * xU := Nat.mul_le_mul_right xU (by omega)
    exfalso
    linarith only [h3b, hy2q, hb', hf1, hf, hP, hP6]
  by_cases h4 : hs = 4
  · subst h4
    have hlog : Nat.log 2 3 < 2 := Nat.log_lt_of_lt_pow (by norm_num) (by norm_num)
    have hP4 : (4 - 2) * xU = 2 * xU := rfl
    rw [hP4] at hP
    rcases hnum with hn | ⟨hn1, hn2⟩
    · linarith only [h3b, hB2, hy2q, hb', hf1, hf, hP, hcap, hn, hlog]
    · linarith only [h3b, hB2, hy2q, hb', hf1, hf, hP, hcap, hn1, hn2, hlog]
  · have hlog : Nat.log 2 (hs - 1) < 3 := Nat.log_lt_of_lt_pow (by omega) (by
      have : hs - 1 < 8 := by omega
      simpa using this)
    have hP3 : 3 * xU ≤ (hs - 2) * xU := Nat.mul_le_mul_right xU (by omega)
    rcases hnum with hn | ⟨hn1, hn2⟩
    · linarith only [h3b, hB2, hy2q, hb', hf1, hf, hP, hP3, hcap, hn, hlog]
    · linarith only [h3b, hB2, hy2q, hb', hf1, hf, hP, hP3, hcap, hn1, hn2, hlog]
end Erdos561
end Mod40
