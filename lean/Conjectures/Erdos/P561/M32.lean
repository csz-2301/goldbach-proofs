import Mathlib.Order.Lattice.Nat
import Conjectures.Erdos.P561.M28
import Conjectures.Erdos.P561.M31
/- Adapted from github.com/rleshner/erdos-561 (1abd4cd12c3782d22916dbf41f4dfaf26c8f4cbc), MIT License, Copyright (c) 2026 Robert Leshner. -/
section Mod158
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private lemma edgeCount_delete_independent {N : ℕ} (G : SimpleGraph (Fin N)) (Z : Finset (Fin N))
    (indep : ∀ u ∈ Z, ∀ v ∈ Z, ¬ G.Adj u v) :
    (deleteVertsEdges G Z).edgeSet.ncard + ∑ v ∈ Z, G.degree v = G.edgeSet.ncard := by
  induction Z using Finset.induction_on with
  | empty => simp [deleteVertsEdges_empty]
  | insert x Z hx ih =>
    have sub := Finset.subset_insert x Z
    have remain := ih (fun u hu v hv => indep u (sub hu) v (sub hv))
    have nbr : (deleteVertsEdges G Z).neighborFinset x = G.neighborFinset x := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset]
      exact ⟨fun h => h.1, fun h => ⟨h, hx,
        fun hy => indep x (Finset.mem_insert_self ..) y (sub hy) h⟩⟩
    have count := edgeSet_ncard_eq_degree_add_deleteVertexEdges (deleteVertsEdges G Z) x
    rw [← SimpleGraph.card_neighborFinset_eq_degree, nbr, SimpleGraph.card_neighborFinset_eq_degree] at count
    rw [deleteVertsEdges_insert, Finset.sum_insert hx]
    omega
set_option maxHeartbeats 400000 in
lemma deg2_maxMatch_odd_peel {N : ℕ} (H : SimpleGraph (Fin N)) (hdeg2 : ∀ v : Fin N, H.degree v ≤ 2) :
    ∃ (Z_odd : Finset (Fin N)) (R₀ B₀ : SimpleGraph (Fin N)),
      R₀ ≤ deleteVertsEdges H Z_odd ∧
      B₀ = deleteVertsEdges H Z_odd \ R₀ ∧
      (∀ v : Fin N, R₀.degree v ≤ 1) ∧
      (∀ v : Fin N, B₀.degree v ≤ 1) ∧
      3 * Z_odd.card + B₀.edgeSet.ncard ≤ H.edgeSet.ncard := by
  let Matchings : Finset (Finset (Sym2 (Fin N))) :=
    H.edgeFinset.powerset.filter (fun E =>
      ∀ v : Fin N, (E.filter (fun e => v ∈ e)).card ≤ 1)
  have hbot_mem : (∅ : Finset (Sym2 (Fin N))) ∈ Matchings := by
    simp [Matchings]
  obtain ⟨E_M, hEM_mem, hEM_max⟩ := Finset.exists_max_image Matchings Finset.card ⟨∅, hbot_mem⟩
  have hEM_sub : E_M ⊆ H.edgeFinset := Finset.mem_powerset.mp (Finset.mem_filter.mp hEM_mem).1
  have hEM_deg : ∀ v : Fin N, (E_M.filter (fun e => v ∈ e)).card ≤ 1 :=
    (Finset.mem_filter.mp hEM_mem).2
  let M : SimpleGraph (Fin N) := SimpleGraph.fromEdgeSet (E_M : Set (Sym2 (Fin N)))
  have hM_adj : ∀ u v : Fin N, M.Adj u v ↔ s(u, v) ∈ E_M := fun u v => by
    simp only [M, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
    constructor
    · exact fun h => h.1
    · intro h; exact ⟨h, H.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (hEM_sub h))⟩
  have hM_le : M ≤ H := fun u v huv =>
    SimpleGraph.mem_edgeFinset.mp (hEM_sub ((hM_adj u v).mp huv))
  have hM_ef : M.edgeFinset = E_M := by
    ext e; induction e using Sym2.ind with | _ u v =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, hM_adj]
  have hinc (x : Fin N) : (E_M.filter (fun e => x ∈ e)).card = M.degree x := by
    rw [← M.card_incidenceFinset_eq_degree, M.incidenceFinset_eq_filter, hM_ef]
  have hM_deg (v : Fin N) : M.degree v ≤ 1 := (hinc v) ▸ hEM_deg v
  have covered {u v : Fin N} (edge : H.Adj u v) (unmatched : M.degree u = 0) :
      M.degree v = 1 := by
    by_contra ne
    have v0 : M.degree v = 0 := by have := hM_deg v; omega
    have fresh : s(u, v) ∉ E_M := fun h =>
      (Nat.ne_of_gt ((hM_adj u v).mpr h).degree_pos_left) unmatched
    have bigger : insert s(u, v) E_M ∈ Matchings := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.insert_subset (SimpleGraph.mem_edgeFinset.mpr edge) hEM_sub), fun x => ?_⟩
      rw [Finset.filter_insert]
      split_ifs with member
      · have zero : (E_M.filter (fun e => x ∈ e)).card = 0 := by
          rw [hinc]; rcases Sym2.mem_iff.mp member with rfl | rfl <;> assumption
        exact (Finset.card_insert_le ..).trans (by omega)
      · exact hEM_deg x
    have contra := hEM_max _ bigger
    rw [Finset.card_insert_of_notMem fresh] at contra
    omega
  let H_rem := H \ M
  have hdeg_add (v : Fin N) : M.degree v + H_rem.degree v = H.degree v := by
    simp only [← SimpleGraph.card_neighborFinset_eq_degree, H_rem, SimpleGraph.neighborFinset_sdiff]
    rw [add_comm, Finset.card_sdiff_add_card_eq_card (fun x hx => (SimpleGraph.mem_neighborFinset ..).mpr (hM_le ((SimpleGraph.mem_neighborFinset ..).mp hx)))]
  let Z_odd : Finset (Fin N) := Finset.univ.filter (fun v => 2 ≤ H_rem.degree v)
  have hZ_M0 : ∀ v ∈ Z_odd, M.degree v = 0 := fun v hv => by
    have h1 := (Finset.mem_filter.mp hv).2
    have h2 := hdeg_add v
    have h3 := hdeg2 v; omega
  have hZ_rem2 : ∀ v ∈ Z_odd, H_rem.degree v = 2 := fun v hv => by
    have h1 := (Finset.mem_filter.mp hv).2
    have h2 := hdeg_add v
    have h3 := hdeg2 v; omega
  have hZ_indep (u) (hu : u ∈ Z_odd) (v) (hv : v ∈ Z_odd) : ¬ H.Adj u v := by
    intro edge
    have := covered edge (hZ_M0 u hu)
    have := hZ_M0 v hv
    omega
  have disj : (Z_odd : Set (Fin N)).PairwiseDisjoint (fun x => H_rem.neighborFinset x) := by
    intro u hu v _ ne
    apply Finset.disjoint_left.mpr
    intro x hxu hxv
    have ux := (SimpleGraph.mem_neighborFinset ..).mp hxu
    have vx := (SimpleGraph.mem_neighborFinset ..).mp hxv
    have card : (H_rem.neighborFinset x).card ≤ 1 := by
      rw [H_rem.card_neighborFinset_eq_degree]
      have := covered ux.1 (hZ_M0 u hu)
      have := hdeg_add x
      have := hdeg2 x
      omega
    exact ne (Finset.card_le_one.mp card _ ((SimpleGraph.mem_neighborFinset ..).mpr ux.symm)
      _ ((SimpleGraph.mem_neighborFinset ..).mpr vx.symm))
  let S := Z_odd.biUnion (fun x => H_rem.neighborFinset x)
  have twice : S.card = 2 * Z_odd.card := by
    rw [Finset.card_biUnion disj]
    simp only [SimpleGraph.card_neighborFinset_eq_degree]
    rw [Finset.sum_congr rfl hZ_rem2, Finset.sum_const, smul_eq_mul, mul_comm]
  have matched (x : Fin N) (hx : x ∈ S) : M.degree x = 1 := by
    obtain ⟨v, hv, hxv⟩ := Finset.mem_biUnion.mp hx
    exact covered ((SimpleGraph.mem_neighborFinset ..).mp hxv).1 (hZ_M0 v hv)
  have hZ_card : Z_odd.card ≤ M.edgeSet.ncard := by
    have count : S.card ≤ ∑ x : Fin N, M.degree x := calc
      S.card = ∑ x ∈ S, M.degree x := by rw [Finset.sum_congr rfl matched]; simp
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hand (G : SimpleGraph (Fin N)) : ∑ x : Fin N, G.degree x = 2 * G.edgeSet.ncard := by
      rw [G.sum_degrees_eq_twice_card_edges, ← Set.ncard_coe_finset, G.coe_edgeFinset]
    have total : ∑ x : Fin N, M.degree x = 2 * M.edgeSet.ncard := by convert hand M
    rw [twice, total] at count
    omega
  have hM_le_del : M ≤ deleteVertsEdges H Z_odd := fun u v huv => by
    refine ⟨hM_le huv, fun hu => ?_, fun hv => ?_⟩
    · have hpos : 0 < M.degree u := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨v, (SimpleGraph.mem_neighborFinset ..).mpr huv⟩
      have := hZ_M0 u hu; omega
    · have hpos : 0 < M.degree v := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset ..).mpr huv.symm⟩
      have := hZ_M0 v hv; omega
  let B₀ : SimpleGraph (Fin N) := deleteVertsEdges H Z_odd \ M
  have hB₀_deg : ∀ v : Fin N, B₀.degree v ≤ 1 := fun v => by
    have hB₀_le : B₀ ≤ deleteVertsEdges H_rem Z_odd := fun _ _ h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩
    have h1 := SimpleGraph.degree_le_of_le hB₀_le (v := v)
    by_cases hv : v ∈ Z_odd
    · have h0 : (deleteVertsEdges H_rem Z_odd).degree v = 0 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw; exact ((SimpleGraph.mem_neighborFinset ..).mp hw).2.1 hv
      omega
    · have hle : (deleteVertsEdges H_rem Z_odd).degree v ≤ H_rem.degree v :=
        SimpleGraph.degree_le_of_le (fun _ _ h => h.1)
      have hlt : H_rem.degree v < 2 := by
        by_contra hge; exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      omega
  have removed := edgeCount_delete_independent H Z_odd hZ_indep
  have degrees (v : Fin N) (hv : v ∈ Z_odd) : H.degree v = 2 := by
    have := hdeg_add v; have := hZ_M0 v hv; have := hZ_rem2 v hv; omega
  rw [Finset.sum_congr rfl degrees, Finset.sum_const, smul_eq_mul] at removed
  have remaining : B₀.edgeSet.ncard + M.edgeSet.ncard = (deleteVertsEdges H Z_odd).edgeSet.ncard := by
    rw [show B₀.edgeSet = (deleteVertsEdges H Z_odd).edgeSet \ M.edgeSet from SimpleGraph.edgeSet_sdiff _ _]
    exact Set.ncard_sdiff_add_ncard_of_subset (SimpleGraph.edgeSet_mono hM_le_del)
  have hE_tot : 3 * Z_odd.card + B₀.edgeSet.ncard ≤ H.edgeSet.ncard := by
    omega
  refine ⟨Z_odd, M, B₀, hM_le_del, rfl, fun v => ?_, fun v => ?_, hE_tot⟩
  · convert hM_deg v
  · convert hB₀_deg v
lemma peel_3tau11_ge4 {N D : ℕ} (hD4 : 4 ≤ D) (H : SimpleGraph (Fin N))
    (hdeg : ∀ v : Fin N, H.degree v ≤ D - 1) :
    ∃ (S₁₁ Z₄ : Finset (Fin N)) (z : ℕ → ℕ) (R₀ B₀ : SimpleGraph (Fin N)),
      Z₄ ⊆ S₁₁ ∧
      R₀ ≤ deleteVertsEdges H S₁₁ ∧
      B₀ = deleteVertsEdges H S₁₁ \ R₀ ∧
      (∀ v : Fin N, R₀.degree v ≤ 1) ∧
      (∀ v : Fin N, B₀.degree v ≤ 1) ∧
      3 * S₁₁.card + (∑ h ∈ Finset.Icc 4 D, z h) + B₀.edgeSet.ncard ≤ H.edgeSet.ncard ∧
      (∀ h ∈ Finset.Icc 4 D, ∀ α β, α + β = h - 1 →
        (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) → tauAB H α β ≤ z h) ∧
      (∀ (b : List ℕ) (G : SimpleGraph (Fin N)) (cB : (starForestL b).Copy G)
        (J : Finset (Fin b.length)),
        (∀ i ∈ J, ∀ l : Fin b[i], H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩)) →
        ∀ h ∈ Finset.Icc 4 D, (J.filter (fun i => h ≤ b[i])).card ≤ z h) := by
  suffices hmain : ∀ m : ℕ, ∀ (G : SimpleGraph (Fin N)), G.edgeSet.ncard ≤ m →
      (∀ v : Fin N, G.degree v ≤ D - 1) →
      ∃ (S₁₁ Z₄ : Finset (Fin N)) (z : ℕ → ℕ) (R₀ B₀ : SimpleGraph (Fin N)),
        Z₄ ⊆ S₁₁ ∧
        R₀ ≤ deleteVertsEdges G S₁₁ ∧
        B₀ = deleteVertsEdges G S₁₁ \ R₀ ∧
        (∀ v : Fin N, R₀.degree v ≤ 1) ∧
        (∀ v : Fin N, B₀.degree v ≤ 1) ∧
        3 * S₁₁.card + (∑ h ∈ Finset.Icc 4 D, z h) + B₀.edgeSet.ncard ≤ G.edgeSet.ncard ∧
        (∀ h ∈ Finset.Icc 4 D, ∀ α β, α + β = h - 1 →
          (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) → tauAB G α β ≤ z h) ∧
        (∀ (b : List ℕ) (G0 : SimpleGraph (Fin N)) (cB : (starForestL b).Copy G0)
          (J : Finset (Fin b.length)),
          (∀ i ∈ J, ∀ l : Fin b[i], G.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩)) →
          ∀ h ∈ Finset.Icc 4 D, (J.filter (fun i => h ≤ b[i])).card ≤ z h) by
    exact hmain H.edgeSet.ncard H le_rfl hdeg
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro G hm hGdeg
    by_cases hle2 : ∀ v : Fin N, G.degree v ≤ 2
    · obtain ⟨Z_odd, R₀, B₀, hRle, hBeq, hRdeg, hBdeg, hE⟩ := deg2_maxMatch_odd_peel G hle2
      refine ⟨Z_odd, ∅, fun _ => 0, R₀, B₀, Finset.empty_subset _, hRle, hBeq, hRdeg, hBdeg, ?_, ?_, ?_⟩
      · simpa using hE
      · intro h hh α β hsum hzo
        have hh4 := (Finset.mem_Icc.mp hh).1
        rw [tauAB_eq_zero_of_hasABColoring (hasABColoring_zeroOffset (fun v => by have := hle2 v; omega) hzo)]
      · intro b G0 cB J hJ h hh
        have hh4 := (Finset.mem_Icc.mp hh).1
        suffices hEmpty : J.filter (fun i => h ≤ b[i]) = ∅ by rw [hEmpty, Finset.card_empty]
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hiJ, hbi⟩
        have hsub : (Finset.univ : Finset (Fin b[i])).image (fun l => cB ⟨i, l.succ⟩) ⊆
            G.neighborFinset (cB ⟨i, 0⟩) := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨l, _, rfl⟩
          exact (SimpleGraph.mem_neighborFinset ..).mpr (hJ i hiJ l)
        have hcard : ((Finset.univ : Finset (Fin b[i])).image (fun l => cB ⟨i, l.succ⟩)).card = b[i] := by
          rw [Finset.card_image_of_injective _ (fun l₁ l₂ heq => by
            have := eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2
            exact Fin.succ_injective _ this), Finset.card_univ, Fintype.card_fin]
        have hle := Finset.card_le_card hsub
        rw [hcard, SimpleGraph.card_neighborFinset_eq_degree] at hle
        have := hle2 (cB ⟨i, 0⟩); omega
    · push Not at hle2
      obtain ⟨v₀, _, hv₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin N))
        (fun v => G.degree v) ⟨hle2.choose, Finset.mem_univ _⟩
      set d := G.degree v₀
      have hd3 : 3 ≤ d := by have := hv₀_max hle2.choose (Finset.mem_univ _); have := hle2.choose_spec; omega
      have hd_le_D1 : d ≤ D - 1 := hGdeg v₀
      let G' := deleteVertexEdges G v₀
      have hG'_le : G' ≤ G := fun _ _ h => h.1
      have hG'_deg : ∀ v : Fin N, G'.degree v ≤ D - 1 := fun v =>
        le_trans (SimpleGraph.degree_le_of_le hG'_le) (hGdeg v)
      have hG'_edges : G'.edgeSet.ncard + d = G.edgeSet.ncard := by
        have h1 := edgeSet_ncard_eq_degree_add_deleteVertexEdges G v₀
        dsimp only [G', d]; omega
      have hm' : G'.edgeSet.ncard < m := by omega
      obtain ⟨S₁₁', Z₄', z', R₀', B₀', hZ4_sub', hRle', hBeq', hRdeg', hBdeg', hE', htau', hhit'⟩ :=
        ih G'.edgeSet.ncard hm' G' le_rfl hG'_deg
      have hdel_eq : deleteVertsEdges G' S₁₁' = deleteVertsEdges G (insert v₀ S₁₁') := by
        ext u v
        simp only [G', deleteVertsEdges, deleteVertexEdges, Finset.mem_insert, not_or]
        tauto
      let S₁₁ := insert v₀ S₁₁'
      let Z₄ := if 4 ≤ d then insert v₀ Z₄' else Z₄'
      let z : ℕ → ℕ := fun h => z' h + if 4 ≤ h ∧ h ≤ d then 1 else 0
      have hZ4_sub : Z₄ ⊆ S₁₁ := by
        dsimp only [Z₄, S₁₁]
        split_ifs
        · exact Finset.insert_subset_insert v₀ hZ4_sub'
        · exact Finset.Subset.trans hZ4_sub' (Finset.subset_insert v₀ S₁₁')
      have hsum_z : ∑ h ∈ Finset.Icc 4 D, z h = (∑ h ∈ Finset.Icc 4 D, z' h) + (d - 3) := by
        dsimp only [z]
        rw [Finset.sum_add_distrib]
        congr 1
        by_cases hd4 : 4 ≤ d
        · have hfilt : (Finset.Icc 4 D).filter (fun h => 4 ≤ h ∧ h ≤ d) = Finset.Icc 4 d := by
            ext h; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
          rw [Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_const_zero, add_zero,
            hfilt, Nat.card_Icc]; omega
        · have h0 : ∀ h ∈ Finset.Icc 4 D, (if 4 ≤ h ∧ h ≤ d then 1 else 0) = 0 := fun h _ =>
            if_neg (by omega)
          rw [Finset.sum_eq_zero h0]; omega
      have hE : 3 * S₁₁.card + (∑ h ∈ Finset.Icc 4 D, z h) + B₀'.edgeSet.ncard ≤ G.edgeSet.ncard := by
        have hcard_ins : S₁₁.card ≤ S₁₁'.card + 1 := Finset.card_insert_le v₀ S₁₁'
        omega
      have htau : ∀ h ∈ Finset.Icc 4 D, ∀ α β, α + β = h - 1 →
          (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) → tauAB G α β ≤ z h := by
        intro h hh α β hsum hzo
        have hh4 := (Finset.mem_Icc.mp hh).1
        by_cases hle_d : h ≤ d
        · have h1 : tauAB G α β ≤ tauAB G' α β + 1 := tauAB_le_deleteVertexEdges_succ G v₀ α β
          have h2 := htau' h hh α β hsum hzo
          dsimp only [z]; rw [if_pos ⟨hh4, hle_d⟩]; omega
        · have hdeg_le : ∀ v : Fin N, G.degree v ≤ α + β := fun v => by
            have := hv₀_max v (Finset.mem_univ v); omega
          rw [tauAB_eq_zero_of_hasABColoring (hasABColoring_zeroOffset hdeg_le hzo)]
          exact Nat.zero_le _
      have hhit : ∀ (b : List ℕ) (G0 : SimpleGraph (Fin N)) (cB : (starForestL b).Copy G0)
          (J : Finset (Fin b.length)),
          (∀ i ∈ J, ∀ l : Fin b[i], G.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩)) →
          ∀ h ∈ Finset.Icc 4 D, (J.filter (fun i => h ≤ b[i])).card ≤ z h := by
        intro b G0 cB J hJ h hh
        have hh4 := (Finset.mem_Icc.mp hh).1
        by_cases hle_d : h ≤ d
        · let J_h := J.filter (fun i => h ≤ b[i])
          let J_v0 := J_h.filter (fun i => ∃ l : Fin (b[i] + 1), cB ⟨i, l⟩ = v₀)
          let J_no := J_h.filter (fun i => ¬ ∃ l : Fin (b[i] + 1), cB ⟨i, l⟩ = v₀)
          have hpart : J_v0.card + J_no.card = J_h.card :=
            Finset.card_filter_add_card_filter_not (s := J_h) _
          have hJv0_le1 : J_v0.card ≤ 1 := by
            rw [Finset.card_le_one]
            intro i₁ hi₁ i₂ hi₂
            obtain ⟨l₁, hl₁⟩ := (Finset.mem_filter.mp hi₁).2
            obtain ⟨l₂, hl₂⟩ := (Finset.mem_filter.mp hi₂).2
            exact congrArg Sigma.fst (cB.injective (hl₁.trans hl₂.symm))
          have hJno_adj : ∀ i ∈ J_no, ∀ l : Fin b[i], G'.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := by
            intro i hi l
            rcases Finset.mem_filter.mp hi with ⟨hiJh, hno⟩
            refine ⟨hJ i (Finset.mem_filter.mp hiJh).1 l, ?_, ?_⟩
            · intro h0; exact hno ⟨0, h0⟩
            · intro hl; exact hno ⟨l.succ, hl⟩
          have hJno_le : J_no.card ≤ z' h := by
            have h1 := hhit' b G0 cB J_no hJno_adj h hh
            have hsub : J_no = J_no.filter (fun i => h ≤ b[i]) := by
              ext i; simp only [Finset.mem_filter]
              exact ⟨fun hi => ⟨hi, (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2⟩, fun h => h.1⟩
            rw [← hsub] at h1; exact h1
          change J_h.card ≤ z h
          dsimp only [z]; rw [if_pos ⟨hh4, hle_d⟩]; omega
        · suffices hEmpty : J.filter (fun i => h ≤ b[i]) = ∅ by rw [hEmpty, Finset.card_empty]; exact Nat.zero_le _
          rw [Finset.eq_empty_iff_forall_notMem]
          intro i hi
          rcases Finset.mem_filter.mp hi with ⟨hiJ, hbi⟩
          have hsub : (Finset.univ : Finset (Fin b[i])).image (fun l => cB ⟨i, l.succ⟩) ⊆
              G.neighborFinset (cB ⟨i, 0⟩) := by
            intro x hx; rcases Finset.mem_image.mp hx with ⟨l, _, rfl⟩
            exact (SimpleGraph.mem_neighborFinset ..).mpr (hJ i hiJ l)
          have hcard : ((Finset.univ : Finset (Fin b[i])).image (fun l => cB ⟨i, l.succ⟩)).card = b[i] := by
            rw [Finset.card_image_of_injective _ (fun l₁ l₂ heq => by
              have := eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2
              exact Fin.succ_injective _ this), Finset.card_univ, Fintype.card_fin]
          have hle := Finset.card_le_card hsub
          rw [hcard, SimpleGraph.card_neighborFinset_eq_degree] at hle
          have := hv₀_max (cB ⟨i, 0⟩) (Finset.mem_univ _); omega
      exact ⟨S₁₁, Z₄, z, R₀', B₀', hZ4_sub, hdel_eq ▸ hRle', hdel_eq ▸ hBeq',
        hRdeg', hBdeg', hE, htau, hhit⟩
end Erdos561
end Mod158
section Mod159
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private lemma edgeFinset_card_eq_ncard_b0 {N : ℕ} (G : SimpleGraph (Fin N)) :
    G.edgeFinset.card = G.edgeSet.ncard := by
  rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
set_option maxHeartbeats 600000 in
lemma fitBdry_t_2y2_sum_y4_le {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hx2 : 1 ≤ countGe w.a' 2)
    (T₄ : Finset ℕ) (hT₄_sub : T₄ ⊆ Finset.Icc 4 ctx.D) :
    ∃ z : ℕ → ℕ,
      (∀ h ∈ Finset.Icc 4 ctx.D, ∀ α β, α + β = h - 1 →
        (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) → tauAB ctx.H α β ≤ z h) ∧
      w.b'.length + 2 * countGe w.b' 2 +
        (∑ h ∈ T₄, countGe w.b' h) + (∑ h ∈ Finset.Icc 4 ctx.D \ T₄, z h) ≤
        ctx.H.edgeSet.ncard + 2 * w.w_star + 1 := by
  have hD5 := ctx.hD5
  have hKcard := w.hK_card
  obtain ⟨S₁₁, Z₄, z, R₀, B₀, _, hRle, hBeq, hRdeg, hBdeg, hE_peel, htau_z, hhit_z⟩ :=
    peel_3tau11_ge4 (by omega : 4 ≤ ctx.D) ctx.H ctx.hdegH
  let R : SimpleGraph (Fin ctx.N) := {
    Adj := fun u v => ctx.G.Adj u v ∧ ((∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K) ∨ R₀.Adj u v)
    symm := ⟨fun _ _ ⟨hG, h⟩ => ⟨hG.symm, h.elim (fun ⟨K, hK, hu, hv⟩ => Or.inl ⟨K, hK, hv, hu⟩)
      (fun hR => Or.inr hR.symm)⟩⟩
    loopless := ⟨fun x h => ctx.G.loopless.irrefl x h.1⟩
  }
  have hR_le : R ≤ ctx.G := fun _ _ h => h.1
  have hnoRed : ¬ Nonempty ((starForestL w.a).Copy R) := by
    rintro ⟨cR⟩
    let J_K := Finset.univ.filter (fun i : Fin w.a.length =>
      ∃ l : Fin w.a[i], R.Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) ∧
        ∃ K ∈ w.Ks₁, cR ⟨i, 0⟩ ∈ K ∧ cR ⟨i, l.succ⟩ ∈ K)
    have hJK_le : J_K.card ≤ w.W₁ := by
      let subR : SimpleGraph (Fin ctx.N) := {
        Adj := fun u v => R.Adj u v ∧ ∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K
        symm := ⟨fun _ _ ⟨h1, K, hK, hu, hv⟩ => ⟨h1.symm, K, hK, hv, hu⟩⟩
        loopless := ⟨fun x h => R.loopless.irrefl x h.1⟩
      }
      have hle := star_absorb_le_half_sum (R_K := subR) cR (fun _ _ h => h.2)
      refine le_trans (Finset.card_le_card (fun i hi => ?_)) hle
      simpa [J_K, subR] using hi
    have hsub : Finset.univ.filter (fun i : Fin w.a.length => 2 ≤ w.a[i]) ⊆ J_K := by
      intro i hi
      by_contra hnK
      have hge2 : 2 ≤ w.a[i] := (Finset.mem_filter.mp hi).2
      let l0 : Fin w.a[i] := ⟨0, by omega⟩
      let l1 : Fin w.a[i] := ⟨1, by omega⟩
      have hR0_of : ∀ l : Fin w.a[i], R₀.Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) := fun l => by
        have hadj := cR.toHom.map_rel
          (starForest_adj_center_leaf (s := w.a.length) (n := fun r => w.a[r]) i l)
        rcases hadj.2 with ⟨K, hK, h0, hl⟩ | hR0
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hadj, K, hK, h0, hl⟩) hnK
        · exact hR0
      have hsub_n : ({cR ⟨i, l0.succ⟩, cR ⟨i, l1.succ⟩} : Finset (Fin ctx.N)) ⊆
          R₀.neighborFinset (cR ⟨i, 0⟩) := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact (SimpleGraph.mem_neighborFinset ..).mpr (hR0_of l0)
        · rw [Finset.mem_singleton.mp hx']; exact (SimpleGraph.mem_neighborFinset ..).mpr (hR0_of l1)
      have hne01 : cR ⟨i, l0.succ⟩ ≠ cR ⟨i, l1.succ⟩ := fun heq => by
        have h1 := eq_of_heq (Sigma.ext_iff.mp (cR.injective heq)).2
        exact absurd (Fin.ext_iff.mp h1) (by simp [l0, l1])
      have hc2 := Finset.card_le_card hsub_n
      rw [Finset.card_pair hne01, SimpleGraph.card_neighborFinset_eq_degree] at hc2
      have := hRdeg (cR ⟨i, 0⟩); omega
    have hcg_le : countGe w.a 2 ≤ w.W₁ := by
      rw [countGe_eq_card_fin]; exact le_trans (Finset.card_le_card hsub) hJK_le
    have hdrop : countGe w.a' 2 = countGe w.a 2 - w.W₁ := ns_countGe_drop_antitone w.ha.2.2 w.W₁ 2
    omega
  obtain ⟨cB⟩ := (w.hArr R hR_le).resolve_left hnoRed
  set Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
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
  have hJrem_cg : ∀ h : ℕ, 1 ≤ h → countGe w.b' h ≤ (J_rem.filter (fun i => h ≤ w.b[i])).card := fun h _ => by
    have hdrop : countGe w.b' h = countGe w.b h - (w.W₂ + ctx.X.card) :=
      ns_countGe_drop_antitone w.hb.2.2 (w.W₂ + ctx.X.card) h
    have hall := countGe_eq_card_fin w.b h
    have hsub : Finset.univ.filter (fun i : Fin w.b.length => h ≤ w.b[i]) ⊆
        (J_rem.filter (fun i => h ≤ w.b[i])) ∪ (J_X ∪ J_K2) := by
      intro i hi
      by_cases hm : i ∈ J_X ∪ J_K2
      · exact Finset.mem_union_right _ hm
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hm⟩, (Finset.mem_filter.mp hi).2⟩)
    have hle := Finset.card_le_card hsub
    have hu1 := Finset.card_union_le (J_rem.filter (fun i => h ≤ w.b[i])) (J_X ∪ J_K2)
    have hu2 := Finset.card_union_le J_X J_K2
    omega
  have hedge_H : ∀ i ∈ J_rem, ∀ l : Fin w.b[i],
      ¬ (cB ⟨i, 0⟩ ∈ w.K_star ∧ cB ⟨i, l.succ⟩ ∈ w.K_star) →
      ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) ∧ ¬ R₀.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := by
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
        · exact hadj.2 ⟨hadj.1, Or.inl ⟨K, hK1, hK2.1, hK2.2⟩⟩
        · exact hnotK2 K (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hKm⟩, hK1⟩) l hK2
    exact ⟨hHadj, fun hR0 => hadj.2 ⟨hadj.1, Or.inr hR0⟩⟩
  let V_K : Fin w.b.length → Finset (Fin ctx.N) := fun i =>
    ((Finset.univ : Finset (Fin (w.b[i] + 1))).image (fun l => cB ⟨i, l⟩)).filter (· ∈ w.K_star)
  let H_L : (i : Fin w.b.length) → Finset (Fin w.b[i]) := fun i =>
    Finset.univ.filter (fun l => ¬ (cB ⟨i, 0⟩ ∈ w.K_star ∧ cB ⟨i, l.succ⟩ ∈ w.K_star))
  have hVK_sum : ∑ i ∈ J_rem, (V_K i).card ≤ 2 * w.w_star + 1 := by
    have hdisj : (J_rem : Set (Fin w.b.length)).PairwiseDisjoint V_K := by
      intro i₁ _ i₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro x h1 h2
      rcases Finset.mem_image.mp (Finset.mem_filter.mp h1).1 with ⟨l₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp h2).1 with ⟨l₂, _, heq⟩
      exact hne (congrArg Sigma.fst (cB.injective heq)).symm
    rw [← Finset.card_biUnion hdisj, ← hKcard]
    exact Finset.card_le_card (fun x hx => by
      rcases Finset.mem_biUnion.mp hx with ⟨i, _, hi⟩
      exact (Finset.mem_filter.mp hi).2)
  let hitsS : Fin w.b.length → Prop := fun i => ∃ l : Fin (w.b[i] + 1), cB ⟨i, l⟩ ∈ S₁₁
  have hJS_le : (J_rem.filter hitsS).card ≤ S₁₁.card :=
    le_trans (Finset.card_le_card (fun i hi => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)) (stars_touching_le_card cB S₁₁)
  have hnoS_HL_le1 : ∀ i ∈ J_rem, ¬ hitsS i → (H_L i).card ≤ 1 := fun i hi hnoS => by
    rw [Finset.card_le_one]
    intro l₁ hl₁ l₂ hl₂
    by_contra hne
    have h1 := hedge_H i hi l₁ (Finset.mem_filter.mp hl₁).2
    have h2 := hedge_H i hi l₂ (Finset.mem_filter.mp hl₂).2
    have hB1 : B₀.Adj (cB ⟨i, 0⟩) (cB ⟨i, l₁.succ⟩) := by
      rw [hBeq]; exact ⟨⟨h1.1, fun h => hnoS ⟨0, h⟩, fun h => hnoS ⟨l₁.succ, h⟩⟩, h1.2⟩
    have hB2 : B₀.Adj (cB ⟨i, 0⟩) (cB ⟨i, l₂.succ⟩) := by
      rw [hBeq]; exact ⟨⟨h2.1, fun h => hnoS ⟨0, h⟩, fun h => hnoS ⟨l₂.succ, h⟩⟩, h2.2⟩
    have hne_v : cB ⟨i, l₁.succ⟩ ≠ cB ⟨i, l₂.succ⟩ := fun heq =>
      hne (Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2))
    have hsub : ({cB ⟨i, l₁.succ⟩, cB ⟨i, l₂.succ⟩} : Finset (Fin ctx.N)) ⊆ B₀.neighborFinset (cB ⟨i, 0⟩) := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact (SimpleGraph.mem_neighborFinset ..).mpr hB1
      · rw [Finset.mem_singleton.mp hx']; exact (SimpleGraph.mem_neighborFinset ..).mpr hB2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hne_v, SimpleGraph.card_neighborFinset_eq_degree] at hle
    have := hBdeg (cB ⟨i, 0⟩); omega
  let J_B0 := J_rem.filter (fun i => ¬ hitsS i ∧ 1 ≤ (H_L i).card)
  have hJB0_le : J_B0.card ≤ B₀.edgeSet.ncard := by
    rw [← edgeFinset_card_eq_ncard_b0 B₀]
    have hex : ∀ i ∈ J_B0, ∃ l ∈ H_L i, B₀.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := fun i hi => by
      rcases Finset.mem_filter.mp hi with ⟨hiR, hnoS, hpos⟩
      obtain ⟨l, hl⟩ := Finset.card_pos.mp hpos
      have h1 := hedge_H i hiR l (Finset.mem_filter.mp hl).2
      refine ⟨l, hl, ?_⟩
      rw [hBeq]; exact ⟨⟨h1.1, fun h => hnoS ⟨0, h⟩, fun h => hnoS ⟨l.succ, h⟩⟩, h1.2⟩
    let fe : Fin w.b.length → Sym2 (Fin ctx.N) := fun i =>
      if hi : i ∈ J_B0 then s(cB ⟨i, 0⟩, cB ⟨i, (hex i hi).choose.succ⟩) else s(cB ⟨i, 0⟩, cB ⟨i, 0⟩)
    refine Finset.card_le_card_of_injOn fe (fun i hi => ?_) (fun i₁ hi₁ i₂ hi₂ heq => ?_)
    · rw [Finset.mem_coe] at hi ⊢
      simp only [fe, dif_pos hi, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact (hex i hi).choose_spec.2
    · rw [Finset.mem_coe] at hi₁ hi₂
      simp only [fe, dif_pos hi₁, dif_pos hi₂] at heq
      rcases Sym2.eq_iff.mp heq with ⟨h0, _⟩ | ⟨h0, _⟩
      · exact congrArg Sigma.fst (cB.injective h0)
      · exact congrArg Sigma.fst (cB.injective h0)
  have hHL_hit_z : ∀ h ∈ Finset.Icc 4 ctx.D, (J_rem.filter (fun i => h ≤ (H_L i).card)).card ≤ z h := by
    intro h hh
    let J_h := J_rem.filter (fun i => h ≤ (H_L i).card)
    have hh4 := (Finset.mem_Icc.mp hh).1
    let L_h : List (Fin w.b.length) := J_h.toList
    let b_sub : List ℕ := L_h.map (fun i => (H_L i).card)
    have hidx_eq : ∀ k : Fin b_sub.length, b_sub[k] = (H_L (L_h[k]'(by simpa [b_sub] using k.2))).card := fun k => by
      simp [b_sub]
    let eL : (k : Fin b_sub.length) → Fin b_sub[k] ≃ (H_L (L_h[k]'(by simpa [b_sub] using k.2))) := fun k =>
      (Fin.castOrderIso (hidx_eq k)).toEquiv.trans (Finset.equivFin _).symm
    let f_emb : (Σ k : Fin b_sub.length, Fin (b_sub[k] + 1)) → Fin ctx.N := fun p =>
      let i := L_h[p.1]'(by simpa [b_sub] using p.1.2)
      Fin.cases (cB ⟨i, 0⟩) (fun l => cB ⟨i, (eL p.1 l).1.succ⟩) p.2
    have hf_inj : Function.Injective f_emb := by
      rintro ⟨k₁, r₁⟩ ⟨k₂, r₂⟩ heq
      have hL_nodup : L_h.Nodup := Finset.nodup_toList J_h
      have hi_eq : L_h[k₁]'(by simpa [b_sub] using k₁.2) = L_h[k₂]'(by simpa [b_sub] using k₂.2) := by
        cases r₁ using Fin.cases with
        | zero =>
          cases r₂ using Fin.cases with
          | zero => dsimp only [f_emb, Fin.cases_zero] at heq; exact congrArg Sigma.fst (cB.injective heq)
          | succ l₂ => dsimp only [f_emb, Fin.cases_zero, Fin.cases_succ] at heq; exact congrArg Sigma.fst (cB.injective heq)
        | succ l₁ =>
          cases r₂ using Fin.cases with
          | zero => dsimp only [f_emb, Fin.cases_zero, Fin.cases_succ] at heq; exact congrArg Sigma.fst (cB.injective heq)
          | succ l₂ => dsimp only [f_emb, Fin.cases_succ] at heq; exact congrArg Sigma.fst (cB.injective heq)
      have hk_eq : k₁ = k₂ := Fin.ext ((List.Nodup.getElem_inj_iff hL_nodup).mp hi_eq)
      subst hk_eq
      cases r₁ using Fin.cases with
      | zero =>
        cases r₂ using Fin.cases with
        | zero => rfl
        | succ l₂ =>
          exfalso
          dsimp only [f_emb, Fin.cases_zero, Fin.cases_succ] at heq
          have h1 := eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2
          exact Fin.succ_ne_zero _ h1.symm
      | succ l₁ =>
        cases r₂ using Fin.cases with
        | zero =>
          exfalso
          dsimp only [f_emb, Fin.cases_zero, Fin.cases_succ] at heq
          have h1 := eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2
          exact Fin.succ_ne_zero _ h1
        | succ l₂ =>
          dsimp only [f_emb, Fin.cases_succ] at heq
          have h1 := Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2)
          have h2 : eL k₁ l₁ = eL k₁ l₂ := Subtype.ext h1
          have h3 : l₁ = l₂ := (eL k₁).injective h2
          rw [h3]
    let cSub : (starForestL b_sub).Copy ctx.H :=
      { toHom :=
          { toFun := f_emb
            map_rel' := by
              have hstep : ∀ (k : Fin b_sub.length) (r₁ r₂ : Fin (b_sub[k] + 1)),
                  r₁ ≠ r₂ → (r₁.val = 0 ∨ r₂.val = 0) →
                  ctx.H.Adj (f_emb ⟨k, r₁⟩) (f_emb ⟨k, r₂⟩) := by
                intro k r₁ r₂ hne h0
                have hi_mem : L_h[k]'(by simpa [b_sub] using k.2) ∈ J_h :=
                  (Finset.mem_toList).mp (List.getElem_mem _)
                cases r₁ using Fin.cases with
                | zero =>
                  cases r₂ using Fin.cases with
                  | zero => exact absurd rfl hne
                  | succ l₂ =>
                    exact (hedge_H _ (Finset.mem_filter.mp hi_mem).1 _
                      (Finset.mem_filter.mp (eL k l₂).2).2).1
                | succ l₁ =>
                  cases r₂ using Fin.cases with
                  | zero =>
                    exact (hedge_H _ (Finset.mem_filter.mp hi_mem).1 _
                      (Finset.mem_filter.mp (eL k l₁).2).2).1.symm
                  | succ l₂ => simp at h0
              rintro ⟨k₁, r₁⟩ ⟨k₂, r₂⟩ ⟨hne, ⟨hk, h0⟩ | ⟨hk, h0⟩⟩
              · dsimp only at hk h0; subst hk
                exact hstep k₁ r₁ r₂ (fun h => hne (by rw [h])) h0
              · dsimp only at hk h0; subst hk
                exact hstep k₂ r₁ r₂ (fun h => hne (by rw [h])) h0.symm }
        injective' := hf_inj }
    have hhit_sub := hhit_z b_sub ctx.H cSub Finset.univ (fun k _ l => by
      have hi_mem : L_h[k]'(by simpa [b_sub] using k.2) ∈ J_h :=
        (Finset.mem_toList).mp (List.getElem_mem _)
      change ctx.H.Adj (cB ⟨L_h[k]'(by simpa [b_sub] using k.2), 0⟩)
        (cB ⟨L_h[k]'(by simpa [b_sub] using k.2), (eL k l).1.succ⟩)
      exact (hedge_H _ (Finset.mem_filter.mp hi_mem).1 _
        (Finset.mem_filter.mp (eL k l).2).2).1) h hh
    have hfilt_univ : (Finset.univ.filter (fun k : Fin b_sub.length => h ≤ b_sub[k])).card = J_h.card := by
      have hall_ge : Finset.univ.filter (fun k : Fin b_sub.length => h ≤ b_sub[k]) = Finset.univ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rw [hidx_eq k]
        have hmem : L_h[k]'(by simpa [b_sub] using k.2) ∈ J_h :=
          (Finset.mem_toList).mp (List.getElem_mem _)
        exact (Finset.mem_filter.mp hmem).2
      rw [hall_ge, Finset.card_univ, Fintype.card_fin]
      simp [b_sub, L_h]
    rw [hfilt_univ] at hhit_sub; exact hhit_sub
  let sc : Fin w.b.length → ℕ := fun i =>
    1 + (if 2 ≤ w.b[i] then 2 else 0) + (T₄.filter (fun h => h ≤ w.b[i])).card
  have hsc_per : ∀ i ∈ J_rem,
      sc i ≤ (V_K i).card + (if hitsS i then 3 else 0) +
        (if ¬ hitsS i ∧ 1 ≤ (H_L i).card then 1 else 0) +
        (T₄.filter (fun h => h ≤ (H_L i).card)).card := by
    intro i hi
    have hbi_pos : 1 ≤ w.b[i] := w.hb.2.1 w.b[i] (List.getElem_mem _)
    have hT4_le_b : (T₄.filter (fun h => h ≤ w.b[i])).card ≤ w.b[i] - 3 := by
      have hsub : T₄.filter (fun h => h ≤ w.b[i]) ⊆ Finset.Icc 4 w.b[i] := fun h hh => by
        rcases Finset.mem_filter.mp hh with ⟨hT, hle⟩
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hT₄_sub hT)).1, hle⟩
      have := Finset.card_le_card hsub; rw [Nat.card_Icc] at this; omega
    have hT4_sub_HL : (T₄.filter (fun h => h ≤ (H_L i).card)).card ≤ (H_L i).card - 3 := by
      have hsub : T₄.filter (fun h => h ≤ (H_L i).card) ⊆ Finset.Icc 4 (H_L i).card := fun h hh => by
        rcases Finset.mem_filter.mp hh with ⟨hT, hle⟩
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hT₄_sub hT)).1, hle⟩
      have := Finset.card_le_card hsub; rw [Nat.card_Icc] at this; omega
    by_cases hc0K : cB ⟨i, 0⟩ ∈ w.K_star
    ·
      have hpart_i : (V_K i).card + (H_L i).card = w.b[i] + 1 := by
        have hVK_eq : (V_K i).card = 1 + (Finset.univ.filter (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩ ∈ w.K_star)).card := by
          have h1 : V_K i = insert (cB ⟨i, 0⟩)
              ((Finset.univ.filter (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩ ∈ w.K_star)).image (fun l => cB ⟨i, l.succ⟩)) := by
            ext x; simp only [V_K, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · rintro ⟨⟨r, rfl⟩, hxK⟩
              cases r using Fin.cases with
              | zero => exact Or.inl rfl
              | succ l => exact Or.inr ⟨l, hxK, rfl⟩
            · rintro (rfl | ⟨l, hlK, rfl⟩)
              · exact ⟨⟨0, rfl⟩, hc0K⟩
              · exact ⟨⟨l.succ, rfl⟩, hlK⟩
          rw [h1, Finset.card_insert_of_notMem (by
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
            intro l _ heq
            exact Fin.succ_ne_zero _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2))]
          have hcard_im : ((Finset.univ.filter (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩ ∈ w.K_star)).image
              (fun l => cB ⟨i, l.succ⟩)).card =
              (Finset.univ.filter (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩ ∈ w.K_star)).card :=
            Finset.card_image_of_injective _ (fun l₁ l₂ heq =>
              Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2))
          omega
        have hHL_eq : H_L i = Finset.univ.filter (fun l : Fin w.b[i] => ¬ cB ⟨i, l.succ⟩ ∈ w.K_star) := by
          ext l; simp [H_L, hc0K]
        rw [hVK_eq, hHL_eq]
        have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin w.b[i])))
          (fun l => cB ⟨i, l.succ⟩ ∈ w.K_star)
        rw [Finset.card_univ, Fintype.card_fin] at hsum; omega
      have hsc_le : sc i ≤ w.b[i] + 1 := by
        dsimp only [sc]; split_ifs <;> omega
      by_cases hS : hitsS i
      · have hdiff : (T₄.filter (fun h => h ≤ w.b[i])).card ≤
            (T₄.filter (fun h => h ≤ (H_L i).card)).card + (w.b[i] - (H_L i).card) := by
          have hsub : T₄.filter (fun h => h ≤ w.b[i]) ⊆
              (T₄.filter (fun h => h ≤ (H_L i).card)) ∪ Finset.Icc ((H_L i).card + 1) w.b[i] := by
            intro h hh
            rcases Finset.mem_filter.mp hh with ⟨hT, hle⟩
            by_cases h1 : h ≤ (H_L i).card
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hT, h1⟩)
            · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, hle⟩)
          have hle := Finset.card_le_card hsub
          have hu := Finset.card_union_le (T₄.filter (fun h => h ≤ (H_L i).card))
            (Finset.Icc ((H_L i).card + 1) w.b[i])
          have hcard_Icc : (Finset.Icc ((H_L i).card + 1) w.b[i]).card = w.b[i] - (H_L i).card := by
            rw [Nat.card_Icc]; omega
          omega
        dsimp only [sc]; rw [if_pos hS]; split_ifs <;> omega
      · have hHL1 := hnoS_HL_le1 i hi hS
        rw [if_neg hS]
        by_cases hHL0 : (H_L i).card = 0
        · rw [if_neg (by omega)]; omega
        · rw [if_pos ⟨hS, by omega⟩]; omega
    ·
      have hHL_eq : (H_L i).card = w.b[i] := by
        have hall : H_L i = Finset.univ := by ext l; simp [H_L, hc0K]
        rw [hall, Finset.card_univ, Fintype.card_fin]
      by_cases hS : hitsS i
      · dsimp only [sc]; rw [if_pos hS, hHL_eq]; split_ifs <;> omega
      · have hHL1 := hnoS_HL_le1 i hi hS
        have hbi1 : w.b[i] = 1 := by omega
        have hT4_0 : (T₄.filter (fun h => h ≤ w.b[i])).card = 0 := by omega
        dsimp only [sc]; rw [if_neg (by omega : ¬ 2 ≤ w.b[i]), if_neg hS, hHL_eq, if_pos ⟨hS, hbi_pos⟩]; omega
  have hsum_sc : ∑ i ∈ J_rem, sc i ≤
      (2 * w.w_star + 1) + 3 * S₁₁.card + B₀.edgeSet.ncard + ∑ h ∈ T₄, z h := by
    have h1 := Finset.sum_le_sum hsc_per
    simp only [Finset.sum_add_distrib] at h1
    have hS_sum : ∑ i ∈ J_rem, (if hitsS i then 3 else 0) = 3 * (J_rem.filter hitsS).card := by
      rw [Finset.sum_ite, Finset.sum_const, smul_eq_mul, Finset.sum_const_zero, add_zero, mul_comm]
    have hB_sum : ∑ i ∈ J_rem, (if ¬ hitsS i ∧ 1 ≤ (H_L i).card then 1 else 0) = J_B0.card := by
      rw [Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_const_zero, add_zero]
    have hT_sum : ∑ i ∈ J_rem, (T₄.filter (fun h => h ≤ (H_L i).card)).card =
        ∑ h ∈ T₄, (J_rem.filter (fun i => h ≤ (H_L i).card)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    have hT_le : ∑ h ∈ T₄, (J_rem.filter (fun i => h ≤ (H_L i).card)).card ≤ ∑ h ∈ T₄, z h :=
      Finset.sum_le_sum (fun h hh => hHL_hit_z h (hT₄_sub hh))
    omega
  have hsum_sc_lo : w.b'.length + 2 * countGe w.b' 2 + ∑ h ∈ T₄, countGe w.b' h ≤ ∑ i ∈ J_rem, sc i := by
    have h1 : ∑ i ∈ J_rem, sc i = J_rem.card + 2 * (J_rem.filter (fun i => 2 ≤ w.b[i])).card +
        ∑ h ∈ T₄, (J_rem.filter (fun i => h ≤ w.b[i])).card := by
      dsimp only [sc]
      simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1
      · congr 1
        rw [Finset.sum_ite, Finset.sum_const, smul_eq_mul, Finset.sum_const_zero, add_zero, mul_comm]
      · simp_rw [Finset.card_filter]; exact Finset.sum_comm
    have hlen : w.b'.length ≤ J_rem.card := by
      have := hJrem_cg 1 le_rfl
      rw [countGe_one_eq_length w.hb'] at this
      exact le_trans this (Finset.card_le_card (Finset.filter_subset ..))
    have hy2 : countGe w.b' 2 ≤ (J_rem.filter (fun i => 2 ≤ w.b[i])).card := hJrem_cg 2 (by decide)
    have hT4_lo : ∑ h ∈ T₄, countGe w.b' h ≤ ∑ h ∈ T₄, (J_rem.filter (fun i => h ≤ w.b[i])).card :=
      Finset.sum_le_sum (fun h hh => hJrem_cg h (by have := (Finset.mem_Icc.mp (hT₄_sub hh)).1; omega))
    omega
  have hz_split : (∑ h ∈ T₄, z h) + (∑ h ∈ Finset.Icc 4 ctx.D \ T₄, z h) = ∑ h ∈ Finset.Icc 4 ctx.D, z h := by
    have := Finset.sum_sdiff (f := z) hT₄_sub; omega
  exact ⟨z, htau_z, by omega⟩
end Erdos561
end Mod159
section Mod160
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma fitBdry_t_gt_w_B0_close (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hx2_pos : 1 ≤ countGe w.a' 2)
    (hnoRedFB : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∀ w_R : TrappedWitness ctx h, w_R.v ≠ 1)
    (hf2_ss : layerW ctx.F 2 + w.w_star ≤ ctx.Δ + (w.a'.length + countGe w.b' 2 - 1))
    (hf3_le : layerW ctx.F 3 + w.w_star ≤ ctx.Δ + (countGe w.a' 2 + countGe w.b' 2 - 1))
    (h4_ss : ∀ h ∈ Finset.Icc 4 ctx.D, ¬ IsZOCovered ctx h →
      layerW ctx.F h + w.w_star ≤ ctx.Δ + (w.a'.length + countGe w.b' h - 1))
    (hT4_big : 2 * w.a'.length + countGe w.a' 2 ≤
      w.w_star + 2 +
        ((Finset.Icc 4 ctx.D).filter (fun h => ¬ IsZOCovered ctx h)).card *
          (w.w_star + 1 - w.a'.length) + ctx.Bonus) :
    ctx.Goal := by
  have hD5 := ctx.hD5
  have hk0 : ctx.k = 0 := htop.hk0
  have hKcard := w.hK_card
  have hs_le : w.a'.length ≤ w.w_star := by omega
  have hs_pos : 1 ≤ w.a'.length := isValidSeq_length_pos w.ha'
  let T₄ := (Finset.Icc 4 ctx.D).filter (fun h => ¬ IsZOCovered ctx h)
  have hT4_sub : T₄ ⊆ Finset.Icc 4 ctx.D := Finset.filter_subset ..
  obtain ⟨z, htau_z, hmaster⟩ := fitBdry_t_2y2_sum_y4_le w hx2_pos T₄ hT4_sub
  have hW1 := fitBdry_k0_W1_le w hk0
  set c := w.w_star + 1 - w.a'.length
  have hsum_T4 : (∑ h ∈ T₄, layerW ctx.F h) + T₄.card * c ≤
      T₄.card * ctx.Δ + ∑ h ∈ T₄, countGe w.b' h := by
    have hper : ∀ h ∈ T₄, layerW ctx.F h + c ≤ ctx.Δ + countGe w.b' h := fun h hh => by
      rcases Finset.mem_filter.mp hh with ⟨hhI, hnotZO⟩
      have hss := h4_ss h hhI hnotZO
      dsimp only [c]; omega
    calc (∑ h ∈ T₄, layerW ctx.F h) + T₄.card * c
        = ∑ h ∈ T₄, (layerW ctx.F h + c) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ h ∈ T₄, (ctx.Δ + countGe w.b' h) := Finset.sum_le_sum hper
      _ = T₄.card * ctx.Δ + ∑ h ∈ T₄, countGe w.b' h := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  have hsum_U4 : ∑ h ∈ Finset.Icc 4 ctx.D \ T₄, layerW ctx.F h ≤
      (Finset.Icc 4 ctx.D \ T₄).card * ctx.Δ + ∑ h ∈ Finset.Icc 4 ctx.D \ T₄, z h := by
    have hper : ∀ h ∈ Finset.Icc 4 ctx.D \ T₄, layerW ctx.F h ≤ ctx.Δ + z h := fun h hh => by
      rcases Finset.mem_sdiff.mp hh with ⟨hhI, hnotT⟩
      have hZO : IsZOCovered ctx h := by
        by_contra hnotZO
        exact hnotT (Finset.mem_filter.mpr ⟨hhI, hnotZO⟩)
      rcases hZO with ⟨α, β, hsum, hzo, hle⟩
      exact le_trans hle (Nat.add_le_add_left (htau_z h hhI α β hsum hzo) _)
    calc ∑ h ∈ Finset.Icc 4 ctx.D \ T₄, layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc 4 ctx.D \ T₄, (ctx.Δ + z h) := Finset.sum_le_sum hper
      _ = (Finset.Icc 4 ctx.D \ T₄).card * ctx.Δ + ∑ h ∈ Finset.Icc 4 ctx.D \ T₄, z h := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  have hsplit_4 : ∑ h ∈ Finset.Icc 4 ctx.D, layerW ctx.F h =
      (∑ h ∈ T₄, layerW ctx.F h) + ∑ h ∈ Finset.Icc 4 ctx.D \ T₄, layerW ctx.F h := by
    have := Finset.sum_sdiff (f := fun h => layerW ctx.F h) hT4_sub; omega
  have hcard_4 : T₄.card + (Finset.Icc 4 ctx.D \ T₄).card = ctx.D - 3 := by
    have := Finset.card_sdiff_add_card_eq_card hT4_sub; rw [Nat.card_Icc] at this; omega
  have hsplit_1 : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
      layerW ctx.F 1 + layerW ctx.F 2 + layerW ctx.F 3 + ∑ h ∈ Finset.Icc 4 ctx.D, layerW ctx.F h := by
    have h1 : Finset.Icc 1 ctx.D = insert 1 (insert 2 (insert 3 (Finset.Icc 4 ctx.D))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    omega
  have hD_mul : ctx.Δ + ctx.Δ + ctx.Δ + T₄.card * ctx.Δ + (Finset.Icc 4 ctx.D \ T₄).card * ctx.Δ =
      ctx.D * ctx.Δ := by
    have : 3 + T₄.card + (Finset.Icc 4 ctx.D \ T₄).card = ctx.D := by omega
    calc ctx.Δ + ctx.Δ + ctx.Δ + T₄.card * ctx.Δ + (Finset.Icc 4 ctx.D \ T₄).card * ctx.Δ
        = (3 + T₄.card + (Finset.Icc 4 ctx.D \ T₄).card) * ctx.Δ := by ring
      _ = ctx.D * ctx.Δ := by rw [this]
  have hBonus : ctx.need + ctx.Bonus = ctx.E_const := by
    have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
  have he : ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := ctx.he_tot
  have _ := hnoRedFB
  show (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
  change 2 * w.a'.length + countGe w.a' 2 ≤ w.w_star + 2 + T₄.card * c + ctx.Bonus at hT4_big
  omega
end Erdos561
end Mod160
section Mod161
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma fitBdry_two_le_Bonus_of_bstar_pos (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀) (hb1 : 1 ≤ w.b_star) :
    2 ≤ ctx.Bonus := by
  have hmem : w.b_star ∈ ctx.Ks.map (bdryDef ctx.G ctx.D) :=
    List.mem_map.mpr ⟨w.K_star, w.hK, rfl⟩
  have hsum : 1 ≤ (ctx.Ks.map (bdryDef ctx.G ctx.D)).sum :=
    le_trans hb1 (List.le_sum_of_mem hmem)
  exact le_trans (htop.hb_pos_Ks2 hsum) ctx.hBonus_ge
private lemma blue_tri_fin_arith
    (s t w_star y2 sum_t E_red H0 Z SR ZSR Se JK JoutZ JoutE Jrem sum_b sum_BZ sum_BE : ℕ)
    (h1 : 1 ≤ s) (h2 : w_star + 1 ≤ t) (h3 : t ≤ Jrem) (h4 : JK + JoutZ + JoutE = Jrem)
    (h5 : sum_t ≤ sum_b) (h6 : sum_BZ + JoutZ ≤ ZSR) (h7 : sum_BE + JoutE ≤ Se)
    (h8 : 2 * JK + sum_b ≤ 2 * w_star + 1 + sum_BZ + sum_BE)
    (h8b : JK + sum_b ≤ 2 * w_star + 1 + sum_BZ)
    (h8c : y2 ≤ JK + JoutZ)
    (h9 : ZSR + SR = Z) (h10 : E_red ≤ H0)
    (h11 : SR = min (s - 1) Z)
    (h12 : Se = H0 - E_red - min (s - 1 - min (s - 1) Z) (H0 - E_red)) :
    2 * (s + t - 1) + sum_t + 2 * E_red ≤ 2 * w_star + 1 + 2 * (H0 + Z) ∧
    y2 + sum_t ≤ 2 * w_star + 1 + (Z - min (s - 1) Z) ∧
    s + t - 1 + (y2 - (Z - min (s - 1) Z)) + sum_t + E_red ≤ 2 * w_star + 1 + H0 + Z := by
  by_cases hZ : s - 1 ≤ Z
  · have hm : min (s - 1) Z = s - 1 := min_eq_left hZ
    rw [hm] at h11 h12 ⊢
    rw [Nat.sub_self, Nat.zero_min, Nat.sub_zero] at h12
    exact ⟨by omega, by omega, by omega⟩
  · have hm : min (s - 1) Z = Z := min_eq_right (by omega)
    rw [hm] at h11 h12 ⊢
    by_cases hE : s - 1 - Z ≤ H0 - E_red
    · have hm2 : min (s - 1 - Z) (H0 - E_red) = s - 1 - Z := min_eq_left hE
      rw [hm2] at h12
      exact ⟨by omega, by omega, by omega⟩
    · have hm2 : min (s - 1 - Z) (H0 - E_red) = H0 - E_red := min_eq_right (by omega)
      rw [hm2, Nat.sub_self] at h12
      exact ⟨by omega, by omega, by omega⟩
set_option maxHeartbeats 1200000 in
lemma fitBdry_blue_accounting_noBstar_tri {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hb_notfit : w.K_star.card < 2 * w.b'.length + excessSum w.b')
    (hb_lt : w.b_star < 2 * (w.a'.length - 1))
    (Z Z₃ : Finset (Fin ctx.N)) (z : ℕ → ℕ) (E_tri : Finset (Sym2 (Fin ctx.N)))
    (hZ3_sub : Z₃ ⊆ Z)
    (hH₀_deg : ∀ v : Fin ctx.N, (deleteVertsEdges ctx.H Z).degree v ≤ 1)
    (hZ_ge2 : ∀ u ∈ Z, 2 ≤ ctx.H.degree u)
    (hEtri_sub : E_tri ⊆ (deleteVertsEdges ctx.H Z).edgeFinset)
    (hEtri_spec : ∀ e ∈ E_tri, ∃ v ∈ Z \ Z₃, (∀ u ∈ e, (deleteVertsEdges ctx.H Z₃).Adj v u) ∧
      (∀ x : Fin ctx.N, (deleteVertsEdges ctx.H Z₃).Adj v x → x ∈ e))
    (hhit_le_z : ∀ (b : List ℕ) (G : SimpleGraph (Fin ctx.N)) (cB : (starForestL b).Copy G)
      (J : Finset (Fin b.length)),
      (∀ i ∈ J, ∀ l : Fin b[i], ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩)) →
      (∀ i ∈ J, ∃ l : Fin (b[i] + 1), cB ⟨i, l⟩ ∈ Z) →
      ∀ h ∈ Finset.Icc 2 ctx.D, (J.filter (fun i => h ≤ b[i])).card ≤ z h)
    (T_sub : Finset ℕ) (hT_sub : T_sub ⊆ Finset.Icc 2 ctx.D)
    (hw_lt_t : w.w_star + 1 ≤ w.b'.length) :
    ∃ k_tri : ℕ,
      (k_tri = E_tri.card ∨ 2 * (w.a'.length - 1) ≤ 2 * k_tri + 2 * Z₃.card + w.b_star) ∧
      k_tri + Z₃.card ≤ Z.card ∧
      2 * (w.a'.length + w.b'.length - 1) +
        (∑ h ∈ T_sub, (countGe w.b' h - min (z h) (Z.card - min (w.a'.length - 1) Z.card))) + 2 * k_tri ≤
        2 * w.w_star + 1 + 2 * ((deleteVertsEdges ctx.H Z).edgeSet.ncard + Z.card) ∧
      countGe w.b' 2 +
        (∑ h ∈ T_sub, (countGe w.b' h - min (z h) (Z.card - min (w.a'.length - 1) Z.card))) ≤
        2 * w.w_star + 1 + (Z.card - min (w.a'.length - 1) Z.card) ∧
      w.a'.length + w.b'.length - 1 +
        (countGe w.b' 2 - (Z.card - min (w.a'.length - 1) Z.card)) +
        (∑ h ∈ T_sub, (countGe w.b' h - min (z h) (Z.card - min (w.a'.length - 1) Z.card))) + k_tri ≤
        2 * w.w_star + 1 + (deleteVertsEdges ctx.H Z).edgeSet.ncard + Z.card := by
  set H₀ := deleteVertsEdges ctx.H Z
  have hs_pos : 1 ≤ w.a'.length := isValidSeq_length_pos w.ha'
  have hs_le_ZH₀ : w.a'.length - 1 ≤ Z.card + H₀.edgeSet.ncard :=
    fitBdry_notfit_implies_s_le_ZH₀ w hb_notfit Z
  have hH₀_card : H₀.edgeFinset.card = H₀.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
  set Z_K := Z ∩ w.K_star
  have h2ZK_le : 2 * Z_K.card ≤ w.b_star := by
    have h1 : 2 * Z_K.card ≤ ∑ u ∈ Z_K, ctx.H.degree u := by
      calc 2 * Z_K.card = ∑ _u ∈ Z_K, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ u ∈ Z_K, ctx.H.degree u := Finset.sum_le_sum (fun u hu => hZ_ge2 u (Finset.mem_inter.mp hu).1)
    have h2 : ∑ u ∈ Z_K, ctx.H.degree u ≤ ∑ u ∈ Z_K, (delIntEdgesList ctx.G ctx.Ks).degree u :=
      Finset.sum_le_sum (fun u _ => SimpleGraph.degree_le_of_le (deleteVertsEdges_le _ _))
    have h3 : ∑ u ∈ Z_K, (delIntEdgesList ctx.G ctx.Ks).degree u ≤
        ∑ u ∈ w.K_star, (delIntEdgesList ctx.G ctx.Ks).degree u :=
      Finset.sum_le_sum_of_subset Finset.inter_subset_right
    have := w.hbstar_deg; omega
  have hNpos : 0 < ctx.N := by
    obtain ⟨v, _⟩ := Finset.card_pos.mp (by rw [w.hK_card]; omega)
    exact Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ v))
  let v_of : Sym2 (Fin ctx.N) → Fin ctx.N := fun e =>
    if h : e ∈ E_tri then (hEtri_spec e h).choose else ⟨0, hNpos⟩
  have hv_of_mem : ∀ e (he : e ∈ E_tri), v_of e ∈ Z \ Z₃ := fun e he => by
    simp only [v_of, dif_pos he]; exact (hEtri_spec e he).choose_spec.1
  have hv_of_adj : ∀ e (he : e ∈ E_tri), ∀ u ∈ e, (deleteVertsEdges ctx.H Z₃).Adj (v_of e) u := fun e he => by
    simp only [v_of, dif_pos he]; exact (hEtri_spec e he).choose_spec.2.1
  have hv_of_only : ∀ e (he : e ∈ E_tri), ∀ x, (deleteVertsEdges ctx.H Z₃).Adj (v_of e) x → x ∈ e := fun e he => by
    simp only [v_of, dif_pos he]; exact (hEtri_spec e he).choose_spec.2.2
  have hv_of_inj : Set.InjOn v_of E_tri := by
    intro e₁ he₁ e₂ he₂ heq
    induction e₁ using Sym2.ind with
    | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with
      | _ a₂ b₂ =>
        have h1a : a₁ ∈ s(a₂, b₂) := hv_of_only s(a₂, b₂) he₂ a₁ (heq ▸ hv_of_adj s(a₁, b₁) he₁ a₁ (Sym2.mem_mk_left ..))
        have h1b : b₁ ∈ s(a₂, b₂) := hv_of_only s(a₂, b₂) he₂ b₁ (heq ▸ hv_of_adj s(a₁, b₁) he₁ b₁ (Sym2.mem_mk_right ..))
        have hne1 : a₁ ≠ b₁ := by
          have hadj : H₀.Adj a₁ b₁ := by simpa [SimpleGraph.mem_edgeFinset] using hEtri_sub he₁
          exact hadj.ne
        rcases Sym2.mem_iff.mp h1a with rfl | rfl <;> rcases Sym2.mem_iff.mp h1b with h | h
        · exact absurd h hne1.symm
        · subst h; rfl
        · subst h; exact Sym2.eq_swap
        · exact absurd h hne1.symm
  let V_tri := E_tri.image v_of
  have hVtri_sub : V_tri ⊆ Z \ Z₃ := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩; exact hv_of_mem e he
  have hVtri_card : V_tri.card = E_tri.card := Finset.card_image_of_injOn hv_of_inj
  have hEtri_Z_le : E_tri.card + Z₃.card ≤ Z.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card hZ3_sub
    have h2 : V_tri.card ≤ (Z \ Z₃).card := Finset.card_le_card hVtri_sub
    omega
  set k_Z := min (w.a'.length - 1) Z.card
  set k_e := (w.a'.length - 1) - k_Z
  have hex_SR_Ered : ∃ (S_R : Finset (Fin ctx.N)) (E_red : Finset (Sym2 (Fin ctx.N))),
      S_R ⊆ Z ∧ S_R.card = k_Z ∧ Z_K ⊆ S_R ∧ E_red ⊆ E_tri ∧
      (E_red.Nonempty → Z₃ ⊆ S_R ∧ ∀ e ∈ E_red, v_of e ∈ S_R) ∧
      (E_red.card = E_tri.card ∨ 2 * (w.a'.length - 1) ≤ 2 * E_red.card + 2 * Z₃.card + w.b_star) := by
    by_cases hZK3 : (Z_K ∪ Z₃).card ≤ k_Z
    ·
      set E_in := E_tri.filter (fun e => v_of e ∈ Z_K ∪ Z₃)
      set E_out := E_tri \ E_in
      set rem := k_Z - (Z_K ∪ Z₃).card
      set take := min rem E_out.card
      obtain ⟨E_add, hEadd_sub, hEadd_card⟩ := Finset.exists_subset_card_eq (min_le_right rem E_out.card)
      set E_red := E_in ∪ E_add
      have hEred_sub : E_red ⊆ E_tri :=
        Finset.union_subset (Finset.filter_subset ..) (Finset.Subset.trans hEadd_sub Finset.sdiff_subset)
      have hEred_disj : Disjoint E_in E_add := Finset.disjoint_left.mpr (fun e h1 h2 =>
        (Finset.mem_sdiff.mp (hEadd_sub h2)).2 h1)
      have hEred_card : E_red.card = E_in.card + take := by
        rw [Finset.card_union_of_disjoint hEred_disj, hEadd_card]
      set S_base := (Z_K ∪ Z₃) ∪ E_add.image v_of
      have hSbase_sub : S_base ⊆ Z :=
        Finset.union_subset (Finset.union_subset Finset.inter_subset_left hZ3_sub)
          (Finset.Subset.trans (Finset.image_subset_image (Finset.Subset.trans hEadd_sub Finset.sdiff_subset))
            (Finset.Subset.trans hVtri_sub Finset.sdiff_subset))
      have hSbase_card : S_base.card ≤ k_Z := by
        have h1 : S_base.card ≤ (Z_K ∪ Z₃).card + (E_add.image v_of).card := Finset.card_union_le ..
        have h2 : (E_add.image v_of).card ≤ E_add.card := Finset.card_image_le
        have h3 : E_add.card ≤ rem := hEadd_card ▸ min_le_left ..
        dsimp only [rem] at h3; omega
      have hZrem : k_Z - S_base.card ≤ (Z \ S_base).card := by
        have h1 := Finset.card_sdiff_add_card_eq_card hSbase_sub
        dsimp only [k_Z] at hSbase_card ⊢; omega
      obtain ⟨S_fill, hSfill_sub, hSfill_card⟩ := Finset.exists_subset_card_eq hZrem
      set S_R := S_base ∪ S_fill
      have hSR_sub : S_R ⊆ Z := Finset.union_subset hSbase_sub (Finset.Subset.trans hSfill_sub Finset.sdiff_subset)
      have hSR_disj : Disjoint S_base S_fill := Finset.disjoint_left.mpr (fun x h1 h2 =>
        (Finset.mem_sdiff.mp (hSfill_sub h2)).2 h1)
      have hSR_card : S_R.card = k_Z := by
        rw [Finset.card_union_of_disjoint hSR_disj, hSfill_card]; omega
      refine ⟨S_R, E_red, hSR_sub, hSR_card,
        Finset.Subset.trans Finset.subset_union_left (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left),
        hEred_sub, ?_, ?_⟩
      · intro _
        refine ⟨Finset.Subset.trans Finset.subset_union_right
            (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left), fun e he => ?_⟩
        rcases Finset.mem_union.mp he with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mp h1).2)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem v_of h2))
      · by_cases hfit : E_out.card ≤ rem
        · left
          have h1 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun e => v_of e ∈ Z_K ∪ Z₃) E_tri)
          change E_out.card + E_in.card = E_tri.card at h1
          dsimp only [take] at hEred_card; rw [min_eq_right hfit] at hEred_card; omega
        · right
          have h1 : (Z_K ∪ Z₃).card ≤ Z_K.card + Z₃.card := Finset.card_union_le ..
          have h2 : k_Z = w.a'.length - 1 := by
            by_cases hle : w.a'.length - 1 ≤ Z.card
            · dsimp only [k_Z]; exact min_eq_left hle
            · exfalso
              have hdisj_o : Disjoint (Z_K ∪ Z₃) (E_out.image v_of) := Finset.disjoint_left.mpr (fun x h1' h2' => by
                rcases Finset.mem_image.mp h2' with ⟨e, he, rfl⟩
                exact (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp he).1, h1'⟩))
              have hinj_o : Set.InjOn v_of E_out := hv_of_inj.mono Finset.sdiff_subset
              have hsub_o : (Z_K ∪ Z₃) ∪ E_out.image v_of ⊆ Z :=
                Finset.union_subset (Finset.union_subset Finset.inter_subset_left hZ3_sub)
                  (Finset.Subset.trans (Finset.image_subset_image Finset.sdiff_subset)
                    (Finset.Subset.trans hVtri_sub Finset.sdiff_subset))
              have hleZ := Finset.card_le_card hsub_o
              rw [Finset.card_union_of_disjoint hdisj_o, Finset.card_image_of_injOn hinj_o] at hleZ
              have hkZ_eq : k_Z = Z.card := min_eq_right (by omega)
              dsimp only [rem] at hfit; rw [hkZ_eq] at hfit; omega
          dsimp only [take, rem] at hEred_card; rw [min_eq_left (by omega)] at hEred_card; omega
    ·
      have hZK_le_kZ : Z_K.card ≤ k_Z := by
        have h1 : Z_K.card ≤ Z.card := Finset.card_le_card Finset.inter_subset_left
        dsimp only [k_Z]; omega
      have hZout : k_Z - Z_K.card ≤ (Z \ Z_K).card := by
        have h1 := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left : Z_K ⊆ Z)
        change (Z \ Z_K).card + Z_K.card = Z.card at h1
        have h2 : k_Z ≤ Z.card := min_le_right ..
        omega
      obtain ⟨S_out, hSout_sub, hSout_card⟩ := Finset.exists_subset_card_eq hZout
      set S_R := Z_K ∪ S_out
      have hSR_sub : S_R ⊆ Z := Finset.union_subset Finset.inter_subset_left
        (Finset.Subset.trans hSout_sub Finset.sdiff_subset)
      have hSR_disj : Disjoint Z_K S_out := Finset.disjoint_left.mpr (fun x h1 h2 =>
        (Finset.mem_sdiff.mp (hSout_sub h2)).2 h1)
      have hSR_card : S_R.card = k_Z := by
        rw [Finset.card_union_of_disjoint hSR_disj, hSout_card]; omega
      refine ⟨S_R, ∅, hSR_sub, hSR_card, Finset.subset_union_left, Finset.empty_subset _,
        fun h => absurd h Finset.not_nonempty_empty, Or.inr ?_⟩
      have h1 : (Z_K ∪ Z₃).card ≤ Z_K.card + Z₃.card := Finset.card_union_le ..
      have h2 : (Z_K ∪ Z₃).card ≤ Z.card := Finset.card_le_card (Finset.union_subset Finset.inter_subset_left hZ3_sub)
      dsimp only [k_Z] at hZK3; omega
  obtain ⟨S_R, E_red, hSR_sub, hSR_card, hZK_sub_SR, hEred_sub, hEred_prop, hEred_or⟩ := hex_SR_Ered
  have hEred_H0 : E_red ⊆ H₀.edgeFinset := Finset.Subset.trans hEred_sub hEtri_sub
  set k_e' := min k_e (H₀.edgeFinset \ E_red).card
  obtain ⟨R_e, hRe_sub, hRe_card⟩ := Finset.exists_subset_card_eq (min_le_right k_e (H₀.edgeFinset \ E_red).card)
  let R : SimpleGraph (Fin ctx.N) := {
    Adj := fun u v => ctx.G.Adj u v ∧
      ((∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K) ∨ (ctx.H.Adj u v ∧ (u ∈ S_R ∨ v ∈ S_R)) ∨
       s(u, v) ∈ E_red ∨ s(u, v) ∈ R_e)
    symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
      rcases h2 with ⟨K, hK, hu, hv⟩ | ⟨hH, hS⟩ | he | he
      · exact Or.inl ⟨K, hK, hv, hu⟩
      · exact Or.inr (Or.inl ⟨hH.symm, hS.symm⟩)
      · exact Or.inr (Or.inr (Or.inl (by rwa [Sym2.eq_swap])))
      · exact Or.inr (Or.inr (Or.inr (by rwa [Sym2.eq_swap])))⟩⟩
    loopless := ⟨fun _ h => ctx.G.loopless.irrefl _ h.1⟩
  }
  have hR_le : R ≤ ctx.G := fun _ _ h => h.1
  have hnoRed : ¬ Nonempty ((starForestL w.a).Copy R) := by
    rintro ⟨cR⟩
    let J_K := Finset.univ.filter (fun i : Fin w.a.length =>
      ∃ l : Fin w.a[i], R.Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) ∧
        ∃ K ∈ w.Ks₁, cR ⟨i, 0⟩ ∈ K ∧ cR ⟨i, l.succ⟩ ∈ K)
    let J_S := (Finset.univ \ J_K).filter (fun i : Fin w.a.length =>
      ∃ l : Fin (w.a[i] + 1), cR ⟨i, l⟩ ∈ S_R)
    let J_tri := ((Finset.univ \ J_K) \ J_S).filter (fun i : Fin w.a.length =>
      ∃ l : Fin w.a[i], s(cR ⟨i, 0⟩, cR ⟨i, l.succ⟩) ∈ E_red)
    let J_E := Finset.univ.filter (fun i : Fin w.a.length =>
      ∃ l : Fin w.a[i], s(cR ⟨i, 0⟩, cR ⟨i, l.succ⟩) ∈ R_e)
    have hJK_le : J_K.card ≤ w.W₁ := by
      let subR : SimpleGraph (Fin ctx.N) := {
        Adj := fun u v => R.Adj u v ∧ ∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K
        symm := ⟨fun _ _ ⟨h1, K, hK, hu, hv⟩ => ⟨h1.symm, K, hK, hv, hu⟩⟩
        loopless := ⟨fun x h => R.loopless.irrefl x h.1⟩
      }
      have hle := star_absorb_le_half_sum (R_K := subR) cR (fun _ _ h => h.2)
      refine le_trans (Finset.card_le_card (fun i hi => ?_)) hle
      simpa [J_K, subR] using hi
    have hJS_tri_le : (J_S ∪ J_tri).card ≤ S_R.card := by
      by_cases hEred_ne : E_red.Nonempty
      · obtain ⟨hZ3_sub_SR, hv_in_SR⟩ := hEred_prop hEred_ne
        let φ : Fin w.a.length → Fin ctx.N := fun i =>
          if h1 : ∃ l : Fin (w.a[i] + 1), cR ⟨i, l⟩ ∈ Z₃ then cR ⟨i, h1.choose⟩
          else if h2 : i ∈ J_S then cR ⟨i, (Finset.mem_filter.mp h2).2.choose⟩
          else if h3 : i ∈ J_tri then v_of s(cR ⟨i, 0⟩, cR ⟨i, (Finset.mem_filter.mp h3).2.choose.succ⟩)
          else ⟨0, hNpos⟩
        have hφ_mem : ∀ i ∈ J_S ∪ J_tri, φ i ∈ S_R := fun i hi => by
          dsimp only [φ]
          by_cases h1 : ∃ l : Fin (w.a[i] + 1), cR ⟨i, l⟩ ∈ Z₃
          · rw [dif_pos h1]; exact hZ3_sub_SR h1.choose_spec
          · rw [dif_neg h1]
            by_cases h2 : i ∈ J_S
            · rw [dif_pos h2]; exact (Finset.mem_filter.mp h2).2.choose_spec
            · rw [dif_neg h2]
              have h3 : i ∈ J_tri := (Finset.mem_union.mp hi).resolve_left h2
              rw [dif_pos h3]; exact hv_in_SR _ (Finset.mem_filter.mp h3).2.choose_spec
        have hφ_inj : Set.InjOn φ (↑(J_S ∪ J_tri) : Set (Fin w.a.length)) := by
          intro i hi j hj heq
          have hno_cross : ∀ (a b : Fin w.a.length) (ha : a ∈ J_tri) (hb : b ∈ J_S),
              (¬ ∃ l : Fin (w.a[b] + 1), cR ⟨b, l⟩ ∈ Z₃) →
              v_of s(cR ⟨a, 0⟩, cR ⟨a, (Finset.mem_filter.mp ha).2.choose.succ⟩) ≠
              cR ⟨b, (Finset.mem_filter.mp hb).2.choose⟩ := by
            intro a b ha hb hnoZ3 hEq
            set la := (Finset.mem_filter.mp ha).2.choose
            set ea := s(cR ⟨a, 0⟩, cR ⟨a, la.succ⟩)
            have hea_red : ea ∈ E_red := (Finset.mem_filter.mp ha).2.choose_spec
            have hea_tri : ea ∈ E_tri := hEred_sub hea_red
            set lb := (Finset.mem_filter.mp hb).2.choose
            have hne_ab : a ≠ b := fun h => by
              subst h; exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).2 hb
            have hpos_b : 0 < w.a[b] := w.ha.2.1 w.a[b] (List.getElem_mem _)
            have hex_nb : ∃ (l' : Fin (w.a[b] + 1)) (l0 : Fin w.a[b]),
                R.Adj (cR ⟨b, lb⟩) (cR ⟨b, l'⟩) ∧
                ((lb = 0 ∧ l' = l0.succ) ∨ (lb = l0.succ ∧ l' = 0)) := by
              cases lb using Fin.cases with
              | zero =>
                let l0 : Fin w.a[b] := ⟨0, hpos_b⟩
                exact ⟨l0.succ, l0,
                  cR.toHom.map_rel (starForest_adj_center_leaf (s := w.a.length) (n := fun r => w.a[r]) b l0),
                  Or.inl ⟨rfl, rfl⟩⟩
              | succ lb' =>
                exact ⟨0, lb',
                  (cR.toHom.map_rel (starForest_adj_center_leaf (s := w.a.length) (n := fun r => w.a[r]) b lb')).symm,
                  Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨l', l0, hRadj, hpair⟩ := hex_nb
            have hb_notJK : b ∉ J_K := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb).1).2
            have hH_adj : ctx.H.Adj (cR ⟨b, lb⟩) (cR ⟨b, l'⟩) := by
              rcases hRadj.2 with ⟨K, hK, h1, h2⟩ | ⟨hH, _⟩ | he | he
              · exfalso; apply hb_notJK
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, l0, ?_, K, hK, ?_, ?_⟩
                · rcases hpair with ⟨hlb, hl'⟩ | ⟨hlb, hl'⟩
                  · rw [hlb, hl'] at hRadj; exact hRadj
                  · rw [hlb, hl'] at hRadj; exact hRadj.symm
                · rcases hpair with ⟨hlb, hl'⟩ | ⟨hlb, hl'⟩
                  · rw [hlb] at h1; exact h1
                  · rw [hl'] at h2; exact h2
                · rcases hpair with ⟨hlb, hl'⟩ | ⟨hlb, hl'⟩
                  · rw [hl'] at h2; exact h2
                  · rw [hlb] at h1; exact h1
              · exact hH
              · exact (SimpleGraph.mem_edgeFinset.mp (hEred_H0 he)).1
              · exact (SimpleGraph.mem_edgeFinset.mp (Finset.sdiff_subset (hRe_sub he))).1
            have hdel_adj : (deleteVertsEdges ctx.H Z₃).Adj (v_of ea) (cR ⟨b, l'⟩) := by
              rw [hEq]
              refine ⟨hH_adj, ?_, ?_⟩
              · rw [← hEq]; exact (Finset.mem_sdiff.mp (hv_of_mem ea hea_tri)).2
              · intro hmem; exact hnoZ3 ⟨l', hmem⟩
            have hmem_ea : cR ⟨b, l'⟩ ∈ ea := hv_of_only ea hea_tri (cR ⟨b, l'⟩) hdel_adj
            rcases Sym2.mem_iff.mp hmem_ea with h1 | h1
            · exact hne_ab (congrArg Sigma.fst (cR.injective h1)).symm
            · exact hne_ab (congrArg Sigma.fst (cR.injective h1)).symm
          have hi' : i ∈ J_S ∪ J_tri := Finset.mem_coe.mp hi
          have hj' : j ∈ J_S ∪ J_tri := Finset.mem_coe.mp hj
          by_cases h1i : ∃ l : Fin (w.a[i] + 1), cR ⟨i, l⟩ ∈ Z₃
          · by_cases h1j : ∃ l : Fin (w.a[j] + 1), cR ⟨j, l⟩ ∈ Z₃
            · simp only [φ, dif_pos h1i, dif_pos h1j] at heq
              exact congrArg Sigma.fst (cR.injective heq)
            · by_cases h2j : j ∈ J_S
              · simp only [φ, dif_pos h1i, dif_neg h1j, dif_pos h2j] at heq
                exact congrArg Sigma.fst (cR.injective heq)
              · have h3j : j ∈ J_tri := (Finset.mem_union.mp hj').resolve_left h2j
                simp only [φ, dif_pos h1i, dif_neg h1j, dif_neg h2j, dif_pos h3j] at heq
                exfalso
                have hmemZ3 : cR ⟨i, h1i.choose⟩ ∈ Z₃ := h1i.choose_spec
                rw [heq] at hmemZ3
                exact (Finset.mem_sdiff.mp (hv_of_mem _ (hEred_sub (Finset.mem_filter.mp h3j).2.choose_spec))).2 hmemZ3
          · by_cases h1j : ∃ l : Fin (w.a[j] + 1), cR ⟨j, l⟩ ∈ Z₃
            · by_cases h2i : i ∈ J_S
              · simp only [φ, dif_neg h1i, dif_pos h2i, dif_pos h1j] at heq
                exact congrArg Sigma.fst (cR.injective heq)
              · have h3i : i ∈ J_tri := (Finset.mem_union.mp hi').resolve_left h2i
                simp only [φ, dif_neg h1i, dif_neg h2i, dif_pos h3i, dif_pos h1j] at heq
                exfalso
                have hmemZ3 : cR ⟨j, h1j.choose⟩ ∈ Z₃ := h1j.choose_spec
                rw [← heq] at hmemZ3
                exact (Finset.mem_sdiff.mp (hv_of_mem _ (hEred_sub (Finset.mem_filter.mp h3i).2.choose_spec))).2 hmemZ3
            · by_cases h2i : i ∈ J_S
              · by_cases h2j : j ∈ J_S
                · simp only [φ, dif_neg h1i, dif_pos h2i, dif_neg h1j, dif_pos h2j] at heq
                  exact congrArg Sigma.fst (cR.injective heq)
                · have h3j : j ∈ J_tri := (Finset.mem_union.mp hj').resolve_left h2j
                  simp only [φ, dif_neg h1i, dif_pos h2i, dif_neg h1j, dif_neg h2j, dif_pos h3j] at heq
                  exact absurd heq.symm (hno_cross j i h3j h2i h1i)
              · have h3i : i ∈ J_tri := (Finset.mem_union.mp hi').resolve_left h2i
                by_cases h2j : j ∈ J_S
                · simp only [φ, dif_neg h1i, dif_neg h2i, dif_pos h3i, dif_neg h1j, dif_pos h2j] at heq
                  exact absurd heq (hno_cross i j h3i h2j h1j)
                · have h3j : j ∈ J_tri := (Finset.mem_union.mp hj').resolve_left h2j
                  simp only [φ, dif_neg h1i, dif_neg h2i, dif_pos h3i, dif_neg h1j, dif_neg h2j, dif_pos h3j] at heq
                  have he_eq := hv_of_inj
                    (hEred_sub (Finset.mem_filter.mp h3i).2.choose_spec)
                    (hEred_sub (Finset.mem_filter.mp h3j).2.choose_spec) heq
                  rcases Sym2.eq_iff.mp he_eq with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
                    exact congrArg Sigma.fst (cR.injective h1)
        calc (J_S ∪ J_tri).card = ((J_S ∪ J_tri).image φ).card := (Finset.card_image_of_injOn hφ_inj).symm
          _ ≤ S_R.card := Finset.card_le_card (Finset.image_subset_iff.mpr hφ_mem)
      · have hJtri_empty : J_tri = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro i hi; exact hEred_ne ⟨_, (Finset.mem_filter.mp hi).2.choose_spec⟩
        rw [hJtri_empty, Finset.union_empty]
        exact le_trans (Finset.card_le_card (fun i hi =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩))
          (stars_touching_le_card cR S_R)
    have hJE_le : J_E.card ≤ R_e.card := by
      let f_e : Fin w.a.length → Sym2 (Fin ctx.N) := fun i =>
        if h : i ∈ J_E then s(cR ⟨i, 0⟩, cR ⟨i, (Finset.mem_filter.mp h).2.choose.succ⟩) else s(cR ⟨i, 0⟩, cR ⟨i, 0⟩)
      have hinj : Set.InjOn f_e J_E := by
        intro i hi j hj heq
        dsimp only [f_e] at heq
        rw [dif_pos (Finset.mem_coe.mp hi), dif_pos (Finset.mem_coe.mp hj)] at heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact congrArg Sigma.fst (cR.injective h1)
      have hsub : J_E.image f_e ⊆ R_e := by
        intro e he; rcases Finset.mem_image.mp he with ⟨i, hi, rfl⟩
        simp only [f_e, dif_pos hi]; exact (Finset.mem_filter.mp hi).2.choose_spec
      calc J_E.card = (J_E.image f_e).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ R_e.card := Finset.card_le_card hsub
    have hcov : Finset.univ ⊆ J_K ∪ (J_S ∪ J_tri) ∪ J_E := by
      intro i _
      by_cases hiK : i ∈ J_K
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hiK)
      · have hpos : 0 < w.a[i] := w.ha.2.1 w.a[i] (List.getElem_mem _)
        let l0 : Fin w.a[i] := ⟨0, hpos⟩
        have hadj := cR.toHom.map_rel (starForest_adj_center_leaf (s := w.a.length) (n := fun r => w.a[r]) i l0)
        rcases hadj.2 with ⟨K, hK, h0, hl⟩ | ⟨_, hS⟩ | he | he
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l0, hadj, K, hK, h0, hl⟩))
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ ?_))
          rcases hS with h0 | hl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiK⟩, 0, h0⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiK⟩, l0.succ, hl⟩
        · by_cases hiS : i ∈ J_S
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ hiS))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiK⟩, hiS⟩, l0, he⟩)))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l0, he⟩)
    have hc := le_trans (Finset.card_le_card hcov) (le_trans (Finset.card_union_le ..)
      (Nat.add_le_add (Finset.card_union_le ..) le_rfl))
    rw [Finset.card_univ, Fintype.card_fin] at hc
    have hlen : w.a'.length = w.a.length - w.W₁ := by dsimp only [TrappedWitness.a', TrappedWitness.W₁]; exact List.length_drop
    have hke'_le : k_e' ≤ k_e := min_le_left ..
    dsimp only [k_e, k_Z] at hSR_card hRe_card hke'_le; omega
  obtain ⟨cB⟩ := (w.hArr R hR_le).resolve_left hnoRed
  set Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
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
    have hsub : Finset.univ ⊆ J_rem ∪ (J_X ∪ J_K2) := fun i _ => by
      by_cases h : i ∈ J_X ∪ J_K2
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
    have hc := le_trans (Finset.card_le_card hsub) (Finset.card_union_le ..)
    have hcu := Finset.card_union_le J_X J_K2
    rw [Finset.card_univ, Fintype.card_fin] at hc
    dsimp only [TrappedWitness.b', TrappedWitness.W₂] at hJK2 ⊢
    rw [List.length_drop]; omega
  set J_K := J_rem.filter (fun i => cB ⟨i, 0⟩ ∈ w.K_star)
  set J_out := J_rem \ J_K
  set J_outZ := J_out.filter (fun i => ∃ l : Fin (w.b[i] + 1), cB ⟨i, l⟩ ∈ Z \ S_R)
  set J_outE := J_out \ J_outZ
  have hJrem_split : J_K.card + J_outZ.card + J_outE.card = J_rem.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun i => cB ⟨i, 0⟩ ∈ w.K_star) J_rem)
    have h2 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun i => ∃ l : Fin (w.b[i] + 1), cB ⟨i, l⟩ ∈ Z \ S_R) J_out)
    change J_out.card + J_K.card = J_rem.card at h1
    change J_outE.card + J_outZ.card = J_out.card at h2; omega
  set S_e := (H₀.edgeFinset \ E_red) \ R_e
  have hSe_card : S_e.card = (H₀.edgeSet.ncard - E_red.card) - k_e' := by
    have h1 := Finset.card_sdiff_add_card_eq_card hEred_H0
    have h2 := Finset.card_sdiff_add_card_eq_card hRe_sub
    change S_e.card + R_e.card = (H₀.edgeFinset \ E_red).card at h2
    omega
  have hB_out_edge : ∀ i ∈ J_rem, ∀ l : Fin w.b[i], ¬ (cB ⟨i, 0⟩ ∈ w.K_star ∧ cB ⟨i, l.succ⟩ ∈ w.K_star) →
      ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) ∧
      ((cB ⟨i, 0⟩ ∈ Z \ S_R ∨ cB ⟨i, l.succ⟩ ∈ Z \ S_R) ∨ s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩) ∈ S_e) := by
    intro i hi l hnotK
    have hnX : i ∉ J_X := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ h)
    have hnK2 : i ∉ J_K2 := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ h)
    have hadj := cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l)
    have hG : ctx.G.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := hadj.1
    have hnotR : ¬ R.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := hadj.2
    have h0X : cB ⟨i, 0⟩ ∉ ctx.X := fun h => hnX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h⟩)
    have hlX : cB ⟨i, l.succ⟩ ∉ ctx.X := fun h => hnX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, h⟩)
    have hH : ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := by
      refine ⟨(delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr ⟨hG, ?_⟩, h0X, hlX⟩
      intro K hKm hKpair
      rcases hKpair with ⟨h0K, hlK⟩
      by_cases hKe : K = w.K_star
      · subst hKe; exact hnotK ⟨h0K, hlK⟩
      · have hKer : K ∈ ctx.Ks.toFinset.erase w.K_star :=
          Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hKm⟩
        by_cases h1 : K ∈ w.Ks₁
        · exact hnotR ⟨hG, Or.inl ⟨K, h1, h0K, hlK⟩⟩
        · exact hnK2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, Finset.mem_sdiff.mpr ⟨hKer, h1⟩, l, h0K, hlK⟩)
    refine ⟨hH, ?_⟩
    by_cases hZ : cB ⟨i, 0⟩ ∈ Z ∨ cB ⟨i, l.succ⟩ ∈ Z
    · left; rcases hZ with h0Z | hlZ
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨h0Z, fun hS => hnotR ⟨hG, Or.inr (Or.inl ⟨hH, Or.inl hS⟩)⟩⟩)
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨hlZ, fun hS => hnotR ⟨hG, Or.inr (Or.inl ⟨hH, Or.inr hS⟩)⟩⟩)
    · push Not at hZ; right
      have hH0 : H₀.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := ⟨hH, hZ.1, hZ.2⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hH0,
        fun hEr => hnotR ⟨hG, Or.inr (Or.inr (Or.inl hEr))⟩⟩,
        fun hRe => hnotR ⟨hG, Or.inr (Or.inr (Or.inr hRe))⟩⟩
  have hJoutE_sz1 : ∀ i ∈ J_outE, w.b[i] = 1 := fun i hi => by
    rcases Finset.mem_sdiff.mp hi with ⟨hi_out, hnotZ⟩
    rcases Finset.mem_sdiff.mp hi_out with ⟨hi_rem, hnotK⟩
    have h0_notK : cB ⟨i, 0⟩ ∉ w.K_star := fun h => hnotK (Finset.mem_filter.mpr ⟨hi_rem, h⟩)
    have hpos : 1 ≤ w.b[i] := w.hb.2.1 w.b[i] (List.getElem_mem _)
    by_contra hne
    have hge2 : 2 ≤ w.b[i] := by omega
    let l0 : Fin w.b[i] := ⟨0, by omega⟩
    let l1 : Fin w.b[i] := ⟨1, by omega⟩
    have hH0_of : ∀ l : Fin w.b[i], H₀.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := fun l => by
      rcases (hB_out_edge i hi_rem l (fun h => h0_notK h.1)).2 with hZ | hSe
      · exfalso; apply hnotZ
        rcases hZ with h0 | hl
        · exact Finset.mem_filter.mpr ⟨hi_out, 0, h0⟩
        · exact Finset.mem_filter.mpr ⟨hi_out, l.succ, hl⟩
      · exact SimpleGraph.mem_edgeFinset.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hSe).1).1
    have hsub : ({cB ⟨i, l0.succ⟩, cB ⟨i, l1.succ⟩} : Finset (Fin ctx.N)) ⊆ H₀.neighborFinset (cB ⟨i, 0⟩) := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact (SimpleGraph.mem_neighborFinset ..).mpr (hH0_of l0)
      · rw [Finset.mem_singleton.mp hx']; exact (SimpleGraph.mem_neighborFinset ..).mpr (hH0_of l1)
    have hne01 : cB ⟨i, l0.succ⟩ ≠ cB ⟨i, l1.succ⟩ := fun heq => by
      have h1 := eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2
      exact absurd (Fin.ext_iff.mp h1) (by simp [l0, l1])
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hne01, SimpleGraph.card_neighborFinset_eq_degree] at hc
    have := hH₀_deg (cB ⟨i, 0⟩); omega
  have hJoutZ_layer : ∀ h ∈ Finset.Icc 2 ctx.D, (J_outZ.filter (fun i => h ≤ w.b[i])).card ≤ z h := fun h hh => by
    refine hhit_le_z w.b (ctx.G \ R) cB J_outZ (fun i hi l => ?_) (fun i hi => ?_) h hh
    · rcases Finset.mem_filter.mp hi with ⟨hi_out, _⟩
      rcases Finset.mem_sdiff.mp hi_out with ⟨hi_rem, hnotK⟩
      exact (hB_out_edge i hi_rem l (fun h' => hnotK (Finset.mem_filter.mpr ⟨hi_rem, h'.1⟩))).1
    · rcases Finset.mem_filter.mp hi with ⟨_, l, hl⟩
      exact ⟨l, (Finset.mem_sdiff.mp hl).1⟩
  have hJoutZ_le_ZSR : J_outZ.card ≤ Z.card - min (w.a'.length - 1) Z.card := by
    have h1 : J_outZ.card ≤ (Z \ S_R).card :=
      le_trans (Finset.card_le_card (fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩))
        (stars_touching_le_card cB (Z \ S_R))
    have h2 : (Z \ S_R).card + S_R.card = Z.card := Finset.card_sdiff_add_card_eq_card hSR_sub
    dsimp only [k_Z] at hSR_card; omega
  have hlayer_sum : ∑ h ∈ T_sub, (countGe w.b' h - min (z h) (Z.card - min (w.a'.length - 1) Z.card)) ≤
      ∑ i ∈ J_K, (w.b[i] - 1) := by
    have hper_h : ∀ h ∈ T_sub,
        countGe w.b' h - min (z h) (Z.card - min (w.a'.length - 1) Z.card) ≤
          (J_K.filter (fun i => h ≤ w.b[i])).card := fun h hh => by
      have hh2 : 2 ≤ h := (Finset.mem_Icc.mp (hT_sub hh)).1
      have hdrop : countGe w.b' h = countGe w.b h - (w.W₂ + ctx.X.card) :=
        ns_countGe_drop_antitone w.hb.2.2 (w.W₂ + ctx.X.card) h
      have hsub : Finset.univ.filter (fun i : Fin w.b.length => h ≤ w.b[i]) ⊆
          (J_K.filter (fun i => h ≤ w.b[i])) ∪ (J_outZ.filter (fun i => h ≤ w.b[i])) ∪ (J_X ∪ J_K2) := by
        intro i hi; have hge : h ≤ w.b[i] := (Finset.mem_filter.mp hi).2
        by_cases h1 : i ∈ J_X ∪ J_K2
        · exact Finset.mem_union_right _ h1
        · have hi_rem : i ∈ J_rem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩
          by_cases h2 : i ∈ J_K
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h2, hge⟩))
          · have hi_out : i ∈ J_out := Finset.mem_sdiff.mpr ⟨hi_rem, h2⟩
            by_cases h3 : i ∈ J_outZ
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h3, hge⟩))
            · have := hJoutE_sz1 i (Finset.mem_sdiff.mpr ⟨hi_out, h3⟩); omega
      have hc := le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le ..)
        (Nat.add_le_add (Finset.card_union_le ..) (Finset.card_union_le ..)))
      have hzb := hJoutZ_layer h (hT_sub hh)
      have hzb2 : (J_outZ.filter (fun i => h ≤ w.b[i])).card ≤ Z.card - min (w.a'.length - 1) Z.card :=
        le_trans (Finset.card_le_card (Finset.filter_subset ..)) hJoutZ_le_ZSR
      rw [← countGe_eq_card_fin] at hc; omega
    calc ∑ h ∈ T_sub, (countGe w.b' h - min (z h) (Z.card - min (w.a'.length - 1) Z.card))
        ≤ ∑ h ∈ T_sub, (J_K.filter (fun i => h ≤ w.b[i])).card := Finset.sum_le_sum hper_h
      _ ≤ ∑ h ∈ Finset.Icc 2 ctx.D, (J_K.filter (fun i => h ≤ w.b[i])).card := Finset.sum_le_sum_of_subset hT_sub
      _ = ∑ i ∈ J_K, ((Finset.Icc 2 ctx.D).filter (fun h => h ≤ w.b[i])).card := by
          simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      _ ≤ ∑ i ∈ J_K, (w.b[i] - 1) := Finset.sum_le_sum (fun i _ => by
          have hsub : (Finset.Icc 2 ctx.D).filter (fun h => h ≤ w.b[i]) ⊆ Finset.Icc 2 w.b[i] :=
            fun h hh => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1).1,
              (Finset.mem_filter.mp hh).2⟩
          exact le_trans (Finset.card_le_card hsub) (by rw [Nat.card_Icc]; omega))
  let V_K : Fin w.b.length → Finset (Fin ctx.N) := fun i =>
    ((Finset.univ : Finset (Fin (w.b[i] + 1))).image (fun l => cB ⟨i, l⟩)) ∩ w.K_star
  let B_Z : Fin w.b.length → Finset (Fin ctx.N) := fun i =>
    ((Finset.univ : Finset (Fin w.b[i])).filter (fun l => cB ⟨i, l.succ⟩ ∉ w.K_star ∧ cB ⟨i, l.succ⟩ ∈ Z \ S_R)).image
      (fun l => cB ⟨i, l.succ⟩)
  let B_E : Fin w.b.length → Finset (Sym2 (Fin ctx.N)) := fun i =>
    ((Finset.univ : Finset (Fin w.b[i])).filter (fun l => cB ⟨i, l.succ⟩ ∉ w.K_star ∧ cB ⟨i, l.succ⟩ ∉ Z \ S_R)).image
      (fun l => s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩))
  have hper_JK : ∀ i ∈ J_K, w.b[i] + 1 ≤ (V_K i).card + (B_Z i).card + (B_E i).card := fun i hi => by
    have hinj : Function.Injective (fun l : Fin (w.b[i] + 1) => cB ⟨i, l⟩) := fun l1 l2 h =>
      eq_of_heq (Sigma.ext_iff.mp (cB.injective h)).2
    have h0K : cB ⟨i, 0⟩ ∈ w.K_star := (Finset.mem_filter.mp hi).2
    let S2 := (Finset.univ : Finset (Fin w.b[i])).filter (fun l => cB ⟨i, l.succ⟩ ∉ w.K_star ∧ cB ⟨i, l.succ⟩ ∉ Z \ S_R)
    have hsub : (Finset.univ : Finset (Fin (w.b[i] + 1))).image (fun l => cB ⟨i, l⟩) ⊆
        V_K i ∪ B_Z i ∪ S2.image (fun l => cB ⟨i, l.succ⟩) := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨l, _, rfl⟩
      by_cases hxK : cB ⟨i, l⟩ ∈ w.K_star
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩, hxK⟩))
      · cases l using Fin.cases with
        | zero => exact absurd h0K hxK
        | succ l' =>
          by_cases hxZ : cB ⟨i, l'.succ⟩ ∈ Z \ S_R
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨l', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxK, hxZ⟩, rfl⟩))
          · exact Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨l', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxK, hxZ⟩, rfl⟩)
    have hBE_eq : (S2.image (fun l => cB ⟨i, l.succ⟩)).card = (B_E i).card := by
      have hinj1 : Set.InjOn (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩) S2 := fun l1 _ l2 _ h =>
        Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective h)).2)
      have hinj2 : Set.InjOn (fun l : Fin w.b[i] => s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩)) S2 := fun l1 _ l2 _ h => by
        rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective h2)).2)
        · exact absurd (eq_of_heq (Sigma.ext_iff.mp (cB.injective h1)).2) (Fin.succ_ne_zero _).symm
      rw [Finset.card_image_of_injOn hinj1, Finset.card_image_of_injOn hinj2]
    have hc := le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le ..)
      (Nat.add_le_add (Finset.card_union_le ..) le_rfl))
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin, hBE_eq] at hc; exact hc
  let Z_i : Fin w.b.length → Finset (Fin ctx.N) := fun i =>
    ((Finset.univ : Finset (Fin (w.b[i] + 1))).image (fun l => cB ⟨i, l⟩)) ∩ (Z \ S_R)
  have hZi_tot : (∑ i ∈ J_K, (B_Z i).card) + J_outZ.card ≤ (Z \ S_R).card := by
    have h1 : ∑ i ∈ J_K, (B_Z i).card ≤ ∑ i ∈ J_K, (Z_i i).card :=
      Finset.sum_le_sum (fun i _ => Finset.card_le_card (fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨l, hl, rfl⟩
        exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩, (Finset.mem_filter.mp hl).2.2⟩))
    have h2 : J_outZ.card ≤ ∑ i ∈ J_outZ, (Z_i i).card := by
      calc J_outZ.card = ∑ _i ∈ J_outZ, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ i ∈ J_outZ, (Z_i i).card := Finset.sum_le_sum (fun i hi => by
            rcases (Finset.mem_filter.mp hi).2 with ⟨l, hl⟩
            exact Finset.card_pos.mpr ⟨cB ⟨i, l⟩,
              Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩, hl⟩⟩)
    have hdisj : ((J_K ∪ J_outZ : Finset (Fin w.b.length)) : Set (Fin w.b.length)).PairwiseDisjoint Z_i := by
      intro i₁ _ i₂ _ hne; change Disjoint (Z_i i₁) (Z_i i₂)
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp (Finset.mem_inter.mp hx1).1 with ⟨l₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_inter.mp hx2).1 with ⟨l₂, _, heq⟩
      exact hne (congrArg Sigma.fst (cB.injective heq)).symm
    have hdisj_KO : Disjoint J_K J_outZ := Finset.disjoint_left.mpr (fun i h1 h2 =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 h1)
    have h3 : (∑ i ∈ J_K, (Z_i i).card) + (∑ i ∈ J_outZ, (Z_i i).card) = ∑ i ∈ J_K ∪ J_outZ, (Z_i i).card :=
      (Finset.sum_union hdisj_KO).symm
    have h4 : ∑ i ∈ J_K ∪ J_outZ, (Z_i i).card ≤ (Z \ S_R).card := by
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
    omega
  let E_i : Fin w.b.length → Finset (Sym2 (Fin ctx.N)) := fun i =>
    if hi : i ∈ J_K then B_E i
    else if hi2 : i ∈ J_outE then {s(cB ⟨i, 0⟩, cB ⟨i, ⟨1, by have := hJoutE_sz1 i hi2; omega⟩⟩)}
    else ∅
  have hEi_sub : ∀ i ∈ J_K ∪ J_outE, E_i i ⊆ S_e := by
    intro i hi e he
    by_cases hK : i ∈ J_K
    · simp only [E_i, dif_pos hK] at he
      rcases Finset.mem_image.mp he with ⟨l, hl, rfl⟩
      rcases (Finset.mem_filter.mp hl).2 with ⟨hnotK, hnotZ⟩
      have h0K : cB ⟨i, 0⟩ ∈ w.K_star := (Finset.mem_filter.mp hK).2
      have h0_notZSR : cB ⟨i, 0⟩ ∉ Z \ S_R := fun h =>
        (Finset.mem_sdiff.mp h).2 (hZK_sub_SR (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp h).1, h0K⟩))
      rcases (hB_out_edge i (Finset.mem_filter.mp hK).1 l (fun h => hnotK h.2)).2 with hZ | hSe
      · rcases hZ with h0 | hl'
        · exact absurd h0 h0_notZSR
        · exact absurd hl' hnotZ
      · exact hSe
    · have hO : i ∈ J_outE := (Finset.mem_union.mp hi).resolve_left hK
      simp only [E_i, dif_neg hK, dif_pos hO, Finset.mem_singleton] at he
      subst he
      rcases Finset.mem_sdiff.mp hO with ⟨hi_out, hnotZ⟩
      rcases Finset.mem_sdiff.mp hi_out with ⟨hi_rem, hnotK⟩
      have hsz1 := hJoutE_sz1 i hO
      let l0 : Fin w.b[i] := ⟨0, by omega⟩
      have h0_notK : cB ⟨i, 0⟩ ∉ w.K_star := fun h => hnotK (Finset.mem_filter.mpr ⟨hi_rem, h⟩)
      rcases (hB_out_edge i hi_rem l0 (fun h => h0_notK h.1)).2 with hZ | hSe
      · exfalso; apply hnotZ
        rcases hZ with h0 | hl
        · exact Finset.mem_filter.mpr ⟨hi_out, 0, h0⟩
        · exact Finset.mem_filter.mpr ⟨hi_out, l0.succ, hl⟩
      · exact hSe
  have hEi_disj : ((J_K ∪ J_outE : Finset (Fin w.b.length)) : Set (Fin w.b.length)).PairwiseDisjoint E_i := by
    intro i₁ hi₁ i₂ hi₂ hne; change Disjoint (E_i i₁) (E_i i₂)
    rw [Finset.disjoint_left]; intro e he1 he2
    have hmem_star : ∀ i ∈ J_K ∪ J_outE, e ∈ E_i i → ∃ l : Fin w.b[i], e = s(cB ⟨i, 0⟩, cB ⟨i, l.succ⟩) := fun i hi he => by
      by_cases hK : i ∈ J_K
      · simp only [E_i, dif_pos hK] at he
        rcases Finset.mem_image.mp he with ⟨l, _, rfl⟩; exact ⟨l, rfl⟩
      · have hO : i ∈ J_outE := (Finset.mem_union.mp hi).resolve_left hK
        simp only [E_i, dif_neg hK, dif_pos hO, Finset.mem_singleton] at he
        exact ⟨⟨0, by have := hJoutE_sz1 i hO; omega⟩, he⟩
    obtain ⟨l₁, hl₁⟩ := hmem_star i₁ hi₁ he1
    obtain ⟨l₂, hl₂⟩ := hmem_star i₂ hi₂ he2
    rw [hl₁] at hl₂
    rcases Sym2.eq_iff.mp hl₂ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact hne (congrArg Sigma.fst (cB.injective h1))
  have hEi_tot : (∑ i ∈ J_K, (B_E i).card) + J_outE.card ≤ S_e.card := by
    have hdisj_KE : Disjoint J_K J_outE := Finset.disjoint_left.mpr (fun i h1 h2 =>
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).2 h1)
    have h1 : ∑ i ∈ J_K, (E_i i).card = ∑ i ∈ J_K, (B_E i).card :=
      Finset.sum_congr rfl (fun i hi => by simp only [E_i, dif_pos hi])
    have h2 : ∑ i ∈ J_outE, (E_i i).card = J_outE.card := by
      calc ∑ i ∈ J_outE, (E_i i).card = ∑ _i ∈ J_outE, 1 := Finset.sum_congr rfl (fun i hi => by
            have hnotK : i ∉ J_K := Finset.disjoint_right.mp hdisj_KE hi
            simp only [E_i, dif_neg hnotK, dif_pos hi, Finset.card_singleton])
        _ = J_outE.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    have h3 : (∑ i ∈ J_K, (E_i i).card) + ∑ i ∈ J_outE, (E_i i).card = ∑ i ∈ J_K ∪ J_outE, (E_i i).card :=
      (Finset.sum_union hdisj_KE).symm
    have h4 : ∑ i ∈ J_K ∪ J_outE, (E_i i).card ≤ S_e.card := by
      rw [← Finset.card_biUnion hEi_disj]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr hEi_sub)
    omega
  have hVK_disj : (J_K : Set (Fin w.b.length)).PairwiseDisjoint V_K := by
    intro i₁ _ i₂ _ hne; change Disjoint (V_K i₁) (V_K i₂)
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.mp (Finset.mem_inter.mp hx1).1 with ⟨l₁, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_inter.mp hx2).1 with ⟨l₂, _, heq⟩
    exact hne (congrArg Sigma.fst (cB.injective heq)).symm
  have hVK_sum : ∑ i ∈ J_K, (V_K i).card ≤ w.K_star.card := by
    rw [← Finset.card_biUnion hVK_disj]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
  have hJK_tot : 2 * J_K.card + ∑ i ∈ J_K, (w.b[i] - 1) ≤
      w.K_star.card + (∑ i ∈ J_K, (B_Z i).card) + (∑ i ∈ J_K, (B_E i).card) := by
    have hper : ∀ i : Fin w.b.length, w.b[i] + 1 = 2 + (w.b[i] - 1) := fun i => by
      have := w.hb.2.1 w.b[i] (List.getElem_mem _); omega
    have hsum_eq : ∑ i ∈ J_K, (w.b[i] + 1) = 2 * J_K.card + ∑ i ∈ J_K, (w.b[i] - 1) := by
      calc ∑ i ∈ J_K, (w.b[i] + 1) = ∑ i ∈ J_K, (2 + (w.b[i] - 1)) := Finset.sum_congr rfl (fun i _ => hper i)
        _ = (∑ _i ∈ J_K, 2) + ∑ i ∈ J_K, (w.b[i] - 1) := Finset.sum_add_distrib
        _ = 2 * J_K.card + ∑ i ∈ J_K, (w.b[i] - 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hsum_le : ∑ i ∈ J_K, (w.b[i] + 1) ≤
        (∑ i ∈ J_K, (V_K i).card) + (∑ i ∈ J_K, (B_Z i).card) + (∑ i ∈ J_K, (B_E i).card) := by
      calc ∑ i ∈ J_K, (w.b[i] + 1)
          ≤ ∑ i ∈ J_K, ((V_K i).card + (B_Z i).card + (B_E i).card) := Finset.sum_le_sum hper_JK
        _ = (∑ i ∈ J_K, (V_K i).card) + (∑ i ∈ J_K, (B_Z i).card) + (∑ i ∈ J_K, (B_E i).card) := by
            simp only [Finset.sum_add_distrib]
    omega
  have hBE_le1 : ∀ i ∈ J_K, (B_E i).card ≤ 1 := fun i hi => by
    refine Finset.card_le_one.mpr (fun e₁ he₁ e₂ he₂ => ?_)
    rcases Finset.mem_image.mp he₁ with ⟨l₁, hl₁, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨l₂, hl₂, rfl⟩
    have he₁_H0 : s(cB ⟨i, 0⟩, cB ⟨i, l₁.succ⟩) ∈ H₀.edgeFinset :=
      Finset.sdiff_subset (Finset.sdiff_subset (hEi_sub i (Finset.mem_union_left _ hi) (by
        simp only [E_i, dif_pos hi]; exact Finset.mem_image_of_mem _ hl₁)))
    have he₂_H0 : s(cB ⟨i, 0⟩, cB ⟨i, l₂.succ⟩) ∈ H₀.edgeFinset :=
      Finset.sdiff_subset (Finset.sdiff_subset (hEi_sub i (Finset.mem_union_left _ hi) (by
        simp only [E_i, dif_pos hi]; exact Finset.mem_image_of_mem _ hl₂)))
    have hn₁ : cB ⟨i, l₁.succ⟩ ∈ H₀.neighborFinset (cB ⟨i, 0⟩) :=
      (SimpleGraph.mem_neighborFinset ..).mpr (by simpa [SimpleGraph.mem_edgeFinset] using he₁_H0)
    have hn₂ : cB ⟨i, l₂.succ⟩ ∈ H₀.neighborFinset (cB ⟨i, 0⟩) :=
      (SimpleGraph.mem_neighborFinset ..).mpr (by simpa [SimpleGraph.mem_edgeFinset] using he₂_H0)
    have hdeg1 : (H₀.neighborFinset (cB ⟨i, 0⟩)).card ≤ 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hH₀_deg _
    exact congrArg (fun x => s(cB ⟨i, 0⟩, x)) (Finset.card_le_one.mp hdeg1 _ hn₁ _ hn₂)
  have hJK_noE : J_K.card + ∑ i ∈ J_K, (w.b[i] - 1) ≤ w.K_star.card + ∑ i ∈ J_K, (B_Z i).card := by
    have hper2 : ∀ i ∈ J_K, w.b[i] ≤ (V_K i).card + (B_Z i).card := fun i hi => by
      have h1 := hper_JK i hi; have h2 := hBE_le1 i hi; omega
    have hsum1 : ∑ i ∈ J_K, w.b[i] = J_K.card + ∑ i ∈ J_K, (w.b[i] - 1) := by
      calc ∑ i ∈ J_K, w.b[i] = ∑ i ∈ J_K, (1 + (w.b[i] - 1)) := Finset.sum_congr rfl (fun i _ => by
            have := w.hb.2.1 w.b[i] (List.getElem_mem _); omega)
        _ = (∑ _i ∈ J_K, 1) + ∑ i ∈ J_K, (w.b[i] - 1) := Finset.sum_add_distrib
        _ = J_K.card + ∑ i ∈ J_K, (w.b[i] - 1) := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    have hsum2 : ∑ i ∈ J_K, w.b[i] ≤ (∑ i ∈ J_K, (V_K i).card) + ∑ i ∈ J_K, (B_Z i).card := by
      calc ∑ i ∈ J_K, w.b[i] ≤ ∑ i ∈ J_K, ((V_K i).card + (B_Z i).card) := Finset.sum_le_sum hper2
        _ = (∑ i ∈ J_K, (V_K i).card) + ∑ i ∈ J_K, (B_Z i).card := Finset.sum_add_distrib
    rw [← hsum1]; exact le_trans hsum2 (Nat.add_le_add_right hVK_sum _)
  have hy2_le_KZ : countGe w.b' 2 ≤ J_K.card + J_outZ.card := by
    have hdrop : countGe w.b' 2 = countGe w.b 2 - (w.W₂ + ctx.X.card) :=
      ns_countGe_drop_antitone w.hb.2.2 (w.W₂ + ctx.X.card) 2
    have hsub : Finset.univ.filter (fun i : Fin w.b.length => 2 ≤ w.b[i]) ⊆
        (J_K ∪ J_outZ) ∪ (J_X ∪ J_K2) := by
      intro i hi; have hge : 2 ≤ w.b[i] := (Finset.mem_filter.mp hi).2
      by_cases h1 : i ∈ J_X ∪ J_K2
      · exact Finset.mem_union_right _ h1
      · have hi_rem : i ∈ J_rem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩
        by_cases h2 : i ∈ J_K
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ h2)
        · have hi_out : i ∈ J_out := Finset.mem_sdiff.mpr ⟨hi_rem, h2⟩
          by_cases h3 : i ∈ J_outZ
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ h3)
          · have := hJoutE_sz1 i (Finset.mem_sdiff.mpr ⟨hi_out, h3⟩); omega
    have hc := le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le ..)
      (Nat.add_le_add (Finset.card_union_le ..) (Finset.card_union_le ..)))
    rw [← countGe_eq_card_fin] at hc; omega
  have hKcard := w.hK_card
  have hsdiff : (Z \ S_R).card + S_R.card = Z.card := Finset.card_sdiff_add_card_eq_card hSR_sub
  have hEred_Z_le : E_red.card + Z₃.card ≤ Z.card := by
    have := Finset.card_le_card hEred_sub; omega
  dsimp only [k_e', k_e, k_Z] at hSR_card hSe_card
  have hEred_le_H0 : E_red.card ≤ H₀.edgeSet.ncard := by
    rw [← hH₀_card]; exact Finset.card_le_card hEred_H0
  have hdiff_H0 : (H₀.edgeFinset \ E_red).card = H₀.edgeSet.ncard - E_red.card := by
    have := Finset.card_sdiff_add_card_eq_card hEred_H0; omega
  rw [hdiff_H0] at hSe_card
  have hfin_res := blue_tri_fin_arith w.a'.length w.b'.length w.w_star (countGe w.b' 2)
    (∑ h ∈ T_sub, (countGe w.b' h - min (z h) (Z.card - min (w.a'.length - 1) Z.card))) E_red.card
    H₀.edgeSet.ncard Z.card S_R.card (Z \ S_R).card S_e.card J_K.card J_outZ.card J_outE.card
    J_rem.card (∑ i ∈ J_K, (w.b[i] - 1)) (∑ i ∈ J_K, (B_Z i).card) (∑ i ∈ J_K, (B_E i).card)
    hs_pos hw_lt_t hJrem_ge hJrem_split hlayer_sum hZi_tot hEi_tot
    (by rw [← hKcard]; exact hJK_tot) (by rw [← hKcard]; exact hJK_noE) hy2_le_KZ
    hsdiff hEred_le_H0 hSR_card hSe_card
  exact ⟨E_red.card, hEred_or, hEred_Z_le, hfin_res.1, hfin_res.2.1, hfin_res.2.2⟩
lemma fitBdry_x2_le_Z_card {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hb_notfit : w.K_star.card < 2 * w.b'.length + excessSum w.b')
    (Z : Finset (Fin ctx.N)) (hH₀_deg : ∀ v : Fin ctx.N, (deleteVertsEdges ctx.H Z).degree v ≤ 1) :
    countGe w.a' 2 ≤ Z.card := by
  by_contra hlt
  push Not at hlt
  let R : SimpleGraph (Fin ctx.N) := {
    Adj := fun u v => ctx.G.Adj u v ∧ ((∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K) ∨ ctx.H.Adj u v)
    symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨K, hK, hu, hv⟩ => Or.inl ⟨K, hK, hv, hu⟩)
      (fun hH => Or.inr hH.symm)⟩⟩
    loopless := ⟨fun x h => ctx.G.loopless.irrefl x h.1⟩
  }
  have hR_le : R ≤ ctx.G := fun _ _ h => h.1
  have hnoRed : ¬ Nonempty ((starForestL w.a).Copy R) := by
    rintro ⟨cR⟩
    let J_K := Finset.univ.filter (fun i : Fin w.a.length =>
      ∃ l : Fin w.a[i], R.Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) ∧
        ∃ K ∈ w.Ks₁, cR ⟨i, 0⟩ ∈ K ∧ cR ⟨i, l.succ⟩ ∈ K)
    let J_Z := Finset.univ.filter (fun i : Fin w.a.length =>
      ∃ l : Fin (w.a[i] + 1), cR ⟨i, l⟩ ∈ Z)
    have hJK_le : J_K.card ≤ w.W₁ := by
      let subR : SimpleGraph (Fin ctx.N) := {
        Adj := fun u v => R.Adj u v ∧ ∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K
        symm := ⟨fun _ _ ⟨h1, K, hK, hu, hv⟩ => ⟨h1.symm, K, hK, hv, hu⟩⟩
        loopless := ⟨fun x h => R.loopless.irrefl x h.1⟩
      }
      have hle := star_absorb_le_half_sum (R_K := subR) cR (fun _ _ h => h.2)
      refine le_trans (Finset.card_le_card (fun i hi => ?_)) hle
      simpa [J_K, subR] using hi
    have hJZ_le : J_Z.card ≤ Z.card := stars_touching_le_card cR Z
    have hsub : Finset.univ.filter (fun i : Fin w.a.length => 2 ≤ w.a[i]) ⊆ J_K ∪ J_Z := by
      intro i hi
      by_contra hnot
      have hnotK : i ∉ J_K := fun h => hnot (Finset.mem_union_left _ h)
      have hnotZ : i ∉ J_Z := fun h => hnot (Finset.mem_union_right _ h)
      have hge2 : 2 ≤ w.a[i] := (Finset.mem_filter.mp hi).2
      let l0 : Fin w.a[i] := ⟨0, by omega⟩
      let l1 : Fin w.a[i] := ⟨1, by omega⟩
      have hH0_of : ∀ l : Fin w.a[i], (deleteVertsEdges ctx.H Z).Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) := fun l => by
        have hadj := cR.toHom.map_rel (starForest_adj_center_leaf (s := w.a.length) (n := fun r => w.a[r]) i l)
        refine ⟨?_, fun h0 => hnotZ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h0⟩),
          fun hl => hnotZ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, hl⟩)⟩
        rcases hadj.2 with ⟨K, hK, h0, hl⟩ | hH
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hadj, K, hK, h0, hl⟩) hnotK
        · exact hH
      have hsub_n : ({cR ⟨i, l0.succ⟩, cR ⟨i, l1.succ⟩} : Finset (Fin ctx.N)) ⊆
          (deleteVertsEdges ctx.H Z).neighborFinset (cR ⟨i, 0⟩) := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact (SimpleGraph.mem_neighborFinset ..).mpr (hH0_of l0)
        · rw [Finset.mem_singleton.mp hx']; exact (SimpleGraph.mem_neighborFinset ..).mpr (hH0_of l1)
      have hne01 : cR ⟨i, l0.succ⟩ ≠ cR ⟨i, l1.succ⟩ := fun heq => by
        have h1 := eq_of_heq (Sigma.ext_iff.mp (cR.injective heq)).2
        exact absurd (Fin.ext_iff.mp h1) (by simp [l0, l1])
      have hc := Finset.card_le_card hsub_n
      rw [Finset.card_pair hne01, SimpleGraph.card_neighborFinset_eq_degree] at hc
      have := hH₀_deg (cR ⟨i, 0⟩); omega
    have hdrop : countGe w.a' 2 = countGe w.a 2 - w.W₁ := ns_countGe_drop_antitone w.ha.2.2 w.W₁ 2
    have hc := le_trans (Finset.card_le_card hsub) (Finset.card_union_le ..)
    rw [← countGe_eq_card_fin] at hc; omega
  obtain ⟨cB⟩ := (w.hArr R hR_le).resolve_left hnoRed
  set Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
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
  have hrem_in_K : ∀ i ∈ J_rem, ∀ l : Fin (w.b[i] + 1), cB ⟨i, l⟩ ∈ w.K_star := by
    intro i hi l
    have hnotX : i ∉ J_X := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ h)
    have hnotK2 : i ∉ J_K2 := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ h)
    have hpos : 0 < w.b[i] := w.hb.2.1 w.b[i] (List.getElem_mem _)
    have hedge : ∀ l0 : Fin w.b[i], cB ⟨i, 0⟩ ∈ w.K_star ∧ cB ⟨i, l0.succ⟩ ∈ w.K_star := fun l0 => by
      have hadj := cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l0)
      have hG : ctx.G.Adj (cB ⟨i, 0⟩) (cB ⟨i, l0.succ⟩) := hadj.1
      have hnotR : ¬ R.Adj (cB ⟨i, 0⟩) (cB ⟨i, l0.succ⟩) := hadj.2
      have h0X : cB ⟨i, 0⟩ ∉ ctx.X := fun h => hnotX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h⟩)
      have hlX : cB ⟨i, l0.succ⟩ ∉ ctx.X := fun h => hnotX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l0.succ, h⟩)
      have hnotH : ¬ ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l0.succ⟩) := fun hH => hnotR ⟨hG, Or.inr hH⟩
      have hnotDel : ¬ (delIntEdgesList ctx.G ctx.Ks).Adj (cB ⟨i, 0⟩) (cB ⟨i, l0.succ⟩) := fun hD =>
        hnotH ⟨hD, h0X, hlX⟩
      have hexK : ∃ K ∈ ctx.Ks, cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, l0.succ⟩ ∈ K := by
        by_contra hno
        exact hnotDel ((delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr
          ⟨hG, fun K hK hpair => hno ⟨K, hK, hpair.1, hpair.2⟩⟩)
      rcases hexK with ⟨K, hK, h0, hl⟩
      by_cases hEq : K = w.K_star
      · subst hEq; exact ⟨h0, hl⟩
      · exfalso
        by_cases hK1 : K ∈ w.Ks₁
        · exact hnotR ⟨hG, Or.inl ⟨K, hK1, h0, hl⟩⟩
        · exact hnotK2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K,
            Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hEq, List.mem_toFinset.mpr hK⟩, hK1⟩, l0, h0, hl⟩)
    cases l using Fin.cases with
    | zero => exact (hedge ⟨0, hpos⟩).1
    | succ l' => exact (hedge l').2
  let V_i : Fin w.b.length → Finset (Fin ctx.N) := fun i =>
    (Finset.univ : Finset (Fin (w.b[i] + 1))).image (fun l => cB ⟨i, l⟩)
  have hVi_card : ∀ i, (V_i i).card = w.b[i] + 1 := fun i => by
    rw [Finset.card_image_of_injective _ (fun a b h => by
      have := eq_of_heq (Sigma.ext_iff.mp (cB.injective h)).2; exact this), Finset.card_univ, Fintype.card_fin]
  have hVi_disj : (J_rem : Set (Fin w.b.length)).PairwiseDisjoint V_i := by
    intro i₁ _ i₂ _ hne; change Disjoint (V_i i₁) (V_i i₂)
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨l₁, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨l₂, _, heq⟩
    exact hne (congrArg Sigma.fst (cB.injective heq)).symm
  have hsum_le : ∑ i ∈ J_rem, (w.b[i] + 1) ≤ w.K_star.card := by
    calc ∑ i ∈ J_rem, (w.b[i] + 1) = ∑ i ∈ J_rem, (V_i i).card := Finset.sum_congr rfl (fun i _ => (hVi_card i).symm)
      _ = (J_rem.biUnion V_i).card := (Finset.card_biUnion hVi_disj).symm
      _ ≤ w.K_star.card := Finset.card_le_card (Finset.biUnion_subset.mpr (fun i hi x hx => by
            rcases Finset.mem_image.mp hx with ⟨l, _, rfl⟩; exact hrem_in_K i hi l))
  have hrem_ge : 2 * w.b'.length + excessSum w.b' ≤ ∑ i ∈ J_rem, (w.b[i] + 1) := by
    let M : ℕ := w.b.foldr max 2
    have hle_M_mem : ∀ l : List ℕ, ∀ x ∈ l, x ≤ l.foldr max 2 := by
      intro l; induction l with
      | nil => intro _ hx; simp at hx
      | cons a tl ih =>
        intro x hx; simp only [List.foldr_cons]
        rcases List.mem_cons.mp hx with rfl | htl
        · exact le_max_left ..
        · exact le_trans (ih x htl) (le_max_right ..)
    have hJ_card : w.b'.length ≤ J_rem.card := by
      have hsub : Finset.univ ⊆ J_rem ∪ (J_X ∪ J_K2) := fun i _ => by
        by_cases h : i ∈ J_X ∪ J_K2
        · exact Finset.mem_union_right _ h
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
      have hc := le_trans (Finset.card_le_card hsub) (Finset.card_union_le ..)
      have hcu := Finset.card_union_le J_X J_K2
      rw [Finset.card_univ, Fintype.card_fin] at hc
      dsimp only [TrappedWitness.b'] at ⊢; rw [List.length_drop]; omega
    have hper : ∀ i : Fin w.b.length, w.b[i] + 1 = 2 + ∑ h ∈ Finset.Icc 2 M, if h ≤ w.b[i] then 1 else 0 := fun i => by
      have h1 : 1 ≤ w.b[i] := w.hb.2.1 w.b[i] (List.getElem_mem _)
      have h2 : w.b[i] ≤ M := hle_M_mem w.b w.b[i] (List.getElem_mem _)
      have hfilt : (Finset.Icc 2 M).filter (fun h => h ≤ w.b[i]) = Finset.Icc 2 w.b[i] := by
        ext h; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [← Finset.card_filter, hfilt, Nat.card_Icc]; omega
    have hsum_J : ∑ i ∈ J_rem, (w.b[i] + 1) =
        2 * J_rem.card + ∑ h ∈ Finset.Icc 2 M, (J_rem.filter (fun i => h ≤ w.b[i])).card := by
      calc ∑ i ∈ J_rem, (w.b[i] + 1)
          = ∑ i ∈ J_rem, (2 + ∑ h ∈ Finset.Icc 2 M, if h ≤ w.b[i] then 1 else 0) :=
              Finset.sum_congr rfl (fun i _ => hper i)
        _ = (∑ _i ∈ J_rem, 2) + ∑ i ∈ J_rem, ∑ h ∈ Finset.Icc 2 M, if h ≤ w.b[i] then 1 else 0 :=
              Finset.sum_add_distrib
        _ = 2 * J_rem.card + ∑ h ∈ Finset.Icc 2 M, ∑ i ∈ J_rem, if h ≤ w.b[i] then 1 else 0 := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm, Finset.sum_comm]
        _ = 2 * J_rem.card + ∑ h ∈ Finset.Icc 2 M, (J_rem.filter (fun i => h ≤ w.b[i])).card := by
              simp_rw [Finset.card_filter]
    have hex_eq : excessSum w.b' = ∑ h ∈ Finset.Icc 2 M, countGe w.b' h := by
      have hper' : ∀ i : Fin w.b'.length, w.b'[i] - 1 = ∑ h ∈ Finset.Icc 2 M, if h ≤ w.b'[i] then 1 else 0 := fun i => by
        have h1 : 1 ≤ w.b'[i] := w.hb'.2.1 w.b'[i] (List.getElem_mem _)
        have h2 : w.b'[i] ≤ M := hle_M_mem w.b w.b'[i] (List.mem_of_mem_drop (List.getElem_mem _))
        have hfilt : (Finset.Icc 2 M).filter (fun h => h ≤ w.b'[i]) = Finset.Icc 2 w.b'[i] := by
          ext h; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        rw [← Finset.card_filter, hfilt, Nat.card_Icc]; omega
      calc excessSum w.b' = ∑ i : Fin w.b'.length, (w.b'[i] - 1) := rfl
        _ = ∑ i : Fin w.b'.length, ∑ h ∈ Finset.Icc 2 M, if h ≤ w.b'[i] then 1 else 0 :=
              Finset.sum_congr rfl (fun i _ => hper' i)
        _ = ∑ h ∈ Finset.Icc 2 M, ∑ i : Fin w.b'.length, if h ≤ w.b'[i] then 1 else 0 := Finset.sum_comm
        _ = ∑ h ∈ Finset.Icc 2 M, countGe w.b' h := Finset.sum_congr rfl (fun h _ => by
              rw [← Finset.card_filter, ← countGe_eq_card_fin])
    have hlayer : ∀ h ∈ Finset.Icc 2 M, countGe w.b' h ≤ (J_rem.filter (fun i => h ≤ w.b[i])).card := fun h _ => by
      have hdrop : countGe w.b' h = countGe w.b h - (w.W₂ + ctx.X.card) :=
        ns_countGe_drop_antitone w.hb.2.2 (w.W₂ + ctx.X.card) h
      have hsub : Finset.univ.filter (fun i : Fin w.b.length => h ≤ w.b[i]) ⊆
          (J_rem.filter (fun i => h ≤ w.b[i])) ∪ (J_X ∪ J_K2) := fun i hi => by
        by_cases h1 : i ∈ J_X ∪ J_K2
        · exact Finset.mem_union_right _ h1
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩, (Finset.mem_filter.mp hi).2⟩)
      have hc := le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le ..)
        (Nat.add_le_add_left (Finset.card_union_le ..) _))
      rw [← countGe_eq_card_fin] at hc; omega
    rw [hsum_J, hex_eq]
    have hsum_l := Finset.sum_le_sum hlayer
    omega
  omega
end Erdos561
end Mod161
section Mod162
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private lemma s11_no_sub {w_star b_star x2 y2 tau11 : ℕ}
    (hx2_le : x2 ≤ 2 * w_star + 1)
    (hS11 : x2 ≤ tau11 ∨ 3 * y2 ≤ (2 * w_star + 1 - (x2 - 1 - tau11)) + (b_star - (x2 - 1 - tau11))) :
    x2 ≤ tau11 + 1 ∨
    (tau11 + 2 ≤ x2 ∧ 3 * y2 + 2 * x2 ≤ 2 * w_star + b_star + 3 + 2 * tau11) ∨
    (b_star + tau11 + 2 ≤ x2 ∧ 3 * y2 + x2 ≤ 2 * w_star + 2 + tau11) := by
  by_cases h1 : x2 ≤ tau11 + 1
  · exact Or.inl h1
  · rcases hS11 with hle | hy
    · exact Or.inl (by omega)
    · by_cases h2 : x2 ≤ b_star + tau11 + 1
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
private lemma nat_sub_one_le {a b : ℕ} (ha : 1 ≤ a) (h : b < 2 * (a - 1)) : b + 2 < 2 * a := by omega
private lemma nat_two_sub_one {a c : ℕ} (ha : 1 ≤ a) (h : 2 * (a - 1) ≤ c) : 2 * a ≤ c + 2 := by omega
private lemma nat_hf_no_sub {L s t x2 y2 Y4 : ℕ} (hs : 1 ≤ s) (hx2 : 1 ≤ x2)
    (h : L < (s + t - 1) + (s + y2 - 1) + (x2 + y2 - 1) + Y4) :
    L + 3 < (s + t) + (s + y2) + (x2 + y2) + Y4 := by omega
private lemma nat_acc1_case1 {s t y2 z2 S4 ktri w_star e0 : ℕ}
    (hs : 1 ≤ s) (hsZ : s - 1 ≤ z2)
    (h : 2 * (s + t - 1) + (y2 - (z2 - (s - 1))) + S4 + 2 * ktri ≤ 2 * w_star + 1 + 2 * (e0 + z2)) :
    2 * (s + t) + y2 + s + S4 + 2 * ktri ≤ 2 * w_star + 4 + 2 * e0 + 3 * z2 ∧
    2 * (s + t) + S4 + 2 * ktri ≤ 2 * w_star + 3 + 2 * e0 + 2 * z2 := by omega
private lemma nat_acc3_case1 {s t y2 z2 S4 ktri w_star e0 : ℕ}
    (hs : 1 ≤ s) (hsZ : s - 1 ≤ z2)
    (h : s + t - 1 + 2 * (y2 - (z2 - (s - 1))) + S4 + ktri ≤ 2 * w_star + 1 + e0 + z2) :
    s + t + 2 * y2 + 2 * s + S4 + ktri ≤ 2 * w_star + 4 + e0 + 3 * z2 ∧
    s + t + S4 + ktri ≤ 2 * w_star + 2 + e0 + z2 := by omega
private lemma nat_acc3_case2 {s t y2 z2 S4 ktri w_star e0 : ℕ}
    (hs : 1 ≤ s)
    (h : s + t - 1 + 2 * y2 + S4 + ktri ≤ 2 * w_star + 1 + e0 + z2) :
    s + t + 2 * y2 + S4 + ktri ≤ 2 * w_star + 2 + e0 + z2 := by omega
private lemma sub1_Mbad3_empty_arith
    (w_star b_star s t x2 y2 B e0 z2 z3 tau11 Etri ktri : ℕ)
    (hb4 : 4 ≤ b_star) (h3b : 3 * b_star ≤ 2 * w_star) (hB2 : 2 ≤ B)
    (hx2_pos : 1 ≤ x2) (hx2_le_s : x2 ≤ s) (hfit : 2 * s + x2 ≤ 2 * w_star + 1)
    (hb_lt : b_star < 2 * (s - 1))
    (hy2_q2 : 3 * y2 ≤ 2 * w_star + 1 + b_star)
    (hw_x2y2 : w_star + 2 ≤ x2 + y2)
    (hS11 : x2 ≤ tau11 ∨ 3 * y2 ≤ (2 * w_star + 1 - (x2 - 1 - tau11)) + (b_star - (x2 - 1 - tau11)))
    (h2tau : 2 * tau11 ≤ z2 + z3 + Etri)
    (hktri_or : ktri = Etri ∨ 2 * (s - 1) ≤ 2 * ktri + 2 * z3 + b_star)
    (hx2_le_z2 : x2 ≤ z2)
    (hacc1 : 2 * (s + t - 1) + (y2 - (z2 - min (s - 1) z2)) + 2 * ktri ≤ 2 * w_star + 1 + 2 * (e0 + z2))
    (hacc3 : s + t - 1 + 2 * (y2 - (z2 - min (s - 1) z2)) + ktri ≤ 2 * w_star + 1 + e0 + z2)
    (hf : e0 + 2 * z2 + z3 + B + 3 * w_star < (s + t - 1) + (s + y2 - 1) + (x2 + y2 - 1)) :
    False := by
  have hs_pos : 1 ≤ s := le_trans hx2_pos hx2_le_s
  have hs_le_w : s ≤ w_star := by linarith
  have hb_lt' : b_star + 2 < 2 * s := nat_sub_one_le hs_pos hb_lt
  have hktri_or' : ktri = Etri ∨ 2 * s ≤ 2 * ktri + 2 * z3 + b_star + 2 :=
    hktri_or.imp id (nat_two_sub_one hs_pos)
  have hf' : e0 + 2 * z2 + z3 + B + 3 * w_star + 3 < (s + t) + (s + y2) + (x2 + y2) := by
    have := nat_hf_no_sub (Y4 := 0) hs_pos hx2_pos (by simpa using hf); linarith
  have hS11' := s11_no_sub (by linarith) hS11
  clear hS11 hktri_or hb_lt hf
  by_cases hsZ : s - 1 ≤ z2
  · rw [min_eq_left hsZ] at hacc1
    have hacc1' : 2 * (s + t - 1) + (y2 - (z2 - (s - 1))) + 0 + 2 * ktri ≤ 2 * w_star + 1 + 2 * (e0 + z2) := by
      simpa using hacc1
    obtain ⟨h1, h1'⟩ := nat_acc1_case1 hs_pos hsZ hacc1'
    clear hacc1 hacc1' hacc3 hsZ
    rcases hS11' with hle_tau | ⟨_, hy2_1⟩ | ⟨_, hy2_2⟩
    · rcases hktri_or' with rfl | hktri_b <;> linarith
    · rcases hktri_or' with rfl | hktri_b <;> linarith
    · rcases hktri_or' with rfl | hktri_b <;> linarith
  · have hmin : min (s - 1) z2 = z2 := min_eq_right (le_of_not_ge hsZ)
    rw [hmin, Nat.sub_self, Nat.sub_zero] at hacc3
    have hacc3' : s + t - 1 + 2 * y2 + 0 + ktri ≤ 2 * w_star + 1 + e0 + z2 := by simpa using hacc3
    have h3 := nat_acc3_case2 hs_pos hacc3'
    clear hacc1 hacc3 hacc3' hsZ hmin
    linarith
private lemma sub1_Mbad3_ge2_arith
    (w_star b_star s t x2 y2 B e0 z2 z3 ktri S4 Z4 Y4 T4c : ℕ)
    (h3b : 3 * b_star ≤ 2 * w_star) (hB2 : 2 ≤ B)
    (hx2_pos : 1 ≤ x2) (hx2_le_s : x2 ≤ s)
    (hfit : 2 * s + x2 ≤ 2 * w_star + 1)
    (hy2_q2 : 3 * y2 ≤ 2 * w_star + 1 + b_star)
    (hY4_le : Y4 ≤ S4 + Z4)
    (hT4c_ge : 2 * (w_star + 1 - s) ≤ T4c)
    (hx2_le_z2 : x2 ≤ z2)
    (hacc3 : s + t - 1 + 2 * (y2 - (z2 - min (s - 1) z2)) + S4 + ktri ≤ 2 * w_star + 1 + e0 + z2)
    (hf : e0 + 2 * z2 + z3 + Z4 + B + 3 * w_star + T4c < (s + t - 1) + (s + y2 - 1) + (x2 + y2 - 1) + Y4) :
    False := by
  have hs_pos : 1 ≤ s := le_trans hx2_pos hx2_le_s
  have hs_le_w : s ≤ w_star := by linarith
  have hT4c' : 2 * w_star + 2 ≤ T4c + 2 * s := by
    have : w_star + 1 - s + s = w_star + 1 := Nat.sub_add_cancel (by linarith)
    linarith
  have hf' : e0 + 2 * z2 + z3 + Z4 + B + 3 * w_star + 3 + T4c < (s + t) + (s + y2) + (x2 + y2) + Y4 := by
    have := nat_hf_no_sub hs_pos hx2_pos hf; linarith
  clear hT4c_ge hf
  by_cases hsZ : s - 1 ≤ z2
  · rw [min_eq_left hsZ] at hacc3
    obtain ⟨h3a, h3b'⟩ := nat_acc3_case1 hs_pos hsZ hacc3
    clear hacc3 hsZ
    by_cases hz : z2 ≤ s + y2
    · linarith
    · linarith
  · have hmin : min (s - 1) z2 = z2 := min_eq_right (le_of_not_ge hsZ)
    rw [hmin, Nat.sub_self, Nat.sub_zero] at hacc3
    have h3 := nat_acc3_case2 hs_pos hacc3
    clear hacc3 hsZ hmin
    linarith
private lemma sub1_Mbad3_eq1_arith
    (w_star b_star s t x2 y2 B e0 z2 z3 tau11 Etri ktri S4 Z4 Y4 T4c : ℕ)
    (hb4 : 4 ≤ b_star) (h3b : 3 * b_star ≤ 2 * w_star) (hB2 : 2 ≤ B)
    (hx2_pos : 1 ≤ x2) (hx2_le_s : x2 ≤ s) (hfit : 2 * s + x2 ≤ 2 * w_star + 1)
    (hb_lt : b_star < 2 * (s - 1))
    (hy2_q2 : 3 * y2 ≤ 2 * w_star + 1 + b_star)
    (hw_x2y2 : w_star + 2 ≤ x2 + y2)
    (hY4_le : Y4 ≤ S4 + Z4)
    (hY4_q4 : 5 * Y4 ≤ 2 * w_star + 1 + b_star)
    (hT4c_eq : T4c = w_star + 1 - s)
    (hS11 : x2 ≤ tau11 ∨ 3 * y2 ≤ (2 * w_star + 1 - (x2 - 1 - tau11)) + (b_star - (x2 - 1 - tau11)))
    (h2tau : 2 * tau11 ≤ z2 + z3 + Etri)
    (hktri_or : ktri = Etri ∨ 2 * (s - 1) ≤ 2 * ktri + 2 * z3 + b_star)
    (hx2_le_z2 : x2 ≤ z2)
    (hacc1 : 2 * (s + t - 1) + (y2 - (z2 - min (s - 1) z2)) + S4 + 2 * ktri ≤ 2 * w_star + 1 + 2 * (e0 + z2))
    (hacc3 : s + t - 1 + 2 * (y2 - (z2 - min (s - 1) z2)) + S4 + ktri ≤ 2 * w_star + 1 + e0 + z2)
    (hf : e0 + 2 * z2 + z3 + Z4 + B + 3 * w_star + T4c < (s + t - 1) + (s + y2 - 1) + (x2 + y2 - 1) + Y4) :
    False := by
  have hs_pos : 1 ≤ s := le_trans hx2_pos hx2_le_s
  have hs_le_w : s ≤ w_star := by linarith
  have hb_lt' : b_star + 2 < 2 * s := nat_sub_one_le hs_pos hb_lt
  have hT4c' : T4c + s = w_star + 1 := by
    rw [hT4c_eq]; exact Nat.sub_add_cancel (by linarith)
  have hktri_or' : ktri = Etri ∨ 2 * s ≤ 2 * ktri + 2 * z3 + b_star + 2 :=
    hktri_or.imp id (nat_two_sub_one hs_pos)
  have hf' : e0 + 2 * z2 + z3 + Z4 + B + 3 * w_star + 3 + T4c < (s + t) + (s + y2) + (x2 + y2) + Y4 := by
    have := nat_hf_no_sub hs_pos hx2_pos hf; linarith
  have hS11' := s11_no_sub (by linarith) hS11
  clear hS11 hktri_or hb_lt hf hT4c_eq
  by_cases hsZ : s - 1 ≤ z2
  · rw [min_eq_left hsZ] at hacc1 hacc3
    obtain ⟨h1a, h1b⟩ := nat_acc1_case1 hs_pos hsZ hacc1
    obtain ⟨h3a, h3b'⟩ := nat_acc3_case1 hs_pos hsZ hacc3
    clear hacc1 hacc3 hsZ
    rcases hS11' with hle_tau | ⟨_, hy2_1⟩ | ⟨_, hy2_2⟩
    · rcases hktri_or' with rfl | hktri_b <;> linarith
    · rcases hktri_or' with rfl | hktri_b <;> linarith
    · rcases hktri_or' with rfl | hktri_b <;> linarith
  · have hmin : min (s - 1) z2 = z2 := min_eq_right (le_of_not_ge hsZ)
    rw [hmin, Nat.sub_self, Nat.sub_zero] at hacc3
    have h3 := nat_acc3_case2 hs_pos hacc3
    clear hacc1 hacc3 hsZ hmin
    linarith
lemma fitBdry_sub1_Mbad3_close (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hb_notfit : w.K_star.card < 2 * w.b'.length + excessSum w.b')
    (ht_gt : w.w_star + 1 ≤ w.b'.length)
    (hb4 : 4 ≤ w.b_star)
    (hnoRedFB : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∀ w_R : TrappedWitness ctx h, w_R.v ≠ 1)
    (hy_le_q : ∀ V ∈ Finset.Icc 2 ctx.D, countGe w.b' V ≤ gap2Q w.w_star w.b_star V)
    (hf2_ss : layerW ctx.F 2 + w.w_star ≤ ctx.Δ + (w.a'.length + countGe w.b' 2 - 1))
    (hf3_le : layerW ctx.F 3 + w.w_star ≤ ctx.Δ + (countGe w.a' 2 + countGe w.b' 2 - 1))
    (hf3_gt : ctx.Δ + (countGe w.b' 3 - (w.w_star + 1 - w.a'.length)) < layerW ctx.F 3)
    (h4_ss : ∀ h ∈ Finset.Icc 4 ctx.D, ¬ IsZOCovered ctx h →
      layerW ctx.F h + w.w_star ≤ ctx.Δ + (w.a'.length + countGe w.b' h - 1)) :
    ctx.Goal := by
  have hD5 := ctx.hD5
  have hk0 : ctx.k = 0 := htop.hk0
  have hKcard := w.hK_card
  have hB2 : 2 ≤ ctx.Bonus := fitBdry_two_le_Bonus_of_bstar_pos ctx htop w (by omega)
  have h3b : 3 * w.b_star ≤ 2 * w.w_star := by
    have h1 := htop.hbdry3 w.K_star w.hK
    have h2 := (ctx.hcomp w.K_star w.hK).hge
    dsimp only [TrappedWitness.b_star, TrappedWitness.w_star] at h1 ⊢; omega
  have hy2_q2 : 3 * countGe w.b' 2 ≤ 2 * w.w_star + 1 + w.b_star := by
    have h1 := hy_le_q 2 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    have h2 := Nat.mul_div_le (2 * w.w_star + 1 + w.b_star) 3
    dsimp only [gap2Q] at h1; omega
  have hx2_le_Ea : countGe w.a' 2 ≤ excessSum w.a' := by
    have := mul_countGe_le_excessSum w.ha' (by decide : 2 ≤ 2); omega
  have hx2_le_s : countGe w.a' 2 ≤ w.a'.length := by
    rw [← countGe_one_eq_length w.ha']; exact countGe_antitone_nat w.a' (by decide : 1 ≤ 2)
  have hfit : 2 * w.a'.length + countGe w.a' 2 ≤ 2 * w.w_star + 1 := by omega
  have hw_x2y2 : w.w_star + 2 ≤ countGe w.a' 2 + countGe w.b' 2 := by omega
  have hx2_pos : 1 ≤ countGe w.a' 2 := by omega
  by_cases hb_ge : 2 * (w.a'.length - 1) ≤ w.b_star
  · exact fitBdry_t_gt_w_B0_close ctx htop w hfitA hx2_pos hnoRedFB hf2_ss hf3_le h4_ss (by omega)
  · push Not at hb_ge
    by_contra hnotGoal
    change ¬ ((∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard) at hnotGoal
    push Not at hnotGoal
    let T₄ := (Finset.Icc 4 ctx.D).filter (fun h => ¬ IsZOCovered ctx h)
    have hT4_sub : T₄ ⊆ Finset.Icc 4 ctx.D := Finset.filter_subset ..
    obtain ⟨Z, Z₃, z, E_tri, hZ3_sub, hz3_eq, hH₀_deg, hZ_ge2, hz2_eq, he_peel, h2tau,
      hEtri_sub, hEtri_spec, htau_le_z, hhit_le_z⟩ :=
      peel_deg_gt_1_layers_z2_tri (by omega : 3 ≤ ctx.D) ctx.H ctx.hdegH
    have hx2_le_z2 : countGe w.a' 2 ≤ Z.card := fitBdry_x2_le_Z_card w hb_notfit Z hH₀_deg
    have hS11 := fitBdry_tau11_S11_red w hx2_pos (by omega)
    have hT_ins : insert 2 T₄ ⊆ Finset.Icc 2 ctx.D := by
      intro h hh
      rcases Finset.mem_insert.mp hh with rfl | hh4
      · exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      · have := Finset.mem_Icc.mp (hT4_sub hh4); exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
    have h2_not_T4 : 2 ∉ T₄ := fun h => by have := (Finset.mem_Icc.mp (hT4_sub h)).1; omega
    obtain ⟨k_tri, hktri_or, _, hacc1_raw, _, hacc3_raw⟩ :=
      fitBdry_blue_accounting_noBstar_tri w hb_notfit hb_ge Z Z₃ z E_tri hZ3_sub hH₀_deg hZ_ge2
        hEtri_sub hEtri_spec hhit_le_z (insert 2 T₄) hT_ins ht_gt
    rw [Finset.sum_insert h2_not_T4] at hacc1_raw hacc3_raw
    have hmin2 : min (z 2) (Z.card - min (w.a'.length - 1) Z.card) = Z.card - min (w.a'.length - 1) Z.card := by
      rw [hz2_eq]; exact min_eq_right (Nat.sub_le ..)
    rw [hmin2] at hacc1_raw hacc3_raw
    set S4 := ∑ h ∈ T₄, (countGe w.b' h - min (z h) (Z.card - min (w.a'.length - 1) Z.card))
    set Z4 := ∑ h ∈ T₄, z h
    set U4 := ∑ h ∈ Finset.Icc 4 ctx.D \ T₄, z h
    set Y4 := ∑ h ∈ T₄, countGe w.b' h
    set c := w.w_star + 1 - w.a'.length
    have hY4_le : Y4 ≤ S4 + Z4 := by
      calc Y4 = ∑ h ∈ T₄, countGe w.b' h := rfl
        _ ≤ ∑ h ∈ T₄, ((countGe w.b' h - min (z h) (Z.card - min (w.a'.length - 1) Z.card)) + z h) :=
              Finset.sum_le_sum (fun h _ => by have := min_le_left (z h) (Z.card - min (w.a'.length - 1) Z.card); omega)
        _ = S4 + Z4 := Finset.sum_add_distrib
    have hW1 := fitBdry_k0_W1_le w hk0
    have hsum_T4 : (∑ h ∈ T₄, layerW ctx.F h) + T₄.card * c ≤ T₄.card * ctx.Δ + Y4 := by
      have hper : ∀ h ∈ T₄, layerW ctx.F h + c ≤ ctx.Δ + countGe w.b' h := fun h hh => by
        rcases Finset.mem_filter.mp hh with ⟨hhI, hnotZO⟩
        have hss := h4_ss h hhI hnotZO
        dsimp only [c]; omega
      calc (∑ h ∈ T₄, layerW ctx.F h) + T₄.card * c
          = ∑ h ∈ T₄, (layerW ctx.F h + c) := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ h ∈ T₄, (ctx.Δ + countGe w.b' h) := Finset.sum_le_sum hper
        _ = T₄.card * ctx.Δ + Y4 := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    have hsum_U4 : ∑ h ∈ Finset.Icc 4 ctx.D \ T₄, layerW ctx.F h ≤
        (Finset.Icc 4 ctx.D \ T₄).card * ctx.Δ + U4 := by
      have hper : ∀ h ∈ Finset.Icc 4 ctx.D \ T₄, layerW ctx.F h ≤ ctx.Δ + z h := fun h hh => by
        rcases Finset.mem_sdiff.mp hh with ⟨hhI, hnotT⟩
        have hZO : IsZOCovered ctx h := by
          by_contra hnotZO; exact hnotT (Finset.mem_filter.mpr ⟨hhI, hnotZO⟩)
        rcases hZO with ⟨α, β, hsum, hzo, hle⟩
        have hh2 : h ∈ Finset.Icc 2 ctx.D :=
          Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hhI).1; omega, (Finset.mem_Icc.mp hhI).2⟩
        exact le_trans hle (Nat.add_le_add_left (htau_le_z h hh2 α β hsum hzo) _)
      calc ∑ h ∈ Finset.Icc 4 ctx.D \ T₄, layerW ctx.F h
          ≤ ∑ h ∈ Finset.Icc 4 ctx.D \ T₄, (ctx.Δ + z h) := Finset.sum_le_sum hper
        _ = (Finset.Icc 4 ctx.D \ T₄).card * ctx.Δ + U4 := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    have hsplit_4 : ∑ h ∈ Finset.Icc 4 ctx.D, layerW ctx.F h =
        (∑ h ∈ T₄, layerW ctx.F h) + ∑ h ∈ Finset.Icc 4 ctx.D \ T₄, layerW ctx.F h := by
      have := Finset.sum_sdiff (f := fun h => layerW ctx.F h) hT4_sub; omega
    have hcard_4 : T₄.card + (Finset.Icc 4 ctx.D \ T₄).card = ctx.D - 3 := by
      have := Finset.card_sdiff_add_card_eq_card hT4_sub; rw [Nat.card_Icc] at this; omega
    have hsplit_1 : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
        layerW ctx.F 1 + layerW ctx.F 2 + layerW ctx.F 3 + ∑ h ∈ Finset.Icc 4 ctx.D, layerW ctx.F h := by
      have h1 : Finset.Icc 1 ctx.D = insert 1 (insert 2 (insert 3 (Finset.Icc 4 ctx.D))) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      omega
    have hD_mul : ctx.Δ + ctx.Δ + ctx.Δ + T₄.card * ctx.Δ + (Finset.Icc 4 ctx.D \ T₄).card * ctx.Δ =
        ctx.D * ctx.Δ := by
      have : 3 + T₄.card + (Finset.Icc 4 ctx.D \ T₄).card = ctx.D := by omega
      calc ctx.Δ + ctx.Δ + ctx.Δ + T₄.card * ctx.Δ + (Finset.Icc 4 ctx.D \ T₄).card * ctx.Δ
          = (3 + T₄.card + (Finset.Icc 4 ctx.D \ T₄).card) * ctx.Δ := by ring
        _ = ctx.D * ctx.Δ := by rw [this]
    have hpeel_split : (deleteVertsEdges ctx.H Z).edgeSet.ncard + 2 * Z.card + z 3 + Z4 + U4 =
        ctx.H.edgeSet.ncard := by
      have h1 : Finset.Icc 2 ctx.D = insert 2 (insert 3 (Finset.Icc 4 ctx.D)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h2 : ∑ h ∈ Finset.Icc 2 ctx.D, z h = z 2 + z 3 + ∑ h ∈ Finset.Icc 4 ctx.D, z h := by
        rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; omega
      have h3 : ∑ h ∈ Finset.Icc 4 ctx.D, z h = Z4 + U4 := by
        have := Finset.sum_sdiff (f := z) hT4_sub; omega
      omega
    have hBonus : ctx.need + ctx.Bonus = ctx.E_const := by
      have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
    have he : ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := ctx.he_tot
    have hf_ineq : (deleteVertsEdges ctx.H Z).edgeSet.ncard + 2 * Z.card + z 3 + Z4 + ctx.Bonus +
        3 * w.w_star + T₄.card * c <
        (w.a'.length + w.b'.length - 1) + (w.a'.length + countGe w.b' 2 - 1) +
        (countGe w.a' 2 + countGe w.b' 2 - 1) + Y4 := by
      have hs_pos : 1 ≤ w.a'.length := isValidSeq_length_pos w.ha'
      have hf1 : layerW ctx.F 1 + w.w_star ≤ ctx.Δ + (w.a'.length + w.b'.length - 1) := by omega
      linarith
    have hacc1_eq : 2 * (w.a'.length + w.b'.length - 1) +
        (countGe w.b' 2 - (Z.card - min (w.a'.length - 1) Z.card)) + S4 + 2 * k_tri ≤
        2 * w.w_star + 1 + 2 * ((deleteVertsEdges ctx.H Z).edgeSet.ncard + Z.card) := by linarith
    have hacc3_eq : w.a'.length + w.b'.length - 1 +
        2 * (countGe w.b' 2 - (Z.card - min (w.a'.length - 1) Z.card)) + S4 + k_tri ≤
        2 * w.w_star + 1 + (deleteVertsEdges ctx.H Z).edgeSet.ncard + Z.card := by linarith
    rw [hz3_eq] at hktri_or
    rcases Nat.eq_zero_or_pos T₄.card with hT0 | hTpos
    · have hT4_emp : T₄ = ∅ := Finset.card_eq_zero.mp hT0
      have hS4_0 : S4 = 0 := by simp [S4, hT4_emp]
      have hZ4_0 : Z4 = 0 := by simp [Z4, hT4_emp]
      have hY4_0 : Y4 = 0 := by simp [Y4, hT4_emp]
      simp only [hS4_0, hZ4_0, hY4_0, hT0, zero_mul, add_zero] at hf_ineq hacc1_eq hacc3_eq
      exact sub1_Mbad3_empty_arith w.w_star w.b_star w.a'.length w.b'.length
        (countGe w.a' 2) (countGe w.b' 2) ctx.Bonus (deleteVertsEdges ctx.H Z).edgeSet.ncard
        Z.card (z 3) (tauAB ctx.H 1 1) E_tri.card k_tri
        hb4 h3b hB2 hx2_pos hx2_le_s hfit hb_ge hy2_q2 hw_x2y2 hS11 h2tau hktri_or hx2_le_z2
        hacc1_eq hacc3_eq hf_ineq
    · by_cases hT1 : T₄.card = 1
      · obtain ⟨h_only, hT4_s⟩ := Finset.card_eq_one.mp hT1
        have hh_only4 : 4 ≤ h_only := (Finset.mem_Icc.mp (hT4_sub (hT4_s ▸ Finset.mem_singleton_self h_only))).1
        have hY4_q4 : 5 * Y4 ≤ 2 * w.w_star + 1 + w.b_star := by
          have hYeq : Y4 = countGe w.b' h_only := by simp [Y4, hT4_s]
          have hant : countGe w.b' h_only ≤ countGe w.b' 4 := countGe_antitone_nat w.b' hh_only4
          have hq4 := hy_le_q 4 (Finset.mem_Icc.mpr ⟨by decide, by omega⟩)
          have hmul := Nat.mul_div_le (2 * w.w_star + 1 + w.b_star) 5
          dsimp only [gap2Q] at hq4; omega
        exact sub1_Mbad3_eq1_arith w.w_star w.b_star w.a'.length w.b'.length
          (countGe w.a' 2) (countGe w.b' 2) ctx.Bonus (deleteVertsEdges ctx.H Z).edgeSet.ncard
          Z.card (z 3) (tauAB ctx.H 1 1) E_tri.card k_tri S4 Z4 Y4 (T₄.card * c)
          hb4 h3b hB2 hx2_pos hx2_le_s hfit hb_ge hy2_q2 hw_x2y2 hY4_le hY4_q4
          (by rw [hT1, one_mul]) hS11 h2tau hktri_or hx2_le_z2 hacc1_eq hacc3_eq hf_ineq
      · have hT2 : 2 ≤ T₄.card := by omega
        have hT4c_ge : 2 * (w.w_star + 1 - w.a'.length) ≤ T₄.card * c := Nat.mul_le_mul_right c hT2
        exact sub1_Mbad3_ge2_arith w.w_star w.b_star w.a'.length w.b'.length
          (countGe w.a' 2) (countGe w.b' 2) ctx.Bonus (deleteVertsEdges ctx.H Z).edgeSet.ncard
          Z.card (z 3) k_tri S4 Z4 Y4 (T₄.card * c)
          h3b hB2 hx2_pos hx2_le_s hfit hy2_q2 hY4_le hT4c_ge hx2_le_z2 hacc3_eq hf_ineq
end Erdos561
end Mod162
section Mod163
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private lemma s11_no_sub_f {w_star b_star x2 y2 tau11 : ℕ}
    (hx2_le : x2 ≤ 2 * w_star + 1)
    (hS11 : x2 ≤ tau11 ∨ 3 * y2 ≤ (2 * w_star + 1 - (x2 - 1 - tau11)) + (b_star - (x2 - 1 - tau11))) :
    x2 ≤ tau11 + 1 ∨
    (tau11 + 2 ≤ x2 ∧ 3 * y2 + 2 * x2 ≤ 2 * w_star + b_star + 3 + 2 * tau11) ∨
    (b_star + tau11 + 2 ≤ x2 ∧ 3 * y2 + x2 ≤ 2 * w_star + 2 + tau11) := by
  by_cases h1 : x2 ≤ tau11 + 1
  · exact Or.inl h1
  · rcases hS11 with hle | hy
    · exact Or.inl (by omega)
    · by_cases h2 : x2 ≤ b_star + tau11 + 1
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
private lemma nat_sub1_ge {a b : ℕ} (ha : 1 ≤ a) (h : b < 2 * (a - 1)) : b + 2 < 2 * a := by omega
private lemma nat_two_sub1_le {a c : ℕ} (ha : 1 ≤ a) (h : 2 * (a - 1) ≤ c) : 2 * a ≤ c + 2 := by omega
private lemma nat_sub1_le_add {s z2 : ℕ} (h : s - 1 ≤ z2) : s ≤ z2 + 1 := by omega
private lemma nat_sub1_acc1 {s t y2 z2 S4 ktri w_star e0 : ℕ}
    (hs : 1 ≤ s) (hsZ : s - 1 ≤ z2)
    (h : 2 * (s + t - 1) + (y2 - (z2 - (s - 1))) + S4 + 2 * ktri ≤ 2 * w_star + 1 + 2 * (e0 + z2)) :
    2 * (s + t) + y2 + s + S4 + 2 * ktri ≤ 2 * w_star + 4 + 2 * e0 + 3 * z2 ∧
    2 * (s + t) + S4 + 2 * ktri ≤ 2 * w_star + 3 + 2 * e0 + 2 * z2 := by omega
private lemma nat_sub1_acc3 {s t y2 z2 S4 ktri w_star e0 : ℕ}
    (hs : 1 ≤ s) (hsZ : s - 1 ≤ z2)
    (h : s + t - 1 + 2 * (y2 - (z2 - (s - 1))) + S4 + ktri ≤ 2 * w_star + 1 + e0 + z2) :
    s + t + 2 * y2 + 2 * s + S4 + ktri ≤ 2 * w_star + 4 + e0 + 3 * z2 ∧
    s + t + S4 + ktri ≤ 2 * w_star + 2 + e0 + z2 := by omega
private lemma nat_sub1_acc3_lt {s t y2 z2 S4 ktri w_star e0 : ℕ}
    (hs : 1 ≤ s)
    (h : s + t - 1 + 2 * y2 + S4 + ktri ≤ 2 * w_star + 1 + e0 + z2) :
    s + t + 2 * y2 + S4 + ktri ≤ 2 * w_star + 2 + e0 + z2 := by omega
private lemma nat_sub_add_le {a b c d : ℕ} (h : a + (b - c) ≤ d) : a + b ≤ d + c := by omega
private lemma nat_acc1_y3 {s t y2 y3 z2 z3 S4 ktri w_star e0 : ℕ}
    (hs : 1 ≤ s) (hsZ : s - 1 ≤ z2)
    (h : 2 * (s + t - 1) + (y2 - (z2 - (s - 1))) + (y3 - z3) + S4 + 2 * ktri ≤ 2 * w_star + 1 + 2 * (e0 + z2)) :
    2 * (s + t) + y2 + s + y3 + S4 + 2 * ktri ≤ 2 * w_star + 4 + 2 * e0 + 3 * z2 + z3 ∧
    2 * (s + t) + y3 + S4 + 2 * ktri ≤ 2 * w_star + 3 + 2 * e0 + 2 * z2 + z3 := by
  have h' : 2 * (s + t - 1) + (y2 - (z2 - (s - 1))) + ((y3 - z3) + S4) + 2 * ktri ≤
      2 * w_star + 1 + 2 * (e0 + z2) := by linarith only [h]
  obtain ⟨ha, hb⟩ := nat_sub1_acc1 hs hsZ h'
  have ha' : (2 * (s + t) + y2 + s + S4 + 2 * ktri) + (y3 - z3) ≤ 2 * w_star + 4 + 2 * e0 + 3 * z2 := by
    linarith only [ha]
  have hb' : (2 * (s + t) + S4 + 2 * ktri) + (y3 - z3) ≤ 2 * w_star + 3 + 2 * e0 + 2 * z2 := by
    linarith only [hb]
  have ha'' := nat_sub_add_le ha'
  have hb'' := nat_sub_add_le hb'
  exact ⟨by linarith only [ha''], by linarith only [hb'']⟩
private lemma nat_acc3_y3 {s t y2 y3 z2 z3 S4 ktri w_star e0 : ℕ}
    (hs : 1 ≤ s) (hsZ : s - 1 ≤ z2)
    (h : s + t - 1 + 2 * (y2 - (z2 - (s - 1))) + (y3 - z3) + S4 + ktri ≤ 2 * w_star + 1 + e0 + z2) :
    s + t + 2 * y2 + 2 * s + y3 + S4 + ktri ≤ 2 * w_star + 4 + e0 + 3 * z2 + z3 ∧
    s + t + y3 + S4 + ktri ≤ 2 * w_star + 2 + e0 + z2 + z3 := by
  have h' : s + t - 1 + 2 * (y2 - (z2 - (s - 1))) + ((y3 - z3) + S4) + ktri ≤
      2 * w_star + 1 + e0 + z2 := by linarith only [h]
  obtain ⟨ha, hb⟩ := nat_sub1_acc3 hs hsZ h'
  have ha' : (s + t + 2 * y2 + 2 * s + S4 + ktri) + (y3 - z3) ≤ 2 * w_star + 4 + e0 + 3 * z2 := by
    linarith only [ha]
  have hb' : (s + t + S4 + ktri) + (y3 - z3) ≤ 2 * w_star + 2 + e0 + z2 := by
    linarith only [hb]
  have ha'' := nat_sub_add_le ha'
  have hb'' := nat_sub_add_le hb'
  exact ⟨by linarith only [ha''], by linarith only [hb'']⟩
lemma sub1_M2_ge2_arith
    (w_star b_star s t x2 x3 y2 B e0 z2 z3 tau11 Etri ktri S4 Z4 Y4 T4c : ℕ)
    (h3b : 3 * b_star ≤ 2 * w_star) (hB2 : 2 ≤ B)
    (hx2_le_s : x2 ≤ s) (hx3_le_x2 : x3 ≤ x2) (hs_Ea : s + x2 + x3 ≤ w_star)
    (hb_lt : b_star < 2 * (s - 1))
    (hy2_q2 : 3 * y2 ≤ 2 * w_star + 1 + b_star)
    (hx3_y2 : w_star + 2 ≤ x3 + y2)
    (hY4_le : Y4 ≤ S4 + Z4)
    (hT4 : (Y4 = 0 ∧ S4 = 0 ∧ Z4 = 0) ∨
      (5 * Y4 ≤ 2 * w_star + 1 + b_star ∧ T4c + s = w_star + 1) ∨
      2 * w_star + 2 ≤ T4c + 2 * s)
    (hS11 : x2 ≤ tau11 ∨ 3 * y2 ≤ (2 * w_star + 1 - (x2 - 1 - tau11)) + (b_star - (x2 - 1 - tau11)))
    (h2tau : 2 * tau11 ≤ z2 + z3 + Etri)
    (hktri_or : ktri = Etri ∨ 2 * (s - 1) ≤ 2 * ktri + 2 * z3 + b_star)
    (hx2_le_z2 : x2 ≤ z2)
    (hacc1 : 2 * (s + t - 1) + (y2 - (z2 - min (s - 1) z2)) + S4 + 2 * ktri ≤ 2 * w_star + 1 + 2 * (e0 + z2))
    (hacc3 : s + t - 1 + 2 * (y2 - (z2 - min (s - 1) z2)) + S4 + ktri ≤ 2 * w_star + 1 + e0 + z2)
    (hf : e0 + 2 * z2 + z3 + Z4 + B + 3 * w_star + 3 + T4c < (s + t - 1) + 3 * y2 + Y4) :
    False := by
  have hs_pos : 1 ≤ s := by linarith only [hx3_y2, hy2_q2, h3b, hx3_le_x2, hx2_le_s]
  have hb_lt' : b_star + 2 < 2 * s := nat_sub1_ge hs_pos hb_lt
  have hktri_or' : ktri = Etri ∨ 2 * s ≤ 2 * ktri + 2 * z3 + b_star + 2 :=
    hktri_or.imp id (nat_two_sub1_le hs_pos)
  have hf' : e0 + 2 * z2 + z3 + Z4 + B + 3 * w_star + 4 + T4c < (s + t) + 3 * y2 + Y4 := by
    have : s + t - 1 + 1 = s + t := Nat.sub_add_cancel (by linarith only [hs_pos])
    linarith only [hf, this]
  have hS11' := s11_no_sub_f (by linarith only [hs_Ea]) hS11
  by_cases hsZ : s - 1 ≤ z2
  · rw [min_eq_left hsZ] at hacc1 hacc3
    obtain ⟨h1a, h1b⟩ := nat_sub1_acc1 hs_pos hsZ hacc1
    obtain ⟨h3a, h3b'⟩ := nat_sub1_acc3 hs_pos hsZ hacc3
    have hz_ge : s ≤ z2 + 1 := nat_sub1_le_add hsZ
    rcases hT4 with ⟨rfl, rfl, rfl⟩ | ⟨hY4_q4, hTc1⟩ | hTc2
    · rcases hS11' with hle_tau | ⟨_, hy2_1⟩ | ⟨_, hy2_2⟩
      · rcases hktri_or' with rfl | hktri_b
        · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hs_Ea, hb_lt', hy2_q2, hx3_y2,
            hle_tau, h2tau, hx2_le_z2, h1a, h1b, h3a, h3b', hz_ge, hf']
        · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hs_Ea, hb_lt', hy2_q2, hx3_y2,
            hle_tau, h2tau, hktri_b, hx2_le_z2, h1a, h1b, h3a, h3b', hz_ge, hf']
      · rcases hktri_or' with rfl | hktri_b
        · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hs_Ea, hb_lt', hy2_q2, hx3_y2,
            hy2_1, h2tau, hx2_le_z2, h1a, h1b, h3a, h3b', hz_ge, hf']
        · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hs_Ea, hb_lt', hy2_q2, hx3_y2,
            hy2_1, h2tau, hktri_b, hx2_le_z2, h1a, h1b, h3a, h3b', hz_ge, hf']
      · rcases hktri_or' with rfl | hktri_b
        · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hs_Ea, hb_lt', hy2_q2, hx3_y2,
            hy2_2, h2tau, hx2_le_z2, h1a, h1b, h3a, h3b', hz_ge, hf']
        · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hs_Ea, hb_lt', hy2_q2, hx3_y2,
            hy2_2, h2tau, hktri_b, hx2_le_z2, h1a, h1b, h3a, h3b', hz_ge, hf']
    · rcases hS11' with hle_tau | ⟨_, hy2_1⟩ | ⟨_, hy2_2⟩
      · rcases hktri_or' with rfl | hktri_b
        · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hs_Ea, hb_lt', hy2_q2, hx3_y2, hY4_le, hY4_q4, hTc1,
            hle_tau, h2tau, hx2_le_z2, h1a, h1b, h3a, h3b', hz_ge, hf']
        · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hs_Ea, hb_lt', hy2_q2, hx3_y2, hY4_le, hY4_q4, hTc1,
            hle_tau, h2tau, hktri_b, hx2_le_z2, h1a, h1b, h3a, h3b', hz_ge, hf']
      · rcases hktri_or' with rfl | hktri_b
        · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hs_Ea, hb_lt', hy2_q2, hx3_y2, hY4_le, hY4_q4, hTc1,
            hy2_1, h2tau, hx2_le_z2, h1a, h1b, h3a, h3b', hz_ge, hf']
        · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hs_Ea, hb_lt', hy2_q2, hx3_y2, hY4_le, hY4_q4, hTc1,
            hy2_1, h2tau, hktri_b, hx2_le_z2, h1a, h1b, h3a, h3b', hz_ge, hf']
      · rcases hktri_or' with rfl | hktri_b
        · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hs_Ea, hb_lt', hy2_q2, hx3_y2, hY4_le, hY4_q4, hTc1,
            hy2_2, h2tau, hx2_le_z2, h1a, h1b, h3a, h3b', hz_ge, hf']
        · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hs_Ea, hb_lt', hy2_q2, hx3_y2, hY4_le, hY4_q4, hTc1,
            hy2_2, h2tau, hktri_b, hx2_le_z2, h1a, h1b, h3a, h3b', hz_ge, hf']
    · linarith only [h3b, hB2, hx3_le_x2, hs_Ea, hy2_q2, hx3_y2, hY4_le, hTc2, h3a, h3b', hz_ge, hf']
  · have hmin : min (s - 1) z2 = z2 := min_eq_right (le_of_not_ge hsZ)
    rw [hmin, Nat.sub_self, Nat.sub_zero] at hacc3
    have h3 := nat_sub1_acc3_lt hs_pos hacc3
    linarith only [h3b, hB2, hx3_le_x2, hs_Ea, hy2_q2, hx3_y2, hY4_le, hx2_le_z2, h3, hf']
private lemma nat_Z_unif_split {t w_star x2 y3 z3 S4 z2 b_star : ℕ}
    (ht_gt : w_star + 1 ≤ t) (hx2_pos : 1 ≤ x2)
    (hZ_unif : 2 * (t - w_star + x2 - 1) + (y3 - z3) + S4 ≤ 2 * z2 + 1 + (b_star - 2 * (x2 - 1))) :
    (2 * t + 2 * x2 + y3 + S4 ≤ 2 * w_star + 3 + 2 * z2 + z3) ∨
    (2 * x2 ≤ b_star + 2 ∧ 2 * t + 4 * x2 + y3 + S4 ≤ 2 * w_star + 5 + b_star + 2 * z2 + z3) := by
  by_cases hbx : 2 * (x2 - 1) ≤ b_star
  · right; exact ⟨by omega, by omega⟩
  · left; omega
lemma sub1_ZO2_m1_arith
    (w_star b_star s t x2 y2 y3 B e0 z2 z3 tau11 Etri ktri S4 Z4 Y4 T4c f2 f_mid : ℕ)
    (h3b : 3 * b_star ≤ 2 * w_star) (hB2 : 2 ≤ B)
    (hx2_pos : 1 ≤ x2) (hx2_le_s : x2 ≤ s) (hsEa : s + x2 ≤ w_star)
    (ht_gt : w_star + 1 ≤ t) (hb_lt : b_star < 2 * (s - 1))
    (hy2_q2 : 3 * y2 ≤ 2 * w_star + 1 + b_star)
    (hy3_q3 : 4 * y3 ≤ 2 * w_star + 1 + b_star)
    (hw_sy3 : w_star + 2 ≤ s + y3)
    (hY4_le : Y4 ≤ S4 + Z4)
    (hT4 : (Y4 = 0 ∧ S4 = 0 ∧ Z4 = 0) ∨
      (5 * Y4 ≤ 2 * w_star + 1 + b_star ∧ T4c + s = w_star + 1) ∨
      2 * w_star + 2 ≤ T4c + 2 * s)
    (hS11 : x2 ≤ tau11 ∨ 3 * y2 ≤ (2 * w_star + 1 - (x2 - 1 - tau11)) + (b_star - (x2 - 1 - tau11)))
    (h2tau : 2 * tau11 ≤ z2 + z3 + Etri)
    (hktri_or : ktri = Etri ∨ 2 * (s - 1) ≤ 2 * ktri + 2 * z3 + b_star)
    (hf2_z : f2 ≤ z2) (hf2_21 : f2 + w_star + 1 ≤ t + x2)
    (hfm1 : f_mid + w_star + 1 ≤ x2 + y2)
    (hZ_unif : 2 * (t - w_star + x2 - 1) + (y3 - z3) + S4 ≤ 2 * z2 + 1 + (b_star - 2 * (x2 - 1)))
    (hacc1 : 2 * (s + t - 1) + (y2 - (z2 - min (s - 1) z2)) + (y3 - z3) + S4 + 2 * ktri ≤
      2 * w_star + 1 + 2 * (e0 + z2))
    (hacc3 : s + t - 1 + 2 * (y2 - (z2 - min (s - 1) z2)) + (y3 - z3) + S4 + ktri ≤
      2 * w_star + 1 + e0 + z2)
    (hfe' : z2 + z3 + Z4 + B + T4c < f2 + f_mid + Y4)
    (hfs' : e0 + 2 * z2 + z3 + Z4 + B + w_star + 1 + T4c < s + t + f2 + f_mid + Y4) :
    False := by
  have hs_pos : 1 ≤ s := le_trans hx2_pos hx2_le_s
  have hb_lt' : b_star + 2 < 2 * s := nat_sub1_ge hs_pos hb_lt
  have hktri_or' : ktri = Etri ∨ 2 * s ≤ 2 * ktri + 2 * z3 + b_star + 2 :=
    hktri_or.imp id (nat_two_sub1_le hs_pos)
  have hS11' := s11_no_sub_f (by linarith only [hsEa]) hS11
  have hZu := nat_Z_unif_split ht_gt hx2_pos hZ_unif
  by_cases hsZ : s - 1 ≤ z2
  · rw [min_eq_left hsZ] at hacc1 hacc3
    obtain ⟨h1a, h1b⟩ := nat_acc1_y3 hs_pos hsZ hacc1
    obtain ⟨h3a, h3b'⟩ := nat_acc3_y3 hs_pos hsZ hacc3
    have hz_ge : s ≤ z2 + 1 := nat_sub1_le_add hsZ
    rcases hZu with hZu1 | ⟨h2x_b, hZu2⟩
    · rcases hT4 with ⟨rfl, rfl, rfl⟩ | ⟨hY4_q4, hTc1⟩ | hTc2
      · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_sy3,
          hf2_z, hf2_21, hfm1, hZu1, h1a, h1b, h3a, h3b', hfe', hfs']
      · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_sy3,
          hY4_le, hY4_q4, hTc1, hf2_z, hf2_21, hfm1, hZu1, h1a, h1b, h3a, h3b', hfe', hfs']
      · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_sy3,
          hY4_le, hTc2, hf2_z, hf2_21, hfm1, hZu1, h1a, h1b, h3a, h3b', hfe', hfs']
    · rcases hT4 with ⟨rfl, rfl, rfl⟩ | ⟨hY4_q4, hTc1⟩ | hTc2
      · rcases hS11' with hle_tau | ⟨_, hy2_1⟩ | ⟨hbx_gt, _⟩
        · rcases hktri_or' with rfl | hktri_b
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hb_lt', hy2_q2, hy3_q3, hw_sy3,
              hle_tau, h2tau, hf2_z, hf2_21, hfm1, hZu2, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hb_lt', hy2_q2, hy3_q3, hw_sy3,
              hle_tau, h2tau, hktri_b, hf2_z, hf2_21, hfm1, hZu2, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
        · rcases hktri_or' with rfl | hktri_b
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hb_lt', hy2_q2, hy3_q3, hw_sy3,
              hy2_1, h2tau, hf2_z, hf2_21, hfm1, hZu2, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hb_lt', hy2_q2, hy3_q3, hw_sy3,
              hy2_1, h2tau, hktri_b, hf2_z, hf2_21, hfm1, hZu2, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
        · linarith only [h2x_b, hbx_gt]
      · rcases hS11' with hle_tau | ⟨_, hy2_1⟩ | ⟨hbx_gt, _⟩
        · rcases hktri_or' with rfl | hktri_b
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hb_lt', hy2_q2, hy3_q3, hw_sy3,
              hY4_le, hY4_q4, hTc1, hle_tau, h2tau, hf2_z, hf2_21, hfm1, hZu2, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hb_lt', hy2_q2, hy3_q3, hw_sy3,
              hY4_le, hY4_q4, hTc1, hle_tau, h2tau, hktri_b, hf2_z, hf2_21, hfm1, hZu2, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
        · rcases hktri_or' with rfl | hktri_b
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hb_lt', hy2_q2, hy3_q3, hw_sy3,
              hY4_le, hY4_q4, hTc1, hy2_1, h2tau, hf2_z, hf2_21, hfm1, hZu2, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hb_lt', hy2_q2, hy3_q3, hw_sy3,
              hY4_le, hY4_q4, hTc1, hy2_1, h2tau, hktri_b, hf2_z, hf2_21, hfm1, hZu2, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
        · linarith only [h2x_b, hbx_gt]
      · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_sy3,
          hY4_le, hTc2, hf2_z, hf2_21, hfm1, hZu2, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
  · have hmin : min (s - 1) z2 = z2 := min_eq_right (le_of_not_ge hsZ)
    rw [hmin, Nat.sub_self, Nat.sub_zero] at hacc3
    have h3' : s + t - 1 + 2 * y2 + ((y3 - z3) + S4) + ktri ≤ 2 * w_star + 1 + e0 + z2 := by
      linarith only [hacc3]
    have h3 := nat_sub1_acc3_lt hs_pos h3'
    have h3a' : (s + t + 2 * y2 + S4 + ktri) + (y3 - z3) ≤ 2 * w_star + 2 + e0 + z2 := by linarith only [h3]
    have h3y := nat_sub_add_le h3a'
    linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_sy3,
      hY4_le, hf2_z, hf2_21, hfm1, h3y, hfe', hfs']
lemma sub1_ZO2_m2_arith
    (w_star b_star s t x2 x3 y2 y3 B e0 z2 z3 tau11 Etri ktri S4 Z4 Y4 T4c f2 f_mid : ℕ)
    (h3b : 3 * b_star ≤ 2 * w_star) (hB2 : 2 ≤ B)
    (hx2_pos : 1 ≤ x2) (hx2_le_s : x2 ≤ s) (hx3_le_x2 : x3 ≤ x2) (hsEa : s + x2 + x3 ≤ w_star)
    (ht_gt : w_star + 1 ≤ t) (hb_lt : b_star < 2 * (s - 1))
    (hy2_q2 : 3 * y2 ≤ 2 * w_star + 1 + b_star)
    (hy3_q3 : 4 * y3 ≤ 2 * w_star + 1 + b_star)
    (hw_sy3 : w_star + 2 ≤ s + y3) (hw_x3y2 : w_star + 2 ≤ x3 + y2)
    (hY4_le : Y4 ≤ S4 + Z4)
    (hT4 : (Y4 = 0 ∧ S4 = 0 ∧ Z4 = 0) ∨
      (5 * Y4 ≤ 2 * w_star + 1 + b_star ∧ T4c + s = w_star + 1) ∨
      2 * w_star + 2 ≤ T4c + 2 * s)
    (hS11 : x2 ≤ tau11 ∨ 3 * y2 ≤ (2 * w_star + 1 - (x2 - 1 - tau11)) + (b_star - (x2 - 1 - tau11)))
    (h2tau : 2 * tau11 ≤ z2 + z3 + Etri)
    (hktri_or : ktri = Etri ∨ 2 * (s - 1) ≤ 2 * ktri + 2 * z3 + b_star)
    (hf2_z : f2 ≤ z2) (hf2_21 : f2 + w_star + 1 ≤ t + x2)
    (hfm2 : f_mid + s + w_star + 2 ≤ 2 * y2)
    (hZ_unif : 2 * (t - w_star + x2 - 1) + (y3 - z3) + S4 ≤ 2 * z2 + 1 + (b_star - 2 * (x2 - 1)))
    (hacc1 : 2 * (s + t - 1) + (y2 - (z2 - min (s - 1) z2)) + (y3 - z3) + S4 + 2 * ktri ≤
      2 * w_star + 1 + 2 * (e0 + z2))
    (hacc3 : s + t - 1 + 2 * (y2 - (z2 - min (s - 1) z2)) + (y3 - z3) + S4 + ktri ≤
      2 * w_star + 1 + e0 + z2)
    (hfe' : z2 + z3 + Z4 + B + T4c < f2 + f_mid + Y4)
    (hfs' : e0 + 2 * z2 + z3 + Z4 + B + w_star + 1 + T4c < s + t + f2 + f_mid + Y4) :
    False := by
  have hs_pos : 1 ≤ s := le_trans hx2_pos hx2_le_s
  have hb_lt' : b_star + 2 < 2 * s := nat_sub1_ge hs_pos hb_lt
  have hktri_or' : ktri = Etri ∨ 2 * s ≤ 2 * ktri + 2 * z3 + b_star + 2 :=
    hktri_or.imp id (nat_two_sub1_le hs_pos)
  have hS11' := s11_no_sub_f (by linarith only [hsEa]) hS11
  have hZu := nat_Z_unif_split ht_gt hx2_pos hZ_unif
  by_cases hsZ : s - 1 ≤ z2
  · rw [min_eq_left hsZ] at hacc1 hacc3
    obtain ⟨h1a, h1b⟩ := nat_acc1_y3 hs_pos hsZ hacc1
    obtain ⟨h3a, h3b'⟩ := nat_acc3_y3 hs_pos hsZ hacc3
    have hz_ge : s ≤ z2 + 1 := nat_sub1_le_add hsZ
    rcases hZu with hZu1 | ⟨h2x_b, hZu2⟩
    · rcases hT4 with ⟨rfl, rfl, rfl⟩ | ⟨hY4_q4, hTc1⟩ | hTc2
      · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hy2_q2, hy3_q3, hw_sy3, hw_x3y2,
          hf2_z, hf2_21, hfm2, hZu1, h1a, h1b, h3a, h3b', hfe', hfs']
      · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hy2_q2, hy3_q3, hw_sy3, hw_x3y2,
          hY4_le, hY4_q4, hTc1, hf2_z, hf2_21, hfm2, hZu1, h1a, h1b, h3a, h3b', hfe', hfs']
      · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hy2_q2, hy3_q3, hw_sy3, hw_x3y2,
          hY4_le, hTc2, hf2_z, hf2_21, hfm2, hZu1, h1a, h1b, h3a, h3b', hfe', hfs']
    · rcases hT4 with ⟨rfl, rfl, rfl⟩ | ⟨hY4_q4, hTc1⟩ | hTc2
      · rcases hS11' with hle_tau | ⟨_, hy2_1⟩ | ⟨hbx_gt, _⟩
        · rcases hktri_or' with rfl | hktri_b
          · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hb_lt', hy2_q2, hy3_q3, hw_sy3, hw_x3y2,
              h2x_b, hle_tau, h2tau, hf2_z, hf2_21, hfm2, hZu2, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
          · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hb_lt', hy2_q2, hy3_q3, hw_sy3, hw_x3y2,
              h2x_b, hle_tau, h2tau, hktri_b, hf2_z, hf2_21, hfm2, hZu2, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
        · rcases hktri_or' with rfl | hktri_b
          · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hb_lt', hy2_q2, hy3_q3, hw_sy3, hw_x3y2,
              h2x_b, hy2_1, h2tau, hf2_z, hf2_21, hfm2, hZu2, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
          · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hb_lt', hy2_q2, hy3_q3, hw_sy3, hw_x3y2,
              h2x_b, hy2_1, h2tau, hktri_b, hf2_z, hf2_21, hfm2, hZu2, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
        · linarith only [h2x_b, hbx_gt]
      · rcases hS11' with hle_tau | ⟨_, hy2_1⟩ | ⟨hbx_gt, _⟩
        · rcases hktri_or' with rfl | hktri_b
          · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hb_lt', hy2_q2, hy3_q3, hw_sy3, hw_x3y2,
              h2x_b, hY4_le, hY4_q4, hTc1, hle_tau, h2tau, hf2_z, hf2_21, hfm2, hZu2, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
          · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hb_lt', hy2_q2, hy3_q3, hw_sy3, hw_x3y2,
              h2x_b, hY4_le, hY4_q4, hTc1, hle_tau, h2tau, hktri_b, hf2_z, hf2_21, hfm2, hZu2, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
        · rcases hktri_or' with rfl | hktri_b
          · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hb_lt', hy2_q2, hy3_q3, hw_sy3, hw_x3y2,
              h2x_b, hY4_le, hY4_q4, hTc1, hy2_1, h2tau, hf2_z, hf2_21, hfm2, hZu2, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
          · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hb_lt', hy2_q2, hy3_q3, hw_sy3, hw_x3y2,
              h2x_b, hY4_le, hY4_q4, hTc1, hy2_1, h2tau, hktri_b, hf2_z, hf2_21, hfm2, hZu2, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
        · linarith only [h2x_b, hbx_gt]
      · rcases hS11' with hle_tau | ⟨_, hy2_1⟩ | ⟨hbx_gt, _⟩
        · rcases hktri_or' with rfl | hktri_b
          · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hb_lt', hy2_q2, hy3_q3, hw_sy3, hw_x3y2,
              h2x_b, hY4_le, hTc2, hle_tau, h2tau, hf2_z, hf2_21, hfm2, hZu2, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
          · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hb_lt', hy2_q2, hy3_q3, hw_sy3, hw_x3y2,
              h2x_b, hY4_le, hTc2, hle_tau, h2tau, hktri_b, hf2_z, hf2_21, hfm2, hZu2, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
        · rcases hktri_or' with rfl | hktri_b
          · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hb_lt', hy2_q2, hy3_q3, hw_sy3, hw_x3y2,
              h2x_b, hY4_le, hTc2, hy2_1, h2tau, hf2_z, hf2_21, hfm2, hZu2, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
          · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hb_lt', hy2_q2, hy3_q3, hw_sy3, hw_x3y2,
              h2x_b, hY4_le, hTc2, hy2_1, h2tau, hktri_b, hf2_z, hf2_21, hfm2, hZu2, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
        · linarith only [h2x_b, hbx_gt]
  · have hmin : min (s - 1) z2 = z2 := min_eq_right (le_of_not_ge hsZ)
    rw [hmin, Nat.sub_self, Nat.sub_zero] at hacc3
    have h3' : s + t - 1 + 2 * y2 + ((y3 - z3) + S4) + ktri ≤ 2 * w_star + 1 + e0 + z2 := by
      linarith only [hacc3]
    have h3 := nat_sub1_acc3_lt hs_pos h3'
    have h3a' : (s + t + 2 * y2 + S4 + ktri) + (y3 - z3) ≤ 2 * w_star + 2 + e0 + z2 := by linarith only [h3]
    have h3y := nat_sub_add_le h3a'
    linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hy2_q2, hy3_q3, hw_sy3, hw_x3y2,
      hY4_le, hf2_z, hf2_21, hfm2, h3y, hfe', hfs']
end Erdos561
end Mod163
