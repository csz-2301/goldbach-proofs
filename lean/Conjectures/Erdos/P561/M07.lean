import Mathlib.Data.Finset.Sort
import Conjectures.Erdos.P561.M04
import Conjectures.Erdos.P561.M05
import Conjectures.Erdos.P561.M06
/- Adapted from github.com/rleshner/erdos-561 (1abd4cd12c3782d22916dbf41f4dfaf26c8f4cbc), MIT License, Copyright (c) 2026 Robert Leshner. -/
section Mod26
namespace Erdos561
open SimpleGraph Finset
section IteratedLovasz
open Classical
def countGe (a : List ℕ) (u : ℕ) : ℕ :=
  (a.filter (fun x => decide (u ≤ x))).length
lemma sort_filter_univ_map_eq_filter {a : List ℕ} (P : ℕ → Bool) :
    ((Finset.univ.filter (fun i : Fin a.length => P a[i] = true)).sort (· ≤ ·)).map (fun i => a[i]) =
      a.filter P := by
  have indices : (Finset.univ.filter (fun i : Fin a.length => P a[i] = true)).sort (· ≤ ·) =
      (List.finRange a.length).filter (fun i => P a[i]) := by
    apply List.Perm.eq_of_pairwise' (Finset.pairwise_sort ..)
      ((List.pairwise_le_finRange _).filter _)
    apply (List.perm_ext_iff_of_nodup (Finset.sort_nodup ..) ((List.nodup_finRange _).filter _)).mpr
    intro i
    simp
  have values : (List.finRange a.length).map (fun i => a[i]) = a := by
    apply List.ext_getElem <;> simp
  rw [indices]
  simpa only [Function.comp_def, values] using
    (List.filter_map (p := P) (f := fun i : Fin a.length => a[i]) (l := List.finRange a.length)).symm
lemma countGe_eq_card_fin (a : List ℕ) (u : ℕ) :
    countGe a u = (Finset.univ.filter (fun i : Fin a.length => u ≤ a[i])).card := by
  simpa [countGe] using congrArg List.length
    (sort_filter_univ_map_eq_filter (a := a) (fun x => decide (u ≤ x))).symm
lemma countGe_one_eq_length {a : List ℕ} (ha : IsValidSeq a) : countGe a 1 = a.length := by
  unfold countGe
  rw [List.filter_eq_self.mpr fun x hx => decide_eq_true (ha.2.1 x hx)]
lemma getElem_ge_iff_lt_countGe {a : List ℕ} (ha : a.Pairwise (· ≥ ·)) {i : ℕ} (hi : i < a.length) (u : ℕ) :
    u ≤ a[i]'hi ↔ i < countGe a u := by
  rw [countGe_eq_card_fin]
  let k : Fin a.length := ⟨i, hi⟩
  let indices := Finset.univ.filter (fun j : Fin a.length => u ≤ a[j])
  change u ≤ a.get k ↔ i < indices.card
  constructor
  · intro hui
    have sub : Iic k ⊆ indices := fun j hj => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hui.trans (ha.sortedGE.antitone_get (Finset.mem_Iic.mp hj))⟩
    simpa [Fin.card_Iic, k, Nat.succ_le_iff] using Finset.card_le_card sub
  · contrapose!
    intro hui
    have sub : indices ⊆ Iio k := fun j hj => Finset.mem_Iio.mpr <| lt_of_not_ge fun hkj =>
      hui.not_ge (((Finset.mem_filter.mp hj).2).trans (ha.sortedGE.antitone_get hkj))
    simpa [Fin.card_Iio, k] using Finset.card_le_card sub
lemma getElem_le_of_countGe_le {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hc : ∀ x, 1 ≤ x → countGe a x ≤ countGe b x) {i : ℕ} (hi : i < a.length) (hj : i < b.length) :
    a[i] ≤ b[i] :=
  (getElem_ge_iff_lt_countGe hb.2.2 hj a[i]).mpr
    (((getElem_ge_iff_lt_countGe ha.2.2 hi a[i]).mp le_rfl).trans_le
      (hc a[i] (isValidSeq_pos ha ⟨i, hi⟩)))
noncomputable def tauAB {N : ℕ} (G : SimpleGraph (Fin N)) (α β : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ U : Finset (Fin N), U.card = k ∧ HasABColoring (deleteVertsEdges G U) α β}
lemma hasABColoring_deleteVertsEdges_univ {N : ℕ} (G : SimpleGraph (Fin N)) (α β : ℕ) :
    HasABColoring (deleteVertsEdges G Finset.univ) α β := by
  refine ⟨⊥, bot_le, fun v => by simp, fun v => ?_⟩
  have h0 : (deleteVertsEdges G Finset.univ \ ⊥).degree v = 0 := by
    rw [← (deleteVertsEdges G Finset.univ \ ⊥).card_neighborFinset_eq_degree, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
    intro w hw; rw [mem_neighborFinset, sdiff_adj] at hw; exact hw.1.2.1 (Finset.mem_univ v)
  omega
lemma tauAB_le_of_coloring {N : ℕ} {G : SimpleGraph (Fin N)} {α β : ℕ} {U : Finset (Fin N)}
    (hcol : HasABColoring (deleteVertsEdges G U) α β) :
    tauAB G α β ≤ U.card :=
  Nat.sInf_le ⟨U, rfl, hcol⟩
lemma exists_min_tauAB {N : ℕ} (G : SimpleGraph (Fin N)) (α β : ℕ) :
    ∃ U : Finset (Fin N), HasABColoring (deleteVertsEdges G U) α β ∧ U.card = tauAB G α β := by
  have hne : {k : ℕ | ∃ U : Finset (Fin N), U.card = k ∧ HasABColoring (deleteVertsEdges G U) α β}.Nonempty :=
    ⟨N, Finset.univ, by simp, hasABColoring_deleteVertsEdges_univ G α β⟩
  obtain ⟨U, hUcard, hUcol⟩ := Nat.sInf_mem hne
  exact ⟨U, hUcol, hUcard⟩
lemma tauAB_mono {N : ℕ} {G₁ G₂ : SimpleGraph (Fin N)} (hle : G₁ ≤ G₂) (α β : ℕ) :
    tauAB G₁ α β ≤ tauAB G₂ α β := by
  obtain ⟨U, hUcol, hUcard⟩ := exists_min_tauAB G₂ α β
  rw [← hUcard]
  have hsub : deleteVertsEdges G₁ U ≤ deleteVertsEdges G₂ U := fun _ _ h => ⟨hle h.1, h.2.1, h.2.2⟩
  exact tauAB_le_of_coloring (hasABColoring_mono hsub hUcol)
lemma tauAB_comm {N : ℕ} (G : SimpleGraph (Fin N)) (α β : ℕ) :
    tauAB G α β = tauAB G β α := by
  unfold tauAB; congr 1; ext k
  exact ⟨fun ⟨U, hc, h⟩ => ⟨U, hc, (hasABColoring_comm _ α β).mp h⟩,
         fun ⟨U, hc, h⟩ => ⟨U, hc, (hasABColoring_comm _ α β).mpr h⟩⟩
lemma ge_stars_le_cover_card {N : ℕ} (F₀ F : SimpleGraph (Fin N)) [DecidableRel F₀.Adj]
    (U : Finset (Fin N)) (a : List ℕ) (d : ℕ)
    (hF₀_deg : ∀ v : Fin N, F₀.degree v ≤ d - 1) (hd : 1 ≤ d)
    (hF_sub : ∀ x y : Fin N, F.Adj x y → F₀.Adj x y ∨ x ∈ U ∨ y ∈ U)
    (hcont : (starForestL a).IsContained F) :
    countGe a d ≤ U.card := by
  classical
  rw [countGe_eq_card_fin]
  obtain ⟨c⟩ := hcont
  let Big := Finset.univ.filter (fun i : Fin a.length => d ≤ a[i])
  have hex_u : ∀ i : {i : Fin a.length // i ∈ Big}, ∃ k : Fin (a[i.1] + 1), c ⟨i.1, k⟩ ∈ U := by
    rintro ⟨i, hi⟩
    have hdi : d ≤ a[i] := (Finset.mem_filter.mp hi).2
    by_contra hno; push Not at hno
    have hsub : (Finset.univ : Finset (Fin a[i])).image (fun l => c ⟨i, l.succ⟩) ⊆ F₀.neighborFinset (c ⟨i, 0⟩) := by
      intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
      rw [mem_neighborFinset]
      have hadjF : F.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
        c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
      rcases hF_sub _ _ hadjF with h0 | hu0 | hul
      · exact h0
      · exact absurd hu0 (hno 0)
      · exact absurd hul (hno l.succ)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective] at hcard
    · simp only [Finset.card_univ, Fintype.card_fin, F₀.card_neighborFinset_eq_degree] at hcard
      have := hF₀_deg (c ⟨i, 0⟩); omega
    · intro l₁ l₂ h; exact Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
  choose f hfU using hex_u
  let g : {i : Fin a.length // i ∈ Big} → Fin N := fun i => c ⟨i.1, f i⟩
  have hg_inj : Function.Injective g := fun i₁ i₂ h => Subtype.ext (congrArg Sigma.fst (c.injective h))
  calc Big.card = Fintype.card {i : Fin a.length // i ∈ Big} := (Fintype.card_coe _).symm
    _ = (Finset.univ.image g).card := by rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ]
    _ ≤ U.card := Finset.card_le_card (fun u hu => by rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact hfU i)
theorem tauAB_ge_of_arrows {N : ℕ} {G : SimpleGraph (Fin N)} {a b : List ℕ}
    (hArr : Arrows G (starForestL a) (starForestL b))
    {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hAu : 1 ≤ countGe a u) (hBv : 1 ≤ countGe b v) :
    countGe a u + countGe b v - 1 ≤ tauAB G (u - 1) (v - 1) := by
  classical
  obtain ⟨U, ⟨R₀, hR₀le, hR₀deg, hB₀deg⟩, hUcard⟩ := exists_min_tauAB G (u - 1) (v - 1)
  rw [← hUcard]
  by_contra hlt; push Not at hlt
  let r_sz : ℕ := min U.card (countGe a u - 1)
  obtain ⟨U_R, hUR_sub, hUR_card⟩ := Finset.exists_subset_card_eq (show r_sz ≤ U.card from min_le_left _ _)
  let U_B : Finset (Fin N) := U \ U_R
  have hUB_card : U_B.card ≤ countGe b v - 1 := by
    rw [Finset.card_sdiff_of_subset hUR_sub, hUR_card]; dsimp only [r_sz]; omega
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => R₀.Adj x y ∨ (G.Adj x y ∧ (x ∈ U_R ∨ y ∈ U_R))
      symm := ⟨fun _ _ h => h.elim (fun h1 => Or.inl h1.symm) (fun ⟨h1, h2⟩ => Or.inr ⟨h1.symm, h2.symm⟩)⟩
      loopless := ⟨fun x h => h.elim (fun h1 => R₀.loopless.irrefl x h1) (fun ⟨h1, _⟩ => G.loopless.irrefl x h1)⟩ }
  have hRle : R ≤ G := fun x y h => h.elim (fun h1 => (deleteVertsEdges_le G U) (hR₀le h1)) (fun h1 => h1.1)
  rcases hArr R hRle with hred | hblue
  · have hle := ge_stars_le_cover_card R₀ R U_R a u hR₀deg hu (fun _ _ h => h.elim Or.inl (fun h2 => Or.inr h2.2)) hred
    rw [hUR_card] at hle; dsimp only [r_sz] at hle; omega
  · have hBsub : ∀ x y : Fin N, (G \ R).Adj x y → (deleteVertsEdges G U \ R₀).Adj x y ∨ x ∈ U_B ∨ y ∈ U_B := by
      intro x y ⟨hGxy, hnotR⟩
      have hx_notUR : x ∉ U_R := fun hx => hnotR (Or.inr ⟨hGxy, Or.inl hx⟩)
      have hy_notUR : y ∉ U_R := fun hy => hnotR (Or.inr ⟨hGxy, Or.inr hy⟩)
      by_cases hxU : x ∈ U
      · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hxU, hx_notUR⟩))
      · by_cases hyU : y ∈ U
        · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨hyU, hy_notUR⟩))
        · exact Or.inl ⟨⟨hGxy, hxU, hyU⟩, fun hR0 => hnotR (Or.inl hR0)⟩
    have hle := ge_stars_le_cover_card (deleteVertsEdges G U \ R₀) (G \ R) U_B b v hB₀deg hv hBsub hblue
    omega
noncomputable def tauK {N : ℕ} (G : SimpleGraph (Fin N)) (k : ℕ) : ℕ :=
  tauAB G k 0
lemma hasABColoring_zero_iff {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (k : ℕ) :
    HasABColoring G k 0 ↔ ∀ v : Fin N, G.degree v ≤ k := by
  classical
  constructor
  · rintro ⟨R, hRle, hRdeg, hBdeg⟩ v
    have hsub : G.neighborFinset v ⊆ R.neighborFinset v := fun w hw => by
      rw [mem_neighborFinset] at hw ⊢
      by_contra hnotR
      have hpos : 0 < (G \ R).degree v := by
        rw [← (G \ R).card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset _ _ _).mpr ⟨hw, hnotR⟩⟩
      have := hBdeg v; omega
    calc G.degree v = (G.neighborFinset v).card := (G.card_neighborFinset_eq_degree v).symm
      _ ≤ (R.neighborFinset v).card := Finset.card_le_card hsub
      _ = R.degree v := R.card_neighborFinset_eq_degree v
      _ ≤ k := hRdeg v
  · exact hasABColoring_right_zero G k
lemma tauAB_eq_zero_of_hasABColoring {N : ℕ} {H : SimpleGraph (Fin N)} {α β : ℕ}
    (hcol : HasABColoring H α β) : tauAB H α β = 0 := by
  have hle : tauAB H α β ≤ (∅ : Finset (Fin N)).card :=
    tauAB_le_of_coloring ((deleteVertsEdges_empty H).symm ▸ hcol)
  simpa using hle
lemma tauAB_le_deleteVertexEdges_succ {N : ℕ} (H : SimpleGraph (Fin N)) (v : Fin N) (α β : ℕ) :
    tauAB H α β ≤ tauAB (deleteVertexEdges H v) α β + 1 := by
  obtain ⟨U, hUcol, hUcard⟩ := exists_min_tauAB (deleteVertexEdges H v) α β
  rw [← deleteVertsEdges_insert_left] at hUcol
  calc tauAB H α β ≤ (insert v U).card := tauAB_le_of_coloring hUcol
    _ ≤ U.card + 1 := Finset.card_insert_le v U
    _ = tauAB (deleteVertexEdges H v) α β + 1 := by rw [hUcard]
lemma tauK_eq_zero_of_deg_le {N : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] {k : ℕ}
    (hdeg : ∀ v : Fin N, G.degree v ≤ k) : tauK G k = 0 :=
  tauAB_eq_zero_of_hasABColoring (hasABColoring_right_zero G k hdeg)
lemma tauK_deleteVertex_le {N : ℕ} (G : SimpleGraph (Fin N)) (v : Fin N) (k : ℕ) :
    tauK G k ≤ tauK (deleteVertexEdges G v) k + 1 :=
  tauAB_le_deleteVertexEdges_succ G v k 0
lemma tauK_ge_of_arrows_left {N : ℕ} {G : SimpleGraph (Fin N)} {a b : List ℕ}
    (hb : IsValidSeq b) (hArr : Arrows G (starForestL a) (starForestL b))
    {k : ℕ} (hAk : 1 ≤ countGe a (k + 1)) :
    countGe a (k + 1) + b.length - 1 ≤ tauK G k := by
  have hB1 := countGe_one_eq_length hb
  have hb_pos : 1 ≤ b.length := isValidSeq_length_pos hb
  have h := tauAB_ge_of_arrows hArr (u := k + 1) (v := 1) (by omega) le_rfl hAk (by omega)
  simpa [tauK, hB1] using h
lemma tauK_ge_of_arrows_right {N : ℕ} {G : SimpleGraph (Fin N)} {a b : List ℕ}
    (ha : IsValidSeq a) (hArr : Arrows G (starForestL a) (starForestL b))
    {k : ℕ} (hBk : 1 ≤ countGe b (k + 1)) :
    a.length + countGe b (k + 1) - 1 ≤ tauK G k := by
  have h := tauK_ge_of_arrows_left ha (arrows_symm hArr) hBk
  omega
def delIntEdges {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N)) : SimpleGraph (Fin N) :=
  G \ inducedOn G K
lemma delIntEdges_le {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N)) :
    delIntEdges G K ≤ G := sdiff_le
lemma delIntEdges_adj {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N)) (u v : Fin N) :
    (delIntEdges G K).Adj u v ↔ G.Adj u v ∧ ¬ (u ∈ K ∧ v ∈ K) := by
  simp only [delIntEdges, sdiff_adj, inducedOn_adj]
  tauto
def delIntEdgesList {N : ℕ} (G : SimpleGraph (Fin N)) : List (Finset (Fin N)) → SimpleGraph (Fin N)
  | [] => G
  | K :: Ks => delIntEdgesList (delIntEdges G K) Ks
lemma delIntEdgesList_le {N : ℕ} (G : SimpleGraph (Fin N)) (Ks : List (Finset (Fin N))) :
    delIntEdgesList G Ks ≤ G := by
  induction Ks generalizing G with
  | nil => exact le_rfl
  | cons K Ks ih => exact le_trans (ih (delIntEdges G K)) (delIntEdges_le G K)
lemma delIntEdgesList_adj_iff {N : ℕ} (G : SimpleGraph (Fin N)) (Ks : List (Finset (Fin N)))
    (x y : Fin N) :
    (delIntEdgesList G Ks).Adj x y ↔ G.Adj x y ∧ ∀ K ∈ Ks, ¬ (x ∈ K ∧ y ∈ K) := by
  induction Ks generalizing G with
  | nil => simp [delIntEdgesList]
  | cons K L ih =>
    simp only [delIntEdgesList, ih, delIntEdges_adj, List.mem_cons, forall_eq_or_imp]
    tauto
lemma delIntEdges_degree_outside {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N))
    (v : Fin N) (hv : v ∉ K) : (delIntEdges G K).degree v = G.degree v := by
  rw [← (delIntEdges G K).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  congr 1; ext w
  simp only [mem_neighborFinset, delIntEdges_adj, hv, false_and, not_false_eq_true, and_true]
lemma delIntEdges_degree_inside {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N))
    (v : Fin N) (hv : v ∈ K) : (delIntEdges G K).degree v + degIn G K v = G.degree v := by
  rw [← (delIntEdges G K).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  unfold degIn
  have hunion : (delIntEdges G K).neighborFinset v ∪ K.filter (G.Adj v) = G.neighborFinset v := by
    ext w; simp only [Finset.mem_union, mem_neighborFinset, delIntEdges_adj, Finset.mem_filter, hv, true_and]
    by_cases hw : w ∈ K <;> tauto
  have hdisj : Disjoint ((delIntEdges G K).neighborFinset v) (K.filter (G.Adj v)) := by
    rw [Finset.disjoint_left]; intro w h1 h2
    rw [mem_neighborFinset, delIntEdges_adj] at h1
    exact h1.2 ⟨hv, (Finset.mem_filter.mp h2).1⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]
lemma delIntEdgesList_degree_inside {N : ℕ} (G : SimpleGraph (Fin N)) {Ks : List (Finset (Fin N))}
    (hdisj : Ks.Pairwise Disjoint) {K : Finset (Fin N)} (hK : K ∈ Ks) {v : Fin N} (hv : v ∈ K) :
    (delIntEdgesList G Ks).degree v + degIn G K v = G.degree v := by
  have hnb : (delIntEdgesList G Ks).neighborFinset v = (delIntEdges G K).neighborFinset v := by
    ext w
    simp only [mem_neighborFinset, delIntEdgesList_adj_iff, delIntEdges_adj]
    refine ⟨fun ⟨hadj, h⟩ => ⟨hadj, h K hK⟩, fun ⟨hadj, h⟩ => ⟨hadj, ?_⟩⟩
    intro L hL both
    by_cases eq : K = L
    · exact h (eq ▸ both)
    · exact Finset.disjoint_left.mp (hdisj.forall hK hL eq) hv both.1
  rw [← card_neighborFinset_eq_degree, hnb, card_neighborFinset_eq_degree]
  exact delIntEdges_degree_inside G K v hv
lemma degree_delIntEdgesList_of_mem {N : ℕ} (G : SimpleGraph (Fin N)) {Ks : List (Finset (Fin N))}
    (hdisj : Ks.Pairwise Disjoint) {K : Finset (Fin N)} (hK : K ∈ Ks) {v : Fin N} (hv : v ∈ K) :
    (delIntEdgesList G Ks).degree v = G.degree v - degIn G K v :=
  Nat.eq_sub_of_add_eq (delIntEdgesList_degree_inside G hdisj hK hv)
lemma delIntEdges_edges {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N)) :
    (delIntEdges G K).edgeSet.ncard + (inducedOn G K).edgeSet.ncard = G.edgeSet.ncard := by
  have hdisj : Disjoint (delIntEdges G K).edgeFinset (inducedOn G K).edgeFinset := by
    rw [Finset.disjoint_left]; intro e h1 h2
    induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet, delIntEdges_adj] at h1
    rw [mem_edgeFinset, mem_edgeSet, inducedOn_adj] at h2
    exact h1.2 ⟨h2.1, h2.2.1⟩
  have hunion : (delIntEdges G K).edgeFinset ∪ (inducedOn G K).edgeFinset = G.edgeFinset := by
    ext e; induction e using Sym2.ind with | _ u v =>
    simp only [Finset.mem_union, mem_edgeFinset, mem_edgeSet, delIntEdges_adj, inducedOn_adj]
    by_cases h : u ∈ K ∧ v ∈ K <;> tauto
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion] at hcard
  rw [← Set.ncard_coe_finset, coe_edgeFinset, ← Set.ncard_coe_finset, coe_edgeFinset,
      ← Set.ncard_coe_finset, coe_edgeFinset] at *
  omega
lemma inducedOn_twice_edges {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N)) :
    2 * (inducedOn G K).edgeSet.ncard = ∑ v ∈ K, degIn G K v := by
  have hhand := (inducedOn G K).sum_degrees_eq_twice_card_edges
  have hcard : (inducedOn G K).edgeFinset.card = (inducedOn G K).edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset]
  rw [hcard] at hhand
  have hdeg_in : ∀ v ∈ K, (inducedOn G K).degree v = degIn G K v := by
    intro v hv; rw [← (inducedOn G K).card_neighborFinset_eq_degree]; unfold degIn
    congr 1; ext w; simp only [mem_neighborFinset, inducedOn_adj, Finset.mem_filter, hv, true_and]
  have hdeg_out : ∀ v ∉ K, (inducedOn G K).degree v = 0 := by
    intro v hv; rw [← (inducedOn G K).card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw; rw [mem_neighborFinset, inducedOn_adj] at hw; exact hv hw.1
  rw [← Finset.sum_subset (Finset.subset_univ K) (fun v _ hv => hdeg_out v hv)] at hhand
  rw [← hhand]; exact Finset.sum_congr rfl hdeg_in
noncomputable def bdryDef {N : ℕ} (G : SimpleGraph (Fin N)) (D : ℕ) (K : Finset (Fin N)) : ℕ :=
  ∑ v ∈ K, (D - degIn G K v)
structure LovaszComp {N : ℕ} (G : SimpleGraph (Fin N)) (D α β : ℕ) (K : Finset (Fin N)) : Prop where
  hconn : IsConnOn G K
  hodd : Odd K.card
  hge : D + 1 ≤ K.card
  hge_odd : Odd D → D + 2 ≤ K.card
  hdeg_G : ∀ v ∈ K, G.degree v = D
  hb_le : bdryDef G D K ≤ D - 2
  hb_par : (D - bdryDef G D K) % 2 = 0
  hab_lt : α * bdryDef G D K < D
  hcol_b0 : bdryDef G D K = 0 → ∀ v₀ ∈ K, HasABColoring (deleteVertsEdges (inducedOn G K) {v₀}) α β
  hcol_bpos : 1 ≤ bdryDef G D K → HasABColoring (inducedOn G K) α β
lemma lovaszComp_card_eq {N : ℕ} {G : SimpleGraph (Fin N)} {D α β : ℕ} {K : Finset (Fin N)}
    (hK : LovaszComp G D α β K) : K.card = 2 * ((K.card - 1) / 2) + 1 := by
  rcases hK.hodd with ⟨w, hw⟩; omega
lemma lovaszComp_edges {N : ℕ} {G : SimpleGraph (Fin N)} {D α β : ℕ} {K : Finset (Fin N)}
    (hK : LovaszComp G D α β K) :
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
  have hcard := lovaszComp_card_eq hK
  rw [hcard] at hsum
  have hpar := hK.hb_par
  have hble := hK.hb_le
  have hmul : D * (2 * ((K.card - 1) / 2) + 1) = 2 * (D * ((K.card - 1) / 2)) + D := by ring
  omega
private lemma exists_conn_odd_subcomp {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (C S : Finset (Fin N)) (β : ℕ)
    (hodd : Odd (β * C.card + (crossEdges G C S).card)) :
    ∃ K : Finset (Fin N), K ⊆ C ∧ K.Nonempty ∧ IsConnOn G K ∧
      (∀ u ∈ K, ∀ v ∈ C, G.Adj u v → v ∈ K) ∧
      Odd (β * K.card + (crossEdges G K S).card) := by
  let HC := inducedOn G C
  let Cs := (Finset.univ : Finset HC.ConnectedComponent).filter (fun c => ∃ v ∈ C, HC.connectedComponentMk v = c)
  let toSet : HC.ConnectedComponent → Finset (Fin N) := fun c => Finset.univ.filter (fun v => HC.connectedComponentMk v = c)
  have hsub_C : ∀ c ∈ Cs, toSet c ⊆ C := by
    intro c hc v hv
    obtain ⟨u, huC, huc⟩ := (Finset.mem_filter.mp hc).2
    have hreach : HC.Reachable u v := ConnectedComponent.eq.mp (huc.trans (Finset.mem_filter.mp hv).2.symm)
    rcases hreach with ⟨p⟩
    cases p with
    | nil => exact huC
    | cons hadj q0 =>
      have : ∀ {x y : Fin N} (q : HC.Walk x y), x ∈ C → y ∈ C := by
        intro x y q; induction q with
        | nil => exact id
        | cons h _ ih => intro _; exact ih h.2.1
      exact this (.cons hadj q0) huC
  have hdisj : (Cs : Set HC.ConnectedComponent).PairwiseDisjoint toSet := by
    intro c₁ _ c₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro v h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hunion : Cs.biUnion toSet = C := by
    ext v; simp only [Finset.mem_biUnion, Cs, toSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨c, ⟨u, huC, huc⟩, hvc⟩ => hsub_C c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, huC, huc⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvc⟩), fun hvC => ⟨HC.connectedComponentMk v, ⟨v, hvC, rfl⟩, rfl⟩⟩
  have hsum : ∑ c ∈ Cs, (β * (toSet c).card + (crossEdges G (toSet c) S).card) =
      β * C.card + (crossEdges G C S).card := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    · rw [← hunion, Finset.card_biUnion hdisj]
    · rw [← hunion, card_crossEdges_eq_sum, Finset.sum_biUnion hdisj]
      exact Finset.sum_congr rfl (fun c _ => card_crossEdges_eq_sum G (toSet c) S)
  have hex : ∃ c ∈ Cs, Odd (β * (toSet c).card + (crossEdges G (toSet c) S).card) := by
    by_contra hall; push Not at hall
    have hev : Even (∑ c ∈ Cs, (β * (toSet c).card + (crossEdges G (toSet c) S).card)) :=
      Finset.sum_induction _ Even (fun _ _ h1 h2 => h1.add h2) ⟨0, rfl⟩
        (fun c hc => hall c hc)
    rw [hsum] at hev
    rcases hev with ⟨a, ha⟩; rcases hodd with ⟨b, hb⟩; omega
  obtain ⟨c, hcCs, hc_odd⟩ := hex
  refine ⟨toSet c, hsub_C c hcCs, ?_, ?_, ?_, hc_odd⟩
  · obtain ⟨u, huC, huc⟩ := (Finset.mem_filter.mp hcCs).2
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huc⟩⟩
  ·
    intro A B hAB hdisjAB ⟨a, ha⟩ ⟨b, hb⟩
    have haK : a ∈ toSet c := by rw [← hAB]; exact Finset.mem_union_left _ ha
    have hbK : b ∈ toSet c := by rw [← hAB]; exact Finset.mem_union_right _ hb
    have hreach : HC.Reachable a b := ConnectedComponent.eq.mp
      ((Finset.mem_filter.mp haK).2.trans (Finset.mem_filter.mp hbK).2.symm)
    obtain ⟨p⟩ := hreach
    have hwalk : ∀ {x y : Fin N} (q : HC.Walk x y), x ∈ A → y ∈ B →
        (∀ z ∈ q.support, z ∈ A ∪ B) → ∃ u ∈ A, ∃ v ∈ B, G.Adj u v := by
      intro x y q
      induction q with
      | nil => intro hxA hxB _; exact absurd hxB (Finset.disjoint_left.mp hdisjAB hxA)
      | @cons x z y hxz q' ih =>
        intro hxA hyB hsupp
        have hzAB : z ∈ A ∪ B := hsupp z (by simp)
        rcases Finset.mem_union.mp hzAB with hzA | hzB
        · exact ih hzA hyB (fun w hw => hsupp w (by simp [hw]))
        · exact ⟨x, hxA, z, hzB, hxz.2.2⟩
    refine hwalk p ha hb (fun z hz => ?_)
    rw [hAB]; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    have hrz : HC.Reachable a z := ⟨p.takeUntil z hz⟩
    exact (ConnectedComponent.eq.mpr hrz.symm).trans (Finset.mem_filter.mp haK).2
  · intro u hu v hvC hadj
    have huC : u ∈ C := hsub_C c hcCs hu
    have hHC : HC.Adj u v := ⟨huC, hvC, hadj⟩
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    exact (ConnectedComponent.eq.mpr hHC.reachable.symm).trans (Finset.mem_filter.mp hu).2
theorem lovasz_min_extract_small {N : ℕ} (G : SimpleGraph (Fin N)) (D α β : ℕ)
    (hD : 3 ≤ D) (hα : 1 ≤ α) (hβ : 1 ≤ β) (hsum : α + β = D)
    (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    (hnoCol : ¬ HasABColoring G α β)
    (hpar_orient : (Odd D → Odd α ∧ Even β) ∧ (Even D → Odd α ∧ Odd β ∧ α ≤ β)) :
    ∃ Ks : List (Finset (Fin N)),
      Ks.Nodup ∧
      Ks.Pairwise Disjoint ∧
      (∀ K ∈ Ks, LovaszComp G D α β K) ∧
      ((Even D ∧ Ks.length = 1 ∧ ∀ K ∈ Ks, bdryDef G D K = 0) ∨
       (Odd D ∧ D ≤ β * Ks.length ∧ 2 ≤ Ks.length ∧ ∀ K ∈ Ks, 1 ≤ bdryDef G D K) ∨
       (Even D ∧ α < β ∧ D ≤ (β - α) * Ks.length ∧ 2 ≤ Ks.length ∧ ∀ K ∈ Ks, 2 ≤ bdryDef G D K)) := by
  let Bad : Finset (Finset (Sym2 (Fin N))) :=
    G.edgeFinset.powerset.filter (fun E => ¬ HasABColoring (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin N)))) α β)
  have hBad_ne : Bad.Nonempty := by
    refine ⟨G.edgeFinset, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Subset.rfl, ?_⟩⟩
    have hEq : SimpleGraph.fromEdgeSet (G.edgeFinset : Set (Sym2 (Fin N))) = G := by
      rw [coe_edgeFinset, fromEdgeSet_edgeSet]
    rwa [hEq]
  obtain ⟨E_min, hE_mem, hE_min⟩ := Finset.exists_min_image Bad Finset.card hBad_ne
  let H : SimpleGraph (Fin N) := SimpleGraph.fromEdgeSet (E_min : Set (Sym2 (Fin N)))
  have hE_sub : E_min ⊆ G.edgeFinset := Finset.mem_powerset.mp (Finset.mem_filter.mp hE_mem).1
  have hH_noCol : ¬ HasABColoring H α β := (Finset.mem_filter.mp hE_mem).2
  have hH_le : H ≤ G := fun u v huv => by
    have hm : s(u, v) ∈ E_min := huv.1
    exact mem_edgeFinset.mp (hE_sub hm)
  have hH_edgeFinset : H.edgeFinset = E_min := by
    ext e; induction e using Sym2.ind with | _ u v =>
    simp only [mem_edgeFinset, mem_edgeSet, H, fromEdgeSet_adj]
    refine ⟨fun h => h.1, fun h => ⟨h, G.ne_of_adj (mem_edgeFinset.mp (hE_sub h))⟩⟩
  have hH_min : ∀ H' : SimpleGraph (Fin N), H' ≤ H → H'.edgeFinset.card < H.edgeFinset.card → HasABColoring H' α β := by
    intro H' hH'le hlt
    by_contra hno'
    have hmem : H'.edgeFinset ∈ Bad := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
      · intro e he; exact mem_edgeFinset.mpr (edgeSet_mono (le_trans hH'le hH_le) (mem_edgeFinset.mp he))
      · rw [coe_edgeFinset, fromEdgeSet_edgeSet]; exact hno'
    have hge := hE_min H'.edgeFinset hmem
    rw [← hH_edgeFinset] at hge; omega
  have hH_deg : ∀ v : Fin N, H.degree v ≤ α + β := fun v => by
    rw [hsum]
    have hsub : H.neighborFinset v ⊆ G.neighborFinset v := fun w hw => by
      rw [mem_neighborFinset] at hw ⊢; exact hH_le hw
    calc H.degree v = (H.neighborFinset v).card := (H.card_neighborFinset_eq_degree v).symm
      _ ≤ (G.neighborFinset v).card := Finset.card_le_card hsub
      _ = G.degree v := G.card_neighborFinset_eq_degree v
      _ ≤ D := hdeg v
  obtain ⟨S, T, Cs, hST, hCs_sub, hCs_ne, hCs_disj, hCs_comp, hCs_deg, hviol, hCs_par⟩ :=
    lovasz_ab_factor_criterion_parity N H α β hα hβ hH_deg hH_noCol
  set Y : Finset (Fin N) := Finset.univ \ (S ∪ T)
  have hA_le : lovaszA H α β S T ≤ (Cs.card : ℤ) - 1 := by omega
  have hA_ineq := lovaszA_ineq H α β hH_deg S T hST
  have hdeg_eq_G : ∀ v : Fin N, H.degree v = D → G.degree v = D ∧ ∀ w : Fin N, G.Adj v w ↔ H.Adj v w := by
    intro v hvH
    have hsub : H.neighborFinset v ⊆ G.neighborFinset v := fun w hw => by
      rw [mem_neighborFinset] at hw ⊢; exact hH_le hw
    have hle1 : D ≤ (G.neighborFinset v).card := by
      rw [← hvH, ← H.card_neighborFinset_eq_degree]; exact Finset.card_le_card hsub
    have hle2 : (G.neighborFinset v).card ≤ D := by rw [G.card_neighborFinset_eq_degree]; exact hdeg v
    have heq_nb : H.neighborFinset v = G.neighborFinset v :=
      Finset.eq_of_subset_of_card_le hsub (by rw [H.card_neighborFinset_eq_degree]; omega)
    refine ⟨by rw [← G.card_neighborFinset_eq_degree]; omega, fun w => ?_⟩
    rw [← mem_neighborFinset, ← mem_neighborFinset, heq_nb]
  have hbdry_sub : ∀ C ∈ Cs, ∀ K ⊆ C, (∀ u ∈ K, ∀ v ∈ C, H.Adj u v → v ∈ K) →
      bdryDef G D K = (crossEdges H K S).card + (crossEdges H K T).card := by
    intro C hC K hKC hKclosed
    have hKdegH : ∀ v ∈ K, H.degree v = D := fun v hv => by rw [← hsum]; exact hCs_deg C hC v (hKC hv)
    have hKeq : ∀ v ∈ K, ∀ w : Fin N, G.Adj v w ↔ H.Adj v w := fun v hv => (hdeg_eq_G v (hKdegH v hv)).2
    have hdegIn_eq : ∀ v ∈ K, degIn G K v = (K.filter (H.Adj v)).card := fun v hv => by
      unfold degIn; congr 1; ext w; simp only [Finset.mem_filter]; exact and_congr_right (fun _ => hKeq v hv w)
    have hpt : ∀ v ∈ K, D - degIn G K v = (S.filter (H.Adj v)).card + (T.filter (H.Adj v)).card := by
      intro v hv
      rw [hdegIn_eq v hv, ← hKdegH v hv, ← H.card_neighborFinset_eq_degree]
      have hunion : K.filter (H.Adj v) ∪ (S ∪ T).filter (H.Adj v) = H.neighborFinset v := by
        ext w; simp only [Finset.mem_union, Finset.mem_filter, mem_neighborFinset]
        constructor
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
        · intro hadj
          by_cases hwST : w ∈ S ∪ T
          · exact Or.inr ⟨Finset.mem_union.mp hwST, hadj⟩
          · have hwC : w ∈ C := hCs_comp C hC v (hKC hv) w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwST⟩) hadj
            exact Or.inl ⟨hKclosed v hv w hwC hadj, hadj⟩
      have hdisj1 : Disjoint (K.filter (H.Adj v)) ((S ∪ T).filter (H.Adj v)) := by
        rw [Finset.disjoint_left]; intro w h1 h2
        exact (Finset.mem_sdiff.mp (hCs_sub C hC (hKC (Finset.mem_filter.mp h1).1))).2 (Finset.mem_filter.mp h2).1
      have hdisj2 : Disjoint (S.filter (H.Adj v)) (T.filter (H.Adj v)) :=
        Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hST
      have hunion2 : S.filter (H.Adj v) ∪ T.filter (H.Adj v) = (S ∪ T).filter (H.Adj v) := by
        ext w; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      rw [← hunion, Finset.card_union_of_disjoint hdisj1, ← hunion2, Finset.card_union_of_disjoint hdisj2]
      omega
    unfold bdryDef
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← card_crossEdges_eq_sum, ← card_crossEdges_eq_sum]
  have mk_comp : ∀ C ∈ Cs, ∀ K ⊆ C, K.Nonempty → IsConnOn H K →
      (∀ u ∈ K, ∀ v ∈ C, H.Adj u v → v ∈ K) →
      Odd K.card → (Odd D → D + 2 ≤ K.card) →
      α * bdryDef G D K < D → bdryDef G D K < D →
      LovaszComp G D α β K := by
    intro C hC K hKC hKne hKconnH hKclosed hKodd hKge_odd hab_lt hb_lt
    have hKdegH : ∀ v ∈ K, H.degree v = D := fun v hv => by rw [← hsum]; exact hCs_deg C hC v (hKC hv)
    have hKeq : ∀ v ∈ K, ∀ w : Fin N, G.Adj v w ↔ H.Adj v w := fun v hv => (hdeg_eq_G v (hKdegH v hv)).2
    have hKdegG : ∀ v ∈ K, G.degree v = D := fun v hv => (hdeg_eq_G v (hKdegH v hv)).1
    have hKconnG : IsConnOn G K := fun A B hAB hd hA hB => by
      obtain ⟨u, hu, v, hv, hadj⟩ := hKconnH A B hAB hd hA hB
      exact ⟨u, hu, v, hv, hH_le hadj⟩
    have hdegIn_le : ∀ v ∈ K, degIn G K v ≤ D := fun v hv => by
      have : degIn G K v ≤ G.degree v := by
        rw [← G.card_neighborFinset_eq_degree]; unfold degIn
        exact Finset.card_le_card (fun w hw => by rw [mem_neighborFinset]; exact (Finset.mem_filter.mp hw).2)
      rw [hKdegG v hv] at this; exact this
    have hKge : D + 1 ≤ K.card := card_ge_succ_of_deficit_lt G D K hKne hdegIn_le hb_lt
    rcases hKodd with ⟨w, hw⟩
    have hpar := (deficit_parity G D K hdegIn_le).1
    have hble_DK := (deficit_parity G D K hdegIn_le).2
    have hb_par : (D - bdryDef G D K) % 2 = 0 := by
      unfold bdryDef at hble_DK ⊢
      rcases hpar with ⟨r, hr⟩
      rw [hw] at hr hble_DK
      have hmul : D * (2 * w + 1) = 2 * (D * w) + D := by ring
      have hle_b : ∑ v ∈ K, (D - degIn G K v) < D := hb_lt
      omega
    have hb_le : bdryDef G D K ≤ D - 2 := by omega
    have hind_le : inducedOn G K ≤ H := fun u v ⟨hu, hv, hadj⟩ => (hKeq u hu v).mp hadj
    have hcol_b0 : bdryDef G D K = 0 → ∀ v₀ ∈ K, HasABColoring (deleteVertsEdges (inducedOn G K) {v₀}) α β := by
      intro hb0 v₀ hv₀
      have hleH : deleteVertsEdges (inducedOn G K) {v₀} ≤ H := le_trans (deleteVertsEdges_le _ _) hind_le
      have hdef0 : D - degIn G K v₀ = 0 := by
        have := Finset.single_le_sum (f := fun x => D - degIn G K x) (fun _ _ => Nat.zero_le _) hv₀
        change D - degIn G K v₀ ≤ bdryDef G D K at this; omega
      have hpos : 0 < degIn G K v₀ := by omega
      obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hpos
      have hw₀K : w₀ ∈ K := (Finset.mem_filter.mp hw₀).1
      have hadj0 : H.Adj v₀ w₀ := (hKeq v₀ hv₀ w₀).mp (Finset.mem_filter.mp hw₀).2
      have hlt : (deleteVertsEdges (inducedOn G K) {v₀}).edgeFinset.card < H.edgeFinset.card := by
        refine Finset.card_lt_card ⟨fun e he => by
          induction e using Sym2.ind with | _ x y =>
          rw [mem_edgeFinset] at he ⊢; exact hleH he, ?_⟩
        intro hsub
        have hm := hsub (show s(v₀, w₀) ∈ H.edgeFinset from mem_edgeFinset.mpr hadj0)
        rw [mem_edgeFinset, mem_edgeSet] at hm
        exact hm.2.1 (Finset.mem_singleton_self v₀)
      exact hH_min _ hleH hlt
    have hcol_bpos : 1 ≤ bdryDef G D K → HasABColoring (inducedOn G K) α β := by
      intro hb1
      have hex : ∃ u ∈ K, degIn G K u < D := by
        by_contra hall; push Not at hall
        have h0 : bdryDef G D K = 0 := Finset.sum_eq_zero (fun v hv => by have := hall v hv; omega)
        omega
      obtain ⟨u, huK, hult⟩ := hex
      have hsub_nb : K.filter (G.Adj u) ⊆ H.neighborFinset u := fun w hw => by
        rw [mem_neighborFinset]; exact (hKeq u huK w).mp (Finset.mem_filter.mp hw).2
      have hne_nb : (H.neighborFinset u \ K.filter (G.Adj u)).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset hsub_nb, H.card_neighborFinset_eq_degree, hKdegH u huK]
        change (K.filter (G.Adj u)).card < D at hult; omega
      obtain ⟨w₀, hw₀⟩ := hne_nb
      have hadj0 : H.Adj u w₀ := (mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hw₀).1
      have hw₀_notK : w₀ ∉ K := fun hwK => (Finset.mem_sdiff.mp hw₀).2 (Finset.mem_filter.mpr ⟨hwK, (hKeq u huK w₀).mpr hadj0⟩)
      have hlt : (inducedOn G K).edgeFinset.card < H.edgeFinset.card := by
        refine Finset.card_lt_card ⟨fun e he => by
          induction e using Sym2.ind with | _ x y =>
          rw [mem_edgeFinset] at he ⊢; exact hind_le he, ?_⟩
        intro hsub
        have hm := hsub (show s(u, w₀) ∈ H.edgeFinset from mem_edgeFinset.mpr hadj0)
        rw [mem_edgeFinset, mem_edgeSet, inducedOn_adj] at hm
        exact hw₀_notK hm.2.1
      exact hH_min _ hind_le hlt
    exact ⟨hKconnG, ⟨w, hw⟩, hKge, hKge_odd, hKdegG, hb_le, hb_par, hab_lt, hcol_b0, hcol_bpos⟩
  have hsum_CS : ∑ C ∈ Cs, (crossEdges H C S).card ≤ (crossEdges H S Y).card := by
    rw [crossEdges_symm H S Y]
    have hbiU_sub : Cs.biUnion id ⊆ Y := fun x hx => by
      rcases Finset.mem_biUnion.mp hx with ⟨C, hC, hxC⟩; exact hCs_sub C hC hxC
    calc ∑ C ∈ Cs, (crossEdges H C S).card = (crossEdges H (Cs.biUnion id) S).card := by
          rw [card_crossEdges_eq_sum, Finset.sum_biUnion hCs_disj]
          exact Finset.sum_congr rfl (fun C _ => card_crossEdges_eq_sum H C S)
      _ ≤ (crossEdges H Y S).card := Finset.card_le_card (fun ⟨u, w⟩ hp => by
          simp only [crossEdges, mem_filter, mem_product] at hp ⊢; exact ⟨⟨hbiU_sub hp.1.1, hp.1.2⟩, hp.2⟩)
  have hsum_CT : ∑ C ∈ Cs, (crossEdges H C T).card ≤ (crossEdges H T Y).card := by
    rw [crossEdges_symm H T Y]
    have hbiU_sub : Cs.biUnion id ⊆ Y := fun x hx => by
      rcases Finset.mem_biUnion.mp hx with ⟨C, hC, hxC⟩; exact hCs_sub C hC hxC
    calc ∑ C ∈ Cs, (crossEdges H C T).card = (crossEdges H (Cs.biUnion id) T).card := by
          rw [card_crossEdges_eq_sum, Finset.sum_biUnion hCs_disj]
          exact Finset.sum_congr rfl (fun C _ => card_crossEdges_eq_sum H C T)
      _ ≤ (crossEdges H Y T).card := Finset.card_le_card (fun ⟨u, w⟩ hp => by
          simp only [crossEdges, mem_filter, mem_product] at hp ⊢; exact ⟨⟨hbiU_sub hp.1.1, hp.1.2⟩, hp.2⟩)
  let wt : Finset (Fin N) → ℕ := fun C => α * (crossEdges H C S).card + β * (crossEdges H C T).card
  let Small : Finset (Finset (Fin N)) := Cs.filter (fun C => wt C < D)
  rcases Nat.even_or_odd D with hDeven | hDodd
  ·
    obtain ⟨hα_odd, hβ_odd, hαleβ⟩ := hpar_orient.2 hDeven
    by_cases hiso : ∃ C ∈ Cs, (crossEdges H C S).card = 0 ∧ (crossEdges H C T).card = 0
    · obtain ⟨C, hC, hCS0, hCT0⟩ := hiso
      obtain ⟨K, hKC, hKne, hKconn, hKclosed, hKpar⟩ := exists_conn_odd_subcomp H C S β (hCs_par C hC)
      have hKS0 : (crossEdges H K S).card = 0 :=
        Nat.eq_zero_of_le_zero (hCS0 ▸ Finset.card_le_card (fun ⟨u, w⟩ hp => by
          simp only [crossEdges, mem_filter, mem_product] at hp ⊢; exact ⟨⟨hKC hp.1.1, hp.1.2⟩, hp.2⟩))
      have hKT0 : (crossEdges H K T).card = 0 :=
        Nat.eq_zero_of_le_zero (hCT0 ▸ Finset.card_le_card (fun ⟨u, w⟩ hp => by
          simp only [crossEdges, mem_filter, mem_product] at hp ⊢; exact ⟨⟨hKC hp.1.1, hp.1.2⟩, hp.2⟩))
      have hb0 : bdryDef G D K = 0 := by rw [hbdry_sub C hC K hKC hKclosed, hKS0, hKT0]
      have hKodd : Odd K.card := by
        rw [hKS0, add_zero] at hKpar; exact (Nat.odd_mul.mp hKpar).2
      have hcomp := mk_comp C hC K hKC hKne hKconn hKclosed hKodd
        (fun h => absurd h (Nat.not_odd_iff_even.mpr hDeven)) (by rw [hb0]; omega) (by rw [hb0]; omega)
      refine ⟨[K], by simp, by simp, fun K' hK' => by simp at hK'; subst hK'; exact hcomp,
        Or.inl ⟨hDeven, rfl, fun K' hK' => by simp at hK'; subst hK'; exact hb0⟩⟩
    ·
      push Not at hiso
      have hSmall_props : ∀ C ∈ Small,
          (crossEdges H C T).card = 0 ∧ 2 ≤ (crossEdges H C S).card ∧
          α * (crossEdges H C S).card < D ∧ Even (crossEdges H C S).card := by
        intro C hC
        have hCmem := (Finset.mem_filter.mp hC).1
        have hwt : α * (crossEdges H C S).card + β * (crossEdges H C T).card < D := (Finset.mem_filter.mp hC).2
        have hpos : 1 ≤ (crossEdges H C S).card + (crossEdges H C T).card := by
          by_contra h0; push Not at h0
          exact hiso C hCmem (by omega) (by omega)
        have hCT0 : (crossEdges H C T).card = 0 := by
          by_contra hne
          have h1 : β ≤ β * (crossEdges H C T).card := Nat.le_mul_of_pos_right β (by omega)
          have hCS0 : (crossEdges H C S).card = 0 := by
            by_contra hne2
            have h2 : α ≤ α * (crossEdges H C S).card := Nat.le_mul_of_pos_right α (by omega)
            omega
          have hKpar := hCs_par C hCmem
          rw [hCS0, add_zero] at hKpar
          have hCodd : Odd C.card := (Nat.odd_mul.mp hKpar).2
          have hbdry : bdryDef G D C = (crossEdges H C T).card := by
            rw [hbdry_sub C hCmem C Subset.rfl (fun _ _ _ hv _ => hv), hCS0, zero_add]
          have hCdegG : ∀ v ∈ C, G.degree v = D := fun v hv => (hdeg_eq_G v (by rw [← hsum]; exact hCs_deg C hCmem v hv)).1
          have hdegIn_le : ∀ v ∈ C, degIn G C v ≤ D := fun v hv => by
            have : degIn G C v ≤ G.degree v := by
              rw [← G.card_neighborFinset_eq_degree]; unfold degIn
              exact Finset.card_le_card (fun w hw => by rw [mem_neighborFinset]; exact (Finset.mem_filter.mp hw).2)
            rw [hCdegG v hv] at this; exact this
          have hpar := (deficit_parity G D C hdegIn_le).1
          have hble := (deficit_parity G D C hdegIn_le).2
          change Even (D * C.card - bdryDef G D C) at hpar
          change bdryDef G D C ≤ D * C.card at hble
          rw [hbdry] at hpar hble
          rcases hDeven with ⟨r, hr⟩; rcases hpar with ⟨q, hq⟩
          have hmul : (r + r) * C.card = 2 * (r * C.card) := by ring
          rw [hr, hmul] at hq hble
          have hCT2 : 2 ≤ (crossEdges H C T).card := by omega
          have : 2 * β ≤ β * (crossEdges H C T).card := by rw [mul_comm]; exact Nat.mul_le_mul_left β hCT2
          omega
        have hCS_pos : 1 ≤ (crossEdges H C S).card := by omega
        have hCS_ev : Even (crossEdges H C S).card := by
          have hbdry : bdryDef G D C = (crossEdges H C S).card := by
            rw [hbdry_sub C hCmem C Subset.rfl (fun _ _ _ hv _ => hv), hCT0, add_zero]
          have hCdegG : ∀ v ∈ C, G.degree v = D := fun v hv => (hdeg_eq_G v (by rw [← hsum]; exact hCs_deg C hCmem v hv)).1
          have hdegIn_le : ∀ v ∈ C, degIn G C v ≤ D := fun v hv => by
            have : degIn G C v ≤ G.degree v := by
              rw [← G.card_neighborFinset_eq_degree]; unfold degIn
              exact Finset.card_le_card (fun w hw => by rw [mem_neighborFinset]; exact (Finset.mem_filter.mp hw).2)
            rw [hCdegG v hv] at this; exact this
          have hpar := (deficit_parity G D C hdegIn_le).1
          have hble := (deficit_parity G D C hdegIn_le).2
          change Even (D * C.card - bdryDef G D C) at hpar
          change bdryDef G D C ≤ D * C.card at hble
          rw [hbdry] at hpar hble
          rcases hDeven with ⟨r, hr⟩; rcases hpar with ⟨q, hq⟩
          have hmul : (r + r) * C.card = 2 * (r * C.card) := by ring
          rw [hr, hmul] at hq hble
          exact ⟨r * C.card - q, by omega⟩
        have hCS2 : 2 ≤ (crossEdges H C S).card := by rcases hCS_ev with ⟨r, hr⟩; omega
        rw [hCT0, mul_zero, add_zero] at hwt
        exact ⟨hCT0, hCS2, hwt, hCS_ev⟩
      have hSmall_count : D ≤ (β - α) * Small.card ∧ α < β := by
        have hsum_wt_ub : ((∑ C ∈ Cs, wt C : ℕ) : ℤ) ≤ (D : ℤ) * ((Cs.card : ℤ) - 1) := by
          have h1 : ∑ C ∈ Cs, wt C ≤ α * (crossEdges H S Y).card + β * (crossEdges H T Y).card := by
            dsimp only [wt]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            have h1' := Nat.mul_le_mul_left α hsum_CS
            have h2' := Nat.mul_le_mul_left β hsum_CT
            omega
          have h1z : ((∑ C ∈ Cs, wt C : ℕ) : ℤ) ≤ (α : ℤ) * (crossEdges H S Y).card + (β : ℤ) * (crossEdges H T Y).card := by
            exact_mod_cast h1
          have hD0 : (0 : ℤ) ≤ (D : ℤ) := Nat.cast_nonneg D
          rw [hsum] at hA_ineq
          nlinarith only [h1z, hA_ineq, hA_le, hD0]
        have hsum_wt_lb : 2 * α * Small.card + D * (Cs.card - Small.card) ≤ ∑ C ∈ Cs, wt C := by
          have hsplit : ∑ C ∈ Cs, wt C = ∑ C ∈ Small, wt C + ∑ C ∈ Cs \ Small, wt C := by
            rw [add_comm, Finset.sum_sdiff (Finset.filter_subset _ _)]
          have h1 : 2 * α * Small.card ≤ ∑ C ∈ Small, wt C := by
            calc 2 * α * Small.card = ∑ _C ∈ Small, (2 * α) := by simp [mul_comm]
              _ ≤ ∑ C ∈ Small, wt C := Finset.sum_le_sum (fun C hC => by
                  have ⟨hCT0, hCS2, _, _⟩ := hSmall_props C hC
                  dsimp only [wt]; rw [hCT0, mul_zero, add_zero]
                  rw [mul_comm 2 α]; exact Nat.mul_le_mul_left α hCS2)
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
        have hsum_wt_lb_z : 2 * (α : ℤ) * (Small.card : ℤ) + (D : ℤ) * ((Cs.card : ℤ) - (Small.card : ℤ)) ≤ ((∑ C ∈ Cs, wt C : ℕ) : ℤ) := by
          have hz : ((2 * α * Small.card + D * (Cs.card - Small.card) : ℕ) : ℤ) ≤ ((∑ C ∈ Cs, wt C : ℕ) : ℤ) := by exact_mod_cast hsum_wt_lb
          zify [hsub_le] at hz; simpa [Nat.cast_sum] using hz
        have hDeq : (D : ℤ) = (α : ℤ) + (β : ℤ) := by exact_mod_cast hsum.symm
        have hres : (D : ℤ) ≤ ((β : ℤ) - (α : ℤ)) * (Small.card : ℤ) := by nlinarith only [hsum_wt_ub, hsum_wt_lb_z, hDeq]
        have hlt : α < β := by
          by_contra hge; push Not at hge
          have : (β : ℤ) - (α : ℤ) ≤ 0 := by omega
          have hS0 : (0 : ℤ) ≤ (Small.card : ℤ) := Nat.cast_nonneg _
          have : ((β : ℤ) - (α : ℤ)) * (Small.card : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg this hS0
          omega
        have hresN : D ≤ (β - α) * Small.card := by
          have : ((D : ℤ) ≤ (((β - α) * Small.card : ℕ) : ℤ)) := by
            rw [Nat.cast_mul, Nat.cast_sub (by omega)]; exact hres
          exact_mod_cast this
        exact ⟨hresN, hlt⟩
      have hSmall_ge2 : 2 ≤ Small.card := by
        by_contra hlt; push Not at hlt
        have : Small.card ≤ 1 := by omega
        have : (β - α) * Small.card ≤ β - α := by simpa using Nat.mul_le_mul_left (β - α) this
        omega
      have hpick : ∀ C : {C // C ∈ Small}, ∃ K : Finset (Fin N), K ⊆ C.1 ∧
          LovaszComp G D α β K ∧ (bdryDef G D K = 0 ∨ 2 ≤ bdryDef G D K) := by
        rintro ⟨C, hC⟩
        have hCmem := (Finset.mem_filter.mp hC).1
        have ⟨hCT0, _, hαCS, _⟩ := hSmall_props C hC
        obtain ⟨K, hKC, hKne, hKconn, hKclosed, hKpar⟩ := exists_conn_odd_subcomp H C S β (hCs_par C hCmem)
        have hKT0 : (crossEdges H K T).card = 0 :=
          Nat.eq_zero_of_le_zero (hCT0 ▸ Finset.card_le_card (fun ⟨u, w⟩ hp => by
            simp only [crossEdges, mem_filter, mem_product] at hp ⊢; exact ⟨⟨hKC hp.1.1, hp.1.2⟩, hp.2⟩))
        have hKS_le : (crossEdges H K S).card ≤ (crossEdges H C S).card :=
          Finset.card_le_card (fun ⟨u, w⟩ hp => by
            simp only [crossEdges, mem_filter, mem_product] at hp ⊢; exact ⟨⟨hKC hp.1.1, hp.1.2⟩, hp.2⟩)
        have hb_eq : bdryDef G D K = (crossEdges H K S).card := by
          rw [hbdry_sub C hCmem K hKC hKclosed, hKT0, add_zero]
        have hab_lt : α * bdryDef G D K < D := lt_of_le_of_lt (by rw [hb_eq]; exact Nat.mul_le_mul_left α hKS_le) hαCS
        have hb_lt : bdryDef G D K < D := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hα) hab_lt
        have hKdegG : ∀ v ∈ K, G.degree v = D := fun v hv => (hdeg_eq_G v (by rw [← hsum]; exact hCs_deg C hCmem v (hKC hv))).1
        have hdegIn_le : ∀ v ∈ K, degIn G K v ≤ D := fun v hv => by
          have : degIn G K v ≤ G.degree v := by
            rw [← G.card_neighborFinset_eq_degree]; unfold degIn
            exact Finset.card_le_card (fun w hw => by rw [mem_neighborFinset]; exact (Finset.mem_filter.mp hw).2)
          rw [hKdegG v hv] at this; exact this
        have hpar_b := (deficit_parity G D K hdegIn_le).1
        have hble_b := (deficit_parity G D K hdegIn_le).2
        change Even (D * K.card - bdryDef G D K) at hpar_b
        change bdryDef G D K ≤ D * K.card at hble_b
        have hb_even : Even (bdryDef G D K) := by
          rcases hDeven with ⟨r, hr⟩; rcases hpar_b with ⟨q, hq⟩
          have hmul : D * K.card = 2 * (r * K.card) := by rw [hr]; ring
          rw [hmul] at hq hble_b
          exact ⟨r * K.card - q, by omega⟩
        have hKodd : Odd K.card := by
          rw [← hb_eq] at hKpar
          rcases hb_even with ⟨r, hr⟩
          have h1 : Odd (β * K.card) := by rcases hKpar with ⟨q, hq⟩; exact ⟨q - r, by omega⟩
          exact (Nat.odd_mul.mp h1).2
        have hcomp := mk_comp C hCmem K hKC hKne hKconn hKclosed hKodd
          (fun h => absurd h (Nat.not_odd_iff_even.mpr hDeven)) hab_lt hb_lt
        refine ⟨K, hKC, hcomp, ?_⟩
        rcases hb_even with ⟨r, hr⟩; omega
      choose fK hfK_sub hfK_comp hfK_b using hpick
      by_cases hex0 : ∃ C : {C // C ∈ Small}, bdryDef G D (fK C) = 0
      · obtain ⟨C, hC0⟩ := hex0
        refine ⟨[fK C], by simp, by simp, fun K' hK' => by simp at hK'; subst hK'; exact hfK_comp C,
          Or.inl ⟨hDeven, rfl, fun K' hK' => by simp at hK'; subst hK'; exact hC0⟩⟩
      · push Not at hex0
        let L := Small.attach.toList.map fK
        have hdisj_f : ∀ C₁ C₂ : {C // C ∈ Small}, C₁ ≠ C₂ → Disjoint (fK C₁) (fK C₂) := fun C₁ C₂ hne =>
          Disjoint.mono (hfK_sub C₁) (hfK_sub C₂)
            (hCs_disj (Finset.mem_filter.mp C₁.2).1 (Finset.mem_filter.mp C₂.2).1 (fun h => hne (Subtype.ext h)))
        have hf_inj : Function.Injective fK := fun C₁ C₂ heq => by
          by_contra hne
          have hd := hdisj_f C₁ C₂ hne
          rw [heq, Finset.disjoint_self_iff_empty] at hd
          have hneK : (fK C₂).Nonempty := Finset.card_pos.mp (by rw [lovaszComp_card_eq (hfK_comp C₂)]; omega)
          exact hneK.ne_empty hd
        have hL_nodup : L.Nodup := (Finset.nodup_toList _).map hf_inj
        have hL_disj : L.Pairwise Disjoint :=
          List.pairwise_map.mpr ((Finset.nodup_toList _).imp_of_mem (fun {a b} _ _ hne => hdisj_f a b hne))
        have hL_len : L.length = Small.card := by simp [L]
        refine ⟨L, hL_nodup, hL_disj, ?_, Or.inr (Or.inr ⟨hDeven, hSmall_count.2, by rw [hL_len]; exact hSmall_count.1,
          by omega, ?_⟩)⟩
        · intro K hK; rcases List.mem_map.mp hK with ⟨C, _, rfl⟩; exact hfK_comp C
        · intro K hK; rcases List.mem_map.mp hK with ⟨C, _, rfl⟩
          exact (hfK_b C).resolve_left (hex0 C)
  ·
    obtain ⟨hα_odd, hβ_even⟩ := hpar_orient.1 hDodd
    have hCS_odd : ∀ C ∈ Cs, Odd (crossEdges H C S).card := by
      intro C hC; rcases hCs_par C hC with ⟨r, hr⟩; rcases hβ_even with ⟨b, hb⟩
      rw [hb] at hr; have hmul : (b + b) * C.card = 2 * (b * C.card) := by ring
      rw [hmul] at hr; exact ⟨r - b * C.card, by omega⟩
    have hSmall_props : ∀ C ∈ Small,
        1 ≤ (crossEdges H C S).card ∧ (crossEdges H C T).card = 0 ∧ α * (crossEdges H C S).card < D := by
      intro C hC
      have hCmem := (Finset.mem_filter.mp hC).1
      have hwt : α * (crossEdges H C S).card + β * (crossEdges H C T).card < D := (Finset.mem_filter.mp hC).2
      have hCS1 : 1 ≤ (crossEdges H C S).card := by rcases hCS_odd C hCmem with ⟨r, hr⟩; omega
      have hCT0 : (crossEdges H C T).card = 0 := by
        by_contra hne
        have h1 : α ≤ α * (crossEdges H C S).card := Nat.le_mul_of_pos_right α hCS1
        have h2 : β ≤ β * (crossEdges H C T).card := Nat.le_mul_of_pos_right β (by omega)
        omega
      rw [hCT0, mul_zero, add_zero] at hwt
      exact ⟨hCS1, hCT0, hwt⟩
    have hSmall_count : D ≤ β * Small.card := by
      have hsum_wt_ub : ((∑ C ∈ Cs, wt C : ℕ) : ℤ) ≤ (D : ℤ) * ((Cs.card : ℤ) - 1) := by
        have h1 : ∑ C ∈ Cs, wt C ≤ α * (crossEdges H S Y).card + β * (crossEdges H T Y).card := by
          dsimp only [wt]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          have h1' := Nat.mul_le_mul_left α hsum_CS
          have h2' := Nat.mul_le_mul_left β hsum_CT
          omega
        have h1z : ((∑ C ∈ Cs, wt C : ℕ) : ℤ) ≤ (α : ℤ) * (crossEdges H S Y).card + (β : ℤ) * (crossEdges H T Y).card := by
          exact_mod_cast h1
        have hD0 : (0 : ℤ) ≤ (D : ℤ) := Nat.cast_nonneg D
        rw [hsum] at hA_ineq
        nlinarith only [h1z, hA_ineq, hA_le, hD0]
      have hsum_wt_lb : α * Small.card + D * (Cs.card - Small.card) ≤ ∑ C ∈ Cs, wt C := by
        have hsplit : ∑ C ∈ Cs, wt C = ∑ C ∈ Small, wt C + ∑ C ∈ Cs \ Small, wt C := by
          rw [add_comm, Finset.sum_sdiff (Finset.filter_subset _ _)]
        have h1 : α * Small.card ≤ ∑ C ∈ Small, wt C := by
          calc α * Small.card = ∑ _C ∈ Small, α := by simp [mul_comm]
            _ ≤ ∑ C ∈ Small, wt C := Finset.sum_le_sum (fun C hC => by
                have ⟨hCS1, hCT0, _⟩ := hSmall_props C hC
                dsimp only [wt]; rw [hCT0, mul_zero, add_zero]
                exact Nat.le_mul_of_pos_right α hCS1)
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
      have hsum_wt_lb_z : (α : ℤ) * (Small.card : ℤ) + (D : ℤ) * ((Cs.card : ℤ) - (Small.card : ℤ)) ≤ ((∑ C ∈ Cs, wt C : ℕ) : ℤ) := by
        have hz : ((α * Small.card + D * (Cs.card - Small.card) : ℕ) : ℤ) ≤ ((∑ C ∈ Cs, wt C : ℕ) : ℤ) := by exact_mod_cast hsum_wt_lb
        zify [hsub_le] at hz; simpa [Nat.cast_sum] using hz
      have hDeq : (D : ℤ) = (α : ℤ) + (β : ℤ) := by exact_mod_cast hsum.symm
      have hres : (D : ℤ) ≤ (β : ℤ) * (Small.card : ℤ) := by nlinarith only [hsum_wt_ub, hsum_wt_lb_z, hDeq]
      exact_mod_cast hres
    have hSmall_ge2 : 2 ≤ Small.card := by
      by_contra hlt; push Not at hlt
      have : Small.card ≤ 1 := by omega
      have : β * Small.card ≤ β := by simpa using Nat.mul_le_mul_left β this
      omega
    have hpick : ∀ C : {C // C ∈ Small}, ∃ K : Finset (Fin N), K ⊆ C.1 ∧
        LovaszComp G D α β K ∧ 1 ≤ bdryDef G D K := by
      rintro ⟨C, hC⟩
      have hCmem := (Finset.mem_filter.mp hC).1
      have ⟨_, hCT0, hαCS⟩ := hSmall_props C hC
      obtain ⟨K, hKC, hKne, hKconn, hKclosed, hKpar⟩ := exists_conn_odd_subcomp H C S β (hCs_par C hCmem)
      have hKT0 : (crossEdges H K T).card = 0 :=
        Nat.eq_zero_of_le_zero (hCT0 ▸ Finset.card_le_card (fun ⟨u, w⟩ hp => by
          simp only [crossEdges, mem_filter, mem_product] at hp ⊢; exact ⟨⟨hKC hp.1.1, hp.1.2⟩, hp.2⟩))
      have hKS_le : (crossEdges H K S).card ≤ (crossEdges H C S).card :=
        Finset.card_le_card (fun ⟨u, w⟩ hp => by
          simp only [crossEdges, mem_filter, mem_product] at hp ⊢; exact ⟨⟨hKC hp.1.1, hp.1.2⟩, hp.2⟩)
      have hb_eq : bdryDef G D K = (crossEdges H K S).card := by
        rw [hbdry_sub C hCmem K hKC hKclosed, hKT0, add_zero]
      have hab_lt : α * bdryDef G D K < D := lt_of_le_of_lt (by rw [hb_eq]; exact Nat.mul_le_mul_left α hKS_le) hαCS
      have hb_lt : bdryDef G D K < D := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hα) hab_lt
      have hb_odd : Odd (bdryDef G D K) := by
        rw [hb_eq]; rcases hKpar with ⟨r, hr⟩; rcases hβ_even with ⟨b, hb⟩
        rw [hb] at hr; have hmul : (b + b) * K.card = 2 * (b * K.card) := by ring
        rw [hmul] at hr; exact ⟨r - b * K.card, by omega⟩
      have hb_pos : 1 ≤ bdryDef G D K := by rcases hb_odd with ⟨r, hr⟩; omega
      have hKdegG : ∀ v ∈ K, G.degree v = D := fun v hv => (hdeg_eq_G v (by rw [← hsum]; exact hCs_deg C hCmem v (hKC hv))).1
      have hdegIn_le : ∀ v ∈ K, degIn G K v ≤ D := fun v hv => by
        have : degIn G K v ≤ G.degree v := by
          rw [← G.card_neighborFinset_eq_degree]; unfold degIn
          exact Finset.card_le_card (fun w hw => by rw [mem_neighborFinset]; exact (Finset.mem_filter.mp hw).2)
        rw [hKdegG v hv] at this; exact this
      have hpar_K := (deficit_parity G D K hdegIn_le).1
      have hble_K := (deficit_parity G D K hdegIn_le).2
      change Even (D * K.card - bdryDef G D K) at hpar_K
      change bdryDef G D K ≤ D * K.card at hble_K
      have hKodd : Odd K.card := by
        rcases hDodd with ⟨d, hd⟩; rcases hb_odd with ⟨r, hr⟩; rcases hpar_K with ⟨q, hq⟩
        by_contra hnot; rcases Nat.not_odd_iff_even.mp hnot with ⟨t, ht⟩
        have hmul : D * K.card = 2 * ((2 * d + 1) * t) := by rw [hd, ht]; ring
        rw [hmul, hr] at hq hble_K; omega
      have hKge1 : D + 1 ≤ K.card := card_ge_succ_of_deficit_lt G D K hKne hdegIn_le hb_lt
      have hKge2 : D + 2 ≤ K.card := by
        rcases hDodd with ⟨d, hd⟩; rcases hKodd with ⟨t, ht⟩; omega
      have hcomp := mk_comp C hCmem K hKC hKne hKconn hKclosed hKodd (fun _ => hKge2) hab_lt hb_lt
      exact ⟨K, hKC, hcomp, hb_pos⟩
    choose fK hfK_sub hfK_comp hfK_b using hpick
    let L := Small.attach.toList.map fK
    have hdisj_f : ∀ C₁ C₂ : {C // C ∈ Small}, C₁ ≠ C₂ → Disjoint (fK C₁) (fK C₂) := fun C₁ C₂ hne =>
      Disjoint.mono (hfK_sub C₁) (hfK_sub C₂)
        (hCs_disj (Finset.mem_filter.mp C₁.2).1 (Finset.mem_filter.mp C₂.2).1 (fun h => hne (Subtype.ext h)))
    have hf_inj : Function.Injective fK := fun C₁ C₂ heq => by
      by_contra hne
      have hd := hdisj_f C₁ C₂ hne
      rw [heq, Finset.disjoint_self_iff_empty] at hd
      have hneK : (fK C₂).Nonempty := Finset.card_pos.mp (by rw [lovaszComp_card_eq (hfK_comp C₂)]; omega)
      exact hneK.ne_empty hd
    have hL_nodup : L.Nodup := (Finset.nodup_toList _).map hf_inj
    have hL_disj : L.Pairwise Disjoint :=
      List.pairwise_map.mpr ((Finset.nodup_toList _).imp_of_mem (fun {a b} _ _ hne => hdisj_f a b hne))
    have hL_len : L.length = Small.card := by simp [L]
    refine ⟨L, hL_nodup, hL_disj, ?_, Or.inr (Or.inl ⟨hDodd, by rw [hL_len]; exact hSmall_count, by omega, ?_⟩)⟩
    · intro K hK; rcases List.mem_map.mp hK with ⟨C, _, rfl⟩; exact hfK_comp C
    · intro K hK; rcases List.mem_map.mp hK with ⟨C, _, rfl⟩; exact hfK_b C
theorem tauAB_delIntEdges_drop_b_le_one {N : ℕ} {G : SimpleGraph (Fin N)} {D α β : ℕ}
    {K : Finset (Fin N)} (_hsum : α + β = D) (hK : LovaszComp G D α β K) (hb1 : bdryDef G D K ≤ 1) :
    tauAB G α β ≤ tauAB (delIntEdges G K) α β + 1 := by
  obtain ⟨U, ⟨R', hR'le, hR'deg, hB'deg⟩, hUcard⟩ := exists_min_tauAB (delIntEdges G K) α β
  have hdegIn_le : ∀ v ∈ K, degIn G K v ≤ D := fun v hv => by
    have : degIn G K v ≤ G.degree v := by
      rw [← G.card_neighborFinset_eq_degree]; unfold degIn
      exact Finset.card_le_card (fun w hw => by rw [mem_neighborFinset]; exact (Finset.mem_filter.mp hw).2)
    rw [hK.hdeg_G v hv] at this; exact this
  have hex_v0 : ∃ v₀ ∈ K, HasABColoring (deleteVertsEdges (inducedOn G K) {v₀}) α β ∧
      ∀ v ∈ K, v ≠ v₀ → degIn G K v = D := by
    by_cases hb0 : bdryDef G D K = 0
    · obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by rw [lovaszComp_card_eq hK]; omega : 0 < K.card)
      refine ⟨v₀, hv₀, hK.hcol_b0 hb0 v₀ hv₀, fun v hv _ => ?_⟩
      have h0 : D - degIn G K v ≤ bdryDef G D K :=
        Finset.single_le_sum (f := fun x => D - degIn G K x) (fun _ _ => Nat.zero_le _) hv
      have := hdegIn_le v hv; omega
    · have hb_eq1 : bdryDef G D K = 1 := by omega
      have hex : ∃ v₀ ∈ K, degIn G K v₀ < D := by
        by_contra hall; push Not at hall
        have : bdryDef G D K = 0 := Finset.sum_eq_zero (fun v hv => by have := hall v hv; omega)
        omega
      obtain ⟨v₀, hv₀, hv₀_lt⟩ := hex
      refine ⟨v₀, hv₀, hasABColoring_mono (deleteVertsEdges_le _ _) (hK.hcol_bpos (by omega)), fun v hv hne => ?_⟩
      have hpair : (D - degIn G K v₀) + (D - degIn G K v) ≤ bdryDef G D K := by
        unfold bdryDef
        have hsub : ({v₀, v} : Finset (Fin N)) ⊆ K := by intro x hx; simp at hx; rcases hx with rfl | rfl; exact hv₀; exact hv
        have := Finset.sum_le_sum_of_subset (f := fun x => D - degIn G K x) hsub
        rwa [Finset.sum_pair hne.symm] at this
      have := hdegIn_le v hv; omega
  obtain ⟨v₀, hv₀K, ⟨RK, hRKle, hRKdeg, hBKdeg⟩, hother_full⟩ := hex_v0
  have hno_cross : ∀ v ∈ K, v ≠ v₀ → ∀ w : Fin N, G.Adj v w → w ∈ K := by
    intro v hv hne w hadj
    have hfull := hother_full v hv hne
    have hsub : K.filter (G.Adj v) ⊆ G.neighborFinset v := fun z hz => by
      rw [mem_neighborFinset]; exact (Finset.mem_filter.mp hz).2
    have heq : K.filter (G.Adj v) = G.neighborFinset v := Finset.eq_of_subset_of_card_le hsub (by
      rw [G.card_neighborFinset_eq_degree, hK.hdeg_G v hv]; exact hfull.symm.le)
    have hw_nb : w ∈ K.filter (G.Adj v) := by rw [heq, mem_neighborFinset]; exact hadj
    exact (Finset.mem_filter.mp hw_nb).1
  set U' := insert v₀ U
  let G' := deleteVertsEdges G U'
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => G'.Adj x y ∧ (RK.Adj x y ∨ R'.Adj x y)
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.imp (fun a => a.symm) (fun b => b.symm)⟩⟩
      loopless := ⟨fun x ⟨h1, _⟩ => G'.loopless.irrefl x h1⟩ }
  have hRle : R ≤ G' := fun _ _ h => h.1
  have hcol : HasABColoring G' α β := by
    refine ⟨R, hRle, fun v => ?_, fun v => ?_⟩
    · by_cases hvK : v ∈ K
      · by_cases hv0 : v = v₀
        · subst hv0
          have h0 : R.degree v = 0 := by
            rw [← R.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro w hw; rw [mem_neighborFinset] at hw; exact hw.1.2.1 (Finset.mem_insert_self _ _)
          omega
        · have hsub : R.neighborFinset v ⊆ RK.neighborFinset v := fun w hw => by
            rw [mem_neighborFinset] at hw ⊢
            rcases hw.2 with h1 | h2
            · exact h1
            · exfalso
              have hwK := hno_cross v hvK hv0 w hw.1.1
              have hdel := (hR'le h2).1
              rw [delIntEdges_adj] at hdel; exact hdel.2 ⟨hvK, hwK⟩
          rw [← R.card_neighborFinset_eq_degree]
          exact le_trans (Finset.card_le_card hsub) (by rw [RK.card_neighborFinset_eq_degree]; exact hRKdeg v)
      · have hsub : R.neighborFinset v ⊆ R'.neighborFinset v := fun w hw => by
          rw [mem_neighborFinset] at hw ⊢
          rcases hw.2 with h1 | h2
          · exfalso; exact hvK (hRKle h1).1.1
          · exact h2
        rw [← R.card_neighborFinset_eq_degree]
        exact le_trans (Finset.card_le_card hsub) (by rw [R'.card_neighborFinset_eq_degree]; exact hR'deg v)
    · by_cases hvK : v ∈ K
      · by_cases hv0 : v = v₀
        · subst hv0
          have h0 : (G' \ R).degree v = 0 := by
            rw [← (G' \ R).card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro w hw; rw [mem_neighborFinset, sdiff_adj] at hw; exact hw.1.2.1 (Finset.mem_insert_self _ _)
          omega
        · have hsub : (G' \ R).neighborFinset v ⊆ (deleteVertsEdges (inducedOn G K) {v₀} \ RK).neighborFinset v := fun w hw => by
            rw [mem_neighborFinset, sdiff_adj] at hw ⊢
            have hwK := hno_cross v hvK hv0 w hw.1.1
            have hw0 : w ≠ v₀ := fun h => hw.1.2.2 (by rw [h]; exact Finset.mem_insert_self _ _)
            exact ⟨⟨⟨hvK, hwK, hw.1.1⟩, by simp [hv0], by simp [hw0]⟩, fun hRK => hw.2 ⟨hw.1, Or.inl hRK⟩⟩
          rw [← (G' \ R).card_neighborFinset_eq_degree]
          exact le_trans (Finset.card_le_card hsub)
            (by rw [(deleteVertsEdges (inducedOn G K) {v₀} \ RK).card_neighborFinset_eq_degree]; exact hBKdeg v)
      · have hsub : (G' \ R).neighborFinset v ⊆ (deleteVertsEdges (delIntEdges G K) U \ R').neighborFinset v := fun w hw => by
          rw [mem_neighborFinset, sdiff_adj] at hw ⊢
          have hvU : v ∉ U := fun h => hw.1.2.1 (Finset.mem_insert_of_mem h)
          have hwU : w ∉ U := fun h => hw.1.2.2 (Finset.mem_insert_of_mem h)
          refine ⟨⟨?_, hvU, hwU⟩, fun hR' => hw.2 ⟨hw.1, Or.inr hR'⟩⟩
          rw [delIntEdges_adj]; exact ⟨hw.1.1, fun h => hvK h.1⟩
        rw [← (G' \ R).card_neighborFinset_eq_degree]
        exact le_trans (Finset.card_le_card hsub)
          (by rw [(deleteVertsEdges (delIntEdges G K) U \ R').card_neighborFinset_eq_degree]; exact hB'deg v)
  have hle := tauAB_le_of_coloring hcol
  have hcard : U'.card ≤ U.card + 1 := Finset.card_insert_le v₀ U
  rw [hUcard] at hcard; exact le_trans hle hcard
theorem tauAB_delIntEdges_drop_usd {N : ℕ} {G : SimpleGraph (Fin N)} {D : ℕ} (hD : 4 ≤ D)
    {K : Finset (Fin N)} (hK : LovaszComp G D 1 (D - 1) K) :
    tauAB G 1 (D - 1) ≤ tauAB (delIntEdges G K) 1 (D - 1) + (D - bdryDef G D K) / 2 + ((K.card - 1) / 2 - domNumOn G K) ∧
    (D = 4 → tauAB G 1 (D - 1) ≤ tauAB (delIntEdges G K) 1 (D - 1) + ((K.card - 1) / 2 - domNumOn G K)) := by
  obtain ⟨U, ⟨R', hR'le, hR'deg, hB'deg⟩, hUcard⟩ := exists_min_tauAB (delIntEdges G K) 1 (D - 1)
  let R_bdry : Finset (Fin N) := (K \ U).filter (fun v => ∃ w : Fin N, R'.Adj v w)
  have hRK : R_bdry ⊆ K := Finset.Subset.trans (Finset.filter_subset _ _) Finset.sdiff_subset
  have hR_lt : ∀ v ∈ R_bdry, degIn G K v < D := by
    intro v hv
    have hvK : v ∈ K := hRK hv
    obtain ⟨w, hwR'⟩ := (Finset.mem_filter.mp hv).2
    have hdel := (hR'le hwR').1
    rw [delIntEdges_adj] at hdel
    have hw_notK : w ∉ K := fun hwK => hdel.2 ⟨hvK, hwK⟩
    have hsub : K.filter (G.Adj v) ⊆ (G.neighborFinset v).erase w := fun z hz => by
      rcases Finset.mem_filter.mp hz with ⟨hzK, hadj⟩
      exact Finset.mem_erase.mpr ⟨fun h => hw_notK (h ▸ hzK), (mem_neighborFinset _ _ _).mpr hadj⟩
    have hle := Finset.card_le_card hsub
    have hw_nb : w ∈ G.neighborFinset v := (mem_neighborFinset _ _ _).mpr hdel.1
    rw [Finset.card_erase_of_mem hw_nb, G.card_neighborFinset_eq_degree, hK.hdeg_G v hvK] at hle
    change (K.filter (G.Adj v)).card < D; omega
  set H₁ := inducedOn G (K \ R_bdry)
  obtain ⟨M_K, hMKle, hMKdeg, hMKcard⟩ := hasMatchingOfSize_matchingNum H₁
  let U_unm : Finset (Fin N) := (K \ R_bdry).filter (fun v => M_K.degree v = 0)
  have hUnm_card : U_unm.card = (K \ R_bdry).card - 2 * matchingNum H₁ := by
    have hdeg_out : ∀ v ∉ K \ R_bdry, M_K.degree v = 0 := fun v hv => by
      rw [← M_K.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw; rw [mem_neighborFinset] at hw; exact hv (hMKle hw).1
    have hhand := M_K.sum_degrees_eq_twice_card_edges
    have hMcard' : M_K.edgeFinset.card = matchingNum H₁ := by
      rw [← Set.ncard_coe_finset, coe_edgeFinset]; exact hMKcard
    rw [hMcard', ← Finset.sum_subset (Finset.subset_univ (K \ R_bdry)) (fun v _ hv => hdeg_out v hv)] at hhand
    have hsum1 : ∑ v ∈ K \ R_bdry, M_K.degree v = ((K \ R_bdry).filter (fun v => M_K.degree v ≠ 0)).card := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun v => M_K.degree v ≠ 0) (K \ R_bdry))
        (fun v hv hnot => by simp only [Finset.mem_filter, hv, true_and, not_not] at hnot; exact hnot)]
      calc ∑ v ∈ (K \ R_bdry).filter (fun v => M_K.degree v ≠ 0), M_K.degree v
          = ∑ _v ∈ (K \ R_bdry).filter (fun v => M_K.degree v ≠ 0), 1 := Finset.sum_congr rfl (fun v hv => by
              have := hMKdeg v; have := (Finset.mem_filter.mp hv).2; omega)
        _ = _ := by simp
    have hpart := Finset.card_filter_add_card_filter_not (s := K \ R_bdry) (fun v => M_K.degree v = 0)
    change U_unm.card + ((K \ R_bdry).filter (fun v => M_K.degree v ≠ 0)).card = (K \ R_bdry).card at hpart
    omega
  set U' := U ∪ U_unm
  let G' := deleteVertsEdges G U'
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => G'.Adj x y ∧ (R'.Adj x y ∨ M_K.Adj x y)
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.imp (fun a => a.symm) (fun b => b.symm)⟩⟩
      loopless := ⟨fun x ⟨h1, _⟩ => G'.loopless.irrefl x h1⟩ }
  have hcol : HasABColoring G' 1 (D - 1) := by
    refine ⟨R, fun _ _ h => h.1, fun v => ?_, fun v => ?_⟩
    ·
      by_cases hvK : v ∈ K
      · by_cases hvU : v ∈ U
        · have h0 : R.degree v = 0 := by
            rw [← R.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro w hw; rw [mem_neighborFinset] at hw; exact hw.1.2.1 (Finset.mem_union_left _ hvU)
          omega
        · by_cases hvR : v ∈ R_bdry
          ·
            have hsub : R.neighborFinset v ⊆ R'.neighborFinset v := fun w hw => by
              rw [mem_neighborFinset] at hw ⊢
              rcases hw.2 with h1 | h2
              · exact h1
              · exfalso; exact (Finset.mem_sdiff.mp (hMKle h2).1).2 hvR
            rw [← R.card_neighborFinset_eq_degree]
            exact le_trans (Finset.card_le_card hsub) (by rw [R'.card_neighborFinset_eq_degree]; exact hR'deg v)
          ·
            have hsub : R.neighborFinset v ⊆ M_K.neighborFinset v := fun w hw => by
              rw [mem_neighborFinset] at hw ⊢
              rcases hw.2 with h1 | h2
              · exfalso; exact hvR (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hvK, hvU⟩, ⟨w, h1⟩⟩)
              · exact h2
            rw [← R.card_neighborFinset_eq_degree]
            exact le_trans (Finset.card_le_card hsub) (by rw [M_K.card_neighborFinset_eq_degree]; exact hMKdeg v)
      ·
        have hsub : R.neighborFinset v ⊆ R'.neighborFinset v := fun w hw => by
          rw [mem_neighborFinset] at hw ⊢
          rcases hw.2 with h1 | h2
          · exact h1
          · exfalso; exact hvK (Finset.mem_sdiff.mp (hMKle h2).1).1
        rw [← R.card_neighborFinset_eq_degree]
        exact le_trans (Finset.card_le_card hsub) (by rw [R'.card_neighborFinset_eq_degree]; exact hR'deg v)
    ·
      by_cases hvU' : v ∈ U'
      · have h0 : (G' \ R).degree v = 0 := by
          rw [← (G' \ R).card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw; rw [mem_neighborFinset, sdiff_adj] at hw; exact hw.1.2.1 hvU'
        omega
      · have hvU : v ∉ U := fun h => hvU' (Finset.mem_union_left _ h)
        have hvUnm : v ∉ U_unm := fun h => hvU' (Finset.mem_union_right _ h)
        by_cases hvK : v ∈ K
        ·
          have hdeg_split : R.degree v + (G' \ R).degree v = G'.degree v := by
            rw [← R.card_neighborFinset_eq_degree, ← (G' \ R).card_neighborFinset_eq_degree, ← G'.card_neighborFinset_eq_degree]
            have hunion : R.neighborFinset v ∪ (G' \ R).neighborFinset v = G'.neighborFinset v := by
              ext w; simp only [Finset.mem_union, mem_neighborFinset, sdiff_adj]
              constructor
              · rintro (h | ⟨h, _⟩); exact h.1; exact h
              · intro h; by_cases hR : R.Adj v w; exact Or.inl hR; exact Or.inr ⟨h, hR⟩
            have hdisj : Disjoint (R.neighborFinset v) ((G' \ R).neighborFinset v) := by
              rw [Finset.disjoint_left]; intro w h1 h2
              rw [mem_neighborFinset] at h1; rw [mem_neighborFinset, sdiff_adj] at h2; exact h2.2 h1
            rw [← Finset.card_union_of_disjoint hdisj, hunion]
          have hG'le : G'.degree v ≤ D := by rw [← hK.hdeg_G v hvK]; exact deleteVertsEdges_degree_le G U' v
          by_cases hvR : v ∈ R_bdry
          ·
            obtain ⟨w, hwR'⟩ := (Finset.mem_filter.mp hvR).2
            have hwG : G.Adj v w := (hR'le hwR').1.1
            have hw_notU : w ∉ U := (hR'le hwR').2.2
            have hw_notK : w ∉ K := fun hwK => (delIntEdges_adj G K v w).mp (hR'le hwR').1 |>.2 ⟨hvK, hwK⟩
            have hw_notU' : w ∉ U' := fun h => by
              rcases Finset.mem_union.mp h with h1 | h2
              · exact hw_notU h1
              · exact hw_notK (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).1
            have hRpos : 1 ≤ R.degree v := by
              rw [← R.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset _ _ _).mpr ⟨⟨hwG, hvU', hw_notU'⟩, Or.inl hwR'⟩⟩
            omega
          ·
            have hvKR : v ∈ K \ R_bdry := Finset.mem_sdiff.mpr ⟨hvK, hvR⟩
            have hMpos : 0 < M_K.degree v := by
              by_contra h0; push Not at h0
              exact hvUnm (Finset.mem_filter.mpr ⟨hvKR, by omega⟩)
            obtain ⟨w, hwM⟩ := Finset.card_pos.mp (by rwa [M_K.card_neighborFinset_eq_degree])
            rw [mem_neighborFinset] at hwM
            have hwG : G.Adj v w := (hMKle hwM).2.2
            have hw_notUnm : w ∉ U_unm := fun h => by
              have h0 := (Finset.mem_filter.mp h).2
              have hpos : 0 < M_K.degree w := by
                rw [← M_K.card_neighborFinset_eq_degree]
                exact Finset.card_pos.mpr ⟨v, (mem_neighborFinset _ _ _).mpr hwM.symm⟩
              omega
            by_cases hwU : w ∈ U
            ·
              have hsub : G'.neighborFinset v ⊆ (G.neighborFinset v).erase w := fun z hz => by
                rw [mem_neighborFinset] at hz
                refine Finset.mem_erase.mpr ⟨fun h => hz.2.2 (h ▸ Finset.mem_union_left _ hwU),
                  (mem_neighborFinset _ _ _).mpr hz.1⟩
              have hle := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem ((mem_neighborFinset _ _ _).mpr hwG),
                  G.card_neighborFinset_eq_degree, hK.hdeg_G v hvK, G'.card_neighborFinset_eq_degree] at hle
              omega
            ·
              have hw_notU' : w ∉ U' := fun h => (Finset.mem_union.mp h).elim hwU hw_notUnm
              have hRpos : 1 ≤ R.degree v := by
                rw [← R.card_neighborFinset_eq_degree]
                exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset _ _ _).mpr ⟨⟨hwG, hvU', hw_notU'⟩, Or.inr hwM⟩⟩
              omega
        ·
          have hsub : (G' \ R).neighborFinset v ⊆ (deleteVertsEdges (delIntEdges G K) U \ R').neighborFinset v := fun w hw => by
            rw [mem_neighborFinset, sdiff_adj] at hw ⊢
            have hwU : w ∉ U := fun h => hw.1.2.2 (Finset.mem_union_left _ h)
            refine ⟨⟨?_, hvU, hwU⟩, fun hR' => hw.2 ⟨hw.1, Or.inl hR'⟩⟩
            rw [delIntEdges_adj]; exact ⟨hw.1.1, fun h => hvK h.1⟩
          rw [← (G' \ R).card_neighborFinset_eq_degree]
          exact le_trans (Finset.card_le_card hsub)
            (by rw [(deleteVertsEdges (delIntEdges G K) U \ R').card_neighborFinset_eq_degree]; exact hB'deg v)
  have htau_le : tauAB G 1 (D - 1) ≤ tauAB (delIntEdges G K) 1 (D - 1) + ((K \ R_bdry).card - 2 * matchingNum H₁) := by
    calc tauAB G 1 (D - 1) ≤ U'.card := tauAB_le_of_coloring hcol
      _ ≤ U.card + U_unm.card := Finset.card_union_le U U_unm
      _ = tauAB (delIntEdges G K) 1 (D - 1) + ((K \ R_bdry).card - 2 * matchingNum H₁) := by rw [hUcard, hUnm_card]
  have hdegIn_le : ∀ v ∈ K, degIn G K v ≤ D := fun v hv => by
    have : degIn G K v ≤ G.degree v := by
      rw [← G.card_neighborFinset_eq_degree]; unfold degIn
      exact Finset.card_le_card (fun w hw => by rw [mem_neighborFinset]; exact (Finset.mem_filter.mp hw).2)
    rw [hK.hdeg_G v hv] at this; exact this
  have husd := usd_general G K R_bdry D ((K.card - 1) / 2) (bdryDef G D K) hD (lovaszComp_card_eq hK)
    hK.hconn hdegIn_le rfl (by have := hK.hb_le; omega) hRK hR_lt
  change (K \ R_bdry).card - 2 * matchingNum H₁ ≤ (D - bdryDef G D K) / 2 + ((K.card - 1) / 2 - domNumOn G K) at husd
  refine ⟨by omega, fun hD4 => ?_⟩
  subst hD4
  have husd4 := usd_D4 G K R_bdry ((K.card - 1) / 2) (bdryDef G 4 K) (lovaszComp_card_eq hK)
    hK.hconn hdegIn_le rfl (by have := hK.hb_le; omega) hRK hR_lt
  change (K \ R_bdry).card - 2 * matchingNum H₁ ≤ (K.card - 1) / 2 - domNumOn G K at husd4
  omega
def LovaszExtractionReserve {N : ℕ} (G : SimpleGraph (Fin N)) (D α β : ℕ)
    (Ks : List (Finset (Fin N))) : Prop :=
  3 ≤ α → 5 ≤ D → ∃ L : List (Finset (Fin N)), L.Sublist Ks ∧
    HasABColoring (delIntEdgesList G L) α β ∧
    (L.map (fun K => max 1 (bdryDef G D K))).sum + (D - 1) / 3 ≤
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
def LovaszExtractionOmitReserve {N : ℕ} (G : SimpleGraph (Fin N)) (D α β : ℕ)
    (Ks : List (Finset (Fin N))) : Prop :=
  3 ≤ α → 5 ≤ D → ∃ L : List (Finset (Fin N)), L.Sublist Ks ∧
    HasABColoring (delIntEdgesList G L) α β ∧
    (L.map (fun K => max 1 (bdryDef G D K))).sum + (D - 1) / 3 ≤
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum ∧
    (∀ J ∈ Ks, 2 ≤ Ks.length →
      (L.map (fun K => max 1 (bdryDef G D K))).sum + (D - bdryDef G D J) / 2 ≤
        (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum) ∧
    (L.length < Ks.length ∨ ∀ K ∈ Ks, bdryDef G D K = 0)
private theorem third_bdry_lt {N : ℕ} {G : SimpleGraph (Fin N)} {D α β : ℕ}
    {K : Finset (Fin N)} (hα : 3 ≤ α) (hK : LovaszComp G D α β K) :
    3 * bdryDef G D K < D :=
  (Nat.mul_le_mul_right _ hα).trans_lt hK.hab_lt
private theorem reserve_charge_le_credit {D b : ℕ} (hD : 5 ≤ D) (hb : 3 * b < D) :
    max 1 b ≤ (D - b) / 2 := by omega
private theorem reserve_le_credit {D b : ℕ} (hb : 3 * b < D) :
    (D - 1) / 3 ≤ (D - b) / 2 := by omega
private theorem reserve_after_zero {D : ℕ} (hD : 5 ≤ D) : 1 + (D - 1) / 3 ≤ D / 2 := by omega
set_option maxHeartbeats 350000 in
theorem iterated_lovasz_extraction_with_omit_reserve {N : ℕ} (G : SimpleGraph (Fin N)) (D α β : ℕ)
    (hD : 3 ≤ D) (hα : 1 ≤ α) (hβ : 1 ≤ β) (hsum : α + β = D)
    (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    (hnoCol : ¬ HasABColoring G α β)
    (hpar_orient : (Odd D → Odd α ∧ Even β) ∧ (Even D → Odd α ∧ Odd β ∧ α ≤ β)) :
    ∃ Ks : List (Finset (Fin N)),
      LovaszExtractionOmitReserve G D α β Ks ∧
      Ks.Nodup ∧
      Ks.Pairwise Disjoint ∧
      Ks ≠ [] ∧
      (∀ K ∈ Ks, LovaszComp G D α β K) ∧
      HasABColoring (delIntEdgesList G Ks) α β ∧
      let w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
      let b_tot := (Ks.map (bdryDef G D)).sum
      let e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
      let γ_tot := (Ks.map (domNumOn G)).sum
      G.edgeSet.ncard = D * w_tot + e_const + (delIntEdgesList G Ks).edgeSet.ncard ∧
      (∀ K ∈ Ks, ∀ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K) ∧
      (α = 1 ∧ β = D - 1 → tauAB G 1 (D - 1) + 1 ≤ e_const + (w_tot - γ_tot)) ∧
      (D = 4 ∧ α = 1 ∧ β = 3 → tauAB G 1 3 ≤ w_tot - γ_tot ∧ 5 * γ_tot ≤ 2 * (2 * w_tot + Ks.length) + b_tot) ∧
      (D = 3 ∧ α = 1 ∧ β = 2 → tauAB G 1 2 + 1 ≤ Ks.length ∧ e_const = Ks.length) ∧
      (b_tot = 0 → tauAB G α β ≤ Ks.length) ∧
      (1 ≤ b_tot → 2 ≤ Ks.length ∧ (Odd D → D ≤ β * Ks.length) ∧ (Even D → α < β ∧ D ≤ (β - α) * Ks.length)) := by
  suffices hmain : ∀ m : ℕ, ∀ (G : SimpleGraph (Fin N)),
      G.edgeSet.ncard = m →
      (∀ v : Fin N, G.degree v ≤ D) →
      ¬ HasABColoring G α β →
      ∃ Ks : List (Finset (Fin N)),
        LovaszExtractionOmitReserve G D α β Ks ∧ Ks.Nodup ∧ Ks.Pairwise Disjoint ∧ Ks ≠ [] ∧
        (∀ K ∈ Ks, LovaszComp G D α β K) ∧
        HasABColoring (delIntEdgesList G Ks) α β ∧
        (∀ K ∈ Ks, ∀ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K) ∧
        (G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
          (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard) ∧
        (α = 1 ∧ β = D - 1 → tauAB G 1 (D - 1) + 1 ≤
          (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum +
            ((Ks.map (fun K => (K.card - 1) / 2)).sum - (Ks.map (domNumOn G)).sum)) ∧
        (D = 4 ∧ α = 1 ∧ β = 3 → tauAB G 1 3 ≤
            (Ks.map (fun K => (K.card - 1) / 2)).sum - (Ks.map (domNumOn G)).sum ∧
          5 * (Ks.map (domNumOn G)).sum ≤ 2 * (2 * (Ks.map (fun K => (K.card - 1) / 2)).sum + Ks.length) +
            (Ks.map (bdryDef G D)).sum) ∧
        (D = 3 ∧ α = 1 ∧ β = 2 → tauAB G 1 2 + 1 ≤ Ks.length ∧
          (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum = Ks.length) ∧
        ((Ks.map (bdryDef G D)).sum = 0 → tauAB G α β ≤ Ks.length) ∧
        (1 ≤ (Ks.map (bdryDef G D)).sum → 2 ≤ Ks.length ∧
          (Odd D → D ≤ β * Ks.length) ∧ (Even D → α < β ∧ D ≤ (β - α) * Ks.length)) by
    obtain ⟨Ks, hreserve, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hmain G.edgeSet.ncard G rfl hdeg hnoCol
    exact ⟨Ks, hreserve, h1, h2, h3, h4, h5, h7, h6, h8, h9, h10, h11, h12⟩
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro G hm hdegG hnoG
    have hstep_extract : ∃ Ks0 : List (Finset (Fin N)),
        Ks0.Nodup ∧ Ks0.Pairwise Disjoint ∧ (∀ K ∈ Ks0, LovaszComp G D α β K) ∧
        ((Even D ∧ Ks0.length = 1 ∧ ∀ K ∈ Ks0, bdryDef G D K = 0) ∨
         (Odd D ∧ D ≤ β * Ks0.length ∧ 2 ≤ Ks0.length ∧ (∀ K ∈ Ks0, 1 ≤ bdryDef G D K) ∧
           (∀ K : Finset (Fin N), LovaszComp G D α β K → 1 ≤ bdryDef G D K)) ∨
         (Even D ∧ α < β ∧ D ≤ (β - α) * Ks0.length ∧ 2 ≤ Ks0.length ∧ (∀ K ∈ Ks0, 2 ≤ bdryDef G D K) ∧
           (∀ K : Finset (Fin N), LovaszComp G D α β K → 1 ≤ bdryDef G D K))) := by
      by_cases hex0 : ∃ K : Finset (Fin N), LovaszComp G D α β K ∧ bdryDef G D K = 0
      · obtain ⟨K₀, hK₀, hb₀⟩ := hex0
        have hDev : Even D := by
          have := hK₀.hb_par; rw [hb₀, Nat.sub_zero] at this
          exact Nat.even_iff.mpr this
        exact ⟨[K₀], by simp, by simp, fun K hK => by simp at hK; subst hK; exact hK₀,
          Or.inl ⟨hDev, rfl, fun K hK => by simp at hK; subst hK; exact hb₀⟩⟩
      · push Not at hex0
        have hno0 : ∀ K : Finset (Fin N), LovaszComp G D α β K → 1 ≤ bdryDef G D K := fun K hK => by
          have := hex0 K hK; omega
        obtain ⟨Ks0, hnd, hd, hc, hk⟩ := lovasz_min_extract_small G D α β hD hα hβ hsum hdegG hnoG hpar_orient
        refine ⟨Ks0, hnd, hd, hc, ?_⟩
        rcases hk with ⟨_, h1, hb0⟩ | ⟨hDo, hcnt, h2, hbp⟩ | ⟨hDe, hlt, hcnt, h2, hbp⟩
        · exfalso
          rcases Ks0 with _ | ⟨K₀, _⟩
          · simp at h1
          · exact absurd (hb0 K₀ (by simp)) (hex0 K₀ (hc K₀ (by simp)))
        · exact Or.inr (Or.inl ⟨hDo, hcnt, h2, hbp, hno0⟩)
        · exact Or.inr (Or.inr ⟨hDe, hlt, hcnt, h2, hbp, hno0⟩)
    obtain ⟨Ks0, hKs0_nodup, hKs0_disj, hKs0_comp, hKs0_kind⟩ := hstep_extract
    have hKs0_ne : Ks0 ≠ [] := by
      rcases hKs0_kind with ⟨_, h1, _⟩ | ⟨_, _, h2, _, _⟩ | ⟨_, _, _, h2, _, _⟩
      · intro h; subst h; simp at h1
      · intro h; subst h; simp at h2
      · intro h; subst h; simp at h2
    rcases Ks0 with _ | ⟨K₁, Ks_tail⟩
    · exact absurd rfl hKs0_ne
    have hK₁_comp : LovaszComp G D α β K₁ := hKs0_comp K₁ (by simp)
    have hK₁_edges : (inducedOn G K₁).edgeSet.ncard = D * ((K₁.card - 1) / 2) + (D - bdryDef G D K₁) / 2 :=
      lovaszComp_edges hK₁_comp
    have hK₁_edges_pos : 1 ≤ (inducedOn G K₁).edgeSet.ncard := by
      have hec1 : 1 ≤ (D - bdryDef G D K₁) / 2 := by have := hK₁_comp.hb_le; have := hK₁_comp.hb_par; omega
      rw [hK₁_edges]; omega
    set G₁ := delIntEdges G K₁
    have hG₁_edges : G₁.edgeSet.ncard + (inducedOn G K₁).edgeSet.ncard = G.edgeSet.ncard :=
      delIntEdges_edges G K₁
    have hG₁_deg : ∀ v : Fin N, G₁.degree v ≤ D := fun v => by
      by_cases hv : v ∈ K₁
      · have hsp : G₁.degree v + degIn G K₁ v = G.degree v := delIntEdges_degree_inside G K₁ v hv
        rw [hK₁_comp.hdeg_G v hv] at hsp; omega
      · rw [delIntEdges_degree_outside G K₁ v hv]; exact hdegG v
    have hG₁_deg_K₁ : ∀ v ∈ K₁, G₁.degree v ≤ bdryDef G D K₁ := fun v hv => by
      have hsp : G₁.degree v + degIn G K₁ v = G.degree v := delIntEdges_degree_inside G K₁ v hv
      rw [hK₁_comp.hdeg_G v hv] at hsp
      have hle : D - degIn G K₁ v ≤ bdryDef G D K₁ :=
        Finset.single_le_sum (f := fun x => D - degIn G K₁ x) (fun _ _ => Nat.zero_le _) hv
      omega
    have hdom_le_w : ∀ K : Finset (Fin N), LovaszComp G D α β K →
        domNumOn G K ≤ (K.card - 1) / 2 ∧
        (4 ≤ D → domNumOn G K + (D - 2) / 2 ≤ (K.card - 1) / 2) ∧
        (D = 4 → 5 * domNumOn G K ≤ 2 * K.card + bdryDef G D K) := by
      intro K hK
      have hdegIn_le : ∀ v ∈ K, degIn G K v ≤ D := fun v hv => by
        have : degIn G K v ≤ G.degree v := by
          rw [← G.card_neighborFinset_eq_degree]; unfold degIn
          exact Finset.card_le_card (fun w hw => by rw [mem_neighborFinset]; exact (Finset.mem_filter.mp hw).2)
        rw [hK.hdeg_G v hv] at this; exact this
      have hno_iso : ∀ v ∈ K, ∃ u ∈ K, G.Adj v u := fun v hv => by
        have hdef : D - degIn G K v ≤ bdryDef G D K :=
          Finset.single_le_sum (f := fun x => D - degIn G K x) (fun _ _ => Nat.zero_le _) hv
        have hpos : 0 < degIn G K v := by have := hK.hb_le; omega
        obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
        exact ⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩
      have hore := ore_domination_le_half G K hno_iso
      have hKc := lovaszComp_card_eq hK
      refine ⟨by omega, fun hD4 => ?_, fun hD4 => ?_⟩
      · have hsm := small_comp_domination hD4 G K hKc hK.hge hdegIn_le
          (by change bdryDef G D K ≤ D - 1; have := hK.hb_le; omega)
        have hw_ge : (D - 2) / 2 ≤ (K.card - 1) / 2 := by have := hK.hge; omega
        omega
      · subst hD4
        exact two_factor_domination_D4 G K hdegIn_le
    by_cases hG₁_col : HasABColoring G₁ α β
    ·
      set Ks := K₁ :: Ks_tail
      have hdel_col : HasABColoring (delIntEdgesList G Ks) α β :=
        hasABColoring_mono (delIntEdgesList_le G₁ Ks_tail) hG₁_col
      have hdel_edges : ∀ L : List (Finset (Fin N)), L.Pairwise Disjoint →
          ∀ (H : SimpleGraph (Fin N)), (∀ K ∈ L, ∀ u ∈ K, ∀ v ∈ K, H.Adj u v ↔ G.Adj u v) →
          H.edgeSet.ncard = (L.map (fun K => (inducedOn G K).edgeSet.ncard)).sum + (delIntEdgesList H L).edgeSet.ncard := by
        intro L; induction L with
        | nil => intro _ H _; simp [delIntEdgesList]
        | cons K L' ihL =>
          intro hdisj H hagree
          rcases List.pairwise_cons.mp hdisj with ⟨hK_disj, hL'_disj⟩
          have hEqInd : inducedOn H K = inducedOn G K := by
            ext u v; simp only [inducedOn_adj]
            exact ⟨fun ⟨hu, hv, h⟩ => ⟨hu, hv, (hagree K (by simp) u hu v hv).mp h⟩,
                   fun ⟨hu, hv, h⟩ => ⟨hu, hv, (hagree K (by simp) u hu v hv).mpr h⟩⟩
          have hstep := delIntEdges_edges H K
          rw [hEqInd] at hstep
          have hagree' : ∀ K' ∈ L', ∀ u ∈ K', ∀ v ∈ K', (delIntEdges H K).Adj u v ↔ G.Adj u v := by
            intro K' hK' u hu v hv
            rw [delIntEdges_adj]
            have hu_notK : u ∉ K := Finset.disjoint_right.mp (hK_disj K' hK') hu
            simp only [hu_notK, false_and, not_false_eq_true, and_true]
            exact hagree K' (by simp [hK']) u hu v hv
          have hrec := ihL hL'_disj (delIntEdges H K) hagree'
          simp only [delIntEdgesList, List.map_cons, List.sum_cons] at hrec ⊢
          omega
      have hG_edges_eq : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
          (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard := by
        have h1 := hdel_edges Ks hKs0_disj G (fun _ _ _ _ _ _ => Iff.rfl)
        have hsum_ind : (Ks.map (fun K => (inducedOn G K).edgeSet.ncard)).sum =
            D * (Ks.map (fun K => (K.card - 1) / 2)).sum + (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum := by
          have haux : ∀ L : List (Finset (Fin N)), (∀ K ∈ L, LovaszComp G D α β K) →
              (L.map (fun K => (inducedOn G K).edgeSet.ncard)).sum =
              D * (L.map (fun K => (K.card - 1) / 2)).sum + (L.map (fun K => (D - bdryDef G D K) / 2)).sum := by
            intro L; induction L with
            | nil => intro _; simp
            | cons K L' ihL =>
              intro hL
              have hK := hL K (by simp)
              have he := lovaszComp_edges hK
              have hrec := ihL (fun K' hK' => hL K' (by simp [hK']))
              simp only [List.map_cons, List.sum_cons, mul_add]
              rw [he, hrec]; ring
          exact haux Ks hKs0_comp
        omega
      have hdeg_rem : ∀ K ∈ Ks, ∀ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K := by
        intro K hK v hv
        have hKcomp := hKs0_comp K hK
        have hno_int : ∀ w ∈ K, ¬ (delIntEdgesList G Ks).Adj v w := by
          intro w hw
          have haux : ∀ L : List (Finset (Fin N)), K ∈ L → ∀ (H : SimpleGraph (Fin N)), ¬ (delIntEdgesList H L).Adj v w := by
            intro L hKL; induction L with
            | nil => simp at hKL
            | cons K' L' ihL =>
              intro H
              rcases List.mem_cons.mp hKL with rfl | hmem
              · intro hadj; have h1 := delIntEdgesList_le (delIntEdges H K) L' hadj
                rw [delIntEdges_adj] at h1; exact h1.2 ⟨hv, hw⟩
              · exact ihL hmem (delIntEdges H K')
          exact haux Ks hK G
        have hle_del : (delIntEdgesList G Ks).degree v ≤ (delIntEdges G K).degree v := by
          rw [← (delIntEdgesList G Ks).card_neighborFinset_eq_degree, ← (delIntEdges G K).card_neighborFinset_eq_degree]
          refine Finset.card_le_card (fun w hw => ?_)
          rw [mem_neighborFinset] at hw ⊢
          rw [delIntEdges_adj]
          exact ⟨delIntEdgesList_le G Ks hw, fun ⟨_, hwK⟩ => hno_int w hwK hw⟩
        have hsp := delIntEdges_degree_inside G K v hv
        rw [hKcomp.hdeg_G v hv] at hsp
        have hle_b : D - degIn G K v ≤ bdryDef G D K :=
          Finset.single_le_sum (f := fun x => D - degIn G K x) (fun _ _ => Nat.zero_le _) hv
        omega
      have htauG₁_0 : tauAB G₁ α β = 0 := by
        have hle : tauAB G₁ α β ≤ (∅ : Finset (Fin N)).card := by
          apply tauAB_le_of_coloring
          exact hasABColoring_mono (deleteVertsEdges_le G₁ ∅) hG₁_col
        simp at hle; exact hle
      have hsum_dom_le : ∀ L : List (Finset (Fin N)), (∀ K ∈ L, LovaszComp G D α β K) →
          (L.map (domNumOn G)).sum ≤ (L.map (fun K => (K.card - 1) / 2)).sum ∧
          (4 ≤ D → (L.map (domNumOn G)).sum + L.length * ((D - 2) / 2) ≤ (L.map (fun K => (K.card - 1) / 2)).sum) ∧
          (D = 4 → 5 * (L.map (domNumOn G)).sum ≤ 2 * (2 * (L.map (fun K => (K.card - 1) / 2)).sum + L.length) +
            (L.map (bdryDef G D)).sum) ∧
          (L.length ≤ (L.map (fun K => (D - bdryDef G D K) / 2)).sum) := by
        intro L; induction L with
        | nil => intro _; simp
        | cons K L' ihL =>
          intro hL
          have hK := hL K (by simp)
          obtain ⟨hd1, hd2, hd3⟩ := hdom_le_w K hK
          obtain ⟨hr1, hr2, hr3, hr4⟩ := ihL (fun K' hK' => hL K' (by simp [hK']))
          have hec : 1 ≤ (D - bdryDef G D K) / 2 := by have := hK.hb_le; have := hK.hb_par; omega
          have hKc := lovaszComp_card_eq hK
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          refine ⟨by omega, fun hD4 => ?_, fun hD4 => ?_, by omega⟩
          · have := hd2 hD4; have := hr2 hD4
            have hmul : (L'.length + 1) * ((D - 2) / 2) = L'.length * ((D - 2) / 2) + (D - 2) / 2 := by ring
            omega
          · have := hd3 hD4; have := hr3 hD4; omega
      obtain ⟨hdom_tail1, hdom_tail2, hdom_tail3, hec_tail⟩ := hsum_dom_le Ks_tail (fun K hK => hKs0_comp K (List.mem_cons_of_mem _ hK))
      obtain ⟨hdom_all1, _, hdom_all3, _⟩ := hsum_dom_le Ks hKs0_comp
      have reserve : LovaszExtractionOmitReserve G D α β Ks := by
        intro hα₃ hD₅
        refine ⟨[K₁], List.Sublist.cons_cons _ (List.nil_sublist _), hG₁_col, ?_, ?_, ?_⟩
        · simp only [Ks, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          have hb₁ := third_bdry_lt hα₃ hK₁_comp
          by_cases htail : Ks_tail = []
          · have hz : bdryDef G D K₁ = 0 := by
              rcases hKs0_kind with ⟨_, _, hall⟩ | ⟨_, _, hlen, _, _⟩ | ⟨_, _, _, hlen, _, _⟩
              · exact hall K₁ (List.mem_cons_self ..)
              · change 2 ≤ (K₁ :: Ks_tail).length at hlen
                simp [htail] at hlen
              · change 2 ≤ (K₁ :: Ks_tail).length at hlen
                simp [htail] at hlen
            simp only [hz, Nat.sub_zero, htail, List.map_nil, List.sum_nil, add_zero]
            exact reserve_after_zero hD₅
          · obtain ⟨K₂, h₂⟩ := List.exists_mem_of_ne_nil _ htail
            have hb₂ := third_bdry_lt hα₃ (hKs0_comp K₂ (List.mem_cons_of_mem _ h₂))
            have hcredit : (D - bdryDef G D K₂) / 2 ≤
                (Ks_tail.map (fun K => (D - bdryDef G D K) / 2)).sum :=
              List.le_sum_of_mem (List.mem_map.mpr ⟨K₂, h₂, rfl⟩)
            exact Nat.add_le_add (reserve_charge_le_credit hD₅ hb₁) ((reserve_le_credit hb₂).trans hcredit)
        · intro J mem multiple
          have hb₁ := third_bdry_lt hα₃ hK₁_comp
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          by_cases eq : J=K₁
          · subst J
            have ne : Ks_tail≠[] := by intro eq; simp [Ks,eq] at multiple
            obtain ⟨Q, q⟩ := List.exists_mem_of_ne_nil _ ne
            have hbQ := third_bdry_lt hα₃ (hKs0_comp Q (List.mem_cons_of_mem _ q))
            have le := List.le_sum_of_mem (List.mem_map_of_mem
              (f:=fun K=>(D-bdryDef G D K)/2) q)
            simp only [Ks,List.map_cons,List.sum_cons]
            omega
          · have jm : J∈Ks_tail := (List.mem_cons.mp mem).resolve_left eq
            have le := List.le_sum_of_mem (List.mem_map_of_mem
              (f:=fun K=>(D-bdryDef G D K)/2) jm)
            simp only [Ks,List.map_cons,List.sum_cons]
            exact Nat.add_le_add (reserve_charge_le_credit hD₅ hb₁) le
        · rcases hKs0_kind with ⟨_, _, zero⟩ | ⟨_, _, two, _, _⟩ | ⟨_, _, _, two, _, _⟩
          · exact Or.inr zero
          · exact Or.inl two
          · exact Or.inl two
      refine ⟨Ks, reserve, hKs0_nodup, hKs0_disj, List.cons_ne_nil _ _, hKs0_comp, hdel_col, hdeg_rem, hG_edges_eq, ?_, ?_, ?_, ?_, ?_⟩
      ·
        rintro ⟨rfl, rfl⟩
        by_cases hD3 : D = 3
        · subst hD3
          have hdrop := tauAB_delIntEdges_drop_b_le_one hsum hK₁_comp (by have := hK₁_comp.hb_le; omega)
          rw [htauG₁_0, zero_add] at hdrop
          have hlen2 : 2 ≤ Ks.length := by
            rcases hKs0_kind with ⟨he, _, _⟩ | ⟨_, _, h2, _, _⟩ | ⟨he, _, _, _, _, _⟩
            · exact absurd he (by decide)
            · exact h2
            · exact absurd he (by decide)
          have h1 : Ks.length ≤ (Ks.map (fun K => (3 - bdryDef G 3 K) / 2)).sum := (hsum_dom_le Ks hKs0_comp).2.2.2
          omega
        · have hD4 : 4 ≤ D := by omega
          rcases hKs0_kind with ⟨hDev, hlen1, hb0_all⟩ | ⟨_, _, hlen2, _, _⟩ | ⟨_, _, _, hlen2, _, _⟩
          ·
            have hb1_0 : bdryDef G D K₁ = 0 := hb0_all K₁ (List.mem_cons_self ..)
            have hdrop := tauAB_delIntEdges_drop_b_le_one hsum hK₁_comp (by omega)
            rw [htauG₁_0, zero_add] at hdrop
            have hK₁_d := (hdom_le_w K₁ hK₁_comp).2.1 hD4
            have hK₁_ec : 2 ≤ (D - bdryDef G D K₁) / 2 := by rw [hb1_0]; omega
            simp only [Ks, List.map_cons, List.sum_cons]
            omega
          ·
            have hdrop := (tauAB_delIntEdges_drop_usd hD4 hK₁_comp).1
            rw [htauG₁_0, zero_add] at hdrop
            have htail_len : 1 ≤ Ks_tail.length := by simp only [Ks, List.length_cons] at hlen2; omega
            have hK₁_dom := (hdom_le_w K₁ hK₁_comp).1
            simp only [Ks, List.map_cons, List.sum_cons]
            omega
          · have hdrop := (tauAB_delIntEdges_drop_usd hD4 hK₁_comp).1
            rw [htauG₁_0, zero_add] at hdrop
            have htail_len : 1 ≤ Ks_tail.length := by simp only [Ks, List.length_cons] at hlen2; omega
            have hK₁_dom := (hdom_le_w K₁ hK₁_comp).1
            simp only [Ks, List.map_cons, List.sum_cons]
            omega
      ·
        rintro ⟨rfl, rfl, rfl⟩
        have hdrop := (tauAB_delIntEdges_drop_usd (by omega) hK₁_comp).2 rfl
        norm_num at hdrop
        rw [htauG₁_0, zero_add] at hdrop
        have hK₁_dom := (hdom_le_w K₁ hK₁_comp).1
        refine ⟨?_, hdom_all3 rfl⟩
        simp only [Ks, List.map_cons, List.sum_cons]
        omega
      ·
        rintro ⟨rfl, rfl, rfl⟩
        have hdrop := tauAB_delIntEdges_drop_b_le_one hsum hK₁_comp (by have := hK₁_comp.hb_le; omega)
        rw [htauG₁_0, zero_add] at hdrop
        have hlen2 : 2 ≤ Ks.length := by
          rcases hKs0_kind with ⟨he, _, _⟩ | ⟨_, _, h2, _, _⟩ | ⟨he, _, _, _, _, _⟩
          · exact absurd he (by decide)
          · exact h2
          · exact absurd he (by decide)
        have hec_eq : ∀ L : List (Finset (Fin N)), (∀ K ∈ L, LovaszComp G 3 1 2 K) →
            (L.map (fun K => (3 - bdryDef G 3 K) / 2)).sum = L.length := by
          intro L; induction L with
          | nil => intro _; simp
          | cons K L' ihL =>
            intro hL; have hK := hL K (by simp)
            have hb1 : bdryDef G 3 K = 1 := by have := hK.hb_le; have := hK.hb_par; omega
            simp only [List.map_cons, List.sum_cons, List.length_cons, hb1]
            have := ihL (fun K' hK' => hL K' (by simp [hK'])); omega
        exact ⟨by omega, hec_eq Ks hKs0_comp⟩
      ·
        intro hb0
        have hb1_0 : bdryDef G D K₁ = 0 := by
          simp only [Ks, List.map_cons, List.sum_cons] at hb0; omega
        have hdrop := tauAB_delIntEdges_drop_b_le_one hsum hK₁_comp (by omega)
        rw [htauG₁_0, zero_add] at hdrop
        simp only [Ks, List.length_cons]; omega
      ·
        intro hbpos
        rcases hKs0_kind with ⟨_, _, hb0_all⟩ | ⟨hDo, hcnt, h2, _, _⟩ | ⟨hDe, hlt, hcnt, h2, _, _⟩
        · exfalso
          have : (Ks.map (bdryDef G D)).sum = 0 :=
            List.sum_eq_zero (fun x hx => by rcases List.mem_map.mp hx with ⟨K, hK, rfl⟩; exact hb0_all K hK)
          omega
        · exact ⟨h2, fun _ => hcnt, fun hDe => absurd hDo (Nat.not_odd_iff_even.mpr hDe)⟩
        · exact ⟨h2, fun hDo => absurd hDo (Nat.not_odd_iff_even.mpr hDe), fun _ => ⟨hlt, hcnt⟩⟩
    ·
      obtain ⟨Ks_rec, hrec_reserve, hrec_nodup, hrec_disj, hrec_ne, hrec_comp, hrec_col, hrec_deg, hrec_edges,
          hrec_usd, hrec_D4, hrec_D3, hrec_b0, hrec_bpos⟩ :=
        ih G₁.edgeSet.ncard (by omega) G₁ rfl hG₁_deg hG₁_col
      have hK₁_disj_rec : ∀ K ∈ Ks_rec, Disjoint K₁ K := by
        intro K hK
        rw [Finset.disjoint_left]; intro v hvK₁ hvK
        have h1 := hG₁_deg_K₁ v hvK₁
        have h2 := (hrec_comp K hK).hdeg_G v hvK
        have h3 := hK₁_comp.hb_le; omega
      have hrec_adj_eq : ∀ K ∈ Ks_rec, ∀ u ∈ K, ∀ v : Fin N, G₁.Adj u v ↔ G.Adj u v := by
        intro K hK u hu v
        rw [delIntEdges_adj]
        have hu_not : u ∉ K₁ := Finset.disjoint_right.mp (hK₁_disj_rec K hK) hu
        simp [hu_not]
      have hrec_degIn_eq : ∀ K ∈ Ks_rec, ∀ v ∈ K, degIn G₁ K v = degIn G K v := fun K hK v hv => by
        unfold degIn; congr 1; ext w; simp only [Finset.mem_filter]; exact and_congr_right (fun _ => hrec_adj_eq K hK v hv w)
      have hrec_bdry_eq : ∀ K ∈ Ks_rec, bdryDef G₁ D K = bdryDef G D K := fun K hK =>
        Finset.sum_congr rfl (fun v hv => by rw [hrec_degIn_eq K hK v hv])
      have hrec_dom_eq : ∀ K ∈ Ks_rec, domNumOn G₁ K = domNumOn G K := fun K hK => by
        unfold domNumOn; congr 2; ext Q
        simp only [Finset.mem_filter, Finset.mem_powerset]
        refine and_congr_right (fun _ => ?_)
        unfold IsDomSet; refine and_congr_right (fun hQK => forall₂_congr (fun v _ => ?_))
        refine or_congr_right (exists_congr (fun u => and_congr_right (fun huQ => hrec_adj_eq K hK u (hQK huQ) v)))
      have hrec_comp_G : ∀ K ∈ Ks_rec, LovaszComp G D α β K := by
        intro K hK
        have hC := hrec_comp K hK
        have hind_eq : inducedOn G₁ K = inducedOn G K := by
          ext u v; simp only [inducedOn_adj]
          exact ⟨fun ⟨hu, hv, h⟩ => ⟨hu, hv, (hrec_adj_eq K hK u hu v).mp h⟩,
                 fun ⟨hu, hv, h⟩ => ⟨hu, hv, (hrec_adj_eq K hK u hu v).mpr h⟩⟩
        have hb_eqK := hrec_bdry_eq K hK
        refine ⟨?_, hC.hodd, hC.hge, hC.hge_odd, ?_, by rw [← hb_eqK]; exact hC.hb_le,
          by rw [← hb_eqK]; exact hC.hb_par, by rw [← hb_eqK]; exact hC.hab_lt, ?_, ?_⟩
        · intro A B hAB hd hA hB
          obtain ⟨u, hu, v, hv, hadj⟩ := hC.hconn A B hAB hd hA hB
          exact ⟨u, hu, v, hv, delIntEdges_le G K₁ hadj⟩
        · intro v hv; rw [← delIntEdges_degree_outside G K₁ v (Finset.disjoint_right.mp (hK₁_disj_rec K hK) hv)]
          exact hC.hdeg_G v hv
        · rw [← hb_eqK, ← hind_eq]; exact hC.hcol_b0
        · rw [← hb_eqK, ← hind_eq]; exact hC.hcol_bpos
      set Ks := K₁ :: Ks_rec
      have hKs_comp : ∀ K ∈ Ks, LovaszComp G D α β K := fun K hK => by
        rcases List.mem_cons.mp hK with rfl | hmem; exact hK₁_comp; exact hrec_comp_G K hmem
      have hK₁_notMem : K₁ ∉ Ks_rec := fun h => by
        have hd := hK₁_disj_rec K₁ h; rw [Finset.disjoint_self_iff_empty] at hd
        have hne := Finset.card_pos.mp (by rw [lovaszComp_card_eq hK₁_comp]; omega : 0 < K₁.card)
        exact hne.ne_empty hd
      have hmap_bdry : Ks_rec.map (bdryDef G₁ D) = Ks_rec.map (bdryDef G D) :=
        List.map_congr_left hrec_bdry_eq
      have hmap_ec : Ks_rec.map (fun K => (D - bdryDef G₁ D K) / 2) = Ks_rec.map (fun K => (D - bdryDef G D K) / 2) :=
        List.map_congr_left (fun K hK => by rw [hrec_bdry_eq K hK])
      have hmap_dom : Ks_rec.map (domNumOn G₁) = Ks_rec.map (domNumOn G) :=
        List.map_congr_left hrec_dom_eq
      rw [hmap_ec] at hrec_edges hrec_usd hrec_D3
      rw [hmap_bdry] at hrec_D4 hrec_b0 hrec_bpos
      rw [hmap_dom] at hrec_usd hrec_D4
      have hrec_dom_le : (Ks_rec.map (domNumOn G)).sum ≤ (Ks_rec.map (fun K => (K.card - 1) / 2)).sum := by
        have haux : ∀ L : List (Finset (Fin N)), (∀ K ∈ L, LovaszComp G D α β K) →
            (L.map (domNumOn G)).sum ≤ (L.map (fun K => (K.card - 1) / 2)).sum := by
          intro L; induction L with
          | nil => intro _; simp
          | cons K L' ihL =>
            intro hL; simp only [List.map_cons, List.sum_cons]
            have := (hdom_le_w K (hL K (by simp))).1
            have := ihL (fun K' hK' => hL K' (by simp [hK'])); omega
        exact haux Ks_rec hrec_comp_G
      have hK₁_dom_le := (hdom_le_w K₁ hK₁_comp).1
      have reserve : LovaszExtractionOmitReserve G D α β Ks := by
        intro hα₃ hD₅
        obtain ⟨L, hsub, hcol, hreserve, homit, spare⟩ := hrec_reserve hα₃ hD₅
        refine ⟨K₁ :: L, List.Sublist.cons_cons _ hsub, hcol, ?_⟩
        have hcharge : L.map (fun K => max 1 (bdryDef G₁ D K)) =
            L.map (fun K => max 1 (bdryDef G D K)) :=
          List.map_congr_left (fun K hK => by rw [hrec_bdry_eq K (hsub.subset hK)])
        rw [hcharge, hmap_ec] at hreserve
        have hb₁ := third_bdry_lt hα₃ hK₁_comp
        refine ⟨?_, ?_, ?_⟩
        · simp only [Ks, List.map_cons, List.sum_cons, Nat.add_assoc]
          exact Nat.add_le_add (reserve_charge_le_credit hD₅ hb₁) hreserve
        · intro J jm _
          simp only [Ks,List.map_cons,List.sum_cons]
          rcases List.mem_cons.mp jm with eq | jt
          · rw [eq]
            have pay : max 1 (bdryDef G D K₁) ≤ (D-1)/3 := by
              clear * - hD₅ hb₁
              omega
            clear * - pay hreserve
            omega
          by_cases large : 2 ≤ Ks_rec.length
          · have enough := homit J jt large
            rw [hcharge,hmap_ec,hrec_bdry_eq J jt] at enough
            have pay := reserve_charge_le_credit hD₅ hb₁
            clear * - enough pay
            omega
          · have zero : (Ks_rec.map (bdryDef G D)).sum=0 := by
              by_contra! pos
              exact large (hrec_bpos (Nat.pos_of_ne_zero pos)).1
            have each (Q) (hq : Q∈L) : bdryDef G D Q=0 := by
              have le := List.le_sum_of_mem (List.mem_map_of_mem
                (f:=bdryDef G D) (hsub.subset hq))
              clear * - le zero
              omega
            have ones : L.map (fun K => max 1 (bdryDef G D K)) = L.map (fun _=>1) :=
              List.map_congr_left fun K h => by simp [each K h]
            have small : (L.map (fun K => max 1 (bdryDef G D K))).sum≤1 := by
              rw [ones]
              simpa using (show L.length≤1 by have := hsub.length_le; omega)
            have le := List.le_sum_of_mem (List.mem_map_of_mem
              (f:=fun K=>(D-bdryDef G D K)/2) jt)
            have par := hK₁_comp.hb_par
            clear * - le par hb₁ hD₅ small
            omega
        · rcases spare with short | allZero
          · exact Or.inl (Nat.succ_lt_succ short)
          right
          have recZero (J) (hj : J∈Ks_rec) : bdryDef G D J=0 :=
            (hrec_bdry_eq J hj).symm.trans (allZero J hj)
          intro J hj
          rcases List.mem_cons.mp hj with eq | rest
          · rw [eq]
            rcases hKs0_kind with ⟨_,_,zero⟩ | ⟨_,_,_,_,positive⟩ | ⟨_,_,_,_,_,positive⟩
            · exact zero K₁ (List.mem_cons_self ..)
            all_goals
              obtain ⟨Q,q⟩ := List.exists_mem_of_ne_nil _ hrec_ne
              exact False.elim ((Nat.not_lt_of_ge (Nat.le_of_eq (recZero Q q)))
                (positive Q (hrec_comp_G Q q)))
          · exact recZero J rest
      refine ⟨Ks, reserve, List.nodup_cons.mpr ⟨hK₁_notMem, hrec_nodup⟩, List.pairwise_cons.mpr ⟨hK₁_disj_rec, hrec_disj⟩,
        List.cons_ne_nil _ _, hKs_comp, hrec_col, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      ·
        intro K hK v hv
        rcases List.mem_cons.mp hK with hKeq | hmem
        · subst hKeq
          calc (delIntEdgesList G₁ Ks_rec).degree v ≤ G₁.degree v := by
                rw [← (delIntEdgesList G₁ Ks_rec).card_neighborFinset_eq_degree, ← G₁.card_neighborFinset_eq_degree]
                exact Finset.card_le_card (fun w hw => by rw [mem_neighborFinset] at hw ⊢; exact delIntEdgesList_le G₁ Ks_rec hw)
            _ ≤ bdryDef G D K := hG₁_deg_K₁ v hv
        · rw [← hrec_bdry_eq K hmem]; exact hrec_deg K hmem v hv
      ·
        change G.edgeSet.ncard = D * ((K₁.card - 1) / 2 + (Ks_rec.map (fun K => (K.card - 1) / 2)).sum) +
          ((D - bdryDef G D K₁) / 2 + (Ks_rec.map (fun K => (D - bdryDef G D K) / 2)).sum) +
          (delIntEdgesList G₁ Ks_rec).edgeSet.ncard
        rw [mul_add]; omega
      ·
        rintro ⟨rfl, rfl⟩
        have hrec_u := hrec_usd ⟨rfl, rfl⟩
        by_cases hD3 : D = 3
        · subst hD3
          have hdrop : tauAB G 1 2 ≤ tauAB G₁ 1 2 + 1 :=
            tauAB_delIntEdges_drop_b_le_one hsum hK₁_comp (by have := hK₁_comp.hb_le; omega)
          have hec1 : (3 - bdryDef G 3 K₁) / 2 = 1 := by have := hK₁_comp.hb_le; have := hK₁_comp.hb_par; omega
          norm_num at hrec_u ⊢
          simp only [Ks, List.map_cons, List.sum_cons, hec1]
          omega
        · have hD4 : 4 ≤ D := by omega
          have hdrop : tauAB G 1 (D - 1) ≤ tauAB G₁ 1 (D - 1) + (D - bdryDef G D K₁) / 2 + ((K₁.card - 1) / 2 - domNumOn G K₁) :=
            (tauAB_delIntEdges_drop_usd hD4 hK₁_comp).1
          simp only [Ks, List.map_cons, List.sum_cons]
          omega
      ·
        rintro ⟨rfl, rfl, rfl⟩
        have ⟨h4a, h4b⟩ := hrec_D4 ⟨rfl, rfl, rfl⟩
        have hdrop : tauAB G 1 3 ≤ tauAB G₁ 1 3 + ((K₁.card - 1) / 2 - domNumOn G K₁) := by
          have := (tauAB_delIntEdges_drop_usd (by omega) hK₁_comp).2 rfl
          norm_num at this; exact this
        have hK₁_2f := (hdom_le_w K₁ hK₁_comp).2.2 rfl
        have hK₁_c := lovaszComp_card_eq hK₁_comp
        simp only [Ks, List.map_cons, List.sum_cons, List.length_cons] at h4a h4b ⊢
        exact ⟨by omega, by omega⟩
      ·
        rintro ⟨rfl, rfl, rfl⟩
        have ⟨h3a, h3b⟩ := hrec_D3 ⟨rfl, rfl, rfl⟩
        have hdrop : tauAB G 1 2 ≤ tauAB G₁ 1 2 + 1 :=
          tauAB_delIntEdges_drop_b_le_one hsum hK₁_comp (by have := hK₁_comp.hb_le; omega)
        have hec1 : (3 - bdryDef G 3 K₁) / 2 = 1 := by have := hK₁_comp.hb_le; have := hK₁_comp.hb_par; omega
        simp only [Ks, List.map_cons, List.sum_cons, List.length_cons, hec1]
        omega
      ·
        intro hb0
        simp only [Ks, List.map_cons, List.sum_cons] at hb0
        have hb1_0 : bdryDef G D K₁ = 0 := by omega
        have hbrec_0 : (Ks_rec.map (bdryDef G D)).sum = 0 := by omega
        have hdrop : tauAB G α β ≤ tauAB G₁ α β + 1 := tauAB_delIntEdges_drop_b_le_one hsum hK₁_comp (by omega)
        have hrec_le := hrec_b0 hbrec_0
        simp only [Ks, List.length_cons]; omega
      ·
        intro hbpos
        by_cases hbrec : 1 ≤ (Ks_rec.map (bdryDef G D)).sum
        · obtain ⟨h2, ho, he⟩ := hrec_bpos hbrec
          simp only [Ks, List.length_cons]
          refine ⟨by omega, fun hDo => ?_, fun hDe => ?_⟩
          · have := ho hDo; exact le_trans this (Nat.mul_le_mul_left β (by omega))
          · obtain ⟨hlt, hcnt⟩ := he hDe
            exact ⟨hlt, le_trans hcnt (Nat.mul_le_mul_left (β - α) (by omega))⟩
        ·
          exfalso
          have hno0 : ∀ K : Finset (Fin N), LovaszComp G D α β K → 1 ≤ bdryDef G D K := by
            rcases hKs0_kind with ⟨_, _, hb0_all⟩ | ⟨_, _, _, _, hno0⟩ | ⟨_, _, _, _, _, hno0⟩
            · have hb1_0 := hb0_all K₁ (by simp)
              simp only [Ks, List.map_cons, List.sum_cons] at hbpos; omega
            · exact hno0
            · exact hno0
          rcases Ks_rec with _ | ⟨Kr, _⟩
          · exact hrec_ne rfl
          · have hKr_pos := hno0 Kr (hrec_comp_G Kr (by simp))
            simp only [List.map_cons, List.sum_cons] at hbrec; omega
theorem iterated_lovasz_extraction_with_reserve {N : ℕ} (G : SimpleGraph (Fin N)) (D α β : ℕ)
    (hD : 3 ≤ D) (hα : 1 ≤ α) (hβ : 1 ≤ β) (hsum : α + β = D)
    (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    (hnoCol : ¬ HasABColoring G α β)
    (hpar_orient : (Odd D → Odd α ∧ Even β) ∧ (Even D → Odd α ∧ Odd β ∧ α ≤ β)) :
    ∃ Ks : List (Finset (Fin N)),
      LovaszExtractionReserve G D α β Ks ∧
      Ks.Nodup ∧
      Ks.Pairwise Disjoint ∧
      Ks ≠ [] ∧
      (∀ K ∈ Ks, LovaszComp G D α β K) ∧
      HasABColoring (delIntEdgesList G Ks) α β ∧
      let w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
      let b_tot := (Ks.map (bdryDef G D)).sum
      let e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
      let γ_tot := (Ks.map (domNumOn G)).sum
      G.edgeSet.ncard = D * w_tot + e_const + (delIntEdgesList G Ks).edgeSet.ncard ∧
      (∀ K ∈ Ks, ∀ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K) ∧
      (α = 1 ∧ β = D - 1 → tauAB G 1 (D - 1) + 1 ≤ e_const + (w_tot - γ_tot)) ∧
      (D = 4 ∧ α = 1 ∧ β = 3 → tauAB G 1 3 ≤ w_tot - γ_tot ∧ 5 * γ_tot ≤ 2 * (2 * w_tot + Ks.length) + b_tot) ∧
      (D = 3 ∧ α = 1 ∧ β = 2 → tauAB G 1 2 + 1 ≤ Ks.length ∧ e_const = Ks.length) ∧
      (b_tot = 0 → tauAB G α β ≤ Ks.length) ∧
      (1 ≤ b_tot → 2 ≤ Ks.length ∧ (Odd D → D ≤ β * Ks.length) ∧ (Even D → α < β ∧ D ≤ (β - α) * Ks.length)) := by
  obtain ⟨Ks, res, rest⟩ := iterated_lovasz_extraction_with_omit_reserve
    G D α β hD hα hβ hsum hdeg hnoCol hpar_orient
  refine ⟨Ks, ?_, rest⟩
  intro hα hD
  obtain ⟨L, sub, col, bound, _⟩ := res hα hD
  exact ⟨L, sub, col, bound⟩
theorem iterated_lovasz_extraction {N : ℕ} (G : SimpleGraph (Fin N)) (D α β : ℕ)
    (hD : 3 ≤ D) (hα : 1 ≤ α) (hβ : 1 ≤ β) (hsum : α + β = D)
    (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    (hnoCol : ¬ HasABColoring G α β)
    (hpar_orient : (Odd D → Odd α ∧ Even β) ∧ (Even D → Odd α ∧ Odd β ∧ α ≤ β)) :
    ∃ Ks : List (Finset (Fin N)),
      Ks.Nodup ∧
      Ks.Pairwise Disjoint ∧
      Ks ≠ [] ∧
      (∀ K ∈ Ks, LovaszComp G D α β K) ∧
      HasABColoring (delIntEdgesList G Ks) α β ∧
      let w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
      let b_tot := (Ks.map (bdryDef G D)).sum
      let e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
      let γ_tot := (Ks.map (domNumOn G)).sum
      G.edgeSet.ncard = D * w_tot + e_const + (delIntEdgesList G Ks).edgeSet.ncard ∧
      (∀ K ∈ Ks, ∀ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K) ∧
      (α = 1 ∧ β = D - 1 → tauAB G 1 (D - 1) + 1 ≤ e_const + (w_tot - γ_tot)) ∧
      (D = 4 ∧ α = 1 ∧ β = 3 → tauAB G 1 3 ≤ w_tot - γ_tot ∧ 5 * γ_tot ≤ 2 * (2 * w_tot + Ks.length) + b_tot) ∧
      (D = 3 ∧ α = 1 ∧ β = 2 → tauAB G 1 2 + 1 ≤ Ks.length ∧ e_const = Ks.length) ∧
      (b_tot = 0 → tauAB G α β ≤ Ks.length) ∧
      (1 ≤ b_tot → 2 ≤ Ks.length ∧ (Odd D → D ≤ β * Ks.length) ∧ (Even D → α < β ∧ D ≤ (β - α) * Ks.length)) := by
  obtain ⟨Ks, _, remaining⟩ :=
    iterated_lovasz_extraction_with_reserve G D α β hD hα hβ hsum hdeg hnoCol hpar_orient
  exact ⟨Ks, remaining⟩
theorem greedy_deg_extract {N : ℕ} (G_rem : SimpleGraph (Fin N)) (t_deg : ℕ) (ht : 1 ≤ t_deg) :
    ∃ X : Finset (Fin N),
      (∀ v : Fin N, (deleteVertsEdges G_rem X).degree v ≤ t_deg - 1) ∧
      (∀ v ∈ X, t_deg ≤ G_rem.degree v) ∧
      t_deg * X.card + (deleteVertsEdges G_rem X).edgeSet.ncard ≤ G_rem.edgeSet.ncard := by
  suffices hmain : ∀ m : ℕ, ∀ (H : SimpleGraph (Fin N)), H.edgeSet.ncard = m →
      ∃ X : Finset (Fin N),
        (∀ v : Fin N, (deleteVertsEdges H X).degree v ≤ t_deg - 1) ∧
        (∀ v ∈ X, t_deg ≤ H.degree v) ∧
        t_deg * X.card + (deleteVertsEdges H X).edgeSet.ncard ≤ H.edgeSet.ncard by
    exact hmain G_rem.edgeSet.ncard G_rem rfl
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro H hm
    by_cases hall : ∀ v : Fin N, H.degree v ≤ t_deg - 1
    · refine ⟨∅, fun v => ?_, fun _ h => by simp at h, ?_⟩
      · exact le_trans (deleteVertsEdges_degree_le H ∅ v) (hall v)
      · rw [deleteVertsEdges_empty, Finset.card_empty, mul_zero, zero_add]
    · push Not at hall
      obtain ⟨v₀, hv₀⟩ := hall
      have hdv : t_deg ≤ H.degree v₀ := by omega
      set H' := deleteVertexEdges H v₀
      have hH'_edges : H'.edgeSet.ncard + H.degree v₀ = H.edgeSet.ncard := by
        simpa only [Nat.add_comm] using (edgeSet_ncard_eq_degree_add_deleteVertexEdges H v₀).symm
      obtain ⟨X', hX'deg, hX'ge, hX'edges⟩ := ih H'.edgeSet.ncard (by omega) H' rfl
      have hv₀_not : v₀ ∉ X' := fun hv => by
        have h1 := hX'ge v₀ hv
        have h0 : H'.degree v₀ = 0 := by
          rw [← H'.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw; rw [mem_neighborFinset] at hw; exact hw.2.1 rfl
        omega
      have hEq : deleteVertsEdges H (insert v₀ X') = deleteVertsEdges H' X' :=
        deleteVertsEdges_insert_left H v₀ X'
      refine ⟨insert v₀ X', ?_, ?_, ?_⟩
      · intro v; rw [hEq]; exact hX'deg v
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact hdv
        · exact (hX'ge v hv').trans (degree_le_of_le (deleteVertexEdges_le H v₀))
      · rw [hEq, Finset.card_insert_of_notMem hv₀_not, mul_add, mul_one]; omega
def greedyAbsorbCount : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | _, _, 0 => 0
  | s :: rest, v_bud, c_bud + 1 =>
    if s + 1 ≤ v_bud then 1 + greedyAbsorbCount rest (v_bud - (s + 1)) c_bud else 0
lemma greedyAbsorbCount_le_cap (L : List ℕ) (v_bud c_bud : ℕ) :
    greedyAbsorbCount L v_bud c_bud ≤ c_bud := by
  induction L generalizing v_bud c_bud with
  | nil => simp [greedyAbsorbCount]
  | cons s rest ih =>
    cases c_bud with
    | zero => simp [greedyAbsorbCount]
    | succ c =>
      simp only [greedyAbsorbCount]
      split_ifs
      · have := ih (v_bud - (s + 1)) c; omega
      · omega
lemma sublist_length_le_greedyAbsorbCount {L sub : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    (hsub : sub.Sublist L) {v_bud c_bud : ℕ}
    (hc : sub.length ≤ c_bud) (hv : (sub.map (· + 1)).sum ≤ v_bud) :
    sub.length ≤ greedyAbsorbCount L v_bud c_bud := by
  induction L generalizing sub v_bud c_bud with
  | nil =>
    cases hsub; simp [greedyAbsorbCount]
  | cons a l₂ ih =>
    rcases List.pairwise_cons.mp hsort with ⟨hle, hsort'⟩
    cases c_bud with
    | zero =>
      have : sub = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this; simp [greedyAbsorbCount]
    | succ c =>
      cases hsub with
      | cons _ h =>
        cases sub with
        | nil => simp [greedyAbsorbCount]
        | cons b rest =>
          simp only [List.length_cons, List.map_cons, List.sum_cons] at hc hv ⊢
          have hab : a ≤ b := hle b (h.subset (List.mem_cons_self ..))
          have ha_le : a + 1 ≤ v_bud := by omega
          simp only [greedyAbsorbCount, ha_le, ↓reduceIte]
          have hsub_rest : rest.Sublist l₂ := List.Sublist.trans (List.sublist_cons_self b rest) h
          have hih := ih hsort' hsub_rest (v_bud := v_bud - (a + 1)) (c_bud := c) (by omega) (by omega)
          omega
      | cons_cons _ h =>
        simp only [List.length_cons, List.map_cons, List.sum_cons] at hc hv ⊢
        have ha_le : a + 1 ≤ v_bud := by omega
        simp only [greedyAbsorbCount, ha_le, ↓reduceIte]
        have hih := ih hsort' h (v_bud := v_bud - (a + 1)) (c_bud := c) (by omega) (by omega)
        omega
def eligList (a : List ℕ) (x t_cap h_cap : ℕ) : List ℕ :=
  let lows := (a.filter (fun s => decide (x ≤ s ∧ s ≤ t_cap))).mergeSort (· ≤ ·)
  let highs := ((a.filter (fun s => decide (x ≤ s ∧ t_cap < s))).mergeSort (· ≤ ·)).take h_cap
  (lows ++ highs).mergeSort (· ≤ ·)
def remCountAt (a : List ℕ) (v_bud c_bud t_cap h_cap x : ℕ) : ℕ :=
  (Finset.Icc x (a.headD 0)).sup (fun z =>
    countGe a z - greedyAbsorbCount (eligList a z t_cap h_cap) v_bud c_bud)
def seqOfCounts (M : ℕ) (f : ℕ → ℕ) : List ℕ :=
  (List.range M).reverse.flatMap (fun i => List.replicate (f (i + 1) - f (i + 2)) (i + 1))
def exactRemSeq (a : List ℕ) (v_bud c_bud t_cap h_cap : ℕ) : List ℕ :=
  seqOfCounts (a.headD 0) (remCountAt a v_bud c_bud t_cap h_cap)
lemma starForestL_isContained_of_countGe_le {N : ℕ} {G : SimpleGraph (Fin N)}
    {r a' : List ℕ} (hr : IsValidSeq r) (ha' : IsValidSeq a')
    (hcnt : ∀ x : ℕ, 1 ≤ x → countGe r x ≤ countGe a' x)
    (hcont : (starForestL a').IsContained G) :
    (starForestL r).IsContained G := by
  obtain ⟨c⟩ := hcont
  have hlen : r.length ≤ a'.length := by
    simpa only [countGe_one_eq_length hr, countGe_one_eq_length ha'] using hcnt 1 le_rfl
  have hpt (i : ℕ) (hi : i < r.length) : r[i] ≤ a'[i]'(hi.trans_le hlen) :=
    getElem_le_of_countGe_le hr ha' hcnt hi (hi.trans_le hlen)
  let emb : (starForestL r).Copy (starForestL a') :=
    { toHom :=
        { toFun := fun ⟨i, l⟩ => ⟨⟨i.val, lt_of_lt_of_le i.isLt hlen⟩, ⟨l.val, by
            have h1 := hpt i.val i.isLt; have h2 := l.isLt; exact lt_of_lt_of_le h2 (Nat.add_le_add_right h1 1)⟩⟩
          map_rel' := by
            intro u v huv
            unfold starForestL at huv ⊢; rw [starForest_adj] at huv ⊢
            refine ⟨?_, Fin.ext (congrArg (fun x : Fin r.length => x.val) huv.2.1), ?_⟩
            · intro h; apply huv.1
              rcases u with ⟨i, ui⟩; rcases v with ⟨j, vj⟩
              have hij : i = j := Fin.ext (congrArg (fun x => x.1.val) h)
              subst hij
              exact congrArg (Sigma.mk i) (Fin.ext (congrArg (fun x => x.2.val) h))
            · rcases huv.2.2 with h1 | h2
              · left; exact h1
              · right; exact h2 }
      injective' := by
        intro u v h
        rcases u with ⟨i, ui⟩; rcases v with ⟨j, vj⟩
        have hij : i = j := Fin.ext (congrArg (fun x => x.1.val) h)
        subst hij
        exact congrArg (Sigma.mk i) (Fin.ext (congrArg (fun x => x.2.val) h)) }
  exact ⟨c.comp emb⟩
lemma starForestL_copy_drop_of_keep {N : ℕ} {R R' : SimpleGraph (Fin N)}
    {a : List ℕ} (ha : IsValidSeq a) (c : (starForestL a).Copy R)
    {q : ℕ} {I_keep : Finset (Fin a.length)} (hcard : a.length - q ≤ I_keep.card)
    (hkeep : ∀ i ∈ I_keep, ∀ l : Fin a[i], R'.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩)) :
    starForestL (a.drop q) ⊑ R' := by
  let f := I_keep.orderEmbOfCardLe (k := (a.drop q).length) (by simpa only [List.length_drop] using hcard)
  have hdeg (i : Fin (a.drop q).length) : (a.drop q)[i] ≤ a[f i] := by
    have htail : (Ici i).card ≤ (Ici (f i)).card :=
      Finset.card_le_card_of_injOn f (fun j hj => mem_Ici.mpr (f.monotone (mem_Ici.mp hj))) f.injective.injOn
    simp only [Fin.card_Ici, List.length_drop] at htail
    change (a.drop q)[i.val] ≤ _
    rw [List.getElem_drop]
    apply @isValidSeq_antitone _ ha (f i) ⟨q + i.val, by have := i.isLt; simp at this; omega⟩
    change (f i).val ≤ q + i.val
    have h₁ := (f i).isLt
    have h₂ : i.val < a.length - q := i.isLt.trans_eq List.length_drop
    omega
  let C := R'.comap c
  obtain ⟨emb⟩ := starForest_isContained_of_inj (n := fun i : Fin (a.drop q).length => (a.drop q)[i])
    (L := fun i : Fin a.length => a[i]) (C := C) f f.injective (fun i => by
      have hall : ∀ l : Fin a[f i], C.Adj ⟨f i, 0⟩ ⟨f i, l.succ⟩ :=
        hkeep (f i) (I_keep.orderEmbOfCardLe_mem _ i)
      simpa only [hall, Finset.filter_true, Finset.card_univ, Fintype.card_fin] using hdeg i)
  let liftCopy : C.Copy R' := ⟨⟨c, fun h => h⟩, c.injective⟩
  exact ⟨liftCopy.comp emb⟩
lemma starForestL_drop_of_absorbed {N : ℕ} {R R_H : SimpleGraph (Fin N)}
    {a : List ℕ} (ha : IsValidSeq a) (k : ℕ) (hk : k < a.length)
    (c : (starForestL a).Copy R) (I : Finset (Fin a.length)) (hI : I.card ≤ k)
    (hsurv : ∀ i : Fin a.length, i ∉ I → ∀ l : Fin a[i], R_H.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩)) :
    (starForestL (a.drop k)).IsContained R_H := by
  apply starForestL_copy_drop_of_keep ha c (I_keep := Iᶜ)
  · rw [Finset.card_compl, Fintype.card_fin]
    omega
  · exact fun i hi => hsurv i (Finset.mem_compl.mp hi)
theorem arrows_of_comp_bipartition {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    (Ks : List (Finset (Fin N))) :
    (hdisj : Ks.Pairwise Disjoint) →
    (X : Finset (Fin N)) →
    (Ks_R : Finset (Finset (Fin N))) → (hKsR_sub : Ks_R ⊆ Ks.toFinset) →
    (X_R : Finset (Fin N)) → (hXR_sub : X_R ⊆ X) →
    (hr₁ : (∑ K ∈ Ks_R, K.card / 2) + X_R.card < a.length) →
    (hr₂ : (∑ K ∈ Ks.toFinset \ Ks_R, K.card / 2) + (X \ X_R).card < b.length) →
    Arrows (deleteVertsEdges (delIntEdgesList G Ks) X)
      (starForestL (a.drop ((∑ K ∈ Ks_R, K.card / 2) + X_R.card)))
      (starForestL (b.drop ((∑ K ∈ Ks.toFinset \ Ks_R, K.card / 2) + (X \ X_R).card))) := by
  intro _ X Ks_R hKsR_sub X_R _ hr₁ hr₂
  set G_rem := delIntEdgesList G Ks
  set Hp := deleteVertsEdges G_rem X
  set Ks_B := Ks.toFinset \ Ks_R
  set X_B := X \ X_R
  intro R_H hR_Hle
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => R_H.Adj x y ∨
        (G.Adj x y ∧ (∃ K ∈ Ks_R, x ∈ K ∧ y ∈ K)) ∨
        (G.Adj x y ∧ (x ∈ X_R ∨ y ∈ X_R))
      symm := ⟨fun _ _ h => by
        rcases h with h1 | ⟨h1, K, hK, hx, hy⟩ | ⟨h1, h2⟩
        · exact Or.inl h1.symm
        · exact Or.inr (Or.inl ⟨h1.symm, K, hK, hy, hx⟩)
        · exact Or.inr (Or.inr ⟨h1.symm, h2.symm⟩)⟩
      loopless := ⟨fun x h => by
        rcases h with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact R_H.loopless.irrefl x h1
        · exact G.loopless.irrefl x h1
        · exact G.loopless.irrefl x h1⟩ }
  have hRle : R ≤ G := fun _ _ h => by
    rcases h with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact delIntEdgesList_le G Ks (deleteVertsEdges_le G_rem X (hR_Hle h1))
    · exact h1
    · exact h1
  have hcount_abs : ∀ (seq : List ℕ) (hseq : IsValidSeq seq) (F : SimpleGraph (Fin N))
      (c : (starForestL seq).Copy F)
      (S_K : Finset (Finset (Fin N))) (hSK_sub : S_K ⊆ Ks.toFinset) (U : Finset (Fin N)),
      let I := Finset.univ.filter (fun i : Fin seq.length =>
        ∃ l : Fin seq[i], (∃ K ∈ S_K, c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K) ∨ c ⟨i, 0⟩ ∈ U ∨ c ⟨i, l.succ⟩ ∈ U)
      I.card ≤ (∑ K ∈ S_K, K.card / 2) + U.card := by
    intro seq hseq F c S_K hSK_sub U I
    let I_U := I.filter (fun i => ∃ l : Fin (seq[i] + 1), c ⟨i, l⟩ ∈ U)
    let I_K := I \ I_U
    have hI_U_le : I_U.card ≤ U.card := by
      have hex : ∀ i : {i // i ∈ I_U}, ∃ l : Fin (seq[i.1] + 1), c ⟨i.1, l⟩ ∈ U := fun i => (Finset.mem_filter.mp i.2).2
      choose fl hfl using hex
      let g : {i // i ∈ I_U} → Fin N := fun i => c ⟨i.1, fl i⟩
      have hginj : Function.Injective g := fun i₁ i₂ h => Subtype.ext (congrArg Sigma.fst (c.injective h))
      calc I_U.card = Fintype.card {i // i ∈ I_U} := (Fintype.card_coe _).symm
        _ = (Finset.univ.image g).card := by rw [Finset.card_image_of_injective _ hginj, Finset.card_univ]
        _ ≤ U.card := Finset.card_le_card (fun u hu => by rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact hfl i)
    have hIK_ex : ∀ i ∈ I_K, ∃ K ∈ S_K, ∃ l : Fin seq[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K := by
      intro i hi
      have hiI := (Finset.mem_sdiff.mp hi).1
      have hnotU := (Finset.mem_sdiff.mp hi).2
      simp only [I_U, Finset.mem_filter, hiI, true_and, not_exists] at hnotU
      obtain ⟨l, h1 | h2 | h3⟩ := (Finset.mem_filter.mp hiI).2
      · obtain ⟨K, hK, hc0, hcl⟩ := h1; exact ⟨K, hK, l, hc0, hcl⟩
      · exact absurd h2 (hnotU 0)
      · exact absurd h3 (hnotU l.succ)
    have hI_K_le : I_K.card ≤ ∑ K ∈ S_K, K.card / 2 := by
      let IK_in : Finset (Fin N) → Finset (Fin seq.length) := fun K =>
        I_K.filter (fun i => ∃ l : Fin seq[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K)
      have hcov : I_K ⊆ S_K.biUnion IK_in := fun i hi => by
        obtain ⟨K, hK, l, hc0, hcl⟩ := hIK_ex i hi
        exact Finset.mem_biUnion.mpr ⟨K, hK, Finset.mem_filter.mpr ⟨hi, l, hc0, hcl⟩⟩
      have hperK : ∀ K ∈ S_K, 2 * (IK_in K).card ≤ K.card := by
        intro K hK
        have hex_l : ∀ i : {i // i ∈ IK_in K}, ∃ l : Fin seq[i.1], c ⟨i.1, 0⟩ ∈ K ∧ c ⟨i.1, l.succ⟩ ∈ K :=
          fun i => (Finset.mem_filter.mp i.2).2
        choose fl hfl using hex_l
        let S0 := (Finset.univ : Finset {i // i ∈ IK_in K}).image (fun i => c ⟨i.1, 0⟩)
        let S1 := (Finset.univ : Finset {i // i ∈ IK_in K}).image (fun i => c ⟨i.1, (fl i).succ⟩)
        have hdisj01 : Disjoint S0 S1 := by
          rw [Finset.disjoint_left]; intro x hx0 hx1
          rcases Finset.mem_image.mp hx0 with ⟨i, _, rfl⟩
          rcases Finset.mem_image.mp hx1 with ⟨j, _, hEq⟩
          have hc := c.injective hEq.symm
          have hij : i.1 = j.1 := congrArg Sigma.fst hc
          have h0s : (0 : Fin (seq[i.1] + 1)).val = ((fl j).succ : Fin (seq[j.1] + 1)).val := by
            have h2 := (Sigma.ext_iff.mp hc).2
            rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
            dsimp only at hij h2
            subst hij
            exact congrArg Fin.val (eq_of_heq h2)
          simp at h0s
        have hsubK : S0 ∪ S1 ⊆ K := Finset.union_subset
          (fun x hx => by rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact (hfl i).1)
          (fun x hx => by rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact (hfl i).2)
        have hc0 : S0.card = (IK_in K).card := by
          dsimp only [S0]
          rw [Finset.card_image_of_injective (f := fun (i : {i // i ∈ IK_in K}) => c ⟨i.1, 0⟩) _
                (fun i₁ i₂ h => Subtype.ext (congrArg Sigma.fst (c.injective h))),
              Finset.card_univ, Fintype.card_coe]
        have hc1 : S1.card = (IK_in K).card := by
          dsimp only [S1]
          rw [Finset.card_image_of_injective (f := fun (i : {i // i ∈ IK_in K}) => c ⟨i.1, (fl i).succ⟩) _
                (fun i₁ i₂ h => Subtype.ext (congrArg Sigma.fst (c.injective h))),
              Finset.card_univ, Fintype.card_coe]
        have hle := Finset.card_le_card hsubK
        rw [Finset.card_union_of_disjoint hdisj01, hc0, hc1] at hle; omega
      calc I_K.card ≤ (S_K.biUnion IK_in).card := Finset.card_le_card hcov
        _ ≤ ∑ K ∈ S_K, (IK_in K).card := Finset.card_biUnion_le
        _ ≤ ∑ K ∈ S_K, K.card / 2 := Finset.sum_le_sum (fun K hK => by have := hperK K hK; omega)
    have hsplit := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun i : Fin seq.length => ∃ l : Fin (seq[i] + 1), c ⟨i, l⟩ ∈ U) I)
    change I_K.card + I_U.card = I.card at hsplit
    omega
  rcases hArr R hRle with hred | hblue
  ·
    obtain ⟨c⟩ := hred
    left
    let I := Finset.univ.filter (fun i : Fin a.length =>
      ∃ l : Fin a[i], (∃ K ∈ Ks_R, c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K) ∨ c ⟨i, 0⟩ ∈ X_R ∨ c ⟨i, l.succ⟩ ∈ X_R)
    have hI := hcount_abs a ha R c Ks_R hKsR_sub X_R
    refine starForestL_drop_of_absorbed ha _ hr₁ c I hI (fun i hi l => ?_)
    have hadj := c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
    rcases hadj with hRH | ⟨_, hK⟩ | ⟨_, hX⟩
    · exact hRH
    · exfalso; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, Or.inl hK⟩)
    · exfalso; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, Or.inr hX⟩)
  ·
    obtain ⟨c⟩ := hblue
    right
    let I := Finset.univ.filter (fun i : Fin b.length =>
      ∃ l : Fin b[i], (∃ K ∈ Ks_B, c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K) ∨ c ⟨i, 0⟩ ∈ X_B ∨ c ⟨i, l.succ⟩ ∈ X_B)
    have hI := hcount_abs b hb (G \ R) c Ks_B Finset.sdiff_subset X_B
    refine starForestL_drop_of_absorbed hb _ hr₂ c I hI (fun i hi l => ?_)
    have hadj := c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
    rcases hadj with ⟨hG, hnotR⟩
    have hnot_RH : ¬ R_H.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := fun h => hnotR (Or.inl h)
    have hnot_KsR : ¬ ∃ K ∈ Ks_R, c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K := fun h => hnotR (Or.inr (Or.inl ⟨hG, h⟩))
    have hnot_KsB : ¬ ∃ K ∈ Ks_B, c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, Or.inl h⟩)
    have hnot_XR : ¬ (c ⟨i, 0⟩ ∈ X_R ∨ c ⟨i, l.succ⟩ ∈ X_R) := fun h => hnotR (Or.inr (Or.inr ⟨hG, h⟩))
    have hnot_XB : ¬ (c ⟨i, 0⟩ ∈ X_B ∨ c ⟨i, l.succ⟩ ∈ X_B) := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, Or.inr h⟩)
    have hx_notX : c ⟨i, 0⟩ ∉ X := fun hx => by
      by_cases hxr : c ⟨i, 0⟩ ∈ X_R
      · exact hnot_XR (Or.inl hxr)
      · exact hnot_XB (Or.inl (Finset.mem_sdiff.mpr ⟨hx, hxr⟩))
    have hy_notX : c ⟨i, l.succ⟩ ∉ X := fun hy => by
      by_cases hyr : c ⟨i, l.succ⟩ ∈ X_R
      · exact hnot_XR (Or.inr hyr)
      · exact hnot_XB (Or.inr (Finset.mem_sdiff.mpr ⟨hy, hyr⟩))
    have hGrem : G_rem.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := by
      have haux : ∀ L : List (Finset (Fin N)), (∀ K ∈ L, ¬ (c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K)) →
          ∀ (H : SimpleGraph (Fin N)), H.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) → (delIntEdgesList H L).Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := by
        intro L; induction L with
        | nil => intro _ H hH; exact hH
        | cons K L' ihL =>
          intro hnot H hH
          refine ihL (fun K' hK' => hnot K' (List.mem_cons_of_mem _ hK')) (delIntEdges H K) ?_
          rw [delIntEdges_adj]; exact ⟨hH, hnot K (List.mem_cons_self ..)⟩
      refine haux Ks (fun K hK hboth => ?_) G hG
      by_cases hKR : K ∈ Ks_R
      · exact hnot_KsR ⟨K, hKR, hboth⟩
      · exact hnot_KsB ⟨K, Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hK, hKR⟩, hboth⟩
    exact ⟨⟨hGrem, hx_notX, hy_notX⟩, hnot_RH⟩
lemma countGe_append (a b : List ℕ) (k : ℕ) : countGe (a ++ b) k = countGe a k + countGe b k := by
  simp [countGe, List.filter_append, List.length_append]
lemma countGe_replicate (m v k : ℕ) : countGe (List.replicate m v) k = if k ≤ v then m else 0 := by
  by_cases h : k ≤ v <;> simp [countGe, h]
lemma seqOfCounts_succ (M : ℕ) (f : ℕ → ℕ) :
    seqOfCounts (M + 1) f = List.replicate (f (M + 1) - f (M + 2)) (M + 1) ++ seqOfCounts M f := by
  simp [seqOfCounts, List.range_succ, List.reverse_append]
lemma mem_seqOfCounts_bounds (M : ℕ) (f : ℕ → ℕ) {x : ℕ} (hx : x ∈ seqOfCounts M f) :
    1 ≤ x ∧ x ≤ M := by
  induction M with
  | zero => simp [seqOfCounts] at hx
  | succ M ih =>
    rw [seqOfCounts_succ, List.mem_append] at hx
    rcases hx with h1 | h2
    · rw [List.mem_replicate] at h1; omega
    · have := ih h2; omega
lemma seqOfCounts_pairwise_ge (M : ℕ) (f : ℕ → ℕ) :
    (seqOfCounts M f).Pairwise (· ≥ ·) := by
  induction M with
  | zero => simp [seqOfCounts]
  | succ M ih =>
    rw [seqOfCounts_succ, List.pairwise_append]
    refine ⟨?_, ih, ?_⟩
    · rw [List.pairwise_replicate]; exact Or.inr (le_refl _)
    · intro a ha b hb
      rw [List.mem_replicate] at ha
      have := mem_seqOfCounts_bounds M f hb
      omega
lemma countGe_seqOfCounts_aux (M : ℕ) (f : ℕ → ℕ)
    (hanti : ∀ x y, 1 ≤ x → x ≤ y → f y ≤ f x) :
    (∀ x, M < x → countGe (seqOfCounts M f) x = 0) ∧
    (∀ x, 1 ≤ x → x ≤ M → countGe (seqOfCounts M f) x = f x - f (M + 1)) := by
  induction M with
  | zero =>
    refine ⟨fun x _ => by simp [seqOfCounts, countGe], fun x h1 h2 => by omega⟩
  | succ M ih =>
    rcases ih with ⟨hgt, hle⟩
    constructor
    · intro x hx
      rw [seqOfCounts_succ, countGe_append, countGe_replicate, if_neg (by omega), hgt x (by omega)]
    · intro x hx1 hxle
      rw [seqOfCounts_succ, countGe_append, countGe_replicate, if_pos hxle]
      change (f (M + 1) - f (M + 2)) + countGe (seqOfCounts M f) x = f x - f (M + 2)
      by_cases hEq : x = M + 1
      · subst hEq; rw [hgt (M + 1) (by omega)]; omega
      · have hxM : x ≤ M := by omega
        rw [hle x hx1 hxM]
        have hf1 : f (M + 2) ≤ f (M + 1) := hanti (M + 1) (M + 2) (by omega) (by omega)
        have hf2 : f (M + 1) ≤ f x := hanti x (M + 1) hx1 (by omega)
        omega
lemma countGe_seqOfCounts {M : ℕ} {f : ℕ → ℕ}
    (hanti : ∀ x y, 1 ≤ x → x ≤ y → f y ≤ f x)
    (hzero : ∀ x, M < x → f x = 0) :
    ∀ x, 1 ≤ x → countGe (seqOfCounts M f) x = f x := by
  intro x hx1
  rcases countGe_seqOfCounts_aux M f hanti with ⟨hgt, hle⟩
  by_cases hxM : x ≤ M
  · rw [hle x hx1 hxM, hzero (M + 1) (by omega), Nat.sub_zero]
  · rw [hgt x (by omega), hzero x (by omega)]
lemma isValidSeq_seqOfCounts {M : ℕ} {f : ℕ → ℕ}
    (hanti : ∀ x y, 1 ≤ x → x ≤ y → f y ≤ f x)
    (hzero : ∀ x, M < x → f x = 0) (hpos : 1 ≤ f 1) :
    IsValidSeq (seqOfCounts M f) := by
  have hcnt1 : countGe (seqOfCounts M f) 1 = f 1 := countGe_seqOfCounts hanti hzero 1 le_rfl
  have hne : seqOfCounts M f ≠ [] := by
    intro h; rw [h] at hcnt1; simp [countGe] at hcnt1; omega
  exact ⟨hne, fun x hx => (mem_seqOfCounts_bounds M f hx).1, seqOfCounts_pairwise_ge M f⟩
lemma remCountAt_antitone (a : List ℕ) (v c t h : ℕ) {x y : ℕ} (hxy : x ≤ y) :
    remCountAt a v c t h y ≤ remCountAt a v c t h x := by
  unfold remCountAt
  exact Finset.sup_mono (Finset.Icc_subset_Icc hxy le_rfl)
lemma remCountAt_gt_head (a : List ℕ) (v c t h : ℕ) {x : ℕ} (hx : a.headD 0 < x) :
    remCountAt a v c t h x = 0 := by
  unfold remCountAt
  have hemp : Finset.Icc x (a.headD 0) = ∅ := Finset.Icc_eq_empty (by omega)
  rw [hemp, Finset.sup_empty]; rfl
lemma isValidSeq_exactRemSeq (a : List ℕ) (v c t h : ℕ)
    (hpos : 1 ≤ remCountAt a v c t h 1) :
    IsValidSeq (exactRemSeq a v c t h) :=
  isValidSeq_seqOfCounts (fun _ _ _ hxy => remCountAt_antitone a v c t h hxy)
    (fun _ hx => remCountAt_gt_head a v c t h hx) hpos
lemma countGe_exactRemSeq (a : List ℕ) (v c t h : ℕ) {x : ℕ} (hx : 1 ≤ x) :
    countGe (exactRemSeq a v c t h) x = remCountAt a v c t h x :=
  countGe_seqOfCounts (fun _ _ _ hxy => remCountAt_antitone a v c t h hxy)
    (fun _ hx' => remCountAt_gt_head a v c t h hx') x hx
lemma list_eq_of_perm_sorted {l₁ l₂ : List ℕ} (hp : l₁.Perm l₂)
    (h1 : l₁.Pairwise (· ≤ ·)) (h2 : l₂.Pairwise (· ≤ ·)) : l₁ = l₂ :=
  hp.eq_of_pairwise' h1 h2
lemma sublist_take_sum_le {L s : List ℕ} (hL : L.Pairwise (· ≤ ·)) (hsub : s.Sublist L) :
    ((L.take s.length).map (· + 1)).sum ≤ (s.map (· + 1)).sum := by
  induction L generalizing s with
  | nil =>
    cases hsub; simp
  | cons x L' ih =>
    rcases List.pairwise_cons.mp hL with ⟨hx, hL'⟩
    cases hsub with
    | cons _ h =>
      cases s with
      | nil => simp
      | cons b t =>
        simp only [List.length_cons, List.take_succ_cons, List.map_cons, List.sum_cons]
        have hxb : x ≤ b := hx b (h.subset (List.mem_cons_self ..))
        have ht_sub : t.Sublist L' := List.Sublist.trans (List.sublist_cons_self b t) h
        have hih := ih hL' ht_sub
        omega
    | cons_cons _ h =>
      simp only [List.length_cons, List.take_succ_cons, List.map_cons, List.sum_cons]
      have hih := ih hL' h
      omega
lemma sort_sublist_of_subset {n : ℕ} {A B : Finset (Fin n)} (hAB : A ⊆ B) :
    (A.sort (· ≤ ·)).Sublist (B.sort (· ≤ ·)) := by
  apply List.sublist_of_subperm_of_pairwise _ (A.pairwise_sort (· ≤ ·)) (B.pairwise_sort (· ≤ ·))
  apply List.subperm_of_subset (A.sort_nodup (· ≤ ·))
  intro j hj
  exact (Finset.mem_sort _).mpr (hAB ((Finset.mem_sort _).mp hj))
set_option maxHeartbeats 800000 in
theorem surviving_starForestL_of_internal {N : ℕ} {G G_rem R_H R_K : SimpleGraph (Fin N)}
    (hRH_le : R_H ≤ G_rem) :
    (hRK_le : R_K ≤ G \ G_rem) →
    {a : List ℕ} → (ha : IsValidSeq a) →
    (hcopy : (starForestL a).IsContained (R_H ⊔ R_K)) →
    (V_R : Finset (Fin N)) → (b_R c_R t_R h_R : ℕ) → (H_R : Finset (Fin N)) →
    (hVR : ∀ x y, R_K.Adj x y → x ∈ V_R ∧ y ∈ V_R) →
    (hbR : ∑ v ∈ V_R, G_rem.degree v ≤ b_R) →
    (hcR : ∀ (c : (starForestL a).Copy (R_H ⊔ R_K)),
      (Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin a[i], R_K.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))).card ≤ c_R) →
    (hHR_card : H_R.card ≤ h_R) →
    (hHR_deg : ∀ v ∈ V_R \ H_R, R_K.degree v + G_rem.degree v ≤ t_R) →
    (hpos : 1 ≤ remCountAt a (V_R.card + b_R) c_R t_R h_R 1) →
    (starForestL (exactRemSeq a (V_R.card + b_R) c_R t_R h_R)).IsContained R_H := by
  intro _ a ha hcopy V_R b_R c_R t_R h_R H_R hVR hbR hcR hHR_card hHR_deg hpos
  obtain ⟨c⟩ := hcopy
  let I_abs : Finset (Fin a.length) :=
    Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin a[i], R_K.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
  let I_surv : Finset (Fin a.length) := Finset.univ \ I_abs
  let L_surv : List (Fin a.length) := I_surv.sort (· ≤ ·)
  let a_surv : List ℕ := L_surv.map (fun i => a[i])
  have hIabs_le : I_abs.card ≤ c_R := hcR c
  have hcnt_le : ∀ x, 1 ≤ x → remCountAt a (V_R.card + b_R) c_R t_R h_R x ≤ countGe a_surv x := by
    intro x hx1
    unfold remCountAt
    refine Finset.sup_le (fun z hz => ?_)
    have hxz : x ≤ z := (Finset.mem_Icc.mp hz).1
    let J := I_abs.filter (fun i => z ≤ a[i])
    let J_surv := I_surv.filter (fun i => z ≤ a[i])
    have hsplit_z : countGe a z = J_surv.card + J.card := by
      rw [countGe_eq_card_fin]
      have hun : Finset.univ.filter (fun i : Fin a.length => z ≤ a[i]) = J_surv ∪ J := by
        ext i; simp only [J_surv, J, I_surv, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
        tauto
      have hdisj : Disjoint J_surv J := by
        rw [Finset.disjoint_left]; intro i h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
      rw [hun, Finset.card_union_of_disjoint hdisj]
    have hJsurv_le : J_surv.card ≤ countGe a_surv x := by
      have h1 : J_surv.card = (L_surv.filter (fun i => decide (z ≤ a[i]))).length := by
        have hperm : (L_surv.filter (fun i => decide (z ≤ a[i]))).Perm (J_surv.sort (· ≤ ·)) := by
          refine (List.perm_ext_iff_of_nodup ((Finset.sort_nodup _ _).filter _) (Finset.sort_nodup _ _)).mpr ?_
          intro i; simp [J_surv, Finset.mem_sort]
        rw [← Finset.length_sort (s := J_surv) (r := (· ≤ ·)), ← hperm.length_eq]
      have h2 : countGe a_surv z = (L_surv.filter (fun i => decide (z ≤ a[i]))).length := by
        simp only [countGe, a_surv, List.filter_map, Function.comp_def, List.length_map]
      have h3 : countGe a_surv z ≤ countGe a_surv x := by
        simp only [countGe_eq_card_fin]
        exact Finset.card_le_card fun _ hj =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz.trans (Finset.mem_filter.mp hj).2⟩
      omega
    have hVbud : ∑ i ∈ J, (a[i] + 1) ≤ V_R.card + b_R := by
      have hcen_in : ∀ i ∈ J, c ⟨i, 0⟩ ∈ V_R := fun i hi => by
        obtain ⟨l, hl⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
        exact (hVR _ _ hl).1
      let S_all : Finset (Fin N) := J.biUnion (fun i => (Finset.univ : Finset (Fin (a[i] + 1))).image (fun l => c ⟨i, l⟩))
      have hS_card : S_all.card = ∑ i ∈ J, (a[i] + 1) := by
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.card_image_of_injective (f := fun l : Fin (a[i] + 1) => c ⟨i, l⟩) _ (fun l₁ l₂ h => by
            have := c.injective h; exact eq_of_heq (Sigma.ext_iff.mp this).2), Finset.card_univ, Fintype.card_fin]
        · intro i₁ _ i₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]; intro v h1 h2
          rcases Finset.mem_image.mp h1 with ⟨l₁, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨l₂, _, hEq⟩
          exact hne (congrArg Sigma.fst (c.injective hEq.symm))
      have hsplit_V : (S_all ∩ V_R).card + (S_all \ V_R).card = S_all.card := by
        rw [add_comm]; exact Finset.card_sdiff_add_card_inter S_all V_R
      have hin_le : (S_all ∩ V_R).card ≤ V_R.card := Finset.card_le_card Finset.inter_subset_right
      have hout_sub : S_all \ V_R ⊆ J.biUnion (fun i => G_rem.neighborFinset (c ⟨i, 0⟩)) := by
        intro v hv
        rcases Finset.mem_sdiff.mp hv with ⟨hvS, hvnot⟩
        rcases Finset.mem_biUnion.mp hvS with ⟨i, hiJ, hvi⟩
        rcases Finset.mem_image.mp hvi with ⟨l, _, rfl⟩
        refine Finset.mem_biUnion.mpr ⟨i, hiJ, (mem_neighborFinset _ _ _).mpr ?_⟩
        by_cases hl0 : l = 0
        · subst hl0; exact absurd (hcen_in i hiJ) hvnot
        · obtain ⟨l', rfl⟩ := Fin.exists_succ_eq.mpr hl0
          have hadj := c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l')
          rcases hadj with hRH | hRK
          · exact hRH_le hRH
          · exact absurd (hVR _ _ hRK).2 hvnot
      have hout_le : (S_all \ V_R).card ≤ b_R := by
        calc (S_all \ V_R).card ≤ (J.biUnion (fun i => G_rem.neighborFinset (c ⟨i, 0⟩))).card := Finset.card_le_card hout_sub
          _ ≤ ∑ i ∈ J, (G_rem.neighborFinset (c ⟨i, 0⟩)).card := Finset.card_biUnion_le
          _ = ∑ i ∈ J, G_rem.degree (c ⟨i, 0⟩) := Finset.sum_congr rfl (fun i _ => G_rem.card_neighborFinset_eq_degree _)
          _ = ∑ v ∈ J.image (fun i => c ⟨i, 0⟩), G_rem.degree v := by
            rw [Finset.sum_image (f := fun v => G_rem.degree v) (g := fun i : Fin a.length => c ⟨i, 0⟩)
              (fun i₁ _ i₂ _ h => congrArg Sigma.fst (c.injective h))]
          _ ≤ ∑ v ∈ V_R, G_rem.degree v := Finset.sum_le_sum_of_subset (fun v hv => by
            rcases Finset.mem_image.mp hv with ⟨i, hiJ, rfl⟩; exact hcen_in i hiJ)
          _ ≤ b_R := hbR
      omega
    let J_lo := J.filter (fun i => a[i] ≤ t_R)
    let J_hi := J.filter (fun i => t_R < a[i])
    have hJhi_le : J_hi.card ≤ h_R := by
      have hinHR : ∀ i ∈ J_hi, c ⟨i, 0⟩ ∈ H_R := fun i hi => by
        have hiJ := (Finset.mem_filter.mp hi).1
        have hgt : t_R < a[i] := (Finset.mem_filter.mp hi).2
        have hcen : c ⟨i, 0⟩ ∈ V_R := by
          obtain ⟨l, hl⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hiJ).1).2
          exact (hVR _ _ hl).1
        by_contra hnotH
        have hdeg_le := hHR_deg (c ⟨i, 0⟩) (Finset.mem_sdiff.mpr ⟨hcen, hnotH⟩)
        let leaves := (Finset.univ : Finset (Fin a[i])).image (fun l => c ⟨i, l.succ⟩)
        have hlf_card : leaves.card = a[i] := by
          dsimp only [leaves]
          rw [Finset.card_image_of_injective (f := fun l : Fin a[i] => c ⟨i, l.succ⟩) _ (fun l₁ l₂ h => by
            have hc := c.injective h
            exact Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp hc).2)),
              Finset.card_univ, Fintype.card_fin]
        have hlf_sub : leaves ⊆ R_K.neighborFinset (c ⟨i, 0⟩) ∪ G_rem.neighborFinset (c ⟨i, 0⟩) := fun v hv => by
          rcases Finset.mem_image.mp hv with ⟨l, _, rfl⟩
          have hadj := c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
          rcases hadj with hRH | hRK
          · exact Finset.mem_union_right _ ((mem_neighborFinset _ _ _).mpr (hRH_le hRH))
          · exact Finset.mem_union_left _ ((mem_neighborFinset _ _ _).mpr hRK)
        have hle := le_trans (Finset.card_le_card hlf_sub) (Finset.card_union_le _ _)
        rw [hlf_card, R_K.card_neighborFinset_eq_degree, G_rem.card_neighborFinset_eq_degree] at hle
        omega
      calc J_hi.card = (J_hi.image (fun i => c ⟨i, 0⟩)).card := by
            rw [Finset.card_image_of_injective (f := fun i : Fin a.length => c ⟨i, 0⟩) _
              (fun i₁ i₂ h => congrArg Sigma.fst (c.injective h))]
        _ ≤ H_R.card := Finset.card_le_card (fun v hv => by
            rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩; exact hinHR i hi)
        _ ≤ h_R := hHR_card
    let L_lo := (a.filter (fun s => decide (z ≤ s ∧ s ≤ t_R))).reverse
    let L_hi_all := (a.filter (fun s => decide (z ≤ s ∧ t_R < s))).reverse
    have hLlo_sort : L_lo.Pairwise (· ≤ ·) := by
      rw [List.pairwise_reverse]; exact (ha.2.2.filter _).imp (fun h => h)
    have hLhi_sort : L_hi_all.Pairwise (· ≤ ·) := by
      rw [List.pairwise_reverse]; exact (ha.2.2.filter _).imp (fun h => h)
    have hmerge_pw : ∀ l : List ℕ, (l.mergeSort (· ≤ ·)).Pairwise (· ≤ ·) := fun l => by
      have hp := List.pairwise_mergeSort (le := fun x y : ℕ => decide (x ≤ y))
        (fun _ _ _ h1 h2 => decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
        (fun x y => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total x y) l
      exact hp.imp (fun h => of_decide_eq_true h)
    have hlows_eq : (a.filter (fun s => decide (z ≤ s ∧ s ≤ t_R))).mergeSort (· ≤ ·) = L_lo :=
      list_eq_of_perm_sorted ((List.mergeSort_perm _ _).trans (List.reverse_perm _).symm)
        (hmerge_pw _) hLlo_sort
    have hhighs_eq : (a.filter (fun s => decide (z ≤ s ∧ t_R < s))).mergeSort (· ≤ ·) = L_hi_all :=
      list_eq_of_perm_sorted ((List.mergeSort_perm _ _).trans (List.reverse_perm _).symm)
        (hmerge_pw _) hLhi_sort
    have happ_sort : (L_lo ++ L_hi_all.take h_R).Pairwise (· ≤ ·) := by
      rw [List.pairwise_append]
      refine ⟨hLlo_sort, hLhi_sort.take, fun u hu v hv => ?_⟩
      have hu' := List.mem_filter.mp (List.mem_reverse.mp hu)
      have hv' := List.mem_filter.mp (List.mem_reverse.mp (List.mem_of_mem_take hv))
      simp only [decide_eq_true_eq] at hu' hv'; omega
    have helig_eq : eligList a z t_R h_R = L_lo ++ L_hi_all.take h_R := by
      unfold eligList; dsimp only; rw [hlows_eq, hhighs_eq]
      exact list_eq_of_perm_sorted (List.mergeSort_perm _ _) (hmerge_pw _) happ_sort
    let sub_lo := ((J_lo.sort (· ≤ ·)).map (fun i => a[i])).reverse
    let sub_hi := ((J_hi.sort (· ≤ ·)).map (fun i => a[i])).reverse
    have hsub_lo : sub_lo.Sublist L_lo := by
      have hS := sort_sublist_of_subset (show J_lo ⊆ Finset.univ.filter (fun i : Fin a.length => decide (z ≤ a[i] ∧ a[i] ≤ t_R) = true) from
        fun i hi => by
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          simp only [decide_eq_true_eq]
          exact ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2, (Finset.mem_filter.mp hi).2⟩)
      have hm := hS.map (fun i : Fin a.length => a[i])
      rw [sort_filter_univ_map_eq_filter (P := fun s => decide (z ≤ s ∧ s ≤ t_R))] at hm
      exact hm.reverse
    have hsub_hi : sub_hi.Sublist L_hi_all := by
      have hS := sort_sublist_of_subset (show J_hi ⊆ Finset.univ.filter (fun i : Fin a.length => decide (z ≤ a[i] ∧ t_R < a[i]) = true) from
        fun i hi => by
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          simp only [decide_eq_true_eq]
          exact ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2, (Finset.mem_filter.mp hi).2⟩)
      have hm := hS.map (fun i : Fin a.length => a[i])
      rw [sort_filter_univ_map_eq_filter (P := fun s => decide (z ≤ s ∧ t_R < s))] at hm
      exact hm.reverse
    have hlen_lo : sub_lo.length = J_lo.card := by simp [sub_lo, Finset.length_sort]
    have hlen_hi : sub_hi.length = J_hi.card := by simp [sub_hi, Finset.length_sort]
    have hJ_card_eq : J_lo.card + J_hi.card = J.card := by
      have hun : J_lo ∪ J_hi = J := by
        ext i; simp only [J_lo, J_hi, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
        · intro hi
          by_cases h : a[i] ≤ t_R
          · exact Or.inl ⟨hi, h⟩
          · exact Or.inr ⟨hi, Nat.lt_of_not_ge h⟩
      have hd : Disjoint J_lo J_hi := by
        rw [Finset.disjoint_left]; intro i h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      rw [← Finset.card_union_of_disjoint hd, hun]
    have hsum_lo : (sub_lo.map (· + 1)).sum = ∑ i ∈ J_lo, (a[i] + 1) := by
      simp only [sub_lo, List.map_reverse, List.sum_reverse, List.map_map]
      have htf : (J_lo.sort (· ≤ ·)).toFinset = J_lo := by ext i; simp
      have hls := List.sum_toFinset (fun i : Fin a.length => a[i] + 1) (J_lo.sort_nodup (· ≤ ·))
      rw [htf] at hls; exact hls.symm
    have hsum_hi : (sub_hi.map (· + 1)).sum = ∑ i ∈ J_hi, (a[i] + 1) := by
      simp only [sub_hi, List.map_reverse, List.sum_reverse, List.map_map]
      have htf : (J_hi.sort (· ≤ ·)).toFinset = J_hi := by ext i; simp
      have hls := List.sum_toFinset (fun i : Fin a.length => a[i] + 1) (J_hi.sort_nodup (· ≤ ·))
      rw [htf] at hls; exact hls.symm
    have hsum_J_eq : ∑ i ∈ J_lo, (a[i] + 1) + ∑ i ∈ J_hi, (a[i] + 1) = ∑ i ∈ J, (a[i] + 1) := by
      have hun : J_lo ∪ J_hi = J := by
        ext i; simp only [J_lo, J_hi, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
        · intro hi
          by_cases h : a[i] ≤ t_R
          · exact Or.inl ⟨hi, h⟩
          · exact Or.inr ⟨hi, Nat.lt_of_not_ge h⟩
      have hd : Disjoint J_lo J_hi := by
        rw [Finset.disjoint_left]; intro i h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      rw [← Finset.sum_union hd, hun]
    let sub' := sub_lo ++ (L_hi_all.take h_R).take sub_hi.length
    have htake_eq : (L_hi_all.take h_R).take sub_hi.length = L_hi_all.take sub_hi.length := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    have hsub'_sub : sub'.Sublist (eligList a z t_R h_R) := by
      rw [helig_eq]
      exact hsub_lo.append (List.take_sublist _ _)
    have hsub'_len : sub'.length = J.card := by
      dsimp only [sub']; rw [List.length_append, htake_eq, List.length_take, Nat.min_eq_left hsub_hi.length_le, hlen_lo, hlen_hi, hJ_card_eq]
    have hsub'_sum : (sub'.map (· + 1)).sum ≤ V_R.card + b_R := by
      dsimp only [sub']; rw [List.map_append, List.sum_append, htake_eq]
      have h1 := sublist_take_sum_le hLhi_sort hsub_hi
      omega
    have hJ_le_c : J.card ≤ c_R := le_trans (Finset.card_le_card (Finset.filter_subset _ _)) hIabs_le
    have hgreedy : sub'.length ≤ greedyAbsorbCount (eligList a z t_R h_R) (V_R.card + b_R) c_R :=
      sublist_length_le_greedyAbsorbCount (helig_eq ▸ happ_sort) hsub'_sub
        (hsub'_len.symm ▸ hJ_le_c) hsub'_sum
    rw [hsub'_len] at hgreedy
    omega
  have ha_surv_ne : a_surv ≠ [] := by
    have h1 := hcnt_le 1 le_rfl
    intro h; rw [h] at h1; simp [countGe] at h1; omega
  have ha_surv_valid : IsValidSeq a_surv := by
    refine ⟨ha_surv_ne, ?_, ?_⟩
    · intro x hx
      rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
      exact isValidSeq_pos ha i
    · rw [List.pairwise_iff_getElem]
      intro j₁ j₂ hj₁ hj₂ hlt
      have hj₁' : j₁ < L_surv.length := by rwa [List.length_map] at hj₁
      have hj₂' : j₂ < L_surv.length := by rwa [List.length_map] at hj₂
      simp only [a_surv, List.getElem_map]
      have hLsort := I_surv.pairwise_sort (· ≤ ·)
      rw [List.pairwise_iff_getElem] at hLsort
      exact isValidSeq_antitone ha (hLsort j₁ j₂ hj₁' hj₂' hlt)
  have hcopy_surv : (starForestL a_surv).IsContained R_H := by
    have hL_nd : L_surv.Nodup := I_surv.sort_nodup (· ≤ ·)
    have hlen_L : a_surv.length = L_surv.length := List.length_map _
    have hget_asurv : ∀ (j : Fin a_surv.length), a_surv[j] = a[L_surv[j.val]'(by omega)] := fun j =>
      List.getElem_map (f := fun i => a[i]) (i := j.val) (h := j.isLt)
    have hlt_asurv : ∀ (j : Fin a_surv.length) (l : Fin (a_surv[j] + 1)), l.val < a[L_surv[j.val]'(by omega)] + 1 :=
      fun j l => by rw [← hget_asurv j]; exact l.isLt
    let emb : (starForestL a_surv).Copy R_H :=
      { toHom :=
          { toFun := fun ⟨j, l⟩ => c ⟨L_surv[j.val]'(by omega), ⟨l.val, hlt_asurv j l⟩⟩
            map_rel' := by
              intro u v huv
              unfold starForestL at huv; rw [starForest_adj] at huv
              rcases u with ⟨ju, lu⟩; rcases v with ⟨jv, lv⟩
              rcases huv with ⟨hne, hjeq, h0⟩
              dsimp only at hjeq h0; subst hjeq
              dsimp only
              have hmemS : L_surv[ju.val]'(by omega) ∈ I_surv := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
              have hnotAbs : L_surv[ju.val]'(by omega) ∉ I_abs := (Finset.mem_sdiff.mp hmemS).2
              have hnoRK : ∀ l : Fin a[L_surv[ju.val]'(by omega)],
                  ¬ R_K.Adj (c ⟨L_surv[ju.val]'(by omega), 0⟩) (c ⟨L_surv[ju.val]'(by omega), l.succ⟩) := by
                intro l hl; exact hnotAbs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hl⟩)
              rcases h0 with hl0 | hl0
              · have hlv_pos : 0 < lv.val := by
                  by_contra h0'; push Not at h0'; apply hne; congr 1; exact Fin.ext (by omega)
                have hlv_lt : lv.val - 1 < a[L_surv[ju.val]'(by omega)] := by
                  have := hlt_asurv ju lv; omega
                let lf : Fin a[L_surv[ju.val]'(by omega)] := ⟨lv.val - 1, hlv_lt⟩
                have hl0_eq : (⟨lu.val, hlt_asurv ju lu⟩ : Fin (a[L_surv[ju.val]'(by omega)] + 1)) = 0 := Fin.ext hl0
                have hlv_eq : (⟨lv.val, hlt_asurv ju lv⟩ : Fin (a[L_surv[ju.val]'(by omega)] + 1)) = lf.succ :=
                  Fin.ext (by simp only [Fin.val_succ, lf]; omega)
                rw [hl0_eq, hlv_eq]
                have hadj := c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) (L_surv[ju.val]'(by omega)) lf)
                rcases hadj with hRH | hRK
                · exact hRH
                · exact absurd hRK (hnoRK lf)
              · have hlu_pos : 0 < lu.val := by
                  by_contra h0'; push Not at h0'; apply hne; congr 1; exact Fin.ext (by omega)
                have hlu_lt : lu.val - 1 < a[L_surv[ju.val]'(by omega)] := by
                  have := hlt_asurv ju lu; omega
                let lf : Fin a[L_surv[ju.val]'(by omega)] := ⟨lu.val - 1, hlu_lt⟩
                have hl0_eq : (⟨lv.val, hlt_asurv ju lv⟩ : Fin (a[L_surv[ju.val]'(by omega)] + 1)) = 0 := Fin.ext hl0
                have hlu_eq : (⟨lu.val, hlt_asurv ju lu⟩ : Fin (a[L_surv[ju.val]'(by omega)] + 1)) = lf.succ :=
                  Fin.ext (by simp only [Fin.val_succ, lf]; omega)
                rw [hl0_eq, hlu_eq]
                have hadj := c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) (L_surv[ju.val]'(by omega)) lf)
                rcases hadj with hRH | hRK
                · exact hRH.symm
                · exact absurd hRK (hnoRK lf) }
        injective' := by
          intro ⟨ju, lu⟩ ⟨jv, lv⟩ h
          have hc := c.injective h
          have hL_eq : L_surv[ju.val]'(by omega) = L_surv[jv.val]'(by omega) := congrArg Sigma.fst hc
          have hjeq : ju = jv := Fin.ext ((List.Nodup.getElem_inj_iff hL_nd).mp hL_eq)
          subst hjeq
          have h2 := (Sigma.ext_iff.mp hc).2
          dsimp only at h2
          have hleq := congrArg Fin.val (eq_of_heq h2)
          dsimp only at hleq
          exact congrArg (Sigma.mk ju) (Fin.ext hleq) }
    exact ⟨emb⟩
  refine starForestL_isContained_of_countGe_le (isValidSeq_exactRemSeq a _ _ _ _ hpos) ha_surv_valid
    (fun x hx1 => by rw [countGe_exactRemSeq a _ _ _ _ hx1]; exact hcnt_le x hx1) hcopy_surv
theorem arrows_of_internal_coloring {N : ℕ} {G G_rem R_K : SimpleGraph (Fin N)}
    (hGrem_le : G_rem ≤ G) (hRK_le : R_K ≤ G \ G_rem)
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    (V_R : Finset (Fin N)) (b_R c_R t_R h_R : ℕ) (H_R : Finset (Fin N))
    (hVR : ∀ x y, R_K.Adj x y → x ∈ V_R ∧ y ∈ V_R)
    (hbR : ∑ v ∈ V_R, G_rem.degree v ≤ b_R)
    (hcR : ∀ (F : SimpleGraph (Fin N)) (c : (starForestL a).Copy F),
      (Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin a[i], R_K.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))).card ≤ c_R)
    (hHR_card : H_R.card ≤ h_R)
    (hHR_deg : ∀ v ∈ V_R \ H_R, R_K.degree v + G_rem.degree v ≤ t_R)
    (hposA : 1 ≤ remCountAt a (V_R.card + b_R) c_R t_R h_R 1)
    (V_B : Finset (Fin N)) (b_B c_B t_B h_B : ℕ) (H_B : Finset (Fin N))
    (hVB : ∀ x y, ((G \ G_rem) \ R_K).Adj x y → x ∈ V_B ∧ y ∈ V_B)
    (hbB : ∑ v ∈ V_B, G_rem.degree v ≤ b_B)
    (hcB : ∀ (F : SimpleGraph (Fin N)) (c : (starForestL b).Copy F),
      (Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin b[i], ((G \ G_rem) \ R_K).Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))).card ≤ c_B)
    (hHB_card : H_B.card ≤ h_B)
    (hHB_deg : ∀ v ∈ V_B \ H_B, ((G \ G_rem) \ R_K).degree v + G_rem.degree v ≤ t_B)
    (hposB : 1 ≤ remCountAt b (V_B.card + b_B) c_B t_B h_B 1) :
    Arrows G_rem
      (starForestL (exactRemSeq a (V_R.card + b_R) c_R t_R h_R))
      (starForestL (exactRemSeq b (V_B.card + b_B) c_B t_B h_B)) := by
  intro R_H hRH_le
  set B_K := (G \ G_rem) \ R_K
  have hBK_le : B_K ≤ G \ G_rem := sdiff_le
  have hRle : R_H ⊔ R_K ≤ G := sup_le (le_trans hRH_le hGrem_le) (le_trans hRK_le sdiff_le)
  have hB_eq : G \ (R_H ⊔ R_K) = (G_rem \ R_H) ⊔ B_K := by
    ext x y
    simp only [SimpleGraph.sdiff_adj, SimpleGraph.sup_adj, B_K]
    constructor
    · rintro ⟨hG, hnot⟩
      by_cases hrem : G_rem.Adj x y
      · exact Or.inl ⟨hrem, fun h => hnot (Or.inl h)⟩
      · exact Or.inr ⟨⟨hG, hrem⟩, fun h => hnot (Or.inr h)⟩
    · rintro (⟨hrem, hnotRH⟩ | ⟨⟨hG, hnotrem⟩, hnotRK⟩)
      · refine ⟨hGrem_le hrem, fun h => h.elim hnotRH (fun hRK => (hRK_le hRK).2 hrem)⟩
      · refine ⟨hG, fun h => h.elim (fun hRH => hnotrem (hRH_le hRH)) hnotRK⟩
  rcases hArr (R_H ⊔ R_K) hRle with hred | hblue
  · left
    exact surviving_starForestL_of_internal hRH_le hRK_le ha hred V_R b_R c_R t_R h_R H_R
      hVR hbR (fun c => hcR _ c) hHR_card hHR_deg hposA
  · right
    rw [hB_eq] at hblue
    exact surviving_starForestL_of_internal sdiff_le hBK_le hb hblue V_B b_B c_B t_B h_B H_B
      hVB hbB (fun c => by convert hcB _ c) hHB_card (fun v hv => by convert hHB_deg v hv) hposB
lemma star_absorb_le_half_sum {N : ℕ} {S_K : Finset (Finset (Fin N))}
    {R_K F : SimpleGraph (Fin N)} {seq : List ℕ} (c : (starForestL seq).Copy F)
    (hRK_in : ∀ x y, R_K.Adj x y → ∃ K ∈ S_K, x ∈ K ∧ y ∈ K) :
    (Finset.univ.filter (fun i : Fin seq.length => ∃ l : Fin seq[i], R_K.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))).card ≤
      ∑ K ∈ S_K, K.card / 2 := by
  let I := Finset.univ.filter (fun i : Fin seq.length => ∃ l : Fin seq[i], R_K.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
  let IK_in : Finset (Fin N) → Finset (Fin seq.length) := fun K =>
    I.filter (fun i => ∃ l : Fin seq[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K)
  have hcov : I ⊆ S_K.biUnion IK_in := fun i hi => by
    obtain ⟨l, hl⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨K, hK, hc0, hcl⟩ := hRK_in _ _ hl
    exact Finset.mem_biUnion.mpr ⟨K, hK, Finset.mem_filter.mpr ⟨hi, l, hc0, hcl⟩⟩
  have hperK : ∀ K ∈ S_K, 2 * (IK_in K).card ≤ K.card := by
    intro K _
    have hex_l : ∀ i : {i // i ∈ IK_in K}, ∃ l : Fin seq[i.1], c ⟨i.1, 0⟩ ∈ K ∧ c ⟨i.1, l.succ⟩ ∈ K :=
      fun i => (Finset.mem_filter.mp i.2).2
    choose fl hfl using hex_l
    let S0 := (Finset.univ : Finset {i // i ∈ IK_in K}).image (fun i => c ⟨i.1, 0⟩)
    let S1 := (Finset.univ : Finset {i // i ∈ IK_in K}).image (fun i => c ⟨i.1, (fl i).succ⟩)
    have hdisj01 : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]; intro x hx0 hx1
      rcases Finset.mem_image.mp hx0 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hx1 with ⟨j, _, hEq⟩
      have hc := c.injective hEq.symm
      have hij : i.1 = j.1 := congrArg Sigma.fst hc
      have h0s : (0 : Fin (seq[i.1] + 1)).val = ((fl j).succ : Fin (seq[j.1] + 1)).val := by
        have h2 := (Sigma.ext_iff.mp hc).2
        rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
        dsimp only at hij h2; subst hij
        exact congrArg Fin.val (eq_of_heq h2)
      simp at h0s
    have hsubK : S0 ∪ S1 ⊆ K := Finset.union_subset
      (fun x hx => by rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact (hfl i).1)
      (fun x hx => by rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact (hfl i).2)
    have hc0 : S0.card = (IK_in K).card := by
      dsimp only [S0]
      rw [Finset.card_image_of_injective (f := fun (i : {i // i ∈ IK_in K}) => c ⟨i.1, 0⟩) _
            (fun i₁ i₂ h => Subtype.ext (congrArg Sigma.fst (c.injective h))),
          Finset.card_univ, Fintype.card_coe]
    have hc1 : S1.card = (IK_in K).card := by
      dsimp only [S1]
      rw [Finset.card_image_of_injective (f := fun (i : {i // i ∈ IK_in K}) => c ⟨i.1, (fl i).succ⟩) _
            (fun i₁ i₂ h => Subtype.ext (congrArg Sigma.fst (c.injective h))),
          Finset.card_univ, Fintype.card_coe]
    have hle := Finset.card_le_card hsubK
    rw [Finset.card_union_of_disjoint hdisj01, hc0, hc1] at hle; omega
  calc I.card ≤ (S_K.biUnion IK_in).card := Finset.card_le_card hcov
    _ ≤ ∑ K ∈ S_K, (IK_in K).card := Finset.card_biUnion_le
    _ ≤ ∑ K ∈ S_K, K.card / 2 := Finset.sum_le_sum (fun K hK => by have := hperK K hK; omega)
lemma sum_Grem_deg_biUnion {N : ℕ} {G : SimpleGraph (Fin N)} {D α β : ℕ}
    {Ks : List (Finset (Fin N))} (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, LovaszComp G D α β K)
    (S_K : Finset (Finset (Fin N))) (hSK : S_K ⊆ Ks.toFinset) :
    (S_K.biUnion id).card = ∑ K ∈ S_K, K.card ∧
    ∑ v ∈ S_K.biUnion id, (delIntEdgesList G Ks).degree v = ∑ K ∈ S_K, bdryDef G D K := by
  set G_rem := delIntEdgesList G Ks
  have hpd_SK : Set.Pairwise (S_K : Set (Finset (Fin N))) (Function.onFun Disjoint id) := by
    intro K₁ hK₁ K₂ hK₂ hne
    have h1 := List.mem_toFinset.mp (hSK hK₁)
    have h2 := List.mem_toFinset.mp (hSK hK₂)
    have haux : ∀ L : List (Finset (Fin N)), L.Pairwise Disjoint → K₁ ∈ L → K₂ ∈ L → Disjoint K₁ K₂ := by
      intro L; induction L with
      | nil => intro _ h _; simp at h
      | cons A L' ihL =>
        intro hpd ha hb
        rcases List.pairwise_cons.mp hpd with ⟨hA, hL'⟩
        rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with hbeq | hb'
        · exact absurd hbeq hne.symm
        · exact hA K₂ hb'
        · rw [hbeq]; exact (hA K₁ ha').symm
        · exact ihL hL' ha' hb'
    exact haux Ks hdisj h1 h2
  have hdeg_eq : ∀ K ∈ Ks, ∀ v ∈ K, G_rem.degree v = D - degIn G K v := by
    intro K hK v hv
    rw [degree_delIntEdgesList_of_mem G hdisj hK hv, (hcomp K hK).hdeg_G v hv]
  refine ⟨Finset.card_biUnion hpd_SK, ?_⟩
  rw [Finset.sum_biUnion hpd_SK]
  refine Finset.sum_congr rfl (fun K hK => ?_)
  unfold bdryDef
  exact Finset.sum_congr rfl (fun v hv => hdeg_eq K (List.mem_toFinset.mp (hSK hK)) v hv)
lemma adj_sdiff_delIntEdgesList {N : ℕ} {G : SimpleGraph (Fin N)}
    {Ks : List (Finset (Fin N))} {x y : Fin N}
    (h : (G \ delIntEdgesList G Ks).Adj x y) :
    G.Adj x y ∧ ∃ K ∈ Ks, x ∈ K ∧ y ∈ K := by
  refine ⟨h.1, ?_⟩
  by_contra hnot; push Not at hnot
  apply h.2
  exact (delIntEdgesList_adj_iff ..).mpr ⟨h.1, fun K hK ⟨hx, hy⟩ => hnot K hK hx hy⟩
theorem arrows_comp_split_exact {N : ℕ} {G : SimpleGraph (Fin N)} {D α β : ℕ}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    (Ks : List (Finset (Fin N))) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, LovaszComp G D α β K)
    (Ks_R : Finset (Finset (Fin N))) (hKsR : Ks_R ⊆ Ks.toFinset)
    (hposA : 1 ≤ remCountAt a (∑ K ∈ Ks_R, (K.card + bdryDef G D K)) (∑ K ∈ Ks_R, K.card / 2) D 0 1)
    (hposB : 1 ≤ remCountAt b (∑ K ∈ Ks.toFinset \ Ks_R, (K.card + bdryDef G D K))
      (∑ K ∈ Ks.toFinset \ Ks_R, K.card / 2) D 0 1) :
    Arrows (delIntEdgesList G Ks)
      (starForestL (exactRemSeq a (∑ K ∈ Ks_R, (K.card + bdryDef G D K)) (∑ K ∈ Ks_R, K.card / 2) D 0))
      (starForestL (exactRemSeq b (∑ K ∈ Ks.toFinset \ Ks_R, (K.card + bdryDef G D K))
        (∑ K ∈ Ks.toFinset \ Ks_R, K.card / 2) D 0)) := by
  set G_rem := delIntEdgesList G Ks
  set Ks_B := Ks.toFinset \ Ks_R
  set V_R := Ks_R.biUnion id
  set V_B := Ks_B.biUnion id
  have hVR_sum := sum_Grem_deg_biUnion hdisj hcomp Ks_R hKsR
  have hVB_sum := sum_Grem_deg_biUnion hdisj hcomp Ks_B Finset.sdiff_subset
  have hvR_eq : V_R.card + ∑ K ∈ Ks_R, bdryDef G D K = ∑ K ∈ Ks_R, (K.card + bdryDef G D K) := by
    rw [hVR_sum.1, Finset.sum_add_distrib]
  have hvB_eq : V_B.card + ∑ K ∈ Ks_B, bdryDef G D K = ∑ K ∈ Ks_B, (K.card + bdryDef G D K) := by
    rw [hVB_sum.1, Finset.sum_add_distrib]
  let R_K : SimpleGraph (Fin N) :=
    { Adj := fun x y => (G \ G_rem).Adj x y ∧ ∃ K ∈ Ks_R, x ∈ K ∧ y ∈ K
      symm := ⟨fun _ _ ⟨h1, K, hK, hx, hy⟩ => ⟨h1.symm, K, hK, hy, hx⟩⟩
      loopless := ⟨fun x ⟨h1, _⟩ => (G \ G_rem).loopless.irrefl x h1⟩ }
  have hRK_le : R_K ≤ G \ G_rem := fun _ _ h => h.1
  have hBK_in : ∀ x y, ((G \ G_rem) \ R_K).Adj x y → ∃ K ∈ Ks_B, x ∈ K ∧ y ∈ K := by
    intro x y ⟨hsd, hnotR⟩
    obtain ⟨_, K, hK, hx, hy⟩ := adj_sdiff_delIntEdgesList hsd
    have hKnot : K ∉ Ks_R := fun hKR => hnotR ⟨hsd, K, hKR, hx, hy⟩
    exact ⟨K, Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hK, hKnot⟩, hx, hy⟩
  have hdeg_le_D : ∀ (S : SimpleGraph (Fin N)), S ≤ G \ G_rem → ∀ K ∈ Ks, ∀ v ∈ K, S.degree v + G_rem.degree v ≤ D := by
    intro S hS K hK v hv
    have hdisj_nb : Disjoint (S.neighborFinset v) (G_rem.neighborFinset v) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      rw [mem_neighborFinset] at h1 h2; exact (hS h1).2 h2
    have hsub : S.neighborFinset v ∪ G_rem.neighborFinset v ⊆ G.neighborFinset v := fun w hw => by
      rw [Finset.mem_union] at hw; rw [mem_neighborFinset]
      rcases hw with h1 | h2
      · exact (hS ((mem_neighborFinset _ _ _).mp h1)).1
      · exact delIntEdgesList_le G Ks ((mem_neighborFinset _ _ _).mp h2)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj_nb, S.card_neighborFinset_eq_degree,
        G_rem.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree, (hcomp K hK).hdeg_G v hv] at hle
    exact hle
  have hres := arrows_of_internal_coloring (delIntEdgesList_le G Ks) hRK_le ha hb hArr
    V_R (∑ K ∈ Ks_R, bdryDef G D K) (∑ K ∈ Ks_R, K.card / 2) D 0 ∅
    (fun _ _ ⟨_, K, hK, hx, hy⟩ => ⟨Finset.mem_biUnion.mpr ⟨K, hK, hx⟩, Finset.mem_biUnion.mpr ⟨K, hK, hy⟩⟩)
    (le_of_eq hVR_sum.2) (fun _ c => star_absorb_le_half_sum c (fun _ _ h => h.2))
    (by simp) (fun v hv => by
      rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hv).1 with ⟨K, hK, hvK⟩
      exact hdeg_le_D R_K hRK_le K (List.mem_toFinset.mp (hKsR hK)) v hvK)
    (by rw [hvR_eq]; exact hposA)
    V_B (∑ K ∈ Ks_B, bdryDef G D K) (∑ K ∈ Ks_B, K.card / 2) D 0 ∅
    (fun _ _ h => by obtain ⟨K, hK, hx, hy⟩ := hBK_in _ _ h; exact ⟨Finset.mem_biUnion.mpr ⟨K, hK, hx⟩, Finset.mem_biUnion.mpr ⟨K, hK, hy⟩⟩)
    (le_of_eq hVB_sum.2) (fun _ c => by convert star_absorb_le_half_sum c hBK_in)
    (by simp) (fun v hv => by
      rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hv).1 with ⟨K, hK, hvK⟩
      convert hdeg_le_D ((G \ G_rem) \ R_K) sdiff_le K (List.mem_toFinset.mp (Finset.sdiff_subset hK)) v hvK)
    (by rw [hvB_eq]; exact hposB)
  rw [hvR_eq, hvB_eq] at hres
  exact hres
end IteratedLovasz
end Erdos561
end Mod26
