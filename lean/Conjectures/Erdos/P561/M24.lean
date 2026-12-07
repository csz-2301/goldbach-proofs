import Mathlib.Order.Lattice.Nat
import Conjectures.Erdos.P561.M09
import Conjectures.Erdos.P561.M15
import Conjectures.Erdos.P561.M17
import Conjectures.Erdos.P561.M19
import Conjectures.Erdos.P561.M23
/- Adapted from github.com/rleshner/erdos-561 (1abd4cd12c3782d22916dbf41f4dfaf26c8f4cbc), MIT License, Copyright (c) 2026 Robert Leshner. -/
section Mod117
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
def pdomPhi (t₁ t₂ u : ℕ) : ℕ :=
  2 * u + min u t₂ + 3 * min u t₁
private lemma pdomPhi_mono (t₁ t₂ : ℕ) {u₁ u₂ : ℕ} (h : u₁ ≤ u₂) :
    pdomPhi t₁ t₂ u₁ ≤ pdomPhi t₁ t₂ u₂ := by
  unfold pdomPhi; omega
private lemma pdomPhi_step {t₁ t₂ u c : ℕ} (ht : t₁ ≤ t₂) (hcu : c ≤ u)
    (hc1 : 1 ≤ c) (hc2 : t₁ < u → 2 ≤ c) (hc3 : t₂ < u → 3 ≤ c) :
    pdomPhi t₁ t₂ (u - c) + 6 ≤ pdomPhi t₁ t₂ u := by
  unfold pdomPhi
  by_cases h3 : t₂ < u
  · have := hc3 h3; omega
  · by_cases h2 : t₁ < u
    · have := hc2 h2; omega
    · omega
private lemma exists_partial_dom_step {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N))
    (hdeg : ∀ v ∈ K, 4 ≤ degIn G K v) (Y : ℕ) (hY1 : 1 ≤ Y)
    (S : Finset (Fin N)) (hSK : S ⊆ K) :
    ∀ k : ℕ, S.card ≤ k →
      ∃ U : Finset (Fin N), U ⊆ K ∧
        (S.filter (fun x => x ∉ U ∧ ∀ v ∈ U, ¬ G.Adj v x)).card < Y ∧
        (S.card < Y ∧ U = ∅ ∨
          6 * U.card + pdomPhi (K.card / 5) (2 * K.card / 5) Y ≤
            pdomPhi (K.card / 5) (2 * K.card / 5) S.card + 6) := by
  intro k
  induction k generalizing S with
  | zero =>
    intro hle
    have hS0 : S.card = 0 := by omega
    refine ⟨∅, Finset.empty_subset _, ?_, Or.inl ⟨by omega, rfl⟩⟩
    have hsub : S.filter (fun x => x ∉ (∅ : Finset (Fin N)) ∧ ∀ v ∈ (∅ : Finset (Fin N)), ¬ G.Adj v x) ⊆ S :=
      Finset.filter_subset ..
    have := Finset.card_le_card hsub; omega
  | succ k ih =>
    intro hle
    by_cases hlt : S.card < Y
    · refine ⟨∅, Finset.empty_subset _, ?_, Or.inl ⟨hlt, rfl⟩⟩
      have hsub : S.filter (fun x => x ∉ (∅ : Finset (Fin N)) ∧ ∀ v ∈ (∅ : Finset (Fin N)), ¬ G.Adj v x) ⊆ S :=
        Finset.filter_subset ..
      have := Finset.card_le_card hsub; omega
    · push Not at hlt
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      have hK_pos : 0 < K.card := lt_of_lt_of_le (Finset.card_pos.mpr hSne) (Finset.card_le_card hSK)
      obtain ⟨v, hvK, hcov⟩ := exists_vertex_covering_many G K S hSK hSne (δ := 4) hdeg
      let C := S.filter (fun x => x = v ∨ G.Adj v x)
      have hcov_mul : 5 * S.card ≤ K.card * C.card := by
        have h1 : (5 * S.card + K.card - 1) / K.card ≤ C.card := by simpa [C] using hcov
        have h2 := Nat.mul_le_mul_left K.card h1
        have h3 : 5 * S.card ≤ K.card * ((5 * S.card + K.card - 1) / K.card) := by
          have hdiv := Nat.div_add_mod (5 * S.card + K.card - 1) K.card
          have hmod := Nat.mod_lt (5 * S.card + K.card - 1) hK_pos
          omega
        omega
      have hC_pos : 1 ≤ C.card := by
        by_contra h0; push Not at h0
        have hC0 : C.card = 0 := by omega
        rw [hC0, mul_zero] at hcov_mul; omega
      let S' := S \ C
      have hC_sub : C ⊆ S := Finset.filter_subset ..
      have hS'_card : S'.card = S.card - C.card := by
        have h1 := Finset.card_sdiff_add_card_eq_card hC_sub
        have h2 : (S \ C).card = S'.card := rfl
        omega
      have hS'_le : S'.card ≤ k := by omega
      obtain ⟨U', hU'K, hU'unc, hU'phi⟩ := ih S' (Finset.Subset.trans Finset.sdiff_subset hSK) hS'_le
      refine ⟨insert v U', Finset.insert_subset hvK hU'K, ?_, Or.inr ?_⟩
      · refine lt_of_le_of_lt (Finset.card_le_card (fun x hx => ?_)) hU'unc
        rcases Finset.mem_filter.mp hx with ⟨hxS, hxnot, hno⟩
        have hxv : x ≠ v := fun h => hxnot (h ▸ Finset.mem_insert_self ..)
        have hxU' : x ∉ U' := fun h => hxnot (Finset.mem_insert_of_mem h)
        have hno_v : ¬ G.Adj v x := hno v (Finset.mem_insert_self ..)
        have hno_U' : ∀ u ∈ U', ¬ G.Adj u x := fun u hu => hno u (Finset.mem_insert_of_mem hu)
        have hxS' : x ∈ S' := Finset.mem_sdiff.mpr ⟨hxS, fun hc => by
          rcases (Finset.mem_filter.mp hc).2 with h1 | h2
          · exact hxv h1
          · exact hno_v h2⟩
        exact Finset.mem_filter.mpr ⟨hxS', hxU', hno_U'⟩
      · have hcard_ins : (insert v U').card ≤ U'.card + 1 := Finset.card_insert_le v U'
        have hstep : pdomPhi (K.card / 5) (2 * K.card / 5) S'.card + 6 ≤
            pdomPhi (K.card / 5) (2 * K.card / 5) S.card := by
          rw [hS'_card]
          exact pdomPhi_step (by omega) (Finset.card_le_card hC_sub) hC_pos
            (fun h2 => by
              have hlt1 : K.card < 5 * S.card := by omega
              by_contra hc1; push Not at hc1
              have : K.card * C.card ≤ K.card := by nlinarith
              omega)
            (fun h3 => by
              have hlt2 : 2 * K.card < 5 * S.card := by omega
              by_contra hc2; push Not at hc2
              have : K.card * C.card ≤ 2 * K.card := by nlinarith
              omega)
        rcases hU'phi with ⟨_, rfl⟩ | hbound
        · have hmono := pdomPhi_mono (K.card / 5) (2 * K.card / 5) hlt
          simp only [Finset.card_empty] at hcard_ins; omega
        · omega
theorem exists_partial_dom_set {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N))
    (hdeg : ∀ v ∈ K, 4 ≤ degIn G K v) {Y : ℕ} (hY1 : 1 ≤ Y) (hY_le : Y ≤ K.card / 5) :
    ∃ U : Finset (Fin N), U ⊆ K ∧
      6 * U.card ≤ 3 * K.card - 6 * Y + 6 ∧
      (K.filter (fun x => x ∉ U ∧ ∀ v ∈ U, ¬ G.Adj v x)).card < Y := by
  obtain ⟨U, hUK, hunc, hphi⟩ := exists_partial_dom_step G K hdeg Y hY1 K Subset.rfl K.card le_rfl
  refine ⟨U, hUK, ?_, hunc⟩
  rcases hphi with ⟨hlt, rfl⟩ | hbound
  · omega
  · have hY_phi : pdomPhi (K.card / 5) (2 * K.card / 5) Y = 6 * Y := by
      unfold pdomPhi; omega
    have hK_phi : pdomPhi (K.card / 5) (2 * K.card / 5) K.card ≤ 3 * K.card := by
      unfold pdomPhi; omega
    rw [hY_phi] at hbound; omega
def subGraphK_fnd {N : ℕ} (R : SimpleGraph (Fin N)) (Ks₁ : Finset (Finset (Fin N))) :
    SimpleGraph (Fin N) where
  Adj x y := R.Adj x y ∧ ∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K
  symm := ⟨fun _ _ ⟨h1, K, hK, hx, hy⟩ => ⟨h1.symm, K, hK, hy, hx⟩⟩
  loopless := ⟨fun x h => R.loopless.irrefl x h.1⟩
theorem partial_dom_kills_top_star_blue {N D : ℕ} (hD1 : 1 ≤ D) {G : SimpleGraph (Fin N)}
    (hG_deg : ∀ v : Fin N, G.degree v ≤ D)
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)}
    {Ks₁ : Finset (Finset (Fin N))} {X : Finset (Fin N)}
    (hH_deg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    {U_R : Finset (Fin N)} (hUR_sub : U_R ⊆ K_star)
    (hUR_lt : U_R.card < (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (hunc_lt : (K_star.filter (fun x => x ∉ U_R ∧ ∀ v ∈ U_R, ¬ G.Adj v x)).card <
      countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) D) :
    False := by
  let W₁ := ∑ K ∈ Ks₁, K.card / 2
  let Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  let W₂ := ∑ K ∈ Ks₂, K.card / 2
  let H := deleteVertsEdges (delIntEdgesList G Ks) X
  let S_unc := K_star.filter (fun x => x ∉ U_R ∧ ∀ v ∈ U_R, ¬ G.Adj v x)
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => G.Adj x y ∧
        ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_star ∧ y ∈ K_star ∧ (x ∈ U_R ∨ y ∈ U_R)))
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
        rcases h2 with ⟨K, hK', hx, hy⟩ | ⟨hx, hy, hu⟩
        · exact Or.inl ⟨K, hK', hy, hx⟩
        · exact Or.inr ⟨hy, hx, hu.symm⟩⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  have hRle : R ≤ G := fun _ _ h => h.1
  rcases hArr R hRle with ⟨⟨c⟩⟩ | ⟨⟨c⟩⟩
  · let RK₁ := subGraphK_fnd R Ks₁
    let I_K₁ := Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin a[i], RK₁.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    let I_UR := Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin (a[i] + 1), c ⟨i, l⟩ ∈ U_R)
    have hIK₁_le : I_K₁.card ≤ W₁ := star_absorb_le_half_sum (R_K := RK₁) c (fun _ _ h => h.2)
    have hIUR_le : I_UR.card ≤ U_R.card := stars_touching_le_card c U_R
    have hall : (Finset.univ : Finset (Fin a.length)) ⊆ I_K₁ ∪ I_UR := by
      intro i _
      let l0 : Fin a[i] := ⟨0, isValidSeq_pos ha i⟩
      have hRadj : R.Adj (c ⟨i, 0⟩) (c ⟨i, l0.succ⟩) :=
        c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l0)
      rcases hRadj.2 with hK1 | ⟨_, _, hx | hy⟩
      · exact Finset.mem_union_left _ (by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, l0, hRadj, hK1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hx⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l0.succ, hy⟩)
    have hc := le_trans (Finset.card_le_card hall) (Finset.card_union_le ..)
    rw [Finset.card_univ, Fintype.card_fin] at hc
    rw [List.length_drop] at hUR_lt; omega
  · let BK₂ := subGraphK_fnd (G \ R) Ks₂
    let I_K₂ := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin b[i], BK₂.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    let I_X := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ X)
    let I_S := Finset.univ.filter (fun i : Fin b.length => c ⟨i, 0⟩ ∈ S_unc)
    have hIK₂_le : I_K₂.card ≤ W₂ := star_absorb_le_half_sum (R_K := BK₂) c (fun _ _ h => h.2)
    have hIX_le : I_X.card ≤ X.card := stars_touching_le_card c X
    have hIS_le : I_S.card ≤ S_unc.card := by
      have hinj : Set.InjOn (fun i : Fin b.length => c ⟨i, 0⟩) (I_S : Set (Fin b.length)) :=
        fun _ _ _ _ h => congrArg Sigma.fst (c.injective h)
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card (fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp hi).2)
    let BigB := Finset.univ.filter (fun i : Fin b.length => D ≤ b[i])
    have hBigB_sub : BigB ⊆ (I_K₂ ∪ I_X) ∪ I_S := by
      intro i hi
      by_contra hnot
      have hnotK₂ : i ∉ I_K₂ := fun h => hnot (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have hnotX : i ∉ I_X := fun h => hnot (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      have hnotS : i ∉ I_S := fun h => hnot (Finset.mem_union_right _ h)
      have hDi : D ≤ b[i] := (Finset.mem_filter.mp hi).2
      have hleaf_inj : Function.Injective (fun l : Fin b[i] => c ⟨i, l.succ⟩) :=
        fun _ _ h => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
      by_cases hctrK : c ⟨i, 0⟩ ∈ K_star
      · have hdom : c ⟨i, 0⟩ ∈ U_R ∨ ∃ v ∈ U_R, G.Adj v (c ⟨i, 0⟩) := by
          by_contra hno; push Not at hno
          exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨hctrK, hno⟩⟩)
        rcases hdom with hctrU | ⟨v, hvU, hadj⟩
        · have hsub : (Finset.univ : Finset (Fin b[i])).image (fun l => c ⟨i, l.succ⟩) ⊆
              H.neighborFinset (c ⟨i, 0⟩) := by
            intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
            rw [mem_neighborFinset]
            have hBadj : (G \ R).Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
              c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
            have hnotK : ∀ K ∈ Ks, ¬ (c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K) := by
              intro K hKm ⟨h0K, hlK⟩
              by_cases hKeq : K = K_star
              · subst hKeq; exact hBadj.2 ⟨hBadj.1, Or.inr ⟨h0K, hlK, Or.inl hctrU⟩⟩
              · have hKer := Finset.mem_erase.mpr ⟨hKeq, List.mem_toFinset.mpr hKm⟩
                by_cases hK1 : K ∈ Ks₁
                · exact hBadj.2 ⟨hBadj.1, Or.inl ⟨K, hK1, h0K, hlK⟩⟩
                · exact hnotK₂ (by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, l, hBadj, K, Finset.mem_sdiff.mpr ⟨hKer, hK1⟩, h0K, hlK⟩)
            simp only [H, deleteVertsEdges, delIntEdgesList_adj_iff]
            exact ⟨⟨hBadj.1, hnotK⟩, fun h => hnotX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h⟩),
              fun h => hnotX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, h⟩)⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ hleaf_inj, Finset.card_univ, Fintype.card_fin,
              H.card_neighborFinset_eq_degree] at hc
          have : H.degree (c ⟨i, 0⟩) ≤ D - 1 := hH_deg (c ⟨i, 0⟩); omega
        · have hvG : v ∈ G.neighborFinset (c ⟨i, 0⟩) := (mem_neighborFinset ..).mpr hadj.symm
          have hv_not : v ∉ (Finset.univ : Finset (Fin b[i])).image (fun l => c ⟨i, l.succ⟩) := by
            intro hm; rcases Finset.mem_image.mp hm with ⟨l, _, heq⟩
            have hBadj : (G \ R).Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
              c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
            rw [heq] at hBadj
            exact hBadj.2 ⟨hBadj.1, Or.inr ⟨hctrK, hUR_sub hvU, Or.inr hvU⟩⟩
          have hsub : insert v ((Finset.univ : Finset (Fin b[i])).image (fun l => c ⟨i, l.succ⟩)) ⊆
              G.neighborFinset (c ⟨i, 0⟩) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | h2
            · exact hvG
            · rcases Finset.mem_image.mp h2 with ⟨l, _, rfl⟩
              rw [mem_neighborFinset]
              exact (c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)).1
          have hc := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hv_not, Finset.card_image_of_injective _ hleaf_inj,
              Finset.card_univ, Fintype.card_fin, G.card_neighborFinset_eq_degree] at hc
          have := hG_deg (c ⟨i, 0⟩); omega
      · have hsub : (Finset.univ : Finset (Fin b[i])).image (fun l => c ⟨i, l.succ⟩) ⊆
            H.neighborFinset (c ⟨i, 0⟩) := by
          intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
          rw [mem_neighborFinset]
          have hBadj : (G \ R).Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
            c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
          have hnotK : ∀ K ∈ Ks, ¬ (c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K) := by
            intro K hKm ⟨h0K, hlK⟩
            have hKne : K ≠ K_star := fun h => hctrK (h ▸ h0K)
            have hKer := Finset.mem_erase.mpr ⟨hKne, List.mem_toFinset.mpr hKm⟩
            by_cases hK1 : K ∈ Ks₁
            · exact hBadj.2 ⟨hBadj.1, Or.inl ⟨K, hK1, h0K, hlK⟩⟩
            · exact hnotK₂ (by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, l, hBadj, K, Finset.mem_sdiff.mpr ⟨hKer, hK1⟩, h0K, hlK⟩)
          simp only [H, deleteVertsEdges, delIntEdgesList_adj_iff]
          exact ⟨⟨hBadj.1, hnotK⟩, fun h => hnotX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h⟩),
            fun h => hnotX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, h⟩)⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hleaf_inj, Finset.card_univ, Fintype.card_fin,
            H.card_neighborFinset_eq_degree] at hc
        have : H.degree (c ⟨i, 0⟩) ≤ D - 1 := hH_deg (c ⟨i, 0⟩); omega
    have hc := le_trans (Finset.card_le_card hBigB_sub)
      (le_trans (Finset.card_union_le ..) (Nat.add_le_add_right (Finset.card_union_le ..) _))
    have hBigB_eq : BigB.card = countGe b D := (countGe_eq_card_fin b D).symm
    have hcg := ns_countGe_drop_antitone hb.2.2 (W₂ + X.card) D
    dsimp only [S_unc, W₂, Ks₂] at hIK₂_le hIS_le hunc_lt hcg
    omega
theorem partial_dom_kills_top_star_red {N D : ℕ} (hD1 : 1 ≤ D) {G : SimpleGraph (Fin N)}
    (hG_deg : ∀ v : Fin N, G.degree v ≤ D)
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)}
    {Ks₁ : Finset (Finset (Fin N))} (_hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star) {X : Finset (Fin N)}
    (hH_deg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    {U_B : Finset (Fin N)} (hUB_sub : U_B ⊆ K_star)
    (hUB_lt : U_B.card < (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hunc_lt : (K_star.filter (fun x => x ∉ U_B ∧ ∀ v ∈ U_B, ¬ G.Adj v x)).card <
      countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) D) :
    False := by
  let W₁ := ∑ K ∈ Ks₁, K.card / 2
  let Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  let W₂ := ∑ K ∈ Ks₂, K.card / 2
  let H := deleteVertsEdges (delIntEdgesList G Ks) X
  let S_unc := K_star.filter (fun x => x ∉ U_B ∧ ∀ v ∈ U_B, ¬ G.Adj v x)
  let B : SimpleGraph (Fin N) :=
    { Adj := fun x y => G.Adj x y ∧
        ((∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K) ∨ (x ∈ X ∨ y ∈ X) ∨
         (x ∈ K_star ∧ y ∈ K_star ∧ (x ∈ U_B ∨ y ∈ U_B)))
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
        rcases h2 with ⟨K, hK', hx, hy⟩ | hX | ⟨hx, hy, hu⟩
        · exact Or.inl ⟨K, hK', hy, hx⟩
        · exact Or.inr (Or.inl hX.symm)
        · exact Or.inr (Or.inr ⟨hy, hx, hu.symm⟩)⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  have hBle : B ≤ G := fun _ _ h => h.1
  rcases arrows_symm hArr B hBle with ⟨⟨c⟩⟩ | ⟨⟨c⟩⟩
  · let BK₂ := subGraphK_fnd B Ks₂
    let I_K₂ := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin b[i], BK₂.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    let I_X := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ X)
    let I_UB := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ U_B)
    have hIK₂_le : I_K₂.card ≤ W₂ := star_absorb_le_half_sum (R_K := BK₂) c (fun _ _ h => h.2)
    have hIX_le : I_X.card ≤ X.card := stars_touching_le_card c X
    have hIUB_le : I_UB.card ≤ U_B.card := stars_touching_le_card c U_B
    have hall : (Finset.univ : Finset (Fin b.length)) ⊆ I_K₂ ∪ I_X ∪ I_UB := by
      intro i _
      let l0 : Fin b[i] := ⟨0, isValidSeq_pos hb i⟩
      have hBadj : B.Adj (c ⟨i, 0⟩) (c ⟨i, l0.succ⟩) :=
        c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l0)
      rcases hBadj.2 with hK2 | (hx | hy) | ⟨_, _, hx | hy⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, l0, hBadj, hK2⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hx⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l0.succ, hy⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hx⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l0.succ, hy⟩)
    have hc := le_trans (Finset.card_le_card hall)
      (le_trans (Finset.card_union_le ..) (Nat.add_le_add_right (Finset.card_union_le ..) _))
    rw [Finset.card_univ, Fintype.card_fin] at hc
    rw [List.length_drop] at hUB_lt; dsimp only [W₂, Ks₂] at hIK₂_le; omega
  · let RK₁ := subGraphK_fnd (G \ B) Ks₁
    let I_K₁ := Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin a[i], RK₁.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    let I_S := Finset.univ.filter (fun i : Fin a.length => c ⟨i, 0⟩ ∈ S_unc)
    have hIK₁_le : I_K₁.card ≤ W₁ := star_absorb_le_half_sum (R_K := RK₁) c (fun _ _ h => h.2)
    have hIS_le : I_S.card ≤ S_unc.card := by
      have hinj : Set.InjOn (fun i : Fin a.length => c ⟨i, 0⟩) (I_S : Set (Fin a.length)) :=
        fun _ _ _ _ h => congrArg Sigma.fst (c.injective h)
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card (fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp hi).2)
    let BigA := Finset.univ.filter (fun i : Fin a.length => D ≤ a[i])
    have hBigA_sub : BigA ⊆ I_K₁ ∪ I_S := by
      intro i hi
      by_contra hnot
      have hnotK₁ : i ∉ I_K₁ := fun h => hnot (Finset.mem_union_left _ h)
      have hnotS : i ∉ I_S := fun h => hnot (Finset.mem_union_right _ h)
      have hDi : D ≤ a[i] := (Finset.mem_filter.mp hi).2
      have hleaf_inj : Function.Injective (fun l : Fin a[i] => c ⟨i, l.succ⟩) :=
        fun _ _ h => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
      have hnotX : ∀ l : Fin a[i], c ⟨i, 0⟩ ∉ X ∧ c ⟨i, l.succ⟩ ∉ X := fun l => by
        have hRadj : (G \ B).Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
          c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
        exact ⟨fun hx => hRadj.2 ⟨hRadj.1, Or.inr (Or.inl (Or.inl hx))⟩,
          fun hy => hRadj.2 ⟨hRadj.1, Or.inr (Or.inl (Or.inr hy))⟩⟩
      by_cases hctrK : c ⟨i, 0⟩ ∈ K_star
      · have hdom : c ⟨i, 0⟩ ∈ U_B ∨ ∃ v ∈ U_B, G.Adj v (c ⟨i, 0⟩) := by
          by_contra hno; push Not at hno
          exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨hctrK, hno⟩⟩)
        rcases hdom with hctrU | ⟨v, hvU, hadj⟩
        · have hsub : (Finset.univ : Finset (Fin a[i])).image (fun l => c ⟨i, l.succ⟩) ⊆
              H.neighborFinset (c ⟨i, 0⟩) := by
            intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
            rw [mem_neighborFinset]
            have hRadj : (G \ B).Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
              c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
            have hnotK : ∀ K ∈ Ks, ¬ (c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K) := by
              intro K hKm ⟨h0K, hlK⟩
              by_cases hKeq : K = K_star
              · subst hKeq; exact hRadj.2 ⟨hRadj.1, Or.inr (Or.inr ⟨h0K, hlK, Or.inl hctrU⟩)⟩
              · have hKer := Finset.mem_erase.mpr ⟨hKeq, List.mem_toFinset.mpr hKm⟩
                by_cases hK1 : K ∈ Ks₁
                · exact hnotK₁ (by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, l, hRadj, K, hK1, h0K, hlK⟩)
                · exact hRadj.2 ⟨hRadj.1, Or.inl ⟨K, Finset.mem_sdiff.mpr ⟨hKer, hK1⟩, h0K, hlK⟩⟩
            simp only [H, deleteVertsEdges, delIntEdgesList_adj_iff]
            exact ⟨⟨hRadj.1, hnotK⟩, (hnotX l).1, (hnotX l).2⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ hleaf_inj, Finset.card_univ, Fintype.card_fin,
              H.card_neighborFinset_eq_degree] at hc
          have : H.degree (c ⟨i, 0⟩) ≤ D - 1 := hH_deg (c ⟨i, 0⟩); omega
        · have hvG : v ∈ G.neighborFinset (c ⟨i, 0⟩) := (mem_neighborFinset ..).mpr hadj.symm
          have hv_not : v ∉ (Finset.univ : Finset (Fin a[i])).image (fun l => c ⟨i, l.succ⟩) := by
            intro hm; rcases Finset.mem_image.mp hm with ⟨l, _, heq⟩
            have hRadj : (G \ B).Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
              c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
            rw [heq] at hRadj
            exact hRadj.2 ⟨hRadj.1, Or.inr (Or.inr ⟨hctrK, hUB_sub hvU, Or.inr hvU⟩)⟩
          have hsub : insert v ((Finset.univ : Finset (Fin a[i])).image (fun l => c ⟨i, l.succ⟩)) ⊆
              G.neighborFinset (c ⟨i, 0⟩) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | h2
            · exact hvG
            · rcases Finset.mem_image.mp h2 with ⟨l, _, rfl⟩
              rw [mem_neighborFinset]
              exact (c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)).1
          have hc := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hv_not, Finset.card_image_of_injective _ hleaf_inj,
              Finset.card_univ, Fintype.card_fin, G.card_neighborFinset_eq_degree] at hc
          have := hG_deg (c ⟨i, 0⟩); omega
      · have hsub : (Finset.univ : Finset (Fin a[i])).image (fun l => c ⟨i, l.succ⟩) ⊆
            H.neighborFinset (c ⟨i, 0⟩) := by
          intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
          rw [mem_neighborFinset]
          have hRadj : (G \ B).Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
            c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
          have hnotK : ∀ K ∈ Ks, ¬ (c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K) := by
            intro K hKm ⟨h0K, hlK⟩
            have hKne : K ≠ K_star := fun h => hctrK (h ▸ h0K)
            have hKer := Finset.mem_erase.mpr ⟨hKne, List.mem_toFinset.mpr hKm⟩
            by_cases hK1 : K ∈ Ks₁
            · exact hnotK₁ (by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, l, hRadj, K, hK1, h0K, hlK⟩)
            · exact hRadj.2 ⟨hRadj.1, Or.inl ⟨K, Finset.mem_sdiff.mpr ⟨hKer, hK1⟩, h0K, hlK⟩⟩
          simp only [H, deleteVertsEdges, delIntEdgesList_adj_iff]
          exact ⟨⟨hRadj.1, hnotK⟩, (hnotX l).1, (hnotX l).2⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hleaf_inj, Finset.card_univ, Fintype.card_fin,
            H.card_neighborFinset_eq_degree] at hc
        have : H.degree (c ⟨i, 0⟩) ≤ D - 1 := hH_deg (c ⟨i, 0⟩); omega
    have hc := le_trans (Finset.card_le_card hBigA_sub) (Finset.card_union_le ..)
    have hBigA_eq : BigA.card = countGe a D := (countGe_eq_card_fin a D).symm
    have hcg := ns_countGe_drop_antitone ha.2.2 W₁ D
    dsimp only [S_unc, W₁] at hIK₁_le hIS_le hunc_lt hcg
    omega
end Erdos561
end Mod117
section Mod118
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma starPackCapGe_le_div (a : List ℕ) (u V : ℕ) :
    starPackCapGe a u V ≤ V / (u + 1) := by
  let fl := a.filter (fun x => decide (u ≤ x))
  let m := starPackCap fl V
  have ⟨hmle, hmsum⟩ := starPackCap_mem_spec fl V
  have hge_u : ∀ x ∈ fl.drop (fl.length - m), u ≤ x := fun x hx =>
    of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_drop hx)).2
  have hlen : (fl.drop (fl.length - m)).length = m := by simp; omega
  have hsum_ge : u * m ≤ (fl.drop (fl.length - m)).sum := by
    have h1 : ∀ l : List ℕ, (∀ x ∈ l, u ≤ x) → u * l.length ≤ l.sum := by
      intro l; induction l with
      | nil => simp
      | cons x xs ih =>
        intro h
        have hx := h x (List.mem_cons_self ..)
        have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
        simp [Nat.mul_succ]; omega
    have h2 := h1 (fl.drop (fl.length - m)) hge_u
    rwa [hlen] at h2
  change m ≤ V / (u + 1)
  rw [Nat.le_div_iff_mul_le (by omega)]
  have hmul : m * (u + 1) = u * m + m := by ring
  have hmsum' : (fl.drop (fl.length - m)).sum + m ≤ V := hmsum
  omega
lemma coloring_degree_sum_le {N : ℕ} {R H G : SimpleGraph (Fin N)}
    (rle : R ≤ H) (hle : H ≤ G) (K : Finset (Fin N)) :
    (∑ x ∈ K, R.degree x) + (∑ x ∈ K, (H \ R).degree x) ≤ ∑ x ∈ K, G.degree x := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  apply le_trans ?_ (degree_le_of_le (v := x) hle)
  rw [← R.card_neighborFinset_eq_degree, ← (H \ R).card_neighborFinset_eq_degree,
    ← H.card_neighborFinset_eq_degree, neighborFinset_sdiff, Nat.add_comm]
  exact (Finset.card_sdiff_add_card_eq_card (fun _ h => (mem_neighborFinset ..).mpr
    (rle ((mem_neighborFinset ..).mp h)))).le
lemma exists_ab_coloring_bdry_le {N u v bstar : ℕ} {G : SimpleGraph (Fin N)}
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} {X U : Finset (Fin N)}
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar)
    (hUcol : HasABColoring (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U) (u - 1) (v - 1)) :
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    ∃ R₀ : SimpleGraph (Fin N),
      R₀ ≤ deleteVertsEdges H U ∧
      (∀ x, R₀.degree x ≤ u - 1) ∧
      (∀ x, (deleteVertsEdges H U \ R₀).degree x ≤ v - 1) ∧
      ∑ x ∈ K_star, R₀.degree x ≤ noTrigBCap bstar u v := by
  intro H
  obtain ⟨R₀, hR₀le, hR₀deg, hB₀deg⟩ := hUcol
  set H_U := deleteVertsEdges H U
  set B₀ := H_U \ R₀
  have hsum_add : (∑ x ∈ K_star, R₀.degree x) + ∑ x ∈ K_star, B₀.degree x ≤ bstar :=
    (coloring_degree_sum_le hR₀le ((deleteVertsEdges_le ..).trans (deleteVertsEdges_le ..)) K_star).trans hbstar
  by_cases huv : u = v
  · unfold noTrigBCap; rw [if_pos huv]
    by_cases hRle : ∑ x ∈ K_star, R₀.degree x ≤ bstar / 2
    · exact ⟨R₀, hR₀le, hR₀deg, hB₀deg, hRle⟩
    · have hB₀le : B₀ ≤ H_U := fun _ _ h => h.1
      have hdiff_eq : H_U \ B₀ = R₀ := by
        ext x y; simp only [B₀, sdiff_adj]
        exact ⟨fun ⟨h1, h2⟩ => by by_contra h'; exact h2 ⟨h1, h'⟩, fun h => ⟨hR₀le h, fun h' => h'.2 h⟩⟩
      refine ⟨B₀, hB₀le, fun x => ?_, fun x => ?_, ?_⟩
      · rw [huv]; convert hB₀deg x
      · rw [← SimpleGraph.card_neighborFinset_eq_degree]
        refine le_trans (Finset.card_le_card (t := R₀.neighborFinset x) (fun w hw => ?_)) ?_
        · rw [mem_neighborFinset] at hw ⊢
          rcases hw with ⟨h1, h2⟩
          by_contra h'; exact h2 ⟨h1, h'⟩
        · rw [SimpleGraph.card_neighborFinset_eq_degree, ← huv]; exact hR₀deg x
      · have hsum_le : ∑ x ∈ K_star, B₀.degree x ≤ bstar / 2 := by omega
        convert hsum_le
  · unfold noTrigBCap; rw [if_neg huv]
    exact ⟨R₀, hR₀le, hR₀deg, hB₀deg, by omega⟩
lemma noTrigBCap_comm (b u v : ℕ) : noTrigBCap b u v = noTrigBCap b v u := by
  unfold noTrigBCap
  by_cases huv : u = v
  · rw [if_pos huv, if_pos huv.symm]
  · rw [if_neg huv, if_neg (Ne.symm huv)]
theorem lemma43_split_pack_obstruction_smart {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)} {bstar u v t : ℕ}
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar)
    (hu : 2 ≤ u) (hv : 1 ≤ v) (ht_le : t ≤ K_star.card)
    (hgt_a : starPackCapGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) u
        (K_star.card - t + (noTrigBCap bstar u v - t)) <
      countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) u)
    (hgt_b : t < countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) v) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    countGe a' u + countGe b' v ≤
      starPackCapGe a' u (K_star.card - t + (noTrigBCap bstar u v - t)) + t + 1 +
        tauAB H (u - 1) (v - 1) := by
  intro W₁ W₂ a' b' H
  obtain ⟨U, coloring, card⟩ := exists_min_tauAB H (u - 1) (v - 1)
  obtain ⟨R₀, _, red, blue, boundary⟩ := exists_ab_coloring_bdry_le hbstar coloring
  rw [← card]
  exact split_pack_of_coloring ha hb hArr hK hKs₁ red blue (Nat.sub_le_sub_right boundary t)
    hu hv ht_le hgt_a hgt_b
theorem lemma43_split_pack_obstruction_smart_symm {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)} {bstar u v t : ℕ}
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar)
    (hu : 1 ≤ u) (hv : 2 ≤ v) (ht_le : t ≤ K_star.card)
    (hgt_b : starPackCapGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) v
        (K_star.card - t + (noTrigBCap bstar u v - t)) <
      countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) v)
    (hgt_a : t < countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) u) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    countGe a' u + countGe b' v ≤
      starPackCapGe b' v (K_star.card - t + (noTrigBCap bstar u v - t)) + t + 1 +
        tauAB H (u - 1) (v - 1) := by
  intro W₁ W₂ a' b' H
  let Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  have hcg_b0 : countGe b' v = countGe b v - (W₂ + X.card) := ns_countGe_drop_antitone hb.2.2 (W₂ + X.card) v
  have hX_lt : X.card < b.length := by
    have hpos : 1 ≤ countGe b' v := by dsimp only [b', W₂] at hgt_b ⊢; omega
    have hle : countGe b v ≤ b.length := by
      rw [countGe_eq_card_fin]; simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin b.length => v ≤ b[i]))
    omega
  have hG1_arr : Arrows (deleteVertsEdges G X) (starForestL a) (starForestL (b.drop X.card)) :=
    arrows_deleteVertsEdges_right ha hb hArr X hX_lt
  have hG1_sw : Arrows (deleteVertsEdges G X) (starForestL (b.drop X.card)) (starForestL a) :=
    arrows_symm hG1_arr
  have hb1 : IsValidSeq (b.drop X.card) := isValidSeq_drop hb X.card hX_lt
  have hKs₂_sub : Ks₂ ⊆ Ks.toFinset.erase K_star := Finset.sdiff_subset
  have hdiff_eq : (Ks.toFinset.erase K_star) \ Ks₂ = Ks₁ := Finset.sdiff_sdiff_eq_self hKs₁
  have hbstar1 : ∑ x ∈ K_star, (delIntEdgesList (deleteVertsEdges G X) Ks).degree x ≤ bstar := by
    refine le_trans (Finset.sum_le_sum (fun x _ => ?_)) hbstar
    rw [← (delIntEdgesList (deleteVertsEdges G X) Ks).card_neighborFinset_eq_degree,
        ← (delIntEdgesList G Ks).card_neighborFinset_eq_degree]
    refine Finset.card_le_card (fun w hw => ?_)
    rw [mem_neighborFinset, delIntEdgesList_adj_iff] at hw ⊢
    exact ⟨(deleteVertsEdges_le G X) hw.1, hw.2⟩
  have hdrop_eq : (b.drop X.card).drop W₂ = b' := by
    change (b.drop X.card).drop W₂ = b.drop (W₂ + X.card)
    rw [List.drop_drop, Nat.add_comm]
  have hH_eq : deleteVertsEdges (delIntEdgesList (deleteVertsEdges G X) Ks) ∅ = H := by
    ext x y; simp only [H, deleteVertsEdges, delIntEdgesList_adj_iff, Finset.notMem_empty,
      not_false_eq_true, and_true]; tauto
  have hgt_b' : starPackCapGe ((b.drop X.card).drop W₂) v
      (K_star.card - t + (noTrigBCap bstar v u - t)) <
      countGe ((b.drop X.card).drop W₂) v := by
    rw [hdrop_eq, ← noTrigBCap_comm]; exact hgt_b
  have hgt_a' : t < countGe (a.drop (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₂, K.card / 2 + (∅ : Finset (Fin N)).card)) u := by
    rw [hdiff_eq, Finset.card_empty, add_zero]; exact hgt_a
  have hres := lemma43_split_pack_obstruction_smart hb1 ha hG1_sw hK hKs₂_sub (X := ∅) hbstar1 hv hu ht_le hgt_b' hgt_a'
  dsimp only at hres
  rw [hH_eq, hdrop_eq, hdiff_eq, Finset.card_empty, add_zero, tauAB_comm, ← noTrigBCap_comm] at hres
  change countGe b' v + countGe a' u ≤
      starPackCapGe b' v (K_star.card - t + (noTrigBCap bstar u v - t)) + t + 1 + tauAB H (u - 1) (v - 1) at hres
  omega
theorem noTrig_tauAB_ge (ctx : CaseIICtx) {h : ℕ} (_hhT : h ∈ ctx.T)
    (w : TrappedWitness ctx h) (hu2 : 2 ≤ w.u) (hv2 : 2 ≤ w.v) :
    layerW ctx.F h - ctx.Δ ≤ tauAB ctx.H (w.u - 1) (w.v - 1) := by
  have hKb := ctx.hK_bounds w.hK
  have hKcard := w.hK_card
  have ⟨hsub, _⟩ := w.hWh_sub_Δ
  have hw3 : 3 ≤ w.w_star := hKb.2.2.1
  have hb_lt : 3 * w.b_star < 2 * w.w_star := by
    dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega
  have hx_le : w.x_u ≤ w.w_star := w.hxu_hi
  have hy_le : w.y_v ≤ w.w_star := by have := w.hyv_hi; dsimp only [TrappedWitness.y_v, TrappedWitness.w_star, TrappedWitness.b', TrappedWitness.W₂]; omega
  have hsum : w.w_star + 2 ≤ w.x_u + w.y_v := by
    have := w.hW'_lt; dsimp only [TrappedWitness.x_u, TrappedWitness.y_v, TrappedWitness.w_star, TrappedWitness.a', TrappedWitness.b', TrappedWitness.W₁, TrappedWitness.W₂]; omega
  have htrig := noTrig_trigger_zero_surplus hw3 hb_lt hu2 hv2 hx_le hy_le hsum
  dsimp only at htrig
  rcases htrig with hR | hB
  · set t := w.w_star + 1 - w.x_u
    have hcap : starPackCapGe w.a' w.u (w.K_star.card - t + (noTrigBCap w.b_star w.u w.v - t)) < w.x_u := by
      rw [hKcard]
      exact lt_of_le_of_lt (starPackCapGe_le_div w.a' w.u _) hR
    have hcap' : starPackCapGe (w.a.drop (∑ K ∈ w.Ks₁, K.card / 2)) w.u
        (w.K_star.card - t + (noTrigBCap w.b_star w.u w.v - t)) <
        countGe (w.a.drop (∑ K ∈ w.Ks₁, K.card / 2)) w.u := hcap
    have ht_lt : t < countGe (w.b.drop ((∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁, K.card / 2) + ctx.X.card)) w.v := by
      change t < w.y_v; omega
    have hobs := lemma43_split_pack_obstruction_smart w.ha w.hb w.hArr w.hK w.hKs₁ (X := ctx.X)
      w.hbstar_deg hu2 w.hv1 (by rw [hKcard]; omega) hcap' ht_lt
    change w.x_u + w.y_v ≤
      starPackCapGe w.a' w.u (w.K_star.card - t + (noTrigBCap w.b_star w.u w.v - t)) + t + 1 +
        tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
    omega
  · set t := w.w_star + 1 - w.y_v
    have hcap : starPackCapGe w.b' w.v (w.K_star.card - t + (noTrigBCap w.b_star w.u w.v - t)) < w.y_v := by
      rw [hKcard]
      exact lt_of_le_of_lt (starPackCapGe_le_div w.b' w.v _) hB
    have hcap' : starPackCapGe (w.b.drop ((∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁, K.card / 2) + ctx.X.card)) w.v
        (w.K_star.card - t + (noTrigBCap w.b_star w.u w.v - t)) <
        countGe (w.b.drop ((∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁, K.card / 2) + ctx.X.card)) w.v := hcap
    have ht_lt : t < countGe (w.a.drop (∑ K ∈ w.Ks₁, K.card / 2)) w.u := by
      change t < w.x_u; omega
    have hobs := lemma43_split_pack_obstruction_smart_symm w.ha w.hb w.hArr w.hK w.hKs₁ (X := ctx.X)
      w.hbstar_deg w.hu1 hv2 (by rw [hKcard]; omega) hcap' ht_lt
    change w.x_u + w.y_v ≤
      starPackCapGe w.b' w.v (w.K_star.card - t + (noTrigBCap w.b_star w.u w.v - t)) + t + 1 +
        tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
    omega
lemma noTrig_layerW_le_add_tauAB (ctx : CaseIICtx) {h : ℕ} (hhT : h ∈ ctx.T)
    (w : TrappedWitness ctx h) (hu2 : 2 ≤ w.u) (hv2 : 2 ≤ w.v) :
    layerW ctx.F h ≤ ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1) := by
  have := noTrig_tauAB_ge ctx hhT w hu2 hv2
  omega
lemma untrapped_below_min_T (ctx : CaseIICtx) {h : ℕ}
    (hh1 : 1 ≤ h) (hh_lt : h < ctx.T.min' ctx.hT_ne) :
    layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h := by
  by_cases h1 : h = 1
  · subst h1; exact ctx.h1_untrapped
  · have hmin_le : ctx.T.min' ctx.hT_ne ≤ ctx.D :=
      (Finset.mem_Icc.mp (mem_trappedLayers_iff.mp (Finset.min'_mem ctx.T ctx.hT_ne)).1).2
    have hnotT : h ∉ ctx.T := fun hmem =>
      not_lt_of_ge (Finset.min'_le ctx.T h hmem) hh_lt
    by_contra hgt; push Not at hgt
    exact hnotT (mem_trappedLayers_iff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hgt⟩)
end Erdos561
end Mod118
section Mod119
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private lemma list_sum_two_tier (l : List ℕ) {v v' : ℕ} (hvv' : v ≤ v')
    (hall : ∀ x ∈ l, v ≤ x) :
    (v' + 1) * l.length ≤ l.sum + l.length + (v' - v) * (l.countP (fun x => decide (x < v'))) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := hall x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => hall y (List.mem_cons_of_mem _ hy))
    simp only [List.length_cons, List.sum_cons, List.countP_cons]
    have hmul : (v' + 1) * (xs.length + 1) = (v' + 1) * xs.length + (v' + 1) := by ring
    rw [hmul]
    by_cases hlt : x < v'
    · simp only [decide_eq_true hlt, ↓reduceIte]
      have hm2 : (v' - v) * (List.countP (fun x => decide (x < v')) xs + 1) =
          (v' - v) * List.countP (fun x => decide (x < v')) xs + (v' - v) := by ring
      rw [hm2]; omega
    · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte, add_zero]; omega
private lemma countP_lt_drop_le (l : List ℕ) (k v' : ℕ) :
    (l.drop k).countP (fun x => decide (x < v')) ≤ l.countP (fun x => decide (x < v')) := by
  have h1 : l.countP (fun x => decide (x < v')) =
      (l.take k).countP (fun x => decide (x < v')) + (l.drop k).countP (fun x => decide (x < v')) := by
    rw [← List.countP_append, List.take_append_drop]
  omega
private lemma countP_lt_filter_ge_eq (l : List ℕ) {v v' : ℕ} (hvv' : v ≤ v') :
    (l.filter (fun x => decide (v ≤ x))).countP (fun x => decide (x < v')) =
      countGe l v - countGe l v' := by
  have h1 : ∀ a : List ℕ, (a.filter (fun x => decide (v ≤ x))).countP (fun x => decide (x < v')) +
      countGe a v' = countGe a v := by
    intro a; induction a with
    | nil => simp [countGe]
    | cons x xs ih =>
      have hcg : ∀ t : ℕ, countGe (x :: xs) t = (if t ≤ x then 1 else 0) + countGe xs t := fun t => by
        simp only [countGe, List.filter_cons]
        by_cases ht : t ≤ x
        · simp [ht]; omega
        · simp [ht]
      rw [hcg v, hcg v', List.filter_cons]
      by_cases hv : v ≤ x
      · rw [if_pos (decide_eq_true hv), if_pos hv, List.countP_cons]
        by_cases hv' : v' ≤ x
        · have hnlt : ¬ x < v' := by omega
          rw [if_pos hv', if_neg (by simp [hnlt])]; omega
        · have hlt : x < v' := by omega
          rw [if_neg hv', if_pos (decide_eq_true hlt)]; omega
      · have hnv' : ¬ v' ≤ x := by omega
        rw [if_neg (by simp [hv]), if_neg hv, if_neg hnv']; omega
  have := h1 l; omega
lemma starPackCapGe_two_tier (l : List ℕ) {v v' : ℕ} (hvv' : v ≤ v') (V : ℕ) :
    (v' + 1) * starPackCapGe l v V ≤ V + (v' - v) * (countGe l v - countGe l v') := by
  let fl := l.filter (fun x => decide (v ≤ x))
  let m := starPackCap fl V
  have ⟨hmle, hmsum⟩ := starPackCap_mem_spec fl V
  have hlen : (fl.drop (fl.length - m)).length = m := by simp; omega
  have hge_v : ∀ x ∈ fl.drop (fl.length - m), v ≤ x := fun x hx =>
    of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_drop hx)).2
  have htier := list_sum_two_tier (fl.drop (fl.length - m)) hvv' hge_v
  rw [hlen] at htier
  have hcp := le_trans (countP_lt_drop_le fl (fl.length - m) v')
    (le_of_eq (countP_lt_filter_ge_eq l hvv'))
  have hmul := Nat.mul_le_mul_left (v' - v) hcp
  have hmsum' : (fl.drop (fl.length - m)).sum + m ≤ V := hmsum
  change (v' + 1) * m ≤ V + (v' - v) * (countGe l v - countGe l v')
  omega
lemma starPackCap_two_tier_one_two {a : List ℕ} (ha : IsValidSeq a) (V : ℕ) :
    3 * starPackCap a V ≤ V + (a.length - countGe a 2) := by
  have hfl : a.filter (fun x => decide (1 ≤ x)) = a :=
    List.filter_eq_self.mpr (fun x hx => decide_eq_true (ha.2.1 x hx))
  have h1 := starPackCapGe_two_tier a (v := 1) (v' := 2) (by omega) V
  rw [starPackCapGe, hfl, ns_countGe_one_eq_length ha] at h1
  simpa using h1
private lemma card_stars_internal_Ks_ge_le {N u : ℕ} {G H_sub : SimpleGraph (Fin N)}
    (hH_le : H_sub ≤ G) {Ks : List (Finset (Fin N))} (hdisj : Ks.Pairwise Disjoint)
    {Ks_sub : Finset (Finset (Fin N))} (hsub : Ks_sub ⊆ Ks.toFinset)
    {b : Finset (Fin N) → ℕ}
    (hb : ∀ K ∈ Ks_sub, ∑ x ∈ K, (delIntEdgesList G Ks).degree x ≤ b K)
    {a : List ℕ} (c : (starForestL a).Copy H_sub) :
    (Finset.univ.filter (fun i : Fin a.length =>
      u ≤ a[i] ∧ ∃ K ∈ Ks_sub, ∃ l : Fin a[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K)).card ≤
      ∑ K ∈ Ks_sub, (K.card + b K) / (u + 1) := by
  set I := Finset.univ.filter (fun i : Fin a.length =>
    u ≤ a[i] ∧ ∃ K ∈ Ks_sub, ∃ l : Fin a[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K)
  have hcov : I ⊆ Ks_sub.biUnion (fun K =>
      Finset.univ.filter (fun i : Fin a.length => u ≤ a[i] ∧ c ⟨i, 0⟩ ∈ K)) := by
    intro i hi
    rcases (Finset.mem_filter.mp hi).2 with ⟨hu, K, hK, _, h0, _⟩
    exact Finset.mem_biUnion.mpr ⟨K, hK, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, h0⟩⟩
  refine le_trans (Finset.card_le_card hcov) (le_trans Finset.card_biUnion_le ?_)
  refine Finset.sum_le_sum (fun K hK => ?_)
  set J := Finset.univ.filter (fun i : Fin a.length => u ≤ a[i] ∧ c ⟨i, 0⟩ ∈ K)
  have hK_mem : K ∈ Ks := List.mem_toFinset.mp (hsub hK)
  have hleaf_inj : ∀ i : Fin a.length, Function.Injective (fun l : Fin a[i] => c ⟨i, l.succ⟩) :=
    fun i _ _ heq => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective heq)).2)
  let V_in : Fin a.length → Finset (Fin N) := fun i =>
    insert (c ⟨i, 0⟩) (((Finset.univ : Finset (Fin a[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K)).image (fun l => c ⟨i, l.succ⟩))
  let E_out : Fin a.length → Finset (Fin N) := fun i =>
    ((Finset.univ : Finset (Fin a[i])).filter (fun l => c ⟨i, l.succ⟩ ∉ K)).image (fun l => c ⟨i, l.succ⟩)
  have hVin_sub : J.biUnion V_in ⊆ K := by
    intro x hx; rcases Finset.mem_biUnion.mp hx with ⟨i, hiJ, hxi⟩
    rcases Finset.mem_insert.mp hxi with rfl | h2
    · exact (Finset.mem_filter.mp hiJ).2.2
    · rcases Finset.mem_image.mp h2 with ⟨l, hl, rfl⟩; exact (Finset.mem_filter.mp hl).2
  have hVin_disj : (J : Set (Fin a.length)).PairwiseDisjoint V_in := by
    intro i₁ _ i₂ _ hne; change Disjoint (V_in i₁) (V_in i₂)
    rw [Finset.disjoint_left]; intro x h1 h2
    have hg : ∀ i, x ∈ V_in i → ∃ l : Fin (a[i] + 1), c ⟨i, l⟩ = x := fun i hx => by
      rcases Finset.mem_insert.mp hx with rfl | h'
      · exact ⟨0, rfl⟩
      · rcases Finset.mem_image.mp h' with ⟨l, _, rfl⟩; exact ⟨l.succ, rfl⟩
    obtain ⟨l₁, hl₁⟩ := hg i₁ h1; obtain ⟨l₂, hl₂⟩ := hg i₂ h2
    exact hne (congrArg Sigma.fst (c.injective (hl₁.trans hl₂.symm)))
  have hsum_in : ∑ i ∈ J, (V_in i).card ≤ K.card := by
    rw [← Finset.card_biUnion hVin_disj]; exact Finset.card_le_card hVin_sub
  have hEout_le : ∀ i ∈ J, (E_out i).card ≤ (delIntEdgesList G Ks).degree (c ⟨i, 0⟩) := by
    intro i hiJ
    have h0K : c ⟨i, 0⟩ ∈ K := (Finset.mem_filter.mp hiJ).2.2
    rw [← (delIntEdgesList G Ks).card_neighborFinset_eq_degree]
    refine Finset.card_le_card (fun w hw => ?_)
    rcases Finset.mem_image.mp hw with ⟨l, hl, rfl⟩
    rw [mem_neighborFinset, delIntEdgesList_adj_iff]
    refine ⟨hH_le (c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)), ?_⟩
    rintro K' hK' ⟨h0K', hlK'⟩
    by_cases heq : K' = K
    · subst heq; exact (Finset.mem_filter.mp hl).2 hlK'
    · exact Finset.disjoint_left.mp (hdisj.forall hK' hK_mem heq) h0K' h0K
  have hsum_out : ∑ i ∈ J, (E_out i).card ≤ b K := by
    calc ∑ i ∈ J, (E_out i).card
        ≤ ∑ i ∈ J, (delIntEdgesList G Ks).degree (c ⟨i, 0⟩) := Finset.sum_le_sum hEout_le
      _ = ∑ x ∈ J.image (fun i => c ⟨i, 0⟩), (delIntEdgesList G Ks).degree x := by
          rw [Finset.sum_image (f := fun x => (delIntEdgesList G Ks).degree x)
            (g := fun i : Fin a.length => c ⟨i, 0⟩) (fun _ _ _ _ h => congrArg Sigma.fst (c.injective h))]
      _ ≤ ∑ x ∈ K, (delIntEdgesList G Ks).degree x :=
          Finset.sum_le_sum_of_subset (fun x hx => by
            rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
            exact (Finset.mem_filter.mp hi).2.2)
      _ ≤ b K := hb K hK
  have hper : ∀ i ∈ J, u + 1 ≤ (V_in i).card + (E_out i).card := fun i hi => by
    have hu : u ≤ a[i] := (Finset.mem_filter.mp hi).2.1
    have hnot0 : c ⟨i, 0⟩ ∉ ((Finset.univ : Finset (Fin a[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K)).image
        (fun l => c ⟨i, l.succ⟩) := by
      intro hm; rcases Finset.mem_image.mp hm with ⟨l, _, heq⟩
      have h2 := eq_of_heq (Sigma.ext_iff.mp (c.injective heq)).2; simp [Fin.ext_iff] at h2
    dsimp only [V_in, E_out]
    rw [Finset.card_insert_of_notMem hnot0,
        Finset.card_image_of_injective _ (hleaf_inj i),
        Finset.card_image_of_injective _ (hleaf_inj i)]
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin a[i])))
      (p := fun l : Fin a[i] => c ⟨i, l.succ⟩ ∈ K)
    rw [Finset.card_univ, Fintype.card_fin] at hpart; omega
  have hmul : (u + 1) * J.card ≤ K.card + b K := by
    calc (u + 1) * J.card = ∑ _i ∈ J, (u + 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ J, ((V_in i).card + (E_out i).card) := Finset.sum_le_sum hper
      _ = (∑ i ∈ J, (V_in i).card) + ∑ i ∈ J, (E_out i).card := Finset.sum_add_distrib
      _ ≤ K.card + b K := Nat.add_le_add hsum_in hsum_out
  exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hmul)
theorem multi_smart_of_coloring {N u v t : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} (hdisj : Ks.Pairwise Disjoint)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X U : Finset (Fin N)} {bf : Finset (Fin N) → ℕ}
    (hbf : ∀ K ∈ Ks, ∑ x ∈ K, (delIntEdgesList G Ks).degree x ≤ bf K)
    {R₀ : SimpleGraph (Fin N)} {b_R : ℕ}
    (hR₀deg : ∀ x, R₀.degree x ≤ u - 1)
    (hB₀deg : ∀ x, (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U \ R₀).degree x ≤ v - 1)
    (hboundary : ∑ x ∈ K_star, R₀.degree x ≤ b_R)
    (hu2 : 2 ≤ u) (hv1 : 1 ≤ v) (ht_le : t ≤ K_star.card)
    (hgt_a : starPackCapGe a u (K_star.card - t + (b_R - t)) +
        (∑ K ∈ Ks₁, (K.card + bf K) / (u + 1)) < countGe a u)
    (hgt_b : (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, (K.card + bf K) / (v + 1)) +
        X.card + t < countGe b v) :
    let Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
    let Q₁ := ∑ K ∈ Ks₁, (K.card + bf K) / (u + 1)
    let Q₂ := ∑ K ∈ Ks₂, (K.card + bf K) / (v + 1)
    let mR := starPackCapGe a u (K_star.card - t + (b_R - t))
    countGe a u + countGe b v ≤ mR + Q₁ + Q₂ + X.card + t + 1 + U.card := by
  intro Ks₂ Q₁ Q₂ mR
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  obtain ⟨U_K, hUK_sub, hUK_card, hUK_rem⟩ :=
    exists_subset_rem_sum_le K_star (fun x => R₀.degree x) ht_le
  set K_red := K_star \ U_K
  have hKred_card : K_red.card = K_star.card - t := by
    rw [Finset.card_sdiff_of_subset hUK_sub, hUK_card]
  obtain ⟨U_R, hUR_sub, hUR_card⟩ :=
    Finset.exists_subset_card_eq (Nat.min_le_left U.card (countGe a u - 1 - mR - Q₁))
  set U_B := U \ U_R
  have hUB_card : U_B.card = U.card - U_R.card := Finset.card_sdiff_of_subset hUR_sub
  let R : SimpleGraph (Fin N) := {
    Adj := fun x y => G.Adj x y ∧
      ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨
       (x ∈ K_red ∧ y ∈ K_red) ∨
       ((delIntEdgesList G Ks).Adj x y ∧ (x ∈ U_R ∨ y ∈ U_R)) ∨
       R₀.Adj x y)
    symm := ⟨fun _ _ ⟨hG, h⟩ => ⟨hG.symm, by
      rcases h with ⟨K, hK', hx, hy⟩ | ⟨hx, hy⟩ | ⟨hd, hx⟩ | hR
      · exact Or.inl ⟨K, hK', hy, hx⟩
      · exact Or.inr (Or.inl ⟨hy, hx⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hd.symm, hx.symm⟩))
      · exact Or.inr (Or.inr (Or.inr hR.symm))⟩⟩
    loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩
  }
  have hR_le : R ≤ G := fun _ _ h => h.1
  rcases hArr R hR_le with hred | hblue
  · exfalso
    obtain ⟨c⟩ := hred
    have hleaf_inj : ∀ i : Fin a.length, Function.Injective (fun l : Fin a[i] => c ⟨i, l.succ⟩) :=
      fun i _ _ heq => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective heq)).2)
    let Big := Finset.univ.filter (fun i : Fin a.length => u ≤ a[i])
    let I_K₁ := Finset.univ.filter (fun i : Fin a.length =>
      u ≤ a[i] ∧ ∃ K ∈ Ks₁, ∃ l : Fin a[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K)
    let I_UR := Finset.univ.filter (fun i : Fin a.length =>
      ∃ l : Fin (a[i] + 1), c ⟨i, l⟩ ∈ U_R)
    have hIK₁_le : I_K₁.card ≤ Q₁ :=
      card_stars_internal_Ks_ge_le hR_le hdisj
        (Subset.trans hKs₁ (Finset.erase_subset ..))
        (fun K hK' => hbf K (List.mem_toFinset.mp ((Finset.erase_subset ..) (hKs₁ hK')))) c
    have hIUR_le : I_UR.card ≤ U_R.card := stars_touching_le_card c U_R
    let J := Big \ (I_K₁ ∪ I_UR)
    have hJ_ctr : ∀ i ∈ J, c ⟨i, 0⟩ ∈ K_red := by
      intro i hi
      have hbi : u ≤ a[i] := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
      have hnotK₁ : i ∉ I_K₁ := fun h1 => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ h1)
      have hnotUR : i ∉ I_UR := fun h1 => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ h1)
      by_contra hnotK
      have hsub : ((Finset.univ : Finset (Fin a[i])).image (fun l => c ⟨i, l.succ⟩)) ⊆
          R₀.neighborFinset (c ⟨i, 0⟩) := by
        intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
        rw [mem_neighborFinset]
        have hRadj : R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
          c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
        rcases hRadj.2 with ⟨K, hK', h0, hl⟩ | hKr | ⟨_, hUR⟩ | hR0
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbi, K, hK', l, h0, hl⟩) hnotK₁
        · exact absurd hKr.1 hnotK
        · rcases hUR with hx | hy
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hx⟩) hnotUR
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, hy⟩) hnotUR
        · exact hR0
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (hleaf_inj i),
          Finset.card_univ, Fintype.card_fin, R₀.card_neighborFinset_eq_degree] at hc
      have := hR₀deg (c ⟨i, 0⟩); omega
    let V_in : Fin a.length → Finset (Fin N) := fun i =>
      insert (c ⟨i, 0⟩) (((Finset.univ : Finset (Fin a[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K_red)).image (fun l => c ⟨i, l.succ⟩))
    let E_out : Fin a.length → Finset (Fin N) := fun i =>
      ((Finset.univ : Finset (Fin a[i])).filter (fun l => c ⟨i, l.succ⟩ ∉ K_red)).image (fun l => c ⟨i, l.succ⟩)
    have hVin_sub : J.biUnion V_in ⊆ K_red := by
      intro x hx; rcases Finset.mem_biUnion.mp hx with ⟨i, hiJ, hxi⟩
      rcases Finset.mem_insert.mp hxi with rfl | h2
      · exact hJ_ctr i hiJ
      · rcases Finset.mem_image.mp h2 with ⟨l, hl, rfl⟩; exact (Finset.mem_filter.mp hl).2
    have hVin_disj : (J : Set (Fin a.length)).PairwiseDisjoint V_in := by
      intro i₁ _ i₂ _ hne; change Disjoint (V_in i₁) (V_in i₂)
      rw [Finset.disjoint_left]; intro x h1 h2
      have hg : ∀ i, x ∈ V_in i → ∃ l : Fin (a[i] + 1), c ⟨i, l⟩ = x := fun i hx => by
        rcases Finset.mem_insert.mp hx with rfl | h'
        · exact ⟨0, rfl⟩
        · rcases Finset.mem_image.mp h' with ⟨l, _, rfl⟩; exact ⟨l.succ, rfl⟩
      obtain ⟨l₁, hl₁⟩ := hg i₁ h1; obtain ⟨l₂, hl₂⟩ := hg i₂ h2
      exact hne (congrArg Sigma.fst (c.injective (hl₁.trans hl₂.symm)))
    have hEout_le : ∀ i ∈ J, (E_out i).card ≤ R₀.degree (c ⟨i, 0⟩) := by
      intro i hiJ
      have hbi : u ≤ a[i] := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hiJ).1).2
      have hnotK₁ : i ∉ I_K₁ := fun h1 => (Finset.mem_sdiff.mp hiJ).2 (Finset.mem_union_left _ h1)
      have hnotUR : i ∉ I_UR := fun h1 => (Finset.mem_sdiff.mp hiJ).2 (Finset.mem_union_right _ h1)
      rw [← R₀.card_neighborFinset_eq_degree]
      refine Finset.card_le_card (fun w hw => ?_)
      rcases Finset.mem_image.mp hw with ⟨l, hl, rfl⟩
      rw [mem_neighborFinset]
      have hRadj : R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
        c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
      rcases hRadj.2 with ⟨K, hK', h0, hl'⟩ | hKr | ⟨_, hUR⟩ | hR0
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbi, K, hK', l, h0, hl'⟩) hnotK₁
      · exact absurd hKr.2 (Finset.mem_filter.mp hl).2
      · rcases hUR with hx | hy
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hx⟩) hnotUR
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, hy⟩) hnotUR
      · exact hR0
    have hsum_in : ∑ i ∈ J, (V_in i).card ≤ K_star.card - t := by
      rw [← hKred_card, ← Finset.card_biUnion hVin_disj]; exact Finset.card_le_card hVin_sub
    have hsum_out : ∑ i ∈ J, (E_out i).card ≤ b_R - t := by
      calc ∑ i ∈ J, (E_out i).card
          ≤ ∑ i ∈ J, R₀.degree (c ⟨i, 0⟩) := Finset.sum_le_sum hEout_le
        _ = ∑ x ∈ J.image (fun i => c ⟨i, 0⟩), R₀.degree x := by
            rw [Finset.sum_image (f := fun x => R₀.degree x)
              (g := fun i : Fin a.length => c ⟨i, 0⟩) (fun _ _ _ _ h => congrArg Sigma.fst (c.injective h))]
        _ ≤ ∑ x ∈ K_red, R₀.degree x :=
            Finset.sum_le_sum_of_subset (fun x hx => by
              rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩; exact hJ_ctr i hi)
        _ ≤ b_R - t := hUK_rem.trans (Nat.sub_le_sub_right hboundary t)
    have hper_star : ∀ i ∈ J, a[i] + 1 ≤ (V_in i).card + (E_out i).card := fun i _ => by
      have hnot0 : c ⟨i, 0⟩ ∉ ((Finset.univ : Finset (Fin a[i])).filter (fun l => c ⟨i, l.succ⟩ ∈ K_red)).image
          (fun l => c ⟨i, l.succ⟩) := by
        intro hm; rcases Finset.mem_image.mp hm with ⟨l, _, heq⟩
        have h2 := eq_of_heq (Sigma.ext_iff.mp (c.injective heq)).2; simp [Fin.ext_iff] at h2
      dsimp only [V_in, E_out]
      rw [Finset.card_insert_of_notMem hnot0,
          Finset.card_image_of_injective _ (hleaf_inj i),
          Finset.card_image_of_injective _ (hleaf_inj i)]
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin a[i])))
        (p := fun l : Fin a[i] => c ⟨i, l.succ⟩ ∈ K_red)
      rw [Finset.card_univ, Fintype.card_fin] at hpart; omega
    have hsum_J : ∑ i ∈ J, (a[i] + 1) ≤ K_star.card - t + (b_R - t) :=
      le_trans (Finset.sum_le_sum hper_star) (by rw [Finset.sum_add_distrib]; exact Nat.add_le_add hsum_in hsum_out)
    have hBig_card : Big.card = countGe a u := (countGe_eq_card_fin a u).symm
    have hJ_ge : countGe a u - Q₁ - U_R.card ≤ J.card := by
      have h1 : Big.card ≤ J.card + (I_K₁ ∪ I_UR).card := by
        have hsub' : Big ⊆ J ∪ (I_K₁ ∪ I_UR) := fun x hx => by
          by_cases h : x ∈ I_K₁ ∪ I_UR
          · exact Finset.mem_union_right _ h
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
        exact le_trans (Finset.card_le_card hsub') (Finset.card_union_le ..)
      have h2 : (I_K₁ ∪ I_UR).card ≤ I_K₁.card + I_UR.card := Finset.card_union_le ..
      omega
    have hJ_pack : J.card ≤ mR :=
      card_le_starPackCapGe_of_sum_le ha.2.2
        (fun i hi => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2) hsum_J
    have hUR_le : U_R.card ≤ countGe a u - 1 - mR - Q₁ := by rw [hUR_card]; exact Nat.min_le_right ..
    dsimp only [mR, Q₁] at *; omega
  · obtain ⟨c⟩ := hblue
    have hleaf_inj : ∀ i : Fin b.length, Function.Injective (fun l : Fin b[i] => c ⟨i, l.succ⟩) :=
      fun i _ _ heq => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective heq)).2)
    have hGR_le : G \ R ≤ G := fun _ _ h => h.1
    let I_K₂ := Finset.univ.filter (fun i : Fin b.length =>
      v ≤ b[i] ∧ ∃ K ∈ Ks₂, ∃ l : Fin b[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K)
    let I_X := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ X)
    let I_UK := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ U_K)
    let I_UB := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ U_B)
    have hKs₂_sub : Ks₂ ⊆ Ks.toFinset := Subset.trans Finset.sdiff_subset (Finset.erase_subset ..)
    have hIK₂_le : I_K₂.card ≤ Q₂ :=
      card_stars_internal_Ks_ge_le hGR_le hdisj hKs₂_sub
        (fun K hK' => hbf K (List.mem_toFinset.mp (hKs₂_sub hK'))) c
    have hIX_le : I_X.card ≤ X.card := stars_touching_le_card c X
    have hIUK_le : I_UK.card ≤ U_K.card := stars_touching_le_card c U_K
    have hIUB_le : I_UB.card ≤ U_B.card := stars_touching_le_card c U_B
    let BigB := Finset.univ.filter (fun i : Fin b.length => v ≤ b[i])
    have hBigB_sub : BigB ⊆ I_K₂ ∪ I_X ∪ I_UK ∪ I_UB := by
      intro i hi; by_contra hnot
      have hbi : v ≤ b[i] := (Finset.mem_filter.mp hi).2
      have hnotK₂ : i ∉ I_K₂ := fun h => hnot (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
      have hnotX : i ∉ I_X := fun h => hnot (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
      have hnotUK : i ∉ I_UK := fun h => hnot (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      have hnotUB : i ∉ I_UB := fun h => hnot (Finset.mem_union_right _ h)
      have hsub : ((Finset.univ : Finset (Fin b[i])).image (fun l => c ⟨i, l.succ⟩)) ⊆
          (deleteVertsEdges H U \ R₀).neighborFinset (c ⟨i, 0⟩) := by
        intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
        rw [mem_neighborFinset]
        have hBadj : (G \ R).Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
          c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
        have hGadj : G.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := hBadj.1
        have hnotR : ¬ R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := hBadj.2
        have hdel : (delIntEdgesList G Ks).Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := by
          rw [delIntEdgesList_adj_iff]; refine ⟨hGadj, ?_⟩
          rintro K hKm ⟨h0K, hlK⟩
          by_cases hKe : K = K_star
          · subst hKe
            have h0nUK : c ⟨i, 0⟩ ∉ U_K := fun h => hnotUK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h⟩)
            have hlnUK : c ⟨i, l.succ⟩ ∉ U_K := fun h => hnotUK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, h⟩)
            exact hnotR ⟨hGadj, Or.inr (Or.inl ⟨Finset.mem_sdiff.mpr ⟨h0K, h0nUK⟩, Finset.mem_sdiff.mpr ⟨hlK, hlnUK⟩⟩)⟩
          · by_cases hK1 : K ∈ Ks₁
            · exact hnotR ⟨hGadj, Or.inl ⟨K, hK1, h0K, hlK⟩⟩
            · have hK2 : K ∈ Ks₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hKm⟩, hK1⟩
              exact hnotK₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbi, K, hK2, l, h0K, hlK⟩)
        have h0nX : c ⟨i, 0⟩ ∉ X := fun h => hnotX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h⟩)
        have hlnX : c ⟨i, l.succ⟩ ∉ X := fun h => hnotX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, h⟩)
        have h0nU : c ⟨i, 0⟩ ∉ U := fun h => by
          by_cases hUR : c ⟨i, 0⟩ ∈ U_R
          · exact hnotR ⟨hGadj, Or.inr (Or.inr (Or.inl ⟨hdel, Or.inl hUR⟩))⟩
          · exact hnotUB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, Finset.mem_sdiff.mpr ⟨h, hUR⟩⟩)
        have hlnU : c ⟨i, l.succ⟩ ∉ U := fun h => by
          by_cases hUR : c ⟨i, l.succ⟩ ∈ U_R
          · exact hnotR ⟨hGadj, Or.inr (Or.inr (Or.inl ⟨hdel, Or.inr hUR⟩))⟩
          · exact hnotUB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, Finset.mem_sdiff.mpr ⟨h, hUR⟩⟩)
        exact ⟨⟨⟨hdel, h0nX, hlnX⟩, h0nU, hlnU⟩, fun hR0 => hnotR ⟨hGadj, Or.inr (Or.inr (Or.inr hR0))⟩⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (hleaf_inj i),
          Finset.card_univ, Fintype.card_fin, SimpleGraph.card_neighborFinset_eq_degree] at hc
      have hBdeg' := hB₀deg (c ⟨i, 0⟩)
      change (deleteVertsEdges H U \ R₀).degree (c ⟨i, 0⟩) ≤ v - 1 at hBdeg'
      omega
    have hBigB_card : BigB.card = countGe b v := (countGe_eq_card_fin b v).symm
    have hcard_le : countGe b v ≤ Q₂ + X.card + t + U_B.card := by
      have h1 := Finset.card_le_card hBigB_sub
      have h2 := Finset.card_union_le (I_K₂ ∪ I_X ∪ I_UK) I_UB
      have h3 := Finset.card_union_le (I_K₂ ∪ I_X) I_UK
      have h4 := Finset.card_union_le I_K₂ I_X
      omega
    have hmin_ge : countGe a u - 1 - mR - Q₁ ≤ U.card := by
      by_contra hlt; push Not at hlt
      have hUR_eq : U_R.card = U.card := by rw [hUR_card]; omega
      dsimp only [Q₂, Ks₂] at *; omega
    have hUR_eq : U_R.card = countGe a u - 1 - mR - Q₁ := by rw [hUR_card]; omega
    dsimp only [mR, Q₁, Q₂, Ks₂] at *; omega
theorem lemma43_multi_smart {N u v t : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (_hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} (hdisj : Ks.Pairwise Disjoint)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)} {bf : Finset (Fin N) → ℕ}
    (hbf : ∀ K ∈ Ks, ∑ x ∈ K, (delIntEdgesList G Ks).degree x ≤ bf K)
    (hu2 : 2 ≤ u) (hv1 : 1 ≤ v) (ht_le : t ≤ K_star.card)
    (hgt_a : starPackCapGe a u (K_star.card - t + (noTrigBCap (bf K_star) u v - t)) +
        (∑ K ∈ Ks₁, (K.card + bf K) / (u + 1)) < countGe a u)
    (hgt_b : (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, (K.card + bf K) / (v + 1)) +
        X.card + t < countGe b v) :
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    let Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
    let Q₁ := ∑ K ∈ Ks₁, (K.card + bf K) / (u + 1)
    let Q₂ := ∑ K ∈ Ks₂, (K.card + bf K) / (v + 1)
    let mR := starPackCapGe a u (K_star.card - t + (noTrigBCap (bf K_star) u v - t))
    countGe a u + countGe b v ≤ mR + Q₁ + Q₂ + X.card + t + 1 + tauAB H (u - 1) (v - 1) := by
  intro H Ks₂ Q₁ Q₂ mR
  obtain ⟨U, hUcol, hUcard⟩ := exists_min_tauAB H (u - 1) (v - 1)
  have hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bf K_star := hbf K_star hK
  obtain ⟨R₀, _, hR₀deg, hB₀deg, hR₀_bdry⟩ := exists_ab_coloring_bdry_le hbstar hUcol
  rw [← hUcard]
  exact multi_smart_of_coloring ha hArr hdisj hK hKs₁ hbf hR₀deg hB₀deg
    hR₀_bdry hu2 hv1 ht_le hgt_a hgt_b
theorem lemma43_multi_smart_symm {N u v t : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} (hdisj : Ks.Pairwise Disjoint)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)} {bf : Finset (Fin N) → ℕ}
    (hbf : ∀ K ∈ Ks, ∑ x ∈ K, (delIntEdgesList G Ks).degree x ≤ bf K)
    (hu1 : 1 ≤ u) (hv2 : 2 ≤ v) (ht_le : t ≤ K_star.card)
    (hgt_b : starPackCapGe (b.drop X.card) v (K_star.card - t + (noTrigBCap (bf K_star) u v - t)) +
        (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, (K.card + bf K) / (v + 1)) < countGe (b.drop X.card) v)
    (hgt_a : (∑ K ∈ Ks₁, (K.card + bf K) / (u + 1)) + t < countGe a u) :
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    let Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
    let Q₁ := ∑ K ∈ Ks₁, (K.card + bf K) / (u + 1)
    let Q₂ := ∑ K ∈ Ks₂, (K.card + bf K) / (v + 1)
    let mB := starPackCapGe (b.drop X.card) v (K_star.card - t + (noTrigBCap (bf K_star) u v - t))
    countGe a u + countGe (b.drop X.card) v ≤ mB + Q₁ + Q₂ + t + 1 + tauAB H (u - 1) (v - 1) := by
  intro H Ks₂ Q₁ Q₂ mB
  set G₁ := deleteVertsEdges G X
  have hX_lt : X.card < b.length := by
    by_contra hge; push Not at hge
    have h0 : countGe (b.drop X.card) v = 0 := by rw [List.drop_eq_nil_of_le hge]; simp [countGe]
    omega
  have hb1 : IsValidSeq (b.drop X.card) := isValidSeq_drop hb X.card hX_lt
  have hG1_arr : Arrows G₁ (starForestL a) (starForestL (b.drop X.card)) :=
    arrows_deleteVertsEdges_right ha hb hArr X hX_lt
  have hG1_sw : Arrows G₁ (starForestL (b.drop X.card)) (starForestL a) :=
    arrows_symm hG1_arr
  have hKs₂_sub : Ks₂ ⊆ Ks.toFinset.erase K_star := Finset.sdiff_subset
  have hdiff_eq : (Ks.toFinset.erase K_star) \ Ks₂ = Ks₁ := Finset.sdiff_sdiff_eq_self hKs₁
  have hbf1 : ∀ K ∈ Ks, ∑ x ∈ K, (delIntEdgesList G₁ Ks).degree x ≤ bf K := fun K hKm => by
    refine le_trans (Finset.sum_le_sum (fun x _ => ?_)) (hbf K hKm)
    rw [← (delIntEdgesList G₁ Ks).card_neighborFinset_eq_degree,
        ← (delIntEdgesList G Ks).card_neighborFinset_eq_degree]
    refine Finset.card_le_card (fun w hw => ?_)
    rw [mem_neighborFinset, delIntEdgesList_adj_iff] at hw ⊢
    exact ⟨(deleteVertsEdges_le G X) hw.1, hw.2⟩
  have hH_eq : deleteVertsEdges (delIntEdgesList G₁ Ks) ∅ = H := by
    ext x y; simp only [H, G₁, deleteVertsEdges, delIntEdgesList_adj_iff, Finset.notMem_empty,
      not_false_eq_true, and_true]; tauto
  have hgt_b' : starPackCapGe (b.drop X.card) v (K_star.card - t + (noTrigBCap (bf K_star) v u - t)) +
      (∑ K ∈ Ks₂, (K.card + bf K) / (v + 1)) < countGe (b.drop X.card) v := by
    rw [← noTrigBCap_comm]; exact hgt_b
  have hgt_a' : (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₂, (K.card + bf K) / (u + 1)) +
      (∅ : Finset (Fin N)).card + t < countGe a u := by
    rw [hdiff_eq, Finset.card_empty, add_zero]; exact hgt_a
  have hres := lemma43_multi_smart hb1 ha hG1_sw hdisj hK hKs₂_sub (X := ∅) hbf1 hv2 hu1 ht_le hgt_b' hgt_a'
  dsimp only at hres
  rw [hH_eq, hdiff_eq, Finset.card_empty, add_zero, tauAB_comm, ← noTrigBCap_comm] at hres
  change countGe (b.drop X.card) v + countGe a u ≤ mB + Q₂ + Q₁ + t + 1 + tauAB H (u - 1) (v - 1) at hres
  omega
end Erdos561
end Mod119
section Mod120
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma countGe_antitone_val (l : List ℕ) {u₁ u₂ : ℕ} (h : u₁ ≤ u₂) :
    countGe l u₂ ≤ countGe l u₁ := by
  rw [countGe_eq_card_fin, countGe_eq_card_fin]
  exact Finset.card_le_card (fun i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans h (Finset.mem_filter.mp hi).2⟩)
lemma layerW_shiftFam_ge_of_UV {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d k h x U V : ℕ} {S : Finset ℕ} (hS : ∀ y ∈ S, y ≤ d) (hx : x ∈ S)
    (hh : 1 ≤ h) (hU1 : 1 ≤ U) (hV1 : 1 ≤ V) (hUV : U + V = h + k + 1)
    (hAn : x < countGe n U) (hBm : d - x < countGe m V) :
    countGe n U + countGe m V - d - 1 ≤ layerW (shiftFam n m d S k) h := by
  rw [layerW_shiftFam_k_eq hn hm hh]
  have hF0 := isValidFam_shiftFam hn hm d S 0
  have hdrop_n : countGe (n.drop x) U = countGe n U - x := ns_countGe_drop_antitone hn.2.2 x U
  have hdrop_m : countGe (m.drop (d - x)) V = countGe m V - (d - x) :=
    ns_countGe_drop_antitone hm.2.2 (d - x) V
  have hna_ne : n.drop x ≠ [] := by
    intro hnil; have h0 : countGe (n.drop x) U = 0 := by rw [hnil]; simp [countGe]
    omega
  have hmb_ne : m.drop (d - x) ≠ [] := by
    intro hnil; have h0 : countGe (m.drop (d - x)) V = 0 := by rw [hnil]; simp [countGe]
    omega
  have hmem0 : (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0 := by
    rw [mem_shiftFam_iff]
    exact ⟨⟨hna_ne, hmb_ne⟩, x, hx, 0, le_rfl,
      (dropSeqIter_zero (fun y hy => hn.2.1 y (List.mem_of_mem_drop hy))).symm,
      (dropSeqIter_zero (fun y hy => hm.2.1 y (List.mem_of_mem_drop hy))).symm⟩
  rw [layerW_eq_sup_singleton hF0 (h + k) (by omega)]
  refine le_trans ?_ (Finset.le_sup (f := fun q => layerW ({q} : Finset (List ℕ × List ℕ)) (h + k)) hmem0)
  have hge := layerW_singleton_ge_of_countGe (hF0 _ hmem0).1 (hF0 _ hmem0).2
    (show 1 ≤ countGe (n.drop x) U by omega) (show 1 ≤ countGe (m.drop (d - x)) V by omega)
  dsimp only at hge
  have hsum : U + V - 1 = h + k := by omega
  rw [hsum] at hge
  have hx_le := hS x hx
  omega
lemma layerW_shiftFam_achieved_UV {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d k h : ℕ} {S : Finset ℕ} (hS : ∀ y ∈ S, y ≤ d)
    (hh : 1 ≤ h) (hpos : 1 ≤ layerW (shiftFam n m d S k) h) :
    ∃ x ∈ S, ∃ U V : ℕ, 1 ≤ U ∧ 1 ≤ V ∧ U + V = h + k + 1 ∧
      x < countGe n U ∧ d - x < countGe m V ∧
      layerW (shiftFam n m d S k) h = countGe n U + countGe m V - d - 1 := by
  rw [layerW_shiftFam_k_eq hn hm hh] at hpos ⊢
  have hF0 := isValidFam_shiftFam hn hm d S 0
  have hne : (shiftFam n m d S 0).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : layerW (shiftFam n m d S 0) (h + k) = 0 := by rw [hemp]; unfold layerW; simp [lenFam]
    omega
  obtain ⟨⟨a0, b0⟩, hmem0, hpmax⟩ := Finset.exists_mem_eq_sup (shiftFam n m d S 0) hne
    (fun q => layerW ({q} : Finset (List ℕ × List ℕ)) (h + k))
  have hWh : layerW (shiftFam n m d S 0) (h + k) =
      layerW ({(a0, b0)} : Finset (List ℕ × List ℕ)) (h + k) := by
    rw [layerW_eq_sup_singleton hF0 (h + k) (by omega), hpmax]
  have hWh_pos : 1 ≤ layerW ({(a0, b0)} : Finset (List ℕ × List ℕ)) (h + k) := by omega
  obtain ⟨U, V, hU1, hV1, hUV, hAu, hBv, hWeq⟩ :=
    layerW_singleton_achieved (hF0 _ hmem0).1 (hF0 _ hmem0).2 (h := h + k) (by omega) hWh_pos
  dsimp only at hAu hBv hWeq
  obtain ⟨_, x, hxS, c0, hc0, ha0_eq, hb0_eq⟩ := mem_shiftFam_iff.mp hmem0
  dsimp only at ha0_eq hb0_eq
  have hc0_0 : c0 = 0 := by omega
  subst hc0_0
  rw [dropSeqIter_zero (fun y hy => hn.2.1 y (List.mem_of_mem_drop hy))] at ha0_eq
  rw [Nat.sub_zero, dropSeqIter_zero (fun y hy => hm.2.1 y (List.mem_of_mem_drop hy))] at hb0_eq
  rw [ha0_eq, ns_countGe_drop_antitone hn.2.2 x U] at hAu hWeq
  rw [hb0_eq, ns_countGe_drop_antitone hm.2.2 (d - x) V] at hBv hWeq
  have hx_le := hS x hxS
  rw [hWh, ha0_eq, hb0_eq, hWeq]
  exact ⟨x, hxS, U, V, hU1, hV1, by omega, by omega, by omega, by omega⟩
lemma layerW_shiftFam_antitone {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d k h₁ h₂ : ℕ} {S : Finset ℕ} (hS : ∀ y ∈ S, y ≤ d) (hh₁ : 1 ≤ h₁) (hle : h₁ ≤ h₂) :
    layerW (shiftFam n m d S k) h₂ ≤ layerW (shiftFam n m d S k) h₁ := by
  by_cases h0 : layerW (shiftFam n m d S k) h₂ = 0
  · omega
  have hh₂ : 1 ≤ h₂ := le_trans hh₁ hle
  have hpos₂ : 1 ≤ layerW (shiftFam n m d S k) h₂ := Nat.pos_of_ne_zero h0
  obtain ⟨x, hxS, U, V, hU1, hV1, hUV, hAn, hBm, hEq⟩ :=
    layerW_shiftFam_achieved_UV hn hm hS hh₂ hpos₂
  let δ := h₂ - h₁
  let dU := min (U - 1) δ
  let U' := U - dU
  let V' := V - (δ - dU)
  have hU'1 : 1 ≤ U' := by dsimp only [U', dU]; omega
  have hV'1 : 1 ≤ V' := by dsimp only [V', dU, δ]; omega
  have hUV' : U' + V' = h₁ + k + 1 := by dsimp only [U', V', dU, δ]; omega
  have hAn' : countGe n U ≤ countGe n U' := countGe_antitone_val n (by dsimp only [U']; omega)
  have hBm' : countGe m V ≤ countGe m V' := countGe_antitone_val m (by dsimp only [V']; omega)
  have hge := layerW_shiftFam_ge_of_UV hn hm hS hxS hh₁ hU'1 hV'1 hUV' (by omega) (by omega)
  omega
namespace CaseIICtx
noncomputable def Δ_rest (ctx : CaseIICtx) (K_star : Finset (Fin ctx.N)) : ℕ :=
  ((ctx.Ks.erase K_star).map (fun K => K.card / 2)).sum + ctx.X.card
noncomputable def S_rest (ctx : CaseIICtx) (K_star : Finset (Fin ctx.N)) : Finset ℕ :=
  finsetAdd ctx.S (achievableSet (ctx.Ks.erase K_star) ctx.X)
noncomputable def F_blue (ctx : CaseIICtx) (K_star : Finset (Fin ctx.N)) : Finset (List ℕ × List ℕ) :=
  shiftFam ctx.n (exactRemQK ctx.m (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) ctx.k)
    (ctx.d + ctx.Δ_rest K_star) (ctx.S_rest K_star) ctx.k
noncomputable def F_red (ctx : CaseIICtx) (K_star : Finset (Fin ctx.N)) : Finset (List ℕ × List ℕ) :=
  shiftFam (exactRemQK ctx.n (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) ctx.k) ctx.m
    (ctx.d + ctx.Δ_rest K_star) (ctx.S_rest K_star) ctx.k
lemma Δ_eq_Δ_rest_add (ctx : CaseIICtx) {K_star : Finset (Fin ctx.N)} (hK : K_star ∈ ctx.Ks) :
    ctx.Δ = ctx.Δ_rest K_star + K_star.card / 2 := by
  unfold Δ Δ_rest
  have hperm := List.perm_cons_erase hK
  have hsum := (hperm.map (fun K : Finset (Fin ctx.N) => K.card / 2)).sum_eq
  simp only [List.map_cons, List.sum_cons] at hsum
  omega
lemma hS_rest (ctx : CaseIICtx) (K_star : Finset (Fin ctx.N)) :
    ∀ z ∈ ctx.S_rest K_star, z ≤ ctx.d + ctx.Δ_rest K_star := by
  intro z hz
  rcases mem_finsetAdd_iff.mp hz with ⟨x, hx, w, hw, rfl⟩
  have := ctx.hS x hx
  have := achievableSet_le_delta (ctx.hnd.erase K_star) hw
  unfold Δ_rest; omega
lemma mem_S'_iff_S_rest (ctx : CaseIICtx) {K_star : Finset (Fin ctx.N)} (hK : K_star ∈ ctx.Ks)
    (z : ℕ) :
    z ∈ ctx.S' ↔ z ∈ ctx.S_rest K_star ∨ ∃ y ∈ ctx.S_rest K_star, z = y + K_star.card / 2 := by
  unfold S' S_rest
  simp only [mem_finsetAdd_iff, mem_achievableSet_iff]
  constructor
  · rintro ⟨x, hxS, w, ⟨Ks₁, hKs₁, r', hr', rfl⟩, rfl⟩
    by_cases hmem : K_star ∈ Ks₁
    · right
      refine ⟨x + ((∑ K ∈ Ks₁.erase K_star, K.card / 2) + r'), ⟨x, hxS, _, ⟨Ks₁.erase K_star, ?_, r', hr', rfl⟩, rfl⟩, ?_⟩
      · intro K hKe
        have hne := (Finset.mem_erase.mp hKe).1
        have hK1 := hKs₁ (Finset.mem_erase.mp hKe).2
        rw [List.mem_toFinset] at hK1 ⊢
        exact (ctx.hnd.mem_erase_iff).mpr ⟨hne, hK1⟩
      · have hs := Finset.add_sum_erase Ks₁ (fun K => K.card / 2) hmem; omega
    · left
      refine ⟨x, hxS, _, ⟨Ks₁, ?_, r', hr', rfl⟩, rfl⟩
      intro K hK1
      have hne : K ≠ K_star := fun h => hmem (h ▸ hK1)
      have hKm := List.mem_toFinset.mp (hKs₁ hK1)
      exact List.mem_toFinset.mpr ((ctx.hnd.mem_erase_iff).mpr ⟨hne, hKm⟩)
  · rintro (⟨x, hxS, w, ⟨Ks₁, hKs₁, r', hr', rfl⟩, rfl⟩ | ⟨_, ⟨x, hxS, w, ⟨Ks₁, hKs₁, r', hr', rfl⟩, rfl⟩, rfl⟩)
    · refine ⟨x, hxS, _, ⟨Ks₁, ?_, r', hr', rfl⟩, rfl⟩
      intro K hK1
      exact List.mem_toFinset.mpr (List.mem_of_mem_erase (List.mem_toFinset.mp (hKs₁ hK1)))
    · have hnot : K_star ∉ Ks₁ := fun h =>
        (ctx.hnd.mem_erase_iff.mp (List.mem_toFinset.mp (hKs₁ h))).1 rfl
      refine ⟨x, hxS, (∑ K ∈ insert K_star Ks₁, K.card / 2) + r', ⟨insert K_star Ks₁, ?_, r', hr', rfl⟩, ?_⟩
      · intro K hK1
        rcases Finset.mem_insert.mp hK1 with rfl | hK2
        · exact List.mem_toFinset.mpr hK
        · exact List.mem_toFinset.mpr (List.mem_of_mem_erase (List.mem_toFinset.mp (hKs₁ hK2)))
      · rw [Finset.sum_insert hnot]; ring
lemma arrows_F_blue (ctx : CaseIICtx) {K_star : Finset (Fin ctx.N)} (hK : K_star ∈ ctx.Ks) :
    ArrowsFam ctx.H (ctx.F_blue K_star) :=
  arrowsFam_exactRemQK_shiftFam_blue ctx.hn ctx.hm ctx.hS ctx.hG ctx.Ks ctx.hnd hK ctx.X
    (ctx.hodd K_star hK) (sum_degree_delIntEdgesList_le_bdryDef hK (ctx.hcomp K_star hK))
lemma arrows_F_red (ctx : CaseIICtx) {K_star : Finset (Fin ctx.N)} (hK : K_star ∈ ctx.Ks) :
    ArrowsFam ctx.H (ctx.F_red K_star) :=
  arrowsFam_exactRemQK_shiftFam_red ctx.hn ctx.hm ctx.hS ctx.hG ctx.Ks ctx.hnd hK ctx.X
    (ctx.hodd K_star hK) (sum_degree_delIntEdgesList_le_bdryDef hK (ctx.hcomp K_star hK))
lemma targetLFam_F_blue_lt (ctx : CaseIICtx) {K_star : Finset (Fin ctx.N)} (hK : K_star ∈ ctx.Ks)
    (hmt : 1 ≤ exactRemQKCount ctx.m (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) ctx.k 1) :
    targetLFam (ctx.F_blue K_star) < ctx.L_bound := by
  have hS_ex : ∀ z ∈ ctx.S_rest K_star, ∃ x ∈ ctx.S, x ≤ z ∧ z - x ≤ ctx.Δ_rest K_star := by
    intro z hz; rcases mem_finsetAdd_iff.mp hz with ⟨x, hx, w, hw, rfl⟩
    have := achievableSet_le_delta (ctx.hnd.erase K_star) hw
    exact ⟨x, hx, by omega, by unfold Δ_rest; omega⟩
  exact ctx.hFsub_lt _ (isValidFam_shiftFam ctx.hn (isValidSeq_exactRemQK _ _ _ _ hmt) _ _ _)
    (fun h hh => layerW_exactRemQK_blue_le ctx.hn ctx.hm ctx.hS hS_ex hmt hh)
    (ctx.arrows_F_blue hK)
lemma targetLFam_F_red_lt (ctx : CaseIICtx) {K_star : Finset (Fin ctx.N)} (hK : K_star ∈ ctx.Ks)
    (hnt : 1 ≤ exactRemQKCount ctx.n (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) ctx.k 1) :
    targetLFam (ctx.F_red K_star) < ctx.L_bound := by
  have hle_W : ∀ h, 1 ≤ h → layerW (ctx.F_red K_star) h ≤ layerW ctx.F h := by
    intro h hh
    have hS_sw : ∀ x ∈ ctx.S.image (fun y => ctx.d - y), x ≤ ctx.d := fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩; omega
    have hS_rest_ex : ∀ z ∈ (ctx.S_rest K_star).image (fun y => ctx.d + ctx.Δ_rest K_star - y),
        ∃ x ∈ ctx.S.image (fun y => ctx.d - y), x ≤ z ∧ z - x ≤ ctx.Δ_rest K_star := by
      intro z hz; rcases Finset.mem_image.mp hz with ⟨_, hmem, rfl⟩
      rcases mem_finsetAdd_iff.mp hmem with ⟨x, hx, w, hw, rfl⟩
      have := ctx.hS x hx; have := achievableSet_le_delta (ctx.hnd.erase K_star) hw
      exact ⟨ctx.d - x, Finset.mem_image.mpr ⟨x, hx, rfl⟩,
        by unfold Δ_rest; omega, by unfold Δ_rest; omega⟩
    have h1 := layerW_exactRemQK_blue_le ctx.hm ctx.hn hS_sw hS_rest_ex hnt hh
    rw [shiftFam_swap (ctx.hS_rest K_star), layerW_image_swap] at h1
    rw [shiftFam_swap ctx.hS, layerW_image_swap] at h1
    exact h1
  exact ctx.hFsub_lt _ (isValidFam_shiftFam (isValidSeq_exactRemQK _ _ _ _ hnt) ctx.hm _ _ _)
    hle_W (ctx.arrows_F_red hK)
lemma close_by_remRed_ctx (ctx : CaseIICtx) {K_star : Finset (Fin ctx.N)} (hK : K_star ∈ ctx.Ks)
    (hnt : 1 ≤ exactRemQKCount ctx.n (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) ctx.k 1)
    (hgoal : (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤
      ctx.D * ctx.Δ + ctx.E_const + ∑ h ∈ Finset.Icc 1 ctx.D, layerW (ctx.F_red K_star) h) :
    ctx.Goal :=
  close_by_remRed ctx.hn ctx.hm ctx.hS ctx.hG ctx.hIH ctx.hnd ctx.hcomp hK ctx.X ctx.he_tot
    ctx.hFsub_lt hnt hgoal
lemma close_by_dpZ_remRed_ctx (ctx : CaseIICtx) {K_star : Finset (Fin ctx.N)} (hK : K_star ∈ ctx.Ks)
    (hnt : 1 ≤ exactRemQKCount ctx.n (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) ctx.k 1)
    {M : ℕ} (hM1 : 1 ≤ M) (hMD : M ≤ ctx.D) (αf βf : ℕ → ℕ)
    (hspec : ∀ h ∈ Finset.Icc (M + 1) ctx.D,
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h))))
    (hgoal : (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤
      ctx.D * ctx.Δ + ctx.E_const + (∑ h ∈ Finset.Icc 1 M, layerW (ctx.F_red K_star) h) +
        ∑ h ∈ Finset.Icc (M + 1) ctx.D, tauAB ctx.H (αf h) (βf h)) :
    ctx.Goal := by
  have hdp := degree_peel_sum_zeroOffset hM1 hMD (isValidSeq_exactRemQK _ _ _ _ hnt) ctx.hm
    (ctx.hS_rest K_star) (ctx.arrows_F_red hK) ctx.hIH (ctx.targetLFam_F_red_lt hK hnt) αf βf hspec
  have he := ctx.he_tot; unfold Goal Δ E_const H F_red at *; omega
lemma close_by_dpAB_remBlue_ctx (ctx : CaseIICtx) {K_star : Finset (Fin ctx.N)} (hK : K_star ∈ ctx.Ks)
    (hmt : 1 ≤ exactRemQKCount ctx.m (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) ctx.k 1)
    {M : ℕ} (hM1 : 1 ≤ M) (hMD : M + 1 ≤ ctx.D) (αf βf : ℕ → ℕ)
    (hsum : ∀ h ∈ Finset.Icc (M + 2) ctx.D, αf h + βf h = h - 1)
    (hgoal : (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤
      ctx.D * ctx.Δ + ctx.E_const + (∑ h ∈ Finset.Icc 1 M, layerW (ctx.F_blue K_star) h) +
        ∑ h ∈ Finset.Icc (M + 2) ctx.D, tauAB ctx.H (αf h) (βf h)) :
    ctx.Goal := by
  have hdp := degree_peel_sum_tauAB ctx.hn (isValidSeq_exactRemQK _ _ _ _ hmt)
    (ctx.hS_rest K_star) (ctx.arrows_F_blue hK) ctx.hIH (ctx.targetLFam_F_blue_lt hK hmt)
    hM1 hMD αf βf hsum
  have he := ctx.he_tot; unfold Goal Δ E_const H F_blue at *; omega
lemma close_by_dpAB_remRed_ctx (ctx : CaseIICtx) {K_star : Finset (Fin ctx.N)} (hK : K_star ∈ ctx.Ks)
    (hnt : 1 ≤ exactRemQKCount ctx.n (K_star.card / 2) (bdryDef ctx.G ctx.D K_star) ctx.k 1)
    {M : ℕ} (hM1 : 1 ≤ M) (hMD : M + 1 ≤ ctx.D) (αf βf : ℕ → ℕ)
    (hsum : ∀ h ∈ Finset.Icc (M + 2) ctx.D, αf h + βf h = h - 1)
    (hgoal : (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤
      ctx.D * ctx.Δ + ctx.E_const + (∑ h ∈ Finset.Icc 1 M, layerW (ctx.F_red K_star) h) +
        ∑ h ∈ Finset.Icc (M + 2) ctx.D, tauAB ctx.H (αf h) (βf h)) :
    ctx.Goal := by
  have hdp := degree_peel_sum_tauAB (isValidSeq_exactRemQK _ _ _ _ hnt) ctx.hm
    (ctx.hS_rest K_star) (ctx.arrows_F_red hK) ctx.hIH (ctx.targetLFam_F_red_lt hK hnt)
    hM1 hMD αf βf hsum
  have he := ctx.he_tot; unfold Goal Δ E_const H F_red at *; omega
end CaseIICtx
end Erdos561
end Mod120
section Mod121
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma fitBdry_k0_UV_le_ab {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀) (hk0 : ctx.k = 0)
    {a b : List ℕ} (hmem : (a, b) ∈ ctx.F)
    {h : ℕ} (hh : 1 ≤ h) (hpos : 1 ≤ layerW ctx.F h) :
    ∃ U V : ℕ, 1 ≤ U ∧ 1 ≤ V ∧ U + V = h + 1 ∧
      layerW ctx.F h + w.w_star ≤
        ctx.Δ + (countGe (a.drop w.W₁) U + countGe (b.drop (w.W₂ + ctx.X.card)) V - 1) := by
  obtain ⟨_, x₀, hx₀S, c₀, hc₀, ha₀_eq, hb₀_eq⟩ := mem_shiftFam_iff.mp hmem
  dsimp only at ha₀_eq hb₀_eq
  have hc₀0 : c₀ = 0 := by omega
  subst hc₀0
  have ha_eq : a = ctx.n.drop x₀ := by
    rw [ha₀_eq]; exact dropSeqIter_zero (fun y hy => ctx.hn.2.1 y (List.mem_of_mem_drop hy))
  have hb_eq : b = ctx.m.drop (ctx.d - x₀) := by
    rw [hb₀_eq, hk0, Nat.sub_zero]
    exact dropSeqIter_zero (fun y hy => ctx.hm.2.1 y (List.mem_of_mem_drop hy))
  obtain ⟨x₁, hx₁S, U, V, hU1, hV1, hUV, hAn, hBm, hEq⟩ :=
    layerW_shiftFam_achieved_UV ctx.hn ctx.hm ctx.hS hh hpos
  have hx₀d := ctx.hS x₀ hx₀S
  have hx₁d := ctx.hS x₁ hx₁S
  have hcancel := fitBdry_k0_shift_cancel hx₀d hx₁d hAn hBm
  have ha'U : countGe (a.drop w.W₁) U = countGe ctx.n U - x₀ - w.W₁ := by
    rw [ha_eq, List.drop_drop, ns_countGe_drop_antitone ctx.hn.2.2 (x₀ + w.W₁) U]; omega
  have hb'V : countGe (b.drop (w.W₂ + ctx.X.card)) V = countGe ctx.m V - (ctx.d - x₀) - (w.W₂ + ctx.X.card) := by
    rw [hb_eq, List.drop_drop, ns_countGe_drop_antitone ctx.hm.2.2 (ctx.d - x₀ + (w.W₂ + ctx.X.card)) V]; omega
  have hsumΔ := w.hsumΔ
  have hKcard := w.hK_card
  change layerW ctx.F h = countGe ctx.n U + countGe ctx.m V - ctx.d - 1 at hEq
  dsimp only [TrappedWitness.w_star, TrappedWitness.W₁, TrappedWitness.W₂] at ha'U hb'V ⊢
  exact ⟨U, V, hU1, hV1, by omega, by omega⟩
lemma fitBdry_k0_active_source {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hk0 : ctx.k = 0) {a b : List ℕ} (mem : (a, b) ∈ ctx.F) {h : ℕ} (hh : 1 ≤ h)
    (active : ctx.Δ < layerW ctx.F h + w.w_star) :
    ∃ u v : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ u + v = h + 1 ∧
      1 ≤ countGe (a.drop w.W₁) u + countGe (b.drop (w.W₂ + ctx.X.card)) v ∧
      layerW ctx.F h + w.w_star + 1 ≤
        ctx.Δ + countGe (a.drop w.W₁) u + countGe (b.drop (w.W₂ + ctx.X.card)) v := by
  have hw : w.w_star ≤ ctx.Δ := by have := w.hsumΔ; dsimp only [TrappedWitness.w_star]; omega
  obtain ⟨u, v, hu, hv, eq, bound⟩ := fitBdry_k0_UV_le_ab w hk0 mem hh (by omega)
  exact ⟨u, v, hu, hv, eq, by omega, by omega⟩
lemma fitBdry_k0_UV_le {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀) (hk0 : ctx.k = 0)
    {h : ℕ} (hh : 1 ≤ h) (hpos : 1 ≤ layerW ctx.F h) :
    ∃ U V : ℕ, 1 ≤ U ∧ 1 ≤ V ∧ U + V = h + 1 ∧
      layerW ctx.F h + w.w_star ≤ ctx.Δ + (countGe w.a' U + countGe w.b' V - 1) := by
  exact fitBdry_k0_UV_le_ab w hk0 w.hmem hh hpos
lemma fitBdry_k0_W1_le {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀) (hk0 : ctx.k = 0) :
    layerW ctx.F 1 + w.w_star ≤ ctx.Δ + w.a'.length + w.b'.length - 1 := by
  by_cases hpos : 1 ≤ layerW ctx.F 1
  · obtain ⟨U, V, hU1, hV1, hUV, hle⟩ := fitBdry_k0_UV_le w hk0 le_rfl hpos
    have hU : U = 1 := by omega
    have hV : V = 1 := by omega
    subst hU; subst hV
    rw [ns_countGe_one_eq_length w.ha', ns_countGe_one_eq_length w.hb'] at hle
    have ha1 := isValidSeq_length_pos w.ha'
    have hb1 := isValidSeq_length_pos w.hb'
    omega
  · have hsumΔ := w.hsumΔ
    have ha1 := isValidSeq_length_pos w.ha'
    have hb1 := isValidSeq_length_pos w.hb'
    dsimp only [TrappedWitness.w_star] at *
    omega
lemma layerW_shiftFam_drop_card_le {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d k h : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d) (hh : 1 ≤ h) :
    ∀ t : ℕ, layerW (shiftFam n m d S k) h ≤
      t + layerW (shiftFam n m (d + t) (finsetAdd S (Finset.range (t + 1))) k) h := by
  intro t
  rw [layerW_shiftFam_full_shift hn hm hS t hh]
  omega
end Erdos561
end Mod121
section Mod122
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
theorem caseII_seq_le_D (ctx : CaseIICtx) {a b : List ℕ} (hmem : (a, b) ∈ ctx.F) :
    (∀ x ∈ a, x ≤ ctx.D) ∧ (∀ y ∈ b, y ≤ ctx.D) := by
  obtain ⟨ha, hb⟩ := ctx.hF_val (a, b) hmem
  obtain ⟨hA, hB⟩ := head_le_of_arrows_deg_le ha hb ctx.hdegG (ctx.hG (a, b) hmem)
  have bounded {l : List ℕ} (hl : IsValidSeq l) (head : l[0]'(isValidSeq_length_pos hl) ≤ ctx.D) :
      ∀ x ∈ l, x ≤ ctx.D := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    exact (isValidSeq_antitone hl (show (⟨0, isValidSeq_length_pos hl⟩ : Fin l.length) ≤ ⟨i, hi⟩ from Nat.zero_le _)).trans head
  exact ⟨bounded ha hA, bounded hb hB⟩
def componentCoverEdges {N : ℕ} (G : SimpleGraph (Fin N))
    (Ks : Finset (Finset (Fin N))) (U : Finset (Fin N)) : SimpleGraph (Fin N) where
  Adj u v := G.Adj u v ∧ ((∃ K ∈ Ks, u ∈ K ∧ v ∈ K) ∨ u ∈ U ∨ v ∈ U)
  symm := ⟨fun _ _ ⟨edge, h⟩ => ⟨edge.symm, by
    rcases h with ⟨K, hK, hu, hv⟩ | hu | hv
    · exact Or.inl ⟨K, hK, hv, hu⟩
    · exact Or.inr (Or.inr hu)
    · exact Or.inr (Or.inl hv)⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩
lemma fitBdry_red_vc_gives_blue_ab {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {a b : List ℕ} (hmem : (a, b) ∈ ctx.F)
    (hs_pos : 1 ≤ (a.drop w.W₁).length)
    {R : SimpleGraph (Fin ctx.N)} (hR_le : R ≤ ctx.G)
    {U_R : Finset (Fin ctx.N)} (hUR_le : U_R.card ≤ (a.drop w.W₁).length - 1)
    (hcov : ∀ u v, R.Adj u v → (∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K) ∨ u ∈ U_R ∨ v ∈ U_R) :
    (starForestL b).IsContained (ctx.G \ R) := by
  have hNpos : 0 < ctx.N := by
    have := w.hK_card; have : w.K_star.card ≤ ctx.N := by simpa using Finset.card_le_univ w.K_star
    omega
  have ha_val : IsValidSeq a := (ctx.hF_val (a, b) hmem).1
  have hArr : Arrows ctx.G (starForestL a) (starForestL b) := ctx.hG (a, b) hmem
  rcases hArr R hR_le with ⟨⟨cR⟩⟩ | hB
  · exfalso
    let J_K1 := Finset.univ.filter (fun i : Fin a.length =>
      ∃ K ∈ w.Ks₁, ∃ j : Fin a[i], cR ⟨i, 0⟩ ∈ K ∧ cR ⟨i, j.succ⟩ ∈ K)
    let J_U := Finset.univ.filter (fun i : Fin a.length =>
      ∃ j : Fin (a[i] + 1), cR ⟨i, j⟩ ∈ U_R)
    have hJK1 : J_K1.card ≤ w.W₁ := card_stars_using_Ks_le_fb cR w.Ks₁
    have hJU : J_U.card ≤ U_R.card :=
      card_stars_hitting_set_le_fb hNpos cR J_U U_R (fun _ hi => (Finset.mem_filter.mp hi).2)
    have hsub : (Finset.univ : Finset (Fin a.length)) ⊆ J_K1 ∪ J_U := fun i _ => by
      let l0 : Fin a[i] := ⟨0, isValidSeq_pos ha_val i⟩
      have hadj : R.Adj (cR ⟨i, 0⟩) (cR ⟨i, l0.succ⟩) :=
        cR.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
      rcases hcov _ _ hadj with ⟨K, hK, h0, hl⟩ | h0 | hl
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, l0, h0, hl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h0⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l0.succ, hl⟩)
    have hc := le_trans (Finset.card_le_card hsub) (Finset.card_union_le ..)
    rw [Finset.card_univ, Fintype.card_fin] at hc
    have hlen : (a.drop w.W₁).length = a.length - w.W₁ := List.length_drop ..
    omega
  · exact hB
lemma fitBdry_deg2_pack_b_uncond_ab {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {a b : List ℕ} (hmem : (a, b) ∈ ctx.F)
    (hX_s : ctx.X.card + 1 ≤ (a.drop w.W₁).length)
    (hs_le : (a.drop w.W₁).length ≤ w.w_star)
    (Z : Finset (Fin ctx.N)) (z : ℕ → ℕ)
    (hH₀_deg : ∀ v : Fin ctx.N, (deleteVertsEdges ctx.H Z).degree v ≤ 1)
    (hhit_le_z : ∀ (l : List ℕ) (G' : SimpleGraph (Fin ctx.N)) (c : (starForestL l).Copy G')
      (J : Finset (Fin l.length)),
      (∀ i ∈ J, ∀ l0 : Fin l[i], ctx.H.Adj (c ⟨i, 0⟩) (c ⟨i, l0.succ⟩)) →
      (∀ i ∈ J, ∃ l0 : Fin (l[i] + 1), c ⟨i, l0⟩ ∈ Z) →
      ∀ h ∈ Finset.Icc 2 ctx.D, (J.filter (fun i => h ≤ l[i])).card ≤ z h) :
    ∃ (Y_in Y_H : ℕ → ℕ),
      (∀ h ∈ Finset.Icc 2 ctx.D, countGe b h = Y_in h + Y_H h) ∧
      (∀ h ∈ Finset.Icc 2 ctx.D, Y_H h ≤ z h) ∧
      (∀ h₁ h₂, 2 ≤ h₁ → h₁ ≤ h₂ → Y_in h₂ ≤ Y_in h₁) ∧
      3 * Y_in 2 + (∑ h ∈ Finset.Icc 3 ctx.D, Y_in h) ≤
        (∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K)) +
          (w.w_star + 1 + (w.w_star + 1 - (a.drop w.W₁).length) + ctx.X.card + w.b_star) := by
  have hD5 := ctx.hD5
  have hKcard := w.hK_card
  have hb_le_D : ∀ y ∈ b, y ≤ ctx.D := (caseII_seq_le_D ctx hmem).2
  set s := (a.drop w.W₁).length
  have hs_pos : 1 ≤ s := by omega
  set r := s - 1 - ctx.X.card
  obtain ⟨U_R, hUR_sub, hUR_card⟩ :=
    Finset.exists_subset_card_eq (s := w.K_star) (n := r) (by omega)
  let S_vc := ctx.X ∪ U_R
  have hSvc_le : S_vc.card ≤ s - 1 := le_trans (Finset.card_union_le ..) (by omega)
  let R := componentCoverEdges ctx.G w.Ks₁ S_vc
  obtain ⟨cB⟩ := fitBdry_red_vc_gives_blue_ab w hmem hs_pos (R := R) (fun _ _ h => h.1) hSvc_le
    (fun _ _ ⟨_, h⟩ => h)
  let Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
  let V_avail : Finset (Fin ctx.N) := Ks₂.biUnion id ∪ (w.K_star \ U_R)
  have hV_avail_card : V_avail.card ≤ (∑ K ∈ Ks₂, K.card) + (w.K_star.card - r) := by
    have h1 := Finset.card_union_le (Ks₂.biUnion id) (w.K_star \ U_R)
    have h2 : (Ks₂.biUnion id).card ≤ ∑ K ∈ Ks₂, K.card := Finset.card_biUnion_le
    have h3 := Finset.card_sdiff_add_card_eq_card hUR_sub
    dsimp only [V_avail]; omega
  let J2 := Finset.univ.filter (fun i : Fin b.length => 2 ≤ b[i])
  let J2_in := J2.filter (fun i => cB ⟨i, 0⟩ ∈ V_avail)
  let J2_H := J2 \ J2_in
  let Y_in : ℕ → ℕ := fun h => (J2_in.filter (fun i => h ≤ b[i])).card
  let Y_H : ℕ → ℕ := fun h => (J2_H.filter (fun i => h ≤ b[i])).card
  have hJ2H_adj : ∀ i ∈ J2_H, ∀ l : Fin b[i], ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := by
    intro i hi l
    have hnotV : cB ⟨i, 0⟩ ∉ V_avail := fun hV =>
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, hV⟩)
    have hBadj : (ctx.G \ R).Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) :=
      cB.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
    have h0notS : cB ⟨i, 0⟩ ∉ S_vc := fun h => hBadj.2 ⟨hBadj.1, Or.inr (Or.inl h)⟩
    have hlnotS : cB ⟨i, l.succ⟩ ∉ S_vc := fun h => hBadj.2 ⟨hBadj.1, Or.inr (Or.inr h)⟩
    refine ⟨(delIntEdgesList_adj_iff ..).mpr ⟨hBadj.1, fun K hKm ⟨h0K, hlK⟩ => ?_⟩,
      fun h => h0notS (Finset.mem_union_left _ h), fun h => hlnotS (Finset.mem_union_left _ h)⟩
    by_cases hKe : K = w.K_star
    · subst hKe
      exact hnotV (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h0K, fun h => h0notS (Finset.mem_union_right _ h)⟩))
    · have hKer := Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hKm⟩
      by_cases h1 : K ∈ w.Ks₁
      · exact hBadj.2 ⟨hBadj.1, Or.inl ⟨K, h1, h0K, hlK⟩⟩
      · exact hnotV (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨K, Finset.mem_sdiff.mpr ⟨hKer, h1⟩, h0K⟩))
  refine ⟨Y_in, Y_H, ?_, ?_, ?_, ?_⟩
  · intro h hh
    have hh2 := (Finset.mem_Icc.mp hh).1
    rw [countGe_eq_card_fin]
    have hdisj : Disjoint (J2_in.filter (fun i => h ≤ b[i])) (J2_H.filter (fun i => h ≤ b[i])) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
    rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, J2, J2_in, J2_H]
    constructor
    · intro hle
      by_cases hV : cB ⟨i, 0⟩ ∈ V_avail
      · exact Or.inl ⟨⟨by omega, hV⟩, hle⟩
      · exact Or.inr ⟨⟨by omega, fun h' => hV h'.2⟩, hle⟩
    · rintro (⟨_, hle⟩ | ⟨_, hle⟩) <;> exact hle
  · intro h hh
    refine hhit_le_z b (ctx.G \ R) cB J2_H hJ2H_adj (fun i hi => ?_) h hh
    by_contra hnoZ; push Not at hnoZ
    have hbi2 : 2 ≤ b[i] := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
    let L : Finset (Fin ctx.N) := (Finset.univ : Finset (Fin b[i])).image (fun l : Fin b[i] => cB ⟨i, l.succ⟩)
    have hL_card : 2 ≤ L.card := by
      have hinj : Function.Injective (fun l : Fin b[i] => cB ⟨i, l.succ⟩) := fun _ _ heq =>
        Fin.succ_injective _ (eq_of_heq (Sigma.mk.inj (cB.injective heq)).2)
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]; omega
    have hL_sub : L ⊆ (deleteVertsEdges ctx.H Z).neighborFinset (cB ⟨i, 0⟩) := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨l, _, rfl⟩
      exact (mem_neighborFinset ..).mpr ⟨hJ2H_adj i hi l, hnoZ 0, hnoZ l.succ⟩
    have hle := Finset.card_le_card hL_sub
    rw [(deleteVertsEdges ctx.H Z).card_neighborFinset_eq_degree] at hle
    have := hH₀_deg (cB ⟨i, 0⟩); omega
  · intro h₁ h₂ _ hle
    exact Finset.card_le_card (fun i hi => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hi).1, le_trans hle (Finset.mem_filter.mp hi).2⟩)
  · have hsum_J2in : 3 * Y_in 2 + ∑ h ∈ Finset.Icc 3 ctx.D, Y_in h = ∑ i ∈ J2_in, (b[i] + 1) := by
      have hswap : ∑ h ∈ Finset.Icc 3 ctx.D, Y_in h = ∑ i ∈ J2_in, (b[i] - 2) := by
        have h1 : ∀ h ∈ Finset.Icc 3 ctx.D, Y_in h = ∑ i ∈ J2_in, if h ≤ b[i] then 1 else 0 := fun _ _ => by
          dsimp only [Y_in]; rw [Finset.sum_boole, Nat.cast_id]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [Finset.sum_boole, Nat.cast_id]
        have hbi_le : b[i] ≤ ctx.D := hb_le_D b[i] (List.getElem_mem i.isLt)
        have hbi_ge : 2 ≤ b[i] := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
        have heq : (Finset.Icc 3 ctx.D).filter (fun h => h ≤ b[i]) = Finset.Icc 3 b[i] := by
          ext h; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        rw [heq, Nat.card_Icc]; omega
      have hY2 : Y_in 2 = J2_in.card := by
        dsimp only [Y_in]; congr 1; ext i; simp only [Finset.mem_filter, and_iff_left_iff_imp]
        exact fun hi => (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
      rw [hY2, hswap]
      have h3 : 3 * J2_in.card = ∑ _ ∈ J2_in, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      rw [h3, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i hi => by
        have := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2; omega)
    rw [hsum_J2in]
    let V_i : Fin b.length → Finset (Fin ctx.N) := fun i =>
      ((Finset.univ : Finset (Fin (b[i] + 1))).image (fun j => cB ⟨i, j⟩)).filter (· ∈ V_avail)
    let L_out : Fin b.length → Finset (Fin ctx.N) := fun i =>
      ((Finset.univ : Finset (Fin b[i])).image (fun l => cB ⟨i, l.succ⟩)).filter (· ∉ V_avail)
    have hper_i : ∀ i ∈ J2_in, b[i] + 1 ≤ (V_i i).card + (L_out i).card := fun i hi => by
      have hc0V : cB ⟨i, 0⟩ ∈ V_avail := (Finset.mem_filter.mp hi).2
      have hinj : Function.Injective (fun j : Fin (b[i] + 1) => cB ⟨i, j⟩) :=
        fun _ _ heq => eq_of_heq (Sigma.mk.inj (cB.injective heq)).2
      let S_all := (Finset.univ : Finset (Fin (b[i] + 1))).image (fun j => cB ⟨i, j⟩)
      have hcard_all : S_all.card = b[i] + 1 := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have hsub : S_all ⊆ V_i i ∪ L_out i := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
        by_cases hxV : cB ⟨i, j⟩ ∈ V_avail
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, hxV⟩)
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, hxV⟩)
          have hj0 : j.val ≠ 0 := fun h0 => by
            have hj_eq0 : j = 0 := Fin.ext h0; rw [hj_eq0] at hxV; exact hxV hc0V
          let l : Fin b[i] := ⟨j.val - 1, by omega⟩
          have hj_eq : j = l.succ := Fin.ext (by dsimp [l]; omega)
          exact Finset.mem_image.mpr ⟨l, Finset.mem_univ _, by rw [hj_eq]⟩
      have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le ..)
      rw [hcard_all] at hle; exact hle
    have hV_disj : (J2_in : Set (Fin b.length)).PairwiseDisjoint V_i := by
      intro i₁ _ i₂ _ hne; change Disjoint (V_i i₁) (V_i i₂); rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hx1).1 with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hx2).1 with ⟨j₂, _, heq⟩
      exact hne (Sigma.mk.inj (cB.injective heq)).1.symm
    have hsum_V : ∑ i ∈ J2_in, (V_i i).card ≤ V_avail.card := by
      rw [← Finset.card_biUnion hV_disj]
      exact Finset.card_le_card (fun x hx => by
        rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩; exact (Finset.mem_filter.mp hxi).2)
    let K_blue := insert w.K_star Ks₂
    have hKstar_not_Ks2 : w.K_star ∉ Ks₂ := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
    have hL_le_deg : ∀ i ∈ J2_in, (L_out i).card ≤ (delIntEdgesList ctx.G ctx.Ks).degree (cB ⟨i, 0⟩) := fun i hi => by
      have hc0V : cB ⟨i, 0⟩ ∈ V_avail := (Finset.mem_filter.mp hi).2
      have h0_K : ∃ K ∈ K_blue, cB ⟨i, 0⟩ ∈ K := by
        rcases Finset.mem_union.mp hc0V with h1 | h2
        · rcases Finset.mem_biUnion.mp h1 with ⟨K, hK2, h0K⟩
          exact ⟨K, Finset.mem_insert_of_mem hK2, h0K⟩
        · exact ⟨w.K_star, Finset.mem_insert_self .., (Finset.mem_sdiff.mp h2).1⟩
      rcases h0_K with ⟨K0, hK0_blue, h0K0⟩
      have hK0_m : K0 ∈ ctx.Ks := by
        rcases Finset.mem_insert.mp hK0_blue with rfl | hK2
        · exact w.hK
        · exact List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hK2).1)
      rw [← (delIntEdgesList ctx.G ctx.Ks).card_neighborFinset_eq_degree]
      refine Finset.card_le_card (fun y hy => ?_)
      rcases Finset.mem_filter.mp hy with ⟨hyim, hnotV⟩
      rcases Finset.mem_image.mp hyim with ⟨l, _, rfl⟩
      have hBadj : (ctx.G \ R).Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) :=
        cB.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
      refine (mem_neighborFinset ..).mpr ((delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr
        ⟨hBadj.1, fun K hKm ⟨h0K, hlK⟩ => ?_⟩)
      have hKe : K = K0 := by
        by_contra hne
        exact Finset.disjoint_left.mp (ctx.hdisj.forall hKm hK0_m hne) h0K h0K0
      subst hKe
      rcases Finset.mem_insert.mp hK0_blue with rfl | hK2
      · have hlnotU : cB ⟨i, l.succ⟩ ∉ U_R := fun h => hBadj.2 ⟨hBadj.1, Or.inr (Or.inr (Finset.mem_union_right _ h))⟩
        exact hnotV (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hlK, hlnotU⟩))
      · exact hnotV (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨K, hK2, hlK⟩))
    have hinj_c : Set.InjOn (fun i : Fin b.length => cB ⟨i, 0⟩) (J2_in : Set (Fin b.length)) :=
      fun _ _ _ _ h => congrArg Sigma.fst (cB.injective h)
    have hsum_L : ∑ i ∈ J2_in, (L_out i).card ≤ (∑ K ∈ Ks₂, bdryDef ctx.G ctx.D K) + w.b_star := by
      calc ∑ i ∈ J2_in, (L_out i).card
          ≤ ∑ i ∈ J2_in, (delIntEdgesList ctx.G ctx.Ks).degree (cB ⟨i, 0⟩) := Finset.sum_le_sum hL_le_deg
        _ = ∑ x ∈ J2_in.image (fun i => cB ⟨i, 0⟩), (delIntEdgesList ctx.G ctx.Ks).degree x :=
            (Finset.sum_image (f := fun x => (delIntEdgesList ctx.G ctx.Ks).degree x) hinj_c).symm
        _ ≤ ∑ x ∈ K_blue.biUnion id, (delIntEdgesList ctx.G ctx.Ks).degree x :=
            Finset.sum_le_sum_of_subset (fun x hx => by
              rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
              rcases Finset.mem_union.mp (Finset.mem_filter.mp hi).2 with h1 | h2
              · rcases Finset.mem_biUnion.mp h1 with ⟨K, hK2, h0K⟩
                exact Finset.mem_biUnion.mpr ⟨K, Finset.mem_insert_of_mem hK2, h0K⟩
              · exact Finset.mem_biUnion.mpr ⟨w.K_star, Finset.mem_insert_self .., (Finset.mem_sdiff.mp h2).1⟩)
        _ = ∑ K ∈ K_blue, ∑ x ∈ K, (delIntEdgesList ctx.G ctx.Ks).degree x := by
            refine Finset.sum_biUnion (fun K₁ hK₁ K₂ hK₂ hne => ?_)
            have hm1 : K₁ ∈ ctx.Ks := by
              rcases Finset.mem_insert.mp hK₁ with rfl | h2
              · exact w.hK
              · exact List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp h2).1)
            have hm2 : K₂ ∈ ctx.Ks := by
              rcases Finset.mem_insert.mp hK₂ with rfl | h2
              · exact w.hK
              · exact List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp h2).1)
            exact ctx.hdisj.forall hm1 hm2 hne
        _ ≤ ∑ K ∈ K_blue, bdryDef ctx.G ctx.D K := Finset.sum_le_sum (fun K hK => by
            have hKm : K ∈ ctx.Ks := by
              rcases Finset.mem_insert.mp hK with rfl | h2
              · exact w.hK
              · exact List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp h2).1)
            exact sum_degree_delIntEdgesList_le_bdryDef hKm (ctx.hcomp K hKm))
        _ = (∑ K ∈ Ks₂, bdryDef ctx.G ctx.D K) + w.b_star := by
            rw [Finset.sum_insert hKstar_not_Ks2, add_comm]; rfl
    have hsum_add : ∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) =
        (∑ K ∈ Ks₂, K.card) + ∑ K ∈ Ks₂, bdryDef ctx.G ctx.D K := Finset.sum_add_distrib
    have htot : ∑ i ∈ J2_in, (b[i] + 1) ≤ (∑ i ∈ J2_in, (V_i i).card) + ∑ i ∈ J2_in, (L_out i).card := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hper_i
    change ∑ i ∈ J2_in, (b[i] + 1) ≤ (∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K)) +
        (w.w_star + 1 + (w.w_star + 1 - s) + ctx.X.card + w.b_star)
    omega
end Erdos561
end Mod122
section Mod123
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private lemma layerW_drop_single_comp_le {N : ℕ} {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d k : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d) (K : Finset (Fin N)) {h : ℕ} (hh : 1 ≤ h)
    (hge : 2 * (K.card / 2) ≤ layerW (shiftFam n m d S k) h) :
    layerW (shiftFam n m d S k) h ≤ (K.card / 2) +
      layerW (shiftFam n m (d + K.card / 2) (finsetAdd S (achievableSet [K] ∅)) k) h := by
  set w := K.card / 2
  by_cases hpos : layerW (shiftFam n m d S k) h = 0
  · omega
  obtain ⟨x, hxS, U, V, hU1, hV1, hUV, hAn, hBm, hEq⟩ :=
    layerW_shiftFam_achieved_UV hn hm hS hh (by omega : 1 ≤ layerW (shiftFam n m d S k) h)
  have hx_le := hS x hxS
  have hS1 : ∀ z ∈ finsetAdd S (achievableSet [K] ∅), z ≤ d + w := by
    intro z hz
    rcases (mem_finsetAdd_iff ..).mp hz with ⟨a, ha, b, hb, rfl⟩
    have ha_le := hS a ha
    have hb_le := achievableSet_le_delta (Ks := [K]) (List.nodup_singleton K) (X := ∅) hb
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Finset.card_empty] at hb_le
    omega
  have h0_ach : 0 ∈ achievableSet [K] (∅ : Finset (Fin N)) :=
    (mem_achievableSet_iff ..).mpr ⟨∅, Finset.empty_subset _, 0, le_rfl, by simp⟩
  have hw_ach : w ∈ achievableSet [K] (∅ : Finset (Fin N)) :=
    (mem_achievableSet_iff ..).mpr ⟨{K}, by simp, 0, le_rfl, by simp [w]⟩
  by_cases hred : x + w < countGe n U
  · have hmem : x + w ∈ finsetAdd S (achievableSet [K] ∅) :=
      (mem_finsetAdd_iff ..).mpr ⟨x, hxS, w, hw_ach, rfl⟩
    have hge1 := layerW_shiftFam_ge_of_UV hn hm hS1 hmem hh hU1 hV1 hUV hred (by omega)
    omega
  · have hblue : d + w - x < countGe m V := by omega
    have hmem : x ∈ finsetAdd S (achievableSet [K] ∅) :=
      (mem_finsetAdd_iff ..).mpr ⟨x, hxS, 0, h0_ach, add_zero x⟩
    have hge1 := layerW_shiftFam_ge_of_UV hn hm hS1 hmem hh hU1 hV1 hUV hAn hblue
    omega
private lemma targetLFam_shiftFam_single_comp_le {N : ℕ} {n m : List ℕ}
    (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (K : Finset (Fin N)) :
    targetLFam (shiftFam n m (d + K.card / 2) (finsetAdd S (achievableSet [K] ∅)) k) ≤
      targetLFam (shiftFam n m d S k) := by
  have hsub : finsetAdd S (achievableSet [K] ∅) ⊆ finsetAdd S (Finset.range (K.card / 2 + 1)) := by
    intro z hz
    rcases (mem_finsetAdd_iff ..).mp hz with ⟨a, ha, b, hb, rfl⟩
    have hb_le := achievableSet_le_delta (Ks := [K]) (List.nodup_singleton K) (X := ∅) hb
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Finset.card_empty] at hb_le
    exact (mem_finsetAdd_iff ..).mpr ⟨a, ha, b, Finset.mem_range.mpr (by omega), rfl⟩
  have hmono : shiftFam n m (d + K.card / 2) (finsetAdd S (achievableSet [K] ∅)) k ⊆
      shiftFam n m (d + K.card / 2) (finsetAdd S (Finset.range (K.card / 2 + 1))) k :=
    shiftFam_mono_S hsub
  have hle_full : targetLFam (shiftFam n m (d + K.card / 2) (finsetAdd S (achievableSet [K] ∅)) k) ≤
      targetLFam (shiftFam n m (d + K.card / 2) (finsetAdd S (Finset.range (K.card / 2 + 1))) k) := by
    set F1 := shiftFam n m (d + K.card / 2) (finsetAdd S (achievableSet [K] ∅)) k
    set F2 := shiftFam n m (d + K.card / 2) (finsetAdd S (Finset.range (K.card / 2 + 1))) k
    have hlen : lenFam F1 ≤ lenFam F2 := Finset.sup_mono hmono
    rw [targetLFam_eq_sum_of_ge (M := lenFam F2 + 1) (by omega),
        targetLFam_eq_sum_of_ge (M := lenFam F2 + 1) le_rfl]
    exact Finset.sum_le_sum (fun r _ => Finset.sup_mono hmono)
  exact le_trans hle_full (targetLFam_shiftFam_full_shift_le hn hm hS (K.card / 2))
lemma sum_range_getD_eq_map_sum {α : Type*} (l : List α) (dflt : α) (f : α → ℕ) :
    ∑ i ∈ Finset.range l.length, f (l.getD i dflt) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, add_comm]
    simp only [List.getD_cons_zero, List.getD_cons_succ, ih]
private lemma greedy_comp_peel_exists {N M L_bound : ℕ}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {k : ℕ}
    (hIH : IH_shift_le k L_bound) (eF : Finset (Fin N) → ℕ) :
    ∀ (t r_top : ℕ) (Ks : List (Finset (Fin N))),
      Ks.length + r_top = t → r_top ≤ M → Ks.Nodup → Ks.Pairwise Disjoint →
      ∀ (H₀ : SimpleGraph (Fin N)) (d₀ : ℕ) (S₀ : Finset ℕ),
        (∀ x ∈ S₀, x ≤ d₀) → ArrowsFam H₀ (shiftFam n m d₀ S₀ k) →
        targetLFam (shiftFam n m d₀ S₀ k) < L_bound →
        (∀ K ∈ Ks, (inducedOn H₀ K).edgeSet.ncard = M * (K.card / 2) + eF K) →
        ∃ (c : ℕ → ℕ), (∑ j ∈ Finset.range Ks.length, c j) ≤ r_top ∧
          ∀ m' ≤ Ks.length,
            (∑ h ∈ Finset.Icc 1 r_top, layerW (shiftFam n m d₀ S₀ k) h) +
              (∑ i ∈ Finset.range m',
                ((M - r_top + ∑ j ∈ Finset.range (i + 1), c j) * ((Ks.getD i ∅).card / 2) +
                  eF (Ks.getD i ∅))) ≤
            (∑ j ∈ Finset.range m', c j * (2 * ((Ks.getD j ∅).card / 2) - 1)) + H₀.edgeSet.ncard := by
  intro t
  induction t with
  | zero =>
    intro r_top Ks ht _ _ _ H₀ d₀ S₀ _ _ _ _
    have hK0 : Ks = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hr0 : r_top = 0 := by omega
    subst hK0 hr0
    exact ⟨fun _ => 0, by simp, fun m' hm' => by
      have hm0 : m' = 0 := by simp at hm'; omega
      subst hm0; simp⟩
  | succ t ih =>
    intro r_top Ks ht hr_le hnd hdisj H₀ d₀ S₀ hS₀ hH₀ hLlt hKedges
    cases Ks with
    | nil =>
      refine ⟨fun _ => 0, by simp, fun m' hm' => ?_⟩
      have hm0 : m' = 0 := by simp at hm'; omega
      subst hm0
      simp only [Finset.range_zero, Finset.sum_empty, add_zero, zero_add]
      exact le_trans (sum_layerW_Icc_le_targetLFam (isValidFam_shiftFam hn hm d₀ S₀ k) r_top)
        (hIH le_rfl hn hm hS₀ hH₀ hLlt)
    | cons K L =>
      by_cases hr0 : r_top = 0
      · subst hr0
        refine ⟨fun _ => 0, by simp, fun m' hm' => ?_⟩
        simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, zero_add,
          Nat.sub_zero, Finset.sum_const_zero, add_zero, zero_mul]
        have hdel := delIntEdgesList_edges_sum H₀ (K :: L) hdisj
        have hsum_le : ∑ i ∈ Finset.range m',
              (M * (((K :: L).getD i ∅).card / 2) + eF ((K :: L).getD i ∅)) ≤
            ((K :: L).map (fun C => (inducedOn H₀ C).edgeSet.ncard)).sum := by
          calc ∑ i ∈ Finset.range m',
                (M * (((K :: L).getD i ∅).card / 2) + eF ((K :: L).getD i ∅))
              ≤ ∑ i ∈ Finset.range (K :: L).length,
                  (M * (((K :: L).getD i ∅).card / 2) + eF ((K :: L).getD i ∅)) :=
                Finset.sum_le_sum_of_subset (Finset.range_mono hm')
            _ = ∑ i ∈ Finset.range (K :: L).length, (inducedOn H₀ ((K :: L).getD i ∅)).edgeSet.ncard := by
                refine Finset.sum_congr rfl (fun i hi => ?_)
                have hilt : i < (K :: L).length := Finset.mem_range.mp hi
                have hget : (K :: L).getD i ∅ = (K :: L)[i]'hilt := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt]; rfl
                rw [hget]; exact (hKedges _ (List.getElem_mem hilt)).symm
            _ = ((K :: L).map (fun C => (inducedOn H₀ C).edgeSet.ncard)).sum :=
                sum_range_getD_eq_map_sum (K :: L) ∅ (fun C => (inducedOn H₀ C).edgeSet.ncard)
        omega
      · set wK := K.card / 2
        by_cases hpeel : 2 * wK ≤ layerW (shiftFam n m d₀ S₀ k) r_top
        · have hndL : L.Nodup := (List.nodup_cons.mp hnd).2
          have hdisjK : ∀ C ∈ L, Disjoint K C := (List.pairwise_cons.mp hdisj).1
          have hdisjL : L.Pairwise Disjoint := (List.pairwise_cons.mp hdisj).2
          set H₁ := delIntEdges H₀ K
          set d₁ := d₀ + wK
          set S₁ := finsetAdd S₀ (achievableSet [K] ∅)
          have hS₁ : ∀ x ∈ S₁, x ≤ d₁ := fun x hx => by
            rcases (mem_finsetAdd_iff ..).mp hx with ⟨a, ha, b, hb, rfl⟩
            have ha_le := hS₀ a ha
            have hb_le := achievableSet_le_delta (Ks := [K]) (List.nodup_singleton K) (X := ∅) hb
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Finset.card_empty] at hb_le
            omega
          have hH₁_arr : ArrowsFam H₁ (shiftFam n m d₁ S₁ k) := by
            have hraw := arrowsFam_shiftFam_of_oddDegD_extract hn hm hS₀ hH₀ [K]
              (List.nodup_singleton K) (List.pairwise_singleton _ _) ∅
            dsimp only at hraw
            have hH1_eq : deleteVertsEdges (delIntEdgesList H₀ [K]) ∅ = H₁ := by
              ext x y; simp [H₁, deleteVertsEdges, delIntEdgesList]
            simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              Finset.card_empty, hH1_eq] using hraw
          have hL₁_lt : targetLFam (shiftFam n m d₁ S₁ k) < L_bound :=
            lt_of_le_of_lt (targetLFam_shiftFam_single_comp_le hn hm hS₀ K) hLlt
          have hKedges₁ : ∀ C ∈ L, (inducedOn H₁ C).edgeSet.ncard = M * (C.card / 2) + eF C := fun C hC => by
            dsimp only [H₁]
            rw [inducedOn_delIntEdges_of_disjoint H₀ (hdisjK C hC)]
            exact hKedges C (List.mem_cons_of_mem _ hC)
          have he_split : H₀.edgeSet.ncard = M * wK + eF K + H₁.edgeSet.ncard := by
            have h1 := delIntEdgesList_edges_sum H₀ [K] (List.pairwise_singleton _ _)
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, delIntEdgesList] at h1
            rw [hKedges K (List.mem_cons_self ..)] at h1; exact h1
          have hdrop : ∑ h ∈ Finset.Icc 1 r_top, layerW (shiftFam n m d₀ S₀ k) h ≤
              r_top * wK + ∑ h ∈ Finset.Icc 1 r_top, layerW (shiftFam n m d₁ S₁ k) h := by
            calc ∑ h ∈ Finset.Icc 1 r_top, layerW (shiftFam n m d₀ S₀ k) h
                ≤ ∑ h ∈ Finset.Icc 1 r_top, (wK + layerW (shiftFam n m d₁ S₁ k) h) := by
                  refine Finset.sum_le_sum (fun h hh => ?_)
                  have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
                  have hhr : h ≤ r_top := (Finset.mem_Icc.mp hh).2
                  have hant := layerW_shiftFam_antitone (k := k) hn hm hS₀ hh1 hhr
                  exact layerW_drop_single_comp_le hn hm hS₀ K hh1 (le_trans hpeel hant)
              _ = r_top * wK + ∑ h ∈ Finset.Icc 1 r_top, layerW (shiftFam n m d₁ S₁ k) h := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
                  have : r_top + 1 - 1 = r_top := by omega
                  rw [this]
          obtain ⟨c', hc'_sum, hc'_pre⟩ := ih r_top L (by simp at ht; omega) hr_le hndL hdisjL
            H₁ d₁ S₁ hS₁ hH₁_arr hL₁_lt hKedges₁
          let c : ℕ → ℕ := fun j => if j = 0 then 0 else c' (j - 1)
          have hc_sum_eq : ∀ a : ℕ, ∑ j ∈ Finset.range (a + 1), c j = ∑ j ∈ Finset.range a, c' j := by
            intro a; induction a with
            | zero => simp [c]
            | succ a iha => rw [Finset.sum_range_succ, iha, Finset.sum_range_succ]; simp [c]
          refine ⟨c, by rw [List.length_cons, hc_sum_eq]; exact hc'_sum, fun m' hm' => ?_⟩
          cases m' with
          | zero =>
            simp only [Finset.range_zero, Finset.sum_empty, add_zero, zero_add]
            exact le_trans (sum_layerW_Icc_le_targetLFam (isValidFam_shiftFam hn hm d₀ S₀ k) r_top)
              (hIH le_rfl hn hm hS₀ hH₀ hLlt)
          | succ m₁ =>
            have hih_m₁ := hc'_pre m₁ (by simp at hm'; omega)
            have hsum_lhs : ∑ i ∈ Finset.range (m₁ + 1),
                  ((M - r_top + ∑ j ∈ Finset.range (i + 1), c j) * (((K :: L).getD i ∅).card / 2) +
                    eF ((K :: L).getD i ∅)) =
                ((M - r_top) * wK + eF K) +
                ∑ i ∈ Finset.range m₁,
                  ((M - r_top + ∑ j ∈ Finset.range (i + 1), c' j) * ((L.getD i ∅).card / 2) +
                    eF (L.getD i ∅)) := by
              rw [Finset.sum_range_succ']
              simp only [List.getD_cons_zero, List.getD_cons_succ, c, wK]
              have h0 : ∑ j ∈ Finset.range 1, (if j = 0 then 0 else c' (j - 1)) = 0 := by simp
              rw [h0, add_zero, add_comm]; congr 1
              refine Finset.sum_congr rfl (fun i _ => ?_); rw [hc_sum_eq (i + 1)]
            have hsum_rhs : ∑ j ∈ Finset.range (m₁ + 1), c j * (2 * (((K :: L).getD j ∅).card / 2) - 1) =
                ∑ j ∈ Finset.range m₁, c' j * (2 * ((L.getD j ∅).card / 2) - 1) := by
              rw [Finset.sum_range_succ']
              simp only [c, ↓reduceIte, zero_mul, add_zero, Nat.add_sub_cancel, List.getD_cons_succ]
              refine Finset.sum_congr rfl (fun j _ => by simp)
            rw [hsum_lhs, hsum_rhs]
            have hMmul : r_top * wK + (M - r_top) * wK = M * wK := by
              rw [← add_mul, Nat.add_sub_of_le hr_le]
            omega
        · obtain ⟨c', hc'_sum, hc'_pre⟩ := ih (r_top - 1) (K :: L) (by omega) (by omega) hnd hdisj
            H₀ d₀ S₀ hS₀ hH₀ hLlt hKedges
          let c : ℕ → ℕ := fun j => if j = 0 then c' 0 + 1 else c' j
          have hc_sum_pos : ∀ a : ℕ, 1 ≤ a →
              ∑ j ∈ Finset.range a, c j = (∑ j ∈ Finset.range a, c' j) + 1 := by
            intro a ha
            cases a with
            | zero => omega
            | succ a' =>
              rw [Finset.sum_range_succ', Finset.sum_range_succ']
              have hrest : ∑ x ∈ Finset.range a', c (x + 1) = ∑ x ∈ Finset.range a', c' (x + 1) :=
                Finset.sum_congr rfl (fun x _ => by simp [c])
              rw [hrest]; simp [c]; omega
          refine ⟨c, by rw [List.length_cons, hc_sum_pos _ (by omega)]; rw [List.length_cons] at hc'_sum; omega,
            fun m' hm' => ?_⟩
          cases m' with
          | zero =>
            simp only [Finset.range_zero, Finset.sum_empty, add_zero, zero_add]
            exact le_trans (sum_layerW_Icc_le_targetLFam (isValidFam_shiftFam hn hm d₀ S₀ k) r_top)
              (hIH le_rfl hn hm hS₀ hH₀ hLlt)
          | succ m₁ =>
            have hih_m₁ := hc'_pre (m₁ + 1) hm'
            have hsplit_W : ∑ h ∈ Finset.Icc 1 r_top, layerW (shiftFam n m d₀ S₀ k) h =
                (∑ h ∈ Finset.Icc 1 (r_top - 1), layerW (shiftFam n m d₀ S₀ k) h) +
                  layerW (shiftFam n m d₀ S₀ k) r_top := by
              have hu : Finset.Icc 1 r_top = insert r_top (Finset.Icc 1 (r_top - 1)) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hu, Finset.sum_insert (by simp; omega), add_comm]
            have hsum_lhs : ∑ i ∈ Finset.range (m₁ + 1),
                  ((M - r_top + ∑ j ∈ Finset.range (i + 1), c j) * (((K :: L).getD i ∅).card / 2) +
                    eF ((K :: L).getD i ∅)) =
                ∑ i ∈ Finset.range (m₁ + 1),
                  ((M - (r_top - 1) + ∑ j ∈ Finset.range (i + 1), c' j) * (((K :: L).getD i ∅).card / 2) +
                    eF ((K :: L).getD i ∅)) := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [hc_sum_pos (i + 1) (by omega)]
              have hcoeff : M - r_top + ((∑ j ∈ Finset.range (i + 1), c' j) + 1) =
                  M - (r_top - 1) + ∑ j ∈ Finset.range (i + 1), c' j := by omega
              rw [hcoeff]
            have hsum_rhs : ∑ j ∈ Finset.range (m₁ + 1), c j * (2 * (((K :: L).getD j ∅).card / 2) - 1) =
                (∑ j ∈ Finset.range (m₁ + 1), c' j * (2 * (((K :: L).getD j ∅).card / 2) - 1)) +
                  (2 * wK - 1) := by
              rw [Finset.sum_range_succ', Finset.sum_range_succ']
              have hrest : ∑ x ∈ Finset.range m₁, c (x + 1) * (2 * (((K :: L).getD (x + 1) ∅).card / 2) - 1) =
                  ∑ x ∈ Finset.range m₁, c' (x + 1) * (2 * (((K :: L).getD (x + 1) ∅).card / 2) - 1) :=
                Finset.sum_congr rfl (fun x _ => by simp [c])
              rw [hrest]; simp only [c, ↓reduceIte, List.getD_cons_zero, wK]; ring
            rw [hsplit_W, hsum_lhs, hsum_rhs]; omega
private lemma sort_comps_by_halfCard {N : ℕ} (Ks : List (Finset (Fin N))) :
    ∃ Ks' : List (Finset (Fin N)),
      Ks'.Perm Ks ∧ Ks'.Pairwise (fun K₁ K₂ => K₁.card / 2 ≤ K₂.card / 2) := by
  let r : Finset (Fin N) → Finset (Fin N) → Bool := fun K₁ K₂ => decide (K₁.card / 2 ≤ K₂.card / 2)
  refine ⟨Ks.mergeSort r, List.mergeSort_perm Ks r, ?_⟩
  have hp := List.pairwise_mergeSort (le := r)
    (fun a b c hab hbc => by simp only [r, decide_eq_true_eq] at hab hbc ⊢; omega)
    (fun a b => by simp only [r, Bool.or_eq_true, decide_eq_true_eq]; omega) Ks
  exact hp.imp (fun h => by simpa [r] using h)
theorem sorted_component_peel {N M r L_bound : ℕ} {H : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hH : ArrowsFam H (shiftFam n m d S k))
    (hIH : IH_shift_le k L_bound) (hL : targetLFam (shiftFam n m d S k) < L_bound)
    (hr : r ≤ M) {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (eF : Finset (Fin N) → ℕ)
    (hedges : ∀ K ∈ Ks, (inducedOn H K).edgeSet.ncard = M * (K.card / 2) + eF K) :
    ∃ (L : List (Finset (Fin N))) (c : ℕ → ℕ), L.Perm Ks ∧
      (∀ i j : ℕ, i ≤ j → j < L.length → (L.getD i ∅).card / 2 ≤ (L.getD j ∅).card / 2) ∧
      (∑ j ∈ range L.length, c j) ≤ r ∧
      ∀ p ≤ L.length,
        (∑ h ∈ Icc 1 r, layerW (shiftFam n m d S k) h) +
          (∑ i ∈ range p, ((M - r + ∑ j ∈ range (i + 1), c j) * ((L.getD i ∅).card / 2) +
            eF (L.getD i ∅))) ≤
          (∑ j ∈ range p, c j * (2 * ((L.getD j ∅).card / 2) - 1)) + H.edgeSet.ncard := by
  obtain ⟨L, perm, sorted⟩ := sort_comps_by_halfCard Ks
  obtain ⟨c, hc, hprefix⟩ := greedy_comp_peel_exists hn hm hIH eF (L.length + r) r L rfl hr
    (perm.nodup_iff.mpr hnd) ((perm.pairwise_iff (fun {_ _} h => Disjoint.symm h)).mpr hdisj)
    H d S hS hH hL (fun K hK => hedges K (perm.mem_iff.mp hK))
  refine ⟨L, c, perm, ?_, hc, hprefix⟩
  intro i j hij hj
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hi := hlt.trans hj
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hj, Option.getD_some] using
      (List.pairwise_iff_getElem.mp sorted i j hi hj hlt)
theorem peel_to_M_base_alpha1 {N M L_bound : ℕ} (hM3 : 3 ≤ M)
    {H₀ : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, H₀.degree v ≤ M)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d₀ k : ℕ}
    {S₀ : Finset ℕ} (hS₀ : ∀ x ∈ S₀, x ≤ d₀)
    (hH₀ : ArrowsFam H₀ (shiftFam n m d₀ S₀ k))
    (hIH : IH_shift_le k L_bound)
    (hLlt : targetLFam (shiftFam n m d₀ S₀ k) < L_bound) :
    (∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d₀ S₀ k) h) + tauAB H₀ 1 (M - 1) ≤
      H₀.edgeSet.ncard + (if M = 3 then 1 else M / 2 + 1) := by
  by_cases htau0 : tauAB H₀ 1 (M - 1) = 0
  · rw [htau0, add_zero]
    exact le_trans (sum_layerW_Icc_le_targetLFam (isValidFam_shiftFam hn hm d₀ S₀ k) M)
      (le_trans (hIH le_rfl hn hm hS₀ hH₀ hLlt) (Nat.le_add_right _ _))
  obtain ⟨Ks, hnd, hdisj, _, hcomp, _, _, _, htau_ub⟩ :=
    exists_vd_small_comps_nu hM3 hdeg (by omega : 1 ≤ tauAB H₀ 1 (M - 1))
  let eF : Finset (Fin N) → ℕ := fun K => (M - bdryDef H₀ M K) / 2
  have hKedges : ∀ K ∈ Ks, (inducedOn H₀ K).edgeSet.ncard = M * (K.card / 2) + eF K := fun K hK => by
    have hKc := hcomp K hK
    have h1 := oddDegDComp_edges hKc
    have hcard := oddDegDComp_card_eq hKc
    have hdiv : (K.card - 1) / 2 = K.card / 2 := by omega
    rw [hdiv] at h1; exact h1
  obtain ⟨Ks', c, hperm, hmono, hc_sum, hc_pre⟩ :=
    sorted_component_peel hn hm hS₀ hH₀ hIH hLlt (le_refl M) hnd hdisj eF hKedges
  have hpre' : ∀ m' ≤ Ks'.length,
      (∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d₀ S₀ k) h) +
        (∑ i ∈ Finset.range m',
          ((∑ j ∈ Finset.range (i + 1), c j) * ((Ks'.getD i ∅).card / 2) + eF (Ks'.getD i ∅))) ≤
      (∑ j ∈ Finset.range m', c j * (2 * ((Ks'.getD j ∅).card / 2) - 1)) + H₀.edgeSet.ncard := by
    intro m' hm'
    have h := hc_pre m' hm'
    simpa only [Nat.sub_self, zero_add] using h
  have habel := greedy_peel_abel_arith (by omega : 2 ≤ M)
    (fun i => (Ks'.getD i ∅).card / 2) (fun i => eF (Ks'.getD i ∅)) c hmono hc_sum hpre'
  have hsum_e : ∑ i ∈ Finset.range Ks'.length, eF (Ks'.getD i ∅) = (Ks.map eF).sum := by
    rw [sum_range_getD_eq_map_sum, (hperm.map eF).sum_eq]
  have htau' : M * tauAB H₀ 1 (M - 1) ≤ 2 * ∑ i ∈ Finset.range Ks'.length, eF (Ks'.getD i ∅) := by
    rw [hsum_e]; exact htau_ub
  exact greedy_peel_alpha1_close hM3 (fun i => eF (Ks'.getD i ∅))
    (fun i _ => by dsimp only [eF]; omega) htau' habel
theorem peel_to_M_base_alpha_ge3 {N M α₀ β₀ L_bound : ℕ}
    (hM5 : 5 ≤ M) (hM7 : M ≤ 7) (hα3 : 3 ≤ α₀) (hβ2 : 2 ≤ β₀) (hsum : α₀ + β₀ = M)
    {H₀ : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, H₀.degree v ≤ M)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d₀ k : ℕ}
    {S₀ : Finset ℕ} (hS₀ : ∀ x ∈ S₀, x ≤ d₀)
    (hH₀ : ArrowsFam H₀ (shiftFam n m d₀ S₀ k))
    (hIH : IH_shift_le k L_bound)
    (hLlt : targetLFam (shiftFam n m d₀ S₀ k) < L_bound) :
    (∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d₀ S₀ k) h) + tauAB H₀ α₀ β₀ ≤
      H₀.edgeSet.ncard + 4 := by
  by_cases hcol : HasABColoring H₀ α₀ β₀
  · rw [tauAB_eq_zero_of_hasABColoring hcol, add_zero]
    exact le_trans (sum_layerW_Icc_le_targetLFam (isValidFam_shiftFam hn hm d₀ S₀ k) M)
      (le_trans (hIH le_rfl hn hm hS₀ hH₀ hLlt) (Nat.le_add_right _ _))
  have hnotEE := not_even_even_of_not_hasABColoring hsum hdeg hcol
  have horient : ∃ α' β' : ℕ, 2 ≤ α' ∧ 2 ≤ β' ∧ α' + β' = M ∧
      tauAB H₀ α' β' = tauAB H₀ α₀ β₀ ∧ ¬ HasABColoring H₀ α' β' ∧
      ((Odd M → Odd α' ∧ Even β') ∧ (Even M → Odd α' ∧ Odd β' ∧ α' ≤ β')) := by
    by_cases hM_odd : Odd M
    · by_cases hα_odd : Odd α₀
      · refine ⟨α₀, β₀, by omega, hβ2, hsum, rfl, hcol, ⟨fun _ => ⟨hα_odd, ?_⟩, fun he => absurd hM_odd (Nat.not_odd_iff_even.mpr he)⟩⟩
        rcases hM_odd with ⟨p, hp⟩; rcases hα_odd with ⟨q, hq⟩; exact ⟨p - q, by omega⟩
      · refine ⟨β₀, α₀, hβ2, by omega, by omega, tauAB_swap H₀ β₀ α₀,
          fun hc => hcol (hasABColoring_swap hc),
          ⟨fun _ => ⟨?_, Nat.not_odd_iff_even.mp hα_odd⟩, fun he => absurd hM_odd (Nat.not_odd_iff_even.mpr he)⟩⟩
        have hαe := Nat.not_odd_iff_even.mp hα_odd
        rcases hM_odd with ⟨p, hp⟩; rcases hαe with ⟨q, hq⟩; exact ⟨p - q, by omega⟩
    · have hM_even : Even M := Nat.not_odd_iff_even.mp hM_odd
      have hα_odd : Odd α₀ := by
        by_contra h; apply hnotEE
        have hαe := Nat.not_odd_iff_even.mp h
        rcases hM_even with ⟨p, hp⟩; rcases hαe with ⟨q, hq⟩
        exact ⟨⟨q, hq⟩, ⟨p - q, by omega⟩⟩
      have hβ_odd : Odd β₀ := by
        rcases hM_even with ⟨p, hp⟩; rcases hα_odd with ⟨q, hq⟩
        exact ⟨p - q - 1, by omega⟩
      by_cases hle : α₀ ≤ β₀
      · exact ⟨α₀, β₀, by omega, hβ2, hsum, rfl, hcol, ⟨fun ho => absurd ho hM_odd, fun _ => ⟨hα_odd, hβ_odd, hle⟩⟩⟩
      · exact ⟨β₀, α₀, hβ2, by omega, by omega, tauAB_swap H₀ β₀ α₀,
          fun hc => hcol (hasABColoring_swap hc),
          ⟨fun ho => absurd ho hM_odd, fun _ => ⟨hβ_odd, hα_odd, by omega⟩⟩⟩
  obtain ⟨α', β', hα'2, hβ'2, hsum', htau_eq, hnoCol', hpar⟩ := horient
  rw [← htau_eq]
  obtain ⟨Ks, hnd, hdisj, _, hcomp, hrem_col, _, _, _, _, _, _, _⟩ :=
    iterated_lovasz_extraction H₀ M α' β' (by omega) (by omega) (by omega) hsum' hdeg hnoCol' hpar
  have hα'3 : 3 ≤ α' := by
    by_cases hM_odd : Odd M
    · have := (hpar.1 hM_odd).1; rcases this with ⟨q, hq⟩; omega
    · have := (hpar.2 (Nat.not_odd_iff_even.mp hM_odd)).1; rcases this with ⟨q, hq⟩; omega
  have htau_ub1 := tauAB_le_sum_max_one_bdry Ks hdisj hcomp hrem_col
  have hbdry_le1 : ∀ K ∈ Ks, bdryDef H₀ M K ≤ 1 := fun K hK => by
    have hKc := hcomp K hK
    have h3b : 3 * bdryDef H₀ M K < M := lt_of_le_of_lt (Nat.mul_le_mul_right _ hα'3) hKc.hab_lt
    have hparb := hKc.hb_par
    omega
  have htau_le_len : tauAB H₀ α' β' ≤ Ks.length := by
    refine le_trans htau_ub1 ?_
    have haux : ∀ L : List (Finset (Fin N)), (∀ K ∈ L, bdryDef H₀ M K ≤ 1) →
        (L.map (fun K => max 1 (bdryDef H₀ M K))).sum ≤ L.length := by
      intro L; induction L with
      | nil => intro _; simp
      | cons K t iht =>
        intro hL; simp only [List.map_cons, List.sum_cons, List.length_cons]
        have h1 := hL K (List.mem_cons_self ..)
        have h2 := iht (fun C hC => hL C (List.mem_cons_of_mem _ hC))
        omega
    exact haux Ks hbdry_le1
  let eF : Finset (Fin N) → ℕ := fun K => (M - bdryDef H₀ M K) / 2
  have hKedges : ∀ K ∈ Ks, (inducedOn H₀ K).edgeSet.ncard = M * (K.card / 2) + eF K := fun K hK => by
    have hKc := hcomp K hK
    have h1 := lovaszComp_edges hKc
    have hcard := lovaszComp_card_eq hKc
    have hdiv : (K.card - 1) / 2 = K.card / 2 := by omega
    rw [hdiv] at h1; exact h1
  obtain ⟨Ks', c, hperm, hmono, hc_sum, hc_pre⟩ :=
    sorted_component_peel hn hm hS₀ hH₀ hIH hLlt (le_refl M) hnd hdisj eF hKedges
  have hpre' : ∀ m' ≤ Ks'.length,
      (∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d₀ S₀ k) h) +
        (∑ i ∈ Finset.range m',
          ((∑ j ∈ Finset.range (i + 1), c j) * ((Ks'.getD i ∅).card / 2) + eF (Ks'.getD i ∅))) ≤
      (∑ j ∈ Finset.range m', c j * (2 * ((Ks'.getD j ∅).card / 2) - 1)) + H₀.edgeSet.ncard := by
    intro m' hm'
    have h := hc_pre m' hm'
    simpa only [Nat.sub_self, zero_add] using h
  have habel := greedy_peel_abel_arith (by omega : 2 ≤ M)
    (fun i => (Ks'.getD i ∅).card / 2) (fun i => eF (Ks'.getD i ∅)) c hmono hc_sum hpre'
  have he_pos : ∀ i < Ks'.length, 1 ≤ eF (Ks'.getD i ∅) := fun i hi => by
    have hget : Ks'.getD i ∅ = Ks'[i]'hi := by simp [List.getD_eq_getElem?_getD, hi]
    rw [hget]
    have hmem : Ks'[i]'hi ∈ Ks := hperm.mem_iff.mp (List.getElem_mem hi)
    have h1 := hbdry_le1 _ hmem
    dsimp only [eF]; omega
  rw [← hperm.length_eq] at htau_le_len
  exact greedy_peel_alpha_ge3_close hM5 hM7 (fun i => eF (Ks'.getD i ∅)) he_pos htau_le_len habel
private theorem degree_peel_lift_topTau_zero {N D M α₀ β₀ slack L_bound : ℕ}
    {H : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d' k : ℕ}
    {S' : Finset ℕ} (hS' : ∀ x ∈ S', x ≤ d')
    (hH : ArrowsFam H (shiftFam n m d' S' k))
    (αf βf : ℕ → ℕ)
    (hzo : ∀ h ∈ Finset.Icc (M + 2) D,
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h))))
    (hLlt : targetLFam (shiftFam n m d' S' k) < L_bound)
    (hbase : ∀ (G : SimpleGraph (Fin N)) (d₀ : ℕ) (S₀ : Finset ℕ),
      (∀ v : Fin N, G.degree v ≤ M) → (∀ x ∈ S₀, x ≤ d₀) →
      ArrowsFam G (shiftFam n m d₀ S₀ k) → targetLFam (shiftFam n m d₀ S₀ k) < L_bound →
      (∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d₀ S₀ k) h) + tauAB G α₀ β₀ ≤
        G.edgeSet.ncard + slack) :
    (∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d' S' k) h) + tauAB H α₀ β₀ +
      (∑ h ∈ Finset.Icc (M + 2) D, tauAB H (αf h) (βf h)) ≤ H.edgeSet.ncard + slack := by
  have bound := degree_peel_with_tail (M := M) (q := M + 1) (D := D) (s := D + 1) hn hm
    (Icc 1 M) (fun _ hh => (mem_Icc.mp hh).1) [(α₀, β₀)] (by simp [Nat.card_Icc])
    (Nat.le_succ M) le_rfl (by omega) αf βf (by simpa only [Nat.add_sub_cancel] using hzo) (by simp) (by simpa using hbase) hS' hH hLlt
  simpa using bound
theorem degree_peel_sum_topTau_zero_alpha1 {N D M α₀ β₀ L_bound : ℕ}
    (hM3 : 3 ≤ M) (hsum0 : α₀ + β₀ = M) (hone : α₀ = 1 ∨ β₀ = 1)
    {H : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d' k : ℕ}
    {S' : Finset ℕ} (hS' : ∀ x ∈ S', x ≤ d')
    (hH : ArrowsFam H (shiftFam n m d' S' k))
    (hIH : IH_shift_le k L_bound)
    (hLlt : targetLFam (shiftFam n m d' S' k) < L_bound)
    (αf βf : ℕ → ℕ)
    (hzo : ∀ h ∈ Finset.Icc (M + 2) D,
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h)))) :
    (∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d' S' k) h) + tauAB H α₀ β₀ +
      (∑ h ∈ Finset.Icc (M + 2) D, tauAB H (αf h) (βf h)) ≤
      H.edgeSet.ncard + (if M = 3 then 1 else M / 2 + 1) := by
  refine degree_peel_lift_topTau_zero hn hm hS' hH αf βf hzo hLlt
    (fun G d₀ S₀ hdeg hS₀ hG hL => ?_)
  rcases hone with rfl | rfl
  · have hβ : β₀ = M - 1 := by omega
    rw [hβ]; exact peel_to_M_base_alpha1 hM3 hdeg hn hm hS₀ hG hIH hL
  · have hα : α₀ = M - 1 := by omega
    rw [hα, tauAB_swap]; exact peel_to_M_base_alpha1 hM3 hdeg hn hm hS₀ hG hIH hL
theorem degree_peel_sum_topTau_zero_alpha_ge3 {N D M α₀ β₀ L_bound : ℕ}
    (hM5 : 5 ≤ M) (hM7 : M ≤ 7) (hα2 : 2 ≤ α₀) (hβ2 : 2 ≤ β₀) (hsum0 : α₀ + β₀ = M)
    {H : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d' k : ℕ}
    {S' : Finset ℕ} (hS' : ∀ x ∈ S', x ≤ d')
    (hH : ArrowsFam H (shiftFam n m d' S' k))
    (hIH : IH_shift_le k L_bound)
    (hLlt : targetLFam (shiftFam n m d' S' k) < L_bound)
    (αf βf : ℕ → ℕ)
    (hzo : ∀ h ∈ Finset.Icc (M + 2) D,
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h)))) :
    (∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d' S' k) h) + tauAB H α₀ β₀ +
      (∑ h ∈ Finset.Icc (M + 2) D, tauAB H (αf h) (βf h)) ≤ H.edgeSet.ncard + 4 := by
  refine degree_peel_lift_topTau_zero hn hm hS' hH αf βf hzo hLlt
    (fun G d₀ S₀ hdeg hS₀ hG hL => ?_)
  by_cases hα3 : 3 ≤ α₀
  · exact peel_to_M_base_alpha_ge3 hM5 hM7 hα3 hβ2 hsum0 hdeg hn hm hS₀ hG hIH hL
  · rw [tauAB_swap]
    exact peel_to_M_base_alpha_ge3 hM5 hM7 (by omega) hα2 (by omega) hdeg hn hm hS₀ hG hIH hL
private theorem degree_peel_lift_topTau_skip {N D M s α₀ β₀ slack L_bound : ℕ}
    (hs : M + 2 ≤ s)
    {H : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d' k : ℕ}
    {S' : Finset ℕ} (hS' : ∀ x ∈ S', x ≤ d')
    (hH : ArrowsFam H (shiftFam n m d' S' k))
    (αf βf : ℕ → ℕ)
    (hzo : ∀ h ∈ Finset.Icc (M + 2) (s - 1),
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h))))
    (hhi : ∀ h ∈ Finset.Icc (s + 1) D, αf h + βf h = h - 1)
    (hLlt : targetLFam (shiftFam n m d' S' k) < L_bound)
    (hbase : ∀ (G : SimpleGraph (Fin N)) (d₀ : ℕ) (S₀ : Finset ℕ),
      (∀ v : Fin N, G.degree v ≤ M) → (∀ x ∈ S₀, x ≤ d₀) →
      ArrowsFam G (shiftFam n m d₀ S₀ k) → targetLFam (shiftFam n m d₀ S₀ k) < L_bound →
      (∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d₀ S₀ k) h) + tauAB G α₀ β₀ ≤
        G.edgeSet.ncard + slack) :
    (∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d' S' k) h) + tauAB H α₀ β₀ +
      (∑ h ∈ Finset.Icc (M + 2) (s - 1), tauAB H (αf h) (βf h)) +
      (∑ h ∈ Finset.Icc (s + 1) D, tauAB H (αf h) (βf h)) ≤ H.edgeSet.ncard + slack := by
  have bound := degree_peel_with_tail (M := M) (q := M + 1) (s := s) hn hm
    (Icc 1 M) (fun _ hh => (mem_Icc.mp hh).1) [(α₀, β₀)] (by simp [Nat.card_Icc])
    (Nat.le_succ M) le_rfl (fun _ => hs) αf βf hzo hhi (by simpa using hbase) hS' hH hLlt
  simpa using bound
theorem degree_peel_sum_topTau_skip_alpha1 {N D M s α₀ β₀ L_bound : ℕ}
    (hM3 : 3 ≤ M) (hs : M + 2 ≤ s) (hsum0 : α₀ + β₀ = M) (hone : α₀ = 1 ∨ β₀ = 1)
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
      H.edgeSet.ncard + (if M = 3 then 1 else M / 2 + 1) := by
  refine degree_peel_lift_topTau_skip hs hn hm hS' hH αf βf hzo hhi hLlt
    (fun G d₀ S₀ hdeg hS₀ hG hL => ?_)
  rcases hone with rfl | rfl
  · have hβ : β₀ = M - 1 := by omega
    rw [hβ]; exact peel_to_M_base_alpha1 hM3 hdeg hn hm hS₀ hG hIH hL
  · have hα : α₀ = M - 1 := by omega
    rw [hα, tauAB_swap]; exact peel_to_M_base_alpha1 hM3 hdeg hn hm hS₀ hG hIH hL
theorem degree_peel_sum_topTau_skip_alpha_ge3 {N D M s α₀ β₀ L_bound : ℕ}
    (hM5 : 5 ≤ M) (hM7 : M ≤ 7) (hs : M + 2 ≤ s) (hα2 : 2 ≤ α₀) (hβ2 : 2 ≤ β₀) (hsum0 : α₀ + β₀ = M)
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
      (∑ h ∈ Finset.Icc (s + 1) D, tauAB H (αf h) (βf h)) ≤ H.edgeSet.ncard + 4 := by
  refine degree_peel_lift_topTau_skip hs hn hm hS' hH αf βf hzo hhi hLlt
    (fun G d₀ S₀ hdeg hS₀ hG hL => ?_)
  by_cases hα3 : 3 ≤ α₀
  · exact peel_to_M_base_alpha_ge3 hM5 hM7 hα3 hβ2 hsum0 hdeg hn hm hS₀ hG hIH hL
  · rw [tauAB_swap]
    exact peel_to_M_base_alpha_ge3 hM5 hM7 (by omega) hα2 (by omega) hdeg hn hm hS₀ hG hIH hL
end Erdos561
end Mod123
section Mod124
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
noncomputable section
private lemma exists_tutte_berge_fintype_ab {W : Type*} [Fintype W] [DecidableEq W]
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
  have hM_le : M ≤ H := fun u v h => by simpa [H'] using hM'le h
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
    rw [← M.coe_edgeFinset, Set.ncard_coe_finset, ← M'.coe_edgeFinset, Set.ncard_coe_finset]
    refine Finset.card_bij (fun s _ => s.map e) ?_ ?_ ?_
    · intro s hs; induction s using Sym2.ind with | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet] at hs; rw [mem_edgeFinset, Sym2.map_mk, mem_edgeSet]; exact hs
    · intro _ _ _ _ hEq; exact (Sym2.map.injective e.injective) hEq
    · intro s' hs'; induction s' using Sym2.ind with | _ a b =>
      rw [mem_edgeFinset, mem_edgeSet] at hs'
      exact ⟨s(e.symm a, e.symm b), by rw [mem_edgeFinset, mem_edgeSet]; simpa [M] using hs', by simp⟩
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
    have hcard_c : ∀ c : Γ.ConnectedComponent, (c.map iso.toHom).supp.ncard = c.supp.ncard := fun c => by
      have hsup : (c.map iso.toHom).supp = iso '' c.supp := by
        ext y; constructor
        · intro hy
          refine ⟨iso.symm y, ?_, iso.apply_symm_apply y⟩
          have h1 : Γ'.connectedComponentMk y = c.map iso.toHom := (ConnectedComponent.mem_supp_iff _ _).mp hy
          have h2 : Γ.connectedComponentMk (iso.symm y) = c := by
            have := congrArg (ConnectedComponent.map iso.symm.toHom) h1
            induction c using ConnectedComponent.ind with | h x =>
            simp only [ConnectedComponent.map_mk] at this
            have hinv : iso.symm.toHom (iso.toHom x) = x := iso.symm_apply_apply x
            rw [hinv] at this; exact this
          exact (ConnectedComponent.mem_supp_iff _ _).mpr h2
        · rintro ⟨x, hx, rfl⟩
          rw [ConnectedComponent.mem_supp_iff] at hx ⊢
          rw [← hx, ConnectedComponent.map_mk]; rfl
      rw [hsup, Set.ncard_image_of_injective _ iso.injective]
    have himg : Γ'.oddComponents = ConnectedComponent.map iso.toHom '' Γ.oddComponents := by
      ext c'; constructor
      · intro hc'
        refine ⟨c'.map iso.symm.toHom, ?_, ?_⟩
        · have h1 := hcard_c (c'.map iso.symm.toHom)
          have h2 : (c'.map iso.symm.toHom).map iso.toHom = c' := by
            induction c' using ConnectedComponent.ind with | h y =>
            simp [ConnectedComponent.map_mk]
          rw [h2] at h1; change Odd _; rw [← h1]; exact hc'
        · induction c' using ConnectedComponent.ind with | h y =>
          simp [ConnectedComponent.map_mk]
      · rintro ⟨c, hc, rfl⟩; change Odd _; rw [hcard_c c]; exact hc
    rw [himg, Set.ncard_image_of_injective]
    intro c₁ c₂ hEq
    have := congrArg (ConnectedComponent.map iso.symm.toHom) hEq
    induction c₁ using ConnectedComponent.ind with | h x₁ =>
    induction c₂ using ConnectedComponent.ind with | h x₂ =>
    simpa [ConnectedComponent.map_mk] using this
  exact ⟨A, M, hM_le, hM_deg, by omega⟩
lemma tauAB_le_gadget_deficiency {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α β : ℕ) (hdeg : ∀ v : Fin N, G.degree v ≤ α + β) :
    ∃ A : Finset (GadgetVert G α β),
      (tauAB G α β : ℤ) ≤ (oddCompCount (gadgetGraph G α β) A : ℤ) - (A.card : ℤ) := by
  let Γ := gadgetGraph G α β
  obtain ⟨A, M, hMle, hMdeg, hTB⟩ := exists_tutte_berge_fintype_ab Γ
  let Z : Finset (Fin N) :=
    Finset.univ.filter (fun v => ∃ x : GadgetVert G α β, belongsTo v x ∧ M.degree x = 0)
  let Unm : Finset (GadgetVert G α β) := Finset.univ.filter (fun x => M.degree x = 0)
  have hZ_le_Unm : Z.card ≤ Unm.card := by
    have hfun : ∀ v : Fin N, v ∈ Z → ∃ x ∈ Unm, belongsTo v x := fun v hv => by
      obtain ⟨x, hbx, hdeg0⟩ := (Finset.mem_filter.mp hv).2
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg0⟩, hbx⟩
    choose f hf using hfun
    have hinj : Function.Injective (fun v : {v // v ∈ Z} => f v.1 v.2) := by
      intro v₁ v₂ heq
      dsimp only at heq
      have h1 := (hf v₁.1 v₁.2).2
      have h2 : belongsTo v₂.1 (f v₁.1 v₁.2) := heq.symm ▸ (hf v₂.1 v₂.2).2
      cases hx : f v₁.1 v₁.2 with
      | half u w _ => simp [belongsTo, hx] at h1 h2; exact Subtype.ext (h1.symm.trans h2)
      | must u _ => simp [belongsTo, hx] at h1 h2; exact Subtype.ext (h1.symm.trans h2)
      | flex u _ => simp [belongsTo, hx] at h1 h2; exact Subtype.ext (h1.symm.trans h2)
      | parity _ => simp [belongsTo, hx] at h1
    have hcard_le : (Finset.univ : Finset {v // v ∈ Z}).card ≤ Unm.card := by
      calc (Finset.univ : Finset {v // v ∈ Z}).card
          = ((Finset.univ : Finset {v // v ∈ Z}).image (fun v => f v.1 v.2)).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ Unm.card := Finset.card_le_card (fun x hx => by
            rcases Finset.mem_image.mp hx with ⟨v, _, rfl⟩
            exact (hf v.1 v.2).1)
    simpa [Fintype.card_coe] using hcard_le
  have hUnm_eq : Unm.card + 2 * M.edgeSet.ncard = Fintype.card (GadgetVert G α β) := by
    have hhand := M.sum_degrees_eq_twice_card_edges
    have hedge : M.edgeSet.ncard = M.edgeFinset.card := by
      rw [← M.coe_edgeFinset, Set.ncard_coe_finset]
    have hsum_deg : ∑ x : GadgetVert G α β, M.degree x = (Finset.univ \ Unm).card := by
      have hsplit : ∑ x : GadgetVert G α β, M.degree x =
          (∑ x ∈ Unm, M.degree x) + ∑ x ∈ Finset.univ \ Unm, M.degree x := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
      rw [hsplit]
      have h0 : ∑ x ∈ Unm, M.degree x = 0 :=
        Finset.sum_eq_zero (fun x hx => (Finset.mem_filter.mp hx).2)
      have h1 : ∑ x ∈ Finset.univ \ Unm, M.degree x = (Finset.univ \ Unm).card := by
        calc ∑ x ∈ Finset.univ \ Unm, M.degree x
            = ∑ _x ∈ Finset.univ \ Unm, 1 := Finset.sum_congr rfl (fun x hx => by
                have hne0 : M.degree x ≠ 0 := by
                  intro h0'; exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0'⟩)
                have hle1 := hMdeg x; omega)
          _ = (Finset.univ \ Unm).card := by simp
      omega
    have hcard_sdiff : Unm.card + (Finset.univ \ Unm).card = Fintype.card (GadgetVert G α β) := by
      rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Unm), Finset.card_univ]
    omega
  let G' := deleteVertsEdges G Z
  let R : SimpleGraph (Fin N) :=
    { Adj := fun u v => G'.Adj u v ∧ ∃ h : G.Adj u v, ¬ M.Adj (.half u v h) (.half v u h.symm)
      symm := ⟨fun _ _ ⟨hG', h, hnot⟩ => ⟨hG'.symm, h.symm, fun h' => hnot h'.symm⟩⟩
      loopless := ⟨fun u ⟨hG', _⟩ => G'.loopless.irrefl u hG'⟩ }
  have hRle : R ≤ G' := fun _ _ h => h.1
  have hRdeg : ∀ v : Fin N, R.degree v ≤ α := by
    intro v
    by_cases hvZ : v ∈ Z
    · have h0 : R.degree v = 0 := by
        rw [← R.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw; rw [mem_neighborFinset] at hw; exact hw.1.2.1 hvZ
      omega
    · have hM_pos : ∀ x : GadgetVert G α β, belongsTo v x → M.degree x = 1 := fun x hbx => by
        have hne0 : M.degree x ≠ 0 := fun h0 => hvZ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hbx, h0⟩)
        have hle1 := hMdeg x; omega
      have hpartner : ∀ w : {w // w ∈ R.neighborFinset v},
          ∃ y ∈ coreFinset G α β v,
            M.Adj (.half v w.1 ((mem_neighborFinset R v w.1).mp w.2).2.choose) y := by
        rintro ⟨w, hw⟩
        have hRw := (mem_neighborFinset R v w).mp hw
        have hGvw : G.Adj v w := hRw.2.choose
        have hnotM : ¬ M.Adj (.half v w hGvw) (.half w v hGvw.symm) := hRw.2.choose_spec
        have hdeg1 := hM_pos (.half v w hGvw) rfl
        rw [← M.card_neighborFinset_eq_degree] at hdeg1
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (M.neighborFinset (.half v w hGvw)).card)
        have hMy : M.Adj (.half v w hGvw) y := (mem_neighborFinset M _ _).mp hy
        have hΓy : Γ.Adj (.half v w hGvw) y := hMle hMy
        cases y with
        | half u' w' h' =>
          simp only [Γ, gadgetGraph, gadgetAdj] at hΓy
          rcases hΓy with ⟨rfl, rfl⟩
          exact absurd hMy hnotM
        | must u' i =>
          simp only [Γ, gadgetGraph, gadgetAdj] at hΓy; subst hΓy
          exact ⟨.must v i, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩), hMy⟩
        | flex u' i =>
          simp only [Γ, gadgetGraph, gadgetAdj] at hΓy; subst hΓy
          exact ⟨.flex v i, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩), hMy⟩
        | parity _ => simp only [Γ, gadgetGraph, gadgetAdj] at hΓy
      choose g hg using hpartner
      have hinj : Function.Injective g := by
        intro w₁ w₂ heq
        have h1 := (hg w₁).2
        have h2 := (hg w₂).2
        rw [← heq] at h2
        have hdeg_g := hMdeg (g w₁)
        rw [← M.card_neighborFinset_eq_degree] at hdeg_g
        have hm1 : .half v w₁.1 ((mem_neighborFinset R v w₁.1).mp w₁.2).2.choose ∈ M.neighborFinset (g w₁) :=
          (mem_neighborFinset M _ _).mpr h1.symm
        have hm2 : .half v w₂.1 ((mem_neighborFinset R v w₂.1).mp w₂.2).2.choose ∈ M.neighborFinset (g w₁) :=
          (mem_neighborFinset M _ _).mpr h2.symm
        have heq_h := Finset.card_le_one.mp hdeg_g _ hm1 _ hm2
        injection heq_h with _ hw_eq; exact Subtype.ext hw_eq
      have hcard := calc (R.neighborFinset v).card
          = (Finset.univ : Finset {w // w ∈ R.neighborFinset v}).card := by simp
        _ = ((Finset.univ : Finset {w // w ∈ R.neighborFinset v}).image g).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (coreFinset G α β v).card := Finset.card_le_card (fun y hy => by
            rcases Finset.mem_image.mp hy with ⟨w, _, rfl⟩; exact (hg w).1)
        _ = α := card_coreFinset G α β hdeg v
      rwa [R.card_neighborFinset_eq_degree] at hcard
  have hBdeg : ∀ v : Fin N, (G' \ R).degree v ≤ β := by
    intro v
    by_cases hvZ : v ∈ Z
    · have h0 : (G' \ R).degree v = 0 := by
        rw [← (G' \ R).card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw; rw [mem_neighborFinset] at hw; exact hw.1.2.1 hvZ
      omega
    · have hM_pos : ∀ x : GadgetVert G α β, belongsTo v x → M.degree x = 1 := fun x hbx => by
        have hne0 : M.degree x ≠ 0 := fun h0 => hvZ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hbx, h0⟩)
        have hle1 := hMdeg x; omega
      have hmust_partner : ∀ i : Fin (G.degree v - β),
          ∃ w : Fin N, ∃ h : G.Adj v w, w ∉ (G' \ R).neighborFinset v ∧
            M.Adj (.must v i) (.half v w h) := by
        intro i
        have hdeg1 := hM_pos (.must v i) rfl
        rw [← M.card_neighborFinset_eq_degree] at hdeg1
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (M.neighborFinset (.must v i)).card)
        have hMy : M.Adj (.must v i) y := (mem_neighborFinset M _ _).mp hy
        have hΓy : Γ.Adj (.must v i) y := hMle hMy
        cases y with
        | half u' w h' =>
          simp only [Γ, gadgetGraph, gadgetAdj] at hΓy
          have hu' : v = u' := hΓy.symm
          subst u'
          refine ⟨w, h', fun hwB => ?_, hMy⟩
          rw [mem_neighborFinset] at hwB
          have hnotR : ¬ R.Adj v w := hwB.2
          have hMhalf : M.Adj (.half v w h') (.half w v h'.symm) := by
            by_contra hnotM; exact hnotR ⟨hwB.1, h', hnotM⟩
          have hdeg_h := hMdeg (.half v w h')
          rw [← M.card_neighborFinset_eq_degree] at hdeg_h
          have hm1 : .must v i ∈ M.neighborFinset (.half v w h') := (mem_neighborFinset M _ _).mpr hMy.symm
          have hm2 : .half w v h'.symm ∈ M.neighborFinset (.half v w h') := (mem_neighborFinset M _ _).mpr hMhalf
          have heq := Finset.card_le_one.mp hdeg_h _ hm1 _ hm2
          cases heq
        | must _ _ => simp only [Γ, gadgetGraph, gadgetAdj] at hΓy
        | flex _ _ => simp only [Γ, gadgetGraph, gadgetAdj] at hΓy
        | parity _ => simp only [Γ, gadgetGraph, gadgetAdj] at hΓy
      choose g hg_adj hg_notB hg_M using hmust_partner
      have hinj : Function.Injective g := by
        intro i₁ i₂ heq
        have h1 := hg_M i₁
        have h2 := hg_M i₂
        have hdeg_h := hMdeg (.half v (g i₁) (hg_adj i₁))
        rw [← M.card_neighborFinset_eq_degree] at hdeg_h
        have hm1 : .must v i₁ ∈ M.neighborFinset (.half v (g i₁) (hg_adj i₁)) :=
          (mem_neighborFinset M _ _).mpr h1.symm
        have hhalf_eq : (GadgetVert.half v (g i₁) (hg_adj i₁) : GadgetVert G α β) =
            GadgetVert.half v (g i₂) (hg_adj i₂) := by
          congr 1
        have hm2 : .must v i₂ ∈ M.neighborFinset (.half v (g i₁) (hg_adj i₁)) := by
          rw [mem_neighborFinset, hhalf_eq]; exact h2.symm
        have heq_m := Finset.card_le_one.mp hdeg_h _ hm1 _ hm2
        injection heq_m
      have hdisj : Disjoint ((G' \ R).neighborFinset v) (Finset.univ.image g) := by
        rw [Finset.disjoint_left]; intro w hwB hwg
        rcases Finset.mem_image.mp hwg with ⟨i, _, rfl⟩
        exact hg_notB i hwB
      have hsub : (G' \ R).neighborFinset v ∪ Finset.univ.image g ⊆ G.neighborFinset v := by
        intro w hw; rcases Finset.mem_union.mp hw with hwB | hwg
        · rw [mem_neighborFinset] at hwB ⊢; exact hwB.1.1
        · rcases Finset.mem_image.mp hwg with ⟨i, _, rfl⟩
          exact (mem_neighborFinset G v (g i)).mpr (hg_adj i)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj,
        Finset.card_univ, Fintype.card_fin, (G' \ R).card_neighborFinset_eq_degree,
        G.card_neighborFinset_eq_degree] at hcard
      omega
  have htau_le : tauAB G α β ≤ Z.card :=
    tauAB_le_of_coloring (U := Z) ⟨R, hRle, fun v => by convert hRdeg v, fun v => by convert hBdeg v⟩
  refine ⟨A, ?_⟩
  have hnat : tauAB G α β + A.card ≤ oddCompCount Γ A := by omega
  have hint : (tauAB G α β : ℤ) + (A.card : ℤ) ≤ (oddCompCount Γ A : ℤ) := by exact_mod_cast hnat
  linarith only [hint]
end
end Erdos561
end Mod124
