import Mathlib.Order.Lattice.Nat
import Conjectures.Erdos.P561.M14
import Conjectures.Erdos.P561.M48
/- Adapted from github.com/rleshner/erdos-561 (1abd4cd12c3782d22916dbf41f4dfaf26c8f4cbc), MIT License, Copyright (c) 2026 Robert Leshner. -/
section Mod305
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma star_pack_avoid_Y_bound_l3 {N D v : ℕ} (hv : 2 ≤ v) {G R : SimpleGraph (Fin N)}
    {Ks : List (Finset (Fin N))} (hdisj : Ks.Pairwise Disjoint) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X U_v Y : Finset (Fin N)}
    (hdeg_v : ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U_v).degree w ≤ v - 1)
    (hR_cov : ∀ x y, R.Adj x y → (∃ K ∈ Ks.toFinset, x ∈ K ∧ y ∈ K) ∨ x ∈ Y ∨ y ∈ Y ∨
        (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U_v).Adj x y)
    {b : List ℕ} (c : (starForestL b).Copy R) :
    countGe b v ≤ Y.card + (∑ K ∈ Ks.toFinset, (K.card + bdryDef G D K)) / (v + 1) := by
  let I_v := Finset.univ.filter (fun i : Fin b.length => v ≤ b[i])
  let I_Y := I_v.filter (fun i : Fin b.length => ∃ j : Fin (b[i] + 1), c ⟨i, j⟩ ∈ Y)
  let I_in := I_v \ I_Y
  have hIY : I_Y.card ≤ Y.card := by
    choose fj hfj using (fun i : {i // i ∈ I_Y} => (Finset.mem_filter.mp i.2).2)
    have hginj : Function.Injective (fun i : {i // i ∈ I_Y} => c ⟨i.1, fj i⟩) :=
      fun _ _ h => Subtype.ext (congrArg Sigma.fst (c.injective h))
    calc I_Y.card = Fintype.card {i // i ∈ I_Y} := (Fintype.card_coe _).symm
      _ = (Finset.univ.image (fun i : {i // i ∈ I_Y} => c ⟨i.1, fj i⟩)).card := by
          rw [Finset.card_image_of_injective _ hginj, Finset.card_univ]
      _ ≤ Y.card := Finset.card_le_card fun _ hu => by rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact hfj i
  have hIin_bound : (v + 1) * I_in.card ≤ ∑ K ∈ Ks.toFinset, (K.card + bdryDef G D K) := by
    let b_in := List.replicate I_in.card v
    let e_idx : Fin b_in.length ≃ I_in :=
      (Fin.castOrderIso (List.length_replicate ..)).toEquiv.trans I_in.equivFin.symm
    let H_B := deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U_v
    let R_in := deleteVertsEdges R Y
    have hb_in_eq : ∀ j : Fin b_in.length, b_in[j] = v := fun j => List.getElem_replicate ..
    have hlt_b : ∀ (j : Fin b_in.length) (l : Fin (b_in[j] + 1)), l.1 < b[(e_idx j).1] + 1 := fun j l => by
      have hvj : v ≤ b[(e_idx j).1] := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (e_idx j).2).1).2
      have hl : l.1 < v + 1 := Nat.lt_of_lt_of_eq l.isLt (congrArg (· + 1) (hb_in_eq j))
      omega
    let f : (Σ j : Fin b_in.length, Fin (b_in[j] + 1)) → Fin N :=
      fun p => c ⟨(e_idx p.1).1, ⟨p.2.1, hlt_b p.1 p.2⟩⟩
    have hf_inj : Function.Injective f := fun p₁ p₂ h => by
      rcases p₁ with ⟨j₁, l₁⟩; rcases p₂ with ⟨j₂, l₂⟩
      have hsig := c.injective h
      have hj : j₁ = j₂ := e_idx.injective (Subtype.ext (congrArg Sigma.fst hsig))
      subst hj
      have h2 : (⟨l₁.1, hlt_b j₁ l₁⟩ : Fin (b[(e_idx j₁).1] + 1)) = ⟨l₂.1, hlt_b j₁ l₂⟩ :=
        eq_of_heq (Sigma.mk.inj hsig).2
      exact congrArg (Sigma.mk j₁) (Fin.ext (Fin.mk.inj h2))
    have hf_hom : ∀ u v', (starForestL b_in).Adj u v' → R_in.Adj (f u) (f v') := fun ⟨j₁, l₁⟩ ⟨j₂, l₂⟩ hadj => by
      simp only [starForestL, starForest_adj] at hadj; rcases hadj with ⟨hne, hj_eq, hl0⟩; subst j₂
      have hne_c : (⟨(e_idx j₁).1, ⟨l₁.1, hlt_b j₁ l₁⟩⟩ : Σ i : Fin b.length, Fin (b[i] + 1)) ≠
          ⟨(e_idx j₁).1, ⟨l₂.1, hlt_b j₁ l₂⟩⟩ := fun h =>
        hne (congrArg (Sigma.mk j₁) (Fin.ext (congrArg (fun p => p.2.1) h)))
      have hAdj_b : (starForestL b).Adj ⟨(e_idx j₁).1, ⟨l₁.1, hlt_b j₁ l₁⟩⟩
          ⟨(e_idx j₁).1, ⟨l₂.1, hlt_b j₁ l₂⟩⟩ := by simp only [starForestL, starForest_adj]; exact ⟨hne_c, trivial, hl0⟩
      have hRadj : R.Adj (f ⟨j₁, l₁⟩) (f ⟨j₁, l₂⟩) := by dsimp only [f]; exact c.toHom.map_rel hAdj_b
      have hnotY : ∀ l : Fin (b_in[j₁] + 1), f ⟨j₁, l⟩ ∉ Y := fun l hlY => by
        dsimp only [f] at hlY; exact (Finset.mem_sdiff.mp (e_idx j₁).2).2
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (e_idx j₁).2).1, ⟨⟨l.1, hlt_b j₁ l⟩, hlY⟩⟩)
      exact ⟨hRadj, hnotY l₁, hnotY l₂⟩
    have hRin_cov : ∀ x y, R_in.Adj x y → (∃ K ∈ Ks.toFinset, x ∈ K ∧ y ∈ K) ∨ H_B.Adj x y := fun x y ⟨hRxy, hxY, hyY⟩ => by
      rcases hR_cov x y hRxy with hK | hxY' | hyY' | hH
      · exact Or.inl hK
      · exact absurd hxY' hxY
      · exact absurd hyY' hyY
      · exact Or.inr hH
    have hdisj_Ks : (Ks.toFinset : Set (Finset (Fin N))).PairwiseDisjoint id :=
      fun _ h₁ _ h₂ hne => hdisj.forall (List.mem_toFinset.mp h₁) (List.mem_toFinset.mp h₂) hne
    have hpack := deg_v_star_pack_bound hv hcomp Finset.Subset.rfl hdisj_Ks
      (le_trans (deleteVertsEdges_le _ U_v) (deleteVertsEdges_le (delIntEdgesList G Ks) X))
      hdeg_v hRin_cov ⟨⟨f, hf_hom _ _⟩, hf_inj⟩
    have hcnt : countGe b_in v = I_in.card := by
      rw [countGe_eq_card_fin]
      have hall : Finset.univ.filter (fun j : Fin b_in.length => v ≤ b_in[j]) = Finset.univ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hb_in_eq j, le_refl]
      rw [hall, Finset.card_univ, Fintype.card_fin, List.length_replicate]
    rwa [hcnt] at hpack
  have hIin_div : I_in.card ≤ (∑ K ∈ Ks.toFinset, (K.card + bdryDef G D K)) / (v + 1) :=
    (Nat.le_div_iff_mul_le (by omega : 0 < v + 1)).mpr (by rw [mul_comm]; exact hIin_bound)
  have hIv : countGe b v = I_Y.card + I_in.card := by
    rw [countGe_eq_card_fin]
    have h1 := Finset.card_sdiff_add_card_inter I_v I_Y
    rw [Finset.inter_eq_right.mpr (Finset.filter_subset ..)] at h1; dsimp only [I_in, I_Y, I_v] at h1 ⊢; omega
  omega
lemma chit_layer_sharp_dichotomy {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hK2 : 2 ≤ Ks.length) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)} {Us : ℕ → Finset (Fin N)}
    (hUdeg : ∀ v ∈ Finset.Icc 2 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us v)).degree w ≤ v - 1)
    {K_max : Finset (Fin N)} (hKm : K_max ∈ Ks) (hKmax : ∀ K ∈ Ks, K.card / 2 ≤ K_max.card / 2)
    {h : ℕ} (hh : h ∈ Finset.Icc 3 D)
    (hChit : max (countGe a_top h + b_top.length - 1)
      (countGe a_top (h - 1) + countGe b_top 2 - 1) < layerW (shiftFam n m d S 0) h) :
    let F := shiftFam n m d S 0
    let Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
    let Ks_er := Ks.erase K_max
    let Δ_er := (Ks_er.map (fun K => (K.card - 1) / 2)).sum + X.card
    let F_er := shiftFam n m (d + Δ_er) (finsetAdd S (achievableSet Ks_er X)) 0
    ∃ x ∈ S, ∃ u v : ℕ,
      1 ≤ u ∧ 3 ≤ v ∧ v ≤ h ∧ u + v = h + 1 ∧
      (n.drop x, m.drop (d - x)) ∈ F ∧
      1 ≤ countGe (n.drop x) u ∧ 1 ≤ countGe (m.drop (d - x)) v ∧
      layerW F h ≤ countGe (n.drop x) u + countGe (m.drop (d - x)) v - 1 ∧
      layerW F h ≤ countGe a_top u - 1 ∧
      ((4 * countGe (m.drop (d - x)) v ≤ 2 * (K_max.card / 2) + D - 1 ∧
        countGe (m.drop (d - x)) v ≤ K_max.card / 2 - 1 ∧
        (Δ < layerW F h → layerW F h ≤ Δ_er + layerW F_er h)) ∨
       (layerW F h + 1 ≤ Δ + (Us v).card ∨
        (∃ W_blue : ℕ, K_max.card / 2 ≤ W_blue ∧
          W_blue < (Ks.map (fun K => (K.card - 1) / 2)).sum ∧
          W_blue + (n.drop x).length ≤ Δ + (Us v).card ∧
          (2 ≤ u → W_blue + countGe (n.drop x) u + 1 ≤ Δ + (Us v).card) ∧
          (v + 1) * countGe (m.drop (d - x)) v ≤ 4 * W_blue + 2 * D - 2))) := by
  intro F Δ Ks_er Δ_er F_er
  obtain ⟨_, _, _, _, x, hxS, u, v, _, hpx, hu1, hv3, huv, hcu, hcv, hWh_le, _, _, _, hWh_au, _, _⟩ :=
    chit_achiever_props (by omega) hn hm hS hmem haD hb2 hh hChit
  have hhI := Finset.mem_Icc.mp hh
  have hv_le_h : v ≤ h := by omega
  have hv_Icc_D : v ∈ Finset.Icc 2 D := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hF_val := isValidFam_shiftFam hn hm d S 0
  set a_x := n.drop x; set b_x := m.drop (d - x); set cb := countGe b_x v
  have ha_x : IsValidSeq a_x := (hF_val _ hpx).1
  have hb_x : IsValidSeq b_x := (hF_val _ hpx).2
  have hArr_x : Arrows G (starForestL a_x) (starForestL b_x) := hG _ hpx
  have hw_eq : (Ks.map (fun K => K.card / 2)).sum = (Ks.map (fun K => (K.card - 1) / 2)).sum := by
    congr 1; exact List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega
  refine ⟨x, hxS, u, v, hu1, hv3, hv_le_h, huv, hpx, hcu, hcv, hWh_le, hWh_au, ?_⟩
  by_cases hsmall : (v + 1) * cb ≤ K_max.card + bdryDef G D K_max
  · left
    obtain ⟨h4cb, hcb_km⟩ := chit_small_cb_ub hv3 (oddDegDComp_two_mul_w_ge_D (hcomp K_max hKm))
      (le_trans hsmall (oddDegDComp_budget_le (by omega) (hcomp K_max hKm)))
    refine ⟨h4cb, hcb_km, fun hWh_gt => ?_⟩
    have hsum_w := ((List.perm_cons_erase hKm).map (fun K => (K.card - 1) / 2)).sum_eq
    rw [List.map_cons, List.sum_cons] at hsum_w
    have hKm_odd := oddDegDComp_card_eq (hcomp K_max hKm)
    have hΔ_eq : Δ = Δ_er + K_max.card / 2 := by dsimp only [Δ, Δ_er, Ks_er]; omega
    have hΔer_lt : Δ_er < countGe a_x u := by dsimp only [F] at hWh_gt; omega
    exact achievable_zero_or_top_drop hn hm hS (hnd.erase K_max)
      (fun K hK => hcomp K (List.mem_of_mem_erase hK)) (by omega) hpx (by omega) hcu hcv hWh_le (Or.inl hΔer_lt)
  · right; push Not at hsmall
    let Cand := Ks.toFinset.powerset.filter (fun S' =>
      K_max ∈ S' ∧ ∑ K ∈ S', (K.card + bdryDef G D K) < (v + 1) * cb)
    have hCand_ne : Cand.Nonempty := ⟨{K_max}, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr (List.mem_toFinset.mpr hKm)),
        Finset.mem_singleton_self K_max, by simpa using hsmall⟩⟩
    obtain ⟨K_blue, hKb_mem, hKb_max⟩ :=
      Finset.exists_max_image Cand (fun S' => ∑ K ∈ S', (K.card + bdryDef G D K)) hCand_ne
    have hKb_f := Finset.mem_filter.mp hKb_mem
    have hKb_sub : K_blue ⊆ Ks.toFinset := Finset.mem_powerset.mp hKb_f.1
    have hKm_Kb : K_max ∈ K_blue := hKb_f.2.1
    have hbud_lt : ∑ K ∈ K_blue, (K.card + bdryDef G D K) < (v + 1) * cb := hKb_f.2.2
    have hca_le_la : countGe a_x u ≤ a_x.length := List.length_filter_le ..
    have hWh_la : layerW F h ≤ a_x.length + cb - 1 := by dsimp only [F]; omega
    by_cases hfull : K_blue = Ks.toFinset
    · left
      rw [hfull] at hbud_lt
      set B_tot := ∑ K ∈ Ks.toFinset, (K.card + bdryDef G D K); set b_K := B_tot / (v + 1)
      have hbK_lt_cb : b_K < cb := (Nat.div_lt_iff_lt_mul (by omega : 0 < v + 1)).mpr (by rwa [mul_comm])
      have hBtot_ub : B_tot + 2 ≤ 4 * (Ks.map (fun K => (K.card - 1) / 2)).sum := by
        have hsum1 : ∑ K ∈ Ks.toFinset, (K.card + bdryDef G D K + 1) ≤
            ∑ K ∈ Ks.toFinset, 4 * (K.card / 2) := Finset.sum_le_sum fun K hK => by
          have hK' := hcomp K (List.mem_toFinset.mp hK)
          have := oddDegDComp_budget_le (by omega) hK'; have := oddDegDComp_two_mul_w_ge_D hK'; omega
        have hsum_w : ∑ K ∈ Ks.toFinset, K.card / 2 = (Ks.map (fun K => (K.card - 1) / 2)).sum := by
          rw [List.sum_toFinset _ hnd, hw_eq]
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.mul_sum,
            hsum_w, List.toFinset_card_of_nodup hnd] at hsum1
        change B_tot + Ks.length ≤ _ at hsum1; omega
      have hbK_lt_w : b_K < (Ks.map (fun K => (K.card - 1) / 2)).sum := by
        have h1 : 4 * b_K ≤ (v + 1) * b_K := Nat.mul_le_mul_right b_K (by omega)
        have h2 : (v + 1) * b_K ≤ B_tot := Nat.mul_div_le B_tot (v + 1); omega
      set X_U := X ∪ Us v; set k_Y := min (cb - 1 - b_K) X_U.card
      obtain ⟨Y, hYXU, hYcard⟩ := Finset.exists_subset_card_eq (Nat.min_le_right (cb - 1 - b_K) X_U.card)
      set S_R := X_U \ Y
      let R : SimpleGraph (Fin N) :=
        { Adj := fun x y => G.Adj x y ∧ (x ∈ S_R ∨ y ∈ S_R)
          symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
          loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
      rcases hArr_x R (fun _ _ h => h.1) with ⟨⟨cA⟩⟩ | ⟨⟨cB⟩⟩
      · have hR_cov₁ : ∀ x y, R.Adj x y → (∃ K ∈ (∅ : Finset (Finset (Fin N))), x ∈ K ∧ y ∈ K) ∨
            x ∈ S_R ∨ y ∈ S_R ∨ x ∈ (∅ : Finset (Fin N)) ∨ y ∈ (∅ : Finset (Fin N)) ∨
            (⊥ : SimpleGraph (Fin N)).Adj x y := fun _ _ h => by
          rcases h.2 with hx | hy
          · exact Or.inr (Or.inl hx)
          · exact Or.inr (Or.inr (Or.inl hy))
        have hla := blue_starForest_le_starCover (Ks₂ := ∅) (X := S_R) (U₂ := ∅) (H₂ := ⊥) ha_x hR_cov₁ cA
        simp only [Finset.sum_empty, Finset.card_empty, SimpleGraph.edgeSet_bot, Set.ncard_empty,
          zero_add, add_zero] at hla
        have hSR_card : S_R.card = X_U.card - k_Y := by rw [Finset.card_sdiff_of_subset hYXU, hYcard]
        have hla_pos : 1 ≤ a_x.length := isValidSeq_length_pos ha_x
        have hXU_le : X_U.card ≤ X.card + (Us v).card := Finset.card_union_le X (Us v)
        dsimp only [k_Y] at hSR_card; dsimp only [Δ]; omega
      · exfalso
        have hBR_cov : ∀ x y, (G \ R).Adj x y → (∃ K ∈ Ks.toFinset, x ∈ K ∧ y ∈ K) ∨ x ∈ Y ∨ y ∈ Y ∨
            (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us v)).Adj x y := fun x y ⟨hGxy, hnotR⟩ => by
          by_cases hexK : ∃ K ∈ Ks, x ∈ K ∧ y ∈ K
          · obtain ⟨K, hKm', hxK, hyK⟩ := hexK; exact Or.inl ⟨K, List.mem_toFinset.mpr hKm', hxK, hyK⟩
          · have hGrem : (delIntEdgesList G Ks).Adj x y :=
              (delIntEdgesList_adj_iff_l3 G Ks x y).mpr ⟨hGxy, fun K hKm' hxy => hexK ⟨K, hKm', hxy⟩⟩
            by_cases hxY : x ∈ Y; · exact Or.inr (Or.inl hxY)
            by_cases hyY : y ∈ Y; · exact Or.inr (Or.inr (Or.inl hyY))
            have hxXU : x ∉ X_U := fun hx => hnotR ⟨hGxy, Or.inl (Finset.mem_sdiff.mpr ⟨hx, hxY⟩)⟩
            have hyXU : y ∉ X_U := fun hy => hnotR ⟨hGxy, Or.inr (Finset.mem_sdiff.mpr ⟨hy, hyY⟩)⟩
            rw [Finset.mem_union, not_or] at hxXU hyXU
            exact Or.inr (Or.inr (Or.inr ⟨⟨hGrem, hxXU.1, hyXU.1⟩, hxXU.2, hyXU.2⟩))
        have hcb_ub := star_pack_avoid_Y_bound_l3 (by omega : 2 ≤ v) hdisj hcomp (hUdeg v hv_Icc_D) hBR_cov cB
        rw [hYcard] at hcb_ub; change cb ≤ k_Y + b_K at hcb_ub; dsimp only [k_Y] at hcb_ub; omega
    · right
      have hcov := red_star_and_deg2_cover_of_deg_v_pack (by omega : 2 ≤ v) hnd hdisj hcomp
        (hUdeg v hv_Icc_D) ha_x hb_x hArr_x hKb_sub hbud_lt
      have hsum_sdiff : (∑ K ∈ Ks.toFinset \ K_blue, K.card / 2) + (∑ K ∈ K_blue, K.card / 2) =
          ∑ K ∈ Ks.toFinset, K.card / 2 := Finset.sum_sdiff hKb_sub
      rw [List.sum_toFinset _ hnd, hw_eq] at hsum_sdiff
      set K_red := Ks.toFinset \ K_blue
      set W_blue := ∑ K ∈ K_blue, K.card / 2
      set W_red := ∑ K ∈ K_red, K.card / 2
      have hla : W_blue + a_x.length ≤ Δ + (Us v).card := by dsimp only [Δ]; omega
      obtain ⟨K₀, hK₀_sdiff⟩ := Finset.sdiff_nonempty.mpr fun hsub => hfull (Finset.Subset.antisymm hKb_sub hsub)
      have hK₀_Ks : K₀ ∈ Ks.toFinset := (Finset.mem_sdiff.mp hK₀_sdiff).1
      have hK₀_not : K₀ ∉ K_blue := (Finset.mem_sdiff.mp hK₀_sdiff).2
      have hK₀_comp : OddDegDComp G D K₀ := hcomp K₀ (List.mem_toFinset.mp hK₀_Ks)
      have hbud_ge : (v + 1) * cb ≤ ∑ K ∈ insert K₀ K_blue, (K.card + bdryDef G D K) := by
        by_contra hlt; push Not at hlt
        have hle := hKb_max (insert K₀ K_blue) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.insert_subset_iff.mpr ⟨hK₀_Ks, hKb_sub⟩), Finset.mem_insert_of_mem hKm_Kb, hlt⟩)
        rw [Finset.sum_insert hK₀_not] at hle; have := hK₀_comp.hge; omega
      set K_rest := K_blue.erase K_max; set W_rest := ∑ K ∈ K_rest, K.card / 2
      have hWb : W_blue = K_max.card / 2 + W_rest :=
        (Finset.add_sum_erase K_blue (fun K => K.card / 2) hKm_Kb).symm
      have hsplit_ins : ∑ K ∈ insert K₀ K_blue, (K.card + bdryDef G D K) =
          (K₀.card + bdryDef G D K₀) + (K_max.card + bdryDef G D K_max) +
            ∑ K ∈ K_rest, (K.card + bdryDef G D K) := by
        rw [Finset.sum_insert hK₀_not, ← Finset.add_sum_erase K_blue (fun K => K.card + bdryDef G D K) hKm_Kb]; ring
      have hK₀_bud := oddDegDComp_budget_le (by omega) hK₀_comp
      have hKm_bud := oddDegDComp_budget_le (by omega) (hcomp K_max hKm)
      have hrest_bud : ∑ K ∈ K_rest, (K.card + bdryDef G D K) ≤ 4 * W_rest := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun K hK => by
          have hKc := hcomp K (List.mem_toFinset.mp (hKb_sub (Finset.mem_of_mem_erase hK)))
          have := oddDegDComp_budget_le (by omega) hKc; have := oddDegDComp_two_mul_w_ge_D hKc; omega
      have hW_red_ge1 : 1 ≤ W_red := by
        have hK₀_w : 1 ≤ K₀.card / 2 := by have := oddDegDComp_two_mul_w_ge_D hK₀_comp; omega
        exact le_trans hK₀_w (Finset.single_le_sum (fun K _ => Nat.zero_le (K.card / 2)) hK₀_sdiff)
      have hW_blue_ge_km : K_max.card / 2 ≤ W_blue :=
        Finset.single_le_sum (fun K _ => Nat.zero_le (K.card / 2)) hKm_Kb
      have hbud_4W : (v + 1) * cb ≤ 4 * W_blue + 2 * D - 2 := by
        have := hKmax K₀ (List.mem_toFinset.mp hK₀_Ks)
        omega
      have hu2_bd : 2 ≤ u → W_blue + countGe a_x u + 1 ≤ Δ + (Us v).card := fun hu2 => by
        have hca2 : countGe a_x u ≤ countGe a_x 2 := by
          rw [countGe_eq_card_fin, countGe_eq_card_fin]
          exact Finset.card_le_card (fun i hi => Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, le_trans hu2 (Finset.mem_filter.mp hi).2⟩)
        have hKred_sum : ∑ K ∈ K_red, K.card ≤ 3 * W_red - 1 := by
          have hper : ∑ K ∈ K_red, K.card ≤ ∑ K ∈ K_red, (2 * (K.card / 2) + 1) :=
            Finset.sum_le_sum fun K hK => by
              have := oddDegDComp_card_eq (hcomp K (List.mem_toFinset.mp (Finset.sdiff_subset hK))); omega
          have hcard_le : 2 * K_red.card ≤ W_red := by
            have h1 : ∑ _K ∈ K_red, (2 : ℕ) ≤ ∑ K ∈ K_red, K.card / 2 :=
              Finset.sum_le_sum fun K hK => by
                have := oddDegDComp_two_mul_w_ge_D (hcomp K (List.mem_toFinset.mp (Finset.sdiff_subset hK)))
                omega
            rw [Finset.sum_const, smul_eq_mul, mul_comm] at h1
            exact h1
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.mul_sum] at hper
          change ∑ K ∈ K_red, K.card ≤ 2 * W_red + K_red.card at hper
          omega
        have h3ca : 3 * countGe a_x u ≤ 2 * a_x.length + countGe a_x 2 := by omega
        have h2a := hcov.2
        change 2 * a_x.length + countGe a_x 2 ≤ ∑ K ∈ K_red, K.card + 3 * (X.card + (Us v).card) at h2a
        dsimp only [Δ]; omega
      exact ⟨W_blue, hW_blue_ge_km, by omega, hla, hu2_bd, hbud_4W⟩
lemma chit_h3_h6_deg_pack_bound {N D : ℕ} (hD : 7 ≤ D) {G : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hK2 : 2 ≤ Ks.length) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)} {Us : ℕ → Finset (Fin N)}
    (hUdeg3 : ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us 3)).degree w ≤ 2)
    {K_max : Finset (Fin N)} (hKm : K_max ∈ Ks) (hKmax : ∀ K ∈ Ks, K.card / 2 ≤ K_max.card / 2)
    {x₃ x₆ : ℕ} (hx₃ : x₃ ∈ S) (hx₆ : x₆ ∈ S)
    (hpx₃ : (n.drop x₃, m.drop (d - x₃)) ∈ shiftFam n m d S 0)
    (hpx₆ : (n.drop x₆, m.drop (d - x₆)) ∈ shiftFam n m d S 0)
    (hW3_le : layerW (shiftFam n m d S 0) 3 ≤ (n.drop x₃).length + countGe (m.drop (d - x₃)) 3 - 1)
    (hcv3 : 1 ≤ countGe (m.drop (d - x₃)) 3)
    (hbig3 : K_max.card + bdryDef G D K_max < 4 * countGe (m.drop (d - x₃)) 3)
    (hcv6 : K_max.card / 2 + 2 ≤ countGe (m.drop (d - x₆)) 6) :
    let Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
    8 * (layerW (shiftFam n m d S 0) 3 - Δ - (Us 3).card) ≤ 3 * D - 28 := by
  intro Δ
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have hw_eq : (Ks.map (fun K => K.card / 2)).sum = (Ks.map (fun K => (K.card - 1) / 2)).sum := by
    congr 1; exact List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega
  suffices hmain : ∀ (a' b' : List ℕ), IsValidSeq a' → IsValidSeq b' →
      Arrows G (starForestL a') (starForestL b') →
      layerW (shiftFam n m d S 0) 3 ≤ a'.length + countGe b' 3 - 1 →
      1 ≤ countGe b' 3 →
      K_max.card + bdryDef G D K_max < 4 * countGe b' 3 →
      K_max.card / 2 + 2 ≤ countGe b' 6 →
      8 * (layerW (shiftFam n m d S 0) 3 - Δ - (Us 3).card) ≤ 3 * D - 28 by
    have hx3_le := hS x₃ hx₃; have hx6_le := hS x₆ hx₆
    by_cases hle : x₆ ≤ x₃
    · have hbx3_v := (hF_val _ hpx₃).2
      have h6_3 : countGe (m.drop (d - x₃)) 6 = countGe m 6 - (d - x₃) :=
        ns_countGe_drop_antitone hm.2.2 (d - x₃) 6
      have h6_6 : countGe (m.drop (d - x₆)) 6 = countGe m 6 - (d - x₆) :=
        ns_countGe_drop_antitone hm.2.2 (d - x₆) 6
      exact hmain (n.drop x₃) (m.drop (d - x₃)) (hF_val _ hpx₃).1 hbx3_v (hG _ hpx₃)
        hW3_le hcv3 hbig3 (by omega)
    · push Not at hle
      have hax6_v := (hF_val _ hpx₆).1; have hbx6_v := (hF_val _ hpx₆).2
      have ha6_pos : 1 ≤ (n.drop x₆).length := isValidSeq_length_pos hax6_v
      have hlen_a : (n.drop x₃).length = (n.drop x₆).length + (x₆ - x₃) := by
        rw [List.length_drop] at ha6_pos; rw [List.length_drop, List.length_drop]; omega
      have h3_3 : countGe (m.drop (d - x₃)) 3 = countGe m 3 - (d - x₃) :=
        ns_countGe_drop_antitone hm.2.2 (d - x₃) 3
      have h3_6 : countGe (m.drop (d - x₆)) 3 = countGe m 3 - (d - x₆) :=
        ns_countGe_drop_antitone hm.2.2 (d - x₆) 3
      exact hmain (n.drop x₆) (m.drop (d - x₆)) hax6_v hbx6_v (hG _ hpx₆)
        (by omega) (by omega) (by omega) hcv6
  intro a' b' ha' hb' hArr' hW3' hcv3' hbig3' hcv6'
  set cb3 := countGe b' 3; set cb6 := countGe b' 6
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set H_3 := deleteVertsEdges H (Us 3)
  have hb_copy_leD : ∀ {R : SimpleGraph (Fin N)}, R ≤ G → (starForestL b').Copy R →
      ∀ i : Fin b'.length, b'[i] ≤ D := fun {R} hRG cB i => by
    have hsub : (Finset.univ : Finset (Fin b'[i])).image (fun l => cB ⟨i, l.succ⟩) ⊆
        G.neighborFinset (cB ⟨i, 0⟩) := fun w hw => by
      rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
      exact (G.mem_neighborFinset ..).mpr (hRG (cB.toHom.map_rel
        (starForest_adj_center_leaf (s := b'.length) (n := fun r => b'[r]) i l)))
    have hinj : Set.InjOn (fun l : Fin b'[i] => cB ⟨i, l.succ⟩)
        ((Finset.univ : Finset (Fin b'[i])) : Set (Fin b'[i])) := fun l₁ _ l₂ _ heq =>
      Fin.succ_injective _ (eq_of_heq (Sigma.mk.inj (cB.injective heq)).2)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_univ, Fintype.card_fin,
        G.card_neighborFinset_eq_degree] at hc
    exact le_trans hc (hdeg _)
  have hsum_36 : cb3 + 3 * cb6 ≤ ∑ h ∈ Finset.Icc 3 D, countGe b' h := by
    have hsub36 : ({3, 4, 5, 6} : Finset ℕ) ⊆ Finset.Icc 3 D := fun h hh => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      exact Finset.mem_Icc.mpr (by rcases hh with rfl | rfl | rfl | rfl <;> omega)
    have hle1 := Finset.sum_le_sum_of_subset hsub36 (f := fun h => countGe b' h)
    have h3456 : ∑ h ∈ ({3, 4, 5, 6} : Finset ℕ), countGe b' h =
        countGe b' 3 + countGe b' 4 + countGe b' 5 + countGe b' 6 := by
      rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_pair (by omega)]; ring
    have hc4 : cb6 ≤ countGe b' 4 := by
      dsimp only [cb6]; rw [countGe_eq_card_fin, countGe_eq_card_fin]
      exact Finset.card_le_card fun i hi => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, le_trans (by omega) (Finset.mem_filter.mp hi).2⟩
    have hc5 : cb6 ≤ countGe b' 5 := by
      dsimp only [cb6]; rw [countGe_eq_card_fin, countGe_eq_card_fin]
      exact Finset.card_le_card fun i hi => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, le_trans (by omega) (Finset.mem_filter.mp hi).2⟩
    rw [h3456] at hle1; dsimp only [cb3, cb6]; omega
  set B_tot := ∑ K ∈ Ks.toFinset, (K.card + bdryDef G D K)
  have hBtot_ub : B_tot + 2 ≤ 4 * (Ks.map (fun K => (K.card - 1) / 2)).sum := by
    have hsum1 : ∑ K ∈ Ks.toFinset, (K.card + bdryDef G D K + 1) ≤
        ∑ K ∈ Ks.toFinset, 4 * (K.card / 2) := Finset.sum_le_sum fun K hK => by
      have hK' := hcomp K (List.mem_toFinset.mp hK)
      have := oddDegDComp_budget_le (by omega) hK'; have := oddDegDComp_two_mul_w_ge_D hK'; omega
    have hsum_w : ∑ K ∈ Ks.toFinset, K.card / 2 = (Ks.map (fun K => (K.card - 1) / 2)).sum := by
      rw [List.sum_toFinset _ hnd, hw_eq]
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.mul_sum,
        hsum_w, List.toFinset_card_of_nodup hnd] at hsum1
    change B_tot + Ks.length ≤ _ at hsum1; omega
  have hdisj_Ks : (Ks.toFinset : Set (Finset (Fin N))).PairwiseDisjoint id :=
    fun _ h₁ _ h₂ hne => hdisj.forall (List.mem_toFinset.mp h₁) (List.mem_toFinset.mp h₂) hne
  by_cases hBtot_lt : B_tot < 4 * cb3
  · set b_K := B_tot / 4
    have hbK_lt_cb : b_K < cb3 := (Nat.div_lt_iff_lt_mul (by omega : 0 < 4)).mpr (by linarith)
    have hbK_lt_w : b_K < (Ks.map (fun K => (K.card - 1) / 2)).sum := by
      omega
    set X_U := X ∪ Us 3; set k_Y := min (cb3 - 1 - b_K) X_U.card
    obtain ⟨Y, hYXU, hYcard⟩ := Finset.exists_subset_card_eq (Nat.min_le_right (cb3 - 1 - b_K) X_U.card)
    set S_R := X_U \ Y
    let R : SimpleGraph (Fin N) :=
      { Adj := fun x y => G.Adj x y ∧ (x ∈ S_R ∨ y ∈ S_R)
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
        loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
    rcases hArr' R (fun _ _ h => h.1) with ⟨⟨cA⟩⟩ | ⟨⟨cB⟩⟩
    · have hR_cov₁ : ∀ x y, R.Adj x y → (∃ K ∈ (∅ : Finset (Finset (Fin N))), x ∈ K ∧ y ∈ K) ∨
          x ∈ S_R ∨ y ∈ S_R ∨ x ∈ (∅ : Finset (Fin N)) ∨ y ∈ (∅ : Finset (Fin N)) ∨
          (⊥ : SimpleGraph (Fin N)).Adj x y := fun _ _ h => by
        rcases h.2 with hx | hy
        · exact Or.inr (Or.inl hx)
        · exact Or.inr (Or.inr (Or.inl hy))
      have hla := blue_starForest_le_starCover (Ks₂ := ∅) (X := S_R) (U₂ := ∅) (H₂ := ⊥) ha' hR_cov₁ cA
      simp only [Finset.sum_empty, Finset.card_empty, SimpleGraph.edgeSet_bot, Set.ncard_empty,
        zero_add, add_zero] at hla
      have hSR_card : S_R.card = X_U.card - k_Y := by rw [Finset.card_sdiff_of_subset hYXU, hYcard]
      have hla_pos : 1 ≤ a'.length := isValidSeq_length_pos ha'
      have hXU_le : X_U.card ≤ X.card + (Us 3).card := Finset.card_union_le X (Us 3)
      dsimp only [k_Y] at hSR_card; dsimp only [Δ] at *; omega
    · exfalso
      have hBR_cov : ∀ x y, (G \ R).Adj x y → (∃ K ∈ Ks.toFinset, x ∈ K ∧ y ∈ K) ∨ x ∈ Y ∨ y ∈ Y ∨
          H_3.Adj x y := fun x y ⟨hGxy, hnotR⟩ => by
        by_cases hexK : ∃ K ∈ Ks, x ∈ K ∧ y ∈ K
        · obtain ⟨K, hKm', hxK, hyK⟩ := hexK; exact Or.inl ⟨K, List.mem_toFinset.mpr hKm', hxK, hyK⟩
        · have hGrem : (delIntEdgesList G Ks).Adj x y :=
            (delIntEdgesList_adj_iff_l3 G Ks x y).mpr ⟨hGxy, fun K hKm' hxy => hexK ⟨K, hKm', hxy⟩⟩
          by_cases hxY : x ∈ Y; · exact Or.inr (Or.inl hxY)
          by_cases hyY : y ∈ Y; · exact Or.inr (Or.inr (Or.inl hyY))
          have hxXU : x ∉ X_U := fun hx => hnotR ⟨hGxy, Or.inl (Finset.mem_sdiff.mpr ⟨hx, hxY⟩)⟩
          have hyXU : y ∉ X_U := fun hy => hnotR ⟨hGxy, Or.inr (Finset.mem_sdiff.mpr ⟨hy, hyY⟩)⟩
          rw [Finset.mem_union, not_or] at hxXU hyXU
          exact Or.inr (Or.inr (Or.inr ⟨⟨hGrem, hxXU.1, hyXU.1⟩, hxXU.2, hyXU.2⟩))
      have hcb_ub := star_pack_avoid_Y_bound_l3 (by omega : 2 ≤ 3) hdisj hcomp hUdeg3 hBR_cov cB
      rw [hYcard] at hcb_ub; change cb3 ≤ k_Y + b_K at hcb_ub; dsimp only [k_Y] at hcb_ub; omega
  · push Not at hBtot_lt
    by_cases hBtot_lt2 : B_tot < 4 * cb3 + 3 * cb6
    · set X_U := X ∪ Us 3
      let R : SimpleGraph (Fin N) :=
        { Adj := fun x y => G.Adj x y ∧ (x ∈ X_U ∨ y ∈ X_U)
          symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
          loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
      rcases hArr' R (fun _ _ h => h.1) with ⟨⟨cA⟩⟩ | ⟨⟨cB⟩⟩
      · have hR_cov₁ : ∀ x y, R.Adj x y → (∃ K ∈ (∅ : Finset (Finset (Fin N))), x ∈ K ∧ y ∈ K) ∨
            x ∈ X_U ∨ y ∈ X_U ∨ x ∈ (∅ : Finset (Fin N)) ∨ y ∈ (∅ : Finset (Fin N)) ∨
            (⊥ : SimpleGraph (Fin N)).Adj x y := fun _ _ h => by
          rcases h.2 with hx | hy
          · exact Or.inr (Or.inl hx)
          · exact Or.inr (Or.inr (Or.inl hy))
        have hla := blue_starForest_le_starCover (Ks₂ := ∅) (X := X_U) (U₂ := ∅) (H₂ := ⊥) ha' hR_cov₁ cA
        simp only [Finset.sum_empty, Finset.card_empty, SimpleGraph.edgeSet_bot, Set.ncard_empty,
          zero_add, add_zero] at hla
        have hXU_le : X_U.card ≤ X.card + (Us 3).card := Finset.card_union_le X (Us 3)
        dsimp only [Δ] at *; omega
      · exfalso
        have hBR_cov : ∀ x y, (G \ R).Adj x y → (∃ K ∈ Ks.toFinset, x ∈ K ∧ y ∈ K) ∨ H_3.Adj x y :=
          fun x y ⟨hGxy, hnotR⟩ => by
            by_cases hexK : ∃ K ∈ Ks, x ∈ K ∧ y ∈ K
            · obtain ⟨K, hKm', hxK, hyK⟩ := hexK; exact Or.inl ⟨K, List.mem_toFinset.mpr hKm', hxK, hyK⟩
            · have hGrem : (delIntEdgesList G Ks).Adj x y :=
                (delIntEdgesList_adj_iff_l3 G Ks x y).mpr ⟨hGxy, fun K hKm' hxy => hexK ⟨K, hKm', hxy⟩⟩
              have hxXU : x ∉ X_U := fun hx => hnotR ⟨hGxy, Or.inl hx⟩
              have hyXU : y ∉ X_U := fun hy => hnotR ⟨hGxy, Or.inr hy⟩
              rw [Finset.mem_union, not_or] at hxXU hyXU
              exact Or.inr ⟨⟨hGrem, hxXU.1, hyXU.1⟩, hxXU.2, hyXU.2⟩
        have hpack := deg_v_star_pack_sum_bound (by omega : 2 ≤ 3) hcomp Finset.Subset.rfl hdisj_Ks
          (le_trans (deleteVertsEdges_le H (Us 3)) (deleteVertsEdges_le (delIntEdgesList G Ks) X))
          hUdeg3 hBR_cov (hb_copy_leD (R := G \ R) (fun _ _ h => h.1) cB) cB
        change 3 * cb3 + ∑ h ∈ Finset.Icc 3 D, countGe b' h ≤ B_tot at hpack
        omega
    · push Not at hBtot_lt2
      let Cand := Ks.toFinset.powerset.filter (fun S' =>
        K_max ∈ S' ∧ ∑ K ∈ S', (K.card + bdryDef G D K) < 4 * cb3 + 3 * cb6)
      have hCand_ne : Cand.Nonempty := ⟨{K_max}, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr (List.mem_toFinset.mpr hKm)),
          Finset.mem_singleton_self K_max, by simpa using by omega⟩⟩
      obtain ⟨K_blue, hKb_mem, hKb_max⟩ :=
        Finset.exists_max_image Cand (fun S' => ∑ K ∈ S', (K.card + bdryDef G D K)) hCand_ne
      have hKb_f := Finset.mem_filter.mp hKb_mem
      have hKb_sub : K_blue ⊆ Ks.toFinset := Finset.mem_powerset.mp hKb_f.1
      have hKm_Kb : K_max ∈ K_blue := hKb_f.2.1
      have hbud_lt : ∑ K ∈ K_blue, (K.card + bdryDef G D K) < 4 * cb3 + 3 * cb6 := hKb_f.2.2
      have hnot_full : K_blue ≠ Ks.toFinset := fun hEq => by rw [hEq] at hbud_lt; omega
      set K_red := Ks.toFinset \ K_blue
      let R : SimpleGraph (Fin N) :=
        { Adj := fun x y => G.Adj x y ∧
            ((∃ K ∈ K_red, x ∈ K ∧ y ∈ K) ∨ x ∈ X ∨ y ∈ X ∨ x ∈ Us 3 ∨ y ∈ Us 3)
          symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
            rcases h2 with ⟨K, hK, hx, hy⟩ | hx | hy | hx | hy
            · exact Or.inl ⟨K, hK, hy, hx⟩
            · exact Or.inr (Or.inr (Or.inl hx))
            · exact Or.inr (Or.inl hy)
            · exact Or.inr (Or.inr (Or.inr (Or.inr hx)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl hy)))⟩⟩
          loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
      have hla_cov : a'.length ≤ (∑ K ∈ K_red, K.card / 2) + X.card + (Us 3).card := by
        rcases hArr' R (fun _ _ h => h.1) with ⟨⟨cA⟩⟩ | ⟨⟨cB⟩⟩
        · have hR_cov₁ : ∀ x y, R.Adj x y → (∃ K ∈ K_red, x ∈ K ∧ y ∈ K) ∨ x ∈ X ∨ y ∈ X ∨
              x ∈ Us 3 ∨ y ∈ Us 3 ∨ (⊥ : SimpleGraph (Fin N)).Adj x y := fun _ _ h => by
            rcases h.2 with hK | hxX | hyX | hxU | hyU
            · exact Or.inl hK
            · exact Or.inr (Or.inl hxX)
            · exact Or.inr (Or.inr (Or.inl hyX))
            · exact Or.inr (Or.inr (Or.inr (Or.inl hxU)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hyU))))
          have h1 := blue_starForest_le_starCover (Ks₂ := K_red) (X := X) (U₂ := Us 3) (H₂ := ⊥) ha' hR_cov₁ cA
          simp only [SimpleGraph.edgeSet_bot, Set.ncard_empty, add_zero] at h1
          exact h1
        · exfalso
          have hBR_cov : ∀ x y, (G \ R).Adj x y → (∃ K ∈ K_blue, x ∈ K ∧ y ∈ K) ∨ H_3.Adj x y :=
            fun x y ⟨hGxy, hnotR⟩ => by
              by_cases hexK : ∃ K ∈ Ks, x ∈ K ∧ y ∈ K
              · obtain ⟨K, hKm', hxK, hyK⟩ := hexK
                by_cases hKb : K ∈ K_blue
                · exact Or.inl ⟨K, hKb, hxK, hyK⟩
                · exact absurd ⟨hGxy, Or.inl ⟨K, Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hKm', hKb⟩, hxK, hyK⟩⟩ hnotR
              · have hGrem : (delIntEdgesList G Ks).Adj x y :=
                  (delIntEdgesList_adj_iff_l3 G Ks x y).mpr ⟨hGxy, fun K hKm' hxy => hexK ⟨K, hKm', hxy⟩⟩
                by_cases hxX : x ∈ X; · exact absurd ⟨hGxy, Or.inr (Or.inl hxX)⟩ hnotR
                by_cases hyX : y ∈ X; · exact absurd ⟨hGxy, Or.inr (Or.inr (Or.inl hyX))⟩ hnotR
                by_cases hxU : x ∈ Us 3; · exact absurd ⟨hGxy, Or.inr (Or.inr (Or.inr (Or.inl hxU)))⟩ hnotR
                by_cases hyU : y ∈ Us 3; · exact absurd ⟨hGxy, Or.inr (Or.inr (Or.inr (Or.inr hyU)))⟩ hnotR
                exact Or.inr ⟨⟨hGrem, hxX, hyX⟩, hxU, hyU⟩
          have hpack := deg_v_star_pack_sum_bound (by omega : 2 ≤ 3) hcomp hKb_sub
            (hdisj_Ks.subset hKb_sub)
            (le_trans (deleteVertsEdges_le H (Us 3)) (deleteVertsEdges_le (delIntEdgesList G Ks) X))
            hUdeg3 hBR_cov (hb_copy_leD (R := G \ R) (fun _ _ h => h.1) cB) cB
          change 3 * cb3 + ∑ h ∈ Finset.Icc 3 D, countGe b' h ≤ _ at hpack
          omega
      have hsum_sdiff : (∑ K ∈ K_red, K.card / 2) + (∑ K ∈ K_blue, K.card / 2) =
          ∑ K ∈ Ks.toFinset, K.card / 2 := Finset.sum_sdiff hKb_sub
      rw [List.sum_toFinset _ hnd, hw_eq] at hsum_sdiff
      set W_blue := ∑ K ∈ K_blue, K.card / 2
      have hla : W_blue + a'.length ≤ Δ + (Us 3).card := by dsimp only [Δ]; omega
      obtain ⟨K₀, hK₀_sdiff⟩ := Finset.sdiff_nonempty.mpr fun hsub => hnot_full (Finset.Subset.antisymm hKb_sub hsub)
      have hK₀_Ks : K₀ ∈ Ks.toFinset := (Finset.mem_sdiff.mp hK₀_sdiff).1
      have hK₀_not : K₀ ∉ K_blue := (Finset.mem_sdiff.mp hK₀_sdiff).2
      have hK₀_comp : OddDegDComp G D K₀ := hcomp K₀ (List.mem_toFinset.mp hK₀_Ks)
      have hbud_ge : 4 * cb3 + 3 * cb6 ≤ ∑ K ∈ insert K₀ K_blue, (K.card + bdryDef G D K) := by
        by_contra hlt; push Not at hlt
        have hle := hKb_max (insert K₀ K_blue) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.insert_subset_iff.mpr ⟨hK₀_Ks, hKb_sub⟩), Finset.mem_insert_of_mem hKm_Kb, hlt⟩)
        rw [Finset.sum_insert hK₀_not] at hle; have := hK₀_comp.hge; omega
      set K_rest := K_blue.erase K_max; set W_rest := ∑ K ∈ K_rest, K.card / 2
      have hWb : W_blue = K_max.card / 2 + W_rest :=
        (Finset.add_sum_erase K_blue (fun K => K.card / 2) hKm_Kb).symm
      have hsplit_ins : ∑ K ∈ insert K₀ K_blue, (K.card + bdryDef G D K) =
          (K₀.card + bdryDef G D K₀) + (K_max.card + bdryDef G D K_max) +
            ∑ K ∈ K_rest, (K.card + bdryDef G D K) := by
        rw [Finset.sum_insert hK₀_not, ← Finset.add_sum_erase K_blue (fun K => K.card + bdryDef G D K) hKm_Kb]; ring
      have hK₀_bud := oddDegDComp_budget_le (by omega) hK₀_comp
      have hKm_bud := oddDegDComp_budget_le (by omega) (hcomp K_max hKm)
      have hrest_bud : ∑ K ∈ K_rest, (K.card + bdryDef G D K) ≤ 4 * W_rest := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun K hK => by
          have hKc := hcomp K (List.mem_toFinset.mp (hKb_sub (Finset.mem_of_mem_erase hK)))
          have := oddDegDComp_budget_le (by omega) hKc; have := oddDegDComp_two_mul_w_ge_D hKc; omega
      have hK₀_le := hKmax K₀ (List.mem_toFinset.mp hK₀_Ks)
      have hKm_D := oddDegDComp_two_mul_w_ge_D (hcomp K_max hKm)
      have h4cb_all : 4 * cb3 + 3 * cb6 ≤ 4 * W_blue + 2 * D - 2 := by
        have h1 : 1 ≤ 2 * (K_max.card / 2) + D := by omega
        have h2 : 1 ≤ 2 * (K₀.card / 2) + D := by omega
        have h3 : 2 ≤ 4 * W_blue + 2 * D := by omega
        omega
      have h8 : 8 * cb3 ≤ 8 * W_blue + D - 16 := by
        omega
      have hsub3 : layerW (shiftFam n m d S 0) 3 ≤ Δ + (Us 3).card + (cb3 - 1 - W_blue) := by
        have h1 : layerW (shiftFam n m d S 0) 3 + W_blue ≤ Δ + (Us 3).card + cb3 - 1 := by omega
        omega
      omega
end Erdos561
end Mod305
section Mod306
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma chit_ge_delta_drop_er {N D : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hFne : (shiftFam n m d S 0).Nonempty)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)}
    {K_max : Finset (Fin N)} (hKm : K_max ∈ Ks) (hKmax : ∀ K ∈ Ks, K.card / 2 ≤ K_max.card / 2)
    {h : ℕ} (hh : 1 ≤ h)
    (hWh_ge : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) ≤
      layerW (shiftFam n m d S 0) h) :
    let Ks_er := Ks.erase K_max
    let Δ_er := (Ks_er.map (fun K => (K.card - 1) / 2)).sum + X.card
    let F_er := shiftFam n m (d + Δ_er) (finsetAdd S (achievableSet Ks_er X)) 0
    layerW (shiftFam n m d S 0) h ≤ Δ_er + layerW F_er h := by
  intro Ks_er Δ_er F_er
  by_contra hlt; push Not at hlt
  have hnd_er : Ks_er.Nodup := hnd.erase K_max
  have hodd_er : ∀ K ∈ Ks_er, Odd K.card := fun K hK => (hcomp K (List.mem_of_mem_erase hK)).hodd
  obtain ⟨K₂, hK₂_er, _, hW_le⟩ :=
    trapped_layer_gap_ub hn hm hS hFne hnd_er hodd_er hh hlt
  have hK₂_le : K₂.card / 2 ≤ K_max.card / 2 := hKmax K₂ (List.mem_of_mem_erase hK₂_er)
  have hperm : Ks.Perm (K_max :: Ks_er) := List.perm_cons_erase hKm
  have hsum := (hperm.map (fun K => (K.card - 1) / 2)).sum_eq
  rw [List.map_cons, List.sum_cons] at hsum
  have hodd_max := oddDegDComp_card_eq (hcomp K_max hKm)
  omega
lemma chit_noChit_br2B_hmin_false {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)}
    {h_min : ℕ} (hhmin_I : h_min ∈ Finset.Icc 3 (D - 1))
    (hhmin_lt : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) 0) h_min <
      layerW (shiftFam n m d S 0) h_min)
    (hWhmin_ge : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m d S 0) (D + 1) ≤ layerW (shiftFam n m d S 0) h_min)
    (hnoChit : layerW (shiftFam n m d S 0) h_min ≤
      max (countGe a_top h_min + b_top.length - 1) (countGe a_top (h_min - 1) + countGe b_top 2 - 1))
    (hbr2B : countGe a_top h_min + b_top.length - 1 < countGe a_top (h_min - 1) + countGe b_top 2 - 1) :
    False := by
  set F := shiftFam n m d S 0
  set w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
  set Δ := w_tot + X.card
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0
  set W := layerW F (D + 1)
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_v : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_v : IsValidSeq b_top := (hF_val _ hmem).2
  have hw_eq : (Ks.map (fun K => K.card / 2)).sum = w_tot := by
    congr 1; exact List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega
  have hcaD_pos : 1 ≤ countGe a_top D :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe ha_v.2.2 (isValidSeq_length_pos ha_v) D).mp (by omega))
  have hcb2_pos : 1 ≤ countGe b_top 2 :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe hb_v.2.2 (isValidSeq_length_pos hb_v) 2).mp (by omega))
  have hWtop_ge : countGe a_top D + countGe b_top 2 - 1 ≤ W :=
    (shiftFam_layerW_upper_k0 (by omega) hn hm hS hmem haD hb2).2.2.2
  have hcb2_le_W : countGe b_top 2 ≤ W := by omega
  rw [max_eq_right (le_of_lt hbr2B)] at hnoChit
  have hhmin_I' := Finset.mem_Icc.mp hhmin_I
  have hca_le_Δ : countGe a_top (h_min - 1) ≤ Δ := by
    by_contra hgt; push Not at hgt
    have hΔA : Δ ∈ achievableSet Ks X := mem_achievableSet_iff.mpr
      ⟨Ks.toFinset, Finset.Subset.rfl, X.card, le_rfl, by rw [List.sum_toFinset _ hnd, hw_eq]⟩
    have hdrop := layerW_drop_of_achievable_k0 hn hm hS hmem hnd
      (fun K hK => (hcomp K hK).hodd) hΔA (h := h_min) (u := h_min - 1) (v := 2)
      (by omega) (by omega) hgt (by change Δ - Δ < countGe b_top 2; omega)
    change countGe a_top (h_min - 1) + countGe b_top 2 - 1 ≤ Δ + layerW F' h_min at hdrop
    omega
  omega
lemma chit_all_u1_big_close {N D : ℕ} (hD : 4 ≤ D)
    {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hK2 : 2 ≤ Ks.length) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hWtop_2e : D * layerW (shiftFam n m d S 0) (D + 1) ≤
      2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    {X : Finset (Fin N)} {Us : ℕ → Finset (Fin N)}
    (hUdeg3 : ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us 3)).degree w ≤ 2)
    {K_max : Finset (Fin N)} (hKm : K_max ∈ Ks) (hKmax : ∀ K ∈ Ks, K.card / 2 ≤ K_max.card / 2)
    {h_min : ℕ} (hhmin_I : h_min ∈ Finset.Icc 3 (D - 1))
    (hW2 : 2 ≤ layerW (shiftFam n m d S 0) (D + 1))
    (hA_lb : (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum +
      (∑ h ∈ Finset.Icc h_min (D - 1), (Us h).card) + X.card + 2 ≤
      (∑ h ∈ (Finset.Icc h_min (D - 1)).filter
        (fun h => (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card < layerW (shiftFam n m d S 0) h),
        (layerW (shiftFam n m d S 0) h -
          ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))) +
      layerW (shiftFam n m d S 0) (D + 1))
    (hu1_big : ∀ h ∈ (Finset.Icc h_min (D - 1)).filter
        (fun h => (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card < layerW (shiftFam n m d S 0) h),
      layerW (shiftFam n m d S 0) h + 1 ≤
        ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) + (Us h).card ∨
      ∃ x ∈ S, ∃ W_blue : ℕ,
        (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0 ∧
        1 ≤ countGe (m.drop (d - x)) h ∧
        layerW (shiftFam n m d S 0) h ≤ (n.drop x).length + countGe (m.drop (d - x)) h - 1 ∧
        K_max.card + bdryDef G D K_max < (h + 1) * countGe (m.drop (d - x)) h ∧
        K_max.card / 2 ≤ W_blue ∧
        (h + 1) * countGe (m.drop (d - x)) h ≤ 4 * W_blue + 2 * D - 2 ∧
        layerW (shiftFam n m d S 0) h -
          ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) ≤
          (Us h).card + (countGe (m.drop (d - x)) h - 1 - W_blue)) :
    False := by
  set F := shiftFam n m d S 0
  set w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
  set e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
  set Δ := w_tot + X.card
  set W := layerW F (D + 1)
  set I_pos := (Finset.Icc h_min (D - 1)).filter (fun h => Δ < layerW F h)
  set S_peel := ∑ h ∈ Finset.Icc h_min (D - 1), (Us h).card
  set A_pos := ∑ h ∈ I_pos, (layerW F h - Δ)
  have hKmD : D ≤ 2 * (K_max.card / 2) := oddDegDComp_two_mul_w_ge_D (hcomp K_max hKm)
  let errOf (h : ℕ) : ℕ :=
    if h ∈ I_pos then (layerW F h - Δ) - (Us h).card else 0
  have herr_I : ∀ h ∈ I_pos, layerW F h - Δ ≤ (Us h).card + errOf h := fun h hh => by
    dsimp only [errOf]; rw [if_pos hh]; omega
  have herr_ge7 : ∀ h, 7 ≤ h → errOf h = 0 := fun h hh7 => by
    dsimp only [errOf]
    split_ifs with hhI
    · rcases hu1_big h hhI with hneg | ⟨x, _, W_blue, _, _, _, _, hKm_Wb, hbud, hle⟩
      · omega
      · have hWbD : D ≤ 2 * W_blue := by omega
        have h7 := (chit_no2T_err_bounds hD (by omega : 3 ≤ h) hWbD hbud).2.2.2.2 hh7
        omega
    · rfl
  have herr_3 : errOf 3 ≤ (D - 3) / 2 := by
    dsimp only [errOf]; split_ifs with hhI
    · rcases hu1_big 3 hhI with hneg | ⟨x, _, W_blue, _, _, _, _, hKm_Wb, hbud, hle⟩
      · omega
      · have h3 := (chit_no2T_err_bounds hD (by omega : 3 ≤ 3) (by omega) hbud).1 rfl
        omega
    · omega
  have herr_4 : 10 * errOf 4 ≤ 3 * D - 14 := by
    dsimp only [errOf]; split_ifs with hhI
    · rcases hu1_big 4 hhI with hneg | ⟨x, _, W_blue, _, _, _, _, hKm_Wb, hbud, hle⟩
      · omega
      · have h4 := (chit_no2T_err_bounds hD (by omega : 3 ≤ 4) (by omega) hbud).2.1 rfl
        omega
    · omega
  have herr_5 : 6 * errOf 5 ≤ D - 8 := by
    dsimp only [errOf]; split_ifs with hhI
    · rcases hu1_big 5 hhI with hneg | ⟨x, _, W_blue, _, _, _, _, hKm_Wb, hbud, hle⟩
      · omega
      · have h5 := (chit_no2T_err_bounds hD (by omega : 3 ≤ 5) (by omega) hbud).2.2.1 rfl
        omega
    · omega
  have herr_6 : 14 * errOf 6 ≤ D - 18 := by
    dsimp only [errOf]; split_ifs with hhI
    · rcases hu1_big 6 hhI with hneg | ⟨x, _, W_blue, _, _, _, _, hKm_Wb, hbud, hle⟩
      · omega
      · have h6 := (chit_no2T_err_bounds hD (by omega : 3 ≤ 6) (by omega) hbud).2.2.2.1 rfl
        omega
    · omega
  have hI_sub : I_pos ⊆ Finset.Icc h_min (D - 1) := Finset.filter_subset ..
  have hhmin_I' := Finset.mem_Icc.mp hhmin_I
  have hA_sum : A_pos ≤ S_peel + (errOf 3 + errOf 4 + errOf 5 + errOf 6) := by
    have h1 : A_pos ≤ ∑ h ∈ I_pos, ((Us h).card + errOf h) := Finset.sum_le_sum herr_I
    rw [Finset.sum_add_distrib] at h1
    have hS1 : ∑ h ∈ I_pos, (Us h).card ≤ S_peel :=
      Finset.sum_le_sum_of_subset hI_sub
    have hsub_36 : ∀ h ∈ I_pos, errOf h ≠ 0 → h ∈ ({3, 4, 5, 6} : Finset ℕ) := fun h hhI hne => by
      have hhI' := Finset.mem_Icc.mp (hI_sub hhI)
      have hlt7 : h < 7 := by by_contra hge; push Not at hge; exact hne (herr_ge7 h hge)
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hS2 : ∑ h ∈ I_pos, errOf h ≤ ∑ h ∈ ({3, 4, 5, 6} : Finset ℕ), errOf h := by
      rw [← Finset.sum_filter_ne_zero (s := I_pos)]
      exact Finset.sum_le_sum_of_subset (fun h hh => hsub_36 h (Finset.mem_filter.mp hh).1 (Finset.mem_filter.mp hh).2)
    have h3456 : ∑ h ∈ ({3, 4, 5, 6} : Finset ℕ), errOf h =
        errOf 3 + errOf 4 + errOf 5 + errOf 6 := by
      rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_pair (by omega)]; ring
    omega
  have herr_lb : e_const + X.card + 2 ≤ errOf 3 + errOf 4 + errOf 5 + errOf 6 + W := by
    change e_const + S_peel + X.card + 2 ≤ A_pos + W at hA_lb
    omega
  by_cases hW3 : 3 ≤ W
  · have hW3_ub := chit_no2T_err_sum_W3 hD hW3 hWtop_2e herr_3 herr_4 herr_5 herr_6
    omega
  · have hW_eq2 : W = 2 := by omega
    have hDe : D ≤ e_const := by
      change D * W ≤ 2 * e_const at hWtop_2e
      rw [hW_eq2] at hWtop_2e; omega
    by_cases he3_0 : errOf 3 = 0
    · have hW2 := (chit_no2T_err_sum_W2_drop hD herr_3 herr_4 herr_5 herr_6).1
      omega
    · by_cases he6_0 : errOf 6 = 0
      · have hW2 := (chit_no2T_err_sum_W2_drop hD herr_3 herr_4 herr_5 herr_6).2.1
        omega
      · have h3I : 3 ∈ I_pos := by
          by_contra hnot; dsimp only [errOf] at he3_0; rw [if_neg hnot] at he3_0; exact he3_0 rfl
        have h6I : 6 ∈ I_pos := by
          by_contra hnot; dsimp only [errOf] at he6_0; rw [if_neg hnot] at he6_0; exact he6_0 rfl
        have hD7 : 7 ≤ D := by have := (Finset.mem_Icc.mp (hI_sub h6I)).2; omega
        rcases hu1_big 3 h3I with hneg | ⟨x₃, hx₃S, W_b3, hpx₃, hcv3, hW3_le, hbig3, _, _, hle3⟩
        · dsimp only [errOf] at he3_0; rw [if_pos h3I] at he3_0; omega
        rcases hu1_big 6 h6I with hneg | ⟨x₆, hx₆S, W_b6, hpx₆, _, _, _, hKm_Wb6, _, hle6⟩
        · dsimp only [errOf] at he6_0; rw [if_pos h6I] at he6_0; omega
        have he6_pos : 1 ≤ errOf 6 := Nat.pos_of_ne_zero he6_0
        have hcv6_big : K_max.card / 2 + 2 ≤ countGe (m.drop (d - x₆)) 6 := by
          dsimp only [errOf] at he6_pos; rw [if_pos h6I] at he6_pos; omega
        have h36 := chit_h3_h6_deg_pack_bound hD7 hdeg hn hm hS hG hnd hdisj hK2 hcomp hUdeg3
          hKm hKmax hx₃S hx₆S hpx₃ hpx₆ hW3_le hcv3 hbig3 hcv6_big
        have he3_eq : errOf 3 = layerW F 3 - Δ - (Us 3).card := by
          dsimp only [errOf]; rw [if_pos h3I]
        dsimp only at h36
        have h36' : 8 * errOf 3 ≤ 3 * D - 28 := by rw [he3_eq]; exact h36
        have hW2 := (chit_no2T_err_sum_W2_drop hD herr_3 herr_4 herr_5 herr_6).2.2 h36'
        omega
end Erdos561
end Mod306
section Mod307
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
def ChitHu1BigAt {N : ℕ} (D : ℕ) (G : SimpleGraph (Fin N)) (n m : List ℕ) (d : ℕ) (S : Finset ℕ)
    (Ks : List (Finset (Fin N))) (X : Finset (Fin N)) (Us : ℕ → Finset (Fin N))
    (K_max : Finset (Fin N)) (h : ℕ) : Prop :=
  layerW (shiftFam n m d S 0) h + 1 ≤
    ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) + (Us h).card ∨
  ∃ x ∈ S, ∃ W_blue : ℕ,
    (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0 ∧
    1 ≤ countGe (m.drop (d - x)) h ∧
    layerW (shiftFam n m d S 0) h ≤ (n.drop x).length + countGe (m.drop (d - x)) h - 1 ∧
    K_max.card + bdryDef G D K_max < (h + 1) * countGe (m.drop (d - x)) h ∧
    K_max.card / 2 ≤ W_blue ∧
    (h + 1) * countGe (m.drop (d - x)) h ≤ 4 * W_blue + 2 * D - 2 ∧
    layerW (shiftFam n m d S 0) h -
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) ≤
      (Us h).card + (countGe (m.drop (d - x)) h - 1 - W_blue)
lemma chit_u1_big_of_lt_budget_l3 {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hG : ArrowsFam G (shiftFam n m d S 0))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hK2 : 2 ≤ Ks.length) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)} {Us : ℕ → Finset (Fin N)}
    (hUdeg : ∀ v ∈ Finset.Icc 2 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us v)).degree w ≤ v - 1)
    {K_max : Finset (Fin N)} (hKm : K_max ∈ Ks) (hKmax : ∀ K ∈ Ks, K.card / 2 ≤ K_max.card / 2)
    {x h : ℕ} (hxS : x ∈ S) (hh : h ∈ Finset.Icc 3 (D - 1))
    (hpx : (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0)
    (hcb_pos : 1 ≤ countGe (m.drop (d - x)) h)
    (hWh_le : layerW (shiftFam n m d S 0) h ≤ (n.drop x).length + countGe (m.drop (d - x)) h - 1)
    (hbig : K_max.card + bdryDef G D K_max < (h + 1) * countGe (m.drop (d - x)) h) :
    ChitHu1BigAt D G n m d S Ks X Us K_max h := by
  have hh' := Finset.mem_Icc.mp hh
  have hF_val := isValidFam_shiftFam hn hm d S 0
  set a_x := n.drop x; set b_x := m.drop (d - x); set cb := countGe b_x h
  have ha_x : IsValidSeq a_x := (hF_val _ hpx).1
  have hb_x : IsValidSeq b_x := (hF_val _ hpx).2
  have hArr_x : Arrows G (starForestL a_x) (starForestL b_x) := hG _ hpx
  have hh_Icc_D : h ∈ Finset.Icc 2 D := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hw_eq : (Ks.map (fun K => K.card / 2)).sum = (Ks.map (fun K => (K.card - 1) / 2)).sum := by
    congr 1; exact List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega
  let Cand := Ks.toFinset.powerset.filter (fun S' =>
    K_max ∈ S' ∧ ∑ K ∈ S', (K.card + bdryDef G D K) < (h + 1) * cb)
  have hCand_ne : Cand.Nonempty := ⟨{K_max}, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr (List.mem_toFinset.mpr hKm)),
      Finset.mem_singleton_self K_max, by simpa using hbig⟩⟩
  obtain ⟨K_blue, hKb_mem, hKb_max⟩ :=
    Finset.exists_max_image Cand (fun S' => ∑ K ∈ S', (K.card + bdryDef G D K)) hCand_ne
  have hKb_f := Finset.mem_filter.mp hKb_mem
  have hKb_sub : K_blue ⊆ Ks.toFinset := Finset.mem_powerset.mp hKb_f.1
  have hKm_Kb : K_max ∈ K_blue := hKb_f.2.1
  have hbud_lt : ∑ K ∈ K_blue, (K.card + bdryDef G D K) < (h + 1) * cb := hKb_f.2.2
  by_cases hfull : K_blue = Ks.toFinset
  · left
    rw [hfull] at hbud_lt
    set B_tot := ∑ K ∈ Ks.toFinset, (K.card + bdryDef G D K); set b_K := B_tot / (h + 1)
    have hbK_lt_cb : b_K < cb := (Nat.div_lt_iff_lt_mul (by omega : 0 < h + 1)).mpr (by rwa [mul_comm])
    have hBtot_ub : B_tot + 2 ≤ 4 * (Ks.map (fun K => (K.card - 1) / 2)).sum := by
      have hsum1 : ∑ K ∈ Ks.toFinset, (K.card + bdryDef G D K + 1) ≤
          ∑ K ∈ Ks.toFinset, 4 * (K.card / 2) := Finset.sum_le_sum fun K hK => by
        have hK' := hcomp K (List.mem_toFinset.mp hK)
        have := oddDegDComp_budget_le (by omega) hK'; have := oddDegDComp_two_mul_w_ge_D hK'; omega
      have hsum_w : ∑ K ∈ Ks.toFinset, K.card / 2 = (Ks.map (fun K => (K.card - 1) / 2)).sum := by
        rw [List.sum_toFinset _ hnd, hw_eq]
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.mul_sum,
          hsum_w, List.toFinset_card_of_nodup hnd] at hsum1
      change B_tot + Ks.length ≤ _ at hsum1; omega
    have hbK_lt_w : b_K < (Ks.map (fun K => (K.card - 1) / 2)).sum := by
      have h1 : 4 * b_K ≤ (h + 1) * b_K := Nat.mul_le_mul_right b_K (by omega)
      have h2 : (h + 1) * b_K ≤ B_tot := Nat.mul_div_le B_tot (h + 1); omega
    set X_U := X ∪ Us h; set k_Y := min (cb - 1 - b_K) X_U.card
    obtain ⟨Y, hYXU, hYcard⟩ := Finset.exists_subset_card_eq (Nat.min_le_right (cb - 1 - b_K) X_U.card)
    set S_R := X_U \ Y
    let R : SimpleGraph (Fin N) :=
      { Adj := fun x y => G.Adj x y ∧ (x ∈ S_R ∨ y ∈ S_R)
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
        loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
    rcases hArr_x R (fun _ _ h => h.1) with ⟨⟨cA⟩⟩ | ⟨⟨cB⟩⟩
    · have hR_cov₁ : ∀ x y, R.Adj x y → (∃ K ∈ (∅ : Finset (Finset (Fin N))), x ∈ K ∧ y ∈ K) ∨
          x ∈ S_R ∨ y ∈ S_R ∨ x ∈ (∅ : Finset (Fin N)) ∨ y ∈ (∅ : Finset (Fin N)) ∨
          (⊥ : SimpleGraph (Fin N)).Adj x y := fun _ _ h => by
        rcases h.2 with hx | hy
        · exact Or.inr (Or.inl hx)
        · exact Or.inr (Or.inr (Or.inl hy))
      have hla := blue_starForest_le_starCover (Ks₂ := ∅) (X := S_R) (U₂ := ∅) (H₂ := ⊥) ha_x hR_cov₁ cA
      simp only [Finset.sum_empty, Finset.card_empty, SimpleGraph.edgeSet_bot, Set.ncard_empty,
        zero_add, add_zero] at hla
      have hSR_card : S_R.card = X_U.card - k_Y := by rw [Finset.card_sdiff_of_subset hYXU, hYcard]
      have hXU_le : X_U.card ≤ X.card + (Us h).card := Finset.card_union_le X (Us h)
      have hla_pos : 1 ≤ a_x.length := isValidSeq_length_pos ha_x
      dsimp only [k_Y, a_x, cb] at hSR_card hla hla_pos hWh_le ⊢; omega
    · exfalso
      have hBR_cov : ∀ x y, (G \ R).Adj x y → (∃ K ∈ Ks.toFinset, x ∈ K ∧ y ∈ K) ∨ x ∈ Y ∨ y ∈ Y ∨
          (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us h)).Adj x y := fun x y ⟨hGxy, hnotR⟩ => by
        by_cases hexK : ∃ K ∈ Ks, x ∈ K ∧ y ∈ K
        · obtain ⟨K, hKm', hxK, hyK⟩ := hexK; exact Or.inl ⟨K, List.mem_toFinset.mpr hKm', hxK, hyK⟩
        · have hGrem : (delIntEdgesList G Ks).Adj x y :=
            (delIntEdgesList_adj_iff_l3 G Ks x y).mpr ⟨hGxy, fun K hKm' hxy => hexK ⟨K, hKm', hxy⟩⟩
          by_cases hxY : x ∈ Y; · exact Or.inr (Or.inl hxY)
          by_cases hyY : y ∈ Y; · exact Or.inr (Or.inr (Or.inl hyY))
          have hxXU : x ∉ X_U := fun hx => hnotR ⟨hGxy, Or.inl (Finset.mem_sdiff.mpr ⟨hx, hxY⟩)⟩
          have hyXU : y ∉ X_U := fun hy => hnotR ⟨hGxy, Or.inr (Finset.mem_sdiff.mpr ⟨hy, hyY⟩)⟩
          rw [Finset.mem_union, not_or] at hxXU hyXU
          exact Or.inr (Or.inr (Or.inr ⟨⟨hGrem, hxXU.1, hyXU.1⟩, hxXU.2, hyXU.2⟩))
      have hcb_ub := star_pack_avoid_Y_bound_l3 (by omega : 2 ≤ h) hdisj hcomp (hUdeg h hh_Icc_D) hBR_cov cB
      rw [hYcard] at hcb_ub; change cb ≤ k_Y + b_K at hcb_ub; dsimp only [k_Y] at hcb_ub; omega
  · right
    have hcov := red_star_and_deg2_cover_of_deg_v_pack (by omega : 2 ≤ h) hnd hdisj hcomp
      (hUdeg h hh_Icc_D) ha_x hb_x hArr_x hKb_sub hbud_lt
    have hsum_sdiff : (∑ K ∈ Ks.toFinset \ K_blue, K.card / 2) + (∑ K ∈ K_blue, K.card / 2) =
        ∑ K ∈ Ks.toFinset, K.card / 2 := Finset.sum_sdiff hKb_sub
    rw [List.sum_toFinset _ hnd, hw_eq] at hsum_sdiff
    set W_blue := ∑ K ∈ K_blue, K.card / 2
    have hla : W_blue + a_x.length ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card + (Us h).card := by omega
    obtain ⟨K₀, hK₀_sdiff⟩ := Finset.sdiff_nonempty.mpr fun hsub => hfull (Finset.Subset.antisymm hKb_sub hsub)
    have hK₀_Ks : K₀ ∈ Ks.toFinset := (Finset.mem_sdiff.mp hK₀_sdiff).1
    have hK₀_not : K₀ ∉ K_blue := (Finset.mem_sdiff.mp hK₀_sdiff).2
    have hK₀_comp : OddDegDComp G D K₀ := hcomp K₀ (List.mem_toFinset.mp hK₀_Ks)
    have hbud_ge : (h + 1) * cb ≤ ∑ K ∈ insert K₀ K_blue, (K.card + bdryDef G D K) := by
      by_contra hlt; push Not at hlt
      have hle := hKb_max (insert K₀ K_blue) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.insert_subset_iff.mpr ⟨hK₀_Ks, hKb_sub⟩), Finset.mem_insert_of_mem hKm_Kb, hlt⟩)
      rw [Finset.sum_insert hK₀_not] at hle; have := hK₀_comp.hge; omega
    set K_rest := K_blue.erase K_max; set W_rest := ∑ K ∈ K_rest, K.card / 2
    have hWb : W_blue = K_max.card / 2 + W_rest :=
      (Finset.add_sum_erase K_blue (fun K => K.card / 2) hKm_Kb).symm
    have hsplit_ins : ∑ K ∈ insert K₀ K_blue, (K.card + bdryDef G D K) =
        (K₀.card + bdryDef G D K₀) + (K_max.card + bdryDef G D K_max) +
          ∑ K ∈ K_rest, (K.card + bdryDef G D K) := by
      rw [Finset.sum_insert hK₀_not, ← Finset.add_sum_erase K_blue (fun K => K.card + bdryDef G D K) hKm_Kb]; ring
    have hK₀_bud := oddDegDComp_budget_le (by omega) hK₀_comp
    have hKm_bud := oddDegDComp_budget_le (by omega) (hcomp K_max hKm)
    have hrest_bud : ∑ K ∈ K_rest, (K.card + bdryDef G D K) ≤ 4 * W_rest := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun K hK => by
        have hKc := hcomp K (List.mem_toFinset.mp (hKb_sub (Finset.mem_of_mem_erase hK)))
        have := oddDegDComp_budget_le (by omega) hKc; have := oddDegDComp_two_mul_w_ge_D hKc; omega
    have hW_blue_ge_km : K_max.card / 2 ≤ W_blue :=
      Finset.single_le_sum (fun K _ => Nat.zero_le (K.card / 2)) hKm_Kb
    have hbud_4W : (h + 1) * cb ≤ 4 * W_blue + 2 * D - 2 := by
      have := hKmax K₀ (List.mem_toFinset.mp hK₀_Ks)
      have := oddDegDComp_two_mul_w_ge_D hK₀_comp
      have := oddDegDComp_two_mul_w_ge_D (hcomp K_max hKm)
      omega
    exact ⟨x, hxS, W_blue, hpx, hcb_pos, hWh_le, hbig, hW_blue_ge_km, hbud_4W, by
      dsimp only [a_x, b_x, cb] at hla hWh_le ⊢; omega⟩
lemma chit_u1_small_cb_all_x {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hK2 : 2 ≤ Ks.length) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)} {Us : ℕ → Finset (Fin N)}
    (hUdeg : ∀ v ∈ Finset.Icc 2 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us v)).degree w ≤ v - 1)
    {K_max : Finset (Fin N)} (hKm : K_max ∈ Ks) (hKmax : ∀ K ∈ Ks, K.card / 2 ≤ K_max.card / 2)
    {h₀ x₀ : ℕ} (hh₀ : h₀ ∈ Finset.Icc 3 (D - 1)) (hx₀S : x₀ ∈ S)
    (hpx₀ : (n.drop x₀, m.drop (d - x₀)) ∈ shiftFam n m d S 0)
    (hcb₀_pos : 1 ≤ countGe (m.drop (d - x₀)) h₀)
    (hWh₀_le : layerW (shiftFam n m d S 0) h₀ ≤ (n.drop x₀).length + countGe (m.drop (d - x₀)) h₀ - 1)
    (hnot_big : ¬ ChitHu1BigAt D G n m d S Ks X Us K_max h₀)
    {x : ℕ} (hxS : x ∈ S) (hpx : (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0) :
    (h₀ + 1) * countGe (m.drop (d - x)) h₀ ≤ K_max.card + bdryDef G D K_max := by
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have hx₀_d := hS x₀ hx₀S
  have hx_d := hS x hxS
  have hcb₀_bud : (h₀ + 1) * countGe (m.drop (d - x₀)) h₀ ≤ K_max.card + bdryDef G D K_max := by
    by_contra hgt; push Not at hgt
    exact hnot_big (chit_u1_big_of_lt_budget_l3 hD hn hm hG hnd hdisj hK2 hcomp hUdeg hKm hKmax
      hx₀S hh₀ hpx₀ hcb₀_pos hWh₀_le hgt)
  by_cases hle : x ≤ x₀
  · have hdrop : (m.drop (d - x₀)).drop (x₀ - x) = m.drop (d - x) := by
      rw [List.drop_drop, show (d - x₀) + (x₀ - x) = d - x by omega]
    have hcb_le : countGe (m.drop (d - x)) h₀ ≤ countGe (m.drop (d - x₀)) h₀ := by
      rw [← hdrop, ns_countGe_drop_antitone (hF_val _ hpx₀).2.2.2 (x₀ - x) h₀]
      exact Nat.sub_le _ _
    exact le_trans (Nat.mul_le_mul_left (h₀ + 1) hcb_le) hcb₀_bud
  · push Not at hle
    have hdrop : (m.drop (d - x)).drop (x - x₀) = m.drop (d - x₀) := by
      rw [List.drop_drop, show (d - x) + (x - x₀) = d - x₀ by omega]
    have hcb_eq : countGe (m.drop (d - x₀)) h₀ = countGe (m.drop (d - x)) h₀ - (x - x₀) := by
      rw [← hdrop]
      exact ns_countGe_drop_antitone (hF_val _ hpx).2.2.2 (x - x₀) h₀
    have ha_x : (n.drop x).length = n.length - x := List.length_drop
    have ha_x₀ : (n.drop x₀).length = n.length - x₀ := List.length_drop
    have ha_pos : 1 ≤ (n.drop x).length := isValidSeq_length_pos (hF_val _ hpx).1
    have hcb_pos : 1 ≤ countGe (m.drop (d - x)) h₀ := by omega
    have hWh₀_x : layerW (shiftFam n m d S 0) h₀ ≤ (n.drop x).length + countGe (m.drop (d - x)) h₀ - 1 := by
      omega
    by_contra hgt; push Not at hgt
    exact hnot_big (chit_u1_big_of_lt_budget_l3 hD hn hm hG hnd hdisj hK2 hcomp hUdeg hKm hKmax
      hxS hh₀ hpx hcb_pos hWh₀_x hgt)
lemma chit_u1_forbids_a_le_er {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hK2 : 2 ≤ Ks.length) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)} {Us : ℕ → Finset (Fin N)}
    (hUdeg : ∀ v ∈ Finset.Icc 2 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us v)).degree w ≤ v - 1)
    {K_max : Finset (Fin N)} (hKm : K_max ∈ Ks) (hKmax : ∀ K ∈ Ks, K.card / 2 ≤ K_max.card / 2)
    {h₀ x₀ : ℕ} (hh₀ : h₀ ∈ Finset.Icc 3 (D - 1)) (hx₀S : x₀ ∈ S)
    (hpx₀ : (n.drop x₀, m.drop (d - x₀)) ∈ shiftFam n m d S 0)
    (hcb₀_pos : 1 ≤ countGe (m.drop (d - x₀)) h₀)
    (hWh₀_le : layerW (shiftFam n m d S 0) h₀ ≤ (n.drop x₀).length + countGe (m.drop (d - x₀)) h₀ - 1)
    (hWh₀_gt : (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card < layerW (shiftFam n m d S 0) h₀)
    (hnot_big : ¬ ChitHu1BigAt D G n m d S Ks X Us K_max h₀)
    {x : ℕ} (hxS : x ∈ S) (hpx : (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0) :
    ((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card + 1 ≤ (n.drop x).length := by
  have hh₀' := Finset.mem_Icc.mp hh₀
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have hKm_c := hcomp K_max hKm
  have hKm_odd := oddDegDComp_card_eq hKm_c
  have hKmD := oddDegDComp_two_mul_w_ge_D hKm_c
  have hKm_bud := oddDegDComp_budget_le (by omega) hKm_c
  have hsum_er : (Ks.map (fun K => (K.card - 1) / 2)).sum =
      (K_max.card - 1) / 2 + ((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum := by
    simpa [List.map_cons, List.sum_cons] using
      ((List.perm_cons_erase hKm).map (fun K => (K.card - 1) / 2)).sum_eq
  have hcb₀_bud := chit_u1_small_cb_all_x hD hn hm hS hG hnd hdisj hK2 hcomp hUdeg hKm hKmax
    hh₀ hx₀S hpx₀ hcb₀_pos hWh₀_le hnot_big hx₀S hpx₀
  have hcbx_bud := chit_u1_small_cb_all_x hD hn hm hS hG hnd hdisj hK2 hcomp hUdeg hKm hKmax
    hh₀ hx₀S hpx₀ hcb₀_pos hWh₀_le hnot_big hxS hpx
  have hcb₀_lt : countGe (m.drop (d - x₀)) h₀ ≤ K_max.card / 2 - 1 := by
    have h4 : 4 * countGe (m.drop (d - x₀)) h₀ ≤ (h₀ + 1) * countGe (m.drop (d - x₀)) h₀ :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hcbx_lt : countGe (m.drop (d - x)) h₀ ≤ K_max.card / 2 - 1 := by
    have h4 : 4 * countGe (m.drop (d - x)) h₀ ≤ (h₀ + 1) * countGe (m.drop (d - x)) h₀ :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  by_contra hle; push Not at hle
  have ha_x : (n.drop x).length = n.length - x := List.length_drop
  have ha_x₀ : (n.drop x₀).length = n.length - x₀ := List.length_drop
  have ha_x_pos : 1 ≤ (n.drop x).length := isValidSeq_length_pos (hF_val _ hpx).1
  have ha_x₀_gt : (n.drop x).length < (n.drop x₀).length := by omega
  have hx₀_lt : x₀ < x := by omega
  have hxd := hS x hxS
  have hx₀d := hS x₀ hx₀S
  have hdrop : (m.drop (d - x)).drop (x - x₀) = m.drop (d - x₀) := by
    rw [List.drop_drop, show (d - x) + (x - x₀) = d - x₀ by omega]
  have hcb_eq : countGe (m.drop (d - x₀)) h₀ = countGe (m.drop (d - x)) h₀ - (x - x₀) := by
    rw [← hdrop]
    exact ns_countGe_drop_antitone (hF_val _ hpx).2.2.2 (x - x₀) h₀
  omega
lemma star_pack_single_Kmax_vertex_sum {N D h₁ : ℕ} (hh₁ : 2 ≤ h₁)
    {G R : SimpleGraph (Fin N)}
    {Ks : List (Finset (Fin N))} (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {K_max : Finset (Fin N)} (hKm : K_max ∈ Ks)
    {X U : Finset (Fin N)}
    (hdeg_U : ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U).degree w ≤ h₁ - 1)
    (hR_cov : ∀ x y, R.Adj x y → (x ∈ K_max ∧ y ∈ K_max) ∨
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U).Adj x y)
    {b : List ℕ} (c : (starForestL b).Copy R) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin b.length => h₁ ≤ b[i]), (b[i] + 1) ≤
      K_max.card + bdryDef G D K_max := by
  have cover : ∀ x y, R.Adj x y →
      (∃ K ∈ ({K_max} : Finset _), x ∈ K ∧ y ∈ K) ∨
        (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U).Adj x y := by
    simpa only [Finset.mem_singleton, exists_eq_left] using hR_cov
  simpa using star_pack_selected_sum_le hh₁ hcomp
    (K_in := {K_max}) (by simpa using hKm) (by simp)
    ((deleteVertsEdges_le _ _).trans (deleteVertsEdges_le _ _)) hdeg_U cover c
lemma chit_Iu1_with_extra_x_budget_le {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hK2 : 2 ≤ Ks.length) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)} {Us : ℕ → Finset (Fin N)}
    (hUdeg : ∀ v ∈ Finset.Icc 2 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us v)).degree w ≤ v - 1)
    {K_max : Finset (Fin N)} (hKm : K_max ∈ Ks) (hKmax : ∀ K ∈ Ks, K.card / 2 ≤ K_max.card / 2)
    {I_u1 : Finset ℕ} (hIu1_sub : I_u1 ⊆ Finset.Icc 3 (D - 1)) (hIu1_ne : I_u1.Nonempty)
    (hIu1_spec : ∀ h ∈ I_u1,
      ¬ ChitHu1BigAt D G n m d S Ks X Us K_max h ∧
      ∃ x ∈ S, (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0 ∧
        1 ≤ countGe (m.drop (d - x)) h ∧
        layerW (shiftFam n m d S 0) h ≤ (n.drop x).length + countGe (m.drop (d - x)) h - 1)
    {x_extra : ℕ} (hx_extra_S : x_extra ∈ S)
    (hpx_extra : (n.drop x_extra, m.drop (d - x_extra)) ∈ shiftFam n m d S 0) :
    let F := shiftFam n m d S 0
    let h₁ := I_u1.min' hIu1_ne
    ∃ x_all ∈ S,
      x_extra ≤ x_all ∧
      (n.drop x_all, m.drop (d - x_all)) ∈ F ∧
      (∀ h ∈ I_u1, 1 ≤ countGe (m.drop (d - x_all)) h ∧
        layerW F h ≤ (n.drop x_all).length + countGe (m.drop (d - x_all)) h - 1 ∧
        (h + 1) * countGe (m.drop (d - x_all)) h ≤ K_max.card + bdryDef G D K_max) ∧
      h₁ * countGe (m.drop (d - x_all)) h₁ + ∑ h ∈ I_u1, countGe (m.drop (d - x_all)) h ≤
        K_max.card + bdryDef G D K_max := by
  intro F h₁
  have hh₁_mem : h₁ ∈ I_u1 := Finset.min'_mem I_u1 hIu1_ne
  have hh₁_I := Finset.mem_Icc.mp (hIu1_sub hh₁_mem)
  have hF_val := isValidFam_shiftFam hn hm d S 0
  choose xof hxofS hxofp hxofcb hxofW using fun (h : {h // h ∈ I_u1}) => (hIu1_spec h.1 h.2).2
  let shifts := S.filter fun x => (n.drop x, m.drop (d-x)) ∈ F
  have extra : x_extra ∈ shifts := Finset.mem_filter.mpr ⟨hx_extra_S, hpx_extra⟩
  have nonempty : shifts.Nonempty := ⟨x_extra, extra⟩
  let x_max := shifts.max' nonempty
  obtain ⟨hx_max_S, hpx_max⟩ := Finset.mem_filter.mp (Finset.max'_mem shifts nonempty)
  have hx_max_d := hS x_max hx_max_S
  have ha_max_v : IsValidSeq (n.drop x_max) := (hF_val _ hpx_max).1
  have hb_max_v : IsValidSeq (m.drop (d - x_max)) := (hF_val _ hpx_max).2
  have hprops : ∀ h ∈ I_u1, 1 ≤ countGe (m.drop (d - x_max)) h ∧
      layerW F h ≤ (n.drop x_max).length + countGe (m.drop (d - x_max)) h - 1 ∧
      (h + 1) * countGe (m.drop (d - x_max)) h ≤ K_max.card + bdryDef G D K_max := by
    intro h hh
    have hxh_le : xof ⟨h, hh⟩ ≤ x_max :=
      Finset.le_max' shifts _ (Finset.mem_filter.mpr ⟨hxofS ⟨h, hh⟩, hxofp ⟨h, hh⟩⟩)
    have hxh_d := hS _ (hxofS ⟨h, hh⟩)
    have hdrop : (m.drop (d - x_max)).drop (x_max - xof ⟨h, hh⟩) = m.drop (d - xof ⟨h, hh⟩) := by
      rw [List.drop_drop, show (d - x_max) + (x_max - xof ⟨h, hh⟩) = d - xof ⟨h, hh⟩ by omega]
    have hcb_eq : countGe (m.drop (d - xof ⟨h, hh⟩)) h =
        countGe (m.drop (d - x_max)) h - (x_max - xof ⟨h, hh⟩) := by
      rw [← hdrop]; exact ns_countGe_drop_antitone hb_max_v.2.2 (x_max - xof ⟨h, hh⟩) h
    have ha_x : (n.drop x_max).length = n.length - x_max := List.length_drop
    have ha_h : (n.drop (xof ⟨h, hh⟩)).length = n.length - xof ⟨h, hh⟩ := List.length_drop
    have ha_pos : 1 ≤ (n.drop x_max).length := isValidSeq_length_pos ha_max_v
    have hcb_pos_h : 1 ≤ countGe (m.drop (d - xof ⟨h, hh⟩)) h := hxofcb ⟨h, hh⟩
    have hW_h : layerW F h ≤ (n.drop (xof ⟨h, hh⟩)).length + countGe (m.drop (d - xof ⟨h, hh⟩)) h - 1 :=
      hxofW ⟨h, hh⟩
    have hbud := chit_u1_small_cb_all_x hD hn hm hS hG hnd hdisj hK2 hcomp hUdeg hKm hKmax
      (hIu1_sub hh) (hxofS ⟨h, hh⟩) (hxofp ⟨h, hh⟩) hcb_pos_h hW_h (hIu1_spec h hh).1 hx_max_S hpx_max
    exact ⟨by omega, by omega, hbud⟩
  refine ⟨x_max, hx_max_S, Finset.le_max' shifts _ extra, hpx_max, hprops, ?_⟩
  set b_max := m.drop (d - x_max)
  have hsum_vtx : ∑ i ∈ Finset.univ.filter (fun i : Fin b_max.length => h₁ ≤ b_max[i]), (b_max[i] + 1) ≤
      K_max.card + bdryDef G D K_max := by
    by_contra hgt; push Not at hgt
    set Ks_er := Ks.erase K_max
    set X_U := X ∪ Us h₁
    let R : SimpleGraph (Fin N) :=
      { Adj := fun u v => G.Adj u v ∧ ((∃ K ∈ Ks_er, u ∈ K ∧ v ∈ K) ∨ u ∈ X_U ∨ v ∈ X_U)
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
          rcases h2 with ⟨K, hK, hu, hv⟩ | hu | hv
          · exact Or.inl ⟨K, hK, hv, hu⟩
          · exact Or.inr (Or.inr hu)
          · exact Or.inr (Or.inl hv)⟩⟩
        loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩ }
    rcases hG _ hpx_max R (fun _ _ h => h.1) with ⟨⟨cA⟩⟩ | ⟨⟨cB⟩⟩
    · have hR_cov : ∀ u v, R.Adj u v → (∃ K ∈ Ks_er.toFinset, u ∈ K ∧ v ∈ K) ∨
          u ∈ X ∨ v ∈ X ∨ u ∈ Us h₁ ∨ v ∈ Us h₁ ∨ (⊥ : SimpleGraph (Fin N)).Adj u v := fun _ _ h => by
        rcases h.2 with ⟨K, hK, hu, hv⟩ | hu | hv
        · exact Or.inl ⟨K, List.mem_toFinset.mpr hK, hu, hv⟩
        · rcases Finset.mem_union.mp hu with hx | hu'
          · exact Or.inr (Or.inl hx)
          · exact Or.inr (Or.inr (Or.inr (Or.inl hu')))
        · rcases Finset.mem_union.mp hv with hx | hv'
          · exact Or.inr (Or.inr (Or.inl hx))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hv'))))
      have hla := blue_starForest_le_starCover (Ks₂ := Ks_er.toFinset) (X := X) (U₂ := Us h₁)
        (H₂ := ⊥) ha_max_v hR_cov cA
      simp only [SimpleGraph.edgeSet_bot, Set.ncard_empty, add_zero] at hla
      have hw_er : ∑ K ∈ Ks_er.toFinset, K.card / 2 =
          (Ks_er.map (fun K => (K.card - 1) / 2)).sum := by
        rw [List.sum_toFinset _ (hnd.erase K_max)]
        congr 1; exact List.map_congr_left fun K hK => by
          have := oddDegDComp_card_eq (hcomp K (List.mem_of_mem_erase hK)); omega
      rw [hw_er] at hla
      have hsum_er : (Ks.map (fun K => (K.card - 1) / 2)).sum =
          (K_max.card - 1) / 2 + (Ks_er.map (fun K => (K.card - 1) / 2)).sum := by
        simpa [Ks_er, List.map_cons, List.sum_cons] using
          ((List.perm_cons_erase hKm).map (fun K => (K.card - 1) / 2)).sum_eq
      have hKm_c := hcomp K_max hKm
      have hKm_odd := oddDegDComp_card_eq hKm_c
      have hKmD := oddDegDComp_two_mul_w_ge_D hKm_c
      have hKm_bud := oddDegDComp_budget_le (by omega) hKm_c
      have h1_p := hprops h₁ hh₁_mem
      have hcb1_lt : countGe b_max h₁ ≤ K_max.card / 2 - 1 := by
        have h4 : 4 * countGe b_max h₁ ≤ (h₁ + 1) * countGe b_max h₁ :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      exact (hIu1_spec h₁ hh₁_mem).1 (Or.inl (by dsimp only [F, b_max] at h1_p hcb1_lt hla ⊢; omega))
    · have hB_cov : ∀ u v, (G \ R).Adj u v → (u ∈ K_max ∧ v ∈ K_max) ∨
          (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us h₁)).Adj u v := fun u v ⟨hGuv, hnotR⟩ => by
        by_cases hKm_uv : u ∈ K_max ∧ v ∈ K_max
        · exact Or.inl hKm_uv
        · right
          have hu_not : u ∉ X_U := fun hu => hnotR ⟨hGuv, Or.inr (Or.inl hu)⟩
          have hv_not : v ∉ X_U := fun hv => hnotR ⟨hGuv, Or.inr (Or.inr hv)⟩
          rw [Finset.mem_union, not_or] at hu_not hv_not
          refine ⟨⟨(delIntEdgesList_adj_iff_l3 G Ks u v).mpr ⟨hGuv, fun K hK huv => ?_⟩,
            hu_not.1, hv_not.1⟩, hu_not.2, hv_not.2⟩
          by_cases hEq : K = K_max
          · exact hKm_uv (hEq ▸ huv)
          · exact hnotR ⟨hGuv, Or.inl ⟨K, (List.mem_erase_of_ne hEq).mpr hK, huv⟩⟩
      have hpack := star_pack_single_Kmax_vertex_sum (by omega : 2 ≤ h₁) hcomp hKm
        (hUdeg h₁ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) (R := G \ R) hB_cov cB
      dsimp only [b_max] at hgt hpack
      omega
  have hsum_le_vtx : h₁ * countGe b_max h₁ + ∑ h ∈ I_u1, countGe b_max h ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin b_max.length => h₁ ≤ b_max[i]), (b_max[i] + 1) := by
    have h1 : ∑ h ∈ I_u1, countGe b_max h =
        ∑ i ∈ Finset.univ.filter (fun i : Fin b_max.length => h₁ ≤ b_max[i]),
          (I_u1.filter (fun h => h ≤ b_max[i])).card := by
      simp_rw [countGe_eq_card_fin, Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : h₁ ≤ b_max[i]
      · rw [if_pos hi]
      · rw [if_neg hi]
        refine Finset.sum_eq_zero fun h hh => ?_
        have hle := Finset.min'_le I_u1 h hh
        rw [if_neg (by omega)]
    rw [h1, countGe_eq_card_fin]
    have h2 : h₁ * (Finset.univ.filter (fun i : Fin b_max.length => h₁ ≤ b_max[i])).card =
        ∑ _i ∈ Finset.univ.filter (fun i : Fin b_max.length => h₁ ≤ b_max[i]), h₁ := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have hbi : h₁ ≤ b_max[i] := (Finset.mem_filter.mp hi).2
    have hsub : I_u1.filter (fun h => h ≤ b_max[i]) ⊆ Finset.Icc h₁ b_max[i] := fun h hh => by
      have hf := Finset.mem_filter.mp hh
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le I_u1 h hf.1, hf.2⟩
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hc
    omega
  exact le_trans hsum_le_vtx hsum_vtx
lemma chit_Iu1_vertex_budget_le {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hK2 : 2 ≤ Ks.length) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)} {Us : ℕ → Finset (Fin N)}
    (hUdeg : ∀ v ∈ Finset.Icc 2 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us v)).degree w ≤ v - 1)
    {K_max : Finset (Fin N)} (hKm : K_max ∈ Ks) (hKmax : ∀ K ∈ Ks, K.card / 2 ≤ K_max.card / 2)
    {I_u1 : Finset ℕ} (hIu1_sub : I_u1 ⊆ Finset.Icc 3 (D - 1)) (hIu1_ne : I_u1.Nonempty)
    (hIu1_spec : ∀ h ∈ I_u1,
      ¬ ChitHu1BigAt D G n m d S Ks X Us K_max h ∧
      ∃ x ∈ S, (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0 ∧
        1 ≤ countGe (m.drop (d - x)) h ∧
        layerW (shiftFam n m d S 0) h ≤ (n.drop x).length + countGe (m.drop (d - x)) h - 1) :
    let F := shiftFam n m d S 0
    let h₁ := I_u1.min' hIu1_ne
    ∃ x_max ∈ S,
      (n.drop x_max, m.drop (d - x_max)) ∈ F ∧
      (∀ h ∈ I_u1, 1 ≤ countGe (m.drop (d - x_max)) h ∧
        layerW F h ≤ (n.drop x_max).length + countGe (m.drop (d - x_max)) h - 1 ∧
        (h + 1) * countGe (m.drop (d - x_max)) h ≤ K_max.card + bdryDef G D K_max) ∧
      h₁ * countGe (m.drop (d - x_max)) h₁ + ∑ h ∈ I_u1, countGe (m.drop (d - x_max)) h ≤
        K_max.card + bdryDef G D K_max := by
  obtain ⟨x, hx, pair, _⟩ := (hIu1_spec hIu1_ne.choose hIu1_ne.choose_spec).2
  obtain ⟨z, hz, _, hzPair, bounds⟩ := chit_Iu1_with_extra_x_budget_le hD hn hm hS hG hnd hdisj
    hK2 hcomp hUdeg hKm hKmax hIu1_sub hIu1_ne hIu1_spec hx pair
  exact ⟨z, hz, hzPair, bounds⟩
end Erdos561
end Mod307
section Mod308
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma chit_Ibig_err_zero_of_ge_u1 {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hK2 : 2 ≤ Ks.length) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)} {Us : ℕ → Finset (Fin N)}
    (hUdeg : ∀ v ∈ Finset.Icc 2 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us v)).degree w ≤ v - 1)
    {K_max : Finset (Fin N)} (hKm : K_max ∈ Ks) (hKmax : ∀ K ∈ Ks, K.card / 2 ≤ K_max.card / 2)
    {h₁ x₁ : ℕ} (hh₁ : h₁ ∈ Finset.Icc 3 (D - 1)) (hx₁S : x₁ ∈ S)
    (hpx₁ : (n.drop x₁, m.drop (d - x₁)) ∈ shiftFam n m d S 0)
    (hcb₁_pos : 1 ≤ countGe (m.drop (d - x₁)) h₁)
    (hWh₁_le : layerW (shiftFam n m d S 0) h₁ ≤ (n.drop x₁).length + countGe (m.drop (d - x₁)) h₁ - 1)
    (hnot_big₁ : ¬ ChitHu1BigAt D G n m d S Ks X Us K_max h₁)
    {h : ℕ} (hh_ge : h₁ ≤ h)
    (hbig_h : ChitHu1BigAt D G n m d S Ks X Us K_max h) :
    (layerW (shiftFam n m d S 0) h -
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)) - (Us h).card = 0 := by
  rcases hbig_h with hle | ⟨x, hxS, W_blue, hpx, _, _, _, hKm_Wb, _, hWh_err⟩
  · omega
  · have hh₁' := Finset.mem_Icc.mp hh₁
    have hbud := chit_u1_small_cb_all_x hD hn hm hS hG hnd hdisj hK2 hcomp hUdeg hKm hKmax
      hh₁ hx₁S hpx₁ hcb₁_pos hWh₁_le hnot_big₁ hxS hpx
    have hcb_le : countGe (m.drop (d - x)) h ≤ countGe (m.drop (d - x)) h₁ :=
      ns_countGe_antitone _ hh_ge
    have h4 : 4 * countGe (m.drop (d - x)) h ≤ (h₁ + 1) * countGe (m.drop (d - x)) h₁ :=
      le_trans (Nat.mul_le_mul_right _ (by omega : 4 ≤ h₁ + 1))
        (Nat.mul_le_mul_left (h₁ + 1) hcb_le)
    have hKm_c := hcomp K_max hKm
    have hKm_odd := oddDegDComp_card_eq hKm_c
    have hKmD := oddDegDComp_two_mul_w_ge_D hKm_c
    have hKm_b := hKm_c.hb_le
    omega
lemma chit_vD_lt_h1_split_Us_budget {N D : ℕ} {G : SimpleGraph (Fin N)}
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {K_max : Finset (Fin N)} (hKm : K_max ∈ Ks)
    {X : Finset (Fin N)} {Us : ℕ → Finset (Fin N)}
    (hUdeg : ∀ v ∈ Finset.Icc 2 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us v)).degree w ≤ v - 1)
    {I_u1 : Finset ℕ} (hIu1_sub : I_u1 ⊆ Finset.Icc 3 (D - 1)) (hIu1_ne : I_u1.Nonempty)
    {v_D : ℕ} (hvD3 : 3 ≤ v_D) (hvD_lt : v_D < I_u1.min' hIu1_ne)
    (hUs_sub : Us (I_u1.min' hIu1_ne) ⊆ Us v_D)
    {a_all b_all : List ℕ} (ha : IsValidSeq a_all)
    (hArr : Arrows G (starForestL a_all) (starForestL b_all))
    (ha_gt : ((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card +
      (Us (I_u1.min' hIu1_ne)).card + 1 ≤ a_all.length) :
    let Δ_er := ((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card
    (v_D + 1) * (countGe b_all v_D - (Δ_er + (Us v_D).card + 1 - a_all.length)) +
      (∑ h ∈ I_u1, countGe b_all h) ≤ K_max.card + bdryDef G D K_max := by
  intro Δ_er
  set h₁ := I_u1.min' hIu1_ne
  have hh₁_I := Finset.mem_Icc.mp (hIu1_sub (Finset.min'_mem I_u1 hIu1_ne))
  set Ks_er := Ks.erase K_max
  set k_need := a_all.length - 1 - Δ_er
  set k_extra := min ((Us v_D) \ (Us h₁)).card (k_need - (Us h₁).card)
  obtain ⟨U_ex, hUex_sub, hUex_card⟩ :=
    Finset.exists_subset_card_eq (Nat.min_le_left ((Us v_D) \ (Us h₁)).card (k_need - (Us h₁).card))
  set U_R := Us h₁ ∪ U_ex
  set U_B := Us v_D \ U_R
  have hdisj_ex : Disjoint (Us h₁) U_ex :=
    Disjoint.mono_right hUex_sub Finset.disjoint_sdiff
  have hUR_sub : U_R ⊆ Us v_D :=
    Finset.union_subset hUs_sub (Finset.Subset.trans hUex_sub Finset.sdiff_subset)
  have hUR_card : U_R.card = min (Us v_D).card k_need := by
    have h1 : U_R.card = (Us h₁).card + k_extra := by
      rw [Finset.card_union_of_disjoint hdisj_ex, hUex_card]
    have h2 : ((Us v_D) \ (Us h₁)).card = (Us v_D).card - (Us h₁).card :=
      Finset.card_sdiff_of_subset hUs_sub
    have h3 : (Us h₁).card ≤ (Us v_D).card := Finset.card_le_card hUs_sub
    dsimp only [k_extra, k_need, Δ_er, Ks_er] at h1 h2 ha_gt ⊢
    omega
  have hUB_card : U_B.card = Δ_er + (Us v_D).card + 1 - a_all.length := by
    have h1 : U_B.card = (Us v_D).card - U_R.card := Finset.card_sdiff_of_subset hUR_sub
    dsimp only [k_need, Δ_er, Ks_er] at hUR_card ha_gt h1 ⊢
    omega
  set X_U := X ∪ U_R
  let R : SimpleGraph (Fin N) :=
    { Adj := fun u v => G.Adj u v ∧ ((∃ K ∈ Ks_er, u ∈ K ∧ v ∈ K) ∨ u ∈ X_U ∨ v ∈ X_U)
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
        rcases h2 with ⟨K, hK, hu, hv⟩ | hu | hv
        · exact Or.inl ⟨K, hK, hv, hu⟩
        · exact Or.inr (Or.inr hu)
        · exact Or.inr (Or.inl hv)⟩⟩
      loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩ }
  rcases hArr R (fun _ _ h => h.1) with ⟨⟨cA⟩⟩ | ⟨⟨cB⟩⟩
  · exfalso
    have hR_cov : ∀ u v, R.Adj u v → (∃ K ∈ Ks_er.toFinset, u ∈ K ∧ v ∈ K) ∨
        u ∈ X ∨ v ∈ X ∨ u ∈ U_R ∨ v ∈ U_R ∨ (⊥ : SimpleGraph (Fin N)).Adj u v := fun _ _ h => by
      rcases h.2 with ⟨K, hK, hu, hv⟩ | hu | hv
      · exact Or.inl ⟨K, List.mem_toFinset.mpr hK, hu, hv⟩
      · rcases Finset.mem_union.mp hu with hx | hu'
        · exact Or.inr (Or.inl hx)
        · exact Or.inr (Or.inr (Or.inr (Or.inl hu')))
      · rcases Finset.mem_union.mp hv with hx | hv'
        · exact Or.inr (Or.inr (Or.inl hx))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hv'))))
    have hla := blue_starForest_le_starCover (Ks₂ := Ks_er.toFinset) (X := X) (U₂ := U_R)
      (H₂ := ⊥) ha hR_cov cA
    simp only [SimpleGraph.edgeSet_bot, Set.ncard_empty, add_zero] at hla
    have hw_er : ∑ K ∈ Ks_er.toFinset, K.card / 2 =
        (Ks_er.map (fun K => (K.card - 1) / 2)).sum := by
      rw [List.sum_toFinset _ (hnd.erase K_max)]
      congr 1; exact List.map_congr_left fun K hK => by
        have := oddDegDComp_card_eq (hcomp K (List.mem_of_mem_erase hK)); omega
    rw [hw_er] at hla
    have hle_k : U_R.card ≤ k_need := hUR_card ▸ Nat.min_le_right ..
    dsimp only [k_need, Δ_er, Ks_er] at hla hle_k ha_gt ⊢
    omega
  ·
    set H_h1 := deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us h₁)
    set H_vD := deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us v_D)
    have hB_cov_h1 : ∀ u v, (G \ R).Adj u v → (u ∈ K_max ∧ v ∈ K_max) ∨ H_h1.Adj u v :=
      fun u v ⟨hGuv, hnotR⟩ => by
        by_cases hKm_uv : u ∈ K_max ∧ v ∈ K_max
        · exact Or.inl hKm_uv
        · right
          have hu_not : u ∉ X_U := fun hu => hnotR ⟨hGuv, Or.inr (Or.inl hu)⟩
          have hv_not : v ∉ X_U := fun hv => hnotR ⟨hGuv, Or.inr (Or.inr hv)⟩
          rw [Finset.mem_union, not_or] at hu_not hv_not
          refine ⟨⟨(delIntEdgesList_adj_iff_l3 G Ks u v).mpr ⟨hGuv, fun K hK huv => ?_⟩,
            hu_not.1, hv_not.1⟩, fun h => hu_not.2 (Finset.mem_union_left _ h),
            fun h => hv_not.2 (Finset.mem_union_left _ h)⟩
          by_cases hEq : K = K_max
          · exact hKm_uv (hEq ▸ huv)
          · exact hnotR ⟨hGuv, Or.inl ⟨K, (List.mem_erase_of_ne hEq).mpr hK, huv⟩⟩
    have hB_cov_vD : ∀ u v, (G \ R).Adj u v → (u ∈ K_max ∧ v ∈ K_max) ∨ u ∈ U_B ∨ v ∈ U_B ∨ H_vD.Adj u v :=
      fun u v ⟨hGuv, hnotR⟩ => by
        by_cases hKm_uv : u ∈ K_max ∧ v ∈ K_max
        · exact Or.inl hKm_uv
        · by_cases huB : u ∈ U_B; · exact Or.inr (Or.inl huB)
          by_cases hvB : v ∈ U_B; · exact Or.inr (Or.inr (Or.inl hvB))
          right; right; right
          have hu_not : u ∉ X_U := fun hu => hnotR ⟨hGuv, Or.inr (Or.inl hu)⟩
          have hv_not : v ∉ X_U := fun hv => hnotR ⟨hGuv, Or.inr (Or.inr hv)⟩
          rw [Finset.mem_union, not_or] at hu_not hv_not
          have hu_vD : u ∉ Us v_D := fun h => huB (Finset.mem_sdiff.mpr ⟨h, hu_not.2⟩)
          have hv_vD : v ∉ Us v_D := fun h => hvB (Finset.mem_sdiff.mpr ⟨h, hv_not.2⟩)
          refine ⟨⟨(delIntEdgesList_adj_iff_l3 G Ks u v).mpr ⟨hGuv, fun K hK huv => ?_⟩,
            hu_not.1, hv_not.1⟩, hu_vD, hv_vD⟩
          by_cases hEq : K = K_max
          · exact hKm_uv (hEq ▸ huv)
          · exact hnotR ⟨hGuv, Or.inl ⟨K, (List.mem_erase_of_ne hEq).mpr hK, huv⟩⟩
    have hdeg_h1 := hUdeg h₁ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hdeg_vD := hUdeg v_D (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    set I_vD := Finset.univ.filter (fun i : Fin b_all.length => v_D ≤ b_all[i])
    set I_h1 := Finset.univ.filter (fun i : Fin b_all.length => h₁ ≤ b_all[i])
    set I_UB := I_vD.filter (fun i : Fin b_all.length => ∃ j : Fin (b_all[i] + 1), cB ⟨i, j⟩ ∈ U_B)
    set I_K := I_vD.filter (fun i : Fin b_all.length => cB ⟨i, 0⟩ ∈ K_max)
    have hIh1_sub_IK : I_h1 ⊆ I_K := fun i hi => by
      have hbi : h₁ ≤ b_all[i] := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, ?_⟩
      by_contra hnot
      have hsub : (Finset.univ : Finset (Fin b_all[i])).image (fun l => cB ⟨i, l.succ⟩) ⊆
          H_h1.neighborFinset (cB ⟨i, 0⟩) := by
        intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
        have hadj : (G \ R).Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := cB.toHom.map_rel (by
          simp only [starForestL, starForest_adj]
          exact ⟨fun h => by have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj h).2); simp at this,
            trivial, Or.inl rfl⟩)
        rcases hB_cov_h1 _ _ hadj with ⟨hxK, _⟩ | hH
        · exact absurd hxK hnot
        · exact (mem_neighborFinset ..).mpr hH
      have hinj : Function.Injective (fun l : Fin b_all[i] => cB ⟨i, l.succ⟩) := fun l₁ l₂ h => by
        have h2 := eq_of_heq (Sigma.mk.inj (cB.injective h)).2
        exact Fin.ext (by have := congrArg Fin.val h2; simp at this; exact this)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
          H_h1.card_neighborFinset_eq_degree] at hc
      have hdeg_c : H_h1.degree (cB ⟨i, 0⟩) ≤ h₁ - 1 := hdeg_h1 (cB ⟨i, 0⟩)
      omega
    have hIvD_sub : I_vD ⊆ I_K ∪ I_UB := fun i hi => by
      by_cases hK : cB ⟨i, 0⟩ ∈ K_max
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hK⟩)
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, ?_⟩)
        by_contra hnoB; push Not at hnoB
        have hbi : v_D ≤ b_all[i] := (Finset.mem_filter.mp hi).2
        have hsub : (Finset.univ : Finset (Fin b_all[i])).image (fun l => cB ⟨i, l.succ⟩) ⊆
            H_vD.neighborFinset (cB ⟨i, 0⟩) := by
          intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
          have hadj : (G \ R).Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := cB.toHom.map_rel (by
            simp only [starForestL, starForest_adj]
            exact ⟨fun h => by have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj h).2); simp at this,
              trivial, Or.inl rfl⟩)
          rcases hB_cov_vD _ _ hadj with ⟨hxK, _⟩ | huB | hvB | hH
          · exact absurd hxK hK
          · exact absurd huB (hnoB 0)
          · exact absurd hvB (hnoB l.succ)
          · exact (mem_neighborFinset ..).mpr hH
        have hinj : Function.Injective (fun l : Fin b_all[i] => cB ⟨i, l.succ⟩) := fun l₁ l₂ h => by
          have h2 := eq_of_heq (Sigma.mk.inj (cB.injective h)).2
          exact Fin.ext (by have := congrArg Fin.val h2; simp at this; exact this)
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
            H_vD.card_neighborFinset_eq_degree] at hc
        have hdeg_c : H_vD.degree (cB ⟨i, 0⟩) ≤ v_D - 1 := hdeg_vD (cB ⟨i, 0⟩)
        omega
    have hIUB_le : I_UB.card ≤ U_B.card := by
      choose fj hfj using fun (i : {i // i ∈ I_UB}) => (Finset.mem_filter.mp i.2).2
      have hinj : Function.Injective (fun i : {i // i ∈ I_UB} => cB ⟨i.1, fj i⟩) := fun _ _ h =>
        Subtype.ext (congrArg Sigma.fst (cB.injective h))
      calc I_UB.card = Fintype.card {i // i ∈ I_UB} := (Fintype.card_coe _).symm
        _ = (Finset.univ.image (fun i : {i // i ∈ I_UB} => cB ⟨i.1, fj i⟩)).card := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
        _ ≤ U_B.card := Finset.card_le_card fun _ hv => by
            rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩; exact hfj i
    have hIK_card : countGe b_all v_D - U_B.card ≤ I_K.card := by
      have hc1 := Finset.card_le_card hIvD_sub
      have hc2 := Finset.card_union_le I_K I_UB
      rw [← countGe_eq_card_fin b_all v_D] at hc1
      omega
    let V_in (i : Fin b_all.length) : Finset (Fin N) :=
      (Finset.univ.image (fun j : Fin (b_all[i] + 1) => cB ⟨i, j⟩)).filter (· ∈ K_max)
    let V_out (i : Fin b_all.length) : Finset (Fin N) :=
      (Finset.univ.image (fun j : Fin (b_all[i] + 1) => cB ⟨i, j⟩)).filter (· ∉ K_max)
    have hcard_i : ∀ i : Fin b_all.length, (V_in i).card + (V_out i).card = b_all[i] + 1 := fun i => by
      have h1 := Finset.card_filter_add_card_filter_not
        (s := Finset.univ.image (fun j : Fin (b_all[i] + 1) => cB ⟨i, j⟩)) (p := (· ∈ K_max))
      have hinj : Function.Injective (fun j : Fin (b_all[i] + 1) => cB ⟨i, j⟩) := fun j₁ j₂ h => by
        have h2 := eq_of_heq (Sigma.mk.inj (cB.injective h)).2
        exact Fin.ext (by have := congrArg Fin.val h2; exact this)
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at h1
      exact h1
    have hdisj_in : (I_K : Set (Fin b_all.length)).PairwiseDisjoint V_in := fun i₁ _ i₂ _ hne => by
      change Disjoint (V_in i₁) (V_in i₂)
      rw [Finset.disjoint_left]; intro v hv1 hv2
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hv1).1 with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hv2).1 with ⟨j₂, _, heq⟩
      exact hne (congrArg Sigma.fst (cB.injective heq)).symm
    have hsum_in : ∑ i ∈ I_K, (V_in i).card ≤ K_max.card := by
      rw [← Finset.card_biUnion hdisj_in]
      exact Finset.card_le_card fun v hv => by
        rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvi⟩
        exact (Finset.mem_filter.mp hvi).2
    have hsum_out : ∑ i ∈ I_K, (V_out i).card ≤ bdryDef G D K_max := by
      have hbdry_eq : bdryDef G D K_max = ∑ v ∈ K_max, (G.neighborFinset v \ K_max).card := by
        unfold bdryDef
        refine Finset.sum_congr rfl fun v hv => ?_
        have hdegD := (hcomp K_max hKm).hdeg_G v hv
        have hsplit : (G.neighborFinset v ∩ K_max).card + (G.neighborFinset v \ K_max).card =
            (G.neighborFinset v).card := by
          rw [add_comm]; exact Finset.card_sdiff_add_card_inter _ _
        have hdegIn : degIn G K_max v = (G.neighborFinset v ∩ K_max).card := by
          unfold degIn; congr 1; ext u; simp [mem_neighborFinset, and_comm]
        rw [G.card_neighborFinset_eq_degree, hdegD] at hsplit; omega
      rw [hbdry_eq]
      have hcen_inj : Function.Injective (fun i : Fin b_all.length => cB ⟨i, 0⟩) := fun i₁ i₂ h =>
        congrArg Sigma.fst (cB.injective h)
      calc ∑ i ∈ I_K, (V_out i).card
          ≤ ∑ i ∈ I_K, (G.neighborFinset (cB ⟨i, 0⟩) \ K_max).card := by
            refine Finset.sum_le_sum fun i hi => Finset.card_le_card fun w hw => ?_
            have hw_f := Finset.mem_filter.mp hw
            rcases Finset.mem_image.mp hw_f.1 with ⟨j, _, rfl⟩
            refine Finset.mem_sdiff.mpr ⟨(mem_neighborFinset ..).mpr ?_, hw_f.2⟩
            have hj0 : j ≠ 0 := fun h0 => hw_f.2 (h0 ▸ (Finset.mem_filter.mp hi).2)
            exact (cB.toHom.map_rel (by
              simp only [starForestL, starForest_adj]
              exact ⟨fun h => hj0 (eq_of_heq (Sigma.mk.inj h).2).symm, trivial, Or.inl rfl⟩)).1
        _ = ∑ v ∈ I_K.image (fun i => cB ⟨i, 0⟩), (G.neighborFinset v \ K_max).card :=
            (Finset.sum_image (f := fun v => (G.neighborFinset v \ K_max).card)
              fun i₁ _ i₂ _ h => hcen_inj h).symm
        _ ≤ ∑ v ∈ K_max, (G.neighborFinset v \ K_max).card :=
            Finset.sum_le_sum_of_subset fun v hv => by
              rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp hi).2
    have hsum_vtx : ∑ i ∈ I_K, (b_all[i] + 1) ≤ K_max.card + bdryDef G D K_max := by
      have htot : ∑ i ∈ I_K, (b_all[i] + 1) = (∑ i ∈ I_K, (V_in i).card) + ∑ i ∈ I_K, (V_out i).card := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => (hcard_i i).symm
      omega
    have hsum_Iu1 : ∑ h ∈ I_u1, countGe b_all h =
        ∑ i ∈ I_K, (I_u1.filter (fun h => h ≤ b_all[i])).card := by
      simp_rw [countGe_eq_card_fin, Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
      have hsub_u : I_K ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub_u]
      intro i _ hnotK
      refine Finset.sum_eq_zero fun h hh => ?_
      by_cases hle : h ≤ b_all[i]
      · exfalso
        have hh1_le : h₁ ≤ h := Finset.min'_le I_u1 h hh
        exact hnotK (hIh1_sub_IK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hh1_le hle⟩))
      · rw [if_neg hle]
    have hle_vtx : (v_D + 1) * I_K.card + ∑ h ∈ I_u1, countGe b_all h ≤
        ∑ i ∈ I_K, (b_all[i] + 1) := by
      rw [hsum_Iu1]
      have h1 : (v_D + 1) * I_K.card = ∑ _i ∈ I_K, (v_D + 1) := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
      rw [h1, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i hi => ?_
      have hbi : v_D ≤ b_all[i] := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
      have hsub : I_u1.filter (fun h => h ≤ b_all[i]) ⊆ Finset.Icc (v_D + 1) b_all[i] := fun h hh => by
        have hf := Finset.mem_filter.mp hh
        have hh1_le := Finset.min'_le I_u1 h hf.1
        exact Finset.mem_Icc.mpr ⟨by omega, hf.2⟩
      have hc := Finset.card_le_card hsub
      rw [Nat.card_Icc] at hc
      omega
    have hmul_le : (v_D + 1) * (countGe b_all v_D - U_B.card) ≤ (v_D + 1) * I_K.card :=
      Nat.mul_le_mul_left (v_D + 1) hIK_card
    rw [← hUB_card]
    exact le_trans (Nat.add_le_add_right hmul_le _) (le_trans hle_vtx hsum_vtx)
end Erdos561
end Mod308
section Mod309
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma brA_ks_er_ebudget_ge_two_W_sub_one {N D W : ℕ} (hD : 5 ≤ D) (hW2 : 2 ≤ W)
    {G : SimpleGraph (Fin N)}
    {Ks : List (Finset (Fin N))} {K_max : Finset (Fin N)} (hKm : K_max ∈ Ks)
    (hWtop_2e : D * W ≤ 2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum) :
    2 * W - 1 ≤ ((Ks.erase K_max).map (fun K => (D - bdryDef G D K) / 2)).sum := by
  have hperm : Ks.Perm (K_max :: Ks.erase K_max) := List.perm_cons_erase hKm
  have hsum := (hperm.map (fun K => (D - bdryDef G D K) / 2)).sum_eq
  rw [List.map_cons, List.sum_cons] at hsum
  set e_er := ((Ks.erase K_max).map (fun K => (D - bdryDef G D K) / 2)).sum
  set e_max := (D - bdryDef G D K_max) / 2
  have hemax : 2 * e_max ≤ D := by dsimp only [e_max]; omega
  by_cases hD5 : D = 5
  · subst hD5
    omega
  · have hD6 : 6 ≤ D := by omega
    have h6Wm1 : 6 * (W - 1) ≤ D * (W - 1) := Nat.mul_le_mul_right (W - 1) hD6
    have hDW_split : D * W = D * (W - 1) + D := by
      zify [show 1 ≤ W by omega]; ring
    omega
lemma brA_ks_er_close {N D : ℕ} (hD : 5 ≤ D)
    {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hFne : (shiftFam n m d S 0).Nonempty)
    (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)}
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    {K_max K₂ : Finset (Fin N)} (hKm : K_max ∈ Ks) (hKmax : ∀ K ∈ Ks, K.card / 2 ≤ K_max.card / 2)
    (hK₂_mem : K₂ ∈ Ks.erase K_max)
    {W : ℕ}
    (hLF_sum : targetLFam (shiftFam n m d S 0) =
      (∑ h ∈ Finset.Icc 1 D, layerW (shiftFam n m d S 0) h) + W)
    (hsum_lt : ∑ h ∈ (Finset.Icc 1 D).filter
        (fun h => layerW (shiftFam n m d S 0) h <
          (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card),
        (layerW (shiftFam n m d S 0) h -
          (((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card +
            layerW (shiftFam n m (d + (((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card))
              (finsetAdd S (achievableSet (Ks.erase K_max) X)) 0) h)) + W ≤
      ((Ks.erase K_max).map (fun K => (D - bdryDef G D K) / 2)).sum) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
  set Ks_er := Ks.erase K_max
  set Δ_er := (Ks_er.map (fun K => (K.card - 1) / 2)).sum + X.card
  set F_er := shiftFam n m (d + Δ_er) (finsetAdd S (achievableSet Ks_er X)) 0
  set e_er := (Ks_er.map (fun K => (D - bdryDef G D K) / 2)).sum
  have hnd_er : Ks_er.Nodup := hnd.erase K_max
  have hdisj_er : Ks_er.Pairwise Disjoint := hdisj.erase K_max
  have hK₂_Ks : K₂ ∈ Ks := List.mem_of_mem_erase hK₂_mem
  have hK₂_w : 1 ≤ (K₂.card - 1) / 2 := by
    have h1 := oddDegDComp_two_mul_w_ge_D (hcomp K₂ hK₂_Ks)
    have h2 := oddDegDComp_card_eq (hcomp K₂ hK₂_Ks)
    omega
  have hK₂_le_wer : (K₂.card - 1) / 2 ≤ (Ks_er.map (fun K => (K.card - 1) / 2)).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨K₂, hK₂_mem, rfl⟩)
  have hΔer_pos : 1 ≤ Δ_er := by dsimp only [Δ_er]; omega
  refine multi_K_sum_drop_IH_close (by omega) hn hm hS hG hell hIH hnd_er hdisj_er
    (fun K hK => List.mem_of_mem_erase hK) hcomp he_X hΔer_pos ?_
  change targetLFam F ≤ D * Δ_er + e_er + targetLFam F_er
  have hFer_sum : ∑ h ∈ Finset.Icc 1 D, layerW F_er h ≤ targetLFam F_er :=
    sum_layerW_Icc_le_targetLFam_l3 (isValidFam_shiftFam hn hm (d + Δ_er) _ 0) D
  set J_lt := (Finset.Icc 1 D).filter (fun h => layerW F h < Δ)
  have hper : ∀ h ∈ Finset.Icc 1 D,
      layerW F h ≤ Δ_er + layerW F_er h +
        (if h ∈ J_lt then layerW F h - (Δ_er + layerW F_er h) else 0) := by
    intro h hh
    by_cases hlt : layerW F h < Δ
    · have hhJ : h ∈ J_lt := Finset.mem_filter.mpr ⟨hh, hlt⟩
      rw [if_pos hhJ]; omega
    · have hhJ : h ∉ J_lt := fun hmem => hlt (Finset.mem_filter.mp hmem).2
      rw [if_neg hhJ, add_zero]
      exact chit_ge_delta_drop_er hn hm hS hFne hnd hcomp hKm hKmax (Finset.mem_Icc.mp hh).1 (not_lt.mp hlt)
  have hsum_per := Finset.sum_le_sum hper
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
      show D + 1 - 1 = D by omega, smul_eq_mul, ← Finset.sum_filter] at hsum_per
  have hfilt : (Finset.Icc 1 D).filter (fun h => h ∈ J_lt) = J_lt := by
    ext h; simp only [Finset.mem_filter, J_lt]; tauto
  rw [hfilt] at hsum_per
  linarith only [hLF_sum, hFer_sum, hsum_per, hsum_lt]
lemma brA_Jlt_not_close_er_lb {N D : ℕ} (hD : 5 ≤ D)
    {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (_hn : IsValidSeq n) (_hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (_hS : ∀ x ∈ S, x ≤ d)
    {a_top b_top : List ℕ} (_hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)}
    {K_max : Finset (Fin N)} (hKm : K_max ∈ Ks)
    {K_star : Finset (Fin N)} (hK_mem : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁_sub : Ks₁ ⊆ Ks.toFinset.erase K_star)
    (hs_gt : (∑ K ∈ Ks₁, K.card / 2) + K_star.card / 2 < a_top.length)
    (hW2r_lt : (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card < b_top.length)
    (hW1_eq : layerW (shiftFam n m d S 0) 1 = a_top.length + b_top.length - 1)
    (h2_gt_Δ : (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card < layerW (shiftFam n m d S 0) 2)
    {W : ℕ} (hW2 : 2 ≤ W)
    (hWtop_2e : D * W ≤ 2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (hnot_close_er : ¬ (∑ h ∈ (Finset.Icc 1 D).filter
        (fun h => layerW (shiftFam n m d S 0) h <
          (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card),
        (layerW (shiftFam n m d S 0) h -
          (((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card +
            layerW (shiftFam n m (d + (((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card))
              (finsetAdd S (achievableSet (Ks.erase K_max) X)) 0) h)) + W ≤
      ((Ks.erase K_max).map (fun K => (D - bdryDef G D K) / 2)).sum)) :
    let F := shiftFam n m d S 0
    let Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
    let Ks_er := Ks.erase K_max
    let Δ_er := (Ks_er.map (fun K => (K.card - 1) / 2)).sum + X.card
    let F_er := shiftFam n m (d + Δ_er) (finsetAdd S (achievableSet Ks_er X)) 0
    let e_er := (Ks_er.map (fun K => (D - bdryDef G D K) / 2)).sum
    let J_lt := (Finset.Icc 1 D).filter (fun h => layerW F h < Δ)
    2 * W - 1 ≤ e_er ∧
    J_lt ⊆ Finset.Icc 3 D ∧
    e_er + 1 ≤ (∑ h ∈ J_lt, (layerW F h - (Δ_er + layerW F_er h))) + W ∧
    ∃ h₁ ∈ J_lt, Δ_er + layerW F_er h₁ < layerW F h₁ := by
  intro F Δ Ks_er Δ_er F_er e_er J_lt
  have heer : 2 * W - 1 ≤ e_er :=
    brA_ks_er_ebudget_ge_two_W_sub_one hD hW2 hKm hWtop_2e
  have hw_eq : (Ks.map (fun K => K.card / 2)).sum = (Ks.map (fun K => (K.card - 1) / 2)).sum := by
    congr 1; exact List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega
  have hsum_all : ∑ K ∈ Ks.toFinset, K.card / 2 = (Ks.map (fun K => (K.card - 1) / 2)).sum := by
    rw [List.sum_toFinset _ hnd, hw_eq]
  have herase := Finset.add_sum_erase Ks.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hK_mem)
  have hpart := Finset.sum_sdiff hKs₁_sub (f := fun K : Finset (Fin N) => K.card / 2)
  have h1_gt_Δ : Δ < layerW F 1 := by rw [hW1_eq]; dsimp only [Δ]; omega
  have hJlt_sub : J_lt ⊆ Finset.Icc 3 D := fun h hh => by
    rcases Finset.mem_filter.mp hh with ⟨hhI, hhlt⟩
    have hhI' := Finset.mem_Icc.mp hhI
    have hne1 : h ≠ 1 := by intro rfl; omega
    have hne2 : h ≠ 2 := by intro rfl; dsimp only [F, Δ] at hhlt; omega
    exact Finset.mem_Icc.mpr ⟨by omega, hhI'.2⟩
  have hgt_er : e_er + 1 ≤ (∑ h ∈ J_lt, (layerW F h - (Δ_er + layerW F_er h))) + W := by
    change ¬ ((∑ h ∈ J_lt, (layerW F h - (Δ_er + layerW F_er h))) + W ≤ e_er) at hnot_close_er; omega
  refine ⟨heer, hJlt_sub, hgt_er, ?_⟩
  by_contra hall; push Not at hall
  have hz : ∑ h ∈ J_lt, (layerW F h - (Δ_er + layerW F_er h)) = 0 :=
    Finset.sum_eq_zero fun h hh => Nat.sub_eq_zero_of_le (hall h hh)
  omega
lemma brA_fractional_Kmax_split {N D v : ℕ} (hv : 2 ≤ v) {G : SimpleGraph (Fin N)}
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {K_max : Finset (Fin N)} (hKm : K_max ∈ Ks)
    {X U_v : Finset (Fin N)}
    (hdeg_v : ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U_v).degree w ≤ v - 1)
    {a b : List ℕ} (ha : IsValidSeq a) (_hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    (hcb_pos : 1 ≤ countGe b v) (hcb_le : countGe b v ≤ K_max.card) :
    a.length ≤ ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) + U_v.card -
      (countGe b v - 1) / 2 := by
  set cb := countGe b v
  set k_Y := cb - 1
  have hKm_odd := oddDegDComp_card_eq (hcomp K_max hKm)
  have hkY_le : k_Y ≤ K_max.card := by omega
  obtain ⟨Y, hYK, hYcard⟩ := Finset.exists_subset_card_eq hkY_le
  set Z := K_max \ Y
  have hZcard : Z.card = K_max.card - k_Y := by rw [Finset.card_sdiff_of_subset hYK, hYcard]
  have hZpos : 1 ≤ Z.card := by omega
  set Ks_er := Ks.erase K_max
  set X_U := X ∪ U_v
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => G.Adj x y ∧
        ((∃ K ∈ Ks_er, x ∈ K ∧ y ∈ K) ∨ (x ∈ Z ∧ y ∈ Z) ∨ x ∈ X_U ∨ y ∈ X_U)
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
        rcases h2 with ⟨K, hK, hx, hy⟩ | ⟨hx, hy⟩ | hx | hy
        · exact Or.inl ⟨K, hK, hy, hx⟩
        · exact Or.inr (Or.inl ⟨hy, hx⟩)
        · exact Or.inr (Or.inr (Or.inr hx))
        · exact Or.inr (Or.inr (Or.inl hy))⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  rcases hArr R (fun _ _ h => h.1) with ⟨⟨cA⟩⟩ | ⟨⟨cB⟩⟩
  · have hR_cov : ∀ x y, R.Adj x y →
        (∃ K ∈ insert Z Ks_er.toFinset, x ∈ K ∧ y ∈ K) ∨
        x ∈ X ∨ y ∈ X ∨ x ∈ U_v ∨ y ∈ U_v ∨ (⊥ : SimpleGraph (Fin N)).Adj x y := fun _ _ h => by
      rcases h.2 with ⟨K, hK, hx, hy⟩ | ⟨hx, hy⟩ | hx | hy
      · exact Or.inl ⟨K, Finset.mem_insert_of_mem (List.mem_toFinset.mpr hK), hx, hy⟩
      · exact Or.inl ⟨Z, Finset.mem_insert_self Z _, hx, hy⟩
      · rcases Finset.mem_union.mp hx with hx' | hx'
        · exact Or.inr (Or.inl hx')
        · exact Or.inr (Or.inr (Or.inr (Or.inl hx')))
      · rcases Finset.mem_union.mp hy with hy' | hy'
        · exact Or.inr (Or.inr (Or.inl hy'))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hy'))))
    have hla := blue_starForest_le_starCover (Ks₂ := insert Z Ks_er.toFinset)
      (X := X) (U₂ := U_v) (H₂ := ⊥) ha hR_cov cA
    simp only [SimpleGraph.edgeSet_bot, Set.ncard_empty, add_zero] at hla
    have hZnot : Z ∉ Ks_er.toFinset := by
      intro hmem
      have hZ_in : Z ∈ Ks_er := List.mem_toFinset.mp hmem
      by_cases hEq : Z = K_max
      · rw [hEq] at hZ_in; exact ((List.Nodup.mem_erase_iff hnd).mp hZ_in).1 rfl
      · have hd := hdisj.forall (List.mem_of_mem_erase hZ_in) hKm hEq
        obtain ⟨w, hwZ⟩ := Finset.card_pos.mp hZpos
        exact Finset.disjoint_left.mp hd hwZ (Finset.sdiff_subset hwZ)
    rw [Finset.sum_insert hZnot, List.sum_toFinset _ (hnd.erase K_max)] at hla
    have hw_er : (Ks_er.map (fun K => K.card / 2)).sum =
        (Ks_er.map (fun K => (K.card - 1) / 2)).sum := by
      congr 1; exact List.map_congr_left fun K hK => by
        have := oddDegDComp_card_eq (hcomp K (List.mem_of_mem_erase hK)); omega
    have hsum_er : (Ks.map (fun K => (K.card - 1) / 2)).sum =
        (K_max.card - 1) / 2 + (Ks_er.map (fun K => (K.card - 1) / 2)).sum := by
      simpa [List.map_cons, List.sum_cons] using
        ((List.perm_cons_erase hKm).map (fun K => (K.card - 1) / 2)).sum_eq
    have hZ_half : Z.card / 2 = (K_max.card - 1) / 2 - k_Y / 2 := by
      rw [hZcard, hKm_odd]; omega
    rw [hw_er, hZ_half] at hla
    omega
  · exfalso
    set H_v := deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U_v
    let I_v := Finset.univ.filter (fun i : Fin b.length => v ≤ b[i])
    have hIv_card : I_v.card = cb := (countGe_eq_card_fin b v).symm
    let I_Y := I_v.filter (fun i : Fin b.length => ∃ j : Fin (b[i] + 1), cB ⟨i, j⟩ ∈ Y)
    have hIY_le : I_Y.card ≤ Y.card := by
      choose fj hfj using (fun i : {i // i ∈ I_Y} => (Finset.mem_filter.mp i.2).2)
      have hginj : Function.Injective (fun i : {i // i ∈ I_Y} => cB ⟨i.1, fj i⟩) :=
        fun _ _ h => Subtype.ext (congrArg Sigma.fst (cB.injective h))
      calc I_Y.card = Fintype.card {i // i ∈ I_Y} := (Fintype.card_coe _).symm
        _ = (Finset.univ.image (fun i : {i // i ∈ I_Y} => cB ⟨i.1, fj i⟩)).card := by
            rw [Finset.card_image_of_injective _ hginj, Finset.card_univ]
        _ ≤ Y.card := Finset.card_le_card fun _ hu => by rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact hfj i
    have hIY_lt : I_Y.card < I_v.card := by rw [hIv_card]; omega
    obtain ⟨i₀, hi₀_v, hi₀_notY⟩ := Finset.exists_mem_notMem_of_card_lt_card hIY_lt
    have hnotY : ∀ j : Fin (b[i₀] + 1), cB ⟨i₀, j⟩ ∉ Y := fun j hjY =>
      hi₀_notY (Finset.mem_filter.mpr ⟨hi₀_v, j, hjY⟩)
    have hvi₀ : v ≤ b[i₀] := (Finset.mem_filter.mp hi₀_v).2
    have hsub_nbr : (Finset.univ : Finset (Fin v)).image
        (fun l => cB ⟨i₀, ⟨l.1 + 1, by omega⟩⟩) ⊆ H_v.neighborFinset (cB ⟨i₀, 0⟩) := by
      intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
      have hadj : (G \ R).Adj (cB ⟨i₀, 0⟩) (cB ⟨i₀, ⟨l.1 + 1, by omega⟩⟩) := by
        refine cB.toHom.map_rel ?_
        simp only [starForestL, starForest_adj]
        exact ⟨fun h => by have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj h).2); simp at this,
          trivial, Or.inl rfl⟩
      have hGxy := hadj.1; have hnotR := hadj.2
      have hx0_XU := not_or.mp (mt Finset.mem_union.mpr fun hx => hnotR ⟨hGxy, Or.inr (Or.inr (Or.inl hx))⟩)
      have hxl_XU := not_or.mp (mt Finset.mem_union.mpr fun hy => hnotR ⟨hGxy, Or.inr (Or.inr (Or.inr hy))⟩)
      refine (mem_neighborFinset ..).mpr ⟨⟨(delIntEdgesList_adj_iff_l3 G Ks _ _).mpr
        ⟨hGxy, fun K hKm' ⟨hx0, hxl⟩ => ?_⟩, hx0_XU.1, hxl_XU.1⟩, hx0_XU.2, hxl_XU.2⟩
      by_cases hKm_eq : K = K_max
      · subst hKm_eq
        exact hnotR ⟨hGxy, Or.inr (Or.inl ⟨Finset.mem_sdiff.mpr ⟨hx0, hnotY 0⟩,
          Finset.mem_sdiff.mpr ⟨hxl, hnotY ⟨l.1 + 1, by omega⟩⟩⟩)⟩
      · exact hnotR ⟨hGxy, Or.inl ⟨K, (List.mem_erase_of_ne hKm_eq).mpr hKm', hx0, hxl⟩⟩
    have hinj : Function.Injective (fun l : Fin v => cB ⟨i₀, ⟨l.1 + 1, by omega⟩⟩) := fun l₁ l₂ h => by
      have h2 := eq_of_heq (Sigma.mk.inj (cB.injective h)).2
      exact Fin.ext (by have := congrArg Fin.val h2; simp at this; exact this)
    have hc := Finset.card_le_card hsub_nbr
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
        H_v.card_neighborFinset_eq_degree] at hc
    have := hdeg_v (cB ⟨i₀, 0⟩); omega
lemma brA_Jlt_AB_err_ub {N D : ℕ} (_hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X K_max : Finset (Fin N)} (_hKm : K_max ∈ Ks) {B C : Finset ℕ}
    (hWh_A : ∀ h ∈ Finset.Icc 2 D \ (B ∪ C), layerW (shiftFam n m d S 0) h ≤ countGe a_top h + b_top.length - 1)
    (hWh_B : ∀ h ∈ B, layerW (shiftFam n m d S 0) h ≤ countGe a_top (h - 1) + countGe b_top 2 - 1) :
    let F := shiftFam n m d S 0; let Ks_er := Ks.erase K_max
    let Δ_er := (Ks_er.map (fun K => (K.card - 1) / 2)).sum + X.card
    let F_er := shiftFam n m (d + Δ_er) (finsetAdd S (achievableSet Ks_er X)) 0
    (∀ h ∈ Finset.Icc 3 D \ (B ∪ C),
      (Δ_er < b_top.length → layerW F h ≤ Δ_er + layerW F_er h) ∧
      (Δ_er < countGe a_top h → layerW F h ≤ Δ_er + layerW F_er h) ∧
      layerW F h - (Δ_er + layerW F_er h) ≤ countGe a_top h - 1 ∧
      layerW F h - (Δ_er + layerW F_er h) ≤ b_top.length - 1) ∧
    (∀ h ∈ B ∩ Finset.Icc 3 D,
      layerW F h - (Δ_er + layerW F_er h) ≤ countGe b_top 2 - 1 ∧
      (Δ_er < b_top.length → layerW F h - (Δ_er + layerW F_er h) ≤
        (countGe a_top (h - 1) + countGe b_top 2 - 1) - (countGe a_top h + b_top.length - 1))) := by
  intro F Ks_er Δ_er F_er
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_v : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_v : IsValidSeq b_top := (hF_val _ hmem).2
  have hnd_er : Ks_er.Nodup := hnd.erase K_max
  have hcomp_er : ∀ K ∈ Ks_er, OddDegDComp G D K := fun K hK => hcomp K (List.mem_of_mem_erase hK)
  have hw_er : (Ks_er.map (fun K => K.card / 2)).sum = (Ks_er.map (fun K => (K.card - 1) / 2)).sum := by
    congr 1; exact List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hcomp_er K hK); omega
  have h0_mem : 0 ∈ achievableSet Ks_er X := mem_achievableSet_iff.mpr
    ⟨∅, Finset.empty_subset _, 0, Nat.zero_le _, by simp⟩
  have hΔ_mem : Δ_er ∈ achievableSet Ks_er X := mem_achievableSet_iff.mpr
    ⟨Ks_er.toFinset, Finset.Subset.rfl, X.card, le_rfl, by rw [List.sum_toFinset _ hnd_er, hw_er]⟩
  have ht_pos : 1 ≤ b_top.length := isValidSeq_length_pos hb_v
  have hcb2_pos : 1 ≤ countGe b_top 2 :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe hb_v.2.2 ht_pos 2).mp (by omega))
  have hca_pos : ∀ u, u ≤ D → 1 ≤ countGe a_top u := fun u hu =>
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe ha_v.2.2 (isValidSeq_length_pos ha_v) u).mp (by omega))
  constructor
  · intro h hh
    rcases Finset.mem_sdiff.mp hh with ⟨hhI, hnotBC⟩
    have hhI' := Finset.mem_Icc.mp hhI
    have hWh : layerW F h ≤ countGe a_top h + b_top.length - 1 :=
      hWh_A h (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hhI'.2⟩, hnotBC⟩)
    have hca_h := hca_pos h hhI'.2
    have hdrop_t : Δ_er < b_top.length → layerW F h ≤ Δ_er + layerW F_er h := fun hgt => by
      have hd := layerW_drop_of_achievable_k0 hn hm hS hmem hnd_er
        (fun K hK => (hcomp_er K hK).hodd) h0_mem (h := h) (u := h) (v := 1)
        (by omega) (by omega) hca_h (by rw [ns_countGe_one_eq_length hb_v]; dsimp only [Δ_er] at hgt; omega)
      rw [ns_countGe_one_eq_length hb_v] at hd; exact le_trans hWh hd
    have hdrop_a : Δ_er < countGe a_top h → layerW F h ≤ Δ_er + layerW F_er h := fun hgt => by
      have hd := layerW_drop_of_achievable_k0 hn hm hS hmem hnd_er
        (fun K hK => (hcomp_er K hK).hodd) hΔ_mem (h := h) (u := h) (v := 1)
        (by omega) (by omega) hgt (by rw [ns_countGe_one_eq_length hb_v]; dsimp only [Δ_er]; omega)
      rw [ns_countGe_one_eq_length hb_v] at hd; exact le_trans hWh hd
    refine ⟨hdrop_t, hdrop_a, ?_, ?_⟩
    · by_cases hgt : Δ_er < b_top.length
      · have := hdrop_t hgt; omega
      · omega
    · by_cases hgt : Δ_er < countGe a_top h
      · have := hdrop_a hgt; omega
      · omega
  · intro h hh
    rcases Finset.mem_inter.mp hh with ⟨hhB, hhI⟩
    have hhI' := Finset.mem_Icc.mp hhI
    have hWh : layerW F h ≤ countGe a_top (h - 1) + countGe b_top 2 - 1 := hWh_B h hhB
    have hdrop_a : Δ_er < countGe a_top (h - 1) → layerW F h ≤ Δ_er + layerW F_er h := fun hgt => by
      have hd := layerW_drop_of_achievable_k0 hn hm hS hmem hnd_er
        (fun K hK => (hcomp_er K hK).hodd) hΔ_mem (h := h) (u := h - 1) (v := 2)
        (by omega) (by omega) hgt (by dsimp only [Δ_er]; omega)
      exact le_trans hWh hd
    constructor
    · by_cases hgt : Δ_er < countGe a_top (h - 1)
      · have := hdrop_a hgt; omega
      · omega
    · intro hgt_t
      have hca_h := hca_pos h hhI'.2
      have hd := layerW_drop_of_achievable_k0 hn hm hS hmem hnd_er
        (fun K hK => (hcomp_er K hK).hodd) h0_mem (h := h) (u := h) (v := 1)
        (by omega) (by omega) hca_h (by rw [ns_countGe_one_eq_length hb_v]; dsimp only [Δ_er] at hgt_t; omega)
      rw [ns_countGe_one_eq_length hb_v] at hd
      change countGe a_top h + b_top.length - 1 ≤ Δ_er + layerW F_er h at hd
      omega
end Erdos561
end Mod309
section Mod310
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private lemma nat_frac_div_ub {W la cb B : ℕ}
    (hla : 1 ≤ la) (h1 : W ≤ la + cb - 1) (h2 : la ≤ B - (cb - 1) / 2) :
    W ≤ B + cb / 2 := by
  omega
lemma brA_Cbr_sum_div2_ub {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint) (hK2 : 2 ≤ Ks.length)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)} {Us : ℕ → Finset (Fin N)}
    (hUdeg : ∀ v ∈ Finset.Icc 2 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us v)).degree w ≤ v - 1)
    {K_max : Finset (Fin N)} (hKm : K_max ∈ Ks) (hKmax : ∀ K ∈ Ks, K.card / 2 ≤ K_max.card / 2)
    (hca2_Δ : countGe a_top 2 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    {C C_big C_br : Finset ℕ} (hC_sub : C ⊆ Finset.Icc 3 D)
    (hCbig_eq : C_big = C.filter (fun h =>
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card < layerW (shiftFam n m d S 0) h))
    (hCbig_sub : C_big ⊆ Finset.Icc 3 (D - 1))
    (hChit_cond : ∀ h ∈ C,
      max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) <
        layerW (shiftFam n m d S 0) h)
    (hCbr_sub_big : C_br ⊆ C_big)
    (hCbr_nbig : ∀ h ∈ C_br, ¬ ChitHu1BigAt D G n m d S Ks X Us K_max h)
    (hbr_pos : ∃ h ∈ C_br, ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) + (Us h).card <
      layerW (shiftFam n m d S 0) h) :
    (∀ y ∈ S, (n.drop y, m.drop (d - y)) ∈ shiftFam n m d S 0 →
      ((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card + 1 ≤ (n.drop y).length) ∧
    ∃ S_cb : ℕ,
      (∑ h ∈ C_br, (layerW (shiftFam n m d S 0) h -
        (((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) + (Us h).card)) ≤ S_cb) ∧
      2 * S_cb ≤ 2 * (K_max.card / 2) + D - 7 := by
  obtain ⟨h₀, hh₀_br, hh₀_gt⟩ := hbr_pos
  have hne : C_br.Nonempty := ⟨h₀, hh₀_br⟩
  have hCbr_sub : C_br ⊆ Finset.Icc 3 (D - 1) := Finset.Subset.trans hCbr_sub_big hCbig_sub
  have hspec : ∀ h ∈ C_br,
      ¬ ChitHu1BigAt D G n m d S Ks X Us K_max h ∧
      ∃ x ∈ S, (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0 ∧
        1 ≤ countGe (m.drop (d - x)) h ∧
        layerW (shiftFam n m d S 0) h ≤ (n.drop x).length + countGe (m.drop (d - x)) h - 1 := by
    intro h hh
    have hh_big := hCbr_sub_big hh
    have hf := Finset.mem_filter.mp (hCbig_eq ▸ hh_big)
    obtain ⟨x, hxS, u, v, _, _, _, huv, hpx, _, hcv, hWh_le, hWh_au, _⟩ :=
      chit_layer_sharp_dichotomy (by omega) hn hm hS hG hmem haD hb2 hnd hdisj hK2 hcomp
        hUdeg hKm hKmax (hC_sub hf.1) (hChit_cond h hf.1)
    have hu1 : u = 1 := by
      by_contra hne'; have := ns_countGe_antitone a_top (by omega : 2 ≤ u); omega
    have hv_eq : v = h := by omega
    subst u v
    rw [ns_countGe_one_eq_length ((isValidFam_shiftFam hn hm d S 0 _ hpx).1)] at hWh_le
    exact ⟨hCbr_nbig h hh, x, hxS, hpx, hcv, hWh_le⟩
  set h₁ := C_br.min' hne
  have hh₁_mem : h₁ ∈ C_br := Finset.min'_mem C_br hne
  obtain ⟨hnbig₁, x₁, hx₁S, hpx₁, hcv₁, hWh₁⟩ := hspec h₁ hh₁_mem
  have hh₁_gt := (Finset.mem_filter.mp (hCbig_eq ▸ hCbr_sub_big hh₁_mem)).2
  have hforb : ∀ y ∈ S, (n.drop y, m.drop (d - y)) ∈ shiftFam n m d S 0 →
      ((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card + 1 ≤ (n.drop y).length :=
    fun y hyS hpy => chit_u1_forbids_a_le_er (by omega) hn hm hS hG hnd hdisj hK2 hcomp hUdeg hKm hKmax
      (hCbr_sub hh₁_mem) hx₁S hpx₁ hcv₁ hWh₁ hh₁_gt hnbig₁ hyS hpy
  obtain ⟨x_max, _, hpx_max, hprops, hbud⟩ :=
    chit_Iu1_vertex_budget_le (by omega) hn hm hS hG hnd hdisj hK2 hcomp hUdeg hKm hKmax
      hCbr_sub hne hspec
  set F := shiftFam n m d S 0
  set Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
  set a_m := n.drop x_max
  set b_m := m.drop (d - x_max)
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_mv : IsValidSeq a_m := (hF_val _ hpx_max).1
  have hb_mv : IsValidSeq b_m := (hF_val _ hpx_max).2
  have hArr_m := hG _ hpx_max
  have hKm_c := hcomp K_max hKm
  have hKm_hb := hKm_c.hb_le
  have hKm_D := oddDegDComp_two_mul_w_ge_D hKm_c
  have hKm_odd := oddDegDComp_card_eq hKm_c
  have hKm_bud : K_max.card + bdryDef G D K_max ≤ 2 * (K_max.card / 2) + D - 1 := by omega
  have hper_h : ∀ h ∈ C_br, layerW F h ≤ Δ + (Us h).card + (countGe b_m h) / 2 := by
    intro h hh
    have hhI := Finset.mem_Icc.mp (hCbr_sub hh)
    obtain ⟨hcb_pos, hWh_le, hcb_bud⟩ := hprops h hh
    have hcb_le_card : countGe b_m h ≤ K_max.card := by
      have h4 : 4 * countGe b_m h ≤ (h + 1) * countGe b_m h := Nat.mul_le_mul_right _ (by omega)
      change (h + 1) * countGe b_m h ≤ K_max.card + bdryDef G D K_max at hcb_bud
      omega
    have hfrac := brA_fractional_Kmax_split (by omega : 2 ≤ h) hnd hdisj hcomp hKm
      (hUdeg h (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) ha_mv hb_mv hArr_m hcb_pos hcb_le_card
    exact nat_frac_div_ub (isValidSeq_length_pos ha_mv) hWh_le hfrac
  set S_cb := ∑ h ∈ C_br, (countGe b_m h) / 2
  have h2S_le : 2 * S_cb ≤ ∑ h ∈ C_br, countGe b_m h := by
    dsimp only [S_cb]; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun h _ => Nat.mul_div_le (countGe b_m h) 2
  have hh₁_I := Finset.mem_Icc.mp (hCbr_sub hh₁_mem)
  have hcb₀_ge2 : 2 ≤ countGe b_m h₀ := by
    have hp0 := hper_h h₀ hh₀_br
    dsimp only [F, Δ] at hh₀_gt hp0; omega
  have hcb₁_ge2 : 2 ≤ countGe b_m h₁ :=
    le_trans hcb₀_ge2 (ns_countGe_antitone b_m (Finset.min'_le C_br h₀ hh₀_br))
  have h6_le : 6 ≤ h₁ * countGe b_m h₁ := by nlinarith only [hh₁_I.1, hcb₁_ge2]
  have hbud_m : h₁ * countGe b_m h₁ + ∑ h ∈ C_br, countGe b_m h ≤ K_max.card + bdryDef G D K_max := hbud
  have hScb_ub : 2 * S_cb ≤ 2 * (K_max.card / 2) + D - 7 := by
    have hle := le_trans hbud_m hKm_bud
    have hKm2 : 5 ≤ 2 * (K_max.card / 2) := by omega
    linarith only [h2S_le, h6_le, hle, hD, hKm2,
      Nat.sub_add_cancel (show 7 ≤ 2 * (K_max.card / 2) + D by omega),
      Nat.sub_add_cancel (show 1 ≤ 2 * (K_max.card / 2) + D by omega)]
  refine ⟨hforb, S_cb, ?_, hScb_ub⟩
  calc ∑ h ∈ C_br, (layerW F h - (Δ + (Us h).card))
      ≤ ∑ h ∈ C_br, (countGe b_m h) / 2 := Finset.sum_le_sum fun h hh => by
          have := hper_h h hh; omega
    _ = S_cb := rfl
private lemma brA_err_sum_W3_local {D W ec e3 e4 e5 e6 : ℕ}
    (hD : 5 ≤ D) (hW3 : 3 ≤ W) (hDW : D * W ≤ 2 * ec)
    (he3 : 2 * e3 ≤ D - 3) (he4 : 10 * e4 ≤ 3 * D - 4)
    (he5 : 6 * e5 ≤ D - 2) (he6 : 14 * e6 ≤ D - 4) :
    2 * W - 1 + (e3 + e4 + e5 + e6) ≤ ec := by
  have h2 : (D - 4) * 3 ≤ (D - 4) * W := Nat.mul_le_mul_left (D - 4) hW3
  have h3 : (D - 4) * W + 4 * W = D * W := by zify [show 4 ≤ D by omega]; ring
  omega
private lemma brA_err_sum_W2_local {D ec e3 e4 e5 e6 : ℕ}
    (hD : 5 ≤ D) (hDe : D ≤ ec)
    (he3 : 2 * e3 ≤ D - 3) (he4 : 10 * e4 ≤ 3 * D - 4)
    (he5 : 6 * e5 ≤ D - 2) (he6 : 14 * e6 ≤ D - 4) :
    (e3 = 0 → 3 + (e3 + e4 + e5 + e6) ≤ ec) ∧
    (e6 = 0 → 3 + (e3 + e4 + e5 + e6) ≤ ec) ∧
    (8 * e3 ≤ 3 * D - 28 → 7 ≤ D → 3 + (e3 + e4 + e5 + e6) ≤ ec) := by
  refine ⟨fun h0 => by subst h0; omega, fun h0 => by subst h0; omega, fun h36 hD7 => ?_⟩
  omega
lemma brA_Csh_err_sum_le {N D : ℕ} (hD : 5 ≤ D)
    {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint) (hK2 : 2 ≤ Ks.length)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)} {Us : ℕ → Finset (Fin N)}
    (hUdeg3 : ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us 3)).degree w ≤ 2)
    {K_max : Finset (Fin N)} (hKm : K_max ∈ Ks) (hKmax : ∀ K ∈ Ks, K.card / 2 ≤ K_max.card / 2)
    {W : ℕ} (hW2 : 2 ≤ W)
    (hWtop_2e : D * W ≤ 2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    {C_sh : Finset ℕ} (hCsh_sub : C_sh ⊆ Finset.Icc 3 (D - 1))
    (hCsh_big : ∀ h ∈ C_sh, ChitHu1BigAt D G n m d S Ks X Us K_max h) :
    let F := shiftFam n m d S 0
    let Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
    (∑ h ∈ C_sh, ((layerW F h - Δ) - (Us h).card)) + (2 * W - 1) ≤
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum := by
  intro F Δ
  set e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
  have hKmD : D ≤ 2 * (K_max.card / 2) := oddDegDComp_two_mul_w_ge_D (hcomp K_max hKm)
  let errOf : ℕ → ℕ := fun h => if h ∈ C_sh then (layerW F h - Δ) - (Us h).card else 0
  have herr_ge7 : ∀ h, 7 ≤ h → errOf h = 0 := fun h hh7 => by
    dsimp only [errOf]; split_ifs with hh
    · rcases hCsh_big h hh with hneg | ⟨_, _, W_blue, _, _, _, _, hKm_Wb, hbud, hle⟩
      · dsimp only [F, Δ] at *; omega
      · have h7 := (chit_no2T_err_bounds (by omega) (by omega : 3 ≤ h) (by omega) hbud).2.2.2.2 hh7
        dsimp only [F, Δ] at *; omega
    · rfl
  have herr3 : 2 * errOf 3 ≤ D - 3 := by
    dsimp only [errOf]; split_ifs with hh
    · rcases hCsh_big 3 hh with hneg | ⟨_, _, W_blue, _, _, _, _, hKm_Wb, hbud, hle⟩
      · dsimp only [F, Δ] at *; omega
      · have h3 := (chit_no2T_err_bounds (by omega) (by omega : 3 ≤ 3) (by omega) hbud).1 rfl
        dsimp only [F, Δ] at *; omega
    · omega
  have herr4 : 10 * errOf 4 ≤ 3 * D - 4 := by
    dsimp only [errOf]; split_ifs with hh
    · rcases hCsh_big 4 hh with hneg | ⟨_, _, W_blue, _, _, _, _, hKm_Wb, hbud, hle⟩
      · dsimp only [F, Δ] at *; omega
      · have h4 := (chit_no2T_err_bounds (by omega) (by omega : 3 ≤ 4) (by omega) hbud).2.1 rfl
        dsimp only [F, Δ] at *; omega
    · omega
  have herr5 : 6 * errOf 5 ≤ D - 2 := by
    dsimp only [errOf]; split_ifs with hh
    · rcases hCsh_big 5 hh with hneg | ⟨_, _, W_blue, _, _, _, _, hKm_Wb, hbud, hle⟩
      · dsimp only [F, Δ] at *; omega
      · have h5 := (chit_no2T_err_bounds (by omega) (by omega : 3 ≤ 5) (by omega) hbud).2.2.1 rfl
        dsimp only [F, Δ] at *; omega
    · omega
  have herr6 : 14 * errOf 6 ≤ D - 4 := by
    dsimp only [errOf]; split_ifs with hh
    · rcases hCsh_big 6 hh with hneg | ⟨_, _, W_blue, _, _, _, _, hKm_Wb, hbud, hle⟩
      · dsimp only [F, Δ] at *; omega
      · have h6 := (chit_no2T_err_bounds (by omega) (by omega : 3 ≤ 6) (by omega) hbud).2.2.2.1 rfl
        dsimp only [F, Δ] at *; omega
    · omega
  set E_err := errOf 3 + errOf 4 + errOf 5 + errOf 6
  have hsum_le : ∑ h ∈ C_sh, ((layerW F h - Δ) - (Us h).card) ≤ E_err := by
    have h1 : ∑ h ∈ C_sh, ((layerW F h - Δ) - (Us h).card) = ∑ h ∈ C_sh, errOf h :=
      Finset.sum_congr rfl fun h hh => by dsimp only [errOf]; rw [if_pos hh]
    rw [h1, ← Finset.sum_filter_ne_zero (s := C_sh)]
    have hsub : C_sh.filter (fun h => errOf h ≠ 0) ⊆ ({3, 4, 5, 6} : Finset ℕ) := fun h hh => by
      rcases Finset.mem_filter.mp hh with ⟨hhC, hne⟩
      have hlt7 : h < 7 := by by_contra hge; exact hne (herr_ge7 h (not_lt.mp hge))
      have hhI := Finset.mem_Icc.mp (hCsh_sub hhC)
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have h3456 : ∑ h ∈ ({3, 4, 5, 6} : Finset ℕ), errOf h = E_err := by
      rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_pair (by omega)]
      dsimp only [E_err]; ring
    exact le_trans (Finset.sum_le_sum_of_subset hsub) (le_of_eq h3456)
  have hW_ec : 2 * W - 1 + E_err ≤ e_const := by
    by_cases hW3 : 3 ≤ W
    · exact brA_err_sum_W3_local hD hW3 hWtop_2e herr3 herr4 herr5 herr6
    · have hWeq2 : W = 2 := by omega
      have hDe : D ≤ e_const := by rw [hWeq2] at hWtop_2e; omega
      have hw2 := brA_err_sum_W2_local hD hDe herr3 herr4 herr5 herr6
      rw [show 2 * W - 1 = 3 by omega]
      by_cases he3_0 : errOf 3 = 0
      · exact hw2.1 he3_0
      · by_cases he6_0 : errOf 6 = 0
        · exact hw2.2.1 he6_0
        · have h3C : 3 ∈ C_sh := by by_contra hn; dsimp only [errOf] at he3_0; rw [if_neg hn] at he3_0; exact he3_0 rfl
          have h6C : 6 ∈ C_sh := by by_contra hn; dsimp only [errOf] at he6_0; rw [if_neg hn] at he6_0; exact he6_0 rfl
          have hD7 : 7 ≤ D := by have := (Finset.mem_Icc.mp (hCsh_sub h6C)).2; omega
          rcases hCsh_big 3 h3C with hneg3 | ⟨x₃, hx₃, _, hpx₃, hcv₃, hW3_la, hbig3, _, _, _⟩
          · dsimp only [errOf, F, Δ] at he3_0 hneg3; rw [if_pos h3C] at he3_0; omega
          · rcases hCsh_big 6 h6C with hneg6 | ⟨x₆, hx₆, Wb₆, hpx₆, _, _, _, hKm_Wb₆, _, hle6⟩
            · dsimp only [errOf, F, Δ] at he6_0 hneg6; rw [if_pos h6C] at he6_0; omega
            · have hcb6_ge : K_max.card / 2 + 2 ≤ countGe (m.drop (d - x₆)) 6 := by
                dsimp only [errOf, F, Δ] at he6_0 hle6; rw [if_pos h6C] at he6_0; omega
              have h36' : 8 * errOf 3 ≤ 3 * D - 28 := by
                have hb := chit_h3_h6_deg_pack_bound hD7 hdeg hn hm hS hG hnd hdisj hK2 hcomp
                  hUdeg3 hKm hKmax hx₃ hx₆ hpx₃ hpx₆ hW3_la hcv₃ hbig3 hcb6_ge
                dsimp only [errOf, F, Δ]; rw [if_pos h3C]; exact hb
              exact hw2.2.2 h36' hD7
  omega
end Erdos561
end Mod310
section Mod311
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma brA_lt_k1_Cbig_false {N D : ℕ}
    {G : SimpleGraph (Fin N)}
    {F : Finset (List ℕ × List ℕ)}
    {a_top b_top : List ℕ} (ha_v : IsValidSeq a_top) (hb_v : IsValidSeq b_top)
    (hArr_ab : Arrows G (starForestL a_top) (starForestL b_top))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X U_B : Finset (Fin N)} {K_red : Finset (Finset (Fin N))}
    (hKred_sub : K_red ⊆ Ks.toFinset)
    {C C_big : Finset ℕ}
    (hCbig_eq : C_big = C.filter (fun h =>
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card < layerW F h))
    (hCbig_ne : C_big.Nonempty)
    (hC_le_s : ∀ h ∈ C, layerW F h ≤ a_top.length - 1)
    (hlt_t : (∑ K ∈ Ks.toFinset \ K_red, K.card / 2) + X.card + U_B.card +
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U_B).edgeSet.ncard <
      b_top.length) :
    False := by
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set H₂ := deleteVertsEdges H U_B
  set K_out := Ks.toFinset \ K_red
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => G.Adj x y ∧ (∃ K ∈ K_red, x ∈ K ∧ y ∈ K)
      symm := ⟨fun _ _ ⟨h1, K, hK, hx, hy⟩ => ⟨h1.symm, K, hK, hy, hx⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  rcases hArr_ab R (fun _ _ h => h.1) with ⟨⟨cA⟩⟩ | ⟨⟨cB⟩⟩
  · have hR_cov : ∀ x y, R.Adj x y →
        (∃ K ∈ K_red, x ∈ K ∧ y ∈ K) ∨ x ∈ (∅ : Finset (Fin N)) ∨ y ∈ (∅ : Finset (Fin N)) ∨
        x ∈ (∅ : Finset (Fin N)) ∨ y ∈ (∅ : Finset (Fin N)) ∨ (⊥ : SimpleGraph (Fin N)).Adj x y :=
      fun _ _ h => Or.inl h.2
    have hla := blue_starForest_le_starCover (Ks₂ := K_red) (X := ∅) (U₂ := ∅) (H₂ := ⊥) ha_v hR_cov cA
    simp only [Finset.card_empty, SimpleGraph.edgeSet_bot, Set.ncard_empty, add_zero] at hla
    have hle_all : ∑ K ∈ K_red, K.card / 2 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum := by
      have hw_eq : (Ks.map (fun K => K.card / 2)).sum = (Ks.map (fun K => (K.card - 1) / 2)).sum := by
        congr 1; exact List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega
      rw [← hw_eq, ← List.sum_toFinset _ hnd]
      exact Finset.sum_le_sum_of_subset hKred_sub
    obtain ⟨h₀, hh₀⟩ := hCbig_ne
    have hf := Finset.mem_filter.mp (hCbig_eq ▸ hh₀)
    have hs_ge := hC_le_s h₀ hf.1
    omega
  · have hB_cov : ∀ x y, (G \ R).Adj x y →
        (∃ K ∈ K_out, x ∈ K ∧ y ∈ K) ∨ x ∈ X ∨ y ∈ X ∨ x ∈ U_B ∨ y ∈ U_B ∨ H₂.Adj x y := by
      intro x y ⟨hGxy, hnotR⟩
      by_cases hexK : ∃ K ∈ Ks, x ∈ K ∧ y ∈ K
      · obtain ⟨K, hKm, hxK, hyK⟩ := hexK
        by_cases hKr : K ∈ K_red
        · exact absurd ⟨hGxy, K, hKr, hxK, hyK⟩ hnotR
        · exact Or.inl ⟨K, Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hKm, hKr⟩, hxK, hyK⟩
      · have hGrem : (delIntEdgesList G Ks).Adj x y :=
          (delIntEdgesList_adj_iff_l3 G Ks x y).mpr ⟨hGxy, fun K hKm hxy => hexK ⟨K, hKm, hxy⟩⟩
        by_cases hxX : x ∈ X; · exact Or.inr (Or.inl hxX)
        by_cases hyX : y ∈ X; · exact Or.inr (Or.inr (Or.inl hyX))
        by_cases hxU : x ∈ U_B; · exact Or.inr (Or.inr (Or.inr (Or.inl hxU)))
        by_cases hyU : y ∈ U_B; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hyU))))
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨hGrem, hxX, hyX⟩, hxU, hyU⟩))))
    have hlb := blue_starForest_le_starCover (Ks₂ := K_out) (X := X) (U₂ := U_B) (H₂ := H₂) hb_v hB_cov cB
    have hlb' : b_top.length ≤ (∑ K ∈ Ks.toFinset \ K_red, K.card / 2) + X.card + U_B.card +
        (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U_B).edgeSet.ncard := hlb
    exact Nat.lt_irrefl _ (lt_of_le_of_lt hlb' hlt_t)
lemma brA_u1_witness_err_er_zero {N D : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    {Ks_er : List (Finset (Fin N))} (hnd_er : Ks_er.Nodup)
    (hcomp_er : ∀ K ∈ Ks_er, OddDegDComp G D K) {X : Finset (Fin N)}
    {x h : ℕ} (_hxS : x ∈ S) (hh1 : 1 ≤ h)
    (hpx : (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0)
    (hla : (Ks_er.map (fun K => (K.card - 1) / 2)).sum + X.card + 1 ≤ (n.drop x).length)
    (hcv : 1 ≤ countGe (m.drop (d - x)) h)
    (hWh : layerW (shiftFam n m d S 0) h ≤ (n.drop x).length + countGe (m.drop (d - x)) h - 1) :
    let Δ_er := (Ks_er.map (fun K => (K.card - 1) / 2)).sum + X.card
    let F_er := shiftFam n m (d + Δ_er) (finsetAdd S (achievableSet Ks_er X)) 0
    layerW (shiftFam n m d S 0) h - (Δ_er + layerW F_er h) = 0 := by
  intro Δ_er F_er
  have hw_er : (Ks_er.map (fun K => K.card / 2)).sum = (Ks_er.map (fun K => (K.card - 1) / 2)).sum := by
    congr 1; exact List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hcomp_er K hK); omega
  have hΔ_mem : Δ_er ∈ achievableSet Ks_er X := mem_achievableSet_iff.mpr
    ⟨Ks_er.toFinset, Finset.Subset.rfl, X.card, le_rfl, by rw [List.sum_toFinset _ hnd_er, hw_er]⟩
  have ha_v : IsValidSeq (n.drop x) := (isValidFam_shiftFam hn hm d S 0 _ hpx).1
  have hd := layerW_drop_of_achievable_k0 hn hm hS hpx hnd_er
    (fun K hK => (hcomp_er K hK).hodd) hΔ_mem (h := h) (u := 1) (v := h)
    hh1 (by omega) (by rw [ns_countGe_one_eq_length ha_v]; dsimp only [Δ_er]; omega) (by omega)
  rw [ns_countGe_one_eq_length ha_v] at hd
  change (n.drop x).length + countGe (m.drop (d - x)) h - 1 ≤ Δ_er + layerW F_er h at hd
  omega
lemma brA_C_small_err_er_props {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X K_max : Finset (Fin N)} (hKm : K_max ∈ Ks)
    (hforb : ∀ y ∈ S, (n.drop y, m.drop (d - y)) ∈ shiftFam n m d S 0 →
      ((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card + 1 ≤ (n.drop y).length)
    {h : ℕ} (hhI : h ∈ Finset.Icc 3 D)
    (hChit : max (countGe a_top h + b_top.length - 1)
      (countGe a_top (h - 1) + countGe b_top 2 - 1) < layerW (shiftFam n m d S 0) h)
    (hle_Δ : layerW (shiftFam n m d S 0) h ≤
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (herr_pos : 0 < layerW (shiftFam n m d S 0) h -
      ((((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m
          (d + (((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S (achievableSet (Ks.erase K_max) X)) 0) h)) :
    let F := shiftFam n m d S 0
    let Ks_er := Ks.erase K_max
    let Δ_er := (Ks_er.map (fun K => (K.card - 1) / 2)).sum + X.card
    let Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
    4 ≤ h ∧
    ∃ x ∈ S, ∃ u v : ℕ,
      2 ≤ u ∧ 3 ≤ v ∧ u + v = h + 1 ∧
      (n.drop x, m.drop (d - x)) ∈ F ∧
      1 ≤ countGe (n.drop x) u ∧ countGe (n.drop x) u ≤ Δ_er ∧
      2 ≤ countGe (m.drop (d - x)) v ∧
      layerW F h ≤ countGe (n.drop x) u + countGe (m.drop (d - x)) v - 1 ∧
      layerW F h ≤ countGe a_top u - 1 ∧
      (layerW F h - Δ_er) + (Δ - layerW F h) = K_max.card / 2 := by
  intro F Ks_er Δ_er Δ
  have hnd_er : Ks_er.Nodup := hnd.erase K_max
  have hcomp_er : ∀ K ∈ Ks_er, OddDegDComp G D K := fun K hK => hcomp K (List.mem_of_mem_erase hK)
  have hw_er : (Ks_er.map (fun K => K.card / 2)).sum = (Ks_er.map (fun K => (K.card - 1) / 2)).sum := by
    congr 1; exact List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hcomp_er K hK); omega
  have hΔ_mem : Δ_er ∈ achievableSet Ks_er X := mem_achievableSet_iff.mpr
    ⟨Ks_er.toFinset, Finset.Subset.rfl, X.card, le_rfl, by rw [List.sum_toFinset _ hnd_er, hw_er]⟩
  have hsum_w := ((List.perm_cons_erase hKm).map (fun K => (K.card - 1) / 2)).sum_eq
  rw [List.map_cons, List.sum_cons] at hsum_w
  have hKm_odd := oddDegDComp_card_eq (hcomp K_max hKm)
  have hΔ_eq : Δ = Δ_er + K_max.card / 2 := by dsimp only [Δ, Δ_er, Ks_er]; omega
  obtain ⟨_, _, _, _, x, hxS, u, v, _, hpx, hu1, hv3, huv, hcu, hcv, hWh_le, _, _, _, hWh_ca, _, _⟩ :=
    chit_achiever_props (by omega) hn hm hS hmem haD hb2 hhI hChit
  have ha_v : IsValidSeq (n.drop x) := (isValidFam_shiftFam hn hm d S 0 _ hpx).1
  have hu2 : 2 ≤ u := by
    by_contra hlt2
    have hu_eq : u = 1 := by omega
    have hv_eq : v = h := by omega
    subst u v
    rw [ns_countGe_one_eq_length ha_v] at hWh_le
    have hz := brA_u1_witness_err_er_zero hn hm hS hnd_er hcomp_er hxS
      (by omega) hpx (hforb x hxS hpx) hcv hWh_le
    dsimp only [Ks_er] at hz; omega
  have hcu_le : countGe (n.drop x) u ≤ Δ_er := by
    by_contra hgt; push Not at hgt
    have hd := layerW_drop_of_achievable_k0 hn hm hS hpx hnd_er
      (fun K hK => (hcomp_er K hK).hodd) hΔ_mem (h := h) (u := u) (v := v)
      (by have := (Finset.mem_Icc.mp hhI).1; omega) (by omega) hgt (by omega)
    dsimp only [F, Ks_er, Δ_er] at hd herr_pos hWh_le; omega
  dsimp only [F, Δ] at hle_Δ ⊢
  exact ⟨by omega, x, hxS, u, v, hu2, hv3, huv, hpx, hcu, hcu_le, by omega, hWh_le, hWh_ca, by omega⟩
private lemma sum_Icc_antitone_diff {f : ℕ → ℕ} (hf : ∀ u v, u ≤ v → f v ≤ f u)
    (h₀ : ℕ) (hh₀ : 1 ≤ h₀) (k : ℕ) :
    ∑ h ∈ Finset.Icc h₀ (h₀ + k), (f (h - 1) - f h) = f (h₀ - 1) - f (h₀ + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hI : Finset.Icc h₀ (h₀ + (k + 1)) = insert (h₀ + k + 1) (Finset.Icc h₀ (h₀ + k)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI, Finset.sum_insert (by simp), ih]
    have h1 : f (h₀ + k + 1) ≤ f (h₀ + k) := hf _ _ (by omega)
    have h2 : f (h₀ + k) ≤ f (h₀ - 1) := hf _ _ (by omega)
    rw [show h₀ + k + 1 - 1 = h₀ + k by omega, show h₀ + (k + 1) = h₀ + k + 1 by omega]
    omega
lemma brA_AB_err_sum_le_of_gt_er {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X K_max : Finset (Fin N)} (hKm : K_max ∈ Ks)
    {B C J_lt : Finset ℕ} (hJ_sub : J_lt ⊆ Finset.Icc 3 D)
    (hWh_A : ∀ h ∈ Finset.Icc 2 D \ (B ∪ C),
      layerW (shiftFam n m d S 0) h ≤ countGe a_top h + b_top.length - 1)
    (hWh_B : ∀ h ∈ B, layerW (shiftFam n m d S 0) h ≤ countGe a_top (h - 1) + countGe b_top 2 - 1)
    (hgt_t : ((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card < b_top.length) :
    let F := shiftFam n m d S 0
    let Ks_er := Ks.erase K_max
    let Δ_er := (Ks_er.map (fun K => (K.card - 1) / 2)).sum + X.card
    let F_er := shiftFam n m (d + Δ_er) (finsetAdd S (achievableSet Ks_er X)) 0
    ∑ h ∈ J_lt \ C, (layerW F h - (Δ_er + layerW F_er h)) ≤ countGe b_top 2 - 2 := by
  intro F Ks_er Δ_er F_er
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_v : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_v : IsValidSeq b_top := (hF_val _ hmem).2
  have hnd_er : Ks_er.Nodup := hnd.erase K_max
  have hcomp_er : ∀ K ∈ Ks_er, OddDegDComp G D K := fun K hK => hcomp K (List.mem_of_mem_erase hK)
  have hw_er : (Ks_er.map (fun K => K.card / 2)).sum = (Ks_er.map (fun K => (K.card - 1) / 2)).sum := by
    congr 1; exact List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hcomp_er K hK); omega
  have hΔ_mem : Δ_er ∈ achievableSet Ks_er X := mem_achievableSet_iff.mpr
    ⟨Ks_er.toFinset, Finset.Subset.rfl, X.card, le_rfl, by rw [List.sum_toFinset _ hnd_er, hw_er]⟩
  have hcb2_le_t : countGe b_top 2 ≤ b_top.length := List.length_filter_le ..
  have hcb2_pos : 1 ≤ countGe b_top 2 :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe hb_v.2.2 (isValidSeq_length_pos hb_v) 2).mp (by omega))
  have hcaD_pos : 1 ≤ countGe a_top D :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe ha_v.2.2 (isValidSeq_length_pos ha_v) D).mp (by omega))
  have hAB := brA_Jlt_AB_err_ub (X := X) hD hn hm hS hmem haD hb2 hnd hcomp hKm hWh_A hWh_B
  let err_er : ℕ → ℕ := fun h => layerW F h - (Δ_er + layerW F_er h)
  have hA_zero : ∀ h ∈ (J_lt \ C) \ B, err_er h = 0 := fun h hh => by
    rcases Finset.mem_sdiff.mp hh with ⟨hhJC, hhB⟩
    rcases Finset.mem_sdiff.mp hhJC with ⟨hhJ, hhC⟩
    have hhA : h ∈ Finset.Icc 3 D \ (B ∪ C) :=
      Finset.mem_sdiff.mpr ⟨hJ_sub hhJ, fun hbc => (Finset.mem_union.mp hbc).elim hhB hhC⟩
    exact Nat.sub_eq_zero_of_le ((hAB.1 h hhA).1 hgt_t)
  set JB := (J_lt \ C) ∩ B
  have hsplit_JB : ∑ h ∈ J_lt \ C, err_er h = ∑ h ∈ JB, err_er h := by
    have hdiff : (J_lt \ C) \ JB = (J_lt \ C) \ B := by
      ext x; simp only [JB, Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hz : ∑ h ∈ (J_lt \ C) \ JB, err_er h = 0 := by
      rw [hdiff]; exact Finset.sum_eq_zero hA_zero
    have hadd := Finset.sum_sdiff (Finset.inter_subset_left : JB ⊆ J_lt \ C) (f := err_er)
    rw [← hadd, hz, zero_add]
  rw [hsplit_JB]
  set B_pos := JB.filter (fun h => 0 < err_er h)
  have hsum_pos : ∑ h ∈ JB, err_er h = ∑ h ∈ B_pos, err_er h := by
    rw [← Finset.sum_filter_ne_zero]; congr 1; ext h
    simp only [B_pos, Finset.mem_filter, Nat.pos_iff_ne_zero]
  rw [hsum_pos]
  by_cases hne : B_pos.Nonempty
  · set h₀ := B_pos.min' hne
    have hh₀_mem : h₀ ∈ B_pos := Finset.min'_mem B_pos hne
    have hBpos_sub : B_pos ⊆ Finset.Icc h₀ D := fun h hh => by
      have hhJB := (Finset.mem_filter.mp hh).1
      have hhJ := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hhJB).1).1
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le B_pos h hh, (Finset.mem_Icc.mp (hJ_sub hhJ)).2⟩
    have hh₀_I3 : h₀ ∈ Finset.Icc 3 D :=
      hJ_sub (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hh₀_mem).1).1).1
    have hh₀_B : h₀ ∈ B := (Finset.mem_inter.mp (Finset.mem_filter.mp hh₀_mem).1).2
    have hcah0_le : countGe a_top (h₀ - 1) ≤ Δ_er := by
      by_contra hgt; push Not at hgt
      have hd := layerW_drop_of_achievable_k0 hn hm hS hmem hnd_er
        (fun K hK => (hcomp_er K hK).hodd) hΔ_mem (h := h₀) (u := h₀ - 1) (v := 2)
        (by have := (Finset.mem_Icc.mp hh₀_I3).1; omega)
        (by have := (Finset.mem_Icc.mp hh₀_I3).1; omega) hgt (by dsimp only [Δ_er]; omega)
      have hWh0 := hWh_B h₀ hh₀_B
      have hpos0 := (Finset.mem_filter.mp hh₀_mem).2
      dsimp only [err_er, F, Ks_er, Δ_er, F_er] at hpos0 hd hWh0; omega
    have hper : ∀ h ∈ B_pos,
        err_er h + (b_top.length - countGe b_top 2) ≤ countGe a_top (h - 1) - countGe a_top h := fun h hh => by
      have hhJB := (Finset.mem_filter.mp hh).1
      have hhpos := (Finset.mem_filter.mp hh).2
      have hhB : h ∈ B := (Finset.mem_inter.mp hhJB).2
      have hhI3 : h ∈ Finset.Icc 3 D := hJ_sub (Finset.mem_sdiff.mp (Finset.mem_inter.mp hhJB).1).1
      have hub := (hAB.2 h (Finset.mem_inter.mpr ⟨hhB, hhI3⟩)).2 hgt_t
      have hcah_pos : 1 ≤ countGe a_top h :=
        le_trans hcaD_pos (ns_countGe_antitone a_top (Finset.mem_Icc.mp hhI3).2)
      change err_er h ≤ (countGe a_top (h - 1) + countGe b_top 2 - 1) - (countGe a_top h + b_top.length - 1) at hub
      omega
    have hsum1 := Finset.sum_le_sum hper
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum1
    have htele : ∑ h ∈ B_pos, (countGe a_top (h - 1) - countGe a_top h) ≤
        countGe a_top (h₀ - 1) - countGe a_top D := by
      have h1 := Finset.sum_le_sum_of_subset (f := fun h => countGe a_top (h - 1) - countGe a_top h) hBpos_sub
      have hh₀_le_D := (Finset.mem_Icc.mp hh₀_I3).2
      have h2 := sum_Icc_antitone_diff (fun u v huv => ns_countGe_antitone a_top huv)
        h₀ (by have := (Finset.mem_Icc.mp hh₀_I3).1; omega) (D - h₀)
      rw [show h₀ + (D - h₀) = D by omega] at h2
      exact le_trans h1 (le_of_eq h2)
    have hcard_pos : 1 ≤ B_pos.card := Finset.card_pos.mpr hne
    have hmul_ge : b_top.length - countGe b_top 2 ≤ B_pos.card * (b_top.length - countGe b_top 2) :=
      Nat.le_mul_of_pos_left _ hcard_pos
    dsimp only [Ks_er, Δ_er] at hgt_t hcah0_le ⊢
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; omega
lemma brA_e_er_lb {N D W : ℕ} (hD : 5 ≤ D) (hW2 : 2 ≤ W) {G : SimpleGraph (Fin N)}
    {Ks : List (Finset (Fin N))} (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {K_max : Finset (Fin N)} (hKm : K_max ∈ Ks)
    (hWtop_2e : D * W ≤ 2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum) :
    let Ks_er := Ks.erase K_max
    let e_er := (Ks_er.map (fun K => (D - bdryDef G D K) / 2)).sum
    D * (W - 1) ≤ 2 * e_er ∧
    e_er ≤ (Ks_er.map (fun K => (K.card - 1) / 2)).sum := by
  intro Ks_er e_er
  have hperm := ((List.perm_cons_erase hKm).map (fun K => (D - bdryDef G D K) / 2)).sum_eq
  rw [List.map_cons, List.sum_cons] at hperm
  have he_max : 2 * ((D - bdryDef G D K_max) / 2) ≤ D := by omega
  have hDW : D * (W - 1) + D = D * W := by zify [show 1 ≤ W by omega]; ring
  constructor
  · dsimp only [e_er, Ks_er] at *; omega
  · exact List.sum_le_sum fun K hK => by
      have hKc := hcomp K (List.mem_of_mem_erase hK)
      have := oddDegDComp_two_mul_w_ge_D hKc
      have := oddDegDComp_card_eq hKc
      omega
end Erdos561
end Mod311
section Mod312
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma brA_gt_er_ca2_le_wmax {N D : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X K_max : Finset (Fin N)} (hKm : K_max ∈ Ks)
    (hW2_val : layerW (shiftFam n m d S 0) 2 = countGe a_top 2 + b_top.length - 1)
    (h2_trap : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) 0) 2 <
      layerW (shiftFam n m d S 0) 2)
    (hgt_t : ((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card < b_top.length) :
    countGe a_top 2 ≤ K_max.card / 2 := by
  by_contra hgt_a; push Not at hgt_a
  have hb_v : IsValidSeq b_top := (isValidFam_shiftFam hn hm d S 0 _ hmem).2
  have hy_ach : K_max.card / 2 ∈ achievableSet Ks X := mem_achievableSet_iff.mpr
    ⟨{K_max}, Finset.singleton_subset_iff.mpr (List.mem_toFinset.mpr hKm), 0, Nat.zero_le _, by simp⟩
  have hperm := ((List.perm_cons_erase hKm).map (fun K => (K.card - 1) / 2)).sum_eq
  rw [List.map_cons, List.sum_cons] at hperm
  have hKm_odd := oddDegDComp_card_eq (hcomp K_max hKm)
  have hd := layerW_drop_of_achievable_k0 hn hm hS hmem hnd
    (fun K hK => (hcomp K hK).hodd) hy_ach (h := 2) (u := 2) (v := 1)
    (by omega) (by omega) hgt_a
    (by rw [ns_countGe_one_eq_length hb_v]; omega)
  rw [ns_countGe_one_eq_length hb_v, ← hW2_val] at hd
  omega
lemma brA_C_exact_balance {N D : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} {d : ℕ} {S : Finset ℕ}
    {Ks : List (Finset (Fin N))} {X : Finset (Fin N)} {Us : ℕ → Finset (Fin N)}
    {K_max : Finset (Fin N)}
    {C C_big : Finset ℕ}
    (hCbig_eq : C_big = C.filter (fun h =>
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card < layerW (shiftFam n m d S 0) h)) :
    let F := shiftFam n m d S 0
    let Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
    let C_sh := C_big.filter (fun h => ChitHu1BigAt D G n m d S Ks X Us K_max h)
    let C_br_pos := (C_big.filter (fun h => ¬ ChitHu1BigAt D G n m d S Ks X Us K_max h)).filter
      (fun h => Δ + (Us h).card < layerW F h)
    let δ_lo := ∑ h ∈ C \ C_big, (Δ - layerW F h)
    let un_big := ∑ h ∈ C_big, ((Δ + (Us h).card) - layerW F h)
    let err_sh := ∑ h ∈ C_sh, ((layerW F h - Δ) - (Us h).card)
    let err_br := ∑ h ∈ C_br_pos, ((layerW F h - Δ) - (Us h).card)
    (∑ h ∈ C, layerW F h) + δ_lo + un_big =
      C.card * Δ + (∑ h ∈ C_big, (Us h).card) + err_sh + err_br := by
  intro F Δ C_sh C_br_pos δ_lo un_big err_sh err_br
  have hCbig_sub : C_big ⊆ C := hCbig_eq ▸ Finset.filter_subset _ C
  have hsplit_C : ∑ h ∈ C, layerW F h =
      (∑ h ∈ C \ C_big, layerW F h) + (∑ h ∈ C_big, layerW F h) :=
    (Finset.sum_sdiff hCbig_sub).symm
  have hcard_C : (C \ C_big).card + C_big.card = C.card := Finset.card_sdiff_add_card_eq_card hCbig_sub
  have hlo_id : (∑ h ∈ C \ C_big, layerW F h) + δ_lo = (C \ C_big).card * Δ := by
    dsimp only [δ_lo]
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ h ∈ C \ C_big, layerW F h + (Δ - layerW F h) = Δ := fun h hh => by
      have hmem := Finset.mem_sdiff.mp hh
      have hnlt : ¬ Δ < layerW F h := fun hlt =>
        hmem.2 (hCbig_eq ▸ Finset.mem_filter.mpr ⟨hmem.1, hlt⟩)
      omega
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul]
  let C_br := C_big.filter (fun h => ¬ ChitHu1BigAt D G n m d S Ks X Us K_max h)
  have hbig_id : (∑ h ∈ C_big, layerW F h) + un_big =
      C_big.card * Δ + (∑ h ∈ C_big, (Us h).card) +
        ∑ h ∈ C_big, ((layerW F h - Δ) - (Us h).card) := by
    dsimp only [un_big]
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ h ∈ C_big, layerW F h + ((Δ + (Us h).card) - layerW F h) =
        (Δ + (Us h).card) + ((layerW F h - Δ) - (Us h).card) := fun h _ => by omega
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, smul_eq_mul]
  have hsplit_err : ∑ h ∈ C_big, ((layerW F h - Δ) - (Us h).card) =
      err_sh + ∑ h ∈ C_br, ((layerW F h - Δ) - (Us h).card) := by
    dsimp only [err_sh, C_sh, C_br]
    exact (Finset.sum_filter_add_sum_filter_not C_big
      (fun h => ChitHu1BigAt D G n m d S Ks X Us K_max h) _).symm
  have hbr_pos_eq : ∑ h ∈ C_br, ((layerW F h - Δ) - (Us h).card) = err_br := by
    dsimp only [err_br, C_br_pos, C_br]
    rw [← Finset.sum_filter_add_sum_filter_not
      (C_big.filter (fun h => ¬ ChitHu1BigAt D G n m d S Ks X Us K_max h))
      (fun h => Δ + (Us h).card < layerW F h)]
    have hz : ∑ h ∈ (C_big.filter (fun h => ¬ ChitHu1BigAt D G n m d S Ks X Us K_max h)).filter
        (fun h => ¬ (Δ + (Us h).card < layerW F h)), ((layerW F h - Δ) - (Us h).card) = 0 :=
      Finset.sum_eq_zero fun h hh => by have := (Finset.mem_filter.mp hh).2; omega
    rw [hz, add_zero]
  have hmul_C : (C \ C_big).card * Δ + C_big.card * Δ = C.card * Δ := by
    rw [← add_mul, hcard_C]
  linarith only [hsplit_C, hlo_id, hbig_id, hsplit_err, hbr_pos_eq, hmul_C]
lemma brA_C_bound_or_deficit {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint) (hK2 : 2 ≤ Ks.length)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)} {Us : ℕ → Finset (Fin N)}
    (hUdeg : ∀ v ∈ Finset.Icc 2 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) (Us v)).degree w ≤ v - 1)
    {K_max : Finset (Fin N)} (hKm : K_max ∈ Ks) (hKmax : ∀ K ∈ Ks, K.card / 2 ≤ K_max.card / 2)
    (hca2_Δ : countGe a_top 2 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    {W : ℕ} (hW2 : 2 ≤ W)
    (hWtop_2e : D * W ≤ 2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    {C C_big : Finset ℕ} (hC_sub : C ⊆ Finset.Icc 3 D)
    (hCbig_eq : C_big = C.filter (fun h =>
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card < layerW (shiftFam n m d S 0) h))
    (hCbig_sub : C_big ⊆ Finset.Icc 3 (D - 1))
    (hChit_cond : ∀ h ∈ C,
      max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) <
        layerW (shiftFam n m d S 0) h) :
    let F := shiftFam n m d S 0
    let Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
    let Δ_er := ((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum + X.card
    let e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
    let C_sh := C_big.filter (fun h => ChitHu1BigAt D G n m d S Ks X Us K_max h)
    let C_br_pos := (C_big.filter (fun h => ¬ ChitHu1BigAt D G n m d S Ks X Us K_max h)).filter
      (fun h => Δ + (Us h).card < layerW F h)
    let δ_lo := ∑ h ∈ C \ C_big, (Δ - layerW F h)
    let un_big := ∑ h ∈ C_big, ((Δ + (Us h).card) - layerW F h)
    let err_sh := ∑ h ∈ C_sh, ((layerW F h - Δ) - (Us h).card)
    let err_br := ∑ h ∈ C_br_pos, ((layerW F h - Δ) - (Us h).card)
    (∃ E_err : ℕ, 2 * W - 1 + E_err ≤ e_const ∧
      ∑ h ∈ C, layerW F h ≤ C.card * Δ + (∑ h ∈ C_big, (Us h).card) + E_err) ∨
    (C_br_pos.Nonempty ∧
      (∀ y ∈ S, (n.drop y, m.drop (d - y)) ∈ F → Δ_er + 1 ≤ (n.drop y).length) ∧
      2 * W - 1 + err_sh ≤ e_const ∧
      e_const + δ_lo + un_big < 2 * W - 1 + err_sh + err_br ∧
      2 * err_br ≤ 2 * (K_max.card / 2) + D - 7 ∧
      (∑ h ∈ C, layerW F h) + δ_lo + un_big =
        C.card * Δ + (∑ h ∈ C_big, (Us h).card) + err_sh + err_br) := by
  intro F Δ Δ_er e_const C_sh C_br_pos δ_lo un_big err_sh err_br
  have hbal := brA_C_exact_balance (D := D) (G := G) (n := n) (m := m) (d := d) (S := S)
    (Ks := Ks) (X := X) (Us := Us) (K_max := K_max) hCbig_eq
  change (∑ h ∈ C, layerW F h) + δ_lo + un_big =
    C.card * Δ + (∑ h ∈ C_big, (Us h).card) + err_sh + err_br at hbal
  have hCsh_sub : C_sh ⊆ Finset.Icc 3 (D - 1) :=
    Finset.Subset.trans (Finset.filter_subset _ _) hCbig_sub
  have hCsh_big : ∀ h ∈ C_sh, ChitHu1BigAt D G n m d S Ks X Us K_max h :=
    fun h hh => (Finset.mem_filter.mp hh).2
  have hUdeg3 := hUdeg 3 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hEsh_ec : err_sh + (2 * W - 1) ≤ e_const :=
    brA_Csh_err_sum_le hD hdeg hn hm hS hG hnd hdisj hK2 hcomp hUdeg3 hKm hKmax hW2 hWtop_2e hCsh_sub hCsh_big
  by_cases hle : 2 * W - 1 + err_sh + err_br ≤ e_const + δ_lo + un_big
  · left
    exact ⟨(err_sh + err_br) - (δ_lo + un_big), by omega, by omega⟩
  · right; push Not at hle
    have hne : C_br_pos.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have herr0 : err_br = 0 := by dsimp only [err_br]; rw [hemp, Finset.sum_empty]
      omega
    have hCbr_sub_big : C_br_pos ⊆ C_big :=
      Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hCbr_nbig : ∀ h ∈ C_br_pos, ¬ ChitHu1BigAt D G n m d S Ks X Us K_max h :=
      fun h hh => (Finset.mem_filter.mp (Finset.mem_filter.mp hh).1).2
    obtain ⟨h₀, hh₀⟩ := hne
    have hh₀_gt : Δ + (Us h₀).card < layerW F h₀ := (Finset.mem_filter.mp hh₀).2
    obtain ⟨hforb, S_cb, hScb_sum, hScb_ub⟩ :=
      brA_Cbr_sum_div2_ub hD hn hm hS hG hmem haD hb2 hnd hdisj hK2 hcomp hUdeg hKm hKmax
        hca2_Δ hC_sub hCbig_eq hCbig_sub hChit_cond hCbr_sub_big hCbr_nbig ⟨h₀, hh₀, hh₀_gt⟩
    have herr_le_Scb : err_br ≤ S_cb := by
      have h1 : err_br = ∑ h ∈ C_br_pos, (layerW F h - (Δ + (Us h).card)) :=
        Finset.sum_congr rfl fun h _ => by omega
      rw [h1]; exact hScb_sum
    exact ⟨⟨h₀, hh₀⟩, hforb, by omega, hle, by omega, hbal⟩
end Erdos561
end Mod312
