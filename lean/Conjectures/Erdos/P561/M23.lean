import Mathlib.Order.Lattice.Nat
import Conjectures.Erdos.P561.M04
import Conjectures.Erdos.P561.M08
import Conjectures.Erdos.P561.M14
import Conjectures.Erdos.P561.M15
import Conjectures.Erdos.P561.M17
/- Adapted from github.com/rleshner/erdos-561 (1abd4cd12c3782d22916dbf41f4dfaf26c8f4cbc), MIT License, Copyright (c) 2026 Robert Leshner. -/
section Mod109
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma layerW_antitone_h (F : Finset (List ℕ × List ℕ)) {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂) :
    layerW F h₂ ≤ layerW F h₁ :=
  Finset.card_le_card (fun k hk => by
    rcases Finset.mem_filter.mp hk with ⟨hkI, hge⟩
    exact Finset.mem_filter.mpr ⟨hkI, le_trans hle hge⟩)
lemma countGe_le_add_drop {a : List ℕ} (ha : a.Pairwise (· ≥ ·)) (W₁ h : ℕ) :
    countGe a h ≤ W₁ + countGe (a.drop W₁) h := by
  have heq := ns_countGe_drop_antitone ha W₁ h; omega
lemma pull_top_out_of_drop {a : List ℕ} (ha : IsValidSeq a) {D : ℕ} (hD : 1 ≤ D)
    (hD_ge : ∀ i : Fin a.length, a[i] ≤ D) (W₁ : ℕ) :
    excessSum a + a.length ≤
      countGe a D + (D - 1) * W₁ + (excessSum (a.drop W₁) + (a.drop W₁).length) := by
  have ha' : IsValidSeq (a.drop W₁) ∨ a.drop W₁ = [] := by
    by_cases hlt : W₁ < a.length
    · exact Or.inl (isValidSeq_drop ha W₁ hlt)
    · exact Or.inr (List.drop_eq_nil_of_le (by omega))
  have hsum_a := sum_countGe_eq_excessSum_add_len ha hD_ge
  have hsum_a' : ∑ h ∈ Finset.Icc 1 D, countGe (a.drop W₁) h = excessSum (a.drop W₁) + (a.drop W₁).length := by
    rcases ha' with hv | hnil
    · refine sum_countGe_eq_excessSum_add_len hv (fun i => ?_)
      have hi' : W₁ + i.val < a.length := by have hlt := i.isLt; simp only [List.length_drop] at hlt; omega
      have hget : (a.drop W₁)[i.val]'(i.isLt) = a[W₁ + i.val]'hi' := List.getElem_drop
      change (a.drop W₁)[i.val]'(i.isLt) ≤ D; rw [hget]; exact hD_ge ⟨W₁ + i.val, hi'⟩
    · rw [hnil]; simp [excessSum, countGe]
  rw [← hsum_a, ← hsum_a']
  have hsplit : Finset.Icc 1 D = insert D (Finset.Icc 1 (D - 1)) := by ext x; simp; omega
  have hnot : D ∉ Finset.Icc 1 (D - 1) := by simp; omega
  rw [hsplit, Finset.sum_insert hnot, Finset.sum_insert hnot]
  have hrest : ∑ h ∈ Finset.Icc 1 (D - 1), countGe a h ≤
      (D - 1) * W₁ + ∑ h ∈ Finset.Icc 1 (D - 1), countGe (a.drop W₁) h := by
    calc ∑ h ∈ Finset.Icc 1 (D - 1), countGe a h
        ≤ ∑ h ∈ Finset.Icc 1 (D - 1), (W₁ + countGe (a.drop W₁) h) :=
          Finset.sum_le_sum (fun h _ => countGe_le_add_drop ha.2.2 W₁ h)
      _ = (∑ _h ∈ Finset.Icc 1 (D - 1), W₁) + ∑ h ∈ Finset.Icc 1 (D - 1), countGe (a.drop W₁) h :=
          Finset.sum_add_distrib
      _ = (D - 1) * W₁ + ∑ h ∈ Finset.Icc 1 (D - 1), countGe (a.drop W₁) h := by
          rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; simp
  omega
lemma sum_countGe_telescope {a : List ℕ} (ha : IsValidSeq a) {D : ℕ} (hD : 2 ≤ D)
    {B : Finset ℕ} (hB : B ⊆ Finset.Icc 2 D) :
    (∑ h ∈ B, countGe a (h - 1)) + countGe a D ≤
      (∑ h ∈ B, countGe a h) + (if 2 ∈ B then a.length else countGe a 2) := by
  have hanti : ∀ h, countGe a h ≤ countGe a (h - 1) := fun h => ns_countGe_antitone a (Nat.sub_le h 1)
  have hsub_all : B ⊆ Finset.Icc (if 2 ∈ B then 2 else 3) D := fun h hh => by
    rcases Finset.mem_Icc.mp (hB hh) with ⟨h2, hD'⟩
    split_ifs with h2B
    · exact Finset.mem_Icc.mpr ⟨h2, hD'⟩
    · exact Finset.mem_Icc.mpr ⟨by by_contra hlt; have heq : h = 2 := (by omega); exact h2B (heq ▸ hh), hD'⟩
  have hmono_diff : ∑ h ∈ B, (countGe a (h - 1) - countGe a h) ≤
      ∑ h ∈ Finset.Icc (if 2 ∈ B then 2 else 3) D, (countGe a (h - 1) - countGe a h) :=
    Finset.sum_le_sum_of_subset hsub_all
  have htele : ∀ (L R : ℕ), 1 ≤ L → L ≤ R →
      (∑ h ∈ Finset.Icc L R, (countGe a (h - 1) - countGe a h)) + countGe a R = countGe a (L - 1) := by
    intro L R hL hLR
    induction R with
    | zero => omega
    | succ r ih =>
      by_cases hEq : L = r + 1
      · subst hEq; simp; have hstep := hanti (r + 1); simp only [Nat.add_sub_cancel] at hstep; omega
      · have hLr : L ≤ r := by omega
        rw [show Finset.Icc L (r + 1) = insert (r + 1) (Finset.Icc L r) by ext x; simp; omega,
            Finset.sum_insert (by simp)]
        have hih := ih hLr
        have hstep : countGe a (r + 1) ≤ countGe a r := ns_countGe_antitone a (by omega)
        simp only [Nat.add_sub_cancel]; omega
  have hB_add : (∑ h ∈ B, (countGe a (h - 1) - countGe a h)) + ∑ h ∈ B, countGe a h =
      ∑ h ∈ B, countGe a (h - 1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun h _ => by have := hanti h; omega)
  split_ifs with h2B
  · rw [if_pos h2B] at hmono_diff
    have ht := htele 2 D (by omega) hD
    have hc1 : countGe a 1 = a.length := ns_countGe_one_eq_length ha
    simp only [Nat.reduceSub] at ht; rw [hc1] at ht; omega
  · rw [if_neg h2B] at hmono_diff
    by_cases hD3 : 3 ≤ D
    · have ht := htele 3 D (by omega) hD3
      simp only [Nat.reduceSub] at ht; omega
    · have hBemp : B = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro h hh
        have hmem := Finset.mem_Icc.mp (hB hh); have heq : h = 2 := (by omega); exact h2B (heq ▸ hh)
      subst hBemp; simp; exact ns_countGe_antitone a hD
lemma uncond_forest_bound {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    (hK_odd : Odd K_star.card)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hs'_pos : 1 ≤ a.length - ∑ K ∈ Ks₁, K.card / 2)
    (ht'_pos : 1 ≤ b.length - ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card))
    (ht'_le : b.length - ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card) ≤ K_star.card / 2) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let t' := b.length - (W₂ + X.card)
    let a' := a.drop W₁
    excessSum a' + a'.length + t' ≤ 2 * (K_star.card / 2) + 1 +
      (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard := by
  intro W₁ W₂ t' a'
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  obtain ⟨U_B, hUB_le, _, hUB_e, hUB_end⟩ := greedy_peel_deg_ge H le_rfl (t' - 1)
  have hK_eq : K_star.card = 2 * (K_star.card / 2) + 1 := by rcases hK_odd with ⟨w, hw⟩; omega
  rcases hUB_end with hUB_eq | hUB_deg0
  · let H_R := deleteVertsEdges H U_B
    let R : SimpleGraph (Fin N) :=
      { Adj := fun x y => G.Adj x y ∧
          ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_star ∧ y ∈ K_star) ∨ H_R.Adj x y)
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨K, hKm, hx, hy⟩ => Or.inl ⟨K, hKm, hy, hx⟩)
          (fun h => h.elim (fun ⟨hx, hy⟩ => Or.inr (Or.inl ⟨hy, hx⟩)) (fun hH => Or.inr (Or.inr hH.symm)))⟩⟩
        loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
    rcases hArr R (fun _ _ h => h.1) with ⟨⟨c⟩⟩ | ⟨⟨c⟩⟩
    · have h1 := (red_Kstar_HR_edge_bounds (R := R) (H_R := H_R) (Ks₁ := Ks₁) (K_star := K_star)
        (fun _ _ h => h.2) ha c).1
      dsimp only [a', W₁, t', W₂, H_R, H] at h1 hUB_e hUB_eq ⊢; omega
    · exfalso
      have hB_cov : ∀ x y, (G \ R).Adj x y →
          (∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K) ∨ x ∈ X ∨ y ∈ X ∨ x ∈ U_B ∨ y ∈ U_B ∨ (⊥ : SimpleGraph (Fin N)).Adj x y := by
        intro x y ⟨hG, hnotR⟩
        by_cases hexK : ∃ K ∈ Ks, x ∈ K ∧ y ∈ K
        · obtain ⟨K, hKm, hxK, hyK⟩ := hexK
          by_cases hEq : K = K_star
          · exact absurd ⟨hG, Or.inr (Or.inl ⟨hEq ▸ hxK, hEq ▸ hyK⟩)⟩ hnotR
          · by_cases h1 : K ∈ Ks₁
            · exact absurd ⟨hG, Or.inl ⟨K, h1, hxK, hyK⟩⟩ hnotR
            · exact Or.inl ⟨K, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hEq, List.mem_toFinset.mpr hKm⟩, h1⟩, hxK, hyK⟩
        · have hGrem : (delIntEdgesList G Ks).Adj x y := by
            by_contra hn
            exact hexK (adj_sdiff_delIntEdgesList (G := G) (Ks := Ks) ⟨hG, hn⟩).2
          by_cases hxX : x ∈ X; · exact Or.inr (Or.inl hxX)
          by_cases hyX : y ∈ X; · exact Or.inr (Or.inr (Or.inl hyX))
          by_cases hxU : x ∈ U_B; · exact Or.inr (Or.inr (Or.inr (Or.inl hxU)))
          by_cases hyU : y ∈ U_B; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hyU))))
          exact absurd ⟨hG, Or.inr (Or.inr ⟨⟨hGrem, hxX, hyX⟩, hxU, hyU⟩)⟩ hnotR
      have hle := blue_starForest_le_starCover (Ks₂ := Ks₂) (X := X) (U₂ := U_B) (H₂ := ⊥) hb hB_cov c
      simp only [SimpleGraph.edgeSet_bot, Set.ncard_empty, add_zero] at hle
      dsimp only [Ks₂, t', W₂] at hle hUB_eq ht'_pos; omega
  · have hHR0 : (deleteVertsEdges H U_B).edgeSet.ncard = 0 := by
      have hsum := (deleteVertsEdges H U_B).sum_degrees_eq_twice_card_edges
      have hz : ∑ v : Fin N, (deleteVertsEdges H U_B).degree v = 0 :=
        Finset.sum_eq_zero (fun v _ => by have := hUB_deg0 v; omega)
      have heq : (deleteVertsEdges H U_B).edgeFinset.card = (deleteVertsEdges H U_B).edgeSet.ncard := by
        rw [← Set.ncard_coe_finset, (deleteVertsEdges H U_B).coe_edgeFinset]
      omega
    have hiso := vertex_isolation_bound_with_U ha hb hArr hK hKs₁ (X := X) (U₂ := U_B)
      (by dsimp only [H, W₂, Ks₂, t'] at hHR0 hUB_le ht'_pos ⊢; omega)
      (by dsimp only [H, W₂, Ks₂, t'] at hHR0 hUB_le ht'_pos ht'_le ⊢; omega)
    dsimp only [a', W₁, t', W₂, Ks₂, H] at hiso hHR0 hUB_e hs'_pos ⊢
    have ha'_len : a'.length = a.length - W₁ := List.length_drop
    dsimp only [a', W₁] at ha'_len
    omega
lemma layerW_ge_countGe_add_of_mem {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F)
    {a b : List ℕ} (hmem : (a, b) ∈ F) {h u v : ℕ} (huv : h + 1 ≤ u + v)
    (hcu : 1 ≤ countGe a u) (hcv : 1 ≤ countGe b v) :
    countGe a u + countGe b v - 1 ≤ layerW F h := by
  have single := layerW_singleton_ge_of_countGe (hF _ hmem).1 (hF _ hmem).2 hcu hcv
  refine single.trans ((layerW_antitone_h _ (by omega : h ≤ u + v - 1)).trans ?_)
  have sub : {(a, b)} ⊆ F := Finset.singleton_subset_iff.mpr hmem
  have len : lenFam {(a,b)} ≤ lenFam F := Finset.sup_mono sub
  refine Finset.card_le_card (fun i hi => ?_)
  obtain ⟨range, high⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.Icc_subset_Icc_right (Nat.add_le_add_right len 1) range,
    high.trans (Finset.sup_mono sub)⟩
lemma layerW_drop_of_split {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d Δ : ℕ} {S T : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    {a b : List ℕ} (mem : (a, b) ∈ shiftFam n m d S 0)
    {y h u v : ℕ} (hy : y ∈ T) (hyΔ : y ≤ Δ) (huv : h + 1 ≤ u + v)
    (red : y < countGe a u) (blue : Δ - y < countGe b v) :
    countGe a u + countGe b v - 1 ≤ Δ + layerW (shiftFam n m (d + Δ) (finsetAdd S T) 0) h := by
  obtain ⟨_, x, hx, c, hc, ra, rb⟩ := mem_shiftFam_iff.mp mem
  obtain rfl : c = 0 := Nat.le_zero.mp hc
  simp only [dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))] at ra
  simp only [Nat.sub_zero, dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))] at rb
  have source := isValidFam_shiftFam hn hm d S 0 _ mem
  have ra' := ns_countGe_drop_antitone source.1.2.2 y u
  have rb' := ns_countGe_drop_antitone source.2.2.2 (Δ - y) v
  dsimp only at ra' rb'
  have ne {l : List ℕ} {j t : ℕ} (pos : j < countGe l t) : l.drop j ≠ [] := by
    apply List.ne_nil_of_length_pos
    rw [List.length_drop]
    have bounded : countGe l t ≤ l.length := List.length_filter_le ..
    omega
  have moved : (a.drop y, b.drop (Δ - y)) ∈ shiftFam n m (d + Δ) (finsetAdd S T) 0 := by
    refine mem_shiftFam_iff.mpr ⟨⟨ne red, ne blue⟩, x + y,
      mem_finsetAdd_iff.mpr ⟨x, hx, y, hy, rfl⟩, 0, le_rfl, ?_, ?_⟩
    · simp only [ra, List.drop_drop, dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))]
    · have bound := hS x hx
      simp only [rb, List.drop_drop, Nat.sub_zero,
        dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))]
      congr 1
      omega
  have width := layerW_ge_countGe_add_of_mem (isValidFam_shiftFam hn hm _ _ 0) moved huv
    (by omega : 1 ≤ countGe (a.drop y) u) (by omega : 1 ≤ countGe (b.drop (Δ-y)) v)
  omega
lemma layerW_drop_of_achievable_k0 {N : ℕ} {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    {a b : List ℕ} (hmem : (a, b) ∈ shiftFam n m d S 0)
    {Ks_sub : List (Finset (Fin N))} (hnd_sub : Ks_sub.Nodup)
    (hodd_sub : ∀ K ∈ Ks_sub, Odd K.card) {X : Finset (Fin N)}
    {y : ℕ} (hy : y ∈ achievableSet Ks_sub X)
    {h u v : ℕ} (_hh : 1 ≤ h) (huv : h + 1 ≤ u + v)
    (hcu : y < countGe a u)
    (hcv : ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card) - y < countGe b v) :
    let Δ_sub := (Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card
    countGe a u + countGe b v - 1 ≤
      Δ_sub + layerW (shiftFam n m (d + Δ_sub) (finsetAdd S (achievableSet Ks_sub X)) 0) h := by
  intro Δ_sub
  have same : (Ks_sub.map (fun K => K.card / 2)).sum = (Ks_sub.map (fun K => (K.card - 1) / 2)).sum := by
    congr 1
    exact List.map_congr_left (fun K hK => by rcases hodd_sub K hK with ⟨w, hw⟩; omega)
  have bounded := achievableSet_le_delta hnd_sub hy
  rw [same] at bounded
  exact layerW_drop_of_split hn hm hS hmem hy bounded huv hcu hcv
lemma targetLFam_le_of_subset {F₁ F₂ : Finset (List ℕ × List ℕ)} (hsub : F₁ ⊆ F₂) :
    targetLFam F₁ ≤ targetLFam F₂ := by
  have bound : lenFam F₁ + 1 ≤ lenFam F₂ + 1 := Nat.add_le_add_right (Finset.sup_mono hsub) 1
  rw [targetLFam_eq_sum_of_ge bound]
  exact Finset.sum_le_sum (fun _ _ => Finset.sup_mono hsub)
lemma targetLFam_lt_of_shift {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d k Δ : ℕ} {S T : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d) (allowed : ∀ y ∈ T, y ≤ Δ)
    (nonempty : (shiftFam n m d S k).Nonempty) (positive : 1 ≤ Δ) :
    targetLFam (shiftFam n m (d + Δ) (finsetAdd S T) k) < targetLFam (shiftFam n m d S k) := by
  have sub : finsetAdd S T ⊆ finsetAdd S (Finset.range (Δ + 1)) := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_finsetAdd_iff.mp hz
    exact mem_finsetAdd_iff.mpr ⟨x, hx, y, Finset.mem_range.mpr (Nat.lt_succ_of_le (allowed y hy)), rfl⟩
  refine lt_of_le_of_lt (targetLFam_le_of_subset (shiftFam_mono_S sub)) ?_
  have valid := isValidFam_shiftFam hn hm d S k
  have pos := targetLFam_pos_of_nonempty valid nonempty
  rw [targetLFam_shiftFam_full_shift hn hm d k hS Δ, targetLFam_eq_sum_layerW valid]
  rw [targetLFam_eq_sum_layerW valid] at pos
  obtain ⟨h, hh, high⟩ := (Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp pos
  exact Finset.sum_lt_sum (fun i _ => Nat.sub_le _ _) ⟨h, hh, by omega⟩
lemma targetLFam_sub_lt_k0 {N : ℕ} {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (hFne : (shiftFam n m d S 0).Nonempty)
    {Ks_sub : List (Finset (Fin N))} (hnd_sub : Ks_sub.Nodup)
    (hodd_sub : ∀ K ∈ Ks_sub, Odd K.card) {X : Finset (Fin N)}
    (hDelta_pos : 1 ≤ (Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card) :
    let Δ_sub := (Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card
    targetLFam (shiftFam n m (d + Δ_sub) (finsetAdd S (achievableSet Ks_sub X)) 0) <
      targetLFam (shiftFam n m d S 0) := by
  intro Δ_sub
  refine targetLFam_lt_of_shift hn hm hS (fun y hy => ?_) hFne hDelta_pos
  have same : (Ks_sub.map (fun K => K.card / 2)).sum = (Ks_sub.map (fun K => (K.card - 1) / 2)).sum := by
    congr 1
    exact List.map_congr_left (fun K hK => by rcases hodd_sub K hK with ⟨w, hw⟩; omega)
  simpa only [same] using achievableSet_le_delta hnd_sub hy
lemma d3_sdrop_dichotomy {N : ℕ} {G : SimpleGraph (Fin N)}
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G 3 K)
    {W4 : ℕ} (hW4_ge2 : 2 ≤ W4)
    (hW_econst : 3 * W4 ≤ 2 * (Ks.map (fun K => (3 - bdryDef G 3 K) / 2)).sum)
    {K_star : Finset (Fin N)} (hK_mem : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁_sub : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)} {s t cb2 : ℕ}
    (hW1_lt_s : ∑ K ∈ Ks₁, K.card / 2 < s)
    (hW2r_lt_t : (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card < t)
    (hB2_cb : Bool) (hcb_pos : hB2_cb = true → (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card < cb2) :
    let Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ Ks₂, K.card / 2
    let t' := t - (W₂ + X.card)
    (∃ Ks_sub : List (Finset (Fin N)),
        Ks_sub.Nodup ∧ Ks_sub.Pairwise Disjoint ∧ (∀ K ∈ Ks_sub, K ∈ Ks) ∧
        W4 ≤ (Ks_sub.map (fun K => (3 - bdryDef G 3 K) / 2)).sum ∧
        1 ≤ (Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card ∧
        (Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card < t ∧
        (hB2_cb = true → ∃ y ∈ achievableSet Ks_sub X, y < s ∧
          ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card) - y < cb2)) ∨
      t' + 2 * (Ks.length - 1 - W4) ≤ W₁ := by
  intro Ks₂ W₁ W₂ t'
  have hec_each : ∀ K ∈ Ks, (3 - bdryDef G 3 K) / 2 = 1 := fun K hK => by
    have h1 := (hcomp K hK).hb_le; have h2 := (hcomp K hK).hb_par; omega
  have hK_w_ge2 : ∀ K ∈ Ks, 2 ≤ K.card / 2 := fun K hK => by
    have h1 := (hcomp K hK).hge; rcases (hcomp K hK).hodd with ⟨w, hw⟩; omega
  have hcard_er : (Ks.toFinset.erase K_star).card = Ks.length - 1 := by
    rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr hK_mem), List.toFinset_card_of_nodup hnd]
  have hlen_ge : W4 + 1 ≤ Ks.length := by
    have h1 := selective_drop_Kstar (by omega) hnd hcomp hW4_ge2 hW_econst hK_mem
    have hsum_er : ((Ks.erase K_star).map (fun K => (3 - bdryDef G 3 K) / 2)).sum = Ks.length - 1 := by
      rw [show (Ks.erase K_star).map (fun K => (3 - bdryDef G 3 K) / 2) = (Ks.erase K_star).map (fun _ => 1) from
            List.map_congr_left (fun K hK => hec_each K (List.mem_of_mem_erase hK))]
      simp [List.length_erase_of_mem hK_mem]
    omega
  have hdisj_sub_of : ∀ S_sub : Finset (Finset (Fin N)), S_sub ⊆ Ks.toFinset →
      S_sub.toList.Nodup ∧ S_sub.toList.Pairwise Disjoint ∧ (∀ K ∈ S_sub.toList, K ∈ Ks) ∧
      (S_sub.toList.map (fun K => (3 - bdryDef G 3 K) / 2)).sum = S_sub.card ∧
      (S_sub.toList.map (fun K => (K.card - 1) / 2)).sum = ∑ K ∈ S_sub, K.card / 2 := fun S_sub hSsub => by
    have hnd_s := Finset.nodup_toList S_sub
    have hmem_s : ∀ K ∈ S_sub.toList, K ∈ Ks := fun K hK => List.mem_toFinset.mp (hSsub (Finset.mem_toList.mp hK))
    have hdisj_s : S_sub.toList.Pairwise Disjoint := by
      rw [List.pairwise_iff_getElem]; intro i j hi hj hij
      have hne : S_sub.toList[i] ≠ S_sub.toList[j] := fun hEq => by
        have hfin : (⟨i, hi⟩ : Fin S_sub.toList.length) = ⟨j, hj⟩ := List.nodup_iff_injective_getElem.mp hnd_s hEq
        exact Nat.ne_of_lt hij (congrArg Fin.val hfin)
      rcases List.getElem_of_mem (hmem_s _ (List.getElem_mem hi)) with ⟨p, hp, hpEq⟩
      rcases List.getElem_of_mem (hmem_s _ (List.getElem_mem hj)) with ⟨q, hq, hqEq⟩
      rcases lt_trichotomy p q with hlt | rfl | hgt
      · rw [← hpEq, ← hqEq]; exact List.pairwise_iff_getElem.mp hdisj p q hp hq hlt
      · exact absurd (hpEq.symm.trans hqEq) hne
      · rw [← hpEq, ← hqEq]; exact (List.pairwise_iff_getElem.mp hdisj q p hq hp hgt).symm
    have hec_s : (S_sub.toList.map (fun K => (3 - bdryDef G 3 K) / 2)).sum = S_sub.card := by
      rw [show S_sub.toList.map (fun K => (3 - bdryDef G 3 K) / 2) = S_sub.toList.map (fun _ => 1) from
            List.map_congr_left (fun K hK => hec_each K (hmem_s K hK))]
      simp [Finset.length_toList]
    have hw_s : (S_sub.toList.map (fun K => (K.card - 1) / 2)).sum = ∑ K ∈ S_sub, K.card / 2 := by
      have h1 : (S_sub.toList.map (fun K => (K.card - 1) / 2)).sum = (S_sub.toList.map (fun K => K.card / 2)).sum := by
        congr 1; refine List.map_congr_left (fun K hK => by have := oddDegDComp_card_eq (hcomp K (hmem_s K hK)); omega)
      rw [h1, ← List.sum_toFinset _ hnd_s]; congr 1; ext K; simp
    exact ⟨hnd_s, hdisj_s, hmem_s, hec_s, hw_s⟩
  by_cases hKs2_ge : W4 ≤ Ks₂.card
  · left
    obtain ⟨h1, h2, h3, h4, h5⟩ := hdisj_sub_of Ks₂ (Subset.trans Finset.sdiff_subset (Finset.erase_subset _ _))
    have hW2r_lt' : W₂ + X.card < t := hW2r_lt_t
    refine ⟨Ks₂.toList, h1, h2, h3, by omega, ?_, by omega, fun hB2 => ?_⟩
    · have hpos : 1 ≤ W₂ := by
        obtain ⟨K0, hK0⟩ := Finset.card_pos.mp (by omega : 0 < Ks₂.card)
        have := hK_w_ge2 K0 (List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.sdiff_subset hK0)))
        have := Finset.single_le_sum (f := fun K : Finset (Fin N) => K.card / 2) (fun _ _ => Nat.zero_le _) hK0
        omega
      omega
    · refine ⟨0, mem_achievableSet_iff.mpr ⟨∅, Finset.empty_subset _, 0, Nat.zero_le _, by simp⟩, by omega, ?_⟩
      have hcb' : W₂ + X.card < cb2 := hcb_pos hB2
      omega
  · have hpart_c : Ks₂.card + Ks₁.card = Ks.length - 1 := by
      have h1 := Finset.card_sdiff_add_card_eq_card hKs₁_sub
      dsimp only [Ks₂]; omega
    set p := Ks.length - 1 - W4
    have hp_le : p ≤ Ks₁.card := by omega
    obtain ⟨S_drop, hSdrop_sub, hSdrop_card⟩ := Finset.exists_subset_card_eq hp_le
    let S_keep := Ks₁ \ S_drop
    let W_keep := ∑ K ∈ S_keep, K.card / 2
    let W_drop := ∑ K ∈ S_drop, K.card / 2
    have hW1_split : W_keep + W_drop = W₁ := Finset.sum_sdiff hSdrop_sub
    have hWdrop_ge : 2 * p ≤ W_drop := by
      calc 2 * p = ∑ _K ∈ S_drop, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm, hSdrop_card]
        _ ≤ ∑ K ∈ S_drop, K.card / 2 := Finset.sum_le_sum (fun K hK =>
            hK_w_ge2 K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (hKs₁_sub (hSdrop_sub hK)))))
    by_cases hkeep_lt : W_keep < t'
    · left
      let S_sub := Ks₂ ∪ S_keep
      have hdisj2k : Disjoint Ks₂ S_keep :=
        Finset.disjoint_left.mpr (fun K h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1)
      have hSsub_le : S_sub ⊆ Ks.toFinset := Finset.union_subset
        (Subset.trans Finset.sdiff_subset (Finset.erase_subset _ _))
        (Subset.trans Finset.sdiff_subset (Subset.trans hKs₁_sub (Finset.erase_subset _ _)))
      obtain ⟨h1, h2, h3, h4, h5⟩ := hdisj_sub_of S_sub hSsub_le
      have hScard : S_sub.card = W4 := by
        dsimp only [S_sub]
        rw [Finset.card_union_of_disjoint hdisj2k]
        have hks := Finset.card_sdiff_add_card_eq_card hSdrop_sub
        dsimp only [S_keep]; omega
      have hSsum : ∑ K ∈ S_sub, K.card / 2 = W₂ + W_keep := Finset.sum_union hdisj2k
      have hW2r_lt' : W₂ + X.card < t := hW2r_lt_t
      refine ⟨S_sub.toList, h1, h2, h3, by omega, ?_, by omega, fun hB2 => ?_⟩
      · have hpos : 1 ≤ W₂ + W_keep := by
          obtain ⟨K0, hK0⟩ := Finset.card_pos.mp (by omega : 0 < S_sub.card)
          have := hK_w_ge2 K0 (List.mem_toFinset.mp (hSsub_le hK0))
          have := Finset.single_le_sum (f := fun K : Finset (Fin N) => K.card / 2) (fun _ _ => Nat.zero_le _) hK0
          omega
        omega
      · refine ⟨W_keep, mem_achievableSet_iff.mpr ⟨S_keep, fun K hK =>
            List.mem_toFinset.mpr (Finset.mem_toList.mpr (Finset.mem_union_right _ hK)),
          0, Nat.zero_le _, by simp [W_keep]⟩, by omega, ?_⟩
        have hcb' : W₂ + X.card < cb2 := hcb_pos hB2
        omega
    · right; omega
theorem layerW_achieved_pair_k0 {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d : ℕ} {S : Finset ℕ} {h : ℕ} (hh : 1 ≤ h)
    (hpos : 1 ≤ layerW (shiftFam n m d S 0) h) :
    ∃ x ∈ S, ∃ u v : ℕ,
      (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0 ∧
      1 ≤ u ∧ 1 ≤ v ∧ u + v = h + 1 ∧
      1 ≤ countGe (n.drop x) u ∧ 1 ≤ countGe (m.drop (d - x)) v ∧
      layerW (shiftFam n m d S 0) h ≤ countGe (n.drop x) u + countGe (m.drop (d - x)) v - 1 := by
  let F := shiftFam n m d S 0
  have valid : IsValidFam F := isValidFam_shiftFam hn hm d S 0
  have nonempty : F.Nonempty := by
    by_contra! empty
    change 1 ≤ layerW F h at hpos
    rw [empty] at hpos
    simp [layerW, lenFam] at hpos
  obtain ⟨⟨a,b⟩,mem,maximum⟩ := Finset.exists_mem_eq_sup F nonempty
    (fun q => layerW ({q} : Finset (List ℕ × List ℕ)) h)
  have width := (layerW_eq_sup_singleton valid h hh).trans maximum
  obtain ⟨u,v,hu,hv,level,red,blue,count⟩ :=
    layerW_singleton_achieved (valid _ mem).1 (valid _ mem).2 hh (width ▸ hpos)
  obtain ⟨_,x,hx,i,hi,ra,rb⟩ := mem_shiftFam_iff.mp mem
  have zero : i=0 := by omega
  subst i
  simp only [dropSeqIter_zero (fun y hy => hn.2.1 y (List.mem_of_mem_drop hy))] at ra
  simp only [Nat.sub_zero, dropSeqIter_zero (fun y hy => hm.2.1 y (List.mem_of_mem_drop hy))] at rb
  subst a
  subst b
  exact ⟨x,hx,u,v,mem,hu,hv,level,red,blue,(width.trans count).le⟩
end Erdos561
end Mod109
section Mod110
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma targetLFam_shiftFam_extract_lt {N D : ℕ} :
    (hD : 3 ≤ D) → {G : SimpleGraph (Fin N)} →
    {n m : List ℕ} → (hn : IsValidSeq n) → (hm : IsValidSeq m) → {d k : ℕ} →
    {S : Finset ℕ} → (hS : ∀ x ∈ S, x ≤ d) →
    (hell : ellFam (shiftFam n m d S k) 2 = D + 1) →
    {Ks_sub : List (Finset (Fin N))} → (hnd_sub : Ks_sub.Nodup) →
    (hcomp_sub : ∀ K ∈ Ks_sub, OddDegDComp G D K) →
    {X : Finset (Fin N)} →
    (hΔ_pos : 1 ≤ (Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card) →
    targetLFam (shiftFam n m
      (d + ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card))
      (finsetAdd S (achievableSet Ks_sub X)) k) <
    targetLFam (shiftFam n m d S k) := by
  intro _ G n m hn hm d k S hS hell Ks_sub hnd_sub hcomp_sub X hΔ_pos
  refine targetLFam_lt_of_shift hn hm hS (fun y hy => ?_) ?_ hΔ_pos
  · have same : (Ks_sub.map (fun K => K.card / 2)).sum = (Ks_sub.map (fun K => (K.card - 1) / 2)).sum := by
      congr 1
      exact List.map_congr_left (fun K hK => by have := oddDegDComp_card_eq (hcomp_sub K hK); omega)
    simpa only [same] using achievableSet_le_delta hnd_sub hy
  · by_contra! empty
    rw [empty] at hell
    simp [ellFam] at hell
theorem gap3_case0_close {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S k))
    (hell : ellFam (shiftFam n m d S k) 2 = D + 1)
    (hIH : IH_shift_le k (targetLFam (shiftFam n m d S k)))
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint) (hKne : Ks ≠ [])
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (X : Finset (Fin N))
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hWtop_le : layerW (shiftFam n m d S k) (D + 1) ≤
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (hW_drop : ∀ h ∈ Finset.Icc 1 D,
      layerW (shiftFam n m d S k) h ≤
        ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S (achievableSet Ks X)) k) h) :
    targetLFam (shiftFam n m d S k) ≤ G.edgeSet.ncard := by
  have hw_pos : 1 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum := by
    cases Ks with
    | nil => exact absurd rfl hKne
    | cons K L =>
      simp only [List.map_cons, List.sum_cons]
      have := (hcomp K (List.mem_cons_self ..)).hge; omega
  exact selective_drop_IH_close hD hn hm hS hG hell hIH hnd hdisj (fun _ h => h) hcomp he_X
    hWtop_le hW_drop (targetLFam_shiftFam_extract_lt hD hn hm hS hell hnd hcomp (by omega))
theorem gap3_caseII_erase_Kstar_close {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S k))
    (hell : ellFam (shiftFam n m d S k) 2 = D + 1)
    (hIH : IH_shift_le k (targetLFam (shiftFam n m d S k)))
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (X : Finset (Fin N))
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (K_star : Finset (Fin N))
    (hΔ'_pos : 1 ≤ ((Ks.erase K_star).map (fun K => (K.card - 1) / 2)).sum + X.card)
    (hWtop_le : layerW (shiftFam n m d S k) (D + 1) ≤
      ((Ks.erase K_star).map (fun K => (D - bdryDef G D K) / 2)).sum)
    (hW_drop : ∀ h ∈ Finset.Icc 1 D,
      layerW (shiftFam n m d S k) h ≤
        (((Ks.erase K_star).map (fun K => (K.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m (d + (((Ks.erase K_star).map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S (achievableSet (Ks.erase K_star) X)) k) h) :
    targetLFam (shiftFam n m d S k) ≤ G.edgeSet.ncard := by
  have hsub : (Ks.erase K_star).Sublist Ks := List.erase_sublist
  have hnd' : (Ks.erase K_star).Nodup := hnd.sublist hsub
  have hdisj' : (Ks.erase K_star).Pairwise Disjoint := hdisj.sublist hsub
  have hmem' : ∀ K ∈ Ks.erase K_star, K ∈ Ks := fun K hK => hsub.subset hK
  exact selective_drop_IH_close hD hn hm hS hG hell hIH hnd' hdisj' hmem' hcomp he_X
    hWtop_le hW_drop
    (targetLFam_shiftFam_extract_lt hD hn hm hS hell hnd' (fun K hK => hcomp K (hmem' K hK)) hΔ'_pos)
noncomputable def trappedLayers (D Δ : ℕ) (F F' : Finset (List ℕ × List ℕ)) : Finset ℕ :=
  (Finset.Icc 2 D).filter (fun h => Δ + layerW F' h < layerW F h)
lemma mem_trappedLayers_iff {D Δ : ℕ} {F F' : Finset (List ℕ × List ℕ)} {h : ℕ} :
    h ∈ trappedLayers D Δ F F' ↔ h ∈ Finset.Icc 2 D ∧ Δ + layerW F' h < layerW F h := by
  simp [trappedLayers]
end Erdos561
end Mod110
section Mod111
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
theorem gap_partition_of_trappedLayer {N D : ℕ}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup)
    (_hodd : ∀ K ∈ Ks, K.card = 2 * (K.card / 2) + 1)
    (X : Finset (Fin N))
    {h : ℕ}
    (hhT : h ∈ trappedLayers D ((Ks.map (fun K => K.card / 2)).sum + X.card)
      (shiftFam n m d S k)
      (shiftFam n m (d + ((Ks.map (fun K => K.card / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) k)) :
    let Δ := (Ks.map (fun K => K.card / 2)).sum + X.card
    let F := shiftFam n m d S k
    let F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) k
    ∃ a b : List ℕ, (a, b) ∈ F ∧
    ∃ u v : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ u + v = h + 1 ∧
    ∃ K_star ∈ Ks, ∃ Ks₁ ⊆ Ks.toFinset.erase K_star,
      let w_star := K_star.card / 2
      let W₁ := ∑ K ∈ Ks₁, K.card / 2
      let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
      let a' := a.drop W₁
      let b' := b.drop (W₂ + X.card)
      W₁ + w_star + W₂ + X.card = Δ ∧
      X.card + 2 ≤ countGe a' u ∧ countGe a' u ≤ w_star ∧
      2 ≤ countGe b' v ∧ countGe b' v ≤ w_star - X.card ∧
      layerW F h = (W₁ + W₂ + X.card) + (countGe a' u + countGe b' v - 1) ∧
      layerW F' h + w_star < countGe a' u + countGe b' v - 1 ∧
      layerW F' h + 2 ≤ w_star ∧
      layerW F h ≤ Δ + w_star - 1 := by
  intro Δ F F'
  have hF_val := isValidFam_shiftFam hn hm d S k
  have hF'_val := isValidFam_shiftFam hn hm (d + Δ) (finsetAdd S (achievableSet Ks X)) k
  rcases mem_trappedLayers_iff.mp hhT with ⟨hhI, htrap⟩
  have hh1 : 1 ≤ h := by have := (Finset.mem_Icc.mp hhI).1; omega
  have hWh_pos : 1 ≤ layerW F h := by dsimp only [F, F', Δ] at htrap ⊢; omega
  have hFne : F.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : layerW F h = 0 := by rw [hemp]; unfold layerW; simp [lenFam]
    omega
  obtain ⟨⟨a, b⟩, hmem, hpmax⟩ := Finset.exists_mem_eq_sup F hFne
    (fun q => layerW ({q} : Finset (List ℕ × List ℕ)) h)
  have hWh_eq : layerW F h = layerW ({(a, b)} : Finset (List ℕ × List ℕ)) h := by
    rw [layerW_eq_sup_singleton hF_val h hh1, hpmax]
  have ha_val : IsValidSeq a := (hF_val (a, b) hmem).1
  have hb_val : IsValidSeq b := (hF_val (a, b) hmem).2
  obtain ⟨u, v, hu1, hv1, huv, hAu, hBv, hWeq⟩ :=
    layerW_singleton_achieved ha_val hb_val (h := h) hh1 (by omega)
  rw [← hWh_eq] at hWeq
  obtain ⟨_, x₀, hx₀S, c, hc, ha_eq, hb_eq⟩ := mem_shiftFam_iff.mp hmem
  dsimp only at ha_eq hb_eq
  have hx₀d := hS x₀ hx₀S
  have htrap' : Δ + layerW F' h < layerW F h := htrap
  have hsum_gt : Δ + layerW F' h < countGe a u + countGe b v - 1 := by rw [← hWeq]; exact htrap'
  have hno_ach : ∀ y ∈ achievableSet Ks X, ¬ (Δ - countGe b v < y ∧ y < countGe a u) := by
    rintro y hyA ⟨hlo, hhi⟩
    have hy_le : y ≤ Δ := achievableSet_le_delta hnd hyA
    have ha_y_ne : a.drop y ≠ [] := by
      intro hnil
      have h0 : countGe (a.drop y) u = 0 := by rw [hnil]; simp [countGe]
      rw [ns_countGe_drop_antitone ha_val.2.2 y u] at h0; omega
    have hb_y_ne : b.drop (Δ - y) ≠ [] := by
      intro hnil
      have h0 : countGe (b.drop (Δ - y)) v = 0 := by rw [hnil]; simp [countGe]
      rw [ns_countGe_drop_antitone hb_val.2.2 (Δ - y) v] at h0; omega
    have hmem' : (a.drop y, b.drop (Δ - y)) ∈ F' := by
      rw [mem_shiftFam_iff]
      refine ⟨⟨ha_y_ne, hb_y_ne⟩, x₀ + y, mem_finsetAdd_iff.mpr ⟨x₀, hx₀S, y, hyA, rfl⟩, c, hc, ?_, ?_⟩
      · change a.drop y = dropSeqIter (n.drop (x₀ + y)) c
        rw [ha_eq, ← dropSeqIter_drop_comm hn.2.2 x₀ c, List.drop_drop,
            dropSeqIter_drop_comm hn.2.2 (x₀ + y) c]
      · change b.drop (Δ - y) = dropSeqIter (m.drop (d + Δ - (x₀ + y))) (k - c)
        rw [hb_eq, ← dropSeqIter_drop_comm hm.2.2 (d - x₀) (k - c), List.drop_drop,
            dropSeqIter_drop_comm hm.2.2 (d - x₀ + (Δ - y)) (k - c)]
        congr 2; omega
    have hcg_a' : countGe (a.drop y) u = countGe a u - y := ns_countGe_drop_antitone ha_val.2.2 y u
    have hcg_b' : countGe (b.drop (Δ - y)) v = countGe b v - (Δ - y) :=
      ns_countGe_drop_antitone hb_val.2.2 (Δ - y) v
    have hW'_ge : countGe (a.drop y) u + countGe (b.drop (Δ - y)) v - 1 ≤ layerW F' h := by
      rw [layerW_eq_sup_singleton hF'_val h hh1]
      refine le_trans ?_ (Finset.le_sup (f := fun q => layerW ({q} : Finset (List ℕ × List ℕ)) h) hmem')
      have h1a : 1 ≤ countGe (a.drop y) u := by rw [hcg_a']; omega
      have h1b : 1 ≤ countGe (b.drop (Δ - y)) v := by rw [hcg_b']; omega
      have hge := layerW_singleton_ge_of_countGe (hF'_val _ hmem').1 (hF'_val _ hmem').2 h1a h1b
      have huv' : u + v - 1 = h := by omega
      rwa [huv'] at hge
    omega
  have h0_ach : 0 ∈ achievableSet Ks X :=
    mem_achievableSet_iff.mpr ⟨∅, Finset.empty_subset _, 0, Nat.zero_le _, by simp⟩
  have hΔ_ach : Δ ∈ achievableSet Ks X :=
    mem_achievableSet_iff.mpr ⟨Ks.toFinset, Subset.rfl, X.card, le_rfl, by rw [List.sum_toFinset _ hnd]⟩
  have hzb_le : countGe b v ≤ Δ := by
    by_contra hgt; push Not at hgt
    have hb_drop_ne : b.drop Δ ≠ [] := by
      intro hnil
      have h0 : countGe (b.drop Δ) v = 0 := by rw [hnil]; simp [countGe]
      rw [ns_countGe_drop_antitone hb_val.2.2 Δ v] at h0; omega
    have hmem' : (a, b.drop Δ) ∈ F' := by
      rw [mem_shiftFam_iff]
      refine ⟨⟨ha_val.1, hb_drop_ne⟩, x₀, mem_finsetAdd_iff.mpr ⟨x₀, hx₀S, 0, h0_ach, by omega⟩, c, hc, ha_eq, ?_⟩
      change b.drop Δ = dropSeqIter (m.drop (d + Δ - x₀)) (k - c)
      rw [hb_eq, ← dropSeqIter_drop_comm hm.2.2 (d - x₀) (k - c), List.drop_drop,
          dropSeqIter_drop_comm hm.2.2 (d - x₀ + Δ) (k - c)]
      congr 2; omega
    have hcg_b' : countGe (b.drop Δ) v = countGe b v - Δ := ns_countGe_drop_antitone hb_val.2.2 Δ v
    have h1b' : 1 ≤ countGe (b.drop Δ) v := by rw [hcg_b']; omega
    have hW'_ge : countGe a u + countGe (b.drop Δ) v - 1 ≤ layerW F' h := by
      rw [layerW_eq_sup_singleton hF'_val h hh1]
      refine le_trans ?_ (Finset.le_sup (f := fun q => layerW ({q} : Finset (List ℕ × List ℕ)) h) hmem')
      have hge := layerW_singleton_ge_of_countGe (hF'_val _ hmem').1 (hF'_val _ hmem').2 hAu h1b'
      have huv' : u + v - 1 = h := by omega
      rwa [huv'] at hge
    omega
  have hΔ_pos : 1 ≤ Δ := by omega
  have hza_le : countGe a u ≤ Δ := by
    by_contra hgt; push Not at hgt
    exact hno_ach Δ hΔ_ach ⟨by omega, hgt⟩
  have hnot_za1 : countGe a u - 1 ∉ achievableSet Ks X := fun hmem_a =>
    hno_ach (countGe a u - 1) hmem_a ⟨by omega, by omega⟩
  obtain ⟨K_star, hK_mem, Ks₁, hKs₁_sub, hw_ge, hW1_lt, hW1_hi⟩ :=
    exists_gap_partition_of_not_achievable Ks hnd X (by omega : countGe a u - 1 ≤ Δ) hnot_za1
  set w_star := K_star.card / 2
  set W₁ := ∑ K ∈ Ks₁, K.card / 2
  set W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
  have hsum_all : W₁ + w_star + W₂ + X.card = Δ := by
    have h1 : W₂ + W₁ = ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 := Finset.sum_sdiff hKs₁_sub
    have h2 : w_star + ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 = ∑ K ∈ Ks.toFinset, K.card / 2 :=
      Finset.add_sum_erase Ks.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hK_mem)
    rw [List.sum_toFinset _ hnd] at h2
    dsimp only [Δ]; omega
  have hW1r_ach : W₁ + X.card ∈ achievableSet Ks X :=
    mem_achievableSet_iff.mpr ⟨Ks₁, fun K hK => Finset.mem_of_mem_erase (hKs₁_sub hK), X.card, le_rfl, rfl⟩
  have hzb_bound : countGe b v ≤ W₂ + w_star := by
    by_contra hgt; push Not at hgt
    exact hno_ach (W₁ + X.card) hW1r_ach ⟨by omega, by omega⟩
  have hcg_a' : countGe (a.drop W₁) u = countGe a u - W₁ := ns_countGe_drop_antitone ha_val.2.2 W₁ u
  have hcg_b' : countGe (b.drop (W₂ + X.card)) v = countGe b v - (W₂ + X.card) :=
    ns_countGe_drop_antitone hb_val.2.2 (W₂ + X.card) v
  refine ⟨a, b, hmem, u, v, hu1, hv1, huv, K_star, hK_mem, Ks₁, hKs₁_sub, hsum_all, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change X.card + 2 ≤ countGe (a.drop W₁) u; omega
  · change countGe (a.drop W₁) u ≤ w_star; omega
  · change 2 ≤ countGe (b.drop (W₂ + X.card)) v; omega
  · change countGe (b.drop (W₂ + X.card)) v ≤ w_star - X.card; omega
  · change layerW F h = (W₁ + W₂ + X.card) + (countGe (a.drop W₁) u + countGe (b.drop (W₂ + X.card)) v - 1); omega
  · change layerW F' h + w_star < countGe (a.drop W₁) u + countGe (b.drop (W₂ + X.card)) v - 1; omega
  · change layerW F' h + 2 ≤ w_star; omega
  · change layerW F h ≤ Δ + w_star - 1; omega
end Erdos561
end Mod111
section Mod112
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
structure SmallBdryComp {N : ℕ} (G : SimpleGraph (Fin N)) (D α : ℕ) (K : Finset (Fin N)) : Prop
    extends OddDegDComp G D K where
  hab_lt : α * bdryDef G D K < D
lemma LovaszComp.toSmallBdryComp {N D α β : ℕ} {G : SimpleGraph (Fin N)} {K : Finset (Fin N)}
    (h : LovaszComp G D α β K) : SmallBdryComp G D α K :=
  { hconn := h.hconn, hodd := h.hodd, hge := h.hge, hge_odd := h.hge_odd
    hdeg_G := h.hdeg_G, hb_le := h.hb_le, hb_par := h.hb_par, hab_lt := h.hab_lt }
lemma smallBdryComp_bounds {N D α : ℕ} (hD : 5 ≤ D) (hα : 3 ≤ α)
    {G : SimpleGraph (Fin N)} {K : Finset (Fin N)}
    (hK : SmallBdryComp G D α K) :
    3 * bdryDef G D K < D ∧
    max 1 (bdryDef G D K) + 1 ≤ (D - bdryDef G D K) / 2 ∧
    2 ≤ (D - bdryDef G D K) / 2 ∧
    3 ≤ (K.card - 1) / 2 := by
  have hb_lt : 3 * bdryDef G D K < D := lt_of_le_of_lt (Nat.mul_le_mul_right _ hα) hK.hab_lt
  have hpar := hK.hb_par
  have hmax : max 1 (bdryDef G D K) + 1 ≤ (D - bdryDef G D K) / 2 := by
    by_cases hb0 : bdryDef G D K = 0
    · rw [hb0, Nat.sub_zero, max_eq_left (Nat.zero_le 1)]; omega
    · rw [max_eq_right (by omega : 1 ≤ bdryDef G D K)]; omega
  have he2 : 2 ≤ (D - bdryDef G D K) / 2 := by omega
  have hw3 : 3 ≤ (K.card - 1) / 2 := by
    have hcard := oddDegDComp_card_eq hK.toOddDegDComp
    have hge := hK.hge
    by_cases hodd : Odd D
    · have := hK.hge_odd hodd; omega
    · omega
  exact ⟨hb_lt, hmax, he2, hw3⟩
lemma smallBdryComp_Ks_sum_bounds {N D α : ℕ} (hD : 5 ≤ D) (hα : 3 ≤ α)
    {G : SimpleGraph (Fin N)} (Ks : List (Finset (Fin N)))
    (hcomp : ∀ K ∈ Ks, SmallBdryComp G D α K) :
    (Ks.map (fun K => max 1 (bdryDef G D K))).sum + Ks.length ≤
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum ∧
    2 * Ks.length ≤ (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum ∧
    3 * Ks.length ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum := by
  induction Ks with
  | nil => simp
  | cons K L ih =>
    have hK := smallBdryComp_bounds hD hα (hcomp K (List.mem_cons_self ..))
    have hih := ih (fun C hC => hcomp C (List.mem_cons_of_mem _ hC))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega
lemma sum_degree_delIntEdgesList_le_bdryDef {N D α : ℕ} {G : SimpleGraph (Fin N)}
    {Ks : List (Finset (Fin N))} {K : Finset (Fin N)} (hK : K ∈ Ks)
    (hcomp : SmallBdryComp G D α K) :
    ∑ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K := by
  unfold bdryDef
  refine Finset.sum_le_sum (fun v hv => ?_)
  have hle1 : (delIntEdgesList G Ks).degree v ≤ (delIntEdges G K).degree v := by
    rw [← (delIntEdgesList G Ks).card_neighborFinset_eq_degree,
        ← (delIntEdges G K).card_neighborFinset_eq_degree]
    refine Finset.card_le_card (fun w hw => ?_)
    rw [mem_neighborFinset, delIntEdgesList_adj_iff] at hw
    rw [mem_neighborFinset, delIntEdges_adj]
    exact ⟨hw.1, hw.2 K hK⟩
  have hsp := delIntEdges_degree_inside G K v hv
  have hdegD := hcomp.hdeg_G v hv
  omega
lemma close_by_LFp {N D L_bound Δ E_const need : ℕ} {G H : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d d' k : ℕ}
    {S S' : Finset ℕ} (hS' : ∀ x ∈ S', x ≤ d')
    (hH : ArrowsFam H (shiftFam n m d' S' k))
    (hIH : IH_shift_le k L_bound)
    (hF'_lt : targetLFam (shiftFam n m d' S' k) < L_bound)
    (he_tot : D * Δ + E_const + H.edgeSet.ncard ≤ G.edgeSet.ncard)
    (hgoal : (∑ h ∈ Finset.Icc 1 D, layerW (shiftFam n m d S k) h) + need ≤
      D * Δ + E_const + ∑ h ∈ Finset.Icc 1 D, layerW (shiftFam n m d' S' k) h) :
    (∑ h ∈ Finset.Icc 1 D, layerW (shiftFam n m d S k) h) + need ≤ G.edgeSet.ncard := by
  have h1 := sum_layerW_Icc_le_targetLFam (isValidFam_shiftFam hn hm d' S' k) D
  have h2 := hIH le_rfl hn hm hS' hH hF'_lt
  omega
lemma close_by_dpZ {N D M L_bound Δ E_const need : ℕ}
    (hM1 : 1 ≤ M) (hMD : M ≤ D)
    {G H : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d d' k : ℕ}
    {S S' : Finset ℕ} (hS' : ∀ x ∈ S', x ≤ d')
    (hH : ArrowsFam H (shiftFam n m d' S' k))
    (hIH : IH_shift_le k L_bound)
    (hF'_lt : targetLFam (shiftFam n m d' S' k) < L_bound)
    (he_tot : D * Δ + E_const + H.edgeSet.ncard ≤ G.edgeSet.ncard)
    (αf βf : ℕ → ℕ)
    (hspec : ∀ h ∈ Finset.Icc (M + 1) D,
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h))))
    (hgoal : (∑ h ∈ Finset.Icc 1 D, layerW (shiftFam n m d S k) h) + need ≤
      D * Δ + E_const + (∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d' S' k) h) +
        ∑ h ∈ Finset.Icc (M + 1) D, tauAB H (αf h) (βf h)) :
    (∑ h ∈ Finset.Icc 1 D, layerW (shiftFam n m d S k) h) + need ≤ G.edgeSet.ncard := by
  have hdp := degree_peel_sum_zeroOffset hM1 hMD hn hm hS' hH hIH hF'_lt αf βf hspec
  omega
lemma close_by_remBlue {N D L_bound α need : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S k))
    (hIH : IH_shift_le k L_bound)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup)
    (hcomp : ∀ K ∈ Ks, SmallBdryComp G D α K)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    (X : Finset (Fin N))
    (he_tot : D * ((Ks.map (fun K => K.card / 2)).sum + X.card) +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum +
      (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    (hFsub_lt : ∀ F_sub, IsValidFam F_sub →
      (∀ h, 1 ≤ h → layerW F_sub h ≤ layerW (shiftFam n m d S k) h) →
      ArrowsFam (deleteVertsEdges (delIntEdgesList G Ks) X) F_sub → targetLFam F_sub < L_bound)
    (hmt_pos : 1 ≤ exactRemQKCount m (K_star.card / 2) (bdryDef G D K_star) k 1)
    (hgoal : (∑ h ∈ Finset.Icc 1 D, layerW (shiftFam n m d S k) h) + need ≤
      D * ((Ks.map (fun K => K.card / 2)).sum + X.card) +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum +
      ∑ h ∈ Finset.Icc 1 D, layerW
        (shiftFam n (exactRemQK m (K_star.card / 2) (bdryDef G D K_star) k)
          (d + (((Ks.erase K_star).map (fun K => K.card / 2)).sum + X.card))
          (finsetAdd S (achievableSet (Ks.erase K_star) X)) k) h) :
    (∑ h ∈ Finset.Icc 1 D, layerW (shiftFam n m d S k) h) + need ≤ G.edgeSet.ncard := by
  let Ks_rest := Ks.erase K_star
  let Δ_rest := (Ks_rest.map (fun K => K.card / 2)).sum + X.card
  let S_rest := finsetAdd S (achievableSet Ks_rest X)
  let H := deleteVertsEdges (delIntEdgesList G Ks) X
  let mt := exactRemQK m (K_star.card / 2) (bdryDef G D K_star) k
  have hodd : K_star.card = 2 * (K_star.card / 2) + 1 := by
    have := oddDegDComp_card_eq (hcomp K_star hK).toOddDegDComp; omega
  have hbstar := sum_degree_delIntEdgesList_le_bdryDef hK (hcomp K_star hK)
  have hArr : ArrowsFam H (shiftFam n mt (d + Δ_rest) S_rest k) :=
    arrowsFam_exactRemQK_shiftFam_blue hn hm hS hG Ks hnd hK X hodd hbstar
  have hmt_val : IsValidSeq mt := isValidSeq_exactRemQK m _ _ k hmt_pos
  have hS_rest : ∀ z ∈ S_rest, z ≤ d + Δ_rest := by
    intro z hz; rcases mem_finsetAdd_iff.mp hz with ⟨x, hx, w, hw, rfl⟩
    have := hS x hx; have := achievableSet_le_delta (hnd.erase K_star) hw; dsimp only [Δ_rest, Ks_rest]; omega
  have hS_rest_ex : ∀ z ∈ S_rest, ∃ x ∈ S, x ≤ z ∧ z - x ≤ Δ_rest := by
    intro z hz; rcases mem_finsetAdd_iff.mp hz with ⟨x, hx, w, hw, rfl⟩
    have := achievableSet_le_delta (hnd.erase K_star) hw
    exact ⟨x, hx, by omega, by dsimp only [Δ_rest, Ks_rest]; omega⟩
  have hle_W : ∀ h, 1 ≤ h → layerW (shiftFam n mt (d + Δ_rest) S_rest k) h ≤
      layerW (shiftFam n m d S k) h := fun h hh =>
    layerW_exactRemQK_blue_le hn hm hS hS_rest_ex hmt_pos hh
  have hlt := hFsub_lt _ (isValidFam_shiftFam hn hmt_val (d + Δ_rest) S_rest k) hle_W hArr
  have h1 := sum_layerW_Icc_le_targetLFam (isValidFam_shiftFam hn hmt_val (d + Δ_rest) S_rest k) D
  have h2 := hIH le_rfl hn hmt_val hS_rest hArr hlt
  dsimp only [H, mt, Δ_rest, S_rest, Ks_rest] at h1 h2
  omega
lemma close_by_remRed {N D L_bound α need : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S k))
    (hIH : IH_shift_le k L_bound)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup)
    (hcomp : ∀ K ∈ Ks, SmallBdryComp G D α K)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    (X : Finset (Fin N))
    (he_tot : D * ((Ks.map (fun K => K.card / 2)).sum + X.card) +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum +
      (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    (hFsub_lt : ∀ F_sub, IsValidFam F_sub →
      (∀ h, 1 ≤ h → layerW F_sub h ≤ layerW (shiftFam n m d S k) h) →
      ArrowsFam (deleteVertsEdges (delIntEdgesList G Ks) X) F_sub → targetLFam F_sub < L_bound)
    (hnt_pos : 1 ≤ exactRemQKCount n (K_star.card / 2) (bdryDef G D K_star) k 1)
    (hgoal : (∑ h ∈ Finset.Icc 1 D, layerW (shiftFam n m d S k) h) + need ≤
      D * ((Ks.map (fun K => K.card / 2)).sum + X.card) +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum +
      ∑ h ∈ Finset.Icc 1 D, layerW
        (shiftFam (exactRemQK n (K_star.card / 2) (bdryDef G D K_star) k) m
          (d + (((Ks.erase K_star).map (fun K => K.card / 2)).sum + X.card))
          (finsetAdd S (achievableSet (Ks.erase K_star) X)) k) h) :
    (∑ h ∈ Finset.Icc 1 D, layerW (shiftFam n m d S k) h) + need ≤ G.edgeSet.ncard := by
  let Ks_rest := Ks.erase K_star
  let Δ_rest := (Ks_rest.map (fun K => K.card / 2)).sum + X.card
  let S_rest := finsetAdd S (achievableSet Ks_rest X)
  let H := deleteVertsEdges (delIntEdgesList G Ks) X
  let nt := exactRemQK n (K_star.card / 2) (bdryDef G D K_star) k
  have hodd : K_star.card = 2 * (K_star.card / 2) + 1 := by
    have := oddDegDComp_card_eq (hcomp K_star hK).toOddDegDComp; omega
  have hbstar := sum_degree_delIntEdgesList_le_bdryDef hK (hcomp K_star hK)
  have hArr : ArrowsFam H (shiftFam nt m (d + Δ_rest) S_rest k) :=
    arrowsFam_exactRemQK_shiftFam_red hn hm hS hG Ks hnd hK X hodd hbstar
  have hnt_val : IsValidSeq nt := isValidSeq_exactRemQK n _ _ k hnt_pos
  have hS_rest : ∀ z ∈ S_rest, z ≤ d + Δ_rest := by
    intro z hz; rcases mem_finsetAdd_iff.mp hz with ⟨x, hx, w, hw, rfl⟩
    have := hS x hx; have := achievableSet_le_delta (hnd.erase K_star) hw; dsimp only [Δ_rest, Ks_rest]; omega
  have hle_W : ∀ h, 1 ≤ h → layerW (shiftFam nt m (d + Δ_rest) S_rest k) h ≤
      layerW (shiftFam n m d S k) h := by
    intro h hh
    have hS_sw : ∀ x ∈ S.image (fun y => d - y), x ≤ d := fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩; omega
    have hS_rest_ex : ∀ z ∈ S_rest.image (fun y => d + Δ_rest - y),
        ∃ x ∈ S.image (fun y => d - y), x ≤ z ∧ z - x ≤ Δ_rest := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨_, hmem, rfl⟩
      rcases mem_finsetAdd_iff.mp hmem with ⟨x, hx, w, hw, rfl⟩
      have := hS x hx; have := achievableSet_le_delta (hnd.erase K_star) hw
      exact ⟨d - x, Finset.mem_image.mpr ⟨x, hx, rfl⟩, by dsimp only [Δ_rest, Ks_rest]; omega, by dsimp only [Δ_rest, Ks_rest]; omega⟩
    have h1 := layerW_exactRemQK_blue_le hm hn hS_sw hS_rest_ex hnt_pos hh
    rw [shiftFam_swap hS_rest, layerW_image_swap] at h1
    rw [shiftFam_swap hS, layerW_image_swap] at h1
    exact h1
  have hlt := hFsub_lt _ (isValidFam_shiftFam hnt_val hm (d + Δ_rest) S_rest k) hle_W hArr
  have h1 := sum_layerW_Icc_le_targetLFam (isValidFam_shiftFam hnt_val hm (d + Δ_rest) S_rest k) D
  have h2 := hIH le_rfl hnt_val hm hS_rest hArr hlt
  dsimp only [H, nt, Δ_rest, S_rest, Ks_rest] at h1 h2
  omega
lemma untrapped_layer_tauAB_ge {N D Δ : ℕ} {H : SimpleGraph (Fin N)}
    {F F' : Finset (List ℕ × List ℕ)} (hF' : IsValidFam F') (hH : ArrowsFam H F')
    {h : ℕ} (hh : h ∈ Finset.Icc 2 D) (hnotT : h ∉ trappedLayers D Δ F F') :
    ∃ α β : ℕ, α + β = h - 1 ∧ layerW F h ≤ Δ + tauAB H α β := by
  have hle : layerW F h ≤ Δ + layerW F' h := by
    by_contra hgt; push Not at hgt
    exact hnotT (mem_trappedLayers_iff.mpr ⟨hh, hgt⟩)
  by_cases h0 : layerW F' h = 0
  · exact ⟨h - 1, 0, by omega, by omega⟩
  · obtain ⟨α, β, hsum, htau⟩ :=
      layerW_le_tauAB_of_arrowsFam hF' hH (Finset.mem_Icc.mp hh).1 (by omega)
    exact ⟨α, β, hsum, by omega⟩
end Erdos561
end Mod112
section Mod113
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
noncomputable section
structure CaseIICtx where
  N : ℕ
  D : ℕ
  L_bound : ℕ
  α : ℕ
  β : ℕ
  need : ℕ
  hD5 : 5 ≤ D
  hα3 : 3 ≤ α
  hβ2 : 2 ≤ β
  hsum : α + β = D
  G : SimpleGraph (Fin N)
  hdegG : ∀ v : Fin N, G.degree v ≤ D
  n : List ℕ
  m : List ℕ
  hn : IsValidSeq n
  hm : IsValidSeq m
  d : ℕ
  k : ℕ
  S : Finset ℕ
  hS : ∀ x ∈ S, x ≤ d
  hG : ArrowsFam G (shiftFam n m d S k)
  hIH : IH_shift_le k L_bound
  Ks : List (Finset (Fin N))
  hnd : Ks.Nodup
  hdisj : Ks.Pairwise Disjoint
  hne : Ks ≠ []
  hcomp : ∀ K ∈ Ks, SmallBdryComp G D α K
  X : Finset (Fin N)
  hdegH : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1
  he_tot : D * ((Ks.map (fun K => K.card / 2)).sum + X.card) +
    (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum +
    (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤ G.edgeSet.ncard
  hF'_lt : targetLFam (shiftFam n m (d + ((Ks.map (fun K => K.card / 2)).sum + X.card))
    (finsetAdd S (achievableSet Ks X)) k) < L_bound
  hFsub_lt : ∀ F_sub, IsValidFam F_sub →
    (∀ h, 1 ≤ h → layerW F_sub h ≤ layerW (shiftFam n m d S k) h) →
    ArrowsFam (deleteVertsEdges (delIntEdgesList G Ks) X) F_sub → targetLFam F_sub < L_bound
  hneed_bdry : need ≤ (Ks.map (fun K => max 1 (bdryDef G D K))).sum
  hWD1 : layerW (shiftFam n m d S k) (D + 1) ≤ (Ks.map (fun K => max 1 (bdryDef G D K))).sum
  h1_untrapped : layerW (shiftFam n m d S k) 1 ≤
    ((Ks.map (fun K => K.card / 2)).sum + X.card) +
    layerW (shiftFam n m (d + ((Ks.map (fun K => K.card / 2)).sum + X.card))
      (finsetAdd S (achievableSet Ks X)) k) 1
  hT_ne : (trappedLayers D ((Ks.map (fun K => K.card / 2)).sum + X.card)
    (shiftFam n m d S k)
    (shiftFam n m (d + ((Ks.map (fun K => K.card / 2)).sum + X.card))
      (finsetAdd S (achievableSet Ks X)) k)).Nonempty
namespace CaseIICtx
def H (ctx : CaseIICtx) : SimpleGraph (Fin ctx.N) :=
  deleteVertsEdges (delIntEdgesList ctx.G ctx.Ks) ctx.X
def Δ (ctx : CaseIICtx) : ℕ :=
  (ctx.Ks.map (fun K => K.card / 2)).sum + ctx.X.card
def E_const (ctx : CaseIICtx) : ℕ :=
  (ctx.Ks.map (fun K => (ctx.D - bdryDef ctx.G ctx.D K) / 2)).sum
def F (ctx : CaseIICtx) : Finset (List ℕ × List ℕ) :=
  shiftFam ctx.n ctx.m ctx.d ctx.S ctx.k
def S' (ctx : CaseIICtx) : Finset ℕ :=
  finsetAdd ctx.S (achievableSet ctx.Ks ctx.X)
def F' (ctx : CaseIICtx) : Finset (List ℕ × List ℕ) :=
  shiftFam ctx.n ctx.m (ctx.d + ctx.Δ) ctx.S' ctx.k
def T (ctx : CaseIICtx) : Finset ℕ :=
  trappedLayers ctx.D ctx.Δ ctx.F ctx.F'
def Bonus (ctx : CaseIICtx) : ℕ := ctx.E_const - ctx.need
def Goal (ctx : CaseIICtx) : Prop :=
  (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
lemma hKs_pos (ctx : CaseIICtx) : 1 ≤ ctx.Ks.length := by
  cases h : ctx.Ks with
  | nil => exact absurd h ctx.hne
  | cons _ _ => simp
lemma hneed (ctx : CaseIICtx) : ctx.need + ctx.Ks.length ≤ ctx.E_const := by
  have h1 := ctx.hneed_bdry
  have h2 := (smallBdryComp_Ks_sum_bounds ctx.hD5 ctx.hα3 ctx.Ks ctx.hcomp).1
  dsimp only [E_const]; omega
lemma hBonus_ge (ctx : CaseIICtx) : ctx.Ks.length ≤ ctx.Bonus := by
  have := ctx.hneed; dsimp only [Bonus, E_const] at this ⊢; omega
lemma defect_mul_le_twice_bonus (c : CaseIICtx) {k : ℕ} (ha : k+3 ≤ c.α) :
    k * (c.Ks.map (bdryDef c.G c.D)).sum ≤ 2*c.Bonus := by
  classical
  have per (K) (hk : K ∈ c.Ks.toFinset) :
      k * bdryDef c.G c.D K + 2*max 1 (bdryDef c.G c.D K) ≤ 2*((c.D-bdryDef c.G c.D K)/2) := by
    have cert := c.hcomp K (List.mem_toFinset.mp hk)
    have lt := (Nat.mul_le_mul_right _ ha).trans_lt cert.hab_lt
    rw [Nat.add_mul] at lt
    have parity := cert.hb_par
    have hd := c.hD5
    by_cases zero : bdryDef c.G c.D K = 0
    · rw [zero, Nat.mul_zero]
      omega
    · omega
  have total := Finset.sum_le_sum per
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at total
  simp only [List.sum_toFinset _ c.hnd] at total
  change k * (c.Ks.map (bdryDef c.G c.D)).sum +
    2*(c.Ks.map (fun K => max 1 (bdryDef c.G c.D K))).sum ≤ 2*c.E_const at total
  have hneed := c.hneed_bdry
  unfold CaseIICtx.Bonus
  omega
lemma hBonus_pos (ctx : CaseIICtx) : 1 ≤ ctx.Bonus :=
  le_trans ctx.hKs_pos ctx.hBonus_ge
lemma hS' (ctx : CaseIICtx) : ∀ x ∈ ctx.S', x ≤ ctx.d + ctx.Δ := by
  intro z hz; rcases mem_finsetAdd_iff.mp hz with ⟨x, hx, w, hw, rfl⟩
  have := ctx.hS x hx; have := achievableSet_le_delta ctx.hnd hw; dsimp only [Δ]; omega
lemma hH_arr (ctx : CaseIICtx) : ArrowsFam ctx.H ctx.F' :=
  arrowsFam_shiftFam_of_oddDegD_extract ctx.hn ctx.hm ctx.hS ctx.hG ctx.Ks ctx.hnd ctx.hdisj ctx.X
lemma hF_val (ctx : CaseIICtx) : IsValidFam ctx.F :=
  isValidFam_shiftFam ctx.hn ctx.hm ctx.d ctx.S ctx.k
lemma hF'_val (ctx : CaseIICtx) : IsValidFam ctx.F' :=
  isValidFam_shiftFam ctx.hn ctx.hm (ctx.d + ctx.Δ) ctx.S' ctx.k
lemma hodd (ctx : CaseIICtx) : ∀ K ∈ ctx.Ks, K.card = 2 * (K.card / 2) + 1 := fun K hK => by
  have := oddDegDComp_card_eq (ctx.hcomp K hK).toOddDegDComp; omega
lemma hK_bounds (ctx : CaseIICtx) {K : Finset (Fin ctx.N)} (hK : K ∈ ctx.Ks) :
    3 * bdryDef ctx.G ctx.D K < ctx.D ∧
    (ctx.D - bdryDef ctx.G ctx.D K) % 2 = 0 ∧
    3 ≤ K.card / 2 ∧
    ctx.D ≤ 2 * (K.card / 2) := by
  have hc := ctx.hcomp K hK
  have hb := smallBdryComp_bounds ctx.hD5 ctx.hα3 hc
  have hcard := oddDegDComp_card_eq hc.toOddDegDComp
  have hge := hc.hge
  refine ⟨hb.1, hc.hb_par, by omega, ?_⟩
  by_cases hodd : Odd ctx.D
  · have := hc.hge_odd hodd; omega
  · omega
lemma degH_zero_tauAB (ctx : CaseIICtx) {a b : ℕ} (hsum : a + b = ctx.D - 1)
    (hzero : a = 0 ∨ b = 0 ∨ (Even a ∧ Even b)) : tauAB ctx.H a b = 0 :=
  tauAB_eq_zero_of_hasABColoring (hasABColoring_zeroOffset (fun v => by
    have h1 : ctx.H.degree v ≤ ctx.D - 1 := by convert ctx.hdegH v; rfl
    omega) hzero)
lemma caseII_achievableSet_symm {N : ℕ} {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup)
    (X : Finset (Fin N)) {y : ℕ} (hy : y ∈ achievableSet Ks X) :
    ((Ks.map (fun K => K.card / 2)).sum + X.card) - y ∈ achievableSet Ks X := by
  rcases mem_achievableSet_iff.mp hy with ⟨Ks₁, hKs₁, r', hr', rfl⟩
  refine mem_achievableSet_iff.mpr ⟨Ks.toFinset \ Ks₁, Finset.sdiff_subset, X.card - r', Nat.sub_le .., ?_⟩
  have hsum : (∑ K ∈ Ks.toFinset \ Ks₁, K.card / 2) + ∑ K ∈ Ks₁, K.card / 2 =
      ∑ K ∈ Ks.toFinset, K.card / 2 := Finset.sum_sdiff hKs₁
  rw [List.sum_toFinset _ hnd] at hsum
  omega
noncomputable def swap (ctx : CaseIICtx) : CaseIICtx :=
  let S_sw := ctx.S.image (fun y => ctx.d - y)
  have hS_sw : ∀ x ∈ S_sw, x ≤ ctx.d := fun x hx => by
    rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩; omega
  have hF_sw : shiftFam ctx.m ctx.n ctx.d S_sw ctx.k = ctx.F.image Prod.swap :=
    shiftFam_swap ctx.hS
  have hS'_eq : finsetAdd S_sw (achievableSet ctx.Ks ctx.X) =
      ctx.S'.image (fun z => ctx.d + ctx.Δ - z) := by
    ext z; simp only [mem_finsetAdd_iff, Finset.mem_image, S_sw, S']
    constructor
    · rintro ⟨_, ⟨y, hyS, rfl⟩, w, hwA, rfl⟩
      have hyd := ctx.hS y hyS; have hwΔ := achievableSet_le_delta ctx.hnd hwA
      refine ⟨y + (ctx.Δ - w), ⟨y, hyS, ctx.Δ - w, caseII_achievableSet_symm ctx.hnd ctx.X hwA, rfl⟩, ?_⟩
      dsimp only [Δ] at hwΔ ⊢; omega
    · rintro ⟨_, ⟨y, hyS, w, hwA, rfl⟩, rfl⟩
      have hyd := ctx.hS y hyS; have hwΔ := achievableSet_le_delta ctx.hnd hwA
      refine ⟨ctx.d - y, ⟨y, hyS, rfl⟩, ctx.Δ - w, caseII_achievableSet_symm ctx.hnd ctx.X hwA, ?_⟩
      dsimp only [Δ] at hwΔ ⊢; omega
  have hF'_sw : shiftFam ctx.m ctx.n (ctx.d + ctx.Δ)
      (finsetAdd S_sw (achievableSet ctx.Ks ctx.X)) ctx.k = ctx.F'.image Prod.swap := by
    rw [hS'_eq]; exact shiftFam_swap ctx.hS'
  have hW_sw : ∀ h, layerW (shiftFam ctx.m ctx.n ctx.d S_sw ctx.k) h = layerW ctx.F h := fun h => by
    rw [hF_sw, layerW_image_swap]
  have hW'_sw : ∀ h, layerW (shiftFam ctx.m ctx.n (ctx.d + ctx.Δ)
      (finsetAdd S_sw (achievableSet ctx.Ks ctx.X)) ctx.k) h = layerW ctx.F' h := fun h => by
    rw [hF'_sw, layerW_image_swap]
  have hT_sw : trappedLayers ctx.D ctx.Δ
      (shiftFam ctx.m ctx.n ctx.d S_sw ctx.k)
      (shiftFam ctx.m ctx.n (ctx.d + ctx.Δ) (finsetAdd S_sw (achievableSet ctx.Ks ctx.X)) ctx.k) =
      ctx.T := by
    ext h; simp only [T, mem_trappedLayers_iff, hW_sw, hW'_sw]
  { N := ctx.N, D := ctx.D, L_bound := ctx.L_bound, α := ctx.α, β := ctx.β, need := ctx.need
    hD5 := ctx.hD5, hα3 := ctx.hα3, hβ2 := ctx.hβ2, hsum := ctx.hsum
    G := ctx.G, hdegG := ctx.hdegG
    n := ctx.m, m := ctx.n, hn := ctx.hm, hm := ctx.hn
    d := ctx.d, k := ctx.k, S := S_sw, hS := hS_sw
    hG := by rw [hF_sw]; exact arrowsFam_image_swap ctx.hG
    hIH := ctx.hIH
    Ks := ctx.Ks, hnd := ctx.hnd, hdisj := ctx.hdisj, hne := ctx.hne
    hcomp := ctx.hcomp, X := ctx.X
    hdegH := ctx.hdegH, he_tot := ctx.he_tot
    hF'_lt := by change targetLFam (shiftFam ctx.m ctx.n (ctx.d + ctx.Δ) _ ctx.k) < ctx.L_bound
                 rw [hF'_sw, targetLFam_image_swap]; exact ctx.hF'_lt
    hFsub_lt := fun F_sub hFs hle hArr => ctx.hFsub_lt F_sub hFs
      (fun h hh => by change layerW F_sub h ≤ layerW ctx.F h; rw [← hW_sw h]; exact hle h hh) hArr
    hneed_bdry := ctx.hneed_bdry
    hWD1 := by rw [hW_sw]; exact ctx.hWD1
    h1_untrapped := by
      change layerW (shiftFam ctx.m ctx.n ctx.d S_sw ctx.k) 1 ≤
        ctx.Δ + layerW (shiftFam ctx.m ctx.n (ctx.d + ctx.Δ) (finsetAdd S_sw (achievableSet ctx.Ks ctx.X)) ctx.k) 1
      rw [hW_sw, hW'_sw]; exact ctx.h1_untrapped
    hT_ne := by
      change (trappedLayers ctx.D ctx.Δ (shiftFam ctx.m ctx.n ctx.d S_sw ctx.k)
        (shiftFam ctx.m ctx.n (ctx.d + ctx.Δ) (finsetAdd S_sw (achievableSet ctx.Ks ctx.X)) ctx.k)).Nonempty
      rw [hT_sw]; exact ctx.hT_ne }
lemma swap_goal_iff (ctx : CaseIICtx) : ctx.swap.Goal ↔ ctx.Goal := by
  have hF_sw : ctx.swap.F = ctx.F.image Prod.swap := shiftFam_swap ctx.hS
  unfold Goal; rw [hF_sw]
  change (∑ h ∈ Finset.Icc 1 ctx.D, layerW (ctx.F.image Prod.swap) h) + ctx.need ≤ ctx.G.edgeSet.ncard ↔
    (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
  have hsum : ∑ h ∈ Finset.Icc 1 ctx.D, layerW (ctx.F.image Prod.swap) h =
      ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h :=
    Finset.sum_congr rfl (fun h _ => layerW_image_swap ctx.F h)
  rw [hsum]
end CaseIICtx
lemma starPackCap_le_half {a : List ℕ} (ha : IsValidSeq a) (w : ℕ) :
    starPackCap a (2 * w + 1) ≤ w := by
  have ⟨hle, hsum⟩ := starPackCap_mem_spec a (2 * w + 1)
  have hlen_le_sum : ∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x) → l.length ≤ l.sum := fun l => by
    induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hp
      have hx := hp x (List.mem_cons_self ..)
      have hxs := ih (fun y hy => hp y (List.mem_cons_of_mem _ hy))
      simp only [List.length_cons, List.sum_cons]; omega
  have hge := hlen_le_sum (a.drop (a.length - starPackCap a (2 * w + 1)))
    (fun x hx => ha.2.1 x (List.mem_of_mem_drop hx))
  rw [List.length_drop] at hge
  omega
theorem u43_m_obstruction_right {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)} {h : ℕ} (hh : 2 ≤ h)
    (ha'_h : 1 ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) h)
    (hnot : K_star.card < excessSum (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) +
      2 * (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    countGe a' h + b'.length ≤ starPackCap b' K_star.card + 1 + tauAB H (h - 1) 0 := by
  intro W₁ W₂ a' b' H
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  have hb'_pos : 1 ≤ b'.length := by
    by_contra h0; push Not at h0
    have hnil : b' = [] := List.eq_nil_of_length_eq_zero (by omega)
    dsimp only [b', W₂, Ks₂] at hnil
    rw [hnil] at hnot; simp [excessSum] at hnot
  have hXb : X.card < b.length := by
    dsimp only [b'] at hb'_pos; rw [List.length_drop] at hb'_pos; omega
  set G₁ := deleteVertsEdges G X
  set b₁ := b.drop X.card
  have hb₁_val : IsValidSeq b₁ := isValidSeq_drop hb X.card hXb
  have hArr1 : Arrows G₁ (starForestL a) (starForestL b₁) :=
    arrows_deleteVertsEdges_right ha hb hArr X hXb
  have hb₁_drop : b₁.drop (∑ K ∈ Ks₂, K.card / 2) = b' := by
    dsimp only [b₁, b', W₂, Ks₂]; rw [List.drop_drop, add_comm]
  have hres := u43_m_obstruction ha hb₁_val hArr1 hK hKs₁ (X := ∅) hh
    (by simpa [Finset.card_empty] using ha'_h)
    (by simp only [Finset.card_empty, add_zero]; change K_star.card < excessSum (b₁.drop (∑ K ∈ Ks₂, K.card / 2)) + 2 * (b₁.drop (∑ K ∈ Ks₂, K.card / 2)).length; rw [hb₁_drop]; exact hnot)
  have hH_eq : deleteVertsEdges (delIntEdgesList G₁ Ks) ∅ = H := by
    ext u v; simp only [H, G₁, deleteVertsEdges, delIntEdgesList_adj_iff, Finset.notMem_empty,
      not_false_eq_true, and_true]; tauto
  dsimp only at hres
  simp only [Finset.card_empty, add_zero] at hres
  change countGe a' h + (b₁.drop (∑ K ∈ Ks₂, K.card / 2)).length ≤
      starPackCap (b₁.drop (∑ K ∈ Ks₂, K.card / 2)) K_star.card + 1 +
        tauAB (deleteVertsEdges (delIntEdgesList G₁ Ks) ∅) (h - 1) 0 at hres
  rw [hb₁_drop, hH_eq] at hres
  exact hres
structure TrappedWitness (ctx : CaseIICtx) (h : ℕ) where
  hhT : h ∈ ctx.T
  a : List ℕ
  b : List ℕ
  hmem : (a, b) ∈ ctx.F
  u : ℕ
  v : ℕ
  hu1 : 1 ≤ u
  hv1 : 1 ≤ v
  huv : u + v = h + 1
  K_star : Finset (Fin ctx.N)
  hK : K_star ∈ ctx.Ks
  Ks₁ : Finset (Finset (Fin ctx.N))
  hKs₁ : Ks₁ ⊆ ctx.Ks.toFinset.erase K_star
  hsumΔ : (∑ K ∈ Ks₁, K.card / 2) + K_star.card / 2 +
      (∑ K ∈ (ctx.Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + ctx.X.card = ctx.Δ
  hxu_lo : ctx.X.card + 2 ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) u
  hxu_hi : countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) u ≤ K_star.card / 2
  hyv_lo : 2 ≤ countGe (b.drop ((∑ K ∈ (ctx.Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + ctx.X.card)) v
  hyv_hi : countGe (b.drop ((∑ K ∈ (ctx.Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + ctx.X.card)) v ≤
      K_star.card / 2 - ctx.X.card
  hWh : layerW ctx.F h = ((∑ K ∈ Ks₁, K.card / 2) +
      (∑ K ∈ (ctx.Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + ctx.X.card) +
      (countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) u +
       countGe (b.drop ((∑ K ∈ (ctx.Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + ctx.X.card)) v - 1)
  hW'_lt : layerW ctx.F' h + K_star.card / 2 <
      countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) u +
      countGe (b.drop ((∑ K ∈ (ctx.Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + ctx.X.card)) v - 1
  hW'_w : layerW ctx.F' h + 2 ≤ K_star.card / 2
  hWh_hi : layerW ctx.F h ≤ ctx.Δ + K_star.card / 2 - 1
namespace TrappedWitness
def w_star {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h) : ℕ := w.K_star.card / 2
def b_star {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h) : ℕ := bdryDef ctx.G ctx.D w.K_star
def W₁ {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h) : ℕ := ∑ K ∈ w.Ks₁, K.card / 2
def W₂ {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h) : ℕ :=
  ∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁, K.card / 2
def a' {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h) : List ℕ := w.a.drop w.W₁
def b' {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h) : List ℕ := w.b.drop (w.W₂ + ctx.X.card)
def x_u {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h) : ℕ := countGe w.a' w.u
def y_v {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h) : ℕ := countGe w.b' w.v
lemma ha {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h) : IsValidSeq w.a :=
  (ctx.hF_val (w.a, w.b) w.hmem).1
lemma hb {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h) : IsValidSeq w.b :=
  (ctx.hF_val (w.a, w.b) w.hmem).2
lemma hArr {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h) :
    Arrows ctx.G (starForestL w.a) (starForestL w.b) := ctx.hG (w.a, w.b) w.hmem
lemma ha' {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h) : IsValidSeq w.a' := by
  have h1 : countGe w.a' w.u ≤ w.a'.length := by
    rw [countGe_eq_card_fin]; simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin w.a'.length => w.u ≤ w.a'[i]))
  have h2 : 2 ≤ countGe w.a' w.u := by have := w.hxu_lo; dsimp only [a', W₁]; omega
  exact isValidSeq_drop w.ha w.W₁ (by dsimp only [a'] at h1 h2; rw [List.length_drop] at h1; omega)
lemma hb' {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h) : IsValidSeq w.b' := by
  have h1 : countGe w.b' w.v ≤ w.b'.length := by
    rw [countGe_eq_card_fin]; simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin w.b'.length => w.v ≤ w.b'[i]))
  have h2 : 2 ≤ countGe w.b' w.v := w.hyv_lo
  exact isValidSeq_drop w.hb (w.W₂ + ctx.X.card) (by dsimp only [b'] at h1 h2; rw [List.length_drop] at h1; omega)
lemma hK_card {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h) :
    w.K_star.card = 2 * w.w_star + 1 := ctx.hodd w.K_star w.hK
lemma hbstar_deg {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h) :
    ∑ v ∈ w.K_star, (delIntEdgesList ctx.G ctx.Ks).degree v ≤ w.b_star :=
  sum_degree_delIntEdgesList_le_bdryDef w.hK (ctx.hcomp w.K_star w.hK)
lemma hh_bounds {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h) : 2 ≤ h ∧ h ≤ ctx.D :=
  Finset.mem_Icc.mp (mem_trappedLayers_iff.mp w.hhT).1
lemma hWh_sub_Δ {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h) :
    layerW ctx.F h - ctx.Δ = w.x_u + w.y_v - 1 - w.w_star ∧
    1 ≤ layerW ctx.F h - (ctx.Δ + layerW ctx.F' h) := by
  have h1 := w.hWh; have h2 := w.hsumΔ; have h3 := w.hW'_lt
  dsimp only [x_u, y_v, w_star, a', b', W₁, W₂]; omega
end TrappedWitness
noncomputable def CaseIICtx.witness_of_mem_T (ctx : CaseIICtx) {h : ℕ} (hhT : h ∈ ctx.T) :
    TrappedWitness ctx h := by
  have hgp := gap_partition_of_trappedLayer ctx.hn ctx.hm ctx.hS ctx.Ks ctx.hnd ctx.hodd ctx.X hhT
  let a := Classical.choose hgp
  have h1 := Classical.choose_spec hgp
  let b := Classical.choose h1
  have h2 := Classical.choose_spec h1
  let u := Classical.choose h2.2
  have h3 := Classical.choose_spec h2.2
  let v := Classical.choose h3
  have h4 := Classical.choose_spec h3
  let K_star := Classical.choose h4.2.2.2
  have h5 := Classical.choose_spec h4.2.2.2
  let Ks₁ := Classical.choose h5.2
  have h6 := Classical.choose_spec h5.2
  exact {
    hhT := hhT, a := a, b := b, hmem := h2.1, u := u, v := v
    hu1 := h4.1, hv1 := h4.2.1, huv := h4.2.2.1
    K_star := K_star, hK := h5.1, Ks₁ := Ks₁, hKs₁ := h6.1
    hsumΔ := h6.2.1, hxu_lo := h6.2.2.1, hxu_hi := h6.2.2.2.1
    hyv_lo := h6.2.2.2.2.1, hyv_hi := h6.2.2.2.2.2.1
    hWh := h6.2.2.2.2.2.2.1, hW'_lt := h6.2.2.2.2.2.2.2.1
    hW'_w := h6.2.2.2.2.2.2.2.2.1, hWh_hi := h6.2.2.2.2.2.2.2.2.2
  }
inductive TrappedKind (ctx : CaseIICtx) (h : ℕ) where
  | fitBdryBlue (w : TrappedWitness ctx h) (hu1 : w.u = 1)
      (hfit : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
  | fitBdryRed (w : TrappedWitness ctx h) (hv1 : w.v = 1)
      (hfit : excessSum w.b' + 2 * w.b'.length ≤ w.K_star.card)
  | zeroOffset (α_h β_h : ℕ) (hsum : α_h + β_h = h - 1)
      (hzero : α_h = 0 ∨ β_h = 0 ∨ (Even α_h ∧ Even β_h))
      (hle : layerW ctx.F h ≤ ctx.Δ + tauAB ctx.H α_h β_h) (h_lt_D : h < ctx.D)
  | packTrig (w : TrappedWitness ctx h) (hu2 : 2 ≤ w.u) (hv2 : 2 ≤ w.v)
      (htau : (layerW ctx.F h - ctx.Δ) + (w.w_star - starPackCapGe w.a' w.u (w.K_star.card + w.b_star)) ≤
        tauAB ctx.H (w.u - 1) (w.v - 1) ∨
        (layerW ctx.F h - ctx.Δ) + (w.w_star - starPackCapGe w.b' w.v (w.K_star.card + w.b_star)) ≤
        tauAB ctx.H (w.u - 1) (w.v - 1))
  | noTrig (w : TrappedWitness ctx h) (hu2 : 2 ≤ w.u) (hv2 : 2 ≤ w.v)
      (hx_le : w.x_u ≤ starPackCapGe w.a' w.u (w.K_star.card + w.b_star))
      (hy_le : w.y_v ≤ starPackCapGe w.b' w.v (w.K_star.card + w.b_star))
noncomputable def classify_trapped (ctx : CaseIICtx) {h : ℕ} (hhT : h ∈ ctx.T) : TrappedKind ctx h := by
  let w := ctx.witness_of_mem_T hhT
  have ⟨hh2, hhD⟩ := w.hh_bounds
  have ⟨hsub, hdef⟩ := w.hWh_sub_Δ
  have hKcard := w.hK_card
  by_cases hu1 : w.u = 1
  · by_cases hfit : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card
    · exact TrappedKind.fitBdryBlue w hu1 hfit
    · push Not at hfit
      have hv_eq : w.v = h := by have := w.huv; omega
      have hx_len : w.x_u = w.a'.length := by
        dsimp only [TrappedWitness.x_u]; rw [hu1]
        rw [countGe_eq_card_fin]
        have hall : Finset.univ.filter (fun i : Fin w.a'.length => 1 ≤ w.a'[i]) = Finset.univ :=
          Finset.filter_eq_self.mpr (fun i _ => w.ha'.2.1 _ (List.getElem_mem _))
        rw [hall, Finset.card_univ, Fintype.card_fin]
      have hy_eq : countGe w.b' h = w.y_v := by dsimp only [TrappedWitness.y_v]; rw [hv_eq]
      have hy_pos : 1 ≤ countGe w.b' h := by rw [hy_eq]; have := w.hyv_lo; dsimp only [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂]; omega
      have hu43 := caseII_u43_m_obstruction_symm w.ha w.hb w.hArr w.hK w.hKs₁ hh2 hy_pos hfit
      have hcap : starPackCap w.a' w.K_star.card ≤ w.w_star := by
        rw [hKcard]; exact starPackCap_le_half w.ha' w.w_star
      have hle : layerW ctx.F h ≤ ctx.Δ + tauAB ctx.H 0 (h - 1) := by
        change w.a'.length + countGe w.b' h ≤ starPackCap w.a' w.K_star.card + 1 + tauAB ctx.H 0 (h - 1) at hu43
        omega
      have hltD : h < ctx.D := by
        by_contra hge; push Not at hge
        have heq : h = ctx.D := le_antisymm hhD hge
        have h0 := ctx.degH_zero_tauAB (a := 0) (b := h - 1) (by omega) (Or.inl rfl)
        omega
      exact TrappedKind.zeroOffset 0 (h - 1) (by omega) (Or.inl rfl) hle hltD
  · by_cases hv1 : w.v = 1
    · by_cases hfit : excessSum w.b' + 2 * w.b'.length ≤ w.K_star.card
      · exact TrappedKind.fitBdryRed w hv1 hfit
      · push Not at hfit
        have hu_eq : w.u = h := by have := w.huv; omega
        have hy_len : w.y_v = w.b'.length := by
          dsimp only [TrappedWitness.y_v]; rw [hv1, countGe_eq_card_fin]
          have hall : Finset.univ.filter (fun i : Fin w.b'.length => 1 ≤ w.b'[i]) = Finset.univ :=
            Finset.filter_eq_self.mpr (fun i _ => w.hb'.2.1 _ (List.getElem_mem _))
          rw [hall, Finset.card_univ, Fintype.card_fin]
        have hx_eq : countGe w.a' h = w.x_u := by dsimp only [TrappedWitness.x_u]; rw [hu_eq]
        have hx_pos : 1 ≤ countGe w.a' h := by rw [hx_eq]; have := w.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁]; omega
        have hu43 := u43_m_obstruction_right w.ha w.hb w.hArr w.hK w.hKs₁ hh2 hx_pos hfit
        have hcap : starPackCap w.b' w.K_star.card ≤ w.w_star := by
          rw [hKcard]; exact starPackCap_le_half w.hb' w.w_star
        have hle : layerW ctx.F h ≤ ctx.Δ + tauAB ctx.H (h - 1) 0 := by
          change countGe w.a' h + w.b'.length ≤ starPackCap w.b' w.K_star.card + 1 + tauAB ctx.H (h - 1) 0 at hu43
          omega
        have hltD : h < ctx.D := by
          by_contra hge; push Not at hge
          have heq : h = ctx.D := le_antisymm hhD hge
          have h0 := ctx.degH_zero_tauAB (a := h - 1) (b := 0) (by omega) (Or.inr (Or.inl rfl))
          omega
        exact TrappedKind.zeroOffset (h - 1) 0 (by omega) (Or.inr (Or.inl rfl)) hle hltD
    · have hu2 : 2 ≤ w.u := by have := w.hu1; omega
      have hv2 : 2 ≤ w.v := by have := w.hv1; omega
      by_cases hxa : starPackCapGe w.a' w.u (w.K_star.card + w.b_star) < w.x_u
      · have hxa' : starPackCapGe (w.a.drop (∑ K ∈ w.Ks₁, K.card / 2)) w.u (w.K_star.card - 0 + w.b_star) <
            countGe (w.a.drop (∑ K ∈ w.Ks₁, K.card / 2)) w.u := by
          dsimp only [TrappedWitness.a', TrappedWitness.x_u, TrappedWitness.W₁] at hxa
          simpa only [Nat.sub_zero] using hxa
        have hobs := lemma43_split_pack_obstruction w.ha w.hb w.hArr w.hK w.hKs₁ (X := ctx.X) w.hbstar_deg
          hu2 w.hv1 (Nat.zero_le _) hxa' (by have := w.hyv_lo; omega)
        simp only [Nat.sub_zero, add_zero] at hobs
        change w.x_u + w.y_v ≤ starPackCapGe w.a' w.u (w.K_star.card + w.b_star) + 1 + tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
        have hcap_le_w : starPackCapGe w.a' w.u (w.K_star.card + w.b_star) ≤ w.w_star := by
          have hKb := ctx.hK_bounds w.hK
          have h1 : starPackCapGe w.a' w.u (w.K_star.card + w.b_star) ≤ gap2Q w.w_star w.b_star w.u := by
            rw [hKcard]; exact starPackCapGe_le_gap2Q w.u w.w_star w.b_star
          have h2 : gap2Q w.w_star w.b_star w.u + 1 ≤ w.w_star :=
            gap2Q_lt_w hKb.2.2.1 (by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega) hu2
          omega
        exact TrappedKind.packTrig w hu2 hv2 (Or.inl (by omega))
      · by_cases hyb : starPackCapGe w.b' w.v (w.K_star.card + w.b_star) < w.y_v
        · have hyb' : starPackCapGe (w.b.drop ((∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁, K.card / 2) + ctx.X.card)) w.v (w.K_star.card - 0 + w.b_star) <
              countGe (w.b.drop ((∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁, K.card / 2) + ctx.X.card)) w.v := by
            dsimp only [TrappedWitness.b', TrappedWitness.y_v, TrappedWitness.W₂] at hyb
            simpa only [Nat.sub_zero] using hyb
          have hobs := lemma43_split_pack_obstruction_symm w.ha w.hb w.hArr w.hK w.hKs₁ w.hbstar_deg
            w.hu1 hv2 (Nat.zero_le _) hyb' (by have := w.hxu_lo; omega)
          simp only [Nat.sub_zero, add_zero] at hobs
          change w.x_u + w.y_v ≤ starPackCapGe w.b' w.v (w.K_star.card + w.b_star) + 1 + tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
          have hcap_le_w : starPackCapGe w.b' w.v (w.K_star.card + w.b_star) ≤ w.w_star := by
            have hKb := ctx.hK_bounds w.hK
            have h1 : starPackCapGe w.b' w.v (w.K_star.card + w.b_star) ≤ gap2Q w.w_star w.b_star w.v := by
              rw [hKcard]; exact starPackCapGe_le_gap2Q w.v w.w_star w.b_star
            have h2 : gap2Q w.w_star w.b_star w.v + 1 ≤ w.w_star :=
              gap2Q_lt_w hKb.2.2.1 (by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega) hv2
            omega
          exact TrappedKind.packTrig w hu2 hv2 (Or.inr (by omega))
        · exact TrappedKind.noTrig w hu2 hv2 (by omega) (by omega)
end
end Erdos561
end Mod113
section Mod114
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
def redKs1_fb {N : ℕ} (G : SimpleGraph (Fin N)) (Ks₁ : Finset (Finset (Fin N)))
    (R₀ : SimpleGraph (Fin N)) : SimpleGraph (Fin N) where
  Adj u v := (G.Adj u v ∧ ∃ K ∈ Ks₁, u ∈ K ∧ v ∈ K) ∨ R₀.Adj u v
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, K, hK, hu, hv⟩ | h2
    · exact Or.inl ⟨h1.symm, K, hK, hv, hu⟩
    · exact Or.inr h2.symm⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨h1, _⟩ | h2
    · exact G.loopless.irrefl x h1
    · exact R₀.loopless.irrefl x h2⟩
private lemma ctx_N_pos {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀) : 0 < ctx.N := by
  have h1 := w.hK_card
  have h2 : w.K_star.card ≤ ctx.N := by simpa using Finset.card_le_univ w.K_star
  omega
private lemma card_stars_hitting_set_le {N : ℕ} (hN : 0 < N) {G : SimpleGraph (Fin N)} {l : List ℕ}
    (c : (starForestL l).Copy G) (J : Finset (Fin l.length)) (S : Finset (Fin N))
    (hhit : ∀ i ∈ J, ∃ j : Fin (l[i] + 1), c ⟨i, j⟩ ∈ S) : J.card ≤ S.card := by
  let f : Fin l.length → Fin N := fun i =>
    if hi : i ∈ J then c ⟨i, (hhit i hi).choose⟩ else ⟨0, hN⟩
  refine Finset.card_le_card_of_injOn f (fun i hi => ?_) (fun i₁ hi₁ i₂ hi₂ heq => ?_)
  · have hi' : i ∈ J := Finset.mem_coe.mp hi
    simp only [f, dif_pos hi']
    exact (hhit i hi').choose_spec
  · have hi₁' : i₁ ∈ J := Finset.mem_coe.mp hi₁
    have hi₂' : i₂ ∈ J := Finset.mem_coe.mp hi₂
    simp only [f, dif_pos hi₁', dif_pos hi₂'] at heq
    exact (Sigma.mk.inj (c.injective heq)).1
private lemma card_stars_using_Ks_le {N : ℕ} {G : SimpleGraph (Fin N)} {l : List ℕ}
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
      have h0 := eq_of_heq (Sigma.mk.inj (c.injective heq)).2
      exact Fin.succ_ne_zero _ h0.symm
    have hbiU : J_K.biUnion g ⊆ K := by
      intro x hx; rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
      simp only [g, dif_pos hi, Finset.mem_insert, Finset.mem_singleton] at hxi
      have hsp := (Finset.mem_filter.mp hi).2.choose_spec
      rcases hxi with rfl | rfl
      · exact hsp.1
      · exact hsp.2
    have hle := Finset.card_le_card hbiU
    rw [Finset.card_biUnion hdisj] at hle
    have hsum : ∑ i ∈ J_K, (g i).card = 2 * J_K.card := by
      rw [Finset.sum_congr rfl hcard_g, Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  omega
private lemma no_red_of_vc {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {R₀ : SimpleGraph (Fin ctx.N)} {S : Finset (Fin ctx.N)}
    (hS : S.card ≤ w.a'.length - 1)
    (hcov : ∀ u v, R₀.Adj u v → u ∈ S ∨ v ∈ S) :
    ¬ (starForestL w.a).IsContained (redKs1_fb ctx.G w.Ks₁ R₀) := by
  rintro ⟨cR⟩
  let J_K := Finset.univ.filter (fun i : Fin w.a.length =>
    ∃ K ∈ w.Ks₁, ∃ j : Fin w.a[i], cR ⟨i, 0⟩ ∈ K ∧ cR ⟨i, j.succ⟩ ∈ K)
  have hJK : J_K.card ≤ w.W₁ := card_stars_using_Ks_le cR w.Ks₁
  let J_R := Finset.univ \ J_K
  have hJR : w.a'.length ≤ J_R.card := by
    have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J_K)
    rw [Finset.card_univ, Fintype.card_fin] at hs
    have hlen : w.a'.length = w.a.length - w.W₁ := List.length_drop ..
    dsimp only [J_R]; omega
  have htouch : ∀ i ∈ J_R, ∃ j : Fin (w.a[i] + 1), cR ⟨i, j⟩ ∈ S := fun i hi => by
    have hpos : 0 < w.a[i] := w.ha.2.1 _ (List.getElem_mem _)
    let j0 : Fin w.a[i] := ⟨0, hpos⟩
    have hadj : (redKs1_fb ctx.G w.Ks₁ R₀).Adj (cR ⟨i, 0⟩) (cR ⟨i, j0.succ⟩) :=
      cR.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
    rcases hadj with ⟨_, K, hK, h0, hj⟩ | hR₀
    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, j0, h0, hj⟩) (Finset.mem_sdiff.mp hi).2
    · rcases hcov _ _ hR₀ with h1 | h2
      · exact ⟨0, h1⟩
      · exact ⟨j0.succ, h2⟩
  have hle := card_stars_hitting_set_le (ctx_N_pos w) cR J_R S htouch
  have hs_pos : 1 ≤ w.a'.length := isValidSeq_length_pos w.ha'
  omega
private lemma extract_good_blue_h_stars {ctx : CaseIICtx} {h₀ h : ℕ}
    (w : TrappedWitness ctx h₀) {R : SimpleGraph (Fin ctx.N)}
    (cB : (starForestL w.b).Copy (ctx.G \ R)) :
    ∃ J : Finset (Fin w.b.length), countGe w.b' h ≤ J.card ∧
      (∀ i ∈ J, h ≤ w.b[i]) ∧
      (∀ i ∈ J, ∀ j : Fin (w.b[i] + 1), cB ⟨i, j⟩ ∉ ctx.X) ∧
      (∀ i ∈ J, ∀ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁, ∀ j : Fin w.b[i],
        ¬ (cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, j.succ⟩ ∈ K)) := by
  set Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
  let J_all := Finset.univ.filter (fun i : Fin w.b.length => h ≤ w.b[i])
  let J_X := Finset.univ.filter (fun i : Fin w.b.length => ∃ j : Fin (w.b[i] + 1), cB ⟨i, j⟩ ∈ ctx.X)
  let J_K := Finset.univ.filter (fun i : Fin w.b.length =>
    ∃ K ∈ Ks₂, ∃ j : Fin w.b[i], cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, j.succ⟩ ∈ K)
  let J_good := J_all \ (J_X ∪ J_K)
  have hJX : J_X.card ≤ ctx.X.card :=
    card_stars_hitting_set_le (ctx_N_pos w) cB J_X ctx.X (fun _ hi => (Finset.mem_filter.mp hi).2)
  have hJK : J_K.card ≤ w.W₂ := card_stars_using_Ks_le cB Ks₂
  have hcard : countGe w.b' h ≤ J_good.card := by
    have h1 := Finset.card_sdiff_add_card_inter J_all (J_X ∪ J_K)
    have h2 : (J_all ∩ (J_X ∪ J_K)).card ≤ (J_X ∪ J_K).card := Finset.card_le_card Finset.inter_subset_right
    have h3 := Finset.card_union_le J_X J_K
    have hJall : J_all.card = countGe w.b h := by rw [countGe_eq_card_fin]
    have hcb' : countGe w.b' h = countGe w.b h - (w.W₂ + ctx.X.card) :=
      ns_countGe_drop_antitone w.hb.2.2 (w.W₂ + ctx.X.card) h
    dsimp only [J_good]; omega
  refine ⟨J_good, hcard, fun i hi => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2,
    fun i hi j hj => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hj⟩)),
    fun i hi K hK j hj => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, j, hj⟩))⟩
private lemma disjoint_h_stars_in_H_le_tau {N h : ℕ} (hN : 0 < N) (hh : 2 ≤ h)
    {H G' : SimpleGraph (Fin N)} {b : List ℕ} (cB : (starForestL b).Copy G')
    (J : Finset (Fin b.length)) (hge : ∀ i ∈ J, h ≤ b[i])
    (hinH : ∀ i ∈ J, ∀ j : Fin b[i], H.Adj (cB ⟨i, 0⟩) (cB ⟨i, j.succ⟩)) :
    J.card ≤ tauAB H 0 (h - 1) := by
  obtain ⟨U, ⟨R₀, _, hR₀deg, hB₀deg⟩, hUcard⟩ := exists_min_tauAB H 0 (h - 1)
  have hhit : ∀ i ∈ J, ∃ j : Fin (b[i] + 1), cB ⟨i, j⟩ ∈ U := fun i hi => by
    by_contra hall; push Not at hall
    have hsub : (Finset.univ : Finset (Fin b[i])).image (fun j => cB ⟨i, j.succ⟩) ⊆
        (deleteVertsEdges H U \ R₀).neighborFinset (cB ⟨i, 0⟩) := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      rw [mem_neighborFinset]
      refine ⟨⟨hinH i hi j, hall 0, hall j.succ⟩, fun hR => ?_⟩
      have hdeg0 := hR₀deg (cB ⟨i, 0⟩)
      have hpos : 0 < R₀.degree (cB ⟨i, 0⟩) := by
        rw [← R₀.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨_, (mem_neighborFinset ..).mpr hR⟩
      omega
    have hc := Finset.card_le_card hsub
    have hinj_l : Function.Injective (fun j : Fin b[i] => cB ⟨i, j.succ⟩) := fun j₁ j₂ heq =>
      Fin.succ_injective _ (eq_of_heq (Sigma.mk.inj (cB.injective heq)).2)
    rw [Finset.card_image_of_injective _ hinj_l,
      Finset.card_univ, Fintype.card_fin, (deleteVertsEdges H U \ R₀).card_neighborFinset_eq_degree] at hc
    have hdegB := hB₀deg (cB ⟨i, 0⟩); have hbi := hge i hi; omega
  exact le_trans (card_stars_hitting_set_le hN cB J U hhit) (le_of_eq hUcard)
private lemma adj_H_of_blue_not_Kstar {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {R₀ : SimpleGraph (Fin ctx.N)} {u v : Fin ctx.N}
    (hB : (ctx.G \ redKs1_fb ctx.G w.Ks₁ R₀).Adj u v)
    (huX : u ∉ ctx.X) (hvX : v ∉ ctx.X)
    (hnoK2 : ∀ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁, ¬ (u ∈ K ∧ v ∈ K))
    (hnoKstar : ¬ (u ∈ w.K_star ∧ v ∈ w.K_star)) :
    ctx.H.Adj u v := by
  refine ⟨(delIntEdgesList_adj_iff ctx.G ctx.Ks u v).mpr ⟨hB.1, fun K hK h => ?_⟩, huX, hvX⟩
  by_cases hKe : K = w.K_star
  · subst hKe; exact hnoKstar h
  · have hKer : K ∈ ctx.Ks.toFinset.erase w.K_star := Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hK⟩
    by_cases h1 : K ∈ w.Ks₁
    · exact hB.2 (Or.inl ⟨hB.1, K, h1, h.1, h.2⟩)
    · exact hnoK2 K (Finset.mem_sdiff.mpr ⟨hKer, h1⟩) h
theorem fitBdry_U_bound {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hfit : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    {h : ℕ} (hh2 : 2 ≤ h) :
    countGe w.b' h ≤ (2 * (w.w_star + 1 - w.a'.length) - excessSum w.a') + tauAB ctx.H 0 (h - 1) := by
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
    have hJK : J_K.card ≤ w.W₁ := card_stars_using_Ks_le cR w.Ks₁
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
    have hsum_le : ∑ i ∈ J_R, (w.a[i] + 1) ≤ (w.K_star \ U).card := by
      have hc := Finset.card_le_card hV_sub
      rw [Finset.card_biUnion hV_disj, Finset.sum_congr rfl hV_card] at hc; exact hc
    have hsum_ge : 2 * s + E_a ≤ ∑ i ∈ J_R, (w.a[i] + 1) := by
      have ha'_sum : 2 * s + E_a = w.a'.sum + w.a'.length := by
        have hlen : w.a'.sum = w.a'.length + excessSum w.a' := by
          unfold excessSum
          have h1 : w.a'.sum = ∑ r : Fin w.a'.length, w.a'[r] := by
            conv_lhs => rw [← List.ofFn_getElem (xs := w.a')]
            rw [List.sum_ofFn]; rfl
          rw [h1]
          have h2 : ∑ r : Fin w.a'.length, w.a'[r] = ∑ r : Fin w.a'.length, (1 + (w.a'[r] - 1)) :=
            Finset.sum_congr rfl (fun r _ => by have h1' : 1 ≤ w.a'[r] := w.ha'.2.1 _ (List.getElem_mem r.isLt); omega)
          rw [h2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        dsimp only [s, E_a]; omega
      rw [ha'_sum]
      obtain ⟨J_sub, hJ_sub, hJ_card⟩ := Finset.exists_subset_card_eq hJR_card
      have hsub_le : ∑ i ∈ J_sub, (w.a[i] + 1) ≤ ∑ i ∈ J_R, (w.a[i] + 1) :=
        Finset.sum_le_sum_of_subset hJ_sub
      have hge_drop : w.a'.sum ≤ ∑ i ∈ J_sub, w.a[i] := by
        let e : Fin s ↪o Fin w.a.length := J_sub.orderEmbOfFin hJ_card
        have he_le : ∀ r : Fin s, (e r).val ≤ w.W₁ + r.val := by
          intro r
          have hstep : ∀ d : ℕ, ∀ (q : Fin s), r.val + d = q.val → (e r).val + d ≤ (e q).val := by
            intro d; induction d with
            | zero => intro q hq; have : r = q := Fin.ext (by omega); subst this; simp
            | succ d ih =>
              intro q hq
              let q' : Fin s := ⟨r.val + d, by omega⟩
              have h1 := ih q' rfl
              have hlt : (e q').val < (e q).val := e.strictMono (show q' < q by simp [Fin.lt_def, q']; omega)
              omega
          let last : Fin s := ⟨s - 1, by omega⟩
          have h1 := hstep (s - 1 - r.val) last (by dsimp [last]; omega)
          have h2 : (e last).val < w.a.length := (e last).isLt
          have hlen_s : s = w.a.length - w.W₁ := List.length_drop ..
          omega
        have hsum_e : ∑ i ∈ J_sub, w.a[i] = ∑ r : Fin s, w.a[e r] :=
          (Finset.sum_bij (fun (r : Fin s) _ => e r)
            (fun r _ => Finset.orderEmbOfFin_mem J_sub hJ_card r)
            (fun _ _ _ _ h => e.injective h)
            (fun i hi => by
              have hmem : i ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hi
              rcases hmem with ⟨r, rfl⟩; exact ⟨r, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)).symm
        have hsum_a' : w.a'.sum = ∑ r : Fin s, w.a'[r.val]'r.isLt := by
          conv_lhs => rw [← List.ofFn_getElem (xs := w.a')]
          rw [List.sum_ofFn]
        rw [hsum_e, hsum_a']
        refine Finset.sum_le_sum (fun r _ => ?_)
        have hlen_s : s = w.a.length - w.W₁ := List.length_drop ..
        have hlt_a : w.W₁ + r.val < w.a.length := by omega
        have ha'_get : w.a'[r.val]'r.isLt = w.a[w.W₁ + r.val]'hlt_a := List.getElem_drop
        rw [ha'_get]
        exact isValidSeq_antitone w.ha (show (e r : Fin w.a.length) ≤ ⟨w.W₁ + r.val, hlt_a⟩ from he_le r)
      have hsplit : ∑ i ∈ J_sub, (w.a[i] + 1) = (∑ i ∈ J_sub, w.a[i]) + J_sub.card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      omega
    have hsdiff_card := Finset.card_sdiff_add_card_eq_card hUK
    omega
  obtain ⟨cB⟩ := (w.hArr R hR_le).resolve_left hnoR
  obtain ⟨J_good, hJg_card, hJg_ge, hJg_noX, hJg_noK2⟩ := extract_good_blue_h_stars w cB
  let J_U := J_good.filter (fun i => ∃ j : Fin (w.b[i] + 1), cB ⟨i, j⟩ ∈ U)
  let J_H := J_good \ J_U
  have hJU : J_U.card ≤ U.card :=
    card_stars_hitting_set_le (ctx_N_pos w) cB J_U U (fun _ hi => (Finset.mem_filter.mp hi).2)
  have hJH : J_H.card ≤ tauAB ctx.H 0 (h - 1) := by
    refine disjoint_h_stars_in_H_le_tau (ctx_N_pos w) hh2 cB J_H
      (fun i hi => hJg_ge i (Finset.mem_sdiff.mp hi).1) (fun i hi j => ?_)
    have hig := (Finset.mem_sdiff.mp hi).1
    have hnotU : ∀ t : Fin (w.b[i] + 1), cB ⟨i, t⟩ ∉ U := fun t ht =>
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hig, t, ht⟩)
    have hBadj : (ctx.G \ R).Adj (cB ⟨i, 0⟩) (cB ⟨i, j.succ⟩) :=
      cB.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
    refine adj_H_of_blue_not_Kstar w hBadj (hJg_noX i hig 0) (hJg_noX i hig j.succ)
      (fun K hK => hJg_noK2 i hig K hK j) (fun ⟨h0, hj⟩ => ?_)
    exact hBadj.2 (Or.inr ⟨hBadj.1, Finset.mem_sdiff.mpr ⟨h0, hnotU 0⟩, Finset.mem_sdiff.mpr ⟨hj, hnotU j.succ⟩⟩)
  have hsp : J_H.card + J_U.card = J_good.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ J_good)
  omega
private lemma disjoint_of_pairwise_mem {α : Type*} {l : List (Finset α)} (hp : l.Pairwise Disjoint)
    {A B : Finset α} (hA : A ∈ l) (hB : B ∈ l) (hne : A ≠ B) : Disjoint A B := by
  induction l with
  | nil => simp at hA
  | cons x xs ih =>
    rcases List.pairwise_cons.mp hp with ⟨hx, hxs⟩
    rcases List.mem_cons.mp hA with rfl | hA' <;> rcases List.mem_cons.mp hB with rfl | hB'
    · exact absurd rfl hne
    · exact hx B hB'
    · exact (hx A hA').symm
    · exact ih hxs hA' hB'
theorem fitBdry_S_bdry_bound {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hs_le : w.a'.length ≤ w.w_star) (hb_le : w.b_star ≤ w.a'.length - 1)
    {h : ℕ} (hh2 : 2 ≤ h) :
    let c := w.w_star + 1 - w.a'.length
    countGe w.b' h ≤ (w.w_star - c) / (h + 1) + (w.w_star + c + 1) / (h + 1) + tauAB ctx.H 0 (h - 1) := by
  intro c
  set s := w.a'.length
  let V_bdry := w.K_star.filter (fun v => 1 ≤ (delIntEdgesList ctx.G ctx.Ks).degree v)
  have hVb_card : V_bdry.card ≤ s - 1 := by
    have hsum : V_bdry.card ≤ ∑ v ∈ w.K_star, (delIntEdgesList ctx.G ctx.Ks).degree v := by
      calc V_bdry.card = ∑ _ ∈ V_bdry, 1 := by simp
        _ ≤ ∑ v ∈ V_bdry, (delIntEdgesList ctx.G ctx.Ks).degree v :=
            Finset.sum_le_sum (fun v hv => (Finset.mem_filter.mp hv).2)
        _ ≤ ∑ v ∈ w.K_star, (delIntEdgesList ctx.G ctx.Ks).degree v :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset ..)
    exact le_trans hsum (le_trans w.hbstar_deg hb_le)
  have hKcard := w.hK_card
  have hdiff_ge : (s - 1) - V_bdry.card ≤ (w.K_star \ V_bdry).card := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun v => 1 ≤ (delIntEdgesList ctx.G ctx.Ks).degree v) w.K_star)
    dsimp only [V_bdry] at hVb_card ⊢; omega
  obtain ⟨S_ext, hSext_sub, hSext_card⟩ := Finset.exists_subset_card_eq hdiff_ge
  let S := V_bdry ∪ S_ext
  have hS_sub : S ⊆ w.K_star := Finset.union_subset (Finset.filter_subset ..) (Finset.Subset.trans hSext_sub Finset.sdiff_subset)
  have hS_disj : Disjoint V_bdry S_ext := Finset.disjoint_of_subset_right hSext_sub disjoint_sdiff_self_right
  have hS_card : S.card = s - 1 := by rw [Finset.card_union_of_disjoint hS_disj, hSext_card]; omega
  let I := w.K_star \ S
  have hI_card : I.card = w.w_star + c + 1 := by
    have := Finset.card_sdiff_add_card_eq_card hS_sub
    have hs_pos : 1 ≤ s := isValidSeq_length_pos w.ha'
    dsimp only [c, I]; omega
  have hS_card' : S.card = w.w_star - c := by
    have hs_pos : 1 ≤ s := isValidSeq_length_pos w.ha'
    dsimp only [c]; omega
  let R₀ : SimpleGraph (Fin ctx.N) := {
    Adj := fun u v => ctx.G.Adj u v ∧ ((u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S))
    symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
    loopless := ⟨fun x h => ctx.G.loopless.irrefl x h.1⟩
  }
  let R := redKs1_fb ctx.G w.Ks₁ R₀
  have hR_le : R ≤ ctx.G := fun _ _ h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1
  have hnoR : ¬ (starForestL w.a).IsContained R :=
    no_red_of_vc w (le_of_eq hS_card) (fun _ _ ⟨_, h⟩ => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [left; right] <;> exact h1)
  obtain ⟨cB⟩ := (w.hArr R hR_le).resolve_left hnoR
  obtain ⟨J_good, hJg_card, hJg_ge, hJg_noX, hJg_noK2⟩ := extract_good_blue_h_stars w cB
  have hno_bdry : ∀ u v, (ctx.G \ R).Adj u v → u ∈ w.K_star → v ∉ w.K_star → False := fun u v hB hu hv => by
    have hadj_del : (delIntEdgesList ctx.G ctx.Ks).Adj u v := by
      rw [delIntEdgesList_adj_iff]; refine ⟨hB.1, fun K hK ⟨huK, hvK⟩ => ?_⟩
      by_cases hKe : K = w.K_star
      · subst hKe; exact hv hvK
      · exact Finset.disjoint_left.mp (disjoint_of_pairwise_mem ctx.hdisj hK w.hK hKe) huK hu
    have hdeg_pos : 1 ≤ (delIntEdgesList ctx.G ctx.Ks).degree u := by
      rw [← (delIntEdgesList ctx.G ctx.Ks).card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v, (mem_neighborFinset ..).mpr hadj_del⟩
    have huS : u ∈ S := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, hdeg_pos⟩)
    have hvS : v ∉ S := fun h => hv (hS_sub h)
    exact hB.2 (Or.inr ⟨hB.1, Or.inl ⟨huS, hvS⟩⟩)
  let J_S := J_good.filter (fun i => cB ⟨i, 0⟩ ∈ S)
  let J_I := J_good.filter (fun i => cB ⟨i, 0⟩ ∈ I)
  let J_H := J_good.filter (fun i => cB ⟨i, 0⟩ ∉ w.K_star)
  have hcov : J_good ⊆ J_S ∪ (J_I ∪ J_H) := fun i hi => by
    by_cases hK : cB ⟨i, 0⟩ ∈ w.K_star
    · by_cases hS : cB ⟨i, 0⟩ ∈ S
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hS⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, Finset.mem_sdiff.mpr ⟨hK, hS⟩⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, hK⟩))
  have hpack : ∀ (T_set : Finset (Fin ctx.N)) (J_T : Finset (Fin w.b.length)),
      (∀ i ∈ J_T, h ≤ w.b[i]) → (∀ i ∈ J_T, ∀ j : Fin (w.b[i] + 1), cB ⟨i, j⟩ ∈ T_set) →
      J_T.card ≤ T_set.card / (h + 1) := fun T_set J_T hge hin => by
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos h)]
    let V_i : Fin w.b.length → Finset (Fin ctx.N) := fun i =>
      (Finset.univ : Finset (Fin (w.b[i] + 1))).image (fun j => cB ⟨i, j⟩)
    have hdisj : (J_T : Set (Fin w.b.length)).PairwiseDisjoint V_i := by
      intro i₁ _ i₂ _ hne; change Disjoint (V_i i₁) (V_i i₂); rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨j₂, _, heq⟩
      exact hne (Sigma.mk.inj (cB.injective heq)).1.symm
    have hsub : J_T.biUnion V_i ⊆ T_set := by
      intro x hx; rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
      rcases Finset.mem_image.mp hxi with ⟨j, _, rfl⟩; exact hin i hi j
    have hc := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj] at hc
    have hle : J_T.card * (h + 1) ≤ ∑ i ∈ J_T, (V_i i).card := by
      calc J_T.card * (h + 1) = ∑ _ ∈ J_T, (h + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ i ∈ J_T, (V_i i).card := Finset.sum_le_sum (fun i hi => by
            dsimp only [V_i]
            have hinj_j : Function.Injective (fun j : Fin (w.b[i] + 1) => cB ⟨i, j⟩) := fun j₁ j₂ heq =>
              eq_of_heq (Sigma.mk.inj (cB.injective heq)).2
            rw [Finset.card_image_of_injective _ hinj_j, Finset.card_univ, Fintype.card_fin]
            have := hge i hi; omega)
    rw [Nat.succ_eq_add_one]; omega
  have hJS_le : J_S.card ≤ S.card / (h + 1) := hpack S J_S (fun i hi => hJg_ge i (Finset.mem_filter.mp hi).1) (fun i hi j => by
    have h0 : cB ⟨i, 0⟩ ∈ S := (Finset.mem_filter.mp hi).2
    by_cases hj0 : j.val = 0
    · rw [show j = 0 from Fin.ext hj0]; exact h0
    · let l : Fin w.b[i] := ⟨j.val - 1, by omega⟩
      rw [show j = l.succ from Fin.ext (by dsimp [l]; omega)]
      have hB : (ctx.G \ R).Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) :=
        cB.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
      by_contra hnot; exact hB.2 (Or.inr ⟨hB.1, Or.inl ⟨h0, hnot⟩⟩))
  have hJI_le : J_I.card ≤ I.card / (h + 1) := hpack I J_I (fun i hi => hJg_ge i (Finset.mem_filter.mp hi).1) (fun i hi j => by
    have h0 : cB ⟨i, 0⟩ ∈ I := (Finset.mem_filter.mp hi).2
    by_cases hj0 : j.val = 0
    · rw [show j = 0 from Fin.ext hj0]; exact h0
    · let l : Fin w.b[i] := ⟨j.val - 1, by omega⟩
      rw [show j = l.succ from Fin.ext (by dsimp [l]; omega)]
      have hB : (ctx.G \ R).Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) :=
        cB.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
      have h0K : cB ⟨i, 0⟩ ∈ w.K_star := (Finset.mem_sdiff.mp h0).1
      have h0notS : cB ⟨i, 0⟩ ∉ S := (Finset.mem_sdiff.mp h0).2
      have hlK : cB ⟨i, l.succ⟩ ∈ w.K_star := by by_contra hnot; exact hno_bdry _ _ hB h0K hnot
      have hlnotS : cB ⟨i, l.succ⟩ ∉ S := fun hlS => hB.2 (Or.inr ⟨hB.1, Or.inr ⟨hlS, h0notS⟩⟩)
      exact Finset.mem_sdiff.mpr ⟨hlK, hlnotS⟩)
  have hJH_le : J_H.card ≤ tauAB ctx.H 0 (h - 1) := by
    refine disjoint_h_stars_in_H_le_tau (ctx_N_pos w) hh2 cB J_H
      (fun i hi => hJg_ge i (Finset.mem_filter.mp hi).1) (fun i hi j => ?_)
    have hig := (Finset.mem_filter.mp hi).1
    have h0notK : cB ⟨i, 0⟩ ∉ w.K_star := (Finset.mem_filter.mp hi).2
    have hB : (ctx.G \ R).Adj (cB ⟨i, 0⟩) (cB ⟨i, j.succ⟩) :=
      cB.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
    exact adj_H_of_blue_not_Kstar w hB (hJg_noX i hig 0) (hJg_noX i hig j.succ)
      (fun K hK => hJg_noK2 i hig K hK j) (fun ⟨h0, _⟩ => h0notK h0)
  have hc1 := Finset.card_le_card hcov
  have hc2 := Finset.card_union_le J_S (J_I ∪ J_H)
  have hc3 := Finset.card_union_le J_I J_H
  rw [hS_card'] at hJS_le; rw [hI_card] at hJI_le
  omega
lemma fitBdry_K_deg_props (ctx : CaseIICtx) {K : Finset (Fin ctx.N)} (hK : K ∈ ctx.Ks) :
    (∀ x ∈ K, degIn ctx.G K x + (delIntEdgesList ctx.G ctx.Ks).degree x = ctx.D) ∧
    (∀ x ∈ K, 4 ≤ degIn ctx.G K x) ∧
    (∑ x ∈ K, (5 - min 5 (degIn ctx.G K x)) ≤ bdryDef ctx.G ctx.D K) ∧
    (∀ S ⊆ K, 6 * S.card ≤ bdryDef ctx.G ctx.D K + ∑ x ∈ S, (1 + degIn ctx.G K x)) := by
  have hD5 := ctx.hD5
  have hcov := ctx.hcomp K hK
  have hKb := smallBdryComp_bounds ctx.hD5 ctx.hα3 hcov
  have hdeg_sum : ∑ v ∈ K, (delIntEdgesList ctx.G ctx.Ks).degree v ≤ bdryDef ctx.G ctx.D K :=
    sum_degree_delIntEdgesList_le_bdryDef hK hcov
  have hdeg_eq : ∀ x ∈ K, degIn ctx.G K x + (delIntEdgesList ctx.G ctx.Ks).degree x = ctx.D := fun x hx => by
    rw [Nat.add_comm, delIntEdgesList_degree_inside ctx.G ctx.hdisj hK hx, hcov.hdeg_G x hx]
  have hdeg4 : ∀ x ∈ K, 4 ≤ degIn ctx.G K x := fun x hx => by
    have h1 := hdeg_eq x hx
    have hbd_le : (delIntEdgesList ctx.G ctx.Ks).degree x ≤ bdryDef ctx.G ctx.D K :=
      le_trans (Finset.single_le_sum (f := fun v => (delIntEdgesList ctx.G ctx.Ks).degree v)
        (fun _ _ => Nat.zero_le _) hx) hdeg_sum
    have h3b : 3 * bdryDef ctx.G ctx.D K < ctx.D := hKb.1
    omega
  have hdef : ∑ x ∈ K, (5 - min 5 (degIn ctx.G K x)) ≤ bdryDef ctx.G ctx.D K := by
    calc ∑ x ∈ K, (5 - min 5 (degIn ctx.G K x))
        ≤ ∑ x ∈ K, (delIntEdgesList ctx.G ctx.Ks).degree x :=
          Finset.sum_le_sum (fun x hx => by have := hdeg_eq x hx; omega)
      _ ≤ bdryDef ctx.G ctx.D K := hdeg_sum
  have hsum_deg : ∀ S ⊆ K, 6 * S.card ≤ bdryDef ctx.G ctx.D K + ∑ x ∈ S, (1 + degIn ctx.G K x) := fun S hSK => by
    have h1 : 6 * S.card ≤ ∑ x ∈ S, (1 + degIn ctx.G K x + (delIntEdgesList ctx.G ctx.Ks).degree x) := by
      calc 6 * S.card = ∑ _ ∈ S, 6 := by simp [mul_comm]
        _ ≤ ∑ x ∈ S, (1 + degIn ctx.G K x + (delIntEdgesList ctx.G ctx.Ks).degree x) :=
            Finset.sum_le_sum (fun x hx => by have := hdeg_eq x (hSK hx); omega)
    rw [Finset.sum_add_distrib] at h1
    have h2 : ∑ x ∈ S, (delIntEdgesList ctx.G ctx.Ks).degree x ≤ bdryDef ctx.G ctx.D K :=
      le_trans (Finset.sum_le_sum_of_subset hSK) hdeg_sum
    omega
  exact ⟨hdeg_eq, hdeg4, hdef, hsum_deg⟩
theorem fitBdry_maxcut_bound {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hs_le : w.a'.length ≤ w.w_star) {h : ℕ} (hh2 : 2 ≤ h) (h2h : ctx.D + w.b_star < 2 * h) :
    countGe w.b' h ≤ (w.w_star + 1 - w.a'.length) + tauAB ctx.H 0 (h - 1) := by
  set s := w.a'.length
  set c := w.w_star + 1 - s
  obtain ⟨A, hA_sub, hA_card, hdeg_same⟩ := exists_maxCut_half_both ctx.G w.K_star
  rw [w.hK_card] at hA_card
  unfold degIn at hdeg_same
  obtain ⟨S, hSA, hS_card⟩ := Finset.exists_subset_card_eq (Nat.min_le_left A.card (s - 1))
  let T₀ := A \ S
  have hT₀_card : T₀.card ≤ c := by
    have := Finset.card_sdiff_add_card_eq_card hSA
    have hs_pos : 1 ≤ s := isValidSeq_length_pos w.ha'
    dsimp only [c, T₀]; omega
  let R₀ : SimpleGraph (Fin ctx.N) := {
    Adj := fun u v => ctx.G.Adj u v ∧ ((u ∈ S ∧ v ∈ w.K_star \ A) ∨ (v ∈ S ∧ u ∈ w.K_star \ A))
    symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
    loopless := ⟨fun x h => ctx.G.loopless.irrefl x h.1⟩
  }
  let R := redKs1_fb ctx.G w.Ks₁ R₀
  have hR_le : R ≤ ctx.G := fun _ _ h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1
  have hnoR : ¬ (starForestL w.a).IsContained R :=
    no_red_of_vc w (le_trans (le_of_eq hS_card) (Nat.min_le_right ..))
      (fun _ _ ⟨_, h⟩ => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [left; right] <;> exact h1)
  obtain ⟨cB⟩ := (w.hArr R hR_le).resolve_left hnoR
  obtain ⟨J_good, hJg_card, hJg_ge, hJg_noX, hJg_noK2⟩ := extract_good_blue_h_stars (h := h) w cB
  let J_T := J_good.filter (fun i => ∃ j : Fin (w.b[i] + 1), cB ⟨i, j⟩ ∈ T₀)
  let J_H := J_good \ J_T
  have hJT : J_T.card ≤ T₀.card :=
    card_stars_hitting_set_le (ctx_N_pos w) cB J_T T₀ (fun _ hi => (Finset.mem_filter.mp hi).2)
  have hJH_out : ∀ i ∈ J_H, cB ⟨i, 0⟩ ∉ w.K_star := by
    intro i hi h0K
    have hig := (Finset.mem_sdiff.mp hi).1
    have hnotT : ∀ t : Fin (w.b[i] + 1), cB ⟨i, t⟩ ∉ T₀ := fun t ht =>
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hig, t, ht⟩)
    let x := cB ⟨i, 0⟩
    let L := (Finset.univ : Finset (Fin w.b[i])).image (fun j : Fin w.b[i] => cB ⟨i, j.succ⟩)
    have hL_card : h ≤ L.card := by
      dsimp only [L]
      have hinj_l : Function.Injective (fun j : Fin w.b[i] => cB ⟨i, j.succ⟩) := fun j₁ j₂ heq =>
        Fin.succ_injective _ (eq_of_heq (Sigma.mk.inj (cB.injective heq)).2)
      rw [Finset.card_image_of_injective _ hinj_l, Finset.card_univ, Fintype.card_fin]
      exact hJg_ge i hig
    have hL_sub : L ⊆ ((if x ∈ A then A else w.K_star \ A).filter (fun u => ctx.G.Adj x u)) ∪
        (delIntEdgesList ctx.G ctx.Ks).neighborFinset x := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      have hBadj : (ctx.G \ R).Adj x (cB ⟨i, j.succ⟩) :=
        cB.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
      by_cases hyK : cB ⟨i, j.succ⟩ ∈ w.K_star
      · apply Finset.mem_union_left
        rw [Finset.mem_filter]
        refine ⟨?_, hBadj.1⟩
        by_cases hxA : x ∈ A
        · simp only [hxA, ↓reduceIte]
          have hxS : x ∈ S := by by_contra hnot; exact hnotT 0 (Finset.mem_sdiff.mpr ⟨hxA, hnot⟩)
          by_contra hyA
          exact hBadj.2 (Or.inr ⟨hBadj.1, Or.inl ⟨hxS, Finset.mem_sdiff.mpr ⟨hyK, hyA⟩⟩⟩)
        · simp only [hxA, ↓reduceIte]
          have hxB : x ∈ w.K_star \ A := Finset.mem_sdiff.mpr ⟨h0K, hxA⟩
          refine Finset.mem_sdiff.mpr ⟨hyK, fun hyA => ?_⟩
          have hyS : cB ⟨i, j.succ⟩ ∈ S := by by_contra hnot; exact hnotT j.succ (Finset.mem_sdiff.mpr ⟨hyA, hnot⟩)
          exact hBadj.2 (Or.inr ⟨hBadj.1, Or.inr ⟨hyS, hxB⟩⟩)
      · apply Finset.mem_union_right
        rw [mem_neighborFinset, delIntEdgesList_adj_iff]
        refine ⟨hBadj.1, fun K hK hpair => ?_⟩
        by_cases hKe : K = w.K_star
        · subst hKe; exact hyK hpair.2
        · exact Finset.disjoint_left.mp (disjoint_of_pairwise_mem ctx.hdisj hK w.hK hKe) hpair.1 h0K
    have hL_le := le_trans (Finset.card_le_card hL_sub) (Finset.card_union_le ..)
    rw [(delIntEdgesList ctx.G ctx.Ks).card_neighborFinset_eq_degree] at hL_le
    have hdin_add : (w.K_star.filter (fun u => ctx.G.Adj x u)).card +
        (delIntEdgesList ctx.G ctx.Ks).degree x ≤ ctx.D :=
      ((fitBdry_K_deg_props ctx w.hK).1 x h0K).le
    have hdb_le : (delIntEdgesList ctx.G ctx.Ks).degree x ≤ w.b_star :=
      le_trans (Finset.single_le_sum (f := fun v => (delIntEdgesList ctx.G ctx.Ks).degree v)
        (fun _ _ => Nat.zero_le _) h0K) w.hbstar_deg
    have hlt := fitBdry_maxcut_deg_bound (hdeg_same x h0K) hdin_add hdb_le h2h
    omega
  have hJH : J_H.card ≤ tauAB ctx.H 0 (h - 1) := by
    refine disjoint_h_stars_in_H_le_tau (ctx_N_pos w) hh2 cB J_H
      (fun i hi => hJg_ge i (Finset.mem_sdiff.mp hi).1) (fun i hi j => ?_)
    have hig := (Finset.mem_sdiff.mp hi).1
    have hBadj : (ctx.G \ R).Adj (cB ⟨i, 0⟩) (cB ⟨i, j.succ⟩) :=
      cB.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
    exact adj_H_of_blue_not_Kstar w hBadj (hJg_noX i hig 0) (hJg_noX i hig j.succ)
      (fun K hK => hJg_noK2 i hig K hK j) (fun ⟨h0, _⟩ => hJH_out i hi h0)
  have hsp : J_H.card + J_T.card = J_good.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ J_good)
  omega
end Erdos561
end Mod114
section Mod115
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma card_stars_hitting_set_le_fb {N : ℕ} (hN : 0 < N) {G : SimpleGraph (Fin N)} {l : List ℕ}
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
lemma card_stars_using_Ks_le_fb {N : ℕ} {G : SimpleGraph (Fin N)} {l : List ℕ}
    (c : (starForestL l).Copy G) (Ks_sub : Finset (Finset (Fin N))) :
    (Finset.univ.filter (fun i : Fin l.length =>
      ∃ K ∈ Ks_sub, ∃ j : Fin l[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, j.succ⟩ ∈ K)).card ≤
      ∑ K ∈ Ks_sub, K.card / 2 := by
  set J := Finset.univ.filter (fun i : Fin l.length =>
    ∃ K ∈ Ks_sub, ∃ j : Fin l[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, j.succ⟩ ∈ K)
  have hsub : J ⊆ Ks_sub.biUnion (fun K => Finset.univ.filter (fun i : Fin l.length =>
      ∃ j : Fin l[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, j.succ⟩ ∈ K)) := by
    intro i hi; rcases (Finset.mem_filter.mp hi).2 with ⟨K, hK, j, h0, hj⟩
    exact Finset.mem_biUnion.mpr ⟨K, hK, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, h0, hj⟩⟩
  refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le (Finset.sum_le_sum (fun K _ => ?_)))
  set J_K := Finset.univ.filter (fun i : Fin l.length => ∃ j : Fin l[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, j.succ⟩ ∈ K)
  have h2 : 2 * J_K.card ≤ K.card := by
    let g : Fin l.length → Finset (Fin N) := fun i =>
      if hi : i ∈ J_K then {c ⟨i, 0⟩, c ⟨i, (Finset.mem_filter.mp hi).2.choose.succ⟩} else ∅
    have hdisj : (J_K : Set (Fin l.length)).PairwiseDisjoint g := by
      intro i₁ hi₁ i₂ hi₂ hne
      have hi₁' : i₁ ∈ J_K := Finset.mem_coe.mp hi₁
      have hi₂' : i₂ ∈ J_K := Finset.mem_coe.mp hi₂
      change Disjoint (g i₁) (g i₂); rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [g, dif_pos hi₁', dif_pos hi₂', Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;>
        exact hne (Sigma.mk.inj (c.injective h)).1
    have hcard_g : ∀ i ∈ J_K, (g i).card = 2 := fun i hi => by
      simp only [g, dif_pos hi]; rw [Finset.card_pair]; intro heq
      exact Fin.succ_ne_zero _ (eq_of_heq (Sigma.mk.inj (c.injective heq)).2).symm
    have hbiU : J_K.biUnion g ⊆ K := by
      intro x hx; rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
      simp only [g, dif_pos hi, Finset.mem_insert, Finset.mem_singleton] at hxi
      have hsp := (Finset.mem_filter.mp hi).2.choose_spec
      rcases hxi with rfl | rfl; exact hsp.1; exact hsp.2
    have hle := Finset.card_le_card hbiU
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard_g, Finset.sum_const, smul_eq_mul, mul_comm] at hle
    exact hle
  omega
private lemma card_fun_restrict_pred {α : Type*} [DecidableEq α] (K S : Finset α) (hSK : S ⊆ K)
    (P : Fin 10 → Prop) [DecidablePred P] :
    ((Finset.univ : Finset (K → Fin 10)).filter (fun f => ∀ u : K, u.val ∈ S → P (f u))).card =
      ((Finset.univ : Finset (Fin 10)).filter P).card ^ S.card * 10 ^ (K.card - S.card) := by
  let A : K → Finset (Fin 10) := fun u =>
    if u.val ∈ S then Finset.univ.filter P else Finset.univ
  have heq : (Finset.univ : Finset (K → Fin 10)).filter (fun f => ∀ u : K, u.val ∈ S → P (f u)) =
      Fintype.piFinset A := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, A]
    constructor
    · intro h u; split_ifs with hu
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h u hu⟩
      · exact Finset.mem_univ _
    · intro h u hu
      have h1 := h u; rw [if_pos hu] at h1; exact (Finset.mem_filter.mp h1).2
  rw [heq, Fintype.card_piFinset]
  let S' : Finset K := Finset.univ.filter (fun u : K => u.val ∈ S)
  have hS'_card : S'.card = S.card := by
    refine Finset.card_bij (fun u _ => u.val) (fun u hu => (Finset.mem_filter.mp hu).2)
      (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, hSK hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
  have hcompl_card : (Finset.univ \ S').card = K.card - S.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S')
    rw [Finset.card_univ, Fintype.card_coe, hS'_card] at h1; omega
  rw [← Finset.prod_sdiff (Finset.subset_univ S')]
  have hprod1 : ∏ u ∈ S', (A u).card = ((Finset.univ : Finset (Fin 10)).filter P).card ^ S.card := by
    calc ∏ u ∈ S', (A u).card
        = ∏ _u ∈ S', ((Finset.univ : Finset (Fin 10)).filter P).card :=
          Finset.prod_congr rfl (fun u hu => by dsimp only [A]; rw [if_pos (Finset.mem_filter.mp hu).2])
      _ = ((Finset.univ : Finset (Fin 10)).filter P).card ^ S.card := by rw [Finset.prod_const, hS'_card]
  have hprod2 : ∏ u ∈ Finset.univ \ S', (A u).card = 10 ^ (K.card - S.card) := by
    calc ∏ u ∈ Finset.univ \ S', (A u).card
        = ∏ _u ∈ Finset.univ \ S', (10 : ℕ) :=
          Finset.prod_congr rfl (fun u hu => by
            dsimp only [A]
            rw [if_neg (fun h => (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))]
            simp)
      _ = 10 ^ (K.card - S.card) := by rw [Finset.prod_const, hcompl_card]
  rw [hprod1, hprod2, mul_comm]
theorem exists_dom_set_deg5 {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N)) (b : ℕ)
    (hdeg4 : ∀ v ∈ K, 4 ≤ degIn G K v)
    (hdef : ∑ v ∈ K, (5 - min 5 (degIn G K v)) ≤ b) :
    ∃ U ⊆ K, (∀ x ∈ K, x ∈ U ∨ ∃ v ∈ U, G.Adj v x) ∧
      1000000 * U.card ≤ 417649 * K.card + 50421 * b := by
  let U₁ : (K → Fin 10) → Finset (Fin N) := fun f =>
    K.filter (fun v => ∃ hv : v ∈ K, (f ⟨v, hv⟩).val < 3)
  let U₂ : (K → Fin 10) → Finset (Fin N) := fun f =>
    K.filter (fun v => ∃ hv : v ∈ K, 3 ≤ (f ⟨v, hv⟩).val ∧
      ∀ u, ∀ hu : u ∈ K, G.Adj v u → 3 ≤ (f ⟨u, hu⟩).val)
  let U : (K → Fin 10) → Finset (Fin N) := fun f => U₁ f ∪ U₂ f
  have hdom : ∀ f, U f ⊆ K ∧ ∀ x ∈ K, x ∈ U f ∨ ∃ v ∈ U f, G.Adj v x := fun f => by
    refine ⟨Finset.union_subset (Finset.filter_subset ..) (Finset.filter_subset ..), fun x hx => ?_⟩
    by_cases hx3 : (f ⟨x, hx⟩).val < 3
    · exact Or.inl (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hx, hx3⟩))
    · by_cases hnb : ∃ v, ∃ hv : v ∈ K, G.Adj x v ∧ (f ⟨v, hv⟩).val < 3
      · rcases hnb with ⟨v, hv, hadj, hv3⟩
        exact Or.inr ⟨v, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, hv, hv3⟩), hadj.symm⟩
      · push Not at hnb
        exact Or.inl (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hx, by omega,
          fun u hu hadj => hnb u hu hadj⟩))
  have hsum_U1 : ∀ v ∈ K,
      ((Finset.univ : Finset (K → Fin 10)).filter (fun f => v ∈ U₁ f)).card = 3 * 10 ^ (K.card - 1) := by
    intro v hv
    have heq : (Finset.univ : Finset (K → Fin 10)).filter (fun f => v ∈ U₁ f) =
        (Finset.univ : Finset (K → Fin 10)).filter (fun f => ∀ u : K, u.val ∈ ({v} : Finset (Fin N)) → (f u).val < 3) := by
      ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, U₁, Finset.mem_singleton]
      exact ⟨fun ⟨_, _, h3⟩ u hu => by have : u = ⟨v, hv⟩ := Subtype.ext hu; rw [this]; exact h3,
        fun h => ⟨hv, hv, h ⟨v, hv⟩ rfl⟩⟩
    rw [heq, card_fun_restrict_pred K {v} (Finset.singleton_subset_iff.mpr hv) (fun x : Fin 10 => x.val < 3)]
    have hc3 : ((Finset.univ : Finset (Fin 10)).filter (fun x : Fin 10 => x.val < 3)).card = 3 := by decide
    rw [hc3, Finset.card_singleton, pow_one]
  have hsum_U2 : ∀ v ∈ K,
      ((Finset.univ : Finset (K → Fin 10)).filter (fun f => v ∈ U₂ f)).card =
        7 ^ (degIn G K v + 1) * 10 ^ (K.card - (degIn G K v + 1)) := by
    intro v hv
    let Nv : Finset (Fin N) := insert v (K.filter (fun u => G.Adj v u))
    have hNv_sub : Nv ⊆ K := Finset.insert_subset hv (Finset.filter_subset ..)
    have hv_not : v ∉ K.filter (fun u => G.Adj v u) := fun h => G.loopless.irrefl v (Finset.mem_filter.mp h).2
    have hNv_card : Nv.card = degIn G K v + 1 := by
      rw [Finset.card_insert_of_notMem hv_not]; rfl
    have heq : (Finset.univ : Finset (K → Fin 10)).filter (fun f => v ∈ U₂ f) =
        (Finset.univ : Finset (K → Fin 10)).filter (fun f => ∀ u : K, u.val ∈ Nv → 3 ≤ (f u).val) := by
      ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, U₂, Nv, Finset.mem_insert]
      constructor
      · rintro ⟨_, _, hv3, hnb⟩ u (hu | hu)
        · have : u = ⟨v, hv⟩ := Subtype.ext hu; rw [this]; exact hv3
        · exact hnb u.val u.prop hu.2
      · intro h
        exact ⟨hv, hv, h ⟨v, hv⟩ (Or.inl rfl), fun u hu hadj => h ⟨u, hu⟩ (Or.inr ⟨hu, hadj⟩)⟩
    rw [heq, card_fun_restrict_pred K Nv hNv_sub (fun x : Fin 10 => 3 ≤ x.val)]
    have hc7 : ((Finset.univ : Finset (Fin 10)).filter (fun x : Fin 10 => 3 ≤ x.val)).card = 7 := by decide
    rw [hc7, hNv_card]
  have hterm : ∀ v ∈ K,
      1000000 * (((Finset.univ : Finset (K → Fin 10)).filter (fun f => v ∈ U₁ f)).card +
        ((Finset.univ : Finset (K → Fin 10)).filter (fun f => v ∈ U₂ f)).card) ≤
        (417649 + 50421 * (5 - min 5 (degIn G K v))) * 10 ^ K.card := by
    intro v hv
    rw [hsum_U1 v hv, hsum_U2 v hv]
    have hK_ge1 : 1 ≤ K.card := Finset.card_pos.mpr ⟨v, hv⟩
    have hd4 : 4 ≤ degIn G K v := hdeg4 v hv
    have hK_ge_d : degIn G K v + 1 ≤ K.card := by
      have hNv_sub : insert v (K.filter (fun u => G.Adj v u)) ⊆ K :=
        Finset.insert_subset hv (Finset.filter_subset ..)
      have hv_not : v ∉ K.filter (fun u => G.Adj v u) := fun h => G.loopless.irrefl v (Finset.mem_filter.mp h).2
      have := Finset.card_le_card hNv_sub
      rw [Finset.card_insert_of_notMem hv_not] at this; exact this
    have hpow1 : 10 * 10 ^ (K.card - 1) = 10 ^ K.card := by
      rw [← pow_succ', Nat.sub_add_cancel hK_ge1]
    have h1 : 1000000 * (3 * 10 ^ (K.card - 1)) = 300000 * 10 ^ K.card := by
      calc 1000000 * (3 * 10 ^ (K.card - 1)) = 300000 * (10 * 10 ^ (K.card - 1)) := by ring
        _ = 300000 * 10 ^ K.card := by rw [hpow1]
    have h2 : 1000000 * (7 ^ (degIn G K v + 1) * 10 ^ (K.card - (degIn G K v + 1))) ≤
        (117649 + 50421 * (5 - min 5 (degIn G K v))) * 10 ^ K.card := by
      by_cases hd5 : 5 ≤ degIn G K v
      · have hmin : min 5 (degIn G K v) = 5 := Nat.min_eq_left hd5
        rw [hmin, Nat.sub_self, mul_zero, add_zero]
        have hpow_d : 7 ^ (degIn G K v + 1) ≤ 7 ^ 6 * 10 ^ (degIn G K v + 1 - 6) := by
          have heq_p : degIn G K v + 1 = 6 + (degIn G K v + 1 - 6) := by omega
          conv_lhs => rw [heq_p, pow_add]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        have hmul10 : 10 ^ (degIn G K v + 1 - 6) * 10 ^ (K.card - (degIn G K v + 1)) = 10 ^ (K.card - 6) := by
          rw [← pow_add]; congr 1; omega
        have hpow6 : 10 ^ 6 * 10 ^ (K.card - 6) = 10 ^ K.card := by
          rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        calc 1000000 * (7 ^ (degIn G K v + 1) * 10 ^ (K.card - (degIn G K v + 1)))
            ≤ 1000000 * (7 ^ 6 * 10 ^ (degIn G K v + 1 - 6) * 10 ^ (K.card - (degIn G K v + 1))) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow_d)
          _ = 117649 * (10 ^ 6 * (10 ^ (degIn G K v + 1 - 6) * 10 ^ (K.card - (degIn G K v + 1)))) := by ring
          _ = 117649 * (10 ^ 6 * 10 ^ (K.card - 6)) := by rw [hmul10]
          _ = 117649 * 10 ^ K.card := by rw [hpow6]
      · have hd_eq : degIn G K v = 4 := by omega
        rw [hd_eq]
        have hpow5 : 10 ^ 5 * 10 ^ (K.card - 5) = 10 ^ K.card := by
          rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        refine le_of_eq ?_
        calc 1000000 * (7 ^ (4 + 1) * 10 ^ (K.card - (4 + 1)))
            = 168070 * (10 ^ 5 * 10 ^ (K.card - 5)) := by ring
          _ = 168070 * 10 ^ K.card := by rw [hpow5]
          _ = (117649 + 50421 * (5 - min 5 4)) * 10 ^ K.card := by norm_num
    rw [mul_add, h1]
    have : (417649 + 50421 * (5 - min 5 (degIn G K v))) * 10 ^ K.card =
      300000 * 10 ^ K.card + (117649 + 50421 * (5 - min 5 (degIn G K v))) * 10 ^ K.card := by ring
    omega
  have hsum_all : ∑ f : K → Fin 10, 1000000 * (U f).card ≤
      (417649 * K.card + 50421 * b) * 10 ^ K.card := by
    have hle1 : ∑ f : K → Fin 10, (U f).card ≤
        (∑ f : K → Fin 10, (U₁ f).card) + ∑ f : K → Fin 10, (U₂ f).card := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun f _ => Finset.card_union_le ..)
    have hswap1 : ∑ f : K → Fin 10, (U₁ f).card =
        ∑ v ∈ K, ((Finset.univ : Finset (K → Fin 10)).filter (fun f => v ∈ U₁ f)).card := by
      have h1 : ∀ f : K → Fin 10, (U₁ f).card = ∑ v ∈ K, if v ∈ U₁ f then 1 else 0 := fun f => by
        rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.filter_subset ..)]
      simp_rw [h1]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun v _ => by rw [Finset.sum_boole]; simp)
    have hswap2 : ∑ f : K → Fin 10, (U₂ f).card =
        ∑ v ∈ K, ((Finset.univ : Finset (K → Fin 10)).filter (fun f => v ∈ U₂ f)).card := by
      have h1 : ∀ f : K → Fin 10, (U₂ f).card = ∑ v ∈ K, if v ∈ U₂ f then 1 else 0 := fun f => by
        rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.filter_subset ..)]
      simp_rw [h1]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun v _ => by rw [Finset.sum_boole]; simp)
    calc ∑ f : K → Fin 10, 1000000 * (U f).card
        = 1000000 * ∑ f : K → Fin 10, (U f).card := (Finset.mul_sum ..).symm
      _ ≤ 1000000 * ((∑ f : K → Fin 10, (U₁ f).card) + ∑ f : K → Fin 10, (U₂ f).card) :=
          Nat.mul_le_mul_left _ hle1
      _ = 1000000 * ∑ v ∈ K, (((Finset.univ : Finset (K → Fin 10)).filter (fun f => v ∈ U₁ f)).card +
            ((Finset.univ : Finset (K → Fin 10)).filter (fun f => v ∈ U₂ f)).card) := by
          rw [hswap1, hswap2, Finset.sum_add_distrib]
      _ = ∑ v ∈ K, 1000000 * (((Finset.univ : Finset (K → Fin 10)).filter (fun f => v ∈ U₁ f)).card +
            ((Finset.univ : Finset (K → Fin 10)).filter (fun f => v ∈ U₂ f)).card) := Finset.mul_sum ..
      _ ≤ ∑ v ∈ K, (417649 + 50421 * (5 - min 5 (degIn G K v))) * 10 ^ K.card := Finset.sum_le_sum hterm
      _ = (∑ v ∈ K, (417649 + 50421 * (5 - min 5 (degIn G K v)))) * 10 ^ K.card := (Finset.sum_mul ..).symm
      _ ≤ (417649 * K.card + 50421 * b) * 10 ^ K.card := by
          refine Nat.mul_le_mul_right _ ?_
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm K.card 417649, ← Finset.mul_sum]
          exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hdef) _
  have hcard_univ : (Finset.univ : Finset (K → Fin 10)).card = 10 ^ K.card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have hne : (Finset.univ : Finset (K → Fin 10)).Nonempty :=
    Finset.card_pos.mp (by rw [hcard_univ]; exact Nat.pow_pos (by omega))
  obtain ⟨f₀, _, hf₀_min⟩ := Finset.exists_min_image (Finset.univ : Finset (K → Fin 10))
    (fun f => 1000000 * (U f).card) hne
  have hmul_le : 10 ^ K.card * (1000000 * (U f₀).card) ≤ (417649 * K.card + 50421 * b) * 10 ^ K.card := by
    calc 10 ^ K.card * (1000000 * (U f₀).card)
        = ∑ _f : K → Fin 10, 1000000 * (U f₀).card := by rw [Finset.sum_const, smul_eq_mul, hcard_univ]
      _ ≤ ∑ f : K → Fin 10, 1000000 * (U f).card := Finset.sum_le_sum (fun f _ => hf₀_min f (Finset.mem_univ _))
      _ ≤ (417649 * K.card + 50421 * b) * 10 ^ K.card := hsum_all
  have hle_final : 1000000 * (U f₀).card ≤ 417649 * K.card + 50421 * b :=
    Nat.le_of_mul_le_mul_right (by rw [mul_comm] at hmul_le; exact hmul_le) (Nat.pow_pos (by omega))
  exact ⟨U f₀, (hdom f₀).1, (hdom f₀).2, hle_final⟩
def pdomPhi5 (t₁ t₂ t₃ t₄ u : ℕ) : ℕ :=
  12 * u + 3 * min u t₄ + 5 * min u t₃ + 10 * min u t₂ + 30 * min u t₁
private lemma pdomPhi5_step {t₁ t₂ t₃ t₄ u c : ℕ}
    (ht12 : t₁ ≤ t₂) (ht23 : t₂ ≤ t₃) (ht34 : t₃ ≤ t₄) (hcu : c ≤ u)
    (hc1 : 1 ≤ c) (hc2 : t₁ < u → 2 ≤ c) (hc3 : t₂ < u → 3 ≤ c)
    (hc4 : t₃ < u → 4 ≤ c) (hc5 : t₄ < u → 5 ≤ c) :
    pdomPhi5 t₁ t₂ t₃ t₄ (u - c) + 60 ≤ pdomPhi5 t₁ t₂ t₃ t₄ u := by
  unfold pdomPhi5
  by_cases h5 : t₄ < u
  · have := hc5 h5; omega
  · by_cases h4 : t₃ < u
    · have := hc4 h4; omega
    · by_cases h3 : t₂ < u
      · have := hc3 h3; omega
      · by_cases h2 : t₁ < u
        · have := hc2 h2; omega
        · omega
private lemma exists_vertex_covering_many_sum {N : ℕ} (G : SimpleGraph (Fin N))
    (K S : Finset (Fin N)) (hSK : S ⊆ K) (hSne : S.Nonempty) :
    ∃ v ∈ K, 1 ≤ (S.filter (fun x => x = v ∨ G.Adj v x)).card ∧
      ∑ x ∈ S, (1 + degIn G K x) ≤ K.card * (S.filter (fun x => x = v ∨ G.Adj v x)).card := by
  have hKne : K.Nonempty := hSne.mono hSK
  let f : Fin N → ℕ := fun v => (S.filter (fun x => x = v ∨ G.Adj v x)).card
  obtain ⟨v, hvK, hv_max⟩ := Finset.exists_max_image K f hKne
  obtain ⟨x₀, hx₀⟩ := hSne
  have hfx0 : 1 ≤ f x₀ := Finset.card_pos.mpr ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, Or.inl rfl⟩⟩
  refine ⟨v, hvK, le_trans hfx0 (hv_max x₀ (hSK hx₀)), ?_⟩
  have hdouble : ∑ u ∈ K, f u = ∑ x ∈ S, (1 + degIn G K x) := by
    have h1 : ∀ u ∈ K, f u = ∑ x ∈ S, if (x = u ∨ G.Adj u x) then 1 else 0 := fun u _ => by
      dsimp only [f]; rw [Finset.sum_boole]; simp
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [Finset.sum_boole, Nat.cast_id]
    have hfilt : K.filter (fun u => x = u ∨ G.Adj u x) = insert x (K.filter (fun u => G.Adj x u)) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨huK, rfl | hadj⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨huK, hadj.symm⟩
      · rintro (rfl | ⟨huK, hadj⟩)
        · exact ⟨hSK hx, Or.inl rfl⟩
        · exact ⟨huK, Or.inr hadj.symm⟩
    rw [hfilt, Finset.card_insert_of_notMem (fun h => G.loopless.irrefl x (Finset.mem_filter.mp h).2)]
    change (degIn G K x) + 1 = 1 + degIn G K x; omega
  calc ∑ x ∈ S, (1 + degIn G K x) = ∑ u ∈ K, f u := hdouble.symm
    _ ≤ ∑ _u ∈ K, f v := Finset.sum_le_sum (fun u hu => hv_max u hu)
    _ = K.card * f v := by rw [Finset.sum_const, smul_eq_mul]
private lemma exists_partial_dom_step5 {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N)) (b : ℕ)
    (hsum_deg : ∀ S ⊆ K, 6 * S.card ≤ b + ∑ x ∈ S, (1 + degIn G K x))
    (Y : ℕ) (hY1 : 1 ≤ Y) (S : Finset (Fin N)) (hSK : S ⊆ K) :
    ∀ k : ℕ, S.card ≤ k →
      ∃ U : Finset (Fin N), U ⊆ K ∧
        (S.filter (fun x => x ∉ U ∧ ∀ v ∈ U, ¬ G.Adj v x)).card < Y ∧
        (S.card < Y ∧ U = ∅ ∨
          60 * U.card + pdomPhi5 ((K.card + b) / 6) ((2 * K.card + b) / 6)
              ((3 * K.card + b) / 6) ((4 * K.card + b) / 6) Y ≤
            pdomPhi5 ((K.card + b) / 6) ((2 * K.card + b) / 6)
              ((3 * K.card + b) / 6) ((4 * K.card + b) / 6) S.card + 60) := by
  intro k
  induction k generalizing S with
  | zero =>
    intro hle
    have hS0 : S.card = 0 := by omega
    refine ⟨∅, Finset.empty_subset _, ?_, Or.inl ⟨by omega, rfl⟩⟩
    exact lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset ..)) (by omega)
  | succ k ih =>
    intro hle
    by_cases hlt : S.card < Y
    · refine ⟨∅, Finset.empty_subset _, ?_, Or.inl ⟨hlt, rfl⟩⟩
      exact lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset ..)) hlt
    · push Not at hlt
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hvK, hC_pos, hcov⟩ := exists_vertex_covering_many_sum G K S hSK hSne
      let C := S.filter (fun x => x = v ∨ G.Adj v x)
      change 1 ≤ C.card at hC_pos
      have hcov_mul : 6 * S.card ≤ b + K.card * C.card := le_trans (hsum_deg S hSK) (Nat.add_le_add_left hcov b)
      let S' := S \ C
      have hC_sub : C ⊆ S := Finset.filter_subset ..
      have hS'_card : S'.card = S.card - C.card := by
        have := Finset.card_sdiff_add_card_eq_card hC_sub; dsimp only [S']; omega
      obtain ⟨U', hU'K, hU'unc, hU'phi⟩ := ih S' (Finset.Subset.trans Finset.sdiff_subset hSK) (by omega)
      refine ⟨insert v U', Finset.insert_subset hvK hU'K, ?_, Or.inr ?_⟩
      · refine lt_of_le_of_lt (Finset.card_le_card (fun x hx => ?_)) hU'unc
        rcases Finset.mem_filter.mp hx with ⟨hxS, hxnot, hno⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxS, fun hc => ?_⟩,
          fun h => hxnot (Finset.mem_insert_of_mem h), fun u hu => hno u (Finset.mem_insert_of_mem hu)⟩
        rcases (Finset.mem_filter.mp hc).2 with rfl | hadj
        · exact hxnot (Finset.mem_insert_self ..)
        · exact hno v (Finset.mem_insert_self ..) hadj
      · have hcard_ins : (insert v U').card ≤ U'.card + 1 := Finset.card_insert_le v U'
        have hstep : pdomPhi5 ((K.card + b) / 6) ((2 * K.card + b) / 6)
              ((3 * K.card + b) / 6) ((4 * K.card + b) / 6) S'.card + 60 ≤
            pdomPhi5 ((K.card + b) / 6) ((2 * K.card + b) / 6)
              ((3 * K.card + b) / 6) ((4 * K.card + b) / 6) S.card := by
          rw [hS'_card]
          exact pdomPhi5_step (by omega) (by omega) (by omega) (Finset.card_le_card hC_sub) hC_pos
            (fun h => by by_contra hc; have h1 : C.card ≤ 1 := (by omega); have h2 : K.card * C.card ≤ K.card := (by nlinarith); omega)
            (fun h => by by_contra hc; have h1 : C.card ≤ 2 := (by omega); have h2 : K.card * C.card ≤ 2 * K.card := (by nlinarith); omega)
            (fun h => by by_contra hc; have h1 : C.card ≤ 3 := (by omega); have h2 : K.card * C.card ≤ 3 * K.card := (by nlinarith); omega)
            (fun h => by by_contra hc; have h1 : C.card ≤ 4 := (by omega); have h2 : K.card * C.card ≤ 4 * K.card := (by nlinarith); omega)
        rcases hU'phi with ⟨_, rfl⟩ | hphi'
        · have hmono : pdomPhi5 ((K.card + b) / 6) ((2 * K.card + b) / 6)
              ((3 * K.card + b) / 6) ((4 * K.card + b) / 6) Y ≤
            pdomPhi5 ((K.card + b) / 6) ((2 * K.card + b) / 6)
              ((3 * K.card + b) / 6) ((4 * K.card + b) / 6) S.card := by
            unfold pdomPhi5; omega
          have hcard1 : (insert v (∅ : Finset (Fin N))).card = 1 := by simp
          rw [hcard1]; omega
        · omega
theorem exists_partial_dom_set_deg5 {N : ℕ} (G : SimpleGraph (Fin N)) (K : Finset (Fin N)) (b : ℕ)
    (hsum_deg : ∀ S ⊆ K, 6 * S.card ≤ b + ∑ x ∈ S, (1 + degIn G K x))
    {Y : ℕ} (hY1 : 1 ≤ Y) (hY_le : 6 * Y ≤ K.card) :
    ∃ U ⊆ K, (K.filter (fun x => x ∉ U ∧ ∀ v ∈ U, ¬ G.Adj v x)).card < Y ∧
      360 * U.card + 360 * Y ≤ 149 * K.card + 48 * b + 360 := by
  obtain ⟨U, hUK, hunc, hphi⟩ := exists_partial_dom_step5 G K b hsum_deg Y hY1 K Subset.rfl K.card le_rfl
  refine ⟨U, hUK, hunc, ?_⟩
  rcases hphi with ⟨hlt, rfl⟩ | hle
  · omega
  · unfold pdomPhi5 at hle
    have hY_t1 : Y ≤ (K.card + b) / 6 := by omega
    have h1 : min Y ((K.card + b) / 6) = Y := Nat.min_eq_left hY_t1
    have h2 : min Y ((2 * K.card + b) / 6) = Y := Nat.min_eq_left (by omega)
    have h3 : min Y ((3 * K.card + b) / 6) = Y := Nat.min_eq_left (by omega)
    have h4 : min Y ((4 * K.card + b) / 6) = Y := Nat.min_eq_left (by omega)
    rw [h1, h2, h3, h4] at hle
    omega
end Erdos561
end Mod115
section Mod116
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma deg_le_one_edgeSet_ncard_le_matchingNum {N : ℕ} {H₀ H : SimpleGraph (Fin N)}
    (hle : H₀ ≤ H) (hdeg1 : ∀ v : Fin N, H₀.degree v ≤ 1) :
    H₀.edgeSet.ncard ≤ matchingNum H := by
  have hm : HasMatchingOfSize H H₀.edgeSet.ncard :=
    ⟨H₀, hle, by intro _ v; convert hdeg1 v, rfl⟩
  exact le_matchingNum_of_hasMatchingOfSize hm
theorem peel_deg_gt_1_layers_z2 {N D : ℕ} (hD2 : 2 ≤ D) (H : SimpleGraph (Fin N))
    (hH_deg : ∀ v : Fin N, H.degree v ≤ D - 1) :
    ∃ (Z : Finset (Fin N)) (z : ℕ → ℕ),
      (∀ v : Fin N, (deleteVertsEdges H Z).degree v ≤ 1) ∧
      (∀ u ∈ Z, 2 ≤ H.degree u) ∧
      z 2 = Z.card ∧
      (deleteVertsEdges H Z).edgeSet.ncard ≤ matchingNum H ∧
      (deleteVertsEdges H Z).edgeSet.ncard + Z.card + (∑ h ∈ Finset.Icc 2 D, z h) = H.edgeSet.ncard ∧
      (∀ h ∈ Finset.Icc 2 D, ∀ α β : ℕ, α + β = h - 1 →
        (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) → tauAB H α β ≤ z h) ∧
      (∀ (b : List ℕ) (G : SimpleGraph (Fin N)) (cB : (starForestL b).Copy G)
        (J : Finset (Fin b.length)),
        (∀ i ∈ J, ∀ l : Fin b[i], H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩)) →
        (∀ i ∈ J, ∃ l : Fin (b[i] + 1), cB ⟨i, l⟩ ∈ Z) →
        ∀ h ∈ Finset.Icc 2 D, (J.filter (fun i => h ≤ b[i])).card ≤ z h) := by
  suffices hmain : ∀ e : ℕ, ∀ (G : SimpleGraph (Fin N)), G.edgeSet.ncard = e →
      (∀ v : Fin N, G.degree v ≤ D - 1) →
      ∃ (Z : Finset (Fin N)) (z : ℕ → ℕ),
        (∀ v : Fin N, (deleteVertsEdges G Z).degree v ≤ 1) ∧
        (∀ u ∈ Z, 2 ≤ G.degree u) ∧
        z 2 = Z.card ∧
        (deleteVertsEdges G Z).edgeSet.ncard + Z.card + (∑ h ∈ Finset.Icc 2 D, z h) = G.edgeSet.ncard ∧
        (∀ h ∈ Finset.Icc 2 D, ∀ α β : ℕ, α + β = h - 1 →
          (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) → tauAB G α β ≤ z h) ∧
        (∀ (b : List ℕ) (G' : SimpleGraph (Fin N)) (cB : (starForestL b).Copy G')
          (J : Finset (Fin b.length)),
          (∀ i ∈ J, ∀ l : Fin b[i], G.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩)) →
          (∀ i ∈ J, ∃ l : Fin (b[i] + 1), cB ⟨i, l⟩ ∈ Z) →
          ∀ h ∈ Finset.Icc 2 D, (J.filter (fun i => h ≤ b[i])).card ≤ z h) by
    obtain ⟨Z, z, h1, h2, h3, h4, h5, h6⟩ := hmain H.edgeSet.ncard H rfl hH_deg
    have hleH : deleteVertsEdges H Z ≤ H := fun _ _ h => h.1
    exact ⟨Z, z, h1, h2, h3, deg_le_one_edgeSet_ncard_le_matchingNum hleH h1, h4, h5, h6⟩
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
    intro G he hdegG
    by_cases hle1 : ∀ v : Fin N, G.degree v ≤ 1
    · refine ⟨∅, fun _ => 0, ?_, by simp, rfl, ?_, ?_, ?_⟩
      · intro v; convert hle1 v; ext x y; simp [deleteVertsEdges]
      · have hEq : deleteVertsEdges G ∅ = G := by ext x y; simp [deleteVertsEdges]
        rw [hEq]; simp
      · intro h hh α β hsum hzo
        have hh2 := (Finset.mem_Icc.mp hh).1
        rw [tauAB_eq_zero_of_hasABColoring (hasABColoring_zeroOffset (fun v => by have := hle1 v; omega) hzo)]
      · intro b G' cB J _ hZ h _
        have hJ0 : J = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun i hi => by
          obtain ⟨_, hl⟩ := hZ i hi; exact Finset.notMem_empty _ hl)
        simp [hJ0]
    · push Not at hle1
      obtain ⟨v₀, hv₀⟩ := hle1
      obtain ⟨v, _, hv_max⟩ :=
        Finset.exists_max_image (Finset.univ : Finset (Fin N)) (fun u => G.degree u) ⟨v₀, Finset.mem_univ v₀⟩
      have hdv_ge : 2 ≤ G.degree v := lt_of_lt_of_le hv₀ (hv_max v₀ (Finset.mem_univ v₀))
      have hdv_le : G.degree v ≤ D - 1 := hdegG v
      set G₁ := deleteVertexEdges G v
      have he_eq : G.edgeSet.ncard = G.degree v + G₁.edgeSet.ncard :=
        edgeSet_ncard_eq_degree_add_deleteVertexEdges G v
      have hdeg_le : ∀ u : Fin N, G₁.degree u ≤ G.degree u := fun u => by
        rw [← G₁.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
        exact Finset.card_le_card (fun y hy => (mem_neighborFinset ..).mpr
          ((mem_neighborFinset ..).mp hy).1)
      have hG₁_deg : ∀ u : Fin N, G₁.degree u ≤ D - 1 := fun u => le_trans (hdeg_le u) (hdegG u)
      obtain ⟨Z₁, z₁, hZ₁_deg, hZ₁_ge2, hZ₁_z2, hZ₁_e, hZ₁_tau, hZ₁_hit⟩ :=
        ih G₁.edgeSet.ncard (by omega) G₁ rfl hG₁_deg
      have hv_deg0 : G₁.degree v = 0 := by
        rw [← G₁.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro y hy; exact ((mem_neighborFinset ..).mp hy).2.1 rfl
      have hv_notZ₁ : v ∉ Z₁ := fun hm => by have := hZ₁_ge2 v hm; omega
      set Z := insert v Z₁
      have hdel_eq : deleteVertsEdges G Z = deleteVertsEdges G₁ Z₁ := by
        ext x y; simp only [deleteVertsEdges, Z, G₁, deleteVertexEdges, Finset.mem_insert, not_or]
        tauto
      set z : ℕ → ℕ := fun h => (if h ≤ G.degree v then 1 else 0) + z₁ h
      refine ⟨Z, z, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hdel_eq]; exact hZ₁_deg
      · intro u hu; rcases Finset.mem_insert.mp hu with rfl | hu1
        · exact hdv_ge
        · exact le_trans (hZ₁_ge2 u hu1) (hdeg_le u)
      · dsimp only [z]; rw [if_pos hdv_ge, Finset.card_insert_of_notMem hv_notZ₁, hZ₁_z2]; omega
      · rw [hdel_eq, Finset.card_insert_of_notMem hv_notZ₁]
        have hsum_z : ∑ h ∈ Finset.Icc 2 D, z h = (G.degree v - 1) + ∑ h ∈ Finset.Icc 2 D, z₁ h := by
          dsimp only [z]; rw [Finset.sum_add_distrib]
          congr 1; rw [Finset.sum_boole, Nat.cast_id]
          have hfeq : (Finset.Icc 2 D).filter (fun h => h ≤ G.degree v) = Finset.Icc 2 (G.degree v) := by
            ext x; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
          rw [hfeq, Nat.card_Icc]; omega
        omega
      · intro h hh α β hsum hzo
        dsimp only [z]
        by_cases hle : h ≤ G.degree v
        · simp only [hle, ↓reduceIte]
          have hstep := tauAB_le_deleteVertexEdges_succ G v α β
          have hih_t := hZ₁_tau h hh α β hsum hzo
          change tauAB G α β ≤ tauAB G₁ α β + 1 at hstep; omega
        · simp only [hle, ↓reduceIte, zero_add]
          have h0 : tauAB G α β = 0 := tauAB_eq_zero_of_hasABColoring
            (hasABColoring_zeroOffset (fun u => by have := hv_max u (Finset.mem_univ u); omega) hzo)
          omega
      · intro b G' cB J hJ_adj hJ_hit h hh
        dsimp only [z]
        let J_v := J.filter (fun i => ∃ l : Fin (b[i] + 1), cB ⟨i, l⟩ = v)
        let J' := J \ J_v
        have hJv_card : J_v.card ≤ 1 := by
          rw [Finset.card_le_one]
          intro i₁ hi₁ i₂ hi₂
          obtain ⟨l₁, hl₁⟩ := (Finset.mem_filter.mp hi₁).2
          obtain ⟨l₂, hl₂⟩ := (Finset.mem_filter.mp hi₂).2
          exact congrArg Sigma.fst (cB.injective (hl₁.trans hl₂.symm))
        have hJv_filt : (J_v.filter (fun i => h ≤ b[i])).card ≤ if h ≤ G.degree v then 1 else 0 := by
          by_cases hle : h ≤ G.degree v
          · simp only [hle, ↓reduceIte]; exact le_trans (Finset.card_le_card (Finset.filter_subset ..)) hJv_card
          · simp only [hle, ↓reduceIte, Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro i hi
            have hiJ := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
            have hbi : h ≤ b[i] := (Finset.mem_filter.mp hi).2
            have hdeg_ci : b[i] ≤ G.degree (cB ⟨i, 0⟩) := by
              rw [← G.card_neighborFinset_eq_degree]
              have hinj : Function.Injective (fun l : Fin b[i] => cB ⟨i, l.succ⟩) :=
                fun _ _ heq => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2)
              calc b[i] = ((Finset.univ : Finset (Fin b[i])).image (fun l => cB ⟨i, l.succ⟩)).card := by
                      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
                _ ≤ (G.neighborFinset (cB ⟨i, 0⟩)).card := Finset.card_le_card (fun w hw => by
                      rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
                      exact (mem_neighborFinset ..).mpr (hJ_adj i hiJ l))
            have hmax_c := hv_max (cB ⟨i, 0⟩) (Finset.mem_univ _)
            omega
        have hJ'_adj : ∀ i ∈ J', ∀ l : Fin b[i], G₁.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := by
          intro i hi l
          have hiJ := (Finset.mem_sdiff.mp hi).1
          have hnotv : ¬ ∃ l' : Fin (b[i] + 1), cB ⟨i, l'⟩ = v := fun hex =>
            (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hiJ, hex⟩)
          exact ⟨hJ_adj i hiJ l, fun h0 => hnotv ⟨0, h0⟩, fun hl => hnotv ⟨l.succ, hl⟩⟩
        have hJ'_hit : ∀ i ∈ J', ∃ l : Fin (b[i] + 1), cB ⟨i, l⟩ ∈ Z₁ := by
          intro i hi
          have hiJ := (Finset.mem_sdiff.mp hi).1
          have hnotv : ¬ ∃ l' : Fin (b[i] + 1), cB ⟨i, l'⟩ = v := fun hex =>
            (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hiJ, hex⟩)
          obtain ⟨l, hl⟩ := hJ_hit i hiJ
          rcases Finset.mem_insert.mp hl with hlv | hl1
          · exact absurd ⟨l, hlv⟩ hnotv
          · exact ⟨l, hl1⟩
        have hJ'_filt := hZ₁_hit b G' cB J' hJ'_adj hJ'_hit h hh
        have hpart : J.filter (fun i => h ≤ b[i]) =
            J_v.filter (fun i => h ≤ b[i]) ∪ J'.filter (fun i => h ≤ b[i]) := by
          ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, J_v, J']
          tauto
        rw [hpart]
        exact le_trans (Finset.card_union_le ..) (Nat.add_le_add hJv_filt hJ'_filt)
theorem peel_deg_gt_1_layers {N D : ℕ} (hD2 : 2 ≤ D) (H : SimpleGraph (Fin N))
    (hH_deg : ∀ v : Fin N, H.degree v ≤ D - 1) :
    ∃ (Z : Finset (Fin N)) (z : ℕ → ℕ),
      (∀ v : Fin N, (deleteVertsEdges H Z).degree v ≤ 1) ∧
      (∀ u ∈ Z, 2 ≤ H.degree u) ∧
      (deleteVertsEdges H Z).edgeSet.ncard + Z.card + (∑ h ∈ Finset.Icc 2 D, z h) = H.edgeSet.ncard ∧
      (∀ h ∈ Finset.Icc 2 D, ∀ α β : ℕ, α + β = h - 1 →
        (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) → tauAB H α β ≤ z h) ∧
      (∀ (b : List ℕ) (G : SimpleGraph (Fin N)) (cB : (starForestL b).Copy G)
        (J : Finset (Fin b.length)),
        (∀ i ∈ J, ∀ l : Fin b[i], H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩)) →
        (∀ i ∈ J, ∃ l : Fin (b[i] + 1), cB ⟨i, l⟩ ∈ Z) →
        ∀ h ∈ Finset.Icc 2 D, (J.filter (fun i => h ≤ b[i])).card ≤ z h) := by
  obtain ⟨Z, z, degree, selected, _, _, edges, tau, stars⟩ := peel_deg_gt_1_layers_z2 hD2 H hH_deg
  exact ⟨Z, z, degree, selected, edges, tau, stars⟩
def redGraph_fbm {N : ℕ} (G : SimpleGraph (Fin N)) (Ks₁ : Finset (Finset (Fin N)))
    (H : SimpleGraph (Fin N)) (Z_R : Finset (Fin N)) (S_e : Finset (Sym2 (Fin N))) :
    SimpleGraph (Fin N) where
  Adj u v := (G.Adj u v ∧ ∃ K ∈ Ks₁, u ∈ K ∧ v ∈ K) ∨
    (H.Adj u v ∧ (u ∈ Z_R ∨ v ∈ Z_R)) ∨ (H.Adj u v ∧ s(u, v) ∈ S_e)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, K, hK, hu, hv⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, K, hK, hv, hu⟩
    · exact Or.inr (Or.inl ⟨h1.symm, h2.symm⟩)
    · exact Or.inr (Or.inr ⟨h1.symm, by rwa [Sym2.eq_swap]⟩)⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact G.loopless.irrefl x h1
    · exact H.loopless.irrefl x h1
    · exact H.loopless.irrefl x h1⟩
lemma edgeFinset_card_eq_ncard_fbm {N : ℕ} (G : SimpleGraph (Fin N)) :
    G.edgeFinset.card = G.edgeSet.ncard := by
  rw [Set.ncard_eq_toFinset_card' G.edgeSet]; congr 1
lemma countGe_drop_le_filter_card {b : List ℕ} (k h : ℕ) (J : Finset (Fin b.length))
    (hJ : b.length - k ≤ J.card) (hb_anti : b.Pairwise (· ≥ ·)) :
    countGe (b.drop k) h ≤ (J.filter (fun i => h ≤ b[i])).card := by
  rw [ns_countGe_drop_antitone hb_anti k h, countGe_eq_card_fin]
  have h1 : (Finset.univ.filter (fun i : Fin b.length => h ≤ b[i])).card ≤
      (J.filter (fun i => h ≤ b[i])).card + (Finset.univ \ J).card := by
    have hsub : Finset.univ.filter (fun i : Fin b.length => h ≤ b[i]) ⊆
        J.filter (fun i => h ≤ b[i]) ∪ (Finset.univ \ J) := by
      intro i hi
      by_cases hiJ : i ∈ J
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiJ, (Finset.mem_filter.mp hi).2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiJ⟩)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le ..)
  have h2 : (Finset.univ \ J).card + J.card = b.length := by
    simpa [Fintype.card_fin] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J)
  omega
lemma sum_filter_le_sum_sub_one {b : List ℕ} (hb : IsValidSeq b) (D : ℕ)
    (J : Finset (Fin b.length)) (T : Finset ℕ) (hT : T ⊆ Finset.Icc 2 D) :
    ∑ h ∈ T, (J.filter (fun i => h ≤ b[i])).card ≤ ∑ i ∈ J, (b[i] - 1) := by
  have h1 : ∑ h ∈ T, (J.filter (fun i => h ≤ b[i])).card =
      ∑ i ∈ J, (T.filter (fun h => h ≤ b[i])).card := by
    calc ∑ h ∈ T, (J.filter (fun i => h ≤ b[i])).card
        = ∑ h ∈ T, ∑ i ∈ J, if h ≤ b[i] then 1 else 0 :=
          Finset.sum_congr rfl (fun _ _ => by rw [Finset.sum_boole, Nat.cast_id])
      _ = ∑ i ∈ J, ∑ h ∈ T, if h ≤ b[i] then 1 else 0 := Finset.sum_comm
      _ = ∑ i ∈ J, (T.filter (fun h => h ≤ b[i])).card :=
          Finset.sum_congr rfl (fun _ _ => by rw [Finset.sum_boole, Nat.cast_id])
  rw [h1]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have hsub : T.filter (fun h => h ≤ b[i]) ⊆ Finset.Icc 2 b[i] := fun h hh => by
    have ⟨hhT, hle⟩ := Finset.mem_filter.mp hh
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hT hhT)).1, hle⟩
  have hpos : 1 ≤ b[i] := hb.2.1 _ (List.getElem_mem _)
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hc; omega
lemma fitBdry_red_gives_blue {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (Z_R : Finset (Fin ctx.N)) (S_e : Finset (Sym2 (Fin ctx.N)))
    (hcard : Z_R.card + S_e.card ≤ w.a'.length - 1) :
    Nonempty ((starForestL w.b).Copy (ctx.G \ redGraph_fbm ctx.G w.Ks₁ ctx.H Z_R S_e)) := by
  set R := redGraph_fbm ctx.G w.Ks₁ ctx.H Z_R S_e
  have hR_le : R ≤ ctx.G := fun u v h => by
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h1
    · exact (delIntEdgesList_le ctx.G ctx.Ks) ((deleteVertsEdges_le _ _) h1)
    · exact (delIntEdgesList_le ctx.G ctx.Ks) ((deleteVertsEdges_le _ _) h1)
  rcases w.hArr R hR_le with ⟨⟨cA⟩⟩ | ⟨⟨cB⟩⟩
  · exfalso
    let pickV : Sym2 (Fin ctx.N) → Fin ctx.N := fun e => e.out.1
    have hpick_mem : ∀ e : Sym2 (Fin ctx.N), pickV e ∈ e := fun e => by
      have h1 : s(e.out.1, e.out.2) = e := Quot.out_eq e
      have h2 : e.out.1 ∈ s(e.out.1, e.out.2) := Sym2.mem_mk_left ..
      rwa [h1] at h2
    let U_R := Z_R ∪ S_e.image pickV
    have hUR_le : U_R.card ≤ w.a'.length - 1 :=
      le_trans (Finset.card_union_le ..) (by have := Finset.card_image_le (s := S_e) (f := pickV); omega)
    have hJ₁ : (Finset.univ.filter (fun i : Fin w.a.length =>
        ∃ K ∈ w.Ks₁, ∃ l : Fin w.a[i], cA ⟨i, 0⟩ ∈ K ∧ cA ⟨i, l.succ⟩ ∈ K)).card ≤ w.W₁ := by
      let subR : SimpleGraph (Fin ctx.N) := {
        Adj := fun u v => ctx.G.Adj u v ∧ ∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K
        symm := ⟨fun _ _ ⟨h1, K, hK, hu, hv⟩ => ⟨h1.symm, K, hK, hv, hu⟩⟩
        loopless := ⟨fun x h => ctx.G.loopless.irrefl x h.1⟩
      }
      have hle := star_absorb_le_half_sum (R_K := subR) cA (fun _ _ h => h.2)
      refine le_trans (Finset.card_le_card (fun i hi => ?_)) hle
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rcases hi with ⟨K, hK, l, h0, hl⟩
      have hadj : ctx.G.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩) :=
        hR_le (cA.toHom.map_rel (starForest_adj_center_leaf (s := w.a.length) (n := fun r => w.a[r]) i l))
      exact ⟨l, hadj, K, hK, h0, hl⟩
    have hJ₂ : (Finset.univ.filter (fun i : Fin w.a.length =>
        ∃ l : Fin (w.a[i] + 1), cA ⟨i, l⟩ ∈ U_R)).card ≤ U_R.card :=
      stars_touching_le_card cA U_R
    have hcov : (Finset.univ : Finset (Fin w.a.length)) ⊆
        Finset.univ.filter (fun i : Fin w.a.length =>
          ∃ K ∈ w.Ks₁, ∃ l : Fin w.a[i], cA ⟨i, 0⟩ ∈ K ∧ cA ⟨i, l.succ⟩ ∈ K) ∪
        Finset.univ.filter (fun i : Fin w.a.length =>
          ∃ l : Fin (w.a[i] + 1), cA ⟨i, l⟩ ∈ U_R) := by
      intro i _
      have hpos : 0 < w.a[i] := w.ha.2.1 _ (List.getElem_mem _)
      let l₀ : Fin w.a[i] := ⟨0, hpos⟩
      have hRadj : R.Adj (cA ⟨i, 0⟩) (cA ⟨i, l₀.succ⟩) :=
        cA.toHom.map_rel (starForest_adj_center_leaf (s := w.a.length) (n := fun r => w.a[r]) i l₀)
      rcases hRadj with ⟨_, K, hK, h0, hl⟩ | ⟨_, hZ⟩ | ⟨_, hSe⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, l₀, h0, hl⟩)
      · rcases hZ with h0 | hl
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, Finset.mem_union_left _ h0⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l₀.succ, Finset.mem_union_left _ hl⟩)
      · have hmem_pick := hpick_mem s(cA ⟨i, 0⟩, cA ⟨i, l₀.succ⟩)
        have hmemU : pickV s(cA ⟨i, 0⟩, cA ⟨i, l₀.succ⟩) ∈ U_R :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hSe, rfl⟩)
        rcases Sym2.mem_iff.mp hmem_pick with h0 | hl
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h0 ▸ hmemU⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l₀.succ, hl ▸ hmemU⟩)
    have hcard_a : w.a.length ≤ w.W₁ + U_R.card := by
      calc w.a.length = (Finset.univ : Finset (Fin w.a.length)).card := by simp
        _ ≤ _ := Finset.card_le_card hcov
        _ ≤ _ := Finset.card_union_le ..
        _ ≤ w.W₁ + U_R.card := Nat.add_le_add hJ₁ hJ₂
    have hslen : w.a'.length = w.a.length - w.W₁ := List.length_drop ..
    have hspos : 1 ≤ w.a'.length := isValidSeq_length_pos w.ha'
    omega
  · exact ⟨cB⟩
lemma fitBdry_notfit_implies_s_le_ZH₀ {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hb_notfit : w.K_star.card < 2 * w.b'.length + excessSum w.b')
    (Z : Finset (Fin ctx.N)) :
    w.a'.length - 1 ≤ Z.card + (deleteVertsEdges ctx.H Z).edgeSet.ncard := by
  set H₀ := deleteVertsEdges ctx.H Z
  set Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
  by_contra hlt; push Not at hlt
  rw [← edgeFinset_card_eq_ncard_fbm H₀] at hlt
  obtain ⟨cB⟩ := fitBdry_red_gives_blue w Z H₀.edgeFinset (by omega)
  set R := redGraph_fbm ctx.G w.Ks₁ ctx.H Z H₀.edgeFinset
  let J_X := Finset.univ.filter (fun i : Fin w.b.length => ∃ l : Fin (w.b[i] + 1), cB ⟨i, l⟩ ∈ ctx.X)
  let J_K2 := Finset.univ.filter (fun i : Fin w.b.length =>
    ∃ K ∈ Ks₂, ∃ l : Fin w.b[i], cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, l.succ⟩ ∈ K)
  let J_rem := Finset.univ \ (J_X ∪ J_K2)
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
  have hJrem_inK : ∀ i ∈ J_rem, ∀ l : Fin (w.b[i] + 1), cB ⟨i, l⟩ ∈ w.K_star := by
    intro i hi l
    have hnotu := (Finset.mem_sdiff.mp hi).2
    have hnotX : ∀ l' : Fin (w.b[i] + 1), cB ⟨i, l'⟩ ∉ ctx.X := fun l' hm =>
      hnotu (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l', hm⟩))
    have hnotK2 : ∀ K ∈ Ks₂, ∀ l' : Fin w.b[i], ¬ (cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, l'.succ⟩ ∈ K) :=
      fun K hK l' h => hnotu (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, l', h⟩))
    have hpos : 0 < w.b[i] := w.hb.2.1 _ (List.getElem_mem _)
    have hedge_inK : ∀ l' : Fin w.b[i], cB ⟨i, 0⟩ ∈ w.K_star ∧ cB ⟨i, l'.succ⟩ ∈ w.K_star := by
      intro l'
      have hadj := cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l')
      have hG : ctx.G.Adj (cB ⟨i, 0⟩) (cB ⟨i, l'.succ⟩) := hadj.1
      have hnotR : ¬ R.Adj (cB ⟨i, 0⟩) (cB ⟨i, l'.succ⟩) := hadj.2
      by_contra hnot
      have hHadj : ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l'.succ⟩) := by
        refine ⟨(delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr ⟨hG, fun K hKm hK2 => ?_⟩,
          hnotX 0, hnotX l'.succ⟩
        by_cases hKe : K = w.K_star
        · exact hnot (hKe ▸ hK2)
        · by_cases hK1 : K ∈ w.Ks₁
          · exact hnotR (Or.inl ⟨hG, K, hK1, hK2.1, hK2.2⟩)
          · exact hnotK2 K (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hKm⟩, hK1⟩) l' hK2
      by_cases hZ : cB ⟨i, 0⟩ ∈ Z ∨ cB ⟨i, l'.succ⟩ ∈ Z
      · exact hnotR (Or.inr (Or.inl ⟨hHadj, hZ⟩))
      · push Not at hZ
        exact hnotR (Or.inr (Or.inr ⟨hHadj, mem_edgeFinset.mpr ⟨hHadj, hZ.1, hZ.2⟩⟩))
    cases l using Fin.cases with
    | zero => exact (hedge_inK ⟨0, hpos⟩).1
    | succ l' => exact (hedge_inK l').2
  have hpack : ∑ i ∈ J_rem, (w.b[i] + 1) ≤ w.K_star.card := by
    let Vstar : Fin w.b.length → Finset (Fin ctx.N) := fun i =>
      (Finset.univ : Finset (Fin (w.b[i] + 1))).image (fun l => cB ⟨i, l⟩)
    have hdisj : (J_rem : Set (Fin w.b.length)).PairwiseDisjoint Vstar := by
      intro i₁ _ i₂ _ hne; change Disjoint (Vstar i₁) (Vstar i₂)
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨l₁, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨l₂, _, heq⟩
      exact hne (congrArg Sigma.fst (cB.injective heq.symm))
    have hsub : J_rem.biUnion Vstar ⊆ w.K_star := fun x hx => by
      rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
      rcases Finset.mem_image.mp hxi with ⟨l, _, rfl⟩; exact hJrem_inK i hi l
    have hcard_i : ∀ i ∈ J_rem, (Vstar i).card = w.b[i] + 1 := fun i _ => by
      have hinj : Function.Injective (fun l : Fin (w.b[i] + 1) => cB ⟨i, l⟩) :=
        fun _ _ heq => eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    calc ∑ i ∈ J_rem, (w.b[i] + 1)
        = ∑ i ∈ J_rem, (Vstar i).card := (Finset.sum_congr rfl hcard_i).symm
      _ = (J_rem.biUnion Vstar).card := (Finset.card_biUnion hdisj).symm
      _ ≤ w.K_star.card := Finset.card_le_card hsub
  have hexc_le : excessSum w.b' ≤ ∑ i ∈ J_rem, (w.b[i] - 1) := by
    rw [← excessAbove_one_eq_excessSum]
    exact excessAbove_drop_le_sum w.hb.2.2 (w.W₂ + ctx.X.card) 1 J_rem hJrem_ge
  have hsum_eq : ∑ i ∈ J_rem, (w.b[i] + 1) = 2 * J_rem.card + ∑ i ∈ J_rem, (w.b[i] - 1) := by
    have : ∀ i ∈ J_rem, w.b[i] + 1 = 2 + (w.b[i] - 1) := fun i _ => by
      have hpos : 1 ≤ w.b[i] := w.hb.2.1 _ (List.getElem_mem _)
      omega
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
  omega
end Erdos561
end Mod116
