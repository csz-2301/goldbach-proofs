import Mathlib.Order.Lattice.Nat
import Conjectures.Erdos.P561.M08
import Conjectures.Erdos.P561.M13
import Conjectures.Erdos.P561.M14
/- Adapted from github.com/rleshner/erdos-561 (1abd4cd12c3782d22916dbf41f4dfaf26c8f4cbc), MIT License, Copyright (c) 2026 Robert Leshner. -/
section Mod75
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private lemma capped_greedy_peel_supported {N : ℕ} (H : SimpleGraph (Fin N)) {h_min d_hi : ℕ}
    (h1 : 2 ≤ h_min) (hle : h_min ≤ d_hi + 1)
    (hHdeg : ∀ v : Fin N, H.degree v ≤ d_hi) (M : ℕ) :
    ∃ Us : ℕ → Finset (Fin N),
      Us (d_hi + 1) = ∅ ∧
      (Us h_min).card ≤ M ∧
      (∀ v ∈ Us h_min, 1 ≤ H.degree v) ∧
      (∀ h ∈ Finset.Icc h_min d_hi, Us (h + 1) ⊆ Us h) ∧
      (∀ h ∈ Finset.Icc h_min (d_hi + 1),
        (Us h).card = M ∨ ∀ v : Fin N, (deleteVertsEdges H (Us h)).degree v ≤ h - 1) ∧
      (∀ h₀ ∈ Finset.Icc h_min (d_hi + 1),
        (h₀ - 1) * (Us h₀).card + (∑ v ∈ Finset.Icc h₀ d_hi, (Us v).card) +
          (deleteVertsEdges H (Us h₀)).edgeSet.ncard ≤ H.edgeSet.ncard) := by
  suffices ∀ k : ℕ, ∀ hm : ℕ, 2 ≤ hm → hm + k = d_hi + 1 →
      ∃ Us : ℕ → Finset (Fin N),
        Us (d_hi + 1) = ∅ ∧
        (Us hm).card ≤ M ∧
        (∀ v ∈ Us hm, 1 ≤ H.degree v) ∧
        (∀ h ∈ Finset.Icc hm d_hi, Us (h + 1) ⊆ Us h) ∧
        (∀ h ∈ Finset.Icc hm (d_hi + 1),
          (Us h).card = M ∨ ∀ v : Fin N, (deleteVertsEdges H (Us h)).degree v ≤ h - 1) ∧
        (∀ h₀ ∈ Finset.Icc hm (d_hi + 1), (h₀ - 1) * (Us h₀).card +
          (∑ v ∈ Finset.Icc h₀ d_hi, (Us v).card) + (deleteVertsEdges H (Us h₀)).edgeSet.ncard ≤ H.edgeSet.ncard) by
    exact this (d_hi + 1 - h_min) h_min h1 (by omega)
  intro k
  induction k with
  | zero =>
    intro hm _ heq
    have hhm : hm = d_hi + 1 := by omega
    subst hhm
    refine ⟨fun _ => ∅, rfl, Nat.zero_le _, fun _ h => by simp at h, fun _ _ => Finset.Subset.rfl, fun h hh => Or.inr (fun v => ?_), ?_⟩
    · have hh_eq : h = d_hi + 1 := by have := Finset.mem_Icc.mp hh; omega
      subst hh_eq; rw [deleteVertsEdges_empty]; have := hHdeg v; omega
    · intro h₀ hh₀
      have hh₀_eq : h₀ = d_hi + 1 := by have := Finset.mem_Icc.mp hh₀; omega
      subst hh₀_eq
      rw [Finset.Icc_eq_empty (by omega : ¬ d_hi + 1 ≤ d_hi)]; simp [deleteVertsEdges_empty]
  | succ k ih =>
    intro hm h1 heq
    obtain ⟨Us', hUtop, hUleM, hUpos, hUmono, hUdeg, hUe⟩ := ih (hm + 1) (by omega) (by omega)
    set H_cur := deleteVertsEdges H (Us' (hm + 1))
    obtain ⟨U_step, hstep_le, hstep_pos, hstep_e, hstep_end⟩ :=
      greedy_peel_deg_ge H_cur (d_min := hm) (by omega) (M - (Us' (hm + 1)).card)
    have hdisj_step : Disjoint U_step (Us' (hm + 1)) := by
      refine Finset.disjoint_left.mpr (fun v hv1 hv2 => ?_)
      have hpos := hstep_pos v hv1
      have h0 : H_cur.degree v = 0 := by
        rw [← H_cur.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw; rw [mem_neighborFinset] at hw; exact hw.2.1 hv2
      omega
    let Us : ℕ → Finset (Fin N) := fun h => if h = hm then U_step ∪ Us' (hm + 1) else Us' h
    have hdel_eq : deleteVertsEdges H (U_step ∪ Us' (hm + 1)) = deleteVertsEdges H_cur U_step := by
      ext x y; simp only [H_cur, deleteVertsEdges, Finset.mem_union, not_or]; tauto
    have hcard_hm : (Us hm).card = U_step.card + (Us' (hm + 1)).card := by
      simp only [Us, ↓reduceIte, Finset.card_union_of_disjoint hdisj_step]
    refine ⟨Us, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [Us]; rw [if_neg (by omega)]; exact hUtop
    · omega
    · intro v hv
      simp only [Us, ↓reduceIte, Finset.mem_union] at hv
      exact hv.elim (fun h => (hstep_pos v h).trans (degree_le_of_le (deleteVertsEdges_le H _)))
        (hUpos v)
    · intro h hh
      have hhI := Finset.mem_Icc.mp hh
      by_cases hheq : h = hm
      · subst hheq; dsimp only [Us]; rw [if_pos rfl, if_neg (by omega)]; exact Finset.subset_union_right
      · dsimp only [Us]; rw [if_neg hheq, if_neg (by omega)]
        exact hUmono h (Finset.mem_Icc.mpr ⟨by omega, hhI.2⟩)
    · intro h hh
      have hhI := Finset.mem_Icc.mp hh
      by_cases hheq : h = hm
      · subst hheq
        rcases hstep_end with hcard | hdeg
        · exact Or.inl (by omega)
        · refine Or.inr (fun v => ?_)
          have hEqG : deleteVertsEdges H (Us h) = deleteVertsEdges H_cur U_step := by
            simp only [Us, ↓reduceIte]; exact hdel_eq
          exact hEqG ▸ hdeg v
      · have hEqU : Us h = Us' h := by simp only [Us, hheq, ↓reduceIte]
        rw [hEqU]
        exact hUdeg h (Finset.mem_Icc.mpr ⟨by omega, hhI.2⟩)
    · intro h₀ hh₀; have hh₀I := Finset.mem_Icc.mp hh₀
      by_cases hheq : h₀ = hm
      · subst hheq
        have hUe1 := hUe (h₀ + 1) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
        have hsum_split : ∑ v ∈ Finset.Icc h₀ d_hi, (Us v).card =
            (Us h₀).card + ∑ v ∈ Finset.Icc (h₀ + 1) d_hi, (Us' v).card := by
          rw [show Finset.Icc h₀ d_hi = insert h₀ (Finset.Icc (h₀ + 1) d_hi) by ext v; simp; omega,
              Finset.sum_insert (by simp)]
          congr 1; exact Finset.sum_congr rfl fun v hv => by
            have := (Finset.mem_Icc.mp hv).1; simp only [Us, show v ≠ h₀ by omega, ↓reduceIte]
        have hEqG : deleteVertsEdges H (Us h₀) = deleteVertsEdges H_cur U_step := by
          simp only [Us, ↓reduceIte]; exact hdel_eq
        rw [hsum_split, hEqG, hcard_hm]
        have hmul1 : (h₀ - 1) * (U_step.card + (Us' (h₀ + 1)).card) + (U_step.card + (Us' (h₀ + 1)).card) =
            h₀ * U_step.card + h₀ * (Us' (h₀ + 1)).card := by
          rw [← Nat.add_one_mul, show h₀ - 1 + 1 = h₀ by omega, Nat.mul_add]
        rw [show h₀ + 1 - 1 = h₀ by omega] at hUe1
        linarith only [hUe1, hstep_e, hmul1]
      · have hsum_eq : ∑ v ∈ Finset.Icc h₀ d_hi, (Us v).card = ∑ v ∈ Finset.Icc h₀ d_hi, (Us' v).card :=
          Finset.sum_congr rfl fun v hv => by
            have := (Finset.mem_Icc.mp hv).1; simp only [Us, show v ≠ hm by omega, ↓reduceIte]
        simpa only [Us, hheq, ↓reduceIte, hsum_eq] using hUe h₀ (Finset.mem_Icc.mpr ⟨by omega, hh₀I.2⟩)
theorem capped_greedy_peel_all_cutoffs {N : ℕ} (H : SimpleGraph (Fin N)) {h_min d_hi : ℕ}
    (h1 : 2 ≤ h_min) (hle : h_min ≤ d_hi + 1)
    (hHdeg : ∀ v : Fin N, H.degree v ≤ d_hi) (M : ℕ) :
    ∃ Us : ℕ → Finset (Fin N),
      Us (d_hi + 1) = ∅ ∧
      (Us h_min).card ≤ M ∧
      (∀ h ∈ Finset.Icc h_min d_hi, Us (h + 1) ⊆ Us h) ∧
      (∀ h ∈ Finset.Icc h_min (d_hi + 1),
        (Us h).card = M ∨ ∀ v : Fin N, (deleteVertsEdges H (Us h)).degree v ≤ h - 1) ∧
      (∀ h₀ ∈ Finset.Icc h_min (d_hi + 1),
        (h₀ - 1) * (Us h₀).card + (∑ v ∈ Finset.Icc h₀ d_hi, (Us v).card) +
          (deleteVertsEdges H (Us h₀)).edgeSet.ncard ≤ H.edgeSet.ncard) := by
  obtain ⟨Us, top, cap, _, mono, deg, edges⟩ := capped_greedy_peel_supported H h1 hle hHdeg M
  exact ⟨Us, top, cap, mono, deg, edges⟩
lemma uncapped_greedy_peel_downwards {N : ℕ} (H : SimpleGraph (Fin N)) {h_min d_hi : ℕ}
    (h1 : 2 ≤ h_min) (hle : h_min ≤ d_hi + 1) (hHdeg : ∀ w : Fin N, H.degree w ≤ d_hi) :
    ∃ Us : ℕ → Finset (Fin N),
      Us (d_hi + 1) = ∅ ∧
      (∀ v ∈ Us h_min, 1 ≤ H.degree v) ∧
      (∀ v ∈ Finset.Icc h_min d_hi, Us (v + 1) ⊆ Us v) ∧
      (∀ v ∈ Finset.Icc h_min (d_hi + 1), ∀ w : Fin N, (deleteVertsEdges H (Us v)).degree w ≤ v - 1) ∧
      (∀ h₀ ∈ Finset.Icc h_min (d_hi + 1),
        (h₀ - 1) * (Us h₀).card + (∑ v ∈ Finset.Icc h₀ d_hi, (Us v).card) +
          (deleteVertsEdges H (Us h₀)).edgeSet.ncard ≤ H.edgeSet.ncard) := by
  obtain ⟨Us, top, _, pos, mono, deg, bound⟩ := capped_greedy_peel_supported H h1 hle hHdeg (N + 1)
  refine ⟨Us, top, pos, mono, ?_, bound⟩
  intro v hv
  exact (deg v hv).resolve_left (by
    have le : (Us v).card ≤ N := (Finset.card_le_univ _).trans_eq (by simp)
    omega)
lemma greedy_peel_downwards {N : ℕ} (H : SimpleGraph (Fin N)) {h_min d_hi : ℕ}
    (h1 : 2 ≤ h_min) (hle : h_min ≤ d_hi + 1)
    (hHdeg : ∀ v : Fin N, H.degree v ≤ d_hi) :
    ∃ Us : ℕ → Finset (Fin N),
      Us (d_hi + 1) = ∅ ∧
      (∀ u ∈ Us h_min, 1 ≤ H.degree u) ∧
      (∀ h ∈ Finset.Icc h_min d_hi, Us (h + 1) ⊆ Us h) ∧
      (∀ h ∈ Finset.Icc h_min (d_hi + 1), ∀ v : Fin N, (deleteVertsEdges H (Us h)).degree v ≤ h - 1) ∧
      (h_min - 1) * (Us h_min).card + (∑ h ∈ Finset.Icc h_min d_hi, (Us h).card) +
        (deleteVertsEdges H (Us h_min)).edgeSet.ncard ≤ H.edgeSet.ncard := by
  obtain ⟨Us, top, pos, mono, deg, edges⟩ := uncapped_greedy_peel_downwards H h1 hle hHdeg
  exact ⟨Us, top, pos, mono, deg, edges h_min (Finset.mem_Icc.mpr ⟨le_rfl, hle⟩)⟩
private lemma bdry_pairs_le_bdryDef {N D : ℕ} {G : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, G.degree v ≤ D) (K_star : Finset (Fin N)) :
    (Finset.univ.filter (fun p : Fin N × Fin N => p.1 ∈ K_star ∧ p.2 ∉ K_star ∧ G.Adj p.1 p.2)).card ≤
      bdryDef G D K_star := by
  have hfib : (Finset.univ.filter (fun p : Fin N × Fin N => p.1 ∈ K_star ∧ p.2 ∉ K_star ∧ G.Adj p.1 p.2)).card =
      ∑ v ∈ K_star, (G.neighborFinset v \ K_star).card := by
    have hbi : Finset.univ.filter (fun p : Fin N × Fin N => p.1 ∈ K_star ∧ p.2 ∉ K_star ∧ G.Adj p.1 p.2) =
        K_star.biUnion (fun v => (G.neighborFinset v \ K_star).image (fun w => (v, w))) := by
      ext ⟨v, w⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_sdiff, mem_neighborFinset, Prod.mk.injEq]
      constructor
      · rintro ⟨hv, hw, hadj⟩; exact ⟨v, hv, w, ⟨hadj, hw⟩, rfl, rfl⟩
      · rintro ⟨v', hv', w', ⟨hadj, hw'⟩, rfl, rfl⟩; exact ⟨hv', hw', hadj⟩
    rw [hbi, Finset.card_biUnion (fun u _ v _ huv => Finset.disjoint_left.mpr (fun p hp1 hp2 => by
      rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨_, _, hEq⟩
      exact huv (congrArg Prod.fst hEq).symm))]
    refine Finset.sum_congr rfl (fun v _ => Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h))
  rw [hfib]; unfold bdryDef degIn
  refine Finset.sum_le_sum (fun v _ => ?_)
  have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset v) K_star
  rw [G.card_neighborFinset_eq_degree] at hpart
  have heq : (K_star.filter (fun w => G.Adj v w)).card = (G.neighborFinset v ∩ K_star).card := by
    congr 1; ext w; simp [mem_neighborFinset, and_comm]
  have := hdeg v; omega
lemma kstar_forced_absorb_bound {N D h_min : ℕ}
    {G R : SimpleGraph (Fin N)} (hRG : R ≤ G) (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {K_star X : Finset (Fin N)}
    {Us : ℕ → Finset (Fin N)}
    (hUdeg : ∀ h ∈ Finset.Icc h_min D,
      ∀ v : Fin N, (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us h)).degree v ≤ h - 1)
    {S_R : Finset (Fin N)}
    (hR_cov : ∀ x y, R.Adj x y →
      (x ∈ K_star ∧ y ∈ K_star) ∨ x ∈ S_R ∩ X ∨ y ∈ S_R ∩ X ∨
      (deleteVertsEdges (delIntEdges G K_star) X).Adj x y)
    {a : List ℕ} (ha : IsValidSeq a) (ha_leD : ∀ i : Fin a.length, a[i] ≤ D)
    (c : (starForestL a).Copy R) :
    let starVerts : Fin a.length → Finset (Fin N) := fun i =>
      (Finset.univ : Finset (Fin (a[i] + 1))).image (fun l => c ⟨i, l⟩)
    let I_K := (Finset.univ : Finset (Fin a.length)).filter
      (fun i => ∃ l : Fin a[i], c ⟨i, 0⟩ ∈ K_star ∧ c ⟨i, l.succ⟩ ∈ K_star)
    let I_S := (Finset.univ \ I_K).filter (fun i => ¬ Disjoint (starVerts i) S_R)
    let k_h : ℕ → ℕ := fun h => (I_K.filter (fun i => h ≤ a[i])).card
    I_S.card ≤ S_R.card ∧
    I_K.card ≤ K_star.card / 2 ∧
    2 * I_K.card + (∑ h ∈ Finset.Icc 2 D, k_h h) ≤ K_star.card + bdryDef G D K_star ∧
    (∀ h ∈ Finset.Icc h_min D, countGe a h ≤ k_h h + (S_R ∩ X).card + (Us h).card) := by
  intro starVerts I_K I_S k_h
  have hSV_disj : ∀ i j : Fin a.length, i ≠ j → Disjoint (starVerts i) (starVerts j) := fun i j hij =>
    Finset.disjoint_left.mpr (fun v hv1 hv2 => by
      rcases Finset.mem_image.mp hv1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hv2 with ⟨_, _, hEq⟩
      exact hij (Sigma.ext_iff.mp (c.injective hEq)).1.symm)
  have hhit_le : ∀ (T : Finset (Fin N)),
      ((Finset.univ : Finset (Fin a.length)).filter (fun i => ¬ Disjoint (starVerts i) T)).card ≤ T.card := fun T => by
    have hex : ∀ i ∈ (Finset.univ : Finset (Fin a.length)).filter (fun i => ¬ Disjoint (starVerts i) T),
        ∃ v ∈ T, v ∈ starVerts i := fun i hi => by
      have hnd := (Finset.mem_filter.mp hi).2
      rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨v, hv1, hv2⟩; exact ⟨v, hv2, hv1⟩
    choose f hfT hfSV using hex
    refine Finset.card_le_card_of_injOn
      (fun i => if hi : i ∈ (Finset.univ : Finset (Fin a.length)).filter (fun i => ¬ Disjoint (starVerts i) T)
        then f i hi else c ⟨i, 0⟩)
      (fun i hi => by
        have hi' := Finset.mem_coe.mp hi
        dsimp only; rw [dif_pos hi']; exact Finset.mem_coe.mpr (hfT i hi')) ?_
    intro i hi j hj hEq
    have hi' := Finset.mem_coe.mp hi; have hj' := Finset.mem_coe.mp hj
    dsimp only at hEq; rw [dif_pos hi', dif_pos hj'] at hEq
    by_contra hij
    exact Finset.disjoint_left.mp (hSV_disj i j hij) (hfSV i hi') (hEq ▸ hfSV j hj')
  have hIS_le : I_S.card ≤ S_R.card :=
    le_trans (Finset.card_le_card (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩))
      (hhit_le S_R)
  have hIK_card2 : 2 * I_K.card ≤ K_star.card := by
    have hdisj_bi : (I_K.biUnion (fun i => starVerts i ∩ K_star)).card = ∑ i ∈ I_K, (starVerts i ∩ K_star).card :=
      Finset.card_biUnion (fun i _ j _ hij =>
        Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hSV_disj i j hij))
    have hsub_K : I_K.biUnion (fun i => starVerts i ∩ K_star) ⊆ K_star :=
      Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right)
    have hge2 : ∀ i ∈ I_K, 2 ≤ (starVerts i ∩ K_star).card := fun i hi => by
      rcases (Finset.mem_filter.mp hi).2 with ⟨l, hcK, hlK⟩
      have hne : c ⟨i, 0⟩ ≠ c ⟨i, l.succ⟩ := fun h => by
        have := eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2; exact Fin.succ_ne_zero l this.symm
      have hsub2 : ({c ⟨i, 0⟩, c ⟨i, l.succ⟩} : Finset (Fin N)) ⊆ starVerts i ∩ K_star := by
        intro v hv; rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hcK⟩
        · rw [Finset.mem_singleton.mp hv']
          exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩, hlK⟩
      have hc2 := Finset.card_le_card hsub2
      rw [Finset.card_pair hne] at hc2; exact hc2
    have hle := Finset.card_le_card hsub_K
    rw [hdisj_bi] at hle
    have hsum2 : 2 * I_K.card ≤ ∑ i ∈ I_K, (starVerts i ∩ K_star).card := by
      calc 2 * I_K.card = ∑ _i ∈ I_K, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ i ∈ I_K, (starVerts i ∩ K_star).card := Finset.sum_le_sum hge2
    omega
  have hbudget : 2 * I_K.card + (∑ h ∈ Finset.Icc 2 D, k_h h) ≤ K_star.card + bdryDef G D K_star := by
    have hsum_kh : ∑ h ∈ Finset.Icc 2 D, k_h h = ∑ i ∈ I_K, (a[i] - 1) := by
      calc ∑ h ∈ Finset.Icc 2 D, (I_K.filter (fun i => h ≤ a[i])).card
          = ∑ h ∈ Finset.Icc 2 D, ∑ i ∈ I_K, (if h ≤ a[i] then 1 else 0) :=
            Finset.sum_congr rfl (fun _ _ => Finset.card_filter ..)
        _ = ∑ i ∈ I_K, ∑ h ∈ Finset.Icc 2 D, (if h ≤ a[i] then 1 else 0) := Finset.sum_comm
        _ = ∑ i ∈ I_K, (a[i] - 1) := Finset.sum_congr rfl (fun i _ => by
            rw [← Finset.card_filter]
            have hfilt : (Finset.Icc 2 D).filter (fun h => h ≤ a[i]) = Finset.Icc 2 a[i] := by
              ext h; simp only [Finset.mem_filter, Finset.mem_Icc]
              have := ha_leD i; omega
            rw [hfilt, Nat.card_Icc]; have := isValidSeq_pos ha i; omega)
    have hsum_ai : 2 * I_K.card + ∑ i ∈ I_K, (a[i] - 1) = ∑ i ∈ I_K, (a[i] + 1) := by
      rw [show 2 * I_K.card = ∑ _i ∈ I_K, 2 by rw [Finset.sum_const, smul_eq_mul, mul_comm],
          ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by have := isValidSeq_pos ha i; omega)
    rw [hsum_kh, hsum_ai]
    have hSV_card : ∀ i : Fin a.length, (starVerts i).card = a[i] + 1 := fun i => by
      dsimp only [starVerts]
      rw [Finset.card_image_of_injective _ (f := fun l : Fin (a[i] + 1) => c ⟨i, l⟩)
            (fun l1 l2 h => eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2),
          Finset.card_univ, Fintype.card_fin]
    have hsplit_i : ∀ i ∈ I_K, (a[i] + 1) = (starVerts i ∩ K_star).card + (starVerts i \ K_star).card := fun i _ => by
      rw [← hSV_card i, add_comm]; exact (Finset.card_sdiff_add_card_inter ..).symm
    rw [Finset.sum_congr rfl hsplit_i, Finset.sum_add_distrib]
    have hIn : ∑ i ∈ I_K, (starVerts i ∩ K_star).card ≤ K_star.card := by
      rw [← Finset.card_biUnion (fun i _ j _ hij =>
        Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hSV_disj i j hij))]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
    have hOut : ∑ i ∈ I_K, (starVerts i \ K_star).card ≤ bdryDef G D K_star := by
      let bdryPairs := Finset.univ.filter (fun p : Fin N × Fin N => p.1 ∈ K_star ∧ p.2 ∉ K_star ∧ G.Adj p.1 p.2)
      let f_i : Fin a.length → Finset (Fin N × Fin N) := fun i =>
        (starVerts i \ K_star).image (fun w => (c ⟨i, 0⟩, w))
      have hf_card : ∀ i, (f_i i).card = (starVerts i \ K_star).card := fun i =>
        Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
      have hf_disj : ∀ i ∈ I_K, ∀ j ∈ I_K, i ≠ j → Disjoint (f_i i) (f_i j) := fun i _ j _ hij =>
        Finset.disjoint_left.mpr (fun p hp1 hp2 => by
          rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hp2 with ⟨_, _, hEq⟩
          exact hij (Sigma.ext_iff.mp (c.injective (congrArg Prod.fst hEq))).1.symm)
      have hf_sub : I_K.biUnion f_i ⊆ bdryPairs := by
        refine Finset.biUnion_subset.mpr (fun i hi p hp => ?_)
        rcases Finset.mem_image.mp hp with ⟨w, hw, rfl⟩
        rcases Finset.mem_sdiff.mp hw with ⟨hwSV, hwNotK⟩
        rcases Finset.mem_image.mp hwSV with ⟨l, _, rfl⟩
        rcases (Finset.mem_filter.mp hi).2 with ⟨_, hcK, _⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcK, hwNotK, ?_⟩
        cases l using Fin.cases with
        | zero => exact absurd hcK hwNotK
        | succ l' => exact hRG (c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l'))
      have hle := Finset.card_le_card hf_sub
      rw [Finset.card_biUnion hf_disj] at hle
      have heq_sum : ∑ i ∈ I_K, (f_i i).card = ∑ i ∈ I_K, (starVerts i \ K_star).card :=
        Finset.sum_congr rfl (fun i _ => hf_card i)
      exact le_trans (heq_sum ▸ hle) (bdry_pairs_le_bdryDef hdeg K_star)
    omega
  have hkh_lb : ∀ h ∈ Finset.Icc h_min D, countGe a h ≤ k_h h + (S_R ∩ X).card + (Us h).card := by
    intro h hh
    have hhI := Finset.mem_Icc.mp hh
    let T_h := (S_R ∩ X) ∪ Us h
    have hTh_card : T_h.card ≤ (S_R ∩ X).card + (Us h).card := Finset.card_union_le ..
    have hcount_sub : (Finset.univ : Finset (Fin a.length)).filter (fun i => h ≤ a[i]) ⊆
        (I_K.filter (fun i => h ≤ a[i])) ∪
        (Finset.univ : Finset (Fin a.length)).filter (fun i => ¬ Disjoint (starVerts i) T_h) := by
      intro i hi
      have hai : h ≤ a[i] := (Finset.mem_filter.mp hi).2
      by_cases hhit : ¬ Disjoint (starVerts i) T_h
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhit⟩)
      · push Not at hhit
        have hdisj_SRX : Disjoint (starVerts i) (S_R ∩ X) := Finset.disjoint_of_subset_right Finset.subset_union_left hhit
        have hdisj_Uh : Disjoint (starVerts i) (Us h) := Finset.disjoint_of_subset_right Finset.subset_union_right hhit
        refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hai⟩)
        by_contra hnotK
        push Not at hnotK
        set H_h := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us h)
        have hsub_nbr : (Finset.univ : Finset (Fin a[i])).image (fun l : Fin a[i] => c ⟨i, l.succ⟩) ⊆
            H_h.neighborFinset (c ⟨i, 0⟩) := by
          intro w hw
          rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
          have hRadj : R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
            c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
          have h0_SV : c ⟨i, 0⟩ ∈ starVerts i := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
          have hl_SV : c ⟨i, l.succ⟩ ∈ starVerts i := Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩
          have h0_notX : c ⟨i, 0⟩ ∉ S_R ∩ X := Finset.disjoint_left.mp hdisj_SRX h0_SV
          have hl_notX : c ⟨i, l.succ⟩ ∉ S_R ∩ X := Finset.disjoint_left.mp hdisj_SRX hl_SV
          have h0_notU : c ⟨i, 0⟩ ∉ Us h := Finset.disjoint_left.mp hdisj_Uh h0_SV
          have hl_notU : c ⟨i, l.succ⟩ ∉ Us h := Finset.disjoint_left.mp hdisj_Uh hl_SV
          rcases hR_cov _ _ hRadj with ⟨hK0, hKl⟩ | hx | hy | hH
          · exact absurd hKl (hnotK l hK0)
          · exact absurd hx h0_notX
          · exact absurd hy hl_notX
          · exact (mem_neighborFinset ..).mpr ⟨hH, h0_notU, hl_notU⟩
        have hinj_l : Function.Injective (fun l : Fin a[i] => c ⟨i, l.succ⟩) := fun l1 l2 hEq =>
          Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective hEq)).2)
        have hcard_l := Finset.card_le_card hsub_nbr
        rw [Finset.card_image_of_injective _ hinj_l, Finset.card_univ, Fintype.card_fin,
            H_h.card_neighborFinset_eq_degree] at hcard_l
        have hdeg_h := hUdeg h hh (c ⟨i, 0⟩)
        change H_h.degree (c ⟨i, 0⟩) ≤ h - 1 at hdeg_h
        have := isValidSeq_pos ha i
        omega
    rw [countGe_eq_card_fin]
    have hle_u := le_trans (Finset.card_le_card hcount_sub) (Finset.card_union_le ..)
    have hhit_Th := hhit_le T_h
    dsimp only [k_h]; omega
  exact ⟨hIS_le, by omega, hbudget, hkh_lb⟩
lemma kstar_IK_le_kK {D h_min w_star r b_star I_K_card : ℕ}
    (hD : 4 ≤ D) (hmin_ge3 : 3 ≤ h_min) (hmin_le : h_min ≤ D - 1)
    (hb_le : b_star ≤ D - 2)
    (ca M k_h : ℕ → ℕ)
    (hcD_pos : 1 ≤ ca D) (hMD0 : M D = 0)
    (hkh_anti : ∀ {h1 h2 : ℕ}, h1 ≤ h2 → k_h h2 ≤ k_h h1)
    (hIK_ge_kD : k_h D ≤ I_K_card)
    (hIK_w : I_K_card ≤ w_star)
    (hbud : 2 * I_K_card + (∑ h ∈ Finset.Icc 2 D, k_h h) ≤ 2 * w_star + 1 + b_star)
    (hkh_lb : ∀ h ∈ Finset.Icc h_min D, ca h ≤ k_h h + r + M h) :
    let Q := (Finset.Icc h_min (D - 1)).filter (fun h => ca h ≤ M h + r)
    let E_val := ∑ h ∈ Finset.Icc h_min (D - 1), (ca h - 1 - r - M h)
    let k_K := if E_val = 0 then w_star
      else if r = 0 then (2 * w_star - (E_val + 1)) / 2
      else min w_star ((2 * w_star + Q.card - E_val) / 2)
    I_K_card ≤ k_K ∧ (r = 0 → 1 ≤ I_K_card) ∧
      E_val ≤ 2 * (w_star - k_K) + (if 1 ≤ r then Q.card + 1 else 0) := by
  intro Q E_val k_K
  have hD_ge1 : r = 0 → 1 ≤ k_h D := fun hr0 => by
    have h1 := hkh_lb D (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    rw [hMD0] at h1; omega
  have h1_res : I_K_card ≤ k_K ∧ E_val ≤ 2 * (w_star - k_K) + (if 1 ≤ r then Q.card + 1 else 0) := by
    dsimp only [k_K]
    by_cases hE0 : E_val = 0
    · rw [if_pos hE0]; exact ⟨hIK_w, by omega⟩
    · rw [if_neg hE0]
      by_cases hr0 : r = 0
      · rw [if_pos hr0, if_neg (by omega)]
        have h1_kD : 1 ≤ k_h D := hD_ge1 hr0
        have hex_ge2 : ∃ h0 ∈ Finset.Icc h_min (D - 1), 2 ≤ k_h h0 := by
          by_contra hall; push Not at hall
          have hEzero : E_val = 0 := Finset.sum_eq_zero (fun h hh => by
            have h1 := hkh_lb h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩)
            have hlt := hall h hh; omega)
          omega
        obtain ⟨h0, hh0, hk0_ge2⟩ := hex_ge2
        have hkh_lo : ∀ h ∈ Finset.Icc 2 (h_min - 1), 2 ≤ k_h h := fun h hh =>
          le_trans hk0_ge2 (hkh_anti (show h ≤ h0 by have := (Finset.mem_Icc.mp hh).2; have := (Finset.mem_Icc.mp hh0).1; omega))
        have hkh_mid : ∀ h ∈ Finset.Icc h_min (D - 1), 1 + (ca h - 1 - r - M h) ≤ k_h h := fun h hh => by
          have h1 := hkh_lb h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩)
          have hge1 : 1 ≤ k_h h := le_trans h1_kD (hkh_anti (show h ≤ D by have := (Finset.mem_Icc.mp hh).2; omega))
          omega
        have hsum_split : ∑ h ∈ Finset.Icc 2 D, k_h h =
            (∑ h ∈ Finset.Icc 2 (h_min - 1), k_h h) + (∑ h ∈ Finset.Icc h_min (D - 1), k_h h) + k_h D := by
          rw [show Finset.Icc 2 D = insert D (Finset.Icc 2 (D - 1)) by ext x; simp; omega,
              Finset.sum_insert (by simp; omega), add_comm (k_h D)]
          congr 1
          rw [show Finset.Icc 2 (D - 1) = Finset.Icc 2 (h_min - 1) ∪ Finset.Icc h_min (D - 1) by ext x; simp; omega,
              Finset.sum_union (Finset.disjoint_left.mpr (fun x h1 h2 => by
                have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega))]
        have hsum_lo : 2 * (h_min - 2) ≤ ∑ h ∈ Finset.Icc 2 (h_min - 1), k_h h := by
          calc 2 * (h_min - 2) = ∑ _h ∈ Finset.Icc 2 (h_min - 1), 2 := by
                rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_comm]; congr 1
            _ ≤ ∑ h ∈ Finset.Icc 2 (h_min - 1), k_h h := Finset.sum_le_sum hkh_lo
        have hsum_mid : (D - h_min) + E_val ≤ ∑ h ∈ Finset.Icc h_min (D - 1), k_h h := by
          calc (D - h_min) + E_val
              = (∑ _h ∈ Finset.Icc h_min (D - 1), 1) + E_val := by
                rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]; congr 1; omega
            _ = ∑ h ∈ Finset.Icc h_min (D - 1), (1 + (ca h - 1 - r - M h)) := (Finset.sum_add_distrib).symm
            _ ≤ ∑ h ∈ Finset.Icc h_min (D - 1), k_h h := Finset.sum_le_sum hkh_mid
        exact ⟨by omega, by omega⟩
      · rw [if_neg hr0, if_pos (by omega)]
        have hex_ge2 : ∃ h0 ∈ Finset.Icc h_min (D - 1), 2 ≤ k_h h0 := by
          by_contra hall; push Not at hall
          have hEzero : E_val = 0 := Finset.sum_eq_zero (fun h hh => by
            have h1 := hkh_lb h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩)
            have hlt := hall h hh; omega)
          omega
        obtain ⟨h0, hh0, hk0_ge2⟩ := hex_ge2
        have hkh_lo : ∀ h ∈ Finset.Icc 2 (h_min - 1), 2 ≤ k_h h := fun h hh =>
          le_trans hk0_ge2 (hkh_anti (show h ≤ h0 by have := (Finset.mem_Icc.mp hh).2; have := (Finset.mem_Icc.mp hh0).1; omega))
        have hQ_sub : Q ⊆ Finset.Icc h_min (D - 1) := Finset.filter_subset ..
        have hkh_notQ : ∀ h ∈ (Finset.Icc h_min (D - 1)) \ Q, 1 + (ca h - 1 - r - M h) ≤ k_h h := fun h hh => by
          rcases Finset.mem_sdiff.mp hh with ⟨hI, hnotQ⟩
          have hgt : M h + r < ca h := by
            by_contra hle; push Not at hle; exact hnotQ (Finset.mem_filter.mpr ⟨hI, hle⟩)
          have h1 := hkh_lb h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, by have := (Finset.mem_Icc.mp hI).2; omega⟩)
          omega
        have hEQ0 : ∑ h ∈ Q, (ca h - 1 - r - M h) = 0 :=
          Finset.sum_eq_zero (fun h hQ => by have := (Finset.mem_filter.mp hQ).2; omega)
        have hE_notQ : E_val = ∑ h ∈ (Finset.Icc h_min (D - 1)) \ Q, (ca h - 1 - r - M h) := by
          have h1 := Finset.sum_sdiff (f := fun h => ca h - 1 - r - M h) hQ_sub
          rw [hEQ0, add_zero] at h1; exact h1.symm
        have hcard_notQ : ((Finset.Icc h_min (D - 1)) \ Q).card + Q.card = D - h_min := by
          have h1 := Finset.card_sdiff_add_card_eq_card hQ_sub
          rw [Nat.card_Icc] at h1; omega
        have hsum_lo : 2 * (h_min - 2) ≤ ∑ h ∈ Finset.Icc 2 (h_min - 1), k_h h := by
          calc 2 * (h_min - 2) = ∑ _h ∈ Finset.Icc 2 (h_min - 1), 2 := by
                rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_comm]; congr 1
            _ ≤ ∑ h ∈ Finset.Icc 2 (h_min - 1), k_h h := Finset.sum_le_sum hkh_lo
        have hsum_mid : ((Finset.Icc h_min (D - 1)) \ Q).card + E_val ≤ ∑ h ∈ Finset.Icc h_min (D - 1), k_h h := by
          calc ((Finset.Icc h_min (D - 1)) \ Q).card + E_val
              = (∑ _h ∈ (Finset.Icc h_min (D - 1)) \ Q, 1) +
                  ∑ h ∈ (Finset.Icc h_min (D - 1)) \ Q, (ca h - 1 - r - M h) := by
                rw [hE_notQ, Finset.sum_const, smul_eq_mul, mul_one]
            _ = ∑ h ∈ (Finset.Icc h_min (D - 1)) \ Q, (1 + (ca h - 1 - r - M h)) := (Finset.sum_add_distrib).symm
            _ ≤ ∑ h ∈ (Finset.Icc h_min (D - 1)) \ Q, k_h h := Finset.sum_le_sum hkh_notQ
            _ ≤ ∑ h ∈ Finset.Icc h_min (D - 1), k_h h := Finset.sum_le_sum_of_subset Finset.sdiff_subset
        have hsum_le : (∑ h ∈ Finset.Icc 2 (h_min - 1), k_h h) + (∑ h ∈ Finset.Icc h_min (D - 1), k_h h) ≤
            ∑ h ∈ Finset.Icc 2 D, k_h h := by
          rw [← Finset.sum_union (Finset.disjoint_left.mpr (fun x h1 h2 => by
                have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega))]
          exact Finset.sum_le_sum_of_subset (fun x hx => by
            rcases Finset.mem_union.mp hx with h1 | h2
            · exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h1).1, by have := (Finset.mem_Icc.mp h1).2; omega⟩
            · exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp h2).1; omega, by have := (Finset.mem_Icc.mp h2).2; omega⟩)
        exact ⟨le_min hIK_w (by omega), by omega⟩
  exact ⟨h1_res.1, fun hr0 => le_trans (hD_ge1 hr0) hIK_ge_kD, h1_res.2⟩
end Erdos561
end Mod75
section Mod76
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma edge_count_le_deg_mul_card_add_delete {N d : ℕ} (G : SimpleGraph (Fin N))
    (degrees : ∀ v, G.degree v ≤ d) (U : Finset (Fin N)) :
    G.edgeSet.ncard ≤ d * U.card + (deleteVertsEdges G U).edgeSet.ncard := by
  induction U using Finset.induction_on with
  | empty => simp [deleteVertsEdges_empty]
  | @insert v U fresh ih =>
    rw [Finset.card_insert_of_notMem fresh, deleteVertsEdges_insert, Nat.mul_succ]
    have step := edgeSet_ncard_eq_degree_add_deleteVertexEdges (deleteVertsEdges G U) v
    have degree : (deleteVertsEdges G U).degree v ≤ d := (degree_le_of_le (deleteVertsEdges_le G U)).trans (degrees v)
    omega
lemma edge_count_sdiff_add {N : ℕ} {H M : SimpleGraph (Fin N)} (sub : M ≤ H) :
    (H \ M).edgeSet.ncard + M.edgeSet.ncard = H.edgeSet.ncard := by
  simpa only [Nat.add_comm] using edgeSet_ncard_add_sdiff sub
lemma matchingNum_le_card_add_deleteVertsEdges {N : ℕ}
    (H_mid : SimpleGraph (Fin N)) (S : Finset (Fin N)) :
    matchingNum H_mid ≤ S.card + matchingNum (deleteVertsEdges H_mid S) := by
  induction S using Finset.induction_on with
  | empty => rw [deleteVertsEdges_empty]; simp
  | @insert a s has ihs =>
    rw [Finset.card_insert_of_notMem has, deleteVertsEdges_insert]
    have drop := matchingNum_le_deleteVertexEdges_succ (deleteVertsEdges H_mid s) a
    omega
lemma matchingNum_le_card_add_residual_edges {N : ℕ} (G : SimpleGraph (Fin N)) (U : Finset (Fin N)) :
    matchingNum G ≤ U.card + (deleteVertsEdges G U).edgeSet.ncard := by
  obtain ⟨M, hM, _, card⟩ := hasMatchingOfSize_matchingNum (deleteVertsEdges G U)
  have sub := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hM) (Set.toFinite _)
  have bound := matchingNum_le_card_add_deleteVertsEdges G U
  omega
theorem starForest_component_bounds {N : ℕ} {R H_R : SimpleGraph (Fin N)}
    {K_in : Finset (Finset (Fin N))}
    (hdisj : (K_in : Set (Finset (Fin N))).PairwiseDisjoint id)
    (hR_cov : ∀ x y, R.Adj x y → (∃ K ∈ K_in, x ∈ K ∧ y ∈ K) ∨ H_R.Adj x y)
    {a : List ℕ} (ha : IsValidSeq a) (c : (starForestL a).Copy R) :
    let V_in := K_in.biUnion id
    (a.length + excessSum a ≤ (∑ K ∈ K_in, (K.card - 1)) + H_R.edgeSet.ncard) ∧
    (2 * a.length + excessSum a ≤ V_in.card + 2 * H_R.edgeSet.ncard) ∧
    ((∀ v : Fin N, H_R.degree v ≤ 1) →
      countGe a 2 + a.length + excessSum a ≤ V_in.card + H_R.edgeSet.ncard) := by
  intro V_in
  let S_i (i : Fin a.length) : Finset (Fin a[i]) :=
    Finset.univ.filter (fun l : Fin a[i] => ¬ H_R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
  let H_i (i : Fin a.length) : Finset (Fin a[i]) :=
    Finset.univ.filter (fun l : Fin a[i] => H_R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
  have hpart_i : ∀ i : Fin a.length, (S_i i).card + (H_i i).card = a[i] := fun i => by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin a[i])))
      (p := fun l => H_R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    change (H_i i).card + (S_i i).card = a[i] at h1; omega
  have hsum_ai : ∑ i : Fin a.length, a[i] = a.length + excessSum a := by
    have h1 : ∀ i : Fin a.length, a[i] = 1 + (a[i] - 1) := fun i => by
      have := isValidSeq_pos ha i; omega
    calc ∑ i : Fin a.length, a[i]
        = ∑ i : Fin a.length, (1 + (a[i] - 1)) := Finset.sum_congr rfl (fun i _ => h1 i)
      _ = (∑ _i : Fin a.length, 1) + ∑ i : Fin a.length, (a[i] - 1) := Finset.sum_add_distrib
      _ = a.length + excessSum a := by simp [excessSum]
  have hH_le : ∑ i : Fin a.length, (H_i i).card ≤ H_R.edgeSet.ncard := by
    let P : Finset (Σ i : Fin a.length, Fin a[i]) :=
      Finset.univ.filter (fun p => H_R.Adj (c ⟨p.1, 0⟩) (c ⟨p.1, p.2.succ⟩))
    have hP_card : P.card = ∑ i : Fin a.length, (H_i i).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => p)
        (fun p hp => Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩⟩)
        (fun _ _ _ _ h => h)
        (fun p hp => ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2⟩, rfl⟩)
    rw [← hP_card, ← H_R.coe_edgeFinset, Set.ncard_coe_finset]
    refine Finset.card_le_card_of_injOn
      (fun p => s(c ⟨p.1, 0⟩, c ⟨p.1, p.2.succ⟩))
      (fun p hp => by
        rw [Finset.mem_coe, H_R.mem_edgeFinset]
        exact (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2)
      (fun p₁ hp₁ p₂ hp₂ heq => by
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h1' := c.injective h1; have h2' := c.injective h2
          rcases p₁ with ⟨i₁, l₁⟩; rcases p₂ with ⟨i₂, l₂⟩
          have hi : i₁ = i₂ := congrArg Sigma.fst h1'
          subst hi
          have hl : l₁.succ = l₂.succ := eq_of_heq (Sigma.mk.inj h2').2
          exact congrArg (Sigma.mk i₁) (Fin.succ_injective _ hl)
        · have h1' := c.injective h1
          have hi : p₁.1 = p₂.1 := congrArg (fun q : Σ i : Fin a.length, Fin (a[i] + 1) => q.1) h1'
          rcases p₁ with ⟨i₁, l₁⟩; rcases p₂ with ⟨i₂, l₂⟩
          dsimp only at hi; subst hi
          have h0 : (0 : Fin (a[i₁] + 1)) = l₂.succ := eq_of_heq (Sigma.mk.inj h1').2
          exact absurd h0.symm (Fin.succ_ne_zero _))
  have hS_in_K : ∀ (i : Fin a.length) (l : Fin a[i]), l ∈ S_i i →
      ∃ K ∈ K_in, c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K := fun i l hl => by
    have hnotH : ¬ H_R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := (Finset.mem_filter.mp hl).2
    have hRadj : R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
      c.toHom.map_rel (show (starForestL a).Adj ⟨i, 0⟩ ⟨i, l.succ⟩ by
        simp [starForestL, starForest, (Fin.succ_ne_zero l).symm])
    rcases hR_cov _ _ hRadj with hK | hH
    · exact hK
    · exact absurd hH hnotH
  let V_i (i : Fin a.length) : Finset (Fin N) :=
    ((Finset.univ : Finset (Fin (a[i] + 1))).image (fun j => c ⟨i, j⟩)).filter (· ∈ V_in)
  have hVi_disj : ((Finset.univ : Finset (Fin a.length)) : Set (Fin a.length)).PairwiseDisjoint V_i := by
    intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hv₁).1 with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hv₂).1 with ⟨j₂, _, heq⟩
    exact hne (congrArg Sigma.fst (c.injective heq)).symm
  have hsum_Vi : ∑ i : Fin a.length, (V_i i).card ≤ V_in.card := by
    rw [← Finset.card_biUnion hVi_disj]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun i _ v hv => (Finset.mem_filter.mp hv).2))
  have hSi_le_Vi : ∀ i : Fin a.length, (S_i i).Nonempty → (S_i i).card + 1 ≤ (V_i i).card := fun i hne => by
    obtain ⟨l₀, hl₀⟩ := hne
    obtain ⟨K₀, hK₀, h0K₀, _⟩ := hS_in_K i l₀ hl₀
    have h0V : c ⟨i, 0⟩ ∈ V_i i := Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, Finset.mem_biUnion.mpr ⟨K₀, hK₀, h0K₀⟩⟩
    have hsub : insert (c ⟨i, 0⟩) ((S_i i).image (fun l => c ⟨i, l.succ⟩)) ⊆ V_i i := by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact h0V
      · rcases Finset.mem_image.mp hv' with ⟨l, hl, rfl⟩
        obtain ⟨K, hK, _, hlK⟩ := hS_in_K i l hl
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩, Finset.mem_biUnion.mpr ⟨K, hK, hlK⟩⟩
    have hnotmem : c ⟨i, 0⟩ ∉ (S_i i).image (fun l => c ⟨i, l.succ⟩) := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨l, _, heq⟩
      have h0 : l.succ = (0 : Fin (a[i] + 1)) := eq_of_heq (Sigma.mk.inj (c.injective heq)).2
      exact Fin.succ_ne_zero _ h0
    have hinj : Set.InjOn (fun l : Fin a[i] => c ⟨i, l.succ⟩) (S_i i) := fun l₁ _ l₂ _ heq =>
      Fin.succ_injective _ (eq_of_heq (Sigma.mk.inj (c.injective heq)).2)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injOn hinj] at hcard
    exact hcard
  have hsplit_a : ∑ i : Fin a.length, (S_i i).card + ∑ i : Fin a.length, (H_i i).card = a.length + excessSum a := by
    rw [← Finset.sum_add_distrib, ← hsum_ai]
    exact Finset.sum_congr rfl (fun i _ => hpart_i i)
  have hbound1 : a.length + excessSum a ≤ (∑ K ∈ K_in, (K.card - 1)) + H_R.edgeSet.ncard := by
    have hS_tot : ∑ i : Fin a.length, (S_i i).card ≤ (∑ K ∈ K_in, (K.card - 1)) := by
      let S_K (K : Finset (Fin N)) : Finset (Fin a.length) :=
        Finset.univ.filter (fun i => (S_i i).Nonempty ∧ c ⟨i, 0⟩ ∈ K)
      have hK_bd : ∀ K ∈ K_in, ∑ i ∈ S_K K, (S_i i).card ≤ K.card - 1 := fun K hK => by
        by_cases hSK_e : (S_K K).Nonempty
        · have hV_sub : ∀ i ∈ S_K K, insert (c ⟨i, 0⟩) ((S_i i).image (fun l => c ⟨i, l.succ⟩)) ⊆ K := by
            intro i hi v hv
            have hi' := Finset.mem_filter.mp hi
            rcases Finset.mem_insert.mp hv with rfl | hv'
            · exact hi'.2.2
            · rcases Finset.mem_image.mp hv' with ⟨l, hl, rfl⟩
              obtain ⟨K', hK', h0K', hlK'⟩ := hS_in_K i l hl
              have hEq : K' = K := by
                by_contra hne
                exact Finset.disjoint_left.mp (hdisj hK' hK hne) h0K' hi'.2.2
              exact hEq ▸ hlK'
          have hsum_le : ∑ i ∈ S_K K, ((S_i i).card + 1) ≤ K.card := by
            let f (i : Fin a.length) : Finset (Fin N) :=
              insert (c ⟨i, 0⟩) ((S_i i).image (fun l => c ⟨i, l.succ⟩))
            have hf_card : ∀ i ∈ S_K K, (f i).card = (S_i i).card + 1 := fun i _ => by
              have hnotmem : c ⟨i, 0⟩ ∉ (S_i i).image (fun l => c ⟨i, l.succ⟩) := by
                intro hmem; rcases Finset.mem_image.mp hmem with ⟨l, _, heq⟩
                exact Fin.succ_ne_zero _ (eq_of_heq (Sigma.mk.inj (c.injective heq)).2)
              have hinj : Set.InjOn (fun l : Fin a[i] => c ⟨i, l.succ⟩) (S_i i) := fun l₁ _ l₂ _ heq =>
                Fin.succ_injective _ (eq_of_heq (Sigma.mk.inj (c.injective heq)).2)
              rw [Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injOn hinj]
            have hf_disj : (S_K K : Set (Fin a.length)).PairwiseDisjoint f := fun i₁ _ i₂ _ hne => by
              dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro v hv₁ hv₂
              have hmem_star : ∀ i v, v ∈ f i → ∃ j : Fin (a[i] + 1), c ⟨i, j⟩ = v := fun i v hv => by
                rcases Finset.mem_insert.mp hv with rfl | hv'
                · exact ⟨0, rfl⟩
                · rcases Finset.mem_image.mp hv' with ⟨l, _, rfl⟩; exact ⟨l.succ, rfl⟩
              obtain ⟨j₁, hj₁⟩ := hmem_star i₁ v hv₁
              obtain ⟨j₂, hj₂⟩ := hmem_star i₂ v hv₂
              exact hne (congrArg Sigma.fst (c.injective (hj₁.trans hj₂.symm)))
            calc ∑ i ∈ S_K K, ((S_i i).card + 1)
                = ∑ i ∈ S_K K, (f i).card := Finset.sum_congr rfl (fun i hi => (hf_card i hi).symm)
              _ = ((S_K K).biUnion f).card := (Finset.card_biUnion hf_disj).symm
              _ ≤ K.card := Finset.card_le_card (Finset.biUnion_subset.mpr hV_sub)
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hsum_le
          have h1 : 1 ≤ (S_K K).card := Finset.card_pos.mpr hSK_e
          omega
        · rw [Finset.not_nonempty_iff_eq_empty] at hSK_e; rw [hSK_e]; simp
      have htot_eq : ∑ i : Fin a.length, (S_i i).card = ∑ K ∈ K_in, ∑ i ∈ S_K K, (S_i i).card := by
        rw [← Finset.sum_biUnion]
        · refine (Finset.sum_subset (Finset.subset_univ _) (fun i _ hnot => ?_)).symm
          by_contra hne
          have hpos : (S_i i).Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨l₀, hl₀⟩ := hpos
          obtain ⟨K, hK, h0K, _⟩ := hS_in_K i l₀ hl₀
          exact hnot (Finset.mem_biUnion.mpr ⟨K, hK, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨l₀, hl₀⟩, h0K⟩⟩)
        · intro K₁ hK₁ K₂ hK₂ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro i hi₁ hi₂
          exact Finset.disjoint_left.mp (hdisj hK₁ hK₂ hne) (Finset.mem_filter.mp hi₁).2.2 (Finset.mem_filter.mp hi₂).2.2
      rw [htot_eq]
      exact Finset.sum_le_sum hK_bd
    omega
  have hbound2 : 2 * a.length + excessSum a ≤ V_in.card + 2 * H_R.edgeSet.ncard := by
    have hper_i : ∀ i : Fin a.length, 2 * (S_i i).card ≤ (V_i i).card + (a[i] - 1) := fun i => by
      by_cases hne : (S_i i).Nonempty
      · have hv := hSi_le_Vi i hne
        have hs : (S_i i).card ≤ a[i] := by have := hpart_i i; omega
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hne; rw [hne]; simp
    have hsum_2S : 2 * ∑ i : Fin a.length, (S_i i).card ≤ V_in.card + excessSum a := by
      rw [Finset.mul_sum]
      have h1 := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hper_i i)
      rw [Finset.sum_add_distrib] at h1
      change ∑ i : Fin a.length, 2 * (S_i i).card ≤ (∑ i : Fin a.length, (V_i i).card) + excessSum a at h1
      omega
    omega
  have hbound3 : (∀ v : Fin N, H_R.degree v ≤ 1) →
      countGe a 2 + a.length + excessSum a ≤ V_in.card + H_R.edgeSet.ncard := fun hHR_deg => by
    have hper_i : ∀ i : Fin a.length,
        (S_i i).card + (if 2 ≤ a[i] then 1 else 0) ≤ (V_i i).card := fun i => by
      by_cases h2 : 2 ≤ a[i]
      · simp only [h2, ↓reduceIte]
        have hHi_le1 : (H_i i).card ≤ 1 := by
          have hsub : (H_i i).image (fun l => c ⟨i, l.succ⟩) ⊆ H_R.neighborFinset (c ⟨i, 0⟩) := by
            intro v hv
            rcases Finset.mem_image.mp hv with ⟨l, hl, rfl⟩
            exact (H_R.mem_neighborFinset ..).mpr (Finset.mem_filter.mp hl).2
          have hinj : Set.InjOn (fun l : Fin a[i] => c ⟨i, l.succ⟩) (H_i i) := fun l₁ _ l₂ _ heq =>
            Fin.succ_injective _ (eq_of_heq (Sigma.mk.inj (c.injective heq)).2)
          have hc := Finset.card_le_card hsub
          rw [Finset.card_image_of_injOn hinj, H_R.card_neighborFinset_eq_degree] at hc
          exact le_trans hc (hHR_deg _)
        have hSi_pos : 1 ≤ (S_i i).card := by have := hpart_i i; omega
        exact hSi_le_Vi i (Finset.card_pos.mp hSi_pos)
      · simp only [h2, ↓reduceIte, add_zero]
        by_cases hne : (S_i i).Nonempty
        · have := hSi_le_Vi i hne; omega
        · rw [Finset.not_nonempty_iff_eq_empty] at hne; rw [hne]; simp
    have hsum_ge2 : ∑ i : Fin a.length, (if 2 ≤ a[i] then 1 else 0) = countGe a 2 := by
      rw [countGe_eq_card_fin, Finset.card_filter]
    have hsum_all := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hper_i i)
    rw [Finset.sum_add_distrib, hsum_ge2] at hsum_all
    omega
  exact ⟨hbound1, hbound2, hbound3⟩
theorem red_Kstar_HR_extra_bounds {N : ℕ} {R H_R : SimpleGraph (Fin N)}
    {Ks₁ : Finset (Finset (Fin N))} {K_star : Finset (Fin N)}
    (hR_cov : ∀ x y, R.Adj x y →
      (∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_star ∧ y ∈ K_star) ∨ H_R.Adj x y)
    {a : List ℕ} (ha : IsValidSeq a) (c : (starForestL a).Copy R) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let a' := a.drop W₁
    (excessSum a' + 2 * a'.length ≤ K_star.card + 2 * H_R.edgeSet.ncard) ∧
    ((∀ v : Fin N, H_R.degree v ≤ 1) →
      countGe a' 2 + excessSum a' + a'.length ≤ K_star.card + H_R.edgeSet.ncard) := by
  intro W₁ a'
  let RK₁ : SimpleGraph (Fin N) :=
    { Adj := fun x y => R.Adj x y ∧ ∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K
      symm := ⟨fun _ _ ⟨h1, K, hK, hx, hy⟩ => ⟨h1.symm, K, hK, hy, hx⟩⟩
      loopless := ⟨fun x h => R.loopless.irrefl x h.1⟩ }
  let I₁ := Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin a[i], RK₁.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
  have hI₁_le : I₁.card ≤ W₁ := by
    dsimp only [I₁, W₁]; convert star_absorb_le_half_sum (R_K := RK₁) c (fun _ _ h => h.2)
  by_cases nonempty : W₁ < a.length
  · let R' := inducedOn R K_star ⊔ H_R
    obtain ⟨copy⟩ := starForestL_drop_of_absorbed (R_H := R') ha W₁ nonempty c I₁ hI₁_le (by
      intro i hi l
      have adj : R.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
        c.toHom.map_rel (show (starForestL a).Adj ⟨i, 0⟩ ⟨i, l.succ⟩ by
          simp [starForestL, starForest, (Fin.succ_ne_zero l).symm])
      rcases hR_cov _ _ adj with absorbed | inside | residual
      · exact False.elim (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, adj, absorbed⟩))
      · exact Or.inl ⟨inside.1, inside.2, adj⟩
      · exact Or.inr residual)
    have cover : ∀ x y, R'.Adj x y → (∃ K ∈ ({K_star} : Finset _), x ∈ K ∧ y ∈ K) ∨ H_R.Adj x y :=
      fun _ _ h => h.elim (fun e => Or.inl ⟨K_star, Finset.mem_singleton_self _, e.1, e.2.1⟩) Or.inr
    obtain ⟨_, vertices, matching⟩ := starForest_component_bounds (by simp) cover (isValidSeq_drop ha W₁ nonempty) copy
    exact ⟨by simpa only [a', Finset.singleton_biUnion, id_eq, Nat.add_comm] using vertices,
      fun h => by simpa only [a', Finset.singleton_biUnion, id_eq, Nat.add_right_comm] using matching h⟩
  · have gone : a' = [] := List.drop_eq_nil_iff.mpr (Nat.le_of_not_gt nonempty)
    have empty : excessSum [] = 0 := Finset.sum_eq_zero fun i _ => Fin.elim0 i
    simp [gone, empty, countGe]
theorem smart_u1_matching_bound_allKs {N : ℕ} {G H₂ : SimpleGraph (Fin N)}
    (hH₂_le : H₂ ≤ G) (hH₂_deg : ∀ v : Fin N, H₂.degree v ≤ 1)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hnuK : ∀ K ∈ Ks, matchingNum (inducedOn G K) = K.card / 2)
    {k₁ : ℕ} (hk₁ : k₁ ≤ H₂.edgeSet.ncard) :
    let V_all := Ks.toFinset.biUnion id
    ∃ U₁ : Finset (Fin N),
      U₁.card = k₁ ∧
      (deleteVertsEdges H₂ U₁).edgeSet.ncard + k₁ = H₂.edgeSet.ncard ∧
      ((Ks.map (fun K => K.card / 2)).sum + k₁ + (deleteVertsEdges H₂ U₁).edgeSet.ncard -
          bdryEdgeCount (deleteVertsEdges H₂ U₁) V_all ≤ matchingNum G ∨
        bdryEdgeCount (deleteVertsEdges H₂ U₁) V_all = (deleteVertsEdges H₂ U₁).edgeSet.ncard) := by
  intro V_all
  have hnu_all : (Ks.map (fun K => K.card / 2)).sum ≤ matchingNum (inducedOn G V_all) := by
    have hex : ∀ K : {K // K ∈ Ks.toFinset}, ∃ M : SimpleGraph (Fin N),
        M ≤ inducedOn G K.1 ∧ (∀ v, M.degree v ≤ 1) ∧ M.edgeSet.ncard = K.1.card / 2 := fun K => by
      obtain ⟨M, hM1, hM2, hM3⟩ := hasMatchingOfSize_matchingNum (inducedOn G K.1)
      exact ⟨M, hM1, hM2, hM3.trans (hnuK K.1 (List.mem_toFinset.mp K.2))⟩
    choose fM hfM using hex
    have hKs_disj : ∀ K₁ ∈ Ks.toFinset, ∀ K₂ ∈ Ks.toFinset, K₁ ≠ K₂ → Disjoint K₁ K₂ := by
      intro K₁ h1 K₂ h2 hne
      have h1' := List.mem_toFinset.mp h1; have h2' := List.mem_toFinset.mp h2
      rcases List.getElem_of_mem h1' with ⟨i, hi, rfl⟩
      rcases List.getElem_of_mem h2' with ⟨j, hj, rfl⟩
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact List.pairwise_iff_getElem.mp hdisj i j hi hj hlt
      · exact absurd rfl hne
      · exact (List.pairwise_iff_getElem.mp hdisj j i hj hi hgt).symm
    let M_all : SimpleGraph (Fin N) :=
      { Adj := fun x y => ∃ K : {K // K ∈ Ks.toFinset}, (fM K).Adj x y
        symm := ⟨fun _ _ ⟨K, h⟩ => ⟨K, h.symm⟩⟩
        loopless := ⟨fun x ⟨K, h⟩ => (fM K).loopless.irrefl x h⟩ }
    have hM_le : M_all ≤ inducedOn G V_all := fun x y ⟨K, h⟩ => by
      have hK := (hfM K).1 h
      exact ⟨Finset.mem_biUnion.mpr ⟨K.1, K.2, hK.1⟩, Finset.mem_biUnion.mpr ⟨K.1, K.2, hK.2.1⟩, hK.2.2⟩
    have hM_deg : ∀ v : Fin N, M_all.degree v ≤ 1 := fun v => by
      by_cases hexv : ∃ K : {K // K ∈ Ks.toFinset}, v ∈ K.1
      · obtain ⟨K0, hvK0⟩ := hexv
        have heq : M_all.neighborFinset v = (fM K0).neighborFinset v := by
          ext w; rw [mem_neighborFinset, mem_neighborFinset]; dsimp only [M_all]
          refine ⟨fun ⟨K, hK⟩ => ?_, fun h => ⟨K0, h⟩⟩
          have hvK : v ∈ K.1 := ((hfM K).1 hK).1
          have hEq : K = K0 := by
            by_contra hne
            exact Finset.disjoint_left.mp (hKs_disj K.1 K.2 K0.1 K0.2 (fun h => hne (Subtype.ext h))) hvK hvK0
          exact hEq ▸ hK
        rw [← M_all.card_neighborFinset_eq_degree, heq, (fM K0).card_neighborFinset_eq_degree]
        exact (hfM K0).2.1 v
      · have hemp : M_all.neighborFinset v = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
          rcases (mem_neighborFinset ..).mp hw with ⟨K, hK⟩
          exact hexv ⟨K, ((hfM K).1 hK).1⟩
        rw [← M_all.card_neighborFinset_eq_degree, hemp]; simp
    have hM_edge : M_all.edgeFinset = (Finset.univ : Finset {K // K ∈ Ks.toFinset}).biUnion (fun K => (fM K).edgeFinset) := by
      ext e; induction e using Sym2.ind with | _ x y => simp [M_all]
    have hM_disj : ((Finset.univ : Finset {K // K ∈ Ks.toFinset}) : Set {K // K ∈ Ks.toFinset}).PairwiseDisjoint
        (fun K => (fM K).edgeFinset) := by
      intro K1 _ K2 _ hne; rw [Function.onFun, Finset.disjoint_left]; intro e h1 h2
      induction e using Sym2.ind with | _ x y =>
        rw [mem_edgeFinset] at h1 h2
        exact Finset.disjoint_left.mp (hKs_disj K1.1 K1.2 K2.1 K2.2 (fun h => hne (Subtype.ext h)))
          ((hfM K1).1 h1).1 ((hfM K2).1 h2).1
    have hM_card : M_all.edgeSet.ncard = (Ks.map (fun K => K.card / 2)).sum := by
      rw [← M_all.coe_edgeFinset, Set.ncard_coe_finset, hM_edge, Finset.card_biUnion hM_disj]
      have h1 : ∑ K : {K // K ∈ Ks.toFinset}, (fM K).edgeFinset.card = ∑ K ∈ Ks.toFinset, K.card / 2 := by
        rw [← Finset.sum_attach Ks.toFinset (fun K => K.card / 2)]
        refine Finset.sum_congr rfl (fun K _ => ?_)
        have heq : (fM K).edgeFinset.card = (fM K).edgeSet.ncard := by
          rw [← Set.ncard_coe_finset, (fM K).coe_edgeFinset]
        rw [heq, (hfM K).2.2]
      rw [h1, List.sum_toFinset _ hnd]
    exact le_matchingNum_of_hasMatchingOfSize ⟨M_all, hM_le, fun v => by convert hM_deg v, hM_card⟩
  let E_out := H₂.edgeFinset.filter (fun e => ¬ ∃ v ∈ V_all, v ∈ e)
  let E_bdry := H₂.edgeFinset.filter (fun e => ∃ v ∈ V_all, v ∈ e)
  have hE_part : E_bdry.card + E_out.card = H₂.edgeSet.ncard := by
    have h1 := Finset.card_filter_add_card_filter_not (s := H₂.edgeFinset) (p := fun e => ∃ v ∈ V_all, v ∈ e)
    have h2 : H₂.edgeFinset.card = H₂.edgeSet.ncard := by rw [← Set.ncard_coe_finset, H₂.coe_edgeFinset]
    change E_bdry.card + E_out.card = H₂.edgeFinset.card at h1; omega
  have hnu_ge : (Ks.map (fun K => K.card / 2)).sum + E_out.card ≤ matchingNum G := by
    obtain ⟨MK, hMKle, hMKdeg, hMKcard⟩ := hasMatchingOfSize_matchingNum (inducedOn G V_all)
    let M_out : SimpleGraph (Fin N) := SimpleGraph.fromEdgeSet (E_out : Set (Sym2 (Fin N)))
    have hMout_adj : ∀ u v, M_out.Adj u v ↔ s(u, v) ∈ E_out := fun u v => by
      simp only [M_out, fromEdgeSet_adj, Finset.mem_coe]
      exact ⟨fun h => h.1, fun h => ⟨h, H₂.ne_of_adj (mem_edgeFinset.mp (Finset.mem_filter.mp h).1)⟩⟩
    have hMout_le : M_out ≤ G := fun u v h => hH₂_le (mem_edgeFinset.mp (Finset.mem_filter.mp ((hMout_adj u v).mp h)).1)
    let M := MK ⊔ M_out
    have hMle : M ≤ G := sup_le (fun u v h => (hMKle h).2.2) hMout_le
    have hMdeg : ∀ v : Fin N, M.degree v ≤ 1 := fun v => by
      by_cases hvV : v ∈ V_all
      · have hno : ∀ w, ¬ M_out.Adj v w := fun w h =>
          (Finset.mem_filter.mp ((hMout_adj v w).mp h)).2 ⟨v, hvV, Sym2.mem_mk_left v w⟩
        have heq : M.neighborFinset v = MK.neighborFinset v := by
          ext w; rw [mem_neighborFinset, mem_neighborFinset]; simp only [M, SimpleGraph.sup_adj]
          exact ⟨fun h => h.elim id (fun h2 => absurd h2 (hno w)), Or.inl⟩
        rw [← M.card_neighborFinset_eq_degree, heq, MK.card_neighborFinset_eq_degree]; exact hMKdeg v
      · have hno : ∀ w, ¬ MK.Adj v w := fun w h => hvV (hMKle h).1
        have hsub : M.neighborFinset v ⊆ H₂.neighborFinset v := fun w hw => by
          rw [mem_neighborFinset] at hw ⊢
          rcases hw with h1 | h2
          · exact absurd h1 (hno w)
          · exact mem_edgeFinset.mp (Finset.mem_filter.mp ((hMout_adj v w).mp h2)).1
        rw [← M.card_neighborFinset_eq_degree]
        exact le_trans (Finset.card_le_card hsub) (by rw [H₂.card_neighborFinset_eq_degree]; exact hH₂_deg v)
    have hdisjE : Disjoint MK.edgeSet M_out.edgeSet := Set.disjoint_left.mpr (fun e h1 h2 => by
      induction e using Sym2.ind with | _ u v =>
        rw [mem_edgeSet] at h1 h2
        exact (Finset.mem_filter.mp ((hMout_adj u v).mp h2)).2 ⟨u, (hMKle h1).1, Sym2.mem_mk_left u v⟩)
    have hMout_e : M_out.edgeSet = (E_out : Set (Sym2 (Fin N))) := by
      ext e; induction e using Sym2.ind with | _ u v => rw [mem_edgeSet, Finset.mem_coe, hMout_adj]
    have hMe : M.edgeSet.ncard = MK.edgeSet.ncard + E_out.card := by
      rw [SimpleGraph.edgeSet_sup, Set.ncard_union_eq hdisjE (Set.toFinite _) (Set.toFinite _), hMout_e, Set.ncard_coe_finset]
    have hle := le_matchingNum_of_hasMatchingOfSize ⟨M, hMle, fun v => by convert hMdeg v, rfl⟩
    omega
  have hpick_del : ∀ (E₁ : Finset (Sym2 (Fin N))), E₁ ⊆ H₂.edgeFinset →
      ∃ U₁ : Finset (Fin N), U₁.card = E₁.card ∧ (deleteVertsEdges H₂ U₁).edgeFinset = H₂.edgeFinset \ E₁ := by
    intro E₁ hE₁
    have hex_end : ∀ e : {e // e ∈ E₁}, ∃ v : Fin N, v ∈ e.1 := fun e => by
      rcases e.1 with ⟨u, v⟩; exact ⟨u, Sym2.mem_mk_left u v⟩
    choose fv hfv using hex_end
    have hfv_inj : Function.Injective fv := fun e₁ e₂ hEq => by
      by_contra hne
      have hm1 : e₁.1 ∈ H₂.edgeSet := mem_edgeFinset.mp (hE₁ e₁.2)
      have hm2 : e₂.1 ∈ H₂.edgeSet := mem_edgeFinset.mp (hE₁ e₂.2)
      obtain ⟨w₁, hw₁⟩ := Sym2.mem_iff_exists.mp (hfv e₁)
      obtain ⟨w₂, hw₂⟩ := Sym2.mem_iff_exists.mp (hfv e₂)
      have hadj1 : H₂.Adj (fv e₁) w₁ := by rw [hw₁, mem_edgeSet] at hm1; exact hm1
      have hadj2 : H₂.Adj (fv e₁) w₂ := by rw [hw₂, ← hEq, mem_edgeSet] at hm2; exact hm2
      have hw12 : w₁ ≠ w₂ := fun h => hne (Subtype.ext (hw₁.trans (by rw [h, hEq, ← hw₂])))
      have h2le : 2 ≤ H₂.degree (fv e₁) := by
        rw [← H₂.card_neighborFinset_eq_degree]
        have hsub : ({w₁, w₂} : Finset (Fin N)) ⊆ H₂.neighborFinset (fv e₁) := by
          intro z hz; rw [mem_neighborFinset]
          rcases Finset.mem_insert.mp hz with rfl | hz2; exact hadj1; rw [Finset.mem_singleton.mp hz2]; exact hadj2
        have hle := Finset.card_le_card hsub; rw [Finset.card_pair hw12] at hle; exact hle
      have := hH₂_deg (fv e₁); omega
    let U₁ := (Finset.univ : Finset {e // e ∈ E₁}).image fv
    refine ⟨U₁, by rw [Finset.card_image_of_injective _ hfv_inj, Finset.card_univ, Fintype.card_coe], ?_⟩
    ext e; simp only [mem_edgeFinset, Finset.mem_sdiff]
    induction e using Sym2.ind with
    | _ x y =>
      simp only [mem_edgeSet, deleteVertsEdges]
      constructor
      · rintro ⟨hH, hxU, hyU⟩; refine ⟨hH, fun hE => ?_⟩
        have hmemU : fv ⟨s(x, y), hE⟩ ∈ U₁ := Finset.mem_image.mpr ⟨⟨s(x, y), hE⟩, Finset.mem_univ _, rfl⟩
        rcases Sym2.mem_iff.mp (hfv ⟨s(x, y), hE⟩) with h1 | h2
        · exact hxU (h1 ▸ hmemU)
        · exact hyU (h2 ▸ hmemU)
      · rintro ⟨hH, hnotE⟩
        have huniq : ∀ u w, H₂.Adj u w → u ∈ U₁ → s(u, w) ∈ E₁ := fun u w huw huU => by
          rcases Finset.mem_image.mp huU with ⟨e₁, _, huEq⟩
          obtain ⟨w₁, hw₁⟩ := Sym2.mem_iff_exists.mp (hfv e₁)
          have hm1 : e₁.1 ∈ H₂.edgeSet := mem_edgeFinset.mp (hE₁ e₁.2)
          have hadj1 : H₂.Adj u w₁ := by rw [hw₁, huEq, mem_edgeSet] at hm1; exact hm1
          have hww : w₁ = w := by
            by_contra hne
            have h2le : 2 ≤ H₂.degree u := by
              rw [← H₂.card_neighborFinset_eq_degree]
              have hsub : ({w₁, w} : Finset (Fin N)) ⊆ H₂.neighborFinset u := by
                intro z hz; rw [mem_neighborFinset]
                rcases Finset.mem_insert.mp hz with rfl | hz2; exact hadj1; rw [Finset.mem_singleton.mp hz2]; exact huw
              have hle := Finset.card_le_card hsub; rw [Finset.card_pair hne] at hle; exact hle
            have := hH₂_deg u; omega
          have heq : e₁.1 = s(u, w) := hw₁.trans (by rw [huEq, hww])
          exact heq ▸ e₁.2
        refine ⟨hH, fun hx => hnotE (huniq x y hH hx), fun hy => hnotE (by rw [Sym2.eq_swap]; exact huniq y x hH.symm hy)⟩
  by_cases hcase : k₁ ≤ E_out.card
  · obtain ⟨E₁, hE₁sub, hE₁card⟩ := Finset.exists_subset_card_eq hcase
    obtain ⟨U₁, hU₁card, hU₁ef⟩ := hpick_del E₁ (Subset.trans hE₁sub (Finset.filter_subset _ _))
    have hHR_nc : (deleteVertsEdges H₂ U₁).edgeSet.ncard = H₂.edgeSet.ncard - k₁ := by
      rw [← (deleteVertsEdges H₂ U₁).coe_edgeFinset, Set.ncard_coe_finset, hU₁ef,
          Finset.card_sdiff_of_subset (Subset.trans hE₁sub (Finset.filter_subset _ _)), hE₁card]
      have h2 : H₂.edgeFinset.card = H₂.edgeSet.ncard := by rw [← Set.ncard_coe_finset, H₂.coe_edgeFinset]
      omega
    have hbdry_eq : bdryEdgeCount (deleteVertsEdges H₂ U₁) V_all = E_bdry.card := by
      unfold bdryEdgeCount; rw [hU₁ef]; congr 1; ext e
      simp only [Finset.mem_filter, Finset.mem_sdiff, E_bdry]
      refine ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, fun he1 => (Finset.mem_filter.mp (hE₁sub he1)).2 h2⟩, h2⟩⟩
    exact ⟨U₁, hU₁card.trans hE₁card, by omega, Or.inl (by omega)⟩
  · have hrem : k₁ - E_out.card ≤ E_bdry.card := by omega
    obtain ⟨E₂, hE₂sub, hE₂card⟩ := Finset.exists_subset_card_eq hrem
    have hdisj12 : Disjoint E_out E₂ :=
      Finset.disjoint_left.mpr (fun e h1 h2 => (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp (hE₂sub h2)).2)
    let E₁ := E_out ∪ E₂
    have hE₁sub : E₁ ⊆ H₂.edgeFinset := Finset.union_subset (Finset.filter_subset _ _) (Subset.trans hE₂sub (Finset.filter_subset _ _))
    have hE₁card : E₁.card = k₁ := by rw [Finset.card_union_of_disjoint hdisj12, hE₂card]; omega
    obtain ⟨U₁, hU₁card, hU₁ef⟩ := hpick_del E₁ hE₁sub
    have hHR_nc : (deleteVertsEdges H₂ U₁).edgeSet.ncard = H₂.edgeSet.ncard - k₁ := by
      rw [← (deleteVertsEdges H₂ U₁).coe_edgeFinset, Set.ncard_coe_finset, hU₁ef,
          Finset.card_sdiff_of_subset hE₁sub, hE₁card]
      have h2 : H₂.edgeFinset.card = H₂.edgeSet.ncard := by rw [← Set.ncard_coe_finset, H₂.coe_edgeFinset]
      omega
    have hbdry_all : bdryEdgeCount (deleteVertsEdges H₂ U₁) V_all = (deleteVertsEdges H₂ U₁).edgeSet.ncard := by
      unfold bdryEdgeCount; rw [← (deleteVertsEdges H₂ U₁).coe_edgeFinset, Set.ncard_coe_finset]
      congr 1; rw [Finset.filter_eq_self]
      intro e he; rw [hU₁ef] at he; rcases Finset.mem_sdiff.mp he with ⟨heH, hnotE1⟩
      by_contra hno; exact hnotE1 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heH, hno⟩))
    exact ⟨U₁, hU₁card.trans hE₁card, by omega, Or.inr hbdry_all⟩
end Erdos561
end Mod76
section Mod77
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
abbrev IH_shift_k0 (L_bound : ℕ) : Prop :=
  IH_shift_le 0 L_bound
theorem step2_close_of_nu_ge_lenFam {N : ℕ} {G : SimpleGraph (Fin N)}
    {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F) (hG : ArrowsFam G F)
    (hmatch : lenFam F ≤ matchingNum G) :
    targetLFam F ≤ G.edgeSet.ncard := by
  rw [targetLFam_eq_sum_layerW hF]
  by_cases h0 : ellFam F 2 = 0
  · rw [h0]; simp
  · have hge1 : 1 ≤ ellFam F 2 := by omega
    have hsplit : Finset.Icc 1 (ellFam F 2) = insert 1 (Finset.Icc 2 (ellFam F 2)) := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h1 := layerW_one_le_lenFam F
    have h2 := arrowsFam_nu_add_sum_layerW_le_edges hF hG (ellFam F 2)
    omega
theorem shiftFam_k0_edge_lower_bound_of_step3
    (hStep3 : ∀ (L_bound : ℕ), IH_shift_k0 L_bound →
      ∀ {N D : ℕ}, 3 ≤ D → ∀ {G : SimpleGraph (Fin N)}
        {n m : List ℕ}, IsValidSeq n → IsValidSeq m →
        ∀ {d : ℕ} {S : Finset ℕ}, (∀ x ∈ S, x ≤ d) →
        ArrowsFam G (shiftFam n m d S 0) →
        ellFam (shiftFam n m d S 0) 2 = D + 1 →
        targetLFam (shiftFam n m d S 0) = L_bound →
        (∀ v : Fin N, G.degree v ≤ D) →
        matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1 →
        targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard) :
    ∀ {N : ℕ} {G : SimpleGraph (Fin N)} {n m : List ℕ} {d : ℕ} {S : Finset ℕ},
      IsValidSeq n → IsValidSeq m → (∀ x ∈ S, x ≤ d) →
      ArrowsFam G (shiftFam n m d S 0) →
      targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  suffices hmain : ∀ (L_bound : ℕ) {N : ℕ} {G : SimpleGraph (Fin N)}
      {n m : List ℕ} {d : ℕ} {S : Finset ℕ},
      IsValidSeq n → IsValidSeq m → (∀ x ∈ S, x ≤ d) →
      ArrowsFam G (shiftFam n m d S 0) →
      targetLFam (shiftFam n m d S 0) = L_bound →
      targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard from
    fun {N G n m d S} hn hm hS hG => hmain _ hn hm hS hG rfl
  intro L_bound
  induction L_bound using Nat.strong_induction_on with
  | ind L_bound ih =>
    intro N G n m d S hn hm hS hG hL
    have hIH : IH_shift_k0 L_bound := fun {N' G' n' m' d' k' S'} hk0 hn' hm' hS' hG' hlt => by
      have hk_eq : k' = 0 := Nat.le_zero.mp hk0
      subst hk_eq
      exact ih _ hlt hn' hm' hS' hG' rfl
    set F := shiftFam n m d S 0
    have hF : IsValidFam F := isValidFam_shiftFam hn hm d S 0
    by_cases hle1 : ellFam F 2 ≤ 1
    · exact base_ell2_le_one hF hG hle1
    have hne : F.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : ellFam F 2 = 0 := by simp [hemp, ellFam]
      omega
    by_cases hdeg : ∃ v : Fin N, ellFam F 2 ≤ G.degree v
    · obtain ⟨v, hv⟩ := hdeg
      let S' := S ∪ S.image (· + 1)
      have hS' : ∀ x ∈ S', x ≤ d + 1 := fun x hx => by
        rcases Finset.mem_union.mp hx with h1 | h2
        · have := hS x h1; omega
        · rcases Finset.mem_image.mp h2 with ⟨y, hy, rfl⟩; have := hS y hy; omega
      have hArr1 : ArrowsFam (deleteVertexEdges G v) (shiftFam n m (d + 1) S' 0) := by
        rw [← step1Fam_shiftFam hn hm hS]; exact arrowsFam_deleteVertexEdges_step1 hF hG v
      have hT1 : ellFam F 2 + targetLFam (shiftFam n m (d + 1) S' 0) = targetLFam F := by
        rw [← step1Fam_shiftFam hn hm hS]; exact targetLFam_step1Fam hF hne
      have hih1 := hIH le_rfl hn hm hS' hArr1 (by omega)
      have he1 := edgeSet_ncard_eq_degree_add_deleteVertexEdges G v
      omega
    push Not at hdeg
    by_cases heq2 : ellFam F 2 = 2
    · exact absurd (base_ell2_eq_two_deg_le_one hF hG heq2 (fun v => by have := hdeg v; omega)) False.elim
    by_cases heq3 : ellFam F 2 = 3
    · exact base_ell2_eq_three_shiftFam hn hm hS hG heq3 (fun v => by have := hdeg v; omega)
    set D := ellFam F 2 - 1
    have hD : 3 ≤ D := by omega
    have hellD : ellFam F 2 = D + 1 := by omega
    by_cases hmatch : lenFam F ≤ matchingNum G
    · exact step2_close_of_nu_ge_lenFam hF hG hmatch
    exact hStep3 L_bound hIH hD hn hm hS hG hellD hL
      (fun v => by have := hdeg v; omega) (by dsimp only [F] at hmatch; omega)
theorem shiftFam_vd_shift_close_of_wtop_le {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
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
    (hshift : (∀ K ∈ Ks, K.card / 2 ≤ X.card + 1) ∨
      (∃ K₁ ∈ Ks, 2 * (K₁.card / 2) ≤ (Ks.map (fun K => K.card / 2)).sum + X.card + 1 ∧
        ∀ K ∈ Ks, K ≠ K₁ → K.card / 2 ≤ X.card + 1)) :
    targetLFam (shiftFam n m d S k) ≤ G.edgeSet.ncard := by
  exact shiftFam_close_of_full_effective_shifts hD hn hm hS hG hell hIH Ks hnd hdisj hKne hcomp
    he_del hWtop_le X he_X (by dsimp only; rw [achievableSet_eq_range_of_hshift Ks hnd X hshift])
theorem shiftFam_vd_shift_close_le {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S k))
    (hell : ellFam (shiftFam n m d S k) 2 = D + 1)
    (hIH : IH_shift_le k (targetLFam (shiftFam n m d S k)))
    (hW_tau : layerW (shiftFam n m d S k) (D + 1) ≤ tauAB G 1 (D - 1))
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint) (hKne : Ks ≠ [])
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (he_tau : D * tauAB G 1 (D - 1) ≤ 2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (X : Finset (Fin N))
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hshift : (∀ K ∈ Ks, K.card / 2 ≤ X.card + 1) ∨
      (∃ K₁ ∈ Ks, 2 * (K₁.card / 2) ≤ (Ks.map (fun K => K.card / 2)).sum + X.card + 1 ∧
        ∀ K ∈ Ks, K ≠ K₁ → K.card / 2 ≤ X.card + 1)) :
    targetLFam (shiftFam n m d S k) ≤ G.edgeSet.ncard := by
  apply shiftFam_vd_shift_close_of_wtop_le hD hn hm hS hG hell hIH Ks hnd hdisj hKne hcomp
    he_del _ X he_X hshift
  have upper := (Nat.mul_le_mul_left D hW_tau).trans he_tau
  have lower := Nat.mul_le_mul_right (layerW (shiftFam n m d S k) (D+1)) (show 2 ≤ D by omega)
  omega
end Erdos561
end Mod77
section Mod78
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma layerW_le_tauAB_of_arrowsFam {N : ℕ} {H : SimpleGraph (Fin N)}
    {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F) (hH : ArrowsFam H F)
    {h : ℕ} (hh : 2 ≤ h) :
    (hpos : 1 ≤ layerW F h) →
    ∃ α β, α + β = h - 1 ∧ layerW F h ≤ tauAB H α β :=
  fun _ => exists_tauAB_ge_layerW hF hH hh
lemma arrowsFam_shiftFam_deleteVertsEdges {N : ℕ} {H : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d k : ℕ}
    {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (hH : ArrowsFam H (shiftFam n m d S k)) (U : Finset (Fin N)) :
    ArrowsFam (deleteVertsEdges H U)
      (shiftFam n m (d + U.card) (finsetAdd S (Finset.range (U.card + 1))) k) := by
  have h1 := arrowsFam_shiftFam_of_oddDegD_extract hn hm hS hH [] List.nodup_nil
    List.Pairwise.nil U
  have hdel : delIntEdgesList H [] = H := rfl
  have hach : achievableSet ([] : List (Finset (Fin N))) U = Finset.range (U.card + 1) := by
    ext w
    rw [mem_achievableSet_iff, Finset.mem_range]
    constructor
    · rintro ⟨Ks_R, hsub, r₁, hr₁, rfl⟩
      have hKs0 : Ks_R = ∅ := Finset.subset_empty.mp (by simpa using hsub)
      subst hKs0; simp; omega
    · intro hw
      exact ⟨∅, Finset.empty_subset _, w, by omega, by simp⟩
  simpa only [hdel, List.map_nil, List.sum_nil, zero_add, hach] using h1
lemma targetLFam_shiftFam_full_shift_le {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d k : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d) (Δ : ℕ) :
    targetLFam (shiftFam n m (d + Δ) (finsetAdd S (Finset.range (Δ + 1))) k) ≤
      targetLFam (shiftFam n m d S k) := by
  rw [targetLFam_shiftFam_full_shift hn hm d k hS Δ]
  have hF := isValidFam_shiftFam hn hm d S k
  rw [targetLFam_eq_sum_layerW hF]
  exact Finset.sum_le_sum (fun h _ => Nat.sub_le _ _)
lemma finsetAdd_range_le {d Δ : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d) :
    ∀ z ∈ finsetAdd S (Finset.range (Δ + 1)), z ≤ d + Δ := by
  intro z hz
  rcases mem_finsetAdd_iff.mp hz with ⟨x, hx, w, hw, rfl⟩
  have := hS x hx; have := Finset.mem_range.mp hw; omega
theorem golden_peel_tauAB {N D L_bound : ℕ} {H : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d' k : ℕ}
    {S' : Finset ℕ} (hS' : ∀ x ∈ S', x ≤ d')
    (hH : ArrowsFam H (shiftFam n m d' S' k))
    (hIH : IH_shift_le k L_bound)
    (hLlt : targetLFam (shiftFam n m d' S' k) < L_bound)
    (A : Finset ℕ) (hA_sub : A ⊆ Finset.Icc 1 D)
    {h_star α' β' : ℕ} (hh2 : 2 ≤ h_star) (hA_card : A.card ≤ h_star - 1)
    (hαβ : α' + β' = h_star - 1) :
    (∑ h ∈ A, layerW (shiftFam n m d' S' k) h) +
      (h_star - 1 - A.card) * tauAB H α' β' ≤ H.edgeSet.ncard := by
  set F' := shiftFam n m d' S' k
  obtain ⟨U, hUdeg, _, he_U⟩ := greedy_deg_extract H (h_star - 1) (by omega)
  have hcol : HasABColoring (deleteVertsEdges H U) α' β' :=
    hasABColoring_of_deg_lt_add (fun v => by have := hUdeg v; omega)
  have htau_le : tauAB H α' β' ≤ U.card := tauAB_le_of_coloring hcol
  set F'' := shiftFam n m (d' + U.card) (finsetAdd S' (Finset.range (U.card + 1))) k
  have hArr'' : ArrowsFam (deleteVertsEdges H U) F'' :=
    arrowsFam_shiftFam_deleteVertsEdges hn hm hS' hH U
  have hS'' : ∀ z ∈ finsetAdd S' (Finset.range (U.card + 1)), z ≤ d' + U.card :=
    finsetAdd_range_le hS'
  have hL''_lt : targetLFam F'' < L_bound :=
    lt_of_le_of_lt (targetLFam_shiftFam_full_shift_le hn hm hS' U.card) hLlt
  have he_rem : targetLFam F'' ≤ (deleteVertsEdges H U).edgeSet.ncard :=
    hIH le_rfl hn hm hS'' hArr'' hL''_lt
  have hL''_eq : targetLFam F'' = ∑ h ∈ Finset.Icc 1 (ellFam F' 2), (layerW F' h - U.card) :=
    targetLFam_shiftFam_full_shift hn hm d' k hS' U.card
  set A₁ := A.filter (fun h => h ≤ ellFam F' 2)
  have hA₁_sub_A : A₁ ⊆ A := Finset.filter_subset ..
  have hA₁_sub_I : A₁ ⊆ Finset.Icc 1 (ellFam F' 2) := fun h hh => by
    rw [Finset.mem_filter] at hh
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hA_sub hh.1)).1, hh.2⟩
  have hsum_A_eq : ∑ h ∈ A, layerW F' h = ∑ h ∈ A₁, layerW F' h := by
    rw [Finset.sum_subset hA₁_sub_A]
    intro h hh hnot
    have hgt : ellFam F' 2 < h := by
      by_contra hle; push Not at hle
      exact hnot (Finset.mem_filter.mpr ⟨hh, hle⟩)
    exact layerW_eq_zero_of_ellFam_lt (isValidFam_shiftFam hn hm d' S' k) hgt
  have hsum_A₁_le : ∑ h ∈ A₁, layerW F' h ≤ A₁.card * U.card + targetLFam F'' := by
    calc ∑ h ∈ A₁, layerW F' h
        ≤ ∑ h ∈ A₁, (U.card + (layerW F' h - U.card)) :=
          Finset.sum_le_sum (fun _ _ => by omega)
      _ = A₁.card * U.card + ∑ h ∈ A₁, (layerW F' h - U.card) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      _ ≤ A₁.card * U.card + ∑ h ∈ Finset.Icc 1 (ellFam F' 2), (layerW F' h - U.card) := by
          exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset hA₁_sub_I) _
      _ = A₁.card * U.card + targetLFam F'' := by rw [hL''_eq]
  have hA₁_card_le : A₁.card ≤ A.card := Finset.card_le_card hA₁_sub_A
  have hmul1 : A₁.card * U.card ≤ A.card * U.card := Nat.mul_le_mul_right _ hA₁_card_le
  have hmul2 : (h_star - 1 - A.card) * tauAB H α' β' ≤ (h_star - 1 - A.card) * U.card :=
    Nat.mul_le_mul_left _ htau_le
  have hadd_mul : A.card * U.card + (h_star - 1 - A.card) * U.card = (h_star - 1) * U.card := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hA_card]
  omega
end Erdos561
end Mod78
section Mod79
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma layerW_shiftFam_drop1_le {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d k : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d) (h : ℕ) (hh : 1 ≤ h) :
    layerW (shiftFam n m d S k) h ≤
      1 + layerW (shiftFam n m (d + 1) (finsetAdd S (Finset.range 2)) k) h := by
  rw [layerW_shiftFam_full_shift hn hm hS 1 hh]
  omega
lemma hasABColoring_zeroOffset {N α β : ℕ} {G : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, G.degree v ≤ α + β)
    (hzo : α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) :
    HasABColoring G α β := by
  rcases hzo with rfl | rfl | ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
  · exact hasABColoring_zero_left (fun v => by have := hdeg v; omega)
  · exact hasABColoring_zero_right (fun v => by have := hdeg v; omega)
  · have hcol := hasABColoring_even_even G p q (fun v => by have := hdeg v; omega)
    have hα : 2 * p = α := by omega
    have hβ : 2 * q = β := by omega
    rwa [hα, hβ] at hcol
private lemma tauAB_sum_delete_max {N : ℕ} (G : SimpleGraph (Fin N)) (v : Fin N)
    (l u offset : ℕ) (a b : ℕ → ℕ)
    (vanishes : ∀ h ∈ Icc l u, G.degree v + offset < h → tauAB G (a h) (b h) = 0) :
    ∑ h ∈ Icc l u, tauAB G (a h) (b h) ≤
      (∑ h ∈ Icc l u, tauAB (deleteVertexEdges G v) (a h) (b h)) +
        (min u (G.degree v + offset) + 1 - l) := by
  have step (h) (hh : h ∈ Icc l u) : tauAB G (a h) (b h) ≤
      tauAB (deleteVertexEdges G v) (a h) (b h) + (if h ≤ G.degree v + offset then 1 else 0) := by
    split_ifs with fits
    · exact tauAB_le_deleteVertexEdges_succ G v _ _
    · rw [vanishes h hh (Nat.lt_of_not_ge fits)]
      exact Nat.zero_le _
  have bound := Finset.sum_le_sum step
  have cut : (Icc l u).filter (fun h => h ≤ G.degree v + offset) = Icc l (min u (G.degree v + offset)) := by
    ext h
    simp only [mem_filter, mem_Icc, le_min_iff]
    tauto
  simpa only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, cut, Nat.card_Icc] using bound
private lemma sum_split_deleteVertex_le {N : ℕ} (G : SimpleGraph (Fin N)) (v : Fin N) (caps : List (ℕ × ℕ)) :
    (caps.map (fun p => tauAB G p.1 p.2)).sum ≤
      (caps.map (fun p => tauAB (deleteVertexEdges G v) p.1 p.2)).sum + caps.length := by
  induction caps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := tauAB_le_deleteVertexEdges_succ G v p.1 p.2
    omega
theorem degree_peel_with_tail {N D M q s slack L k : ℕ} {n m : List ℕ}
    (hn : IsValidSeq n) (hm : IsValidSeq m)
    (A : Finset ℕ) (hA : ∀ h ∈ A, 1 ≤ h) (caps : List (ℕ × ℕ))
    (count : A.card + caps.length = q) (lower : M ≤ q) (upper : q ≤ M + 1)
    (gap : s ≤ D → q + 1 ≤ s) (a b : ℕ → ℕ)
    (mid : ∀ h ∈ Icc (q + 1) (s - 1), a h + b h = h - 1 ∧
      (a h = 0 ∨ b h = 0 ∨ (Even (a h) ∧ Even (b h))))
    (hi : ∀ h ∈ Icc (s + 1) D, a h + b h = h - 1)
    (base : ∀ (G : SimpleGraph (Fin N)) d S, (∀ v, G.degree v ≤ M) → (∀ x ∈ S, x ≤ d) →
      ArrowsFam G (shiftFam n m d S k) → targetLFam (shiftFam n m d S k) < L →
      (∑ h ∈ A, layerW (shiftFam n m d S k) h) + (caps.map (fun p => tauAB G p.1 p.2)).sum ≤
        G.edgeSet.ncard + slack)
    {H : SimpleGraph (Fin N)} {d : ℕ} {S : Finset ℕ} (hs : ∀ x ∈ S, x ≤ d)
    (arr : ArrowsFam H (shiftFam n m d S k)) (small : targetLFam (shiftFam n m d S k) < L) :
    (∑ h ∈ A, layerW (shiftFam n m d S k) h) + (caps.map (fun p => tauAB H p.1 p.2)).sum +
      (∑ h ∈ Icc (q + 1) (s - 1), tauAB H (a h) (b h)) +
      (∑ h ∈ Icc (s + 1) D, tauAB H (a h) (b h)) ≤ H.edgeSet.ncard + slack := by
  generalize he : H.edgeSet.ncard = e
  induction e using Nat.strong_induction_on generalizing H d S with
  | ind e ih =>
    have mid_zero {h t : ℕ} (hh : h ∈ Icc (q + 1) (s - 1)) (deg : ∀ v, H.degree v ≤ t) (lt : t < h) :
        tauAB H (a h) (b h) = 0 := by
      obtain ⟨sum, zo⟩ := mid h hh
      exact tauAB_eq_zero_of_hasABColoring (hasABColoring_zeroOffset
        (fun v => (deg v).trans (by omega)) zo)
    have hi_zero {h t : ℕ} (hh : h ∈ Icc (s + 1) D) (deg : ∀ v, H.degree v ≤ t) (lt : t + 1 < h) :
        tauAB H (a h) (b h) = 0 := by
      have sum := hi h hh
      exact tauAB_eq_zero_of_hasABColoring (hasABColoring_of_deg_lt_add
        (fun v => (deg v).trans_lt (by omega)))
    by_cases bounded : ∀ v, H.degree v ≤ M
    · have low0 := Finset.sum_eq_zero (s := Icc (q + 1) (s - 1)) (fun h hh =>
        mid_zero hh bounded (by have := (mem_Icc.mp hh).1; omega))
      have high0 := Finset.sum_eq_zero (s := Icc (s + 1) D) (fun h hh =>
        hi_zero hh bounded (by have ⟨h1, h2⟩ := mem_Icc.mp hh; have := gap (by omega); omega))
      rw [low0, high0, Nat.add_zero, Nat.add_zero, ← he]
      exact base H d S bounded hs arr small
    · obtain ⟨w, hw⟩ := not_forall.mp bounded
      obtain ⟨v, _, maxv⟩ := Finset.exists_max_image univ (fun u => H.degree u) ⟨w, mem_univ _⟩
      have deg (u) : H.degree u ≤ H.degree v := maxv u (mem_univ _)
      have large : M < H.degree v := (Nat.lt_of_not_ge hw).trans_le (deg w)
      let H' := deleteVertexEdges H v
      let S' := finsetAdd S (range 2)
      have edges : H.edgeSet.ncard = H.degree v + H'.edgeSet.ncard :=
        edgeSet_ncard_eq_degree_add_deleteVertexEdges H v
      have single : deleteVertsEdges H {v} = H' := by ext x y; simp [deleteVertsEdges, H', deleteVertexEdges]
      have arr' : ArrowsFam H' (shiftFam n m (d + 1) S' k) := by
        simpa only [Finset.card_singleton, single] using arrowsFam_shiftFam_deleteVertsEdges hn hm hs arr {v}
      have smaller := ih H'.edgeSet.ncard (by omega) (S := S') (finsetAdd_range_le (Δ := 1) hs) arr'
        ((targetLFam_shiftFam_full_shift_le hn hm hs 1).trans_lt small) rfl
      have widths : ∑ h ∈ A, layerW (shiftFam n m d S k) h ≤
          A.card + ∑ h ∈ A, layerW (shiftFam n m (d + 1) S' k) h := by
        simpa only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.mul_one, Nat.cast_id] using
          (Finset.sum_le_sum (fun h hh => layerW_shiftFam_drop1_le (k := k) hn hm hs h (hA h hh)))
      have fixed := sum_split_deleteVertex_le H v caps
      have mid_drop := tauAB_sum_delete_max H v (q + 1) (s - 1) 0 a b
        (fun _ hh lt => mid_zero hh deg (by simpa using lt))
      have hi_drop := tauAB_sum_delete_max H v (s + 1) D 1 a b
        (fun _ hh lt => hi_zero hh deg lt)
      have slots : q + (min (s - 1) (H.degree v + 0) + 1 - (q + 1)) +
          (min D (H.degree v + 1) + 1 - (s + 1)) ≤ H.degree v := by
        by_cases s ≤ D <;> omega
      dsimp only [H'] at smaller edges
      linarith only [widths, fixed, mid_drop, hi_drop, smaller, slots, count, edges, he]
theorem degree_peel_sum_skip_one {N D M s L_bound : ℕ} :
    (hM1 : 1 ≤ M) → (hMs : M + 1 ≤ s) → (_hsD : s ≤ D) →
    {H : SimpleGraph (Fin N)} →
    {n m : List ℕ} → (hn : IsValidSeq n) → (hm : IsValidSeq m) → {d' k : ℕ} →
    {S' : Finset ℕ} → (hS' : ∀ x ∈ S', x ≤ d') →
    (hH : ArrowsFam H (shiftFam n m d' S' k)) →
    (hIH : IH_shift_le k L_bound) →
    (hLlt : targetLFam (shiftFam n m d' S' k) < L_bound) →
    (αf βf : ℕ → ℕ) →
    (hzo : ∀ h ∈ Finset.Icc (M + 1) (s - 1),
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h)))) →
    (hhi : ∀ h ∈ Finset.Icc (s + 1) D, αf h + βf h = h - 1) →
    (∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d' S' k) h) +
      (∑ h ∈ Finset.Icc (M + 1) (s - 1), tauAB H (αf h) (βf h)) +
      (∑ h ∈ Finset.Icc (s + 1) D, tauAB H (αf h) (βf h)) ≤ H.edgeSet.ncard := by
  intro _ hMs _ H n m hn hm d' k S' hS' hH hIH hLlt αf βf hzo hhi
  have bound := degree_peel_with_tail (M := M) (q := M) (slack := 0) hn hm
    (Icc 1 M) (fun _ hh => (mem_Icc.mp hh).1) [] (by simp [Nat.card_Icc]) le_rfl
    (Nat.le_succ M) (fun _ => hMs) αf βf hzo hhi
    (fun G d S _ hs arr small => by
      simpa using (sum_layerW_Icc_le_targetLFam (isValidFam_shiftFam hn hm d S k) M).trans
        (hIH le_rfl hn hm hs arr small)) hS' hH hLlt
  simpa using bound
theorem degree_peel_sum_tauAB {N D L_bound : ℕ} {H : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d' k : ℕ}
    {S' : Finset ℕ} (hS' : ∀ x ∈ S', x ≤ d')
    (hH : ArrowsFam H (shiftFam n m d' S' k))
    (hIH : IH_shift_le k L_bound)
    (hLlt : targetLFam (shiftFam n m d' S' k) < L_bound)
    {M : ℕ} (hM1 : 1 ≤ M) (_hMD : M + 1 ≤ D) (αf βf : ℕ → ℕ)
    (hsum : ∀ h ∈ Finset.Icc (M + 2) D, αf h + βf h = h - 1) :
    (∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d' S' k) h) +
      ∑ h ∈ Finset.Icc (M + 2) D, tauAB H (αf h) (βf h) ≤ H.edgeSet.ncard := by
  have bound := degree_peel_sum_skip_one hM1 (s := M + 1) le_rfl _hMD hn hm hS' hH hIH hLlt
    αf βf (by simp) hsum
  simpa using bound
end Erdos561
end Mod79
section Mod80
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
theorem degree_peel_sum_zeroOffset {N D M L_bound : ℕ}
    (hM1 : 1 ≤ M) (_hMD : M ≤ D)
    {H : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d' k : ℕ}
    {S' : Finset ℕ} (hS' : ∀ x ∈ S', x ≤ d')
    (hH : ArrowsFam H (shiftFam n m d' S' k))
    (hIH : IH_shift_le k L_bound)
    (hLlt : targetLFam (shiftFam n m d' S' k) < L_bound)
    (αf βf : ℕ → ℕ)
    (hspec : ∀ h ∈ Finset.Icc (M + 1) D,
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h)))) :
    (∑ h ∈ Finset.Icc 1 M, layerW (shiftFam n m d' S' k) h) +
      ∑ h ∈ Finset.Icc (M + 1) D, tauAB H (αf h) (βf h) ≤ H.edgeSet.ncard := by
  have bound := degree_peel_sum_skip_one (D := D + 1) (s := D + 1) hM1 (by omega) le_rfl
    hn hm hS' hH hIH hLlt αf βf (by simpa using hspec) (by simp)
  simpa using bound
lemma caseII_countGe_dropSeqIter (l : List ℕ) (c u : ℕ) (hu : 1 ≤ u) :
    countGe (dropSeqIter l c) u = countGe l (u + c) :=
  countGe_dropSeqIter l c u hu
lemma layerW_shiftFam_k_eq {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d k : ℕ} {S : Finset ℕ} {h : ℕ} (hh : 1 ≤ h) :
    layerW (shiftFam n m d S k) h = layerW (shiftFam n m d S 0) (h + k) := by
  induction k generalizing h with
  | zero => simp
  | succ k ih =>
    rw [← step2Fam_shiftFam, layerW_step2Fam (isValidFam_shiftFam hn hm d S k) hh,
      ih (by omega : 1 ≤ h + 1)]
    congr 1
    omega
end Erdos561
end Mod80
section Mod81
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
def excessAbove (b : List ℕ) (M : ℕ) : ℕ :=
  (b.map (fun x => x - M)).sum
lemma excessAbove_one_eq_excessSum (b : List ℕ) : excessAbove b 1 = excessSum b := by
  unfold excessAbove excessSum
  rw [← List.sum_ofFn]; congr 1
  apply List.ext_getElem <;> simp
lemma excessAbove_eq_sum_countGe (b : List ℕ) (M D : ℕ) (hmax : ∀ x ∈ b, x ≤ D) :
    excessAbove b M = ∑ h ∈ Finset.Icc (M + 1) D, countGe b h := by
  induction b with
  | nil => simp [excessAbove, countGe]
  | cons x xs ih =>
    have hx : x ≤ D := hmax x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => hmax y (List.mem_cons_of_mem _ hy))
    simp only [excessAbove, List.map_cons, List.sum_cons] at hxs ⊢
    have hstep : ∀ h, countGe (x :: xs) h = (if h ≤ x then 1 else 0) + countGe xs h := fun h => by
      by_cases hle : h ≤ x <;> simp [countGe, hle, Nat.add_comm]
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, ← hxs]
    have hcard : ∑ h ∈ Finset.Icc (M + 1) D, (if h ≤ x then 1 else 0) = x - M := by
      rw [Finset.sum_boole, Nat.cast_id]
      have heq : (Finset.Icc (M + 1) D).filter (fun h => h ≤ x) = Finset.Icc (M + 1) x := by
        ext h; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [heq, Nat.card_Icc]; omega
    omega
def StarExcessLe {N : ℕ} (H : SimpleGraph (Fin N)) (M E_Z : ℕ) : Prop :=
  ∀ {s : ℕ} (ctr : Fin s → Fin N) (leaves : Fin s → Finset (Fin N)),
    (∀ i, ctr i ∉ leaves i) →
    (∀ i j, i ≠ j → Disjoint (insert (ctr i) (leaves i)) (insert (ctr j) (leaves j))) →
    (∀ i, ∀ w ∈ leaves i, H.Adj (ctr i) w) →
    ∑ i : Fin s, ((leaves i).card - M) ≤ E_Z
theorem peel_deg_gt_M_bounded {N D M : ℕ} (hM1 : 1 ≤ M) (H : SimpleGraph (Fin N)) (lim : ℕ) :
    ∃ (Z : Finset (Fin N)) (E_Z : ℕ),
      Z.card ≤ lim ∧
      (Z.card = lim ∨ ∀ v : Fin N, (deleteVertsEdges H Z).degree v ≤ M) ∧
      Z.card ≤ E_Z ∧
      (deleteVertsEdges H Z).edgeSet.ncard + M * Z.card + E_Z = H.edgeSet.ncard ∧
      (∑ h ∈ Finset.Icc (M + 1) D, tauAB H 0 (h - 1)) ≤
        E_Z + ∑ h ∈ Finset.Icc (M + 1) D, tauAB (deleteVertsEdges H Z) 0 (h - 1) ∧
      (∑ h ∈ Finset.Icc (M + 1) D, tauAB H (h - 1) 0) ≤
        E_Z + ∑ h ∈ Finset.Icc (M + 1) D, tauAB (deleteVertsEdges H Z) (h - 1) 0 ∧
      (∀ {s : ℕ} (ctr : Fin s → Fin N) (leaves : Fin s → Finset (Fin N)),
        (∀ i, ctr i ∉ leaves i) →
        (∀ i j, i ≠ j → Disjoint (insert (ctr i) (leaves i)) (insert (ctr j) (leaves j))) →
        (∀ i, ∀ w ∈ leaves i, H.Adj (ctr i) w) →
        (∀ i, ∀ w ∈ leaves i, ¬ (deleteVertsEdges H Z).Adj (ctr i) w → True) →
        (∀ v : Fin N, (deleteVertsEdges H Z).degree v ≤ M) →
        ∑ i : Fin s, ((leaves i).card - M) ≤ E_Z) := by
  suffices hmain : ∀ e : ℕ, ∀ (G : SimpleGraph (Fin N)), G.edgeSet.ncard = e → ∀ lim : ℕ,
      ∃ (Z : Finset (Fin N)) (E_Z : ℕ),
        Z.card ≤ lim ∧
        (Z.card = lim ∨ ∀ v : Fin N, (deleteVertsEdges G Z).degree v ≤ M) ∧
        (∀ v ∈ Z, 1 ≤ G.degree v) ∧
        Z.card ≤ E_Z ∧
        (deleteVertsEdges G Z).edgeSet.ncard + M * Z.card + E_Z = G.edgeSet.ncard ∧
        (∑ h ∈ Finset.Icc (M + 1) D, tauAB G 0 (h - 1)) ≤
          E_Z + ∑ h ∈ Finset.Icc (M + 1) D, tauAB (deleteVertsEdges G Z) 0 (h - 1) ∧
        (∑ h ∈ Finset.Icc (M + 1) D, tauAB G (h - 1) 0) ≤
          E_Z + ∑ h ∈ Finset.Icc (M + 1) D, tauAB (deleteVertsEdges G Z) (h - 1) 0 ∧
        ((∀ v : Fin N, (deleteVertsEdges G Z).degree v ≤ M) → StarExcessLe G M E_Z) by
    obtain ⟨Z, E_Z, h1, h2, _, h3, h4, h5, h6, h7⟩ := hmain H.edgeSet.ncard H rfl lim
    exact ⟨Z, E_Z, h1, h2, h3, h4, h5, h6, fun ctr leaves hc hd ha _ hdeg => h7 hdeg ctr leaves hc hd ha⟩
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
    intro G he lim
    by_cases hlim0 : lim = 0
    · have hEq : deleteVertsEdges G ∅ = G := by ext x y; simp [deleteVertsEdges]
      refine ⟨∅, 0, by simp, Or.inl (by simp [hlim0]), by simp, by simp,
        by rw [hEq]; simp, by rw [hEq]; simp, by rw [hEq]; simp, ?_⟩
      intro hdeg s ctr leaves _ _ hadj
      rw [hEq] at hdeg
      have h0 : ∀ i : Fin s, (leaves i).card - M = 0 := fun i => by
        have hsub : leaves i ⊆ G.neighborFinset (ctr i) := fun w hw => (mem_neighborFinset ..).mpr (hadj i w hw)
        have hc := Finset.card_le_card hsub
        rw [G.card_neighborFinset_eq_degree] at hc
        have := hdeg (ctr i); omega
      simp [h0]
    · by_cases hdegM : ∀ v : Fin N, G.degree v ≤ M
      · have hEq : deleteVertsEdges G ∅ = G := by ext x y; simp [deleteVertsEdges]
        refine ⟨∅, 0, by simp, Or.inr (by rw [hEq]; exact hdegM),
          by simp, by simp, by rw [hEq]; simp, by rw [hEq]; simp, by rw [hEq]; simp, ?_⟩
        intro _ s ctr leaves _ _ hadj
        have h0 : ∀ i : Fin s, (leaves i).card - M = 0 := fun i => by
          have hsub : leaves i ⊆ G.neighborFinset (ctr i) := fun w hw => (mem_neighborFinset ..).mpr (hadj i w hw)
          have hc := Finset.card_le_card hsub
          rw [G.card_neighborFinset_eq_degree] at hc
          have := hdegM (ctr i); omega
        simp [h0]
      · push Not at hdegM
        obtain ⟨v₀, hv₀⟩ := hdegM
        have huniv : (Finset.univ : Finset (Fin N)).Nonempty := ⟨v₀, Finset.mem_univ v₀⟩
        obtain ⟨v, _, hvmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin N)) (fun u => G.degree u) huniv
        have hdv : M + 1 ≤ G.degree v := lt_of_lt_of_le hv₀ (hvmax v₀ (Finset.mem_univ v₀))
        let G₁ := deleteVertexEdges G v
        have he_eq : G.edgeSet.ncard = G.degree v + G₁.edgeSet.ncard :=
          edgeSet_ncard_eq_degree_add_deleteVertexEdges G v
        have he_lt : G₁.edgeSet.ncard < e := by omega
        obtain ⟨Z', E', hZ'lim, hZ'stop, hZ'pos, hZ'leE, he1, htauB1, htauR1, hex1⟩ :=
          ih G₁.edgeSet.ncard he_lt G₁ rfl (lim - 1)
        have hv_notZ' : v ∉ Z' := fun hvZ => by
          have h1 := hZ'pos v hvZ
          have h0 : G₁.degree v = 0 := by
            rw [← G₁.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro w hw; rw [mem_neighborFinset] at hw; exact hw.2.1 rfl
          omega
        have hdel_eq : deleteVertsEdges G (insert v Z') = deleteVertsEdges G₁ Z' := by
          ext x y
          simp only [deleteVertsEdges, deleteVertexEdges, Finset.mem_insert, not_or, G₁]
          tauto
        have hcard_ins : (insert v Z').card = Z'.card + 1 := Finset.card_insert_of_notMem hv_notZ'
        have htau_step : ∀ (dir : Bool),
            ∑ h ∈ Finset.Icc (M + 1) D, (if dir then tauAB G 0 (h - 1) else tauAB G (h - 1) 0) ≤
            (G.degree v - M) + ∑ h ∈ Finset.Icc (M + 1) D,
              (if dir then tauAB G₁ 0 (h - 1) else tauAB G₁ (h - 1) 0) := by
          intro dir
          have hper : ∀ h ∈ Finset.Icc (M + 1) D,
              (if dir then tauAB G 0 (h - 1) else tauAB G (h - 1) 0) ≤
              (if h ≤ G.degree v then 1 else 0) +
                (if dir then tauAB G₁ 0 (h - 1) else tauAB G₁ (h - 1) 0) := by
            intro h hh
            by_cases hle : h ≤ G.degree v
            · simp only [hle, ↓reduceIte]
              cases dir <;> simp only [↓reduceIte, Bool.false_eq_true]
              · have := tauAB_le_deleteVertexEdges_succ G v (h - 1) 0; dsimp only [G₁]; omega
              · have := tauAB_le_deleteVertexEdges_succ G v 0 (h - 1); dsimp only [G₁]; omega
            · simp only [hle, ↓reduceIte, zero_add]
              have hdeg_lt : ∀ u : Fin N, G.degree u ≤ h - 1 := fun u => by
                have := hvmax u (Finset.mem_univ u); omega
              cases dir <;> simp only [↓reduceIte, Bool.false_eq_true]
              · have h0 : tauAB G (h - 1) 0 = 0 := tauAB_eq_zero_of_hasABColoring
                  (hasABColoring_zeroOffset (fun u => by have := hdeg_lt u; omega) (Or.inr (Or.inl rfl)))
                omega
              · have h0 : tauAB G 0 (h - 1) = 0 := tauAB_eq_zero_of_hasABColoring
                  (hasABColoring_zeroOffset (fun u => by have := hdeg_lt u; omega) (Or.inl rfl))
                omega
          calc ∑ h ∈ Finset.Icc (M + 1) D, (if dir then tauAB G 0 (h - 1) else tauAB G (h - 1) 0)
              ≤ ∑ h ∈ Finset.Icc (M + 1) D, ((if h ≤ G.degree v then 1 else 0) +
                  (if dir then tauAB G₁ 0 (h - 1) else tauAB G₁ (h - 1) 0)) := Finset.sum_le_sum hper
            _ = (∑ h ∈ Finset.Icc (M + 1) D, if h ≤ G.degree v then 1 else 0) +
                ∑ h ∈ Finset.Icc (M + 1) D, (if dir then tauAB G₁ 0 (h - 1) else tauAB G₁ (h - 1) 0) :=
                  Finset.sum_add_distrib
            _ ≤ (G.degree v - M) + ∑ h ∈ Finset.Icc (M + 1) D,
                  (if dir then tauAB G₁ 0 (h - 1) else tauAB G₁ (h - 1) 0) := by
                gcongr
                rw [Finset.sum_boole, Nat.cast_id]
                have hsub : (Finset.Icc (M + 1) D).filter (fun h => h ≤ G.degree v) ⊆
                    Finset.Icc (M + 1) (G.degree v) := fun h hh =>
                  Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1).1, (Finset.mem_filter.mp hh).2⟩
                have hc := Finset.card_le_card hsub
                rw [Nat.card_Icc] at hc; omega
        refine ⟨insert v Z', (G.degree v - M) + E', by omega, ?_, ?_, by omega, ?_, ?_, ?_, ?_⟩
        · rcases hZ'stop with hlim_eq | hdeg_le
          · exact Or.inl (by omega)
          · exact Or.inr (by rw [hdel_eq]; exact hdeg_le)
        · intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · omega
          · have := hZ'pos u hu'
            have hle : G₁.degree u ≤ G.degree u := by
              rw [← G₁.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
              exact Finset.card_le_card (fun w hw => by
                rw [mem_neighborFinset] at hw ⊢; exact hw.1)
            omega
        · rw [hdel_eq, hcard_ins]
          have hmul : M * (Z'.card + 1) = M * Z'.card + M := by ring
          omega
        · rw [hdel_eq]
          have hB := htau_step true; simp only [↓reduceIte] at hB; omega
        · rw [hdel_eq]
          have hR := htau_step false; simp only [Bool.false_eq_true, ↓reduceIte] at hR; omega
        · rw [hdel_eq]
          intro hdeg s ctr leaves hctr_not hdisj hadj
          let leaves' : Fin s → Finset (Fin N) := fun i => if ctr i = v then ∅ else (leaves i).erase v
          have hih_ex : ∑ i : Fin s, ((leaves' i).card - M) ≤ E' := by
            refine hex1 hdeg ctr leaves' (fun i => ?_) (fun i j hij => ?_) (fun i w hw => ?_)
            · dsimp only [leaves']; split_ifs
              · exact Finset.notMem_empty _
              · exact fun h => hctr_not i (Finset.mem_of_mem_erase h)
            · refine Disjoint.mono ?_ ?_ (hdisj i j hij)
              · intro x hx; rcases Finset.mem_insert.mp hx with rfl | h2
                · exact Finset.mem_insert_self ..
                · dsimp only [leaves'] at h2; split_ifs at h2
                  · exact absurd h2 (Finset.notMem_empty _)
                  · exact Finset.mem_insert_of_mem (Finset.mem_of_mem_erase h2)
              · intro x hx; rcases Finset.mem_insert.mp hx with rfl | h2
                · exact Finset.mem_insert_self ..
                · dsimp only [leaves'] at h2; split_ifs at h2
                  · exact absurd h2 (Finset.notMem_empty _)
                  · exact Finset.mem_insert_of_mem (Finset.mem_of_mem_erase h2)
            · dsimp only [leaves'] at hw; split_ifs at hw with hcv
              · exact absurd hw (Finset.notMem_empty _)
              · exact ⟨hadj i w (Finset.mem_of_mem_erase hw), hcv, (Finset.mem_erase.mp hw).1⟩
          by_cases hexv : ∃ i₀ : Fin s, v ∈ insert (ctr i₀) (leaves i₀)
          · obtain ⟨i₀, hi₀⟩ := hexv
            have hother : ∀ i : Fin s, i ≠ i₀ → leaves' i = leaves i := fun i hne => by
              have hnotv : v ∉ insert (ctr i) (leaves i) :=
                Finset.disjoint_right.mp (hdisj i i₀ hne) hi₀
              have hcv : ctr i ≠ v := fun h => hnotv (h ▸ Finset.mem_insert_self ..)
              have hlv : v ∉ leaves i := fun h => hnotv (Finset.mem_insert_of_mem h)
              dsimp only [leaves']; rw [if_neg hcv, Finset.erase_eq_of_notMem hlv]
            have hi₀_bound : (leaves i₀).card - M ≤ (G.degree v - M) + ((leaves' i₀).card - M) := by
              by_cases hcv : ctr i₀ = v
              · have hsub : leaves i₀ ⊆ G.neighborFinset v := fun w hw =>
                  (mem_neighborFinset ..).mpr (hcv ▸ hadj i₀ w hw)
                have hc := Finset.card_le_card hsub
                rw [G.card_neighborFinset_eq_degree] at hc
                omega
              · have hcard_er : (leaves i₀).card ≤ ((leaves i₀).erase v).card + 1 := by
                  have hlv : v ∈ leaves i₀ := by
                    rcases Finset.mem_insert.mp hi₀ with h | h
                    · exact absurd h.symm hcv
                    · exact h
                  have := Finset.card_erase_add_one hlv; omega
                dsimp only [leaves']; rw [if_neg hcv]; omega
            have hsum_split : ∑ i : Fin s, ((leaves i).card - M) ≤
                (G.degree v - M) + ∑ i : Fin s, ((leaves' i).card - M) := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
                  ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
              have hrest : ∑ i ∈ Finset.univ.erase i₀, ((leaves i).card - M) =
                  ∑ i ∈ Finset.univ.erase i₀, ((leaves' i).card - M) :=
                Finset.sum_congr rfl (fun i hi => by rw [hother i (Finset.mem_erase.mp hi).1])
              omega
            omega
          · push Not at hexv
            have hall_eq : ∀ i : Fin s, leaves' i = leaves i := fun i => by
              have hnotv := hexv i
              have hcv : ctr i ≠ v := fun h => hnotv (h ▸ Finset.mem_insert_self ..)
              have hlv : v ∉ leaves i := fun h => hnotv (Finset.mem_insert_of_mem h)
              dsimp only [leaves']; rw [if_neg hcv, Finset.erase_eq_of_notMem hlv]
            have heq_sum : ∑ i : Fin s, ((leaves i).card - M) = ∑ i : Fin s, ((leaves' i).card - M) :=
              Finset.sum_congr rfl (fun i _ => by rw [hall_eq i])
            omega
theorem peel_deg_gt_M {N D M : ℕ} (hM1 : 1 ≤ M) (H : SimpleGraph (Fin N)) :
    ∃ (Z : Finset (Fin N)) (E_Z : ℕ),
      (∀ v : Fin N, (deleteVertsEdges H Z).degree v ≤ M) ∧
      Z.card ≤ E_Z ∧
      (deleteVertsEdges H Z).edgeSet.ncard + M * Z.card + E_Z = H.edgeSet.ncard ∧
      (∑ h ∈ Finset.Icc (M + 1) D, tauAB H 0 (h - 1)) ≤ E_Z ∧
      (∑ h ∈ Finset.Icc (M + 1) D, tauAB H (h - 1) 0) ≤ E_Z ∧
      StarExcessLe H M E_Z := by
  obtain ⟨Z, E_Z, hZle, hstop, hZleE, he, htauB, htauR, hex⟩ :=
    peel_deg_gt_M_bounded (D := D) hM1 H (N + 1)
  have hdeg : ∀ v : Fin N, (deleteVertsEdges H Z).degree v ≤ M := by
    rcases hstop with hlim | hdeg
    · have : Z.card ≤ N := by simpa using Finset.card_le_univ Z
      omega
    · exact hdeg
  have htauB0 : ∑ h ∈ Finset.Icc (M + 1) D, tauAB (deleteVertsEdges H Z) 0 (h - 1) = 0 :=
    Finset.sum_eq_zero (fun h hh => tauAB_eq_zero_of_hasABColoring
      (hasABColoring_zeroOffset (fun v => by have := hdeg v; have := (Finset.mem_Icc.mp hh).1; omega) (Or.inl rfl)))
  have htauR0 : ∑ h ∈ Finset.Icc (M + 1) D, tauAB (deleteVertsEdges H Z) (h - 1) 0 = 0 :=
    Finset.sum_eq_zero (fun h hh => tauAB_eq_zero_of_hasABColoring
      (hasABColoring_zeroOffset (fun v => by have := hdeg v; have := (Finset.mem_Icc.mp hh).1; omega) (Or.inr (Or.inl rfl))))
  rw [htauB0, add_zero] at htauB
  rw [htauR0, add_zero] at htauR
  exact ⟨Z, E_Z, hdeg, hZleE, he, htauB, htauR, fun ctr leaves hc hd ha => hex ctr leaves hc hd ha (fun _ _ _ _ => trivial) hdeg⟩
end Erdos561
end Mod81
section Mod82
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma gapSplit_edge_cover {N : ℕ} {G : SimpleGraph (Fin N)}
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)} {x y : Fin N} (hxy : G.Adj x y) :
    let Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    (∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_star ∧ y ∈ K_star) ∨
      (∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K) ∨ (x ∈ X ∨ y ∈ X) ∨ H.Adj x y := by
  intro Ks₂ H
  by_cases hex : ∃ K ∈ Ks, x ∈ K ∧ y ∈ K
  · obtain ⟨K, hKmem, hxK, hyK⟩ := hex
    by_cases hEq : K = K_star
    · subst hEq; exact Or.inr (Or.inl ⟨hxK, hyK⟩)
    · have hmem_er : K ∈ Ks.toFinset.erase K_star :=
        Finset.mem_erase.mpr ⟨hEq, List.mem_toFinset.mpr hKmem⟩
      by_cases h1 : K ∈ Ks₁
      · exact Or.inl ⟨K, h1, hxK, hyK⟩
      · exact Or.inr (Or.inr (Or.inl ⟨K, Finset.mem_sdiff.mpr ⟨hmem_er, h1⟩, hxK, hyK⟩))
  · push Not at hex
    by_cases hX : x ∈ X ∨ y ∈ X
    · exact Or.inr (Or.inr (Or.inr (Or.inl hX)))
    · push Not at hX
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨(delIntEdgesList_adj_iff G Ks x y).mpr ⟨hxy, fun K hK ⟨hx, hy⟩ => hex K hK hx hy⟩, hX.1, hX.2⟩)))
lemma exists_subgraph_ncard {N : ℕ} (H : SimpleGraph (Fin N)) {k : ℕ} (hk : k ≤ H.edgeSet.ncard) :
    ∃ H_B : SimpleGraph (Fin N), H_B ≤ H ∧ H_B.edgeSet.ncard = k ∧
      (H \ H_B).edgeSet.ncard + k = H.edgeSet.ncard := by
  have hfin : H.edgeFinset.card = H.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
  obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq (hfin.symm ▸ hk)
  let H_B : SimpleGraph (Fin N) :=
    { Adj := fun x y => s(x, y) ∈ E
      symm := ⟨fun _ _ h => by rwa [Sym2.eq_swap]⟩
      loopless := ⟨fun x h => H.loopless.irrefl x (SimpleGraph.mem_edgeFinset.mp (hEsub h))⟩ }
  have hHB_le : H_B ≤ H := fun x y h => SimpleGraph.mem_edgeFinset.mp (hEsub h)
  have hHB_ef : H_B.edgeFinset = E := by
    ext e; induction e using Sym2.ind with | _ x y => simp [H_B, SimpleGraph.mem_edgeFinset]
  have hHB_nc : H_B.edgeSet.ncard = k := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, hHB_ef, hEcard]
  have hdiff_ef : (H \ H_B).edgeFinset = H.edgeFinset \ E := by
    ext e; induction e using Sym2.ind with
    | _ x y => simp [H_B, SimpleGraph.mem_edgeFinset]
  have hdiff_nc : (H \ H_B).edgeSet.ncard + k = H.edgeSet.ncard := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, hdiff_ef, ← hfin, ← hEcard,
        Finset.card_sdiff_add_card_eq_card hEsub]
  exact ⟨H_B, hHB_le, hHB_nc, hdiff_nc⟩
lemma length_le_matchingNum_of_copy {N : ℕ} {G : SimpleGraph (Fin N)} {a : List ℕ}
    (ha : IsValidSeq a) (c : (starForestL a).Copy G) :
    a.length ≤ matchingNum G := by
  let M : SimpleGraph (Fin N) :=
    { Adj := fun x y => ∃ i : Fin a.length,
        (x = c ⟨i, 0⟩ ∧ y = c ⟨i, ⟨1, by have := isValidSeq_pos ha i; omega⟩⟩) ∨
        (x = c ⟨i, ⟨1, by have := isValidSeq_pos ha i; omega⟩⟩ ∧ y = c ⟨i, 0⟩)
      symm := ⟨fun _ _ ⟨i, h⟩ => ⟨i, h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩⟩
      loopless := ⟨fun x ⟨i, h⟩ => by
        rcases h with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
        · have := eq_of_heq (Sigma.ext_iff.mp (c.injective h2)).2
          simp [Fin.ext_iff] at this
        · have := eq_of_heq (Sigma.ext_iff.mp (c.injective h2)).2
          simp [Fin.ext_iff] at this⟩ }
  have hMle : M ≤ G := by
    intro x y ⟨i, h⟩
    have hadj : G.Adj (c ⟨i, 0⟩) (c ⟨i, ⟨1, by have := isValidSeq_pos ha i; omega⟩⟩) :=
      c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i
        ⟨0, isValidSeq_pos ha i⟩)
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj
    · exact hadj.symm
  have hMdeg : ∀ [DecidableRel M.Adj] (v : Fin N), M.degree v ≤ 1 := by
    intro _ v
    rw [← M.card_neighborFinset_eq_degree]
    refine Finset.card_le_one.mpr (fun w₁ hw₁ w₂ hw₂ => ?_)
    rw [mem_neighborFinset] at hw₁ hw₂
    rcases hw₁ with ⟨i₁, h₁⟩; rcases hw₂ with ⟨i₂, h₂⟩
    rcases h₁ with ⟨hv1, rfl⟩ | ⟨hv1, rfl⟩ <;> rcases h₂ with ⟨hv2, rfl⟩ | ⟨hv2, rfl⟩
    · have hi : i₁ = i₂ := congrArg Sigma.fst (c.injective (hv1.symm.trans hv2))
      subst hi; rfl
    · have hi : i₁ = i₂ := congrArg Sigma.fst (c.injective (hv1.symm.trans hv2))
      subst hi
      have h2 := eq_of_heq (Sigma.ext_iff.mp (c.injective (hv1.symm.trans hv2))).2
      simp [Fin.ext_iff] at h2
    · have hi : i₁ = i₂ := congrArg Sigma.fst (c.injective (hv1.symm.trans hv2))
      subst hi
      have h2 := eq_of_heq (Sigma.ext_iff.mp (c.injective (hv1.symm.trans hv2))).2
      simp [Fin.ext_iff] at h2
    · have hi : i₁ = i₂ := congrArg Sigma.fst (c.injective (hv1.symm.trans hv2))
      subst hi; rfl
  have hMcard : M.edgeSet.ncard = a.length := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    let f : Fin a.length → Sym2 (Fin N) := fun i =>
      s(c ⟨i, 0⟩, c ⟨i, ⟨1, by have := isValidSeq_pos ha i; omega⟩⟩)
    have hEq : M.edgeFinset = Finset.univ.image f := by
      ext e; induction e using Sym2.ind with
      | _ x y =>
        simp only [SimpleGraph.mem_edgeFinset, Finset.mem_image, Finset.mem_univ, true_and, f, Sym2.eq_iff]
        constructor
        · rintro ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨i, Or.inr ⟨rfl, rfl⟩⟩
        · rintro ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨i, Or.inr ⟨rfl, rfl⟩⟩
    rw [hEq, Finset.card_image_of_injective]
    · simp
    · intro i₁ i₂ h
      simp only [f, Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact congrArg Sigma.fst (c.injective h1)
      · have hi : i₁ = i₂ := congrArg Sigma.fst (c.injective h1)
        subst hi
        have h2 := eq_of_heq (Sigma.ext_iff.mp (c.injective h1)).2
        simp [Fin.ext_iff] at h2
  exact le_matchingNum_of_hasMatchingOfSize ⟨M, hMle, fun v => hMdeg v, hMcard⟩
lemma stars_touching_le_card {N : ℕ} {B : SimpleGraph (Fin N)} {b : List ℕ}
    (c : (starForestL b).Copy B) (S : Finset (Fin N)) :
    (Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ S)).card ≤ S.card := by
  let I := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ S)
  have hex : ∀ i : {i // i ∈ I}, ∃ l : Fin (b[i.1] + 1), c ⟨i.1, l⟩ ∈ S :=
    fun i => (Finset.mem_filter.mp i.2).2
  choose fl hfl using hex
  let g : {i // i ∈ I} → Fin N := fun i => c ⟨i.1, fl i⟩
  have hginj : Function.Injective g := fun i₁ i₂ h =>
    Subtype.ext (congrArg Sigma.fst (c.injective h))
  have hsub : Finset.univ.image g ⊆ S := fun v hv => by
    rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩; exact hfl i
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_coe] at hc
  exact hc
lemma drop_tail_sum_le_sum_subset {b : List ℕ} (hb : b.Pairwise (· ≥ ·))
    (J : Finset (Fin b.length)) :
    (b.drop (b.length - J.card)).sum ≤ ∑ i ∈ J, b[i] := by
  set L := J.sort (· ≤ ·)
  have hLlen : L.length = J.card := J.length_sort (· ≤ ·)
  have hstrict : L.Pairwise (· < ·) := by
    have hP := J.pairwise_sort (· ≤ ·)
    have hnd := List.nodup_iff_pairwise_ne.mp (J.sort_nodup (· ≤ ·))
    rw [List.pairwise_iff_getElem] at hP hnd ⊢
    intro p q hp hq hpq
    exact lt_of_le_of_ne (hP p q hp hq hpq) (hnd p q hp hq hpq)
  have hidx_le : ∀ (j : ℕ) (hj : j < J.card), (L[j]'(by omega)).val ≤ b.length - J.card + j := by
    intro j hj
    suffices ∀ d, d ≤ J.card - 1 - j → (L[J.card - 1 - d]'(by omega)).val ≤ b.length - 1 - d by
      have hstep := this (J.card - 1 - j) le_rfl
      have h1 : J.card - 1 - (J.card - 1 - j) = j := by omega
      have h2 : b.length - 1 - (J.card - 1 - j) = b.length - J.card + j := by
        have hJle : J.card ≤ b.length := by simpa using Finset.card_le_univ J
        omega
      have hL_eq : L[J.card - 1 - (J.card - 1 - j)]'(by omega) = L[j]'(by omega) := by
        congr 1
      rw [hL_eq, h2] at hstep; exact hstep
    intro d
    induction d with
    | zero =>
      intro _; have := (L[J.card - 1]'(by omega)).isLt; omega
    | succ d ihd =>
      intro hd
      have hlt : (L[J.card - 1 - (d + 1)]'(by omega)).val < (L[J.card - 1 - d]'(by omega)).val :=
        List.pairwise_iff_getElem.mp hstrict (J.card - 1 - (d + 1)) (J.card - 1 - d)
          (by omega) (by omega) (by omega)
      have := ihd (by omega)
      omega
  have hsumL : ∑ i ∈ J, b[i] = ∑ j : Fin J.card, b[(L[j.val]'(by omega)).val] := by
    symm
    refine Finset.sum_bij (fun (j : Fin J.card) _ => L[j.val]'(by omega)) ?_ ?_ ?_ ?_
    · intro j _; exact (J.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    · intro j₁ _ j₂ _ h
      rcases lt_trichotomy j₁.val j₂.val with hlt | heq | hgt
      · exact absurd h (ne_of_lt (List.pairwise_iff_getElem.mp hstrict j₁.val j₂.val (by omega) (by omega) hlt))
      · exact Fin.ext heq
      · exact absurd h.symm (ne_of_lt (List.pairwise_iff_getElem.mp hstrict j₂.val j₁.val (by omega) (by omega) hgt))
    · intro i hi
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((J.mem_sort (· ≤ ·)).mpr hi)
      exact ⟨⟨j, by rw [← hLlen]; exact hj⟩, Finset.mem_univ _, rfl⟩
    · intro j _; rfl
  have hJle : J.card ≤ b.length := by simpa using Finset.card_le_univ J
  have hsumD : (b.drop (b.length - J.card)).sum =
      ∑ j : Fin J.card, b[b.length - J.card + j.val]'(by omega) := by
    rw [← List.sum_ofFn]
    congr 1
    refine List.ext_getElem (by simp; omega) (fun j hj1 hj2 => by simp)
  rw [hsumL, hsumD]
  refine Finset.sum_le_sum (fun j _ => ?_)
  have hle := hidx_le j.val j.isLt
  by_cases heq : (L[j.val]'(by omega)).val = b.length - J.card + j.val
  · simp [heq]
  · exact List.pairwise_iff_getElem.mp hb _ _ (L[j.val]'(by omega)).isLt (by omega) (by omega)
lemma countGe_drop_le_subset_filter {b : List ℕ} (hb : b.Pairwise (· ≥ ·))
    {W : ℕ} {J : Finset (Fin b.length)} (hJ : b.length - W ≤ J.card) (h : ℕ) :
    countGe (b.drop W) h ≤ (J.filter (fun i => h ≤ b[i])).card := by
  have h1 : countGe (b.drop W) h = countGe b h - W := ns_countGe_drop_antitone hb W h
  have h2 : countGe b h = (Finset.univ.filter (fun i : Fin b.length => h ≤ b[i])).card :=
    countGe_eq_card_fin b h
  set A := Finset.univ.filter (fun i : Fin b.length => h ≤ b[i])
  have hsub : A \ (Finset.univ \ J) ⊆ J.filter (fun i => h ≤ b[i]) := by
    intro i hi; simp only [A, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi ⊢
    exact ⟨hi.2, hi.1⟩
  have hc1 := Finset.card_le_card hsub
  have hc2 : A.card - (Finset.univ \ J).card ≤ (A \ (Finset.univ \ J)).card :=
    Finset.le_card_sdiff _ _
  have hc3 : (Finset.univ \ J).card = b.length - J.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ J), Finset.card_univ, Fintype.card_fin]
  omega
lemma isContained_drop_of_good_stars {N : ℕ} {B H : SimpleGraph (Fin N)} {b : List ℕ}
    (hb : IsValidSeq b) (c : (starForestL b).Copy B) (W : ℕ)
    (J : Finset (Fin b.length)) (hJ : (b.drop W).length ≤ J.card)
    (hJ_in_H : ∀ i ∈ J, ∀ l : Fin b[i], H.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩)) :
    (starForestL (b.drop W)).IsContained H := by
  exact starForestL_copy_drop_of_keep hb c (by simpa only [List.length_drop] using hJ) hJ_in_H
theorem nu_vertex_isolation {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (ha'_pos : 1 ≤ (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (hnu_lt : matchingNum (deleteVertsEdges (delIntEdgesList G Ks) X) <
      (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    excessSum a' + 2 * a'.length + b'.length ≤ K_star.card + 1 + matchingNum H ∧
      excessSum a' + 2 * a'.length ≤ K_star.card := by
  intro W₁ W₂ a' b' H
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  set u := min K_star.card (b'.length - 1 - matchingNum H)
  have hu_le : u ≤ b'.length - 1 - matchingNum H := Nat.min_le_right _ _
  have hu_leK : u ≤ K_star.card := Nat.min_le_left _ _
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hu_leK
  set K' := K_star \ U
  have hK'card : K'.card = K_star.card - u := by
    rw [Finset.card_sdiff_of_subset hUsub, hUcard]
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => G.Adj x y ∧ ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K' ∧ y ∈ K'))
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨K, hK, hx, hy⟩ => Or.inl ⟨K, hK, hy, hx⟩) (fun ⟨hx, hy⟩ => Or.inr ⟨hy, hx⟩)⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  have hRle : R ≤ G := fun _ _ h => h.1
  rcases hArr R hRle with hred | hblue
  · obtain ⟨c⟩ := hred
    have h := (red_Kstar_HR_edge_bounds (R := R) (H_R := ⊥) (Ks₁ := Ks₁) (K_star := K')
      (fun x y hxy => by rcases hxy.2 with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inl h2)) ha c).2
      (fun v => by simp)
    have hb0 : bdryEdgeCount (⊥ : SimpleGraph (Fin N)) K' = 0 := by unfold bdryEdgeCount; simp
    have he0 : (⊥ : SimpleGraph (Fin N)).edgeSet.ncard = 0 := by simp
    simp only [hb0, he0, mul_zero, add_zero, Nat.sub_zero] at h
    have h' : excessSum a' + 2 * a'.length ≤ K'.card := h
    have ha'_p : 1 ≤ a'.length := ha'_pos
    have hu_eq : u = b'.length - 1 - matchingNum H := by
      have : K'.card ≥ 2 := by omega
      dsimp only [u] at hK'card ⊢
      omega
    omega
  · obtain ⟨c⟩ := hblue
    exfalso
    let B := G \ R
    let BK₂ : SimpleGraph (Fin N) :=
      { Adj := fun x y => B.Adj x y ∧ ∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K
        symm := ⟨fun _ _ ⟨h1, K, hK, hx, hy⟩ => ⟨h1.symm, K, hK, hy, hx⟩⟩
        loopless := ⟨fun x h => B.loopless.irrefl x h.1⟩ }
    let I_K₂ := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin b[i], BK₂.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    let I_XU := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ X ∪ U)
    have hIK₂_le : I_K₂.card ≤ W₂ := by
      convert star_absorb_le_half_sum (R_K := BK₂) c (fun _ _ h => h.2)
    have hIXU_le : I_XU.card ≤ X.card + u := by
      calc I_XU.card ≤ (X ∪ U).card := stars_touching_le_card c (X ∪ U)
        _ ≤ X.card + U.card := Finset.card_union_le X U
        _ = X.card + u := by rw [hUcard]
    let J := Finset.univ \ (I_K₂ ∪ I_XU)
    have hJ_in_H : ∀ i ∈ J, ∀ l : Fin b[i], H.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := by
      intro i hi l
      have hnotK₂ : i ∉ I_K₂ := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ h)
      have hnotXU : i ∉ I_XU := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ h)
      have hBadj : B.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
        c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
      rcases gapSplit_edge_cover hK hKs₁ hBadj.1 with h1 | h2 | h3 | h4 | h5
      · exact absurd ⟨hBadj.1, Or.inl h1⟩ hBadj.2
      · have hxNotU : c ⟨i, 0⟩ ∉ U := fun hx => hnotXU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, Finset.mem_union_right _ hx⟩)
        have hyNotU : c ⟨i, l.succ⟩ ∉ U := fun hy => hnotXU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, Finset.mem_union_right _ hy⟩)
        exact absurd ⟨hBadj.1, Or.inr ⟨Finset.mem_sdiff.mpr ⟨h2.1, hxNotU⟩, Finset.mem_sdiff.mpr ⟨h2.2, hyNotU⟩⟩⟩ hBadj.2
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hBadj, h3⟩) hnotK₂
      · rcases h4 with hx | hy
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, Finset.mem_union_left _ hx⟩) hnotXU
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, Finset.mem_union_left _ hy⟩) hnotXU
      · exact h5
    have hnu_lt' : matchingNum H < b'.length := hnu_lt
    have hJ_le_nu : J.card ≤ matchingNum H := by
      let b_J := b.drop (b.length - J.card)
      have hJlen : b_J.length ≤ J.card := by simp [b_J]; omega
      obtain ⟨cJ⟩ := isContained_drop_of_good_stars hb c (b.length - J.card) J hJlen hJ_in_H
      have hval : IsValidSeq b_J := isValidSeq_drop hb (b.length - J.card) (by
        have hJle : J.card ≤ b.length := by simpa using Finset.card_le_univ J
        have h1 : (I_K₂ ∪ I_XU).card ≤ W₂ + X.card + u := le_trans (Finset.card_union_le _ _) (by omega)
        have h2 : J.card + (I_K₂ ∪ I_XU).card = b.length := by
          have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (I_K₂ ∪ I_XU))
          simpa [J] using this
        have hb'_l : b'.length = b.length - (W₂ + X.card) := List.length_drop ..
        omega)
      have hle := length_le_matchingNum_of_copy hval cJ
      have hJle : J.card ≤ b.length := by simpa using Finset.card_le_univ J
      rw [List.length_drop] at hle; omega
    have h1 : (I_K₂ ∪ I_XU).card ≤ W₂ + X.card + u := le_trans (Finset.card_union_le _ _) (by omega)
    have h2 : J.card + (I_K₂ ∪ I_XU).card = b.length := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (I_K₂ ∪ I_XU))
      simpa [J] using this
    have hb'_len : b'.length = b.length - (W₂ + X.card) := List.length_drop ..
    omega
theorem eb1_or_both_fit {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hb'_pos : 1 ≤ (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    (H.edgeSet.ncard < excessSum b' + b'.length - 1 → excessSum a' + 2 * a'.length ≤ K_star.card) ∧
    (excessSum b' + b'.length - 1 ≤ H.edgeSet.ncard →
      (excessSum a' + a'.length) + (excessSum b' + b'.length) ≤ 2 * (K_star.card / 2) + 1 + H.edgeSet.ncard) := by
  intro W₁ W₂ a' b' H
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  have hno_blue : ∀ (H_B : SimpleGraph (Fin N)), H_B ≤ H → H_B.edgeSet.ncard < excessSum b' + b'.length →
      let R : SimpleGraph (Fin N) :=
        { Adj := fun x y => G.Adj x y ∧ ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_star ∧ y ∈ K_star) ∨ (H \ H_B).Adj x y)
          symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by rcases h2 with ⟨K, hK, hx, hy⟩ | ⟨hx, hy⟩ | h3; exact Or.inl ⟨K, hK, hy, hx⟩; exact Or.inr (Or.inl ⟨hy, hx⟩); exact Or.inr (Or.inr h3.symm)⟩⟩
          loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
      ¬ (starForestL b).IsContained (G \ R) := by
    intro H_B hHB_le hHB_lt R ⟨c⟩
    let B := G \ R
    let BK₂ : SimpleGraph (Fin N) :=
      { Adj := fun x y => B.Adj x y ∧ ∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K
        symm := ⟨fun _ _ ⟨h1, K, hK, hx, hy⟩ => ⟨h1.symm, K, hK, hy, hx⟩⟩
        loopless := ⟨fun x h => B.loopless.irrefl x h.1⟩ }
    let I_K₂ := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin b[i], BK₂.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    let I_X := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ X)
    have hIK₂_le : I_K₂.card ≤ W₂ := by
      convert star_absorb_le_half_sum (R_K := BK₂) c (fun _ _ h => h.2)
    have hIX_le : I_X.card ≤ X.card := stars_touching_le_card c X
    let J := Finset.univ \ (I_K₂ ∪ I_X)
    have hJ_in_HB : ∀ i ∈ J, ∀ l : Fin b[i], H_B.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := by
      intro i hi l
      have hnotK₂ : i ∉ I_K₂ := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ h)
      have hnotX : i ∉ I_X := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ h)
      have hBadj : B.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
        c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
      rcases gapSplit_edge_cover hK hKs₁ hBadj.1 with h1 | h2 | h3 | h4 | h5
      · exact absurd ⟨hBadj.1, Or.inl h1⟩ hBadj.2
      · exact absurd ⟨hBadj.1, Or.inr (Or.inl h2)⟩ hBadj.2
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hBadj, h3⟩) hnotK₂
      · rcases h4 with hx | hy
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hx⟩) hnotX
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, hy⟩) hnotX
      · by_contra hnot
        exact hBadj.2 ⟨hBadj.1, Or.inr (Or.inr ⟨h5, hnot⟩)⟩
    have hJ_card : b'.length ≤ J.card := by
      have h1 : (I_K₂ ∪ I_X).card ≤ W₂ + X.card := le_trans (Finset.card_union_le _ _) (by omega)
      have h2 : J.card + (I_K₂ ∪ I_X).card = b.length := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (I_K₂ ∪ I_X))
        simpa [J] using this
      rw [List.length_drop]; omega
    have hb'_pos : 1 ≤ b'.length := by
      by_contra h0; push Not at h0
      have hnil : b' = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hnil] at hHB_lt; simp [excessSum] at hHB_lt
    have hb'_val : IsValidSeq b' := isValidSeq_drop hb (W₂ + X.card) (by rw [List.length_drop] at hb'_pos; omega)
    obtain ⟨cb'⟩ := isContained_drop_of_good_stars hb c (W₂ + X.card) J hJ_card hJ_in_HB
    have hedge_ge : excessSum b' + b'.length ≤ H_B.edgeSet.ncard := by
      have h1 := starForestL_edgeCount hb'_val
      have h2 : (starForestL b').edgeSet.ncard ≤ H_B.edgeSet.ncard := by
        rw [← SimpleGraph.coe_edgeFinset, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, Set.ncard_coe_finset]
        let mapE : Sym2 _ → Sym2 (Fin N) := Sym2.map cb'
        have hinj : Function.Injective mapE := Sym2.map.injective cb'.injective
        have hsub : (starForestL b').edgeFinset.image mapE ⊆ H_B.edgeFinset := by
          intro e he; rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
          induction e' using Sym2.ind with
          | _ u v =>
            rw [SimpleGraph.mem_edgeFinset] at he' ⊢
            exact cb'.toHom.map_rel he'
        have hc := Finset.card_le_card hsub
        rwa [Finset.card_image_of_injective _ hinj] at hc
      omega
    omega
  constructor
  ·
    intro hlt
    let R : SimpleGraph (Fin N) :=
      { Adj := fun x y => G.Adj x y ∧ ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_star ∧ y ∈ K_star) ∨ (H \ H).Adj x y)
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by rcases h2 with ⟨K, hK, hx, hy⟩ | ⟨hx, hy⟩ | h3; exact Or.inl ⟨K, hK, hy, hx⟩; exact Or.inr (Or.inl ⟨hy, hx⟩); exact Or.inr (Or.inr h3.symm)⟩⟩
        loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
    have hRle : R ≤ G := fun _ _ h => h.1
    rcases hArr R hRle with hred | hblue
    · obtain ⟨c⟩ := hred
      have h := (red_Kstar_HR_edge_bounds (R := R) (H_R := ⊥) (Ks₁ := Ks₁) (K_star := K_star)
        (fun x y hxy => by rcases hxy.2 with h1 | h2 | h3; exact Or.inl h1; exact Or.inr (Or.inl h2); exact absurd h3.2 (not_not.mpr h3.1)) ha c).2
        (fun v => by simp)
      have hb0 : bdryEdgeCount (⊥ : SimpleGraph (Fin N)) K_star = 0 := by unfold bdryEdgeCount; simp
      have he0 : (⊥ : SimpleGraph (Fin N)).edgeSet.ncard = 0 := by simp
      rw [hb0, he0] at h
      dsimp only [a', W₁] at *
      omega
    · exact absurd hblue (hno_blue H le_rfl (by omega))
  ·
    intro hge
    obtain ⟨H_B, hHB_le, hHB_card, hdiff_card⟩ := exists_subgraph_ncard H hge
    let R : SimpleGraph (Fin N) :=
      { Adj := fun x y => G.Adj x y ∧ ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_star ∧ y ∈ K_star) ∨ (H \ H_B).Adj x y)
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by rcases h2 with ⟨K, hK, hx, hy⟩ | ⟨hx, hy⟩ | h3; exact Or.inl ⟨K, hK, hy, hx⟩; exact Or.inr (Or.inl ⟨hy, hx⟩); exact Or.inr (Or.inr h3.symm)⟩⟩
        loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
    have hRle : R ≤ G := fun _ _ h => h.1
    rcases hArr R hRle with hred | hblue
    · obtain ⟨c⟩ := hred
      have h := (red_Kstar_HR_edge_bounds (R := R) (H_R := H \ H_B) (Ks₁ := Ks₁) (K_star := K_star)
        (fun x y hxy => hxy.2) ha c).1
      dsimp only [a', b', W₁, W₂, H] at *
      omega
    · exact absurd hblue (hno_blue H_B hHB_le (by have hb'_p : 1 ≤ b'.length := hb'_pos; omega))
theorem full_degree_count_of_cover {N D : ℕ} {H : SimpleGraph (Fin N)} (hD : 1 ≤ D)
    (hd : ∀ v, H.degree v ≤ D) {X : Finset (Fin N)}
    (low : ∀ v, (deleteVertsEdges H X).degree v ≤ D-1)
    (V : Finset (Fin N)) (full : ∀ v ∈ V, H.degree v = D) : V.card ≤ X.card*(D+1) := by
  classical
  let hood := fun u => insert u (H.neighborFinset u)
  have cover : V ⊆ X.biUnion hood := by
    intro v hv
    by_contra miss
    have outside : ∀ u ∈ X, v ∉ hood u := fun u hu hm => miss (mem_biUnion.mpr ⟨u,hu,hm⟩)
    have out : v ∉ X := fun hx => outside v hx (mem_insert_self ..)
    have nbr : (deleteVertsEdges H X).neighborFinset v = H.neighborFinset v := by
      ext u
      simp only [mem_neighborFinset]
      exact ⟨fun h => h.1,fun ha => ⟨ha,out,fun hu => outside u hu
        (mem_insert_of_mem (by rw [mem_neighborFinset]; exact ha.symm))⟩⟩
    have eq := congrArg card nbr
    rw [card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,full v hv] at eq
    have := low v
    omega
  apply (card_le_card cover).trans
  refine Finset.card_biUnion_le_card_mul X hood (D+1) (fun u _ => ?_)
  have cap := card_insert_le u (H.neighborFinset u)
  rw [card_neighborFinset_eq_degree] at cap
  exact cap.trans (Nat.add_le_add_right (hd u) 1)
def HasComponentReserve {N : ℕ} (G : SimpleGraph (Fin N)) (D W : ℕ)
    (Ks : List (Finset (Fin N))) : Prop :=
  ∃ B ⊆ Ks.toFinset, (Ks.toFinset \ B).Nonempty ∧
    W ≤ ∑ K ∈ Ks.toFinset \ B, (D-bdryDef G D K)/2 ∧
    ∀ K ∈ Ks.toFinset \ B, (K.card/2-1)*(D+1) ≤ ∑ C ∈ B, C.card
theorem shiftFam_close_of_reserved_components {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    (hd : ∀ v, G.degree v ≤ D) {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d k : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S k))
    (hell : ellFam (shiftFam n m d S k) 2 = D+1)
    (ih : IH_shift_le k (targetLFam (shiftFam n m d S k)))
    {Ks : List (Finset (Fin N))} (nd : Ks.Nodup) (disj : Ks.Pairwise Disjoint)
    (comp : ∀ K ∈ Ks, OddDegDComp G D K)
    (reserve : HasComponentReserve G D (layerW (shiftFam n m d S k) (D+1)) Ks) :
    targetLFam (shiftFam n m d S k) ≤ G.edgeSet.ncard := by
  classical
  obtain ⟨B,sub,nonempty,budget,size⟩ := reserve
  let L := Ks.filter (fun C => C ∉ B)
  have ls : L.Sublist Ks := List.filter_sublist
  have ndL := nd.sublist ls
  have disjL := disj.sublist ls
  have cs (K) (hk : K ∈ L) := comp K (ls.subset hk)
  have members : L.toFinset = Ks.toFinset \ B := by ext K; simp [L]
  have ne : L ≠ [] := by
    obtain ⟨K,hK⟩ := nonempty
    rw [← members,List.mem_toFinset] at hK
    exact List.ne_nil_of_mem hK
  let H := delIntEdgesList G L
  obtain ⟨X,low,_,edges⟩ := greedy_deg_extract H D (by omega)
  have hle : H ≤ G := fun v u ha => ((delIntEdgesList_adj_iff G L v u).mp ha).1
  let V := B.biUnion id
  have full (v) (hv : v ∈ V) : H.degree v = D := by
    obtain ⟨C,hC,hvC⟩ := mem_biUnion.mp hv
    have hc := List.mem_toFinset.mp (sub hC)
    have clean (K) (hK : K ∈ L) : v ∉ K := by
      have h := mem_sdiff.mp (members ▸ List.mem_toFinset.mpr hK)
      exact Finset.disjoint_left.mp (disj.forall hc (ls.subset hK) (fun eq => h.2 (eq ▸ hC))) hvC
    have nbr : H.neighborFinset v = G.neighborFinset v := by
      ext u; simp only [mem_neighborFinset]
      exact ⟨fun ha => hle ha,fun ha => (delIntEdgesList_adj_iff G L v u).mpr
        ⟨ha,fun K hK both => clean K hK both.1⟩⟩
    simpa only [card_neighborFinset_eq_degree,(comp C hc).hdeg_G v hvC] using congrArg card nbr
  have pair : (B : Set (Finset (Fin N))).PairwiseDisjoint id := fun C hc K hk neq =>
    disj.forall (List.mem_toFinset.mp (sub hc)) (List.mem_toFinset.mp (sub hk)) neq
  have bound := full_degree_count_of_cover (by omega : 1 ≤ D)
    (fun v => (degree_le_of_le (v:=v) hle).trans (hd v)) low V full
  change (B.biUnion id).card ≤ _ at bound
  rw [card_biUnion pair] at bound
  refine shiftFam_vd_shift_close_of_wtop_le hD hn hm hS hG hell ih L ndL disjL ne cs ?_ ?_ X edges ?_
  · rw [delIntEdgesList_edges_sum G L disjL]
    congr 1
    simp only [← List.sum_toFinset _ ndL,Finset.mul_sum,← Finset.sum_add_distrib]
    exact sum_congr rfl (fun K hk => oddDegDComp_edges (cs K (List.mem_toFinset.mp hk)))
  · rw [← List.sum_toFinset _ ndL,members]
    exact budget
  · left
    intro K hk
    have hs := size K (members ▸ List.mem_toFinset.mpr hk)
    have wle := Nat.le_of_mul_le_mul_right (hs.trans bound) (by omega : 0<D+1)
    omega
end Erdos561
end Mod82
section Mod83
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma exists_vertex_covering_many {N : ℕ} (G : SimpleGraph (Fin N)) (K U : Finset (Fin N))
    (hUK : U ⊆ K) (hUne : U.Nonempty) {δ : ℕ}
    (hmin : ∀ v ∈ K, δ ≤ (K.filter (fun w => G.Adj v w)).card) :
    ∃ v ∈ K, ((δ + 1) * U.card + K.card - 1) / K.card ≤
      (U.filter (fun u => u = v ∨ G.Adj v u)).card := by
  have hKne : K.Nonempty := hUne.mono hUK
  have hKpos : 0 < K.card := Finset.card_pos.mpr hKne
  have hdouble : (δ + 1) * U.card ≤ ∑ v ∈ K, (U.filter (fun u => u = v ∨ G.Adj v u)).card := by
    have hswap : ∑ v ∈ K, (U.filter (fun u => u = v ∨ G.Adj v u)).card =
        ∑ u ∈ U, (K.filter (fun v => u = v ∨ G.Adj v u)).card := by
      simp only [Finset.card_filter]; rw [Finset.sum_comm]
    rw [hswap]
    have hper : ∀ u ∈ U, δ + 1 ≤ (K.filter (fun v => u = v ∨ G.Adj v u)).card := by
      intro u hu
      have huK : u ∈ K := hUK hu
      have hsub : insert u (K.filter (fun w => G.Adj u w)) ⊆ K.filter (fun v => u = v ∨ G.Adj v u) := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | h2
        · exact Finset.mem_filter.mpr ⟨huK, Or.inl rfl⟩
        · rcases Finset.mem_filter.mp h2 with ⟨hvK, hadj⟩
          exact Finset.mem_filter.mpr ⟨hvK, Or.inr hadj.symm⟩
      have hnot : u ∉ K.filter (fun w => G.Adj u w) := fun h =>
        G.loopless.irrefl u (Finset.mem_filter.mp h).2
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot] at hc
      have hm := hmin u huK
      omega
    calc (δ + 1) * U.card = ∑ _u ∈ U, (δ + 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ u ∈ U, (K.filter (fun v => u = v ∨ G.Adj v u)).card := Finset.sum_le_sum hper
  obtain ⟨v, hvK, hvmax⟩ := Finset.exists_max_image K
    (fun v => (U.filter (fun u => u = v ∨ G.Adj v u)).card) hKne
  have hsum_le : ∑ w ∈ K, (U.filter (fun u => u = w ∨ G.Adj w u)).card ≤
      K.card * (U.filter (fun u => u = v ∨ G.Adj v u)).card := by
    calc ∑ w ∈ K, (U.filter (fun u => u = w ∨ G.Adj w u)).card
        ≤ ∑ _w ∈ K, (U.filter (fun u => u = v ∨ G.Adj v u)).card := Finset.sum_le_sum (fun w hw => hvmax w hw)
      _ = K.card * (U.filter (fun u => u = v ∨ G.Adj v u)).card := by rw [Finset.sum_const, smul_eq_mul]
  refine ⟨v, hvK, ?_⟩
  rw [Nat.div_le_iff_le_mul_add_pred hKpos]
  have hmul : K.card * (U.filter (fun u => u = v ∨ G.Adj v u)).card =
      (U.filter (fun u => u = v ∨ G.Adj v u)).card * K.card := Nat.mul_comm ..
  omega
def subGraphK_d {N : ℕ} (R : SimpleGraph (Fin N)) (Ks₁ : Finset (Finset (Fin N))) :
    SimpleGraph (Fin N) where
  Adj x y := R.Adj x y ∧ ∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K
  symm := ⟨fun _ _ ⟨h1, K, hK, hx, hy⟩ => ⟨h1.symm, K, hK, hy, hx⟩⟩
  loopless := ⟨fun x h => R.loopless.irrefl x h.1⟩
theorem dominating_kills_top_star {N D : ℕ} (hD : 2 ≤ D) {G : SimpleGraph (Fin N)}
    (hG_deg : ∀ v : Fin N, G.degree v ≤ D)
    {a b : List ℕ} (_ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hH_deg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    {U_R : Finset (Fin N)} (hUR_sub : U_R ⊆ K_star)
    (hUR_dom : ∀ x ∈ K_star, x ∈ U_R ∨ ∃ v ∈ U_R, G.Adj v x)
    (hUR_lt : U_R.card < (a.drop (∑ K ∈ Ks₁, K.card / 2)).length) :
    countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) D = 0 := by
  let W₁ := ∑ K ∈ Ks₁, K.card / 2
  let Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  let W₂ := ∑ K ∈ Ks₂, K.card / 2
  let H := deleteVertsEdges (delIntEdgesList G Ks) X
  by_contra hne
  have hpos : 1 ≤ countGe (b.drop (W₂ + X.card)) D := Nat.pos_of_ne_zero hne
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => G.Adj x y ∧
        ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_star ∧ y ∈ K_star ∧ (x ∈ U_R ∨ y ∈ U_R)))
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨K, hK', hx, hy⟩ => Or.inl ⟨K, hK', hy, hx⟩)
        (fun ⟨hx, hy, hu⟩ => Or.inr ⟨hy, hx, hu.symm⟩)⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  have hRle : R ≤ G := fun _ _ h => h.1
  rcases hArr R hRle with ⟨⟨c⟩⟩ | ⟨⟨c⟩⟩
  ·
    let RK₁ := subGraphK_d R Ks₁
    let I_K₁ := Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin a[i], RK₁.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    let I_UR := Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin (a[i] + 1), c ⟨i, l⟩ ∈ U_R)
    have hIK₁_le : I_K₁.card ≤ W₁ := star_absorb_le_half_sum (R_K := RK₁) c (fun _ _ h => h.2)
    have hIUR_le : I_UR.card ≤ U_R.card := stars_touching_le_card c U_R
    have hall : (Finset.univ : Finset (Fin a.length)) ⊆ I_K₁ ∪ I_UR := by
      intro i _
      have ha_pos : 0 < a[i] := isValidSeq_pos _ha i
      let l0 : Fin a[i] := ⟨0, ha_pos⟩
      have hRadj : R.Adj (c ⟨i, 0⟩) (c ⟨i, l0.succ⟩) :=
        c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l0)
      rcases hRadj.2 with hK1 | ⟨_, _, hx | hy⟩
      · exact Finset.mem_union_left _ (by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, l0, hRadj, hK1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hx⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l0.succ, hy⟩)
    have hc := le_trans (Finset.card_le_card hall) (Finset.card_union_le ..)
    rw [Finset.card_univ, Fintype.card_fin] at hc
    have hlen : (a.drop W₁).length = a.length - W₁ := List.length_drop ..
    have hUR_lt' : U_R.card < (a.drop W₁).length := hUR_lt
    omega
  ·
    let BK₂ := subGraphK_d (G \ R) Ks₂
    let I_K₂ := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin b[i], BK₂.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    let I_X := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ X)
    have hIK₂_le : I_K₂.card ≤ W₂ := star_absorb_le_half_sum (R_K := BK₂) c (fun _ _ h => h.2)
    have hIX_le : I_X.card ≤ X.card := stars_touching_le_card c X
    let BigB := Finset.univ.filter (fun i : Fin b.length => D ≤ b[i])
    have hBigB_sub : BigB ⊆ I_K₂ ∪ I_X := by
      intro i hi
      by_contra hnot
      have hnotK₂ : i ∉ I_K₂ := fun h => hnot (Finset.mem_union_left _ h)
      have hnotX : i ∉ I_X := fun h => hnot (Finset.mem_union_right _ h)
      have hDi : D ≤ b[i] := (Finset.mem_filter.mp hi).2
      have hleaf_inj : Function.Injective (fun l : Fin b[i] => c ⟨i, l.succ⟩) :=
        fun _ _ h => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
      by_cases hctrK : c ⟨i, 0⟩ ∈ K_star
      ·
        rcases hUR_dom (c ⟨i, 0⟩) hctrK with hctrU | ⟨v, hvU, hadj⟩
        ·
          have hsub : (Finset.univ : Finset (Fin b[i])).image (fun l => c ⟨i, l.succ⟩) ⊆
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
          have : H.degree (c ⟨i, 0⟩) ≤ D - 1 := hH_deg (c ⟨i, 0⟩)
          omega
        ·
          have hvG : v ∈ G.neighborFinset (c ⟨i, 0⟩) := (mem_neighborFinset ..).mpr hadj.symm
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
      ·
        have hsub : (Finset.univ : Finset (Fin b[i])).image (fun l => c ⟨i, l.succ⟩) ⊆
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
        have : H.degree (c ⟨i, 0⟩) ≤ D - 1 := hH_deg (c ⟨i, 0⟩)
        omega
    have hc := le_trans (Finset.card_le_card hBigB_sub) (Finset.card_union_le ..)
    have hBigB_eq : BigB.card = countGe b D := (countGe_eq_card_fin b D).symm
    have hcg : countGe (b.drop (W₂ + X.card)) D = countGe b D - (W₂ + X.card) :=
      ns_countGe_drop_antitone hb.2.2 (W₂ + X.card) D
    omega
theorem dominating_kills_top_star_symm {N D : ℕ} (_hD : 2 ≤ D) {G : SimpleGraph (Fin N)}
    (hG_deg : ∀ v : Fin N, G.degree v ≤ D)
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (_hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (_hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hH_deg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    {U_B : Finset (Fin N)} (hUB_sub : U_B ⊆ K_star)
    (hUB_dom : ∀ x ∈ K_star, x ∈ U_B ∨ ∃ v ∈ U_B, G.Adj v x)
    (hUB_lt : U_B.card < (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length) :
    countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) D = 0 := by
  let W₁ := ∑ K ∈ Ks₁, K.card / 2
  let Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  let W₂ := ∑ K ∈ Ks₂, K.card / 2
  let H := deleteVertsEdges (delIntEdgesList G Ks) X
  by_contra hne
  have hpos : 1 ≤ countGe (a.drop W₁) D := Nat.pos_of_ne_zero hne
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
  ·
    let BK₂ := subGraphK_d B Ks₂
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
    have hlen : (b.drop (W₂ + X.card)).length = b.length - (W₂ + X.card) := List.length_drop ..
    have hUB_lt' : U_B.card < (b.drop (W₂ + X.card)).length := hUB_lt
    omega
  ·
    let RK₁ := subGraphK_d (G \ B) Ks₁
    let I_K₁ := Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin a[i], RK₁.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
    have hIK₁_le : I_K₁.card ≤ W₁ := star_absorb_le_half_sum (R_K := RK₁) c (fun _ _ h => h.2)
    let BigA := Finset.univ.filter (fun i : Fin a.length => D ≤ a[i])
    have hBigA_sub : BigA ⊆ I_K₁ := by
      intro i hi
      by_contra hnotK₁
      have hDi : D ≤ a[i] := (Finset.mem_filter.mp hi).2
      have hleaf_inj : Function.Injective (fun l : Fin a[i] => c ⟨i, l.succ⟩) :=
        fun _ _ h => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
      have hnotX : ∀ l : Fin a[i], c ⟨i, 0⟩ ∉ X ∧ c ⟨i, l.succ⟩ ∉ X := fun l => by
        have hRadj : (G \ B).Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
          c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
        exact ⟨fun hx => hRadj.2 ⟨hRadj.1, Or.inr (Or.inl (Or.inl hx))⟩,
          fun hy => hRadj.2 ⟨hRadj.1, Or.inr (Or.inl (Or.inr hy))⟩⟩
      by_cases hctrK : c ⟨i, 0⟩ ∈ K_star
      · rcases hUB_dom (c ⟨i, 0⟩) hctrK with hctrU | ⟨v, hvU, hadj⟩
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
          have : H.degree (c ⟨i, 0⟩) ≤ D - 1 := hH_deg (c ⟨i, 0⟩)
          omega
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
        have : H.degree (c ⟨i, 0⟩) ≤ D - 1 := hH_deg (c ⟨i, 0⟩)
        omega
    have hc := Finset.card_le_card hBigA_sub
    have hBigA_eq : BigA.card = countGe a D := (countGe_eq_card_fin a D).symm
    have hcg : countGe (a.drop W₁) D = countGe a D - W₁ := ns_countGe_drop_antitone ha.2.2 W₁ D
    omega
end Erdos561
end Mod83
section Mod84
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private lemma matchingNum_bot {N : ℕ} : matchingNum (⊥ : SimpleGraph (Fin N)) = 0 := by
  obtain ⟨M, hMle, _, hMcard⟩ := hasMatchingOfSize_matchingNum (⊥ : SimpleGraph (Fin N))
  have hsub : M.edgeSet ⊆ (⊥ : SimpleGraph (Fin N)).edgeSet := SimpleGraph.edgeSet_mono hMle
  have h0 : (⊥ : SimpleGraph (Fin N)).edgeSet = ∅ := by simp
  rw [h0, Set.subset_empty_iff] at hsub; rw [← hMcard, hsub, Set.ncard_empty]
lemma nu_arrows_le_nu_add_one {N : ℕ} (G : SimpleGraph (Fin N))
    (hdeg : ∀ v : Fin N, G.degree v ≤ 2) {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hArr : ∀ R : SimpleGraph (Fin N), R ≤ G → p ≤ matchingNum R ∨ q ≤ matchingNum (G \ R)) :
    p + q - 1 ≤ matchingNum G + 1 := by
  have pos : p ≤ matchingNum G := (hArr G le_rfl).resolve_right (by
    rw [sdiff_self, matchingNum_bot]
    omega)
  obtain ⟨R, hR, red, split⟩ := deg_le_two_nu_split_succ G hdeg (p - 1)
  rw [Nat.min_eq_left (by omega : p - 1 ≤ matchingNum G)] at split
  have blue := (hArr R hR).resolve_left (by omega)
  omega
lemma layerW1_le_matchingNum_add_one {N : ℕ} {G : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, G.degree v ≤ 2) {F₀ : Finset (List ℕ × List ℕ)}
    (hF₀ : IsValidFam F₀) (hG : ArrowsFam G F₀) :
    layerW F₀ 1 ≤ matchingNum G + 1 := by
  by_cases h0 : layerW F₀ 1 = 0
  · omega
  have hne : F₀.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact h0 (by rw [hemp]; unfold layerW; simp [lenFam])
  obtain ⟨⟨a, b⟩, hmem, hpmax⟩ := Finset.exists_mem_eq_sup F₀ hne
    (fun q => layerW ({q} : Finset (List ℕ × List ℕ)) 1)
  have hWh : layerW F₀ 1 = layerW ({(a, b)} : Finset (List ℕ × List ℕ)) 1 := by
    rw [layerW_eq_sup_singleton hF₀ 1 le_rfl, hpmax]
  have hpos : 1 ≤ layerW ({(a, b)} : Finset (List ℕ × List ℕ)) 1 := by omega
  obtain ⟨U, V, hU1, hV1, hUV, _, _, hEq⟩ :=
    layerW_singleton_achieved (hF₀ _ hmem).1 (hF₀ _ hmem).2 le_rfl hpos
  have hU : U = 1 := by omega
  have hV : V = 1 := by omega
  subst hU; subst hV
  have ha := (hF₀ _ hmem).1; have hb := (hF₀ _ hmem).2
  change layerW ({(a, b)} : Finset (List ℕ × List ℕ)) 1 = countGe a 1 + countGe b 1 - 1 at hEq
  rw [ns_countGe_one_eq_length ha, ns_countGe_one_eq_length hb] at hEq
  have hle := nu_arrows_le_nu_add_one G hdeg (isValidSeq_length_pos ha) (isValidSeq_length_pos hb)
    (fun R hR => by
      rcases hG _ hmem R hR with ⟨⟨cR⟩⟩ | ⟨⟨cB⟩⟩
      · exact Or.inl (length_le_matchingNum_of_copy ha cR)
      · exact Or.inr (length_le_matchingNum_of_copy hb cB))
  omega
theorem degree_peel_sum_M1_plus_tau11_skip {N D s α₂ β₂ : ℕ}
    (hs4 : 4 ≤ s) (_hsD : s ≤ D) (hsum2 : α₂ + β₂ = 1)
    {H : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d' k : ℕ}
    {S' : Finset ℕ} (hS' : ∀ x ∈ S', x ≤ d')
    (hH : ArrowsFam H (shiftFam n m d' S' k))
    (αf βf : ℕ → ℕ)
    (hzo : ∀ h ∈ Finset.Icc 4 (s - 1),
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h))))
    (hhi : ∀ h ∈ Finset.Icc (s + 1) D, αf h + βf h = h - 1) :
    layerW (shiftFam n m d' S' k) 1 + tauAB H α₂ β₂ + tauAB H 1 1 +
      (∑ h ∈ Finset.Icc 4 (s - 1), tauAB H (αf h) (βf h)) +
      (∑ h ∈ Finset.Icc (s + 1) D, tauAB H (αf h) (βf h)) ≤ H.edgeSet.ncard + 1 := by
  have bound := degree_peel_with_tail (M := 2) (q := 3) (slack := 1) hn hm
    {1} (by simp) [(α₂, β₂), (1, 1)] (by simp) (by decide) le_rfl (fun _ => hs4) αf βf hzo hhi
    (fun G d S deg _ arr _ => by
      have width := layerW1_le_matchingNum_add_one deg (isValidFam_shiftFam hn hm d S k) arr
      have hit := matchingNum_add_tau10_add_tau11_le_edges G
      have eq : tauAB G α₂ β₂ = tauAB G 1 0 := by
        rcases (show (α₂ = 1 ∧ β₂ = 0) ∨ (α₂ = 0 ∧ β₂ = 1) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact tauAB_comm G 0 1
      simp only [Finset.sum_singleton, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, eq]
      omega) hS' hH (Nat.lt_succ_self _)
  simpa only [Finset.sum_singleton, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero, Nat.add_assoc] using bound
theorem degree_peel_sum_M1_plus_tau11 {N D α₂ β₂ : ℕ}
    (_hD3 : 3 ≤ D) (hsum2 : α₂ + β₂ = 1)
    {H : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d' k : ℕ}
    {S' : Finset ℕ} (hS' : ∀ x ∈ S', x ≤ d')
    (hH : ArrowsFam H (shiftFam n m d' S' k))
    (αf βf : ℕ → ℕ)
    (hzo : ∀ h ∈ Finset.Icc 4 D,
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h)))) :
    layerW (shiftFam n m d' S' k) 1 + tauAB H α₂ β₂ + tauAB H 1 1 +
      (∑ h ∈ Finset.Icc 4 D, tauAB H (αf h) (βf h)) ≤ H.edgeSet.ncard + 1 := by
  have bound := degree_peel_sum_M1_plus_tau11_skip (D := D + 1) (s := D + 1) (by omega) le_rfl
    hsum2 hn hm hS' hH αf βf (by simpa using hzo) (by simp)
  simpa using bound
end Erdos561
end Mod84
section Mod85
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma excessAbove_drop_le_sum {b : List ℕ} (hb_anti : List.Pairwise (· ≥ ·) b)
    (W M : ℕ) (J : Finset (Fin b.length)) (hJ : (b.drop W).length ≤ J.card) :
    excessAbove (b.drop W) M ≤ ∑ i ∈ J, (b[i] - M) := by
  let D := b.headD 0
  have hmax_b : ∀ x ∈ b, x ≤ D := by
    cases b with
    | nil => intro x hx; cases hx
    | cons hd tl =>
      intro x hx; simp only [D, List.headD_cons]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact le_rfl
      · exact (List.pairwise_cons.mp hb_anti).1 x hmem
  have hmax_drop : ∀ x ∈ b.drop W, x ≤ D := fun x hx => hmax_b x (List.mem_of_mem_drop hx)
  rw [excessAbove_eq_sum_countGe (b.drop W) M D hmax_drop]
  have hrhs : ∑ i ∈ J, (b[i] - M) =
      ∑ h ∈ Finset.Icc (M + 1) D, (J.filter (fun i : Fin b.length => h ≤ b[i])).card := by
    have hper : ∀ i ∈ J, b[i] - M =
        ∑ h ∈ Finset.Icc (M + 1) D, (if h ≤ b[i] then 1 else 0) := fun i _ => by
      have hiD : b[i] ≤ D := hmax_b _ (List.getElem_mem _)
      rw [Finset.sum_boole, Nat.cast_id]
      have heq : (Finset.Icc (M + 1) D).filter (fun h => h ≤ b[i]) = Finset.Icc (M + 1) b[i] := by
        ext h; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [heq, Nat.card_Icc]; omega
    calc ∑ i ∈ J, (b[i] - M)
        = ∑ i ∈ J, ∑ h ∈ Finset.Icc (M + 1) D, (if h ≤ b[i] then 1 else 0) :=
            Finset.sum_congr rfl hper
      _ = ∑ h ∈ Finset.Icc (M + 1) D, ∑ i ∈ J, (if h ≤ b[i] then 1 else 0) := Finset.sum_comm
      _ = ∑ h ∈ Finset.Icc (M + 1) D, (J.filter (fun i : Fin b.length => h ≤ b[i])).card := by
            refine Finset.sum_congr rfl (fun h _ => ?_); rw [Finset.sum_boole, Nat.cast_id]
  rw [hrhs]
  refine Finset.sum_le_sum (fun h _ => ?_)
  rw [ns_countGe_drop_antitone hb_anti W h, countGe_eq_card_fin]
  have hpart : (Finset.univ.filter (fun i : Fin b.length => h ≤ b[i])).card ≤
      (J.filter (fun i : Fin b.length => h ≤ b[i])).card + (Finset.univ \ J).card := by
    have hsub : Finset.univ.filter (fun i : Fin b.length => h ≤ b[i]) ⊆
        (J.filter (fun i : Fin b.length => h ≤ b[i])) ∪ (Finset.univ \ J) := by
      intro i hi
      by_cases hiJ : i ∈ J
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiJ, (Finset.mem_filter.mp hi).2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiJ⟩)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le ..)
  have hcompl : (Finset.univ \ J).card + J.card = b.length := by
    simpa [Fintype.card_fin] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J)
  rw [List.length_drop] at hJ
  omega
end Erdos561
end Mod85
