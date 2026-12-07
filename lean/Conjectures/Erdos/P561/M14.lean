import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Conjectures.Erdos.P561.M08
import Conjectures.Erdos.P561.M13
/- Adapted from github.com/rleshner/erdos-561 (1abd4cd12c3782d22916dbf41f4dfaf26c8f4cbc), MIT License, Copyright (c) 2026 Robert Leshner. -/
section Mod64
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private lemma degree_le_of_le_fin {N : ℕ} {G H : SimpleGraph (Fin N)} (hle : G ≤ H) (w : Fin N) :
    G.degree w ≤ H.degree w := degree_le_of_le hle
private lemma matchingNum_sdiff_edge_le {N : ℕ} (H : SimpleGraph (Fin N)) (u v : Fin N) :
    matchingNum H ≤ matchingNum (H \ SimpleGraph.fromEdgeSet {s(u, v)}) + 1 := by
  obtain ⟨M, hMle, hMdeg, hMc⟩ := hasMatchingOfSize_matchingNum H
  let M' : SimpleGraph (Fin N) := M \ SimpleGraph.fromEdgeSet {s(u, v)}
  have hM'le : M' ≤ H \ SimpleGraph.fromEdgeSet {s(u, v)} := fun x y ⟨h1, h2⟩ => ⟨hMle h1, h2⟩
  have hM'deg : ∀ w, M'.degree w ≤ 1 := fun w =>
    le_trans (degree_le_of_le (v := w) (fun _ _ h => h.1)) (hMdeg w)
  have hM'nu : M'.edgeSet.ncard ≤ matchingNum (H \ SimpleGraph.fromEdgeSet {s(u, v)}) :=
    le_matchingNum_of_hasMatchingOfSize ⟨M', hM'le, fun w => by convert hM'deg w, rfl⟩
  have hsub : M.edgeFinset \ M'.edgeFinset ⊆ {s(u, v)} := by
    intro e he
    rcases Finset.mem_sdiff.mp he with ⟨heM, heM'⟩
    induction e using Sym2.ind with | _ a b =>
    have hab : M.Adj a b := mem_edgeFinset.mp heM
    by_contra hne
    have hnotf : ¬ (SimpleGraph.fromEdgeSet {s(u, v)} : SimpleGraph (Fin N)).Adj a b := by
      simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
      intro h; exact hne (Finset.mem_singleton.mpr h.1)
    exact heM' (mem_edgeFinset.mpr ⟨hab, hnotf⟩)
  have hM'sub : M'.edgeFinset ⊆ M.edgeFinset := fun e he => by
    induction e using Sym2.ind with | _ a b => exact mem_edgeFinset.mpr (mem_edgeFinset.mp he).1
  have hdiff : (M.edgeFinset \ M'.edgeFinset).card ≤ 1 :=
    le_trans (Finset.card_le_card hsub) (by simp)
  have hcard := Finset.card_sdiff_add_card_eq_card hM'sub
  have hMeq : M.edgeFinset.card = M.edgeSet.ncard := by rw [← M.coe_edgeFinset, Set.ncard_coe_finset]
  have hM'eq : M'.edgeFinset.card = M'.edgeSet.ncard := by rw [← M'.coe_edgeFinset, Set.ncard_coe_finset]
  omega
private lemma matchingNum_sup_star_le {N : ℕ} (R₁ R₂ : SimpleGraph (Fin N)) (v : Fin N)
    (hstar : ∀ x y, R₁.Adj x y → x = v ∨ y = v) :
    matchingNum (R₁ ⊔ R₂) ≤ matchingNum R₂ + 1 := by
  obtain ⟨M, hMle, hMdeg, hMc⟩ := hasMatchingOfSize_matchingNum (R₁ ⊔ R₂)
  let M₂ : SimpleGraph (Fin N) := M ⊓ R₂
  have hM₂le : M₂ ≤ R₂ := inf_le_right
  have hM₂deg : ∀ w, M₂.degree w ≤ 1 := fun w =>
    le_trans (degree_le_of_le (v := w) inf_le_left) (hMdeg w)
  have hM₂nu : M₂.edgeSet.ncard ≤ matchingNum R₂ :=
    le_matchingNum_of_hasMatchingOfSize ⟨M₂, hM₂le, fun w => by convert hM₂deg w, rfl⟩
  have hsub : M₂.edgeFinset ⊆ M.edgeFinset := fun e he => by
    induction e using Sym2.ind with | _ a b => exact mem_edgeFinset.mpr (mem_edgeFinset.mp he).1
  have hdiff : (M.edgeFinset \ M₂.edgeFinset).card ≤ 1 := by
    have hcov : M.edgeFinset \ M₂.edgeFinset ⊆ M.incidenceFinset v := by
      intro e he
      rcases Finset.mem_sdiff.mp he with ⟨heM, heM₂⟩
      induction e using Sym2.ind with | _ a b =>
      have hab : M.Adj a b := mem_edgeFinset.mp heM
      have hnotR₂ : ¬ R₂.Adj a b := fun h2 => heM₂ (mem_edgeFinset.mpr ⟨hab, h2⟩)
      have hR₁ : R₁.Adj a b := (hMle hab).resolve_right hnotR₂
      rcases hstar a b hR₁ with rfl | rfl
      · exact M.mem_incidenceFinset.mpr ⟨hab, Sym2.mem_mk_left ..⟩
      · exact M.mem_incidenceFinset.mpr ⟨hab, Sym2.mem_mk_right ..⟩
    calc (M.edgeFinset \ M₂.edgeFinset).card
        ≤ (M.incidenceFinset v).card := Finset.card_le_card hcov
      _ = M.degree v := M.card_incidenceFinset_eq_degree v
      _ ≤ 1 := hMdeg v
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  have hMeq : M.edgeFinset.card = M.edgeSet.ncard := by rw [← M.coe_edgeFinset, Set.ncard_coe_finset]
  have hM₂eq : M₂.edgeFinset.card = M₂.edgeSet.ncard := by rw [← M₂.coe_edgeFinset, Set.ncard_coe_finset]
  omega
private lemma deg_le_two_peel_deg1 {N : ℕ} {H : SimpleGraph (Fin N)}
    {u : Fin N} (hu1 : H.degree u = 1) :
    ∃ (v : Fin N) (R₁ : SimpleGraph (Fin N)), R₁ ≤ H ∧ 1 ≤ R₁.edgeSet.ncard ∧
      (∀ x y, R₁.Adj x y → x = v ∨ y = v) ∧
      matchingNum (H \ R₁) + 1 = matchingNum H := by
  have hne : (H.neighborFinset u).Nonempty := Finset.card_pos.mp (by rw [H.card_neighborFinset_eq_degree]; omega)
  obtain ⟨v, hv⟩ := hne
  have huv : H.Adj u v := (mem_neighborFinset ..).mp hv
  have hu_only : ∀ w, H.Adj u w → w = v := fun w hw =>
    Finset.card_le_one.mp (by rw [H.card_neighborFinset_eq_degree]; omega)
      w ((mem_neighborFinset ..).mpr hw) v hv
  let R₁ : SimpleGraph (Fin N) :=
    { Adj := fun x y => H.Adj x y ∧ (x = v ∨ y = v)
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
      loopless := ⟨fun x h => H.loopless.irrefl x h.1⟩ }
  have hR₁le : R₁ ≤ H := fun _ _ h => h.1
  have hR₁pos : 1 ≤ R₁.edgeSet.ncard := by
    have hmem : s(u, v) ∈ R₁.edgeSet := ⟨huv, Or.inr rfl⟩
    have := Set.ncard_pos (s := R₁.edgeSet) (Set.toFinite _)
    exact this.mpr ⟨s(u, v), hmem⟩
  have hnu_ub : matchingNum H ≤ matchingNum (H \ R₁) + 1 := by
    have hEq : R₁ ⊔ (H \ R₁) = H := by
      ext x y; simp only [sup_adj, sdiff_adj]
      constructor
      · rintro (h1 | h2); exact hR₁le h1; exact h2.1
      · intro hxy; by_cases h : R₁.Adj x y; exact Or.inl h; exact Or.inr ⟨hxy, h⟩
    have := matchingNum_sup_star_le R₁ (H \ R₁) v (fun _ _ h => h.2)
    rwa [hEq] at this
  have hnu_lb : matchingNum (H \ R₁) + 1 ≤ matchingNum H := by
    obtain ⟨M, hMle, hMdeg, hMc⟩ := hasMatchingOfSize_matchingNum (H \ R₁)
    have hM_notv : ∀ w, ¬ M.Adj v w := fun w hvw => (hMle hvw).2 ⟨(hMle hvw).1, Or.inl rfl⟩
    have hM_notu : ∀ w, ¬ M.Adj u w := fun w huw => by
      have hwv := hu_only w (hMle huw).1
      subst hwv; exact hM_notv u huw.symm
    let M' : SimpleGraph (Fin N) := M ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
    have hM'le : M' ≤ H := by
      intro x y hxy
      rcases hxy with h1 | h2
      · exact (hMle h1).1
      · simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at h2
        rcases h2.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact huv; exact huv.symm
    have hM'deg : ∀ w, M'.degree w ≤ 1 := fun w => by
      by_cases hwu : w = u
      · have hsub : M'.neighborFinset w ⊆ {v} := fun z hz => by
          rw [hwu] at hz
          rcases (mem_neighborFinset ..).mp hz with h1 | h2
          · exact absurd h1 (hM_notu z)
          · simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at h2
            rcases h2.1 with ⟨_, rfl⟩ | ⟨huv', _⟩
            · exact Finset.mem_singleton_self z
            · exact absurd huv' (H.ne_of_adj huv)
        rw [← M'.card_neighborFinset_eq_degree]; exact le_trans (Finset.card_le_card hsub) (by simp)
      · by_cases hwv : w = v
        · have hsub : M'.neighborFinset w ⊆ {u} := fun z hz => by
            rw [hwv] at hz
            rcases (mem_neighborFinset ..).mp hz with h1 | h2
            · exact absurd h1 (hM_notv z)
            · simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at h2
              rcases h2.1 with ⟨hvu', _⟩ | ⟨_, rfl⟩
              · exact absurd hvu' (H.ne_of_adj huv).symm
              · exact Finset.mem_singleton_self z
          rw [← M'.card_neighborFinset_eq_degree]; exact le_trans (Finset.card_le_card hsub) (by simp)
        · have hsub : M'.neighborFinset w ⊆ M.neighborFinset w := fun z hz => by
            rcases (mem_neighborFinset ..).mp hz with h1 | h2
            · exact (mem_neighborFinset ..).mpr h1
            · simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at h2
              rcases h2.1 with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact absurd rfl hwu; exact absurd rfl hwv
          rw [← M'.card_neighborFinset_eq_degree]
          exact le_trans (Finset.card_le_card hsub) (by rw [M.card_neighborFinset_eq_degree]; exact hMdeg w)
    have hM'card : M.edgeSet.ncard + 1 ≤ M'.edgeSet.ncard := by
      have hnot : s(u, v) ∉ M.edgeFinset := fun h => hM_notu v (mem_edgeFinset.mp h)
      have hsub : insert s(u, v) M.edgeFinset ⊆ M'.edgeFinset := by
        intro e he
        rcases Finset.mem_insert.mp he with rfl | heM
        · exact mem_edgeFinset.mpr (Or.inr ⟨Set.mem_singleton _, H.ne_of_adj huv⟩)
        · induction e using Sym2.ind with | _ a b => exact mem_edgeFinset.mpr (Or.inl (mem_edgeFinset.mp heM))
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot] at hc
      have h1 : M.edgeFinset.card = M.edgeSet.ncard := by rw [← M.coe_edgeFinset, Set.ncard_coe_finset]
      have h2 : M'.edgeFinset.card = M'.edgeSet.ncard := by rw [← M'.coe_edgeFinset, Set.ncard_coe_finset]
      omega
    have hle := le_matchingNum_of_hasMatchingOfSize ⟨M', hM'le, fun w => by convert hM'deg w, rfl⟩
    omega
  exact ⟨v, R₁, hR₁le, hR₁pos, fun _ _ h => h.2, by omega⟩
private lemma deg_le_two_acyclic_nu_split {N : ℕ} :
    ∀ m : ℕ, ∀ (H : SimpleGraph (Fin N)), H.edgeSet.ncard = m →
      (∀ v : Fin N, H.degree v ≤ 2) →
      (∀ H' : SimpleGraph (Fin N), H' ≤ H → 1 ≤ H'.edgeSet.ncard → ∃ u : Fin N, H'.degree u = 1) →
      ∀ q : ℕ, ∃ R : SimpleGraph (Fin N), R ≤ H ∧ matchingNum R ≤ q ∧
        matchingNum (H \ R) + min q (matchingNum H) ≤ matchingNum H := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro H hm hdeg hacyc q
    by_cases hbase : q = 0 ∨ H.edgeSet.ncard = 0
    · refine ⟨⊥, bot_le, ?_, ?_⟩
      · obtain ⟨M, hMle, _, hMc⟩ := hasMatchingOfSize_matchingNum (⊥ : SimpleGraph (Fin N))
        have h0 := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hMle) (Set.toFinite _)
        rw [hMc, SimpleGraph.edgeSet_bot, Set.ncard_empty] at h0; omega
      · have hEq : H \ ⊥ = H := by ext x y; simp
        rw [hEq]
        rcases hbase with rfl | h0
        · simp
        · obtain ⟨M, hMle, _, hMc⟩ := hasMatchingOfSize_matchingNum H
          have := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hMle) (Set.toFinite _)
          omega
    · push Not at hbase
      obtain ⟨u, hu1⟩ := hacyc H le_rfl (by omega)
      obtain ⟨v, R₁, hR₁le, hR₁pos, hR₁star, hnu1⟩ := deg_le_two_peel_deg1 hu1
      have hcard_lt : (H \ R₁).edgeSet.ncard < m := by
        have hsub : R₁.edgeFinset ⊆ H.edgeFinset := fun e he => by
          induction e using Sym2.ind with | _ a b => exact mem_edgeFinset.mpr (hR₁le (mem_edgeFinset.mp he))
        have hsdiff : (H \ R₁).edgeFinset = H.edgeFinset \ R₁.edgeFinset := by
          ext e; induction e using Sym2.ind with | _ a b => simp [mem_edgeFinset]
        have hc := Finset.card_sdiff_add_card_eq_card hsub
        rw [← hsdiff] at hc
        have h1 : H.edgeFinset.card = H.edgeSet.ncard := by rw [← H.coe_edgeFinset, Set.ncard_coe_finset]
        have h2 : R₁.edgeFinset.card = R₁.edgeSet.ncard := by rw [← R₁.coe_edgeFinset, Set.ncard_coe_finset]
        have h3 : (H \ R₁).edgeFinset.card = (H \ R₁).edgeSet.ncard := by
          rw [← (H \ R₁).coe_edgeFinset, Set.ncard_coe_finset]
        omega
      obtain ⟨R', hR'le, hR'nu, hR'bd⟩ := ih (H \ R₁).edgeSet.ncard hcard_lt (H \ R₁) rfl
        (fun w => le_trans (degree_le_of_le_fin (G := H \ R₁) (H := H) (fun _ _ h => h.1) w) (hdeg w))
        (fun H' hH'le hpos => hacyc H' (le_trans hH'le (fun _ _ h => h.1)) hpos) (q - 1)
      refine ⟨R₁ ⊔ R', sup_le hR₁le (le_trans hR'le (fun _ _ h => h.1)), ?_, ?_⟩
      · have := matchingNum_sup_star_le R₁ R' v hR₁star; omega
      · have hEq : H \ (R₁ ⊔ R') = (H \ R₁) \ R' := by
          ext x y; simp only [sdiff_adj, sup_adj]; tauto
        rw [hEq]; omega
lemma matchingNum_disj_add {N : ℕ} (G₁ G₂ : SimpleGraph (Fin N))
    (hdisj : ∀ x y z, G₁.Adj x y → ¬ G₂.Adj x z) :
    matchingNum (G₁ ⊔ G₂) = matchingNum G₁ + matchingNum G₂ := by
  apply le_antisymm
  · obtain ⟨M, hMle, hMdeg, hMc⟩ := hasMatchingOfSize_matchingNum (G₁ ⊔ G₂)
    let M₁ := M ⊓ G₁; let M₂ := M ⊓ G₂
    have h1 : M₁.edgeSet.ncard ≤ matchingNum G₁ :=
      le_matchingNum_of_hasMatchingOfSize ⟨M₁, inf_le_right,
        fun w => by convert le_trans (degree_le_of_le (v := w) inf_le_left) (hMdeg w), rfl⟩
    have h2 : M₂.edgeSet.ncard ≤ matchingNum G₂ :=
      le_matchingNum_of_hasMatchingOfSize ⟨M₂, inf_le_right,
        fun w => by convert le_trans (degree_le_of_le (v := w) inf_le_left) (hMdeg w), rfl⟩
    have hcov : M.edgeFinset ⊆ M₁.edgeFinset ∪ M₂.edgeFinset := fun e he => by
      induction e using Sym2.ind with | _ a b =>
      have hab := mem_edgeFinset.mp he
      rcases hMle hab with h1' | h2'
      · exact Finset.mem_union_left _ (mem_edgeFinset.mpr ⟨hab, h1'⟩)
      · exact Finset.mem_union_right _ (mem_edgeFinset.mpr ⟨hab, h2'⟩)
    have hc := le_trans (Finset.card_le_card hcov) (Finset.card_union_le ..)
    have heq : M.edgeFinset.card = M.edgeSet.ncard := by rw [← M.coe_edgeFinset, Set.ncard_coe_finset]
    have heq1 : M₁.edgeFinset.card = M₁.edgeSet.ncard := by rw [← M₁.coe_edgeFinset, Set.ncard_coe_finset]
    have heq2 : M₂.edgeFinset.card = M₂.edgeSet.ncard := by rw [← M₂.coe_edgeFinset, Set.ncard_coe_finset]
    omega
  · obtain ⟨M₁, hM₁le, hM₁deg, hM₁c⟩ := hasMatchingOfSize_matchingNum G₁
    obtain ⟨M₂, hM₂le, hM₂deg, hM₂c⟩ := hasMatchingOfSize_matchingNum G₂
    have hdeg : ∀ w, (M₁ ⊔ M₂).degree w ≤ 1 := fun w => by
      by_cases h1 : ∃ z, M₁.Adj w z
      · rcases h1 with ⟨z, hz⟩
        have hsub : (M₁ ⊔ M₂).neighborFinset w ⊆ M₁.neighborFinset w := fun y hy => by
          rcases (mem_neighborFinset ..).mp hy with h1' | h2'
          · exact (mem_neighborFinset ..).mpr h1'
          · exact absurd (hM₂le h2') (hdisj w z y (hM₁le hz))
        rw [← (M₁ ⊔ M₂).card_neighborFinset_eq_degree]
        exact le_trans (Finset.card_le_card hsub) (by rw [M₁.card_neighborFinset_eq_degree]; exact hM₁deg w)
      · push Not at h1
        have hsub : (M₁ ⊔ M₂).neighborFinset w ⊆ M₂.neighborFinset w := fun y hy => by
          rcases (mem_neighborFinset ..).mp hy with h1' | h2'
          · exact absurd h1' (h1 y)
          · exact (mem_neighborFinset ..).mpr h2'
        rw [← (M₁ ⊔ M₂).card_neighborFinset_eq_degree]
        exact le_trans (Finset.card_le_card hsub) (by rw [M₂.card_neighborFinset_eq_degree]; exact hM₂deg w)
    have hdisjE : Disjoint M₁.edgeFinset M₂.edgeFinset := by
      rw [Finset.disjoint_left]; intro e he1 he2
      induction e using Sym2.ind with | _ a b =>
      exact hdisj a b b (hM₁le (mem_edgeFinset.mp he1)) (hM₂le (mem_edgeFinset.mp he2))
    have hEqE : (M₁ ⊔ M₂).edgeFinset = M₁.edgeFinset ∪ M₂.edgeFinset := by
      ext e; induction e using Sym2.ind with | _ a b => simp [mem_edgeFinset]
    have hle := le_matchingNum_of_hasMatchingOfSize ⟨M₁ ⊔ M₂, sup_le_sup hM₁le hM₂le,
      fun w => by convert hdeg w, rfl⟩
    have hc := Finset.card_union_of_disjoint hdisjE
    rw [← hEqE] at hc
    have heq : (M₁ ⊔ M₂).edgeFinset.card = (M₁ ⊔ M₂).edgeSet.ncard := by
      rw [← (M₁ ⊔ M₂).coe_edgeFinset, Set.ncard_coe_finset]
    have heq1 : M₁.edgeFinset.card = M₁.edgeSet.ncard := by rw [← M₁.coe_edgeFinset, Set.ncard_coe_finset]
    have heq2 : M₂.edgeFinset.card = M₂.edgeSet.ncard := by rw [← M₂.coe_edgeFinset, Set.ncard_coe_finset]
    omega
theorem deg_le_two_nu_split_succ {N : ℕ} (H : SimpleGraph (Fin N))
    (hdeg : ∀ v : Fin N, H.degree v ≤ 2) (q : ℕ) :
    ∃ R : SimpleGraph (Fin N), R ≤ H ∧ matchingNum R ≤ q ∧
      matchingNum (H \ R) + min q (matchingNum H) ≤ matchingNum H + 1 := by
  suffices hmain : ∀ m : ℕ, ∀ (H : SimpleGraph (Fin N)), H.edgeSet.ncard = m →
      (∀ v : Fin N, H.degree v ≤ 2) → ∀ q : ℕ,
      ∃ R : SimpleGraph (Fin N), R ≤ H ∧ matchingNum R ≤ q ∧
        matchingNum (H \ R) + min q (matchingNum H) ≤ matchingNum H + 1 by
    exact hmain H.edgeSet.ncard H rfl hdeg q
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro H hm hdegH q
    by_cases hbase : q = 0 ∨ H.edgeSet.ncard = 0
    · refine ⟨⊥, bot_le, ?_, ?_⟩
      · obtain ⟨M, hMle, _, hMc⟩ := hasMatchingOfSize_matchingNum (⊥ : SimpleGraph (Fin N))
        have h0 := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hMle) (Set.toFinite _)
        rw [hMc, SimpleGraph.edgeSet_bot, Set.ncard_empty] at h0; omega
      · have hEq : H \ ⊥ = H := by ext x y; simp
        rw [hEq]
        rcases hbase with rfl | h0
        · simp
        · obtain ⟨M, hMle, _, hMc⟩ := hasMatchingOfSize_matchingNum H
          have := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hMle) (Set.toFinite _)
          omega
    · push Not at hbase
      by_cases hdeg1 : ∃ u : Fin N, H.degree u = 1
      · obtain ⟨u, hu1⟩ := hdeg1
        obtain ⟨v, R₁, hR₁le, hR₁pos, hR₁star, hnu1⟩ := deg_le_two_peel_deg1 hu1
        have hcard_lt : (H \ R₁).edgeSet.ncard < m := by
          have hsub : R₁.edgeFinset ⊆ H.edgeFinset := fun e he => by
            induction e using Sym2.ind with | _ a b => exact mem_edgeFinset.mpr (hR₁le (mem_edgeFinset.mp he))
          have hsdiff : (H \ R₁).edgeFinset = H.edgeFinset \ R₁.edgeFinset := by
            ext e; induction e using Sym2.ind with | _ a b => simp [mem_edgeFinset]
          have hc := Finset.card_sdiff_add_card_eq_card hsub
          rw [← hsdiff] at hc
          have h1 : H.edgeFinset.card = H.edgeSet.ncard := by rw [← H.coe_edgeFinset, Set.ncard_coe_finset]
          have h2 : R₁.edgeFinset.card = R₁.edgeSet.ncard := by rw [← R₁.coe_edgeFinset, Set.ncard_coe_finset]
          have h3 : (H \ R₁).edgeFinset.card = (H \ R₁).edgeSet.ncard := by
            rw [← (H \ R₁).coe_edgeFinset, Set.ncard_coe_finset]
          omega
        obtain ⟨R', hR'le, hR'nu, hR'bd⟩ := ih (H \ R₁).edgeSet.ncard hcard_lt (H \ R₁) rfl
          (fun w => le_trans (degree_le_of_le_fin (G := H \ R₁) (H := H) (fun _ _ h => h.1) w) (hdegH w)) (q - 1)
        refine ⟨R₁ ⊔ R', sup_le hR₁le (le_trans hR'le (fun _ _ h => h.1)), ?_, ?_⟩
        · have := matchingNum_sup_star_le R₁ R' v hR₁star; omega
        · have hEq : H \ (R₁ ⊔ R') = (H \ R₁) \ R' := by ext x y; simp only [sdiff_adj, sup_adj]; tauto
          rw [hEq]; omega
      · push Not at hdeg1
        have he_ne : H.edgeSet.Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by omega)
        obtain ⟨e₀, he₀⟩ := he_ne
        induction e₀ using Sym2.ind with | _ u₀ v₀ =>
        have hu₀v₀ : H.Adj u₀ v₀ := he₀
        let C : SimpleGraph (Fin N) :=
          { Adj := fun x y => H.Adj x y ∧ H.Reachable u₀ x
            symm := ⟨fun x y ⟨h1, h2⟩ => ⟨h1.symm, h2.trans h1.reachable⟩⟩
            loopless := ⟨fun x h => H.loopless.irrefl x h.1⟩ }
        have hCle : C ≤ H := fun _ _ h => h.1
        have hdisj : ∀ x y z, C.Adj x y → ¬ (H \ C).Adj x z := fun x y z hC hrest =>
          hrest.2 ⟨hrest.1, hC.2⟩
        have hsup : C ⊔ (H \ C) = H := by
          ext x y; simp only [sup_adj, sdiff_adj]
          constructor
          · rintro (h1 | h2); exact h1.1; exact h2.1
          · intro hxy; by_cases h : C.Adj x y; exact Or.inl h; exact Or.inr ⟨hxy, h⟩
        have hnu_add : matchingNum H = matchingNum C + matchingNum (H \ C) := by
          conv_lhs => rw [← hsup]
          exact matchingNum_disj_add C (H \ C) hdisj
        have hCu₀v₀ : C.Adj u₀ v₀ := ⟨hu₀v₀, SimpleGraph.Reachable.refl u₀⟩
        have hC_pos : 1 ≤ C.edgeSet.ncard :=
          (Set.ncard_pos (Set.toFinite _)).mpr ⟨s(u₀, v₀), hCu₀v₀⟩
        by_cases hqC : matchingNum C ≤ q
        · have hcard_lt : (H \ C).edgeSet.ncard < m := by
            have hsub : C.edgeFinset ⊆ H.edgeFinset := fun e he => by
              induction e using Sym2.ind with | _ a b => exact mem_edgeFinset.mpr (hCle (mem_edgeFinset.mp he))
            have hsdiff : (H \ C).edgeFinset = H.edgeFinset \ C.edgeFinset := by
              ext e; induction e using Sym2.ind with | _ a b => simp [mem_edgeFinset]
            have hc := Finset.card_sdiff_add_card_eq_card hsub
            rw [← hsdiff] at hc
            have h1 : H.edgeFinset.card = H.edgeSet.ncard := by rw [← H.coe_edgeFinset, Set.ncard_coe_finset]
            have h2 : C.edgeFinset.card = C.edgeSet.ncard := by rw [← C.coe_edgeFinset, Set.ncard_coe_finset]
            have h3 : (H \ C).edgeFinset.card = (H \ C).edgeSet.ncard := by
              rw [← (H \ C).coe_edgeFinset, Set.ncard_coe_finset]
            omega
          obtain ⟨R', hR'le, hR'nu, hR'bd⟩ := ih (H \ C).edgeSet.ncard hcard_lt (H \ C) rfl
            (fun w => le_trans (degree_le_of_le_fin (G := H \ C) (H := H) (fun _ _ h => h.1) w) (hdegH w)) (q - matchingNum C)
          refine ⟨C ⊔ R', sup_le hCle (le_trans hR'le (fun _ _ h => h.1)), ?_, ?_⟩
          · have hdisjR : ∀ x y z, C.Adj x y → ¬ R'.Adj x z := fun x y z h1 h2 => hdisj x y z h1 (hR'le h2)
            rw [matchingNum_disj_add C R' hdisjR]; omega
          · have hEq : H \ (C ⊔ R') = (H \ C) \ R' := by ext x y; simp only [sdiff_adj, sup_adj]; tauto
            rw [hEq]; omega
        · push Not at hqC
          let C' : SimpleGraph (Fin N) := C \ SimpleGraph.fromEdgeSet {s(u₀, v₀)}
          have hC'le : C' ≤ C := fun _ _ h => h.1
          have hC'_acyc : ∀ H' : SimpleGraph (Fin N), H' ≤ C' → 1 ≤ H'.edgeSet.ncard →
              ∃ u : Fin N, H'.degree u = 1 := by
            intro H' hH'le hH'pos
            by_contra hno; push Not at hno
            have hH'2 : ∀ w, H'.degree w = 0 ∨ H'.degree w = 2 := fun w => by
              have hle := le_trans (degree_le_of_le (v := w) (le_trans hH'le (le_trans hC'le hCle))) (hdegH w)
              have hne := hno w; omega
            have hne' : H'.edgeSet.Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by omega)
            obtain ⟨e₁, he₁⟩ := hne'
            induction e₁ using Sym2.ind with | _ a₁ b₁ =>
            have hab₁ : H'.Adj a₁ b₁ := he₁
            have ha₁_reach : H.Reachable u₀ a₁ := (hC'le (hH'le hab₁)).2
            have ha₁_deg : H'.degree a₁ = 2 := by
              have hpos : 0 < H'.degree a₁ := by
                rw [← H'.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨b₁, (mem_neighborFinset ..).mpr hab₁⟩
              rcases hH'2 a₁ with h0 | h2; omega; exact h2
            have hstep : ∀ x y, H'.degree x = 2 → H.Adj x y → H'.Adj x y ∧ H'.degree y = 2 := by
              intro x y hx2 hxy
              have hsub : H'.neighborFinset x ⊆ H.neighborFinset x := fun z hz =>
                (mem_neighborFinset ..).mpr (hCle (hC'le (hH'le ((mem_neighborFinset ..).mp hz))))
              have hHdegx : H.degree x = 2 := by
                have := le_trans (le_of_eq hx2.symm) (degree_le_of_le (v := x) (le_trans hH'le (le_trans hC'le hCle)))
                have := hdegH x; omega
              have hEqN : H'.neighborFinset x = H.neighborFinset x := Finset.eq_of_subset_of_card_le hsub (by
                rw [H'.card_neighborFinset_eq_degree, H.card_neighborFinset_eq_degree]; omega)
              have hH'xy : H'.Adj x y := (mem_neighborFinset ..).mp (hEqN ▸ (mem_neighborFinset ..).mpr hxy)
              have hypos : 0 < H'.degree y := by
                rw [← H'.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨x, (mem_neighborFinset ..).mpr hH'xy.symm⟩
              exact ⟨hH'xy, by rcases hH'2 y with h0 | h2; omega; exact h2⟩
            have hwalk : ∀ {x y : Fin N}, H.Walk x y → H'.degree x = 2 → H'.degree y = 2 := by
              intro x y p
              induction p with
              | nil => exact id
              | cons hxy _ ihp => intro hx; exact ihp (hstep _ _ hx hxy).2
            have hu₀_deg : H'.degree u₀ = 2 := by
              obtain ⟨p⟩ := ha₁_reach.symm; exact hwalk p ha₁_deg
            have hH'u₀v₀ : H'.Adj u₀ v₀ := (hstep u₀ v₀ hu₀_deg hu₀v₀).1
            exact (hH'le hH'u₀v₀).2 ⟨Set.mem_singleton _, H.ne_of_adj hu₀v₀⟩
          obtain ⟨R, hRle, hRnu, hRbd⟩ := deg_le_two_acyclic_nu_split C'.edgeSet.ncard C' rfl
            (fun w => le_trans (degree_le_of_le_fin (le_trans hC'le hCle) w) (hdegH w)) hC'_acyc q
          refine ⟨R, le_trans hRle (le_trans hC'le hCle), hRnu, ?_⟩
          have hdisjCR : ∀ x y z, (C \ R).Adj x y → ¬ (H \ C).Adj x z := fun x y z h1 h2 => hdisj x y z h1.1 h2
          have hEqHR : H \ R = (C \ R) ⊔ (H \ C) := by
            ext x y; simp only [sdiff_adj, sup_adj]
            constructor
            · intro ⟨hH, hnR⟩
              by_cases hC : C.Adj x y; exact Or.inl ⟨hC, hnR⟩; exact Or.inr ⟨hH, hC⟩
            · rintro (⟨hC, hnR⟩ | ⟨hH, hnC⟩)
              · exact ⟨hCle hC, hnR⟩
              · exact ⟨hH, fun hR => hnC (hC'le (hRle hR))⟩
          have hnuHR : matchingNum (H \ R) = matchingNum (C \ R) + matchingNum (H \ C) := by
            rw [hEqHR]; exact matchingNum_disj_add (C \ R) (H \ C) hdisjCR
          have hCR_sdiff : (C \ R) \ SimpleGraph.fromEdgeSet {s(u₀, v₀)} = C' \ R := by
            ext x y; simp only [sdiff_adj, C']; tauto
          have hCR_le : matchingNum (C \ R) ≤ matchingNum (C' \ R) + 1 := by
            have := matchingNum_sdiff_edge_le (C \ R) u₀ v₀
            rwa [hCR_sdiff] at this
          have hC'nu_le : matchingNum C' ≤ matchingNum C :=
            matchingNum_mono hC'le
          have hC_le_C' : matchingNum C ≤ matchingNum C' + 1 := matchingNum_sdiff_edge_le C u₀ v₀
          have hq_le_C' : q ≤ matchingNum C' := by omega
          have hminC' : min q (matchingNum C') = q := Nat.min_eq_left hq_le_C'
          rw [hminC'] at hRbd
          omega
theorem matchingNum_add_tau10_add_tau11_le_edges {N : ℕ} (G : SimpleGraph (Fin N)) :
    matchingNum G + tauAB G 1 0 + tauAB G 1 1 ≤ G.edgeSet.ncard := by
  have bound := simultaneous_nu_tauAB_peel G 3 (fun _ => 1) (fun h => h-2)
    (fun h hh => by have := (Finset.mem_Icc.mp hh).1; omega)
  rw [show Finset.Icc 2 3 = {2,3} from by decide, Finset.sum_pair (by decide)] at bound
  exact (Nat.add_assoc ..).le.trans bound
end Erdos561
end Mod64
section Mod65
namespace Erdos561
lemma gap3_highdeg_nonempty_rows {D k m s' t' cb2 Wtop w_star budget eH eHR Sa' : ℕ}
    (hk : 1 ≤ k) (hkm : k + m ≤ D - 1)
    (hnot_full : ¬ (k = 1 ∧ m = D - 2))
    (hs' : s' ≤ w_star) (ht' : t' ≤ w_star) (ht'_pos : 1 ≤ t')
    (hcb2_t' : cb2 ≤ t')
    (hW_cb2 : Wtop + (cb2 - 1) ≤ budget)
    (hSa' : Sa' ≤ 2 * w_star + eHR) (heH : 2 * (t' - 1) + eHR ≤ eH) :
    Sa' + s' + m * (s' - 1) + (D - k - m) * (t' - 1) + k * (cb2 - 1) + Wtop ≤
      D * w_star + budget + eH := by
  have h1 : m * (s' - 1) ≤ m * w_star := Nat.mul_le_mul_left _ (by omega)
  by_cases hd2 : 2 ≤ D - k - m
  · have hd_sp : (D - k - m) * (t' - 1) = 2 * (t' - 1) + (D - k - m - 2) * (t' - 1) := by
      have heq : D - k - m = 2 + (D - k - m - 2) := by omega
      conv_lhs => rw [heq, Nat.add_mul]
    have hk_sp : k * (cb2 - 1) = (cb2 - 1) + (k - 1) * (cb2 - 1) := by
      have heq : k = 1 + (k - 1) := by omega
      conv_lhs => rw [heq, Nat.add_mul, one_mul]
    have h2 : (D - k - m - 2) * (t' - 1) ≤ (D - k - m - 2) * w_star := Nat.mul_le_mul_left _ (by omega)
    have h3 : (k - 1) * (cb2 - 1) ≤ (k - 1) * w_star := Nat.mul_le_mul_left _ (by omega)
    have hwD : 2 * w_star + w_star + m * w_star + (D - k - m - 2) * w_star + (k - 1) * w_star = D * w_star := by
      have heq : 2 + 1 + m + (D - k - m - 2) + (k - 1) = D := by omega
      calc _ = (2 + 1 + m + (D - k - m - 2) + (k - 1)) * w_star := by ring
        _ = D * w_star := by rw [heq]
    linarith only [hd_sp, hk_sp, h1, h2, h3, hwD, hSa', hs', heH, hW_cb2]
  · have hk2 : 2 ≤ k := by omega
    have hd1 : D - k - m = 1 := by omega
    rw [hd1, one_mul]
    have hk_sp : k * (cb2 - 1) = (cb2 - 1) + (cb2 - 1) + (k - 2) * (cb2 - 1) := by
      have heq : k = 1 + 1 + (k - 2) := by omega
      conv_lhs => rw [heq, Nat.add_mul, Nat.add_mul, one_mul]
    have h3 : (k - 2) * (cb2 - 1) ≤ (k - 2) * w_star := Nat.mul_le_mul_left _ (by omega)
    have hwD : 2 * w_star + w_star + m * w_star + (k - 2) * w_star = D * w_star := by
      have heq : 2 + 1 + m + (k - 2) = D := by omega
      calc _ = (2 + 1 + m + (k - 2)) * w_star := by ring
        _ = D * w_star := by rw [heq]
    have hcb_le_t : cb2 - 1 ≤ t' - 1 := by omega
    linarith only [hk_sp, h1, h3, hwD, hSa', hs', heH, hcb_le_t, hW_cb2]
lemma gap3_small_tau_nonempty_rows {D k m s' t' cb2 Wtop w_star budget eH tau Sa' : ℕ}
    (hD : 4 ≤ D) (hk : 1 ≤ k) (hkm : k + m ≤ D - 1)
    (hs' : s' ≤ w_star) (hs'_pos : 1 ≤ s') (ht' : t' ≤ w_star) (ht'_pos : 1 ≤ t')
    (hcb2_t' : cb2 ≤ t')
    (hW_cb2_pos : 1 ≤ cb2 → Wtop + cb2 ≤ budget)
    (hW_le_min : Wtop ≤ budget)
    (htau_eH : tau ≤ eH)
    (hiso : Sa' + s' + t' ≤ 2 * w_star + 2 + tau) :
    Sa' + s' + m * (s' - 1) + (D - k - m) * (t' - 1) + k * (cb2 - 1) + Wtop ≤
      D * w_star + budget + eH := by
  have hd1 : (D - k - m) * (t' - 1) = (t' - 1) + (D - k - m - 1) * (t' - 1) := by
    have heq : D - k - m = 1 + (D - k - m - 1) := by omega
    conv_lhs => rw [heq, Nat.add_mul, one_mul]
  have hk1 : k * (cb2 - 1) = (cb2 - 1) + (k - 1) * (cb2 - 1) := by
    have heq : k = 1 + (k - 1) := by omega
    conv_lhs => rw [heq, Nat.add_mul, one_mul]
  have h1 : m * (s' - 1) + m ≤ m * w_star := by
    calc m * (s' - 1) + m = m * ((s' - 1) + 1) := by rw [Nat.mul_add, mul_one]
      _ = m * s' := by rw [Nat.sub_add_cancel hs'_pos]
      _ ≤ m * w_star := Nat.mul_le_mul_left _ hs'
  have h2 : (D - k - m - 1) * (t' - 1) + (D - k - m - 1) ≤ (D - k - m - 1) * w_star := by
    calc (D - k - m - 1) * (t' - 1) + (D - k - m - 1) = (D - k - m - 1) * ((t' - 1) + 1) := by rw [Nat.mul_add, mul_one]
      _ = (D - k - m - 1) * t' := by rw [Nat.sub_add_cancel ht'_pos]
      _ ≤ (D - k - m - 1) * w_star := Nat.mul_le_mul_left _ ht'
  have h3 : (k - 1) * (cb2 - 1) ≤ (k - 1) * w_star := Nat.mul_le_mul_left _ (by omega)
  have hwD : 2 * w_star + m * w_star + (D - k - m - 1) * w_star + (k - 1) * w_star = D * w_star := by
    have heq : 2 + m + (D - k - m - 1) + (k - 1) = D := by omega
    calc 2 * w_star + m * w_star + (D - k - m - 1) * w_star + (k - 1) * w_star
        = (2 + m + (D - k - m - 1) + (k - 1)) * w_star := by ring
      _ = D * w_star := by rw [heq]
  have ht_sub : (t' - 1) + 1 = t' := Nat.sub_add_cancel ht'_pos
  by_cases hcb : 1 ≤ cb2
  · have hcb_sub : (cb2 - 1) + 1 = cb2 := Nat.sub_add_cancel hcb
    have hWcb := hW_cb2_pos hcb
    linarith only [hd1, hk1, h1, h2, h3, hwD, ht_sub, hcb_sub, hWcb, hiso, htau_eH]
  · have hcb0 : cb2 - 1 = 0 := by omega
    rw [hcb0] at hk1 h3 ⊢
    have hD2 : 1 ≤ m + (D - k - m - 1) ∨ 2 ≤ k := by omega
    rcases hD2 with hge1 | hk2
    · linarith only [hd1, hk1, h1, h2, h3, hwD, ht_sub, hW_le_min, hiso, htau_eH, hge1]
    · have h3' : (k - 1) * 0 + 1 ≤ (k - 1) * w_star := by
        simp only [mul_zero, zero_add]; exact le_trans (by omega) (Nat.mul_le_mul_left (k - 1) (by omega : 1 ≤ w_star))
      linarith only [hd1, hk1, h1, h2, h3', hwD, ht_sub, hW_le_min, hiso, htau_eH]
lemma gap3_lowdeg_two_rows {D m k s' t' cb2 Wtop w_star budget eH eHR k2 Sa' : ℕ}
    (hk : 2 ≤ k) (hkm : k + m ≤ D - 1)
    (hs' : s' ≤ w_star) (ht' : t' ≤ w_star) (ht'_pos : 1 ≤ t')
    (hcb2_t' : cb2 ≤ t') (hcb2_k2 : cb2 ≤ k2)
    (hW_cb2 : Wtop + (cb2 - 1) ≤ budget)
    (hSa' : Sa' ≤ 2 * w_star + eHR) (heH : (t' - 1) + k2 + eHR ≤ eH) :
    Sa' + s' + m * (s' - 1) + (D - k - m) * (t' - 1) + k * (cb2 - 1) + Wtop ≤
      D * w_star + budget + eH := by
  have h1 : m * (s' - 1) ≤ m * w_star := Nat.mul_le_mul_left m (by omega)
  have h2 : (D - k - m) * (t' - 1) = (t' - 1) + (D - k - m - 1) * (t' - 1) := by
    have heq : D - k - m = 1 + (D - k - m - 1) := by omega
    conv_lhs => rw [heq, Nat.add_mul, one_mul]
  have h3 : (D - k - m - 1) * (t' - 1) ≤ (D - k - m - 1) * w_star := Nat.mul_le_mul_left _ (by omega)
  have h4 : k * (cb2 - 1) ≤ (k - 2) * w_star + (cb2 - 1) + cb2 := by
    have hka : k * (cb2 - 1) = (k - 2) * (cb2 - 1) + 2 * (cb2 - 1) := by
      have heq : k = (k - 2) + 2 := by omega
      conv_lhs => rw [heq, Nat.add_mul]
    have hkb : (k - 2) * (cb2 - 1) ≤ (k - 2) * w_star := Nat.mul_le_mul_left _ (by omega)
    omega
  have hsum_w : 2 * w_star + w_star + m * w_star + (D - k - m - 1) * w_star + (k - 2) * w_star = D * w_star := by
    have heq : 2 + 1 + m + (D - k - m - 1) + (k - 2) = D := by omega
    calc 2 * w_star + w_star + m * w_star + (D - k - m - 1) * w_star + (k - 2) * w_star
        = (2 + 1 + m + (D - k - m - 1) + (k - 2)) * w_star := by ring
      _ = D * w_star := by rw [heq]
  linarith only [h1, h2, h3, h4, hsum_w, hs', hcb2_k2, hW_cb2, hSa', heH]
lemma gap3_lowdeg_small_matching_rows {D m k s' t' cb2 Wtop w_star e_const eH k2 Sa' : ℕ}
    (hD : 3 ≤ D) (hk : 1 ≤ k) (hkm : k + m ≤ D - 1)
    (hs' : s' ≤ w_star) (ht' : t' ≤ w_star) (ht'_pos : 1 ≤ t')
    (hcb2_t' : cb2 ≤ t') (hcb2_pos : 1 ≤ cb2) (hW_ec : Wtop ≤ e_const)
    (hiso : Sa' + s' + cb2 ≤ 2 * w_star + 2 + k2) (heH : k2 + t' ≤ eH) :
    Sa' + s' + m * (s' - 1) + (D - k - m) * (t' - 1) + k * (cb2 - 1) + Wtop ≤
      D * w_star + e_const + eH := by
  have hm_add : m * (s' - 1) + m ≤ m * w_star := by
    by_cases hs0 : 1 ≤ s'
    · calc m * (s' - 1) + m = m * ((s' - 1) + 1) := by rw [Nat.mul_add, mul_one]
        _ = m * s' := by rw [Nat.sub_add_cancel hs0]
        _ ≤ m * w_star := Nat.mul_le_mul_left m hs'
    · have hs'0 : s' = 0 := by omega
      subst hs'0; simp only [Nat.zero_sub, mul_zero, zero_add]
      exact Nat.le_mul_of_pos_right m (by omega)
  have h2 : (D - k - m) * (t' - 1) = (t' - 1) + (D - k - m - 1) * (t' - 1) := by
    have heq : D - k - m = 1 + (D - k - m - 1) := by omega
    conv_lhs => rw [heq, Nat.add_mul, one_mul]
  have h3 : (D - k - m - 1) * (t' - 1) + (D - k - m - 1) ≤ (D - k - m - 1) * w_star := by
    calc (D - k - m - 1) * (t' - 1) + (D - k - m - 1)
        = (D - k - m - 1) * ((t' - 1) + 1) := by rw [Nat.mul_add, mul_one]
      _ = (D - k - m - 1) * t' := by rw [Nat.sub_add_cancel ht'_pos]
      _ ≤ (D - k - m - 1) * w_star := Nat.mul_le_mul_left _ ht'
  have h4 : k * (cb2 - 1) = (cb2 - 1) + (k - 1) * (cb2 - 1) := by
    have heq : k = 1 + (k - 1) := by omega
    conv_lhs => rw [heq, Nat.add_mul, one_mul]
  have h5 : (k - 1) * (cb2 - 1) + (k - 1) ≤ (k - 1) * w_star := by
    calc (k - 1) * (cb2 - 1) + (k - 1)
        = (k - 1) * ((cb2 - 1) + 1) := by rw [Nat.mul_add, mul_one]
      _ = (k - 1) * cb2 := by rw [Nat.sub_add_cancel hcb2_pos]
      _ ≤ (k - 1) * w_star := Nat.mul_le_mul_left _ (by omega)
  have hsum_w : 2 * w_star + m * w_star + (D - k - m - 1) * w_star + (k - 1) * w_star = D * w_star := by
    have heq : 2 + m + (D - k - m - 1) + (k - 1) = D := by omega
    calc 2 * w_star + m * w_star + (D - k - m - 1) * w_star + (k - 1) * w_star
        = (2 + m + (D - k - m - 1) + (k - 1)) * w_star := by ring
      _ = D * w_star := by rw [heq]
  have hsub_t' : (t' - 1) + 1 = t' := Nat.sub_add_cancel ht'_pos
  have hsub_cb : (cb2 - 1) + 1 = cb2 := Nat.sub_add_cancel hcb2_pos
  have hD_ge : 1 ≤ m + (D - k - m - 1) + (k - 1) := by omega
  linarith
end Erdos561
end Mod65
section Mod66
namespace Erdos561
abbrev Sub3TrappedRegimeBounds (w r sp t g U nu_out b2 EC : ℕ) : Prop :=
  (r + U + g + 1 ≤ w ∧ w ≤ g + 1 + r + U + nu_out ∧
      2 * sp + 2 * t + 2 * EC + 2 * g + 2 * r ≤ 3 + b2 + 2 * nu_out) ∨
    (r + U + nu_out + g + 2 ≤ w ∧
      2 * sp + 2 * t + 3 * r + 3 * g + 2 * EC + U ≤ w + nu_out + b2) ∨
    (r + g + 1 ≤ w ∧ w ≤ g + r + U ∧
      2 * sp + 2 * t + 2 * EC + 2 * w ≤ 3 + 2 * U + b2 + 2 * nu_out) ∨
    (w ≤ g + r ∧
      2 * sp + 2 * t + 2 * EC + 2 * w ≤ 3 + 2 * U + b2 + 2 * nu_out)
abbrev Sub3RegimeBounds (w r sp t g U nu_out b2 EC cb3 eb3 ax1 : ℕ) : Prop :=
  (r + U + g + 1 ≤ w ∧ w ≤ g + 1 + r + U + nu_out ∧
      2 * sp + 2 * t + 2 * cb3 + 2 * EC + r ≤ 5 + 2 * U + b2 + 2 * nu_out) ∨
    (r + U + nu_out + g + 2 ≤ w ∧
      2 * sp + 2 * t + 2 * r + g + 2 * cb3 + 2 * EC ≤ w + U + nu_out + b2 + 2) ∨
    (r + g + 1 ≤ w ∧ w ≤ g + r + U ∧
      2 * sp + 2 * t + 2 * eb3 + 2 * EC + r ≤ 3 + 2 * U + b2 + 2 * nu_out ∧
      2 * sp + 2 * t + 2 * cb3 + 2 * w + 2 * EC ≤ 5 + 2 * g + r + 4 * U + b2 + 2 * nu_out) ∨
    (w ≤ g + r ∧
      2 * sp + 2 * t + 2 * eb3 + 2 * EC + ax1 ≤ 3 + 2 * U + b2 + 2 * nu_out)
end Erdos561
end Mod66
section Mod67
namespace Erdos561
theorem sub3a_case1A_arith_inCT
    {w r sp t c2 c3 g U e nu tau1 nu_out b2 bdef Dm2 slack EC EA UA Sca : ℕ}
    (hDm2 : 2 ≤ Dm2) (hsp : 1 ≤ sp) (hEC : 1 ≤ EC) (hg : g + 1 ≤ w)
    (hsp_U : sp ≤ U + tau1) (hc2_lo : r + 1 ≤ c2) (hc2_hi : c2 ≤ w)
    (ht_lo : r + 1 ≤ t) (ht_hi : t ≤ w) (hUt : U + tau1 + 2 + r ≤ t)
    (hc3_le : c3 ≤ c2) (hc3_pos : 1 ≤ c3)
    (htau_nu : tau1 ≤ nu) (hnt : nu + tau1 ≤ e) (he_ub : e ≤ nu + 2 * tau1)
    (hnu_out_le : nu_out ≤ nu) (hnu_bd : nu ≤ nu_out + b2)
    (he_lo_out : nu_out + b2 ≤ e) (he_ub_out : e ≤ b2 + nu_out + 2 * tau1)
    (hb2_bdef : b2 ≤ bdef) (hbdef_Dm2 : bdef ≤ Dm2) (hslack : Dm2 ≤ 2 * slack + bdef)
    (hnuG : nu_out + 2 ≤ r + sp + t) (h1A : w ≤ g + 1 + r + U + nu)
    (hHCLOSE : sp + t + tau1 + EC + g ≤ U + e)
    (hHCLOSE_nu : sp + t + EC + g ≤ U + nu + 1)
    (hatop : (c2 + Sca + sp + 2 * t ≤ w + r + 2 * U + e + 2 ∧
              nu + t ≤ r + U + e + 1 ∧ c3 + Sca ≤ 2 * w + 1) ∨
             (c2 + Sca + sp + t ≤ r + 2 * U + e + 1 ∧
              tau1 + t ≤ r + U + e + 1 ∧ 2 * c2 + Sca ≤ 2 * w + 1))
    (hTA : (EA = 0 ∧ UA = 0 ∧ c3 + Dm2 ≤ Sca + 1) ∨
           (1 ≤ EA ∧ EA + UA + Dm2 + c3 + w + r ≤ t + Sca + 1))
    (hreg : Sub3TrappedRegimeBounds w r sp t g U nu_out b2 EC) :
    sp + 2 * t + c2 + EC + EA ≤ w + r + 2 * U + e + slack + 2 := by
  rcases hatop with ⟨hA1, hA2, hA3⟩ | ⟨hA1, hA2, hA3⟩ <;>
  rcases hTA with ⟨rfl, rfl, hT1⟩ | ⟨hT0, hT1⟩ <;>
  rcases hreg with ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ <;>
  linarith
theorem sub3a_case1A_arith_notCT_inTA
    {w r sp t c2 c3 g U e nu tau1 nu_out b2 bdef Dm2 slack EC EA UA cb3 eb3 Sca : ℕ}
    (hDm2 : 2 ≤ Dm2) (hsp : 1 ≤ sp) (hEC : 1 ≤ EC) (hg : g + 1 ≤ w)
    (hsp_U : sp ≤ U + tau1) (hc2_lo : r + 1 ≤ c2) (hc2_hi : c2 ≤ w)
    (ht_lo : r + 1 ≤ t) (ht_hi : t ≤ w) (hUt : U + tau1 + 2 + r ≤ t)
    (hc3_le : c3 ≤ c2) (hc3_pos : 1 ≤ c3)
    (htau_nu : tau1 ≤ nu) (hnt : nu + tau1 ≤ e) (he_ub : e ≤ nu + 2 * tau1)
    (hnu_out_le : nu_out ≤ nu) (hnu_bd : nu ≤ nu_out + b2)
    (he_lo_out : nu_out + b2 ≤ e) (he_ub_out : e ≤ b2 + nu_out + 2 * tau1)
    (hb2_bdef : b2 ≤ bdef) (hbdef_Dm2 : bdef ≤ Dm2) (hslack : Dm2 ≤ 2 * slack + bdef)
    (hnuG : nu_out + 2 ≤ r + sp + t) (h1A : w ≤ g + 1 + r + U + nu)
    (hHCLOSE : sp + t + tau1 + EC ≤ U + e + 1)
    (hHCLOSE_nu : sp + t + EC ≤ U + nu + 2)
    (heb3_1 : cb3 ≤ r + U + eb3) (heb3_2 : eb3 ≤ cb3)
    (hatop : (c2 + Sca + sp + 2 * t ≤ w + r + 2 * U + e + 2 ∧
              nu + t ≤ r + U + e + 1 ∧ c3 + Sca ≤ 2 * w + 1) ∨
             (c2 + Sca + sp + t ≤ r + 2 * U + e + 1 ∧
              tau1 + t ≤ r + U + e + 1 ∧ 2 * c2 + Sca ≤ 2 * w + 1))
    (hTA_pos : 1 ≤ EA) (hTA_sum : EA + UA + Dm2 + w + r ≤ t + Sca)
    (hU_UA : U ≤ UA) (h3_TA : w + r + U + 2 ≤ c3 + t)
    (hreg : Sub3RegimeBounds w r sp t g U nu_out b2 EC cb3 eb3 (w - g - 1)) :
    sp + 2 * t + c2 + EC + EA ≤ w + r + 2 * U + e + slack + 2 := by
  rcases hatop with ⟨hA1, hA2, hA3⟩ | ⟨hA1, hA2, hA3⟩ <;>
  rcases hreg with ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3, hR4⟩ | ⟨hR1, hR2⟩ <;>
  linarith
theorem sub3a_case1A_arith_notCT_notTA_full_empty
    {w r sp t c2 c3 g U e nu tau1 nu_out b2 bdef Dm2 slack EC cb3 eb3 Sca W3 : ℕ}
    (hDm2 : 2 ≤ Dm2) (hsp : 1 ≤ sp) (hEC : 1 ≤ EC) (hg : g + 1 ≤ w)
    (hsp_U : sp ≤ U + tau1) (hc2_lo : r + 1 ≤ c2) (hc2_hi : c2 ≤ w)
    (ht_lo : r + 1 ≤ t) (ht_hi : t ≤ w) (hUt : U + tau1 + 2 + r ≤ t)
    (hc3_le : c3 ≤ c2) (hc3_pos : 1 ≤ c3)
    (htau_nu : tau1 ≤ nu) (hnt : nu + tau1 ≤ e) (he_ub : e ≤ nu + 2 * tau1)
    (hnu_out_le : nu_out ≤ nu) (hnu_bd : nu ≤ nu_out + b2)
    (he_lo_out : nu_out + b2 ≤ e) (he_ub_out : e ≤ b2 + nu_out + 2 * tau1)
    (hb2_bdef : b2 ≤ bdef) (hbdef_Dm2 : bdef ≤ Dm2) (hslack : Dm2 ≤ 2 * slack + bdef)
    (hnuG : nu_out + 2 ≤ r + sp + t) (h1A : w ≤ g + 1 + r + U + nu)
    (hHCLOSE : sp + t + tau1 + EC ≤ U + e + 1)
    (hHCLOSE_nu : sp + t + EC ≤ U + nu + 2)
    (heb3_1 : cb3 ≤ r + U + eb3) (heb3_2 : eb3 ≤ cb3)
    (hA1 : c2 + Sca + sp + 2 * t ≤ w + r + 2 * U + e + 2)
    (hA2 : nu + t ≤ r + U + e + 1) (hA3 : c3 + Sca ≤ 2 * w + 1)
    (hT1 : c3 + Dm2 ≤ Sca + 1)
    (hW3 : W3 ≤ c2 ∨ W3 + 1 ≤ c3 + t ∨ W3 + g + 1 ≤ w + cb3)
    (hreg : Sub3RegimeBounds w r sp t g U nu_out b2 EC cb3 eb3 (w - g - 1)) :
    sp + 2 * t + c2 + W3 + EC ≤ 2 * w + 2 * r + 3 * U + e + slack + 2 := by
  have hwg : (w - g - 1) + g + 1 = w := by omega
  rcases hW3 with h3a | h3b | h3c <;>
  rcases hreg with ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3, hR4⟩ | ⟨hR1, hR2⟩ <;>
  linarith
theorem sub3a_case1A_arith_notCT_notTA_full_ne
    {w r sp t c2 c3 g U e nu tau1 nu_out b2 bdef Dm2 slack EC EA UA cb3 eb3 Sca W3 : ℕ}
    (hDm2 : 2 ≤ Dm2) (hsp : 1 ≤ sp) (hEC : 1 ≤ EC) (hg : g + 1 ≤ w)
    (hsp_U : sp ≤ U + tau1) (hc2_lo : r + 1 ≤ c2) (hc2_hi : c2 ≤ w)
    (ht_lo : r + 1 ≤ t) (ht_hi : t ≤ w) (hUt : U + tau1 + 2 + r ≤ t)
    (hc3_le : c3 ≤ c2) (hc3_pos : 1 ≤ c3)
    (htau_nu : tau1 ≤ nu) (hnt : nu + tau1 ≤ e) (he_ub : e ≤ nu + 2 * tau1)
    (hnu_out_le : nu_out ≤ nu) (hnu_bd : nu ≤ nu_out + b2)
    (he_lo_out : nu_out + b2 ≤ e) (he_ub_out : e ≤ b2 + nu_out + 2 * tau1)
    (hb2_bdef : b2 ≤ bdef) (hbdef_Dm2 : bdef ≤ Dm2) (hslack : Dm2 ≤ 2 * slack + bdef)
    (hnuG : nu_out + 2 ≤ r + sp + t) (h1A : w ≤ g + 1 + r + U + nu)
    (hHCLOSE : sp + t + tau1 + EC ≤ U + e + 1)
    (hHCLOSE_nu : sp + t + EC ≤ U + nu + 2)
    (heb3_1 : cb3 ≤ r + U + eb3) (heb3_2 : eb3 ≤ cb3)
    (hA1 : c2 + Sca + sp + 2 * t ≤ w + r + 2 * U + e + 2)
    (hA2 : nu + t ≤ r + U + e + 1) (hA3 : c3 + Sca ≤ 2 * w + 1)
    (hT0 : 1 ≤ EA) (hT1 : EA + UA + Dm2 + c3 + w + r ≤ t + Sca + 1)
    (hW3 : W3 ≤ c2 ∨ W3 + 1 ≤ c3 + t ∨ W3 + g + 1 ≤ w + cb3)
    (hreg : Sub3RegimeBounds w r sp t g U nu_out b2 EC cb3 eb3 (w - g - 1)) :
    sp + 2 * t + c2 + W3 + EC + EA ≤ 2 * w + 2 * r + 3 * U + e + slack + 2 := by
  rcases hW3 with h3a | h3b | h3c <;>
  rcases hreg with ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3, hR4⟩ | ⟨hR1, hR2⟩ <;>
  linarith
theorem sub3a_case1A_arith_notCT_notTA_match_empty
    {w r sp t c2 c3 g U e nu tau1 nu_out b2 bdef Dm2 slack EC cb3 eb3 Sca W3 : ℕ}
    (hDm2 : 2 ≤ Dm2) (hsp : 1 ≤ sp) (hEC : 1 ≤ EC) (hg : g + 1 ≤ w)
    (hsp_U : sp ≤ U + tau1) (hc2_lo : r + 1 ≤ c2) (hc2_hi : c2 ≤ w)
    (ht_lo : r + 1 ≤ t) (ht_hi : t ≤ w) (hUt : U + tau1 + 2 + r ≤ t)
    (hc3_le : c3 ≤ c2) (hc3_pos : 1 ≤ c3)
    (htau_nu : tau1 ≤ nu) (hnt : nu + tau1 ≤ e) (he_ub : e ≤ nu + 2 * tau1)
    (hnu_out_le : nu_out ≤ nu) (hnu_bd : nu ≤ nu_out + b2)
    (he_lo_out : nu_out + b2 ≤ e) (he_ub_out : e ≤ b2 + nu_out + 2 * tau1)
    (hb2_bdef : b2 ≤ bdef) (hbdef_Dm2 : bdef ≤ Dm2) (hslack : Dm2 ≤ 2 * slack + bdef)
    (hnuG : nu_out + 2 ≤ r + sp + t) (h1A : w ≤ g + 1 + r + U + nu)
    (hHCLOSE : sp + t + tau1 + EC ≤ U + e + 1)
    (hHCLOSE_nu : sp + t + EC ≤ U + nu + 2)
    (heb3_1 : cb3 ≤ r + U + eb3) (heb3_2 : eb3 ≤ cb3)
    (hA1 : c2 + Sca + sp + t ≤ r + 2 * U + e + 1)
    (hA2 : tau1 + t ≤ r + U + e + 1) (hA3 : 2 * c2 + Sca ≤ 2 * w + 1)
    (hT1 : c3 + Dm2 ≤ Sca + 1)
    (hW3 : W3 ≤ c2 ∨ W3 + 1 ≤ c3 + t ∨ W3 + g + 1 ≤ w + cb3)
    (hreg : Sub3RegimeBounds w r sp t g U nu_out b2 EC cb3 eb3 (w - g - 1)) :
    sp + 2 * t + c2 + W3 + EC ≤ 2 * w + 2 * r + 3 * U + e + slack + 2 := by
  rcases hW3 with h3a | h3b | h3c <;>
  rcases hreg with ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3, hR4⟩ | ⟨hR1, hR2⟩ <;>
  linarith
theorem sub3a_case1A_arith_notCT_notTA_match_ne
    {w r sp t c2 c3 g U e nu tau1 nu_out b2 bdef Dm2 slack EC EA UA cb3 eb3 Sca W3 : ℕ}
    (hDm2 : 2 ≤ Dm2) (hsp : 1 ≤ sp) (hEC : 1 ≤ EC) (hg : g + 1 ≤ w)
    (hsp_U : sp ≤ U + tau1) (hc2_lo : r + 1 ≤ c2) (hc2_hi : c2 ≤ w)
    (ht_lo : r + 1 ≤ t) (ht_hi : t ≤ w) (hUt : U + tau1 + 2 + r ≤ t)
    (hc3_le : c3 ≤ c2) (hc3_pos : 1 ≤ c3)
    (htau_nu : tau1 ≤ nu) (hnt : nu + tau1 ≤ e) (he_ub : e ≤ nu + 2 * tau1)
    (hnu_out_le : nu_out ≤ nu) (hnu_bd : nu ≤ nu_out + b2)
    (he_lo_out : nu_out + b2 ≤ e) (he_ub_out : e ≤ b2 + nu_out + 2 * tau1)
    (hb2_bdef : b2 ≤ bdef) (hbdef_Dm2 : bdef ≤ Dm2) (hslack : Dm2 ≤ 2 * slack + bdef)
    (hnuG : nu_out + 2 ≤ r + sp + t) (h1A : w ≤ g + 1 + r + U + nu)
    (hHCLOSE : sp + t + tau1 + EC ≤ U + e + 1)
    (hHCLOSE_nu : sp + t + EC ≤ U + nu + 2)
    (heb3_1 : cb3 ≤ r + U + eb3) (heb3_2 : eb3 ≤ cb3)
    (hA1 : c2 + Sca + sp + t ≤ r + 2 * U + e + 1)
    (hA2 : tau1 + t ≤ r + U + e + 1) (hA3 : 2 * c2 + Sca ≤ 2 * w + 1)
    (hT0 : 1 ≤ EA) (hT1 : EA + UA + Dm2 + c3 + w + r ≤ t + Sca + 1)
    (hW3 : W3 ≤ c2 ∨ W3 + 1 ≤ c3 + t ∨ W3 + g + 1 ≤ w + cb3)
    (hreg : Sub3RegimeBounds w r sp t g U nu_out b2 EC cb3 eb3 (w - g - 1)) :
    sp + 2 * t + c2 + W3 + EC + EA ≤ 2 * w + 2 * r + 3 * U + e + slack + 2 := by
  rcases hW3 with h3a | h3b | h3c <;>
  rcases hreg with ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3, hR4⟩ | ⟨hR1, hR2⟩ <;>
  linarith
theorem sub3a_caseB_arith
    {w r sp t c2 c3 g U e nu tau1 nu_out b2 bdef Dm2 slack EC EA UA cb3 Sca W3 : ℕ}
    (hDm2 : 2 ≤ Dm2) (hsp : 1 ≤ sp) (hEC : 1 ≤ EC) (hg : g + 1 ≤ w)
    (hsp_U : sp ≤ U + tau1) (hc2_lo : r + 1 ≤ c2) (hc2_hi : c2 ≤ w)
    (ht_lo : r + 1 ≤ t) (ht_hi : t ≤ w) (hUt : U + tau1 + 2 + r ≤ t)
    (hc3_le : c3 ≤ c2) (hc3_pos : 1 ≤ c3) (hcb3_ub : cb3 ≤ sp + r + g + 1)
    (htau_nu : tau1 ≤ nu) (hnt : nu + tau1 ≤ e) (he_ub : e ≤ nu + 2 * tau1)
    (hnu_out_le : nu_out ≤ nu) (hnu_bd : nu ≤ nu_out + b2)
    (he_lo_out : nu_out + b2 ≤ e) (he_ub_out : e ≤ b2 + nu_out + 2 * tau1)
    (hb2_bdef : b2 ≤ bdef) (hbdef_Dm2 : bdef ≤ Dm2) (hslack : Dm2 ≤ 2 * slack + bdef)
    (hnuG : nu_out + 2 ≤ r + sp + t) (hB : r + g + U + nu + 2 ≤ w)
    (hatop : (c2 + Sca + sp + 2 * t ≤ w + r + 2 * U + e + 2 ∧
              c2 + Sca + 2 * sp + 4 * t ≤ 2 * r + 4 * U + 2 * e + 5 ∧
              2 * t ≤ 2 * r + 2 * U + e + 2 ∧
              nu + t ≤ r + U + e + 1 ∧ c3 + Sca ≤ 2 * w + 1) ∨
             (c2 + Sca + sp + t ≤ r + 2 * U + e + 1 ∧
              tau1 + t ≤ r + U + e + 1 ∧ 2 * c2 + Sca ≤ 2 * w + 1))
    (hcase3 :
      (2 * g + 3 * sp + 3 * r + 2 * t + 2 * EC ≤ w + 1 + nu ∧
        W3 ≤ w + r + U ∧
        ((EA = 0 ∧ UA = 0 ∧ c3 + Dm2 ≤ Sca + 1) ∨
         (1 ≤ EA ∧ EA + UA + Dm2 + c3 + w + r ≤ t + Sca + 1))) ∨
      (2 * g + 3 * sp + 3 * r + 2 * t + cb3 + 2 * EC ≤ w + 1 + U + nu ∧
        W3 ≤ w + r + U ∧
        1 ≤ EA ∧ EA + UA + Dm2 + w + r ≤ t + Sca ∧ U ≤ UA ∧ w + r + U + 2 ≤ c3 + t) ∨
      (2 * g + 3 * sp + 3 * r + 2 * t + cb3 + 2 * EC ≤ w + 1 + U + nu ∧
        (W3 ≤ c2 ∨ W3 + 1 ≤ c3 + t ∨ W3 + g + 1 ≤ w + cb3) ∧
        ((EA = 0 ∧ UA = 0 ∧ c3 + Dm2 ≤ Sca + 1) ∨
         (1 ≤ EA ∧ EA + UA + Dm2 + c3 + w + r ≤ t + Sca + 1)))) :
    sp + 2 * t + c2 + W3 + EC + EA ≤ 2 * w + 2 * r + 3 * U + e + slack + 2 := by
  rcases hatop with ⟨hA1, hAex, hA2t, hA2, hA3⟩ | ⟨hA1, hA2, hA3⟩ <;>
  rcases hcase3 with ⟨hB1, hW3, hTA⟩ | ⟨hB1, hW3, hT0, hT1, hU_UA, h3_TA⟩ | ⟨hB1, hW3, hTA⟩
  · rcases hTA with ⟨rfl, rfl, hT1⟩ | ⟨hT0, hT1⟩ <;> linarith
  · linarith
  · rcases hW3 with h3a | h3b | h3c <;> rcases hTA with ⟨rfl, rfl, hT1⟩ | ⟨hT0, hT1⟩ <;> linarith
  · rcases hTA with ⟨rfl, rfl, hT1⟩ | ⟨hT0, hT1⟩ <;> linarith
  · linarith
  · rcases hW3 with h3a | h3b | h3c <;> rcases hTA with ⟨rfl, rfl, hT1⟩ | ⟨hT0, hT1⟩ <;> linarith
end Erdos561
end Mod67
section Mod68
namespace Erdos561
theorem sub3b_arith_CT_empty_largeU
    {w r sp t c2 c3 U e nu tau1 nu_out tau1_out b2 bdef Dm2 slack EA ET W2 W3 : ℕ}
    (hDm2 : 2 ≤ Dm2) (hsp : 1 ≤ sp) (hsp_U : sp ≤ U + tau1)
    (hc3_lo : r + 1 ≤ c3) (hc3_c2 : c3 ≤ c2) (hc2_hi : c2 ≤ w + r)
    (ht_lo : r + 1 ≤ t) (ht_hi : t ≤ w) (hc3t : w + r + 2 ≤ c3 + t)
    (hW2_tau : W2 ≤ w + r + U + tau1) (hW2_max : W2 + 1 ≤ c2 + t ∨ W2 ≤ w + r + sp)
    (htau_nu : tau1 ≤ nu) (hnt : nu + tau1 ≤ e) (he_ub : e ≤ nu + 2 * tau1)
    (hnu_out_le : nu_out ≤ nu) (hnu_bd : nu ≤ nu_out + b2)
    (he_lo_out : nu_out + b2 ≤ e) (he_ub_out : e ≤ b2 + nu_out + 2 * tau1)
    (htau1o_le : tau1_out ≤ tau1) (htau1o_nu : tau1_out ≤ nu_out)
    (he_lo_o2 : nu_out + tau1_out + b2 ≤ e) (he_ub_o2 : e ≤ b2 + nu_out + 2 * tau1_out)
    (hb2_bdef : b2 ≤ bdef) (hbdef_Dm2 : bdef ≤ Dm2) (hslack : Dm2 ≤ 2 * slack + bdef)
    (hnuG : nu_out + 2 ≤ r + sp + t)
    (hEA : 1 ≤ EA) (hEA_ET : EA + w ≤ t + ET)
    (hET1 : 2 * sp + 2 * t + ET + 2 * tau1 ≤ 2 * U + 2 * e + 1)
    (hET2 : 2 * sp + 2 * t + ET ≤ 2 * U + 2 * nu + 3)
    (hET3 : 2 * sp + ET + 1 ≤ 2 * U + 2 * tau1)
    (hlargeU : t ≤ r + U)
    (hLU1 : sp + c2 + 2 * t + ET ≤ w + 2 * U + e + 1)
    (hLU2 : ET + 4 * r + Dm2 + 5 ≤ 2 * w + bdef)
    (hLU3 : 3 * c3 + 3 * t + ET + Dm2 ≤ 2 * w + 2 * r + 3 * U + bdef + 4)
    (hLU4 : 3 * c2 + 3 * t + ET + Dm2 ≤ 2 * w + 2 * r + 3 * U + 3 * tau1_out + b2 + bdef + 4) :
    (w + r + U + 2 ≤ c3 + t →
      sp + t + W2 + EA ≤ w + r + 2 * U + e + slack + 1) ∧
    (W3 ≤ w + r + U →
      sp + t + W2 + W3 + EA ≤ 2 * w + 2 * r + 3 * U + e + slack + 1) := by
  constructor
  · intro h3; rcases hW2_max with hW | hW <;> linarith
  · intro h3; rcases hW2_max with hW | hW <;> linarith
theorem sub3b_arith_caseB_largeU
    {w r sp t c2 c3 g U e nu tau1 nu_out tau1_out b2 bdef Dm2 slack EC EA ET cb3 W2 W3 : ℕ}
    (hDm2 : 2 ≤ Dm2) (hsp : 1 ≤ sp) (hEC : 1 ≤ EC) (hg : g + 1 ≤ w) (hsp_U : sp ≤ U + tau1)
    (hc3_lo : r + 1 ≤ c3) (hc3_c2 : c3 ≤ c2) (hc2_hi : c2 ≤ w + r)
    (ht_lo : r + 1 ≤ t) (ht_hi : t ≤ w) (hc3t : w + r + 2 ≤ c3 + t)
    (hW2_tau : W2 ≤ w + r + U + tau1) (hW2_max : W2 + 1 ≤ c2 + t ∨ W2 ≤ w + r + sp)
    (htau_nu : tau1 ≤ nu) (hnt : nu + tau1 ≤ e) (he_ub : e ≤ nu + 2 * tau1)
    (hnu_out_le : nu_out ≤ nu) (hnu_bd : nu ≤ nu_out + b2)
    (he_lo_out : nu_out + b2 ≤ e) (he_ub_out : e ≤ b2 + nu_out + 2 * tau1)
    (htau1o_le : tau1_out ≤ tau1) (htau1o_nu : tau1_out ≤ nu_out)
    (he_lo_o2 : nu_out + tau1_out + b2 ≤ e) (he_ub_o2 : e ≤ b2 + nu_out + 2 * tau1_out)
    (hb2_bdef : b2 ≤ bdef) (hbdef_Dm2 : bdef ≤ Dm2) (hslack : Dm2 ≤ 2 * slack + bdef)
    (hnuG : nu_out + 2 ≤ r + sp + t) (hcaseB : r + g + U + nu + 2 ≤ w)
    (hcb3_ub : cb3 ≤ sp + r + g + 1)
    (hEA : 1 ≤ EA) (hEA_ET : EA + w ≤ t + ET)
    (hET1 : 2 * sp + 2 * t + ET + 2 * tau1 ≤ 2 * U + 2 * e + 1)
    (hET2 : 2 * sp + 2 * t + ET ≤ 2 * U + 2 * nu + 3)
    (hET3 : 2 * sp + ET + 1 ≤ 2 * U + 2 * tau1)
    (hlargeU : t ≤ r + U)
    (hLU1 : sp + c2 + 2 * t + ET ≤ w + 2 * U + e + 1)
    (hLU2 : ET + 4 * r + Dm2 + 5 ≤ 2 * w + bdef)
    (hLU3 : 3 * c3 + 3 * t + ET + Dm2 ≤ 2 * w + 2 * r + 3 * U + bdef + 4)
    (hLU4 : 3 * c2 + 3 * t + ET + Dm2 ≤ 2 * w + 2 * r + 3 * U + 3 * tau1_out + b2 + bdef + 4) :
    (g + r + U + 2 ≤ cb3 → 2 * g + 3 * sp + 3 * r + 2 * t + 2 * EC ≤ w + 1 + nu →
      sp + t + W2 + EC + EA ≤ w + r + 2 * U + e + slack + 1) ∧
    (g + r + 2 ≤ cb3 → 2 * g + 3 * sp + 3 * r + 2 * t + cb3 + 2 * EC ≤ w + 1 + U + nu →
      w + r + U + 2 ≤ c3 + t →
      sp + t + W2 + EC + EA ≤ w + r + 2 * U + e + slack + 1) ∧
    (3 ≤ Dm2 → g + r + 2 ≤ cb3 → 2 * g + 3 * sp + 3 * r + 2 * t + cb3 + 2 * EC ≤ w + 1 + U + nu →
      W3 ≤ w + r + U → (W3 ≤ c2 ∨ W3 + 1 ≤ c3 + t ∨ W3 + g + 1 ≤ w + cb3) →
      sp + t + W2 + W3 + EC + EA ≤ 2 * w + 2 * r + 3 * U + e + slack + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h1 h2; rcases hW2_max with hW | hW <;> linarith
  · intro h1 h2 h3; rcases hW2_max with hW | hW <;> linarith
  · intro hD3 h1 h2 h3 hW3; rcases hW2_max with hW | hW <;> rcases hW3 with h3' | h3' | h3' <;> linarith
theorem sub3b_arith_case1A_largeU_3inCT
    {w r sp t c2 c3 g U e nu tau1 nu_out tau1_out b2 bdef Dm2 slack EC EA ET cb3 W2 : ℕ}
    (hDm2 : 2 ≤ Dm2) (hsp : 1 ≤ sp) (hEC : 1 ≤ EC) (hg : g + 1 ≤ w) (hsp_U : sp ≤ U + tau1)
    (hc3_lo : r + 1 ≤ c3) (hc3_c2 : c3 ≤ c2) (hc2_hi : c2 ≤ w + r)
    (ht_lo : r + 1 ≤ t) (ht_hi : t ≤ w) (hc3t : w + r + 2 ≤ c3 + t)
    (hW2_tau : W2 ≤ w + r + U + tau1) (hW2_max : W2 + 1 ≤ c2 + t ∨ W2 ≤ w + r + sp)
    (htau_nu : tau1 ≤ nu) (hnt : nu + tau1 ≤ e) (he_ub : e ≤ nu + 2 * tau1)
    (hnu_out_le : nu_out ≤ nu) (hnu_bd : nu ≤ nu_out + b2)
    (he_lo_out : nu_out + b2 ≤ e) (he_ub_out : e ≤ b2 + nu_out + 2 * tau1)
    (htau1o_le : tau1_out ≤ tau1) (htau1o_nu : tau1_out ≤ nu_out)
    (he_lo_o2 : nu_out + tau1_out + b2 ≤ e) (he_ub_o2 : e ≤ b2 + nu_out + 2 * tau1_out)
    (hb2_bdef : b2 ≤ bdef) (hbdef_Dm2 : bdef ≤ Dm2) (hslack : Dm2 ≤ 2 * slack + bdef)
    (hnuG : nu_out + 2 ≤ r + sp + t) (h1A : w ≤ g + 1 + r + U + nu)
    (hcb3_lo : g + r + U + 2 ≤ cb3) (hcb3_ub : cb3 ≤ sp + r + g + 1)
    (hHCLOSE : sp + t + tau1 + EC + g ≤ U + e)
    (hHCLOSE_nu : sp + t + EC + g ≤ U + nu + 1)
    (hEA : 1 ≤ EA) (hEA_ET : EA + w ≤ t + ET)
    (hET1 : 2 * sp + 2 * t + ET + 2 * tau1 ≤ 2 * U + 2 * e + 1)
    (hET2 : 2 * sp + 2 * t + ET ≤ 2 * U + 2 * nu + 3)
    (hET3 : 2 * sp + ET + 1 ≤ 2 * U + 2 * tau1)
    (hlargeU : t ≤ r + U)
    (hLU1 : sp + c2 + 2 * t + ET ≤ w + 2 * U + e + 1)
    (hLU2 : ET + 4 * r + Dm2 + 5 ≤ 2 * w + bdef)
    (hLU3 : 3 * c3 + 3 * t + ET + Dm2 ≤ 2 * w + 2 * r + 3 * U + bdef + 4)
    (hLU4 : 3 * c2 + 3 * t + ET + Dm2 ≤ 2 * w + 2 * r + 3 * U + 3 * tau1_out + b2 + bdef + 4)
    (hmb_R1 : r + U + g + 1 ≤ w →
      2 * sp + 2 * t + 2 * EC + 2 * g + 2 * r + 2 * tau1 ≤ 2 * e + 1 ∧
      2 * sp + 2 * t + 2 * EC + 2 * g + 2 * r ≤ 2 * nu + 3)
    (hmb_R23 : w ≤ g + r + U → 2 * sp + 2 * t + 2 * EC + 2 * w ≤ 2 * U + 2 * nu + 3)
    (hreg : Sub3TrappedRegimeBounds w r sp t g U nu_out b2 EC) :
    sp + t + W2 + EC + EA ≤ w + r + 2 * U + e + slack + 1 := by
  rcases hreg with ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩
  · obtain ⟨hM1, hM2⟩ := hmb_R1 hR1; rcases hW2_max with hW | hW <;> linarith
  · obtain ⟨hM1, hM2⟩ := hmb_R1 (by linarith only [hR1]); rcases hW2_max with hW | hW <;> linarith
  · have hM := hmb_R23 hR2; rcases hW2_max with hW | hW <;> linarith
  · rcases hW2_max with hW | hW <;> linarith
theorem sub3b_arith_case1A_largeU_3inTA
    {w r sp t c2 c3 g ax1 U e nu tau1 nu_out tau1_out b2 bdef Dm2 slack EC EA ET cb3 eb3 W2 : ℕ}
    (hDm2 : 2 ≤ Dm2) (hsp : 1 ≤ sp) (hEC : 1 ≤ EC) (hax1 : ax1 + g + 1 = w) (hsp_U : sp ≤ U + tau1)
    (hc3_lo : r + 1 ≤ c3) (hc3_c2 : c3 ≤ c2) (hc2_hi : c2 ≤ w + r)
    (ht_lo : r + 1 ≤ t) (ht_hi : t ≤ w) (hc3t : w + r + 2 ≤ c3 + t)
    (hW2_tau : W2 ≤ w + r + U + tau1) (hW2_max : W2 + 1 ≤ c2 + t ∨ W2 ≤ w + r + sp)
    (htau_nu : tau1 ≤ nu) (hnt : nu + tau1 ≤ e) (he_ub : e ≤ nu + 2 * tau1)
    (hnu_out_le : nu_out ≤ nu) (hnu_bd : nu ≤ nu_out + b2)
    (he_lo_out : nu_out + b2 ≤ e) (he_ub_out : e ≤ b2 + nu_out + 2 * tau1)
    (htau1o_le : tau1_out ≤ tau1) (htau1o_nu : tau1_out ≤ nu_out)
    (he_lo_o2 : nu_out + tau1_out + b2 ≤ e) (he_ub_o2 : e ≤ b2 + nu_out + 2 * tau1_out)
    (hb2_bdef : b2 ≤ bdef) (hbdef_Dm2 : bdef ≤ Dm2) (hslack : Dm2 ≤ 2 * slack + bdef)
    (hnuG : nu_out + 2 ≤ r + sp + t) (h1A : w ≤ g + 1 + r + U + nu)
    (hcb3_lo : g + r + 2 ≤ cb3) (hcb3_ub : cb3 ≤ sp + r + g + 1)
    (heb3_1 : cb3 ≤ r + U + eb3) (heb3_2 : eb3 ≤ cb3) (heb3_ub : eb3 ≤ 2 * g + 2)
    (hHCLOSE : sp + t + tau1 + EC ≤ U + e + 1)
    (hHCLOSE_nu : sp + t + EC ≤ U + nu + 2)
    (hEA : 1 ≤ EA) (hEA_ET : EA + w ≤ t + ET) (h3_TA : w + r + U + 2 ≤ c3 + t)
    (hET1 : 2 * sp + 2 * t + ET + 2 * tau1 ≤ 2 * U + 2 * e + 1)
    (hET2 : 2 * sp + 2 * t + ET ≤ 2 * U + 2 * nu + 3)
    (hET3 : 2 * sp + ET + 1 ≤ 2 * U + 2 * tau1)
    (hlargeU : t ≤ r + U)
    (hLU1 : sp + c2 + 2 * t + ET ≤ w + 2 * U + e + 1)
    (hLU2 : ET + 4 * r + Dm2 + 5 ≤ 2 * w + bdef)
    (hLU3 : 3 * c3 + 3 * t + ET + Dm2 ≤ 2 * w + 2 * r + 3 * U + bdef + 4)
    (hLU4 : 3 * c2 + 3 * t + ET + Dm2 ≤ 2 * w + 2 * r + 3 * U + 3 * tau1_out + b2 + bdef + 4)
    (hmb_R1 : r + U + g + 1 ≤ w →
      2 * sp + 2 * t + 2 * cb3 + 2 * EC + r + 2 * tau1 ≤ 2 * U + 2 * e + 3 ∧
      2 * sp + 2 * t + 2 * cb3 + 2 * EC + r ≤ 2 * U + 2 * nu + 5)
    (hmb_R2 : r + g + 1 ≤ w → w ≤ g + r + U →
      2 * sp + 2 * t + 2 * eb3 + 2 * EC + r ≤ 2 * U + 2 * nu + 3 ∧
      2 * sp + 2 * t + 2 * cb3 + 2 * w + 2 * EC ≤ 2 * g + r + 4 * U + 2 * nu + 5)
    (hmb_R3 : w ≤ g + r → 2 * sp + 2 * t + 2 * eb3 + 2 * EC + ax1 ≤ 2 * U + 2 * nu + 3)
    (hreg : Sub3RegimeBounds w r sp t g U nu_out b2 EC cb3 eb3 ax1) :
    sp + t + W2 + EC + EA ≤ w + r + 2 * U + e + slack + 1 := by
  rcases hreg with ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3, hR4⟩ | ⟨hR1, hR2⟩
  · rcases hW2_max with hW | hW <;> linarith
  · rcases hW2_max with hW | hW <;> linarith
  · rcases hW2_max with hW | hW <;> linarith
  · rcases hW2_max with hW | hW <;> linarith
private lemma sub3b_arith_case1A_largeU_3out_c2t
    {w r sp t c2 c3 g ax1 U e nu tau1 nu_out tau1_out b2 bdef Dm2 slack EC EA ET cb3 eb3 W2 W3 : ℕ}
    (hax1 : ax1 + g + 1 = w)
    (hc2_hi : c2 ≤ w + r)
    (ht_hi : t ≤ w) (hc3t : w + r + 2 ≤ c3 + t)
    (hW2_c2t : W2 + 1 ≤ c2 + t)
    (hW3_le : W3 ≤ w + r + U) (hW3_max : W3 ≤ c2 ∨ W3 + 1 ≤ c3 + t ∨ W3 + g + 1 ≤ w + cb3)
    (hnt : nu + tau1 ≤ e)
    (hnu_out_le : nu_out ≤ nu)
    (htau1o_le : tau1_out ≤ tau1)
    (he_lo_o2 : nu_out + tau1_out + b2 ≤ e)
    (hbdef_Dm2 : bdef ≤ Dm2)
    (hcb3_lo : g + r + 2 ≤ cb3)
    (heb3_1 : cb3 ≤ r + U + eb3)
    (hHCLOSE : sp + t + tau1 + EC ≤ U + e + 1)
    (hEA_ET : EA + w ≤ t + ET)
    (hlargeU : t ≤ r + U)
    (hLU1 : sp + c2 + 2 * t + ET ≤ w + 2 * U + e + 1)
    (hLU2 : ET + 4 * r + Dm2 + 5 ≤ 2 * w + bdef)
    (hLU3 : 3 * c3 + 3 * t + ET + Dm2 ≤ 2 * w + 2 * r + 3 * U + bdef + 4)
    (hLU4 : 3 * c2 + 3 * t + ET + Dm2 ≤ 2 * w + 2 * r + 3 * U + 3 * tau1_out + b2 + bdef + 4)
    (hreg : Sub3RegimeBounds w r sp t g U nu_out b2 EC cb3 eb3 ax1) :
    sp + t + W2 + W3 + EC + EA ≤ 2 * w + 2 * r + 3 * U + e + slack + 1 := by
  rcases hreg with ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3, hR4⟩ | ⟨hR1, hR2⟩
  · rcases hW3_max with h3 | h3 | h3 <;> linarith
  · rcases hW3_max with h3 | h3 | h3 <;> linarith
  · rcases hW3_max with h3 | h3 | h3 <;> linarith
  · rcases hW3_max with h3 | h3 | h3 <;> linarith
private lemma sub3b_arith_case1A_largeU_3out_atop
    {w r sp t c2 c3 g ax1 U e nu tau1 nu_out tau1_out b2 bdef Dm2 slack EC EA ET cb3 eb3 W2 W3 : ℕ}
    (hax1 : ax1 + g + 1 = w)
    (hc2_hi : c2 ≤ w + r)
    (ht_hi : t ≤ w) (hc3t : w + r + 2 ≤ c3 + t)
    (hW2_atop : W2 ≤ w + r + sp)
    (hW3_le : W3 ≤ w + r + U) (hW3_max : W3 ≤ c2 ∨ W3 + 1 ≤ c3 + t ∨ W3 + g + 1 ≤ w + cb3)
    (hnt : nu + tau1 ≤ e)
    (he_lo_o2 : nu_out + tau1_out + b2 ≤ e)
    (hbdef_Dm2 : bdef ≤ Dm2)
    (hcb3_lo : g + r + 2 ≤ cb3)
    (heb3_1 : cb3 ≤ r + U + eb3)
    (hHCLOSE : sp + t + tau1 + EC ≤ U + e + 1)
    (hEA_ET : EA + w ≤ t + ET)
    (hET1 : 2 * sp + 2 * t + ET + 2 * tau1 ≤ 2 * U + 2 * e + 1)
    (hET3 : 2 * sp + ET + 1 ≤ 2 * U + 2 * tau1)
    (hlargeU : t ≤ r + U)
    (hLU2 : ET + 4 * r + Dm2 + 5 ≤ 2 * w + bdef)
    (hLU3 : 3 * c3 + 3 * t + ET + Dm2 ≤ 2 * w + 2 * r + 3 * U + bdef + 4)
    (hmb_R1 : r + U + g + 1 ≤ w →
      2 * sp + 2 * t + 2 * cb3 + 2 * EC + r + 2 * tau1 ≤ 2 * U + 2 * e + 3 ∧
      2 * sp + 2 * t + 2 * cb3 + 2 * EC + r ≤ 2 * U + 2 * nu + 5)
    (hmb_R2 : r + g + 1 ≤ w → w ≤ g + r + U →
      2 * sp + 2 * t + 2 * eb3 + 2 * EC + r ≤ 2 * U + 2 * nu + 3 ∧
      2 * sp + 2 * t + 2 * cb3 + 2 * w + 2 * EC ≤ 2 * g + r + 4 * U + 2 * nu + 5)
    (hmb_R3 : w ≤ g + r → 2 * sp + 2 * t + 2 * eb3 + 2 * EC + ax1 ≤ 2 * U + 2 * nu + 3)
    (hreg : Sub3RegimeBounds w r sp t g U nu_out b2 EC cb3 eb3 ax1) :
    sp + t + W2 + W3 + EC + EA ≤ 2 * w + 2 * r + 3 * U + e + slack + 1 := by
  rcases hreg with ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3, hR4⟩ | ⟨hR1, hR2⟩
  · obtain ⟨hM1, hM2⟩ := hmb_R1 hR1; rcases hW3_max with h3 | h3 | h3 <;> linarith
  · rcases hW3_max with h3 | h3 | h3 <;> linarith
  · obtain ⟨hM1, hM2⟩ := hmb_R2 hR1 hR2; rcases hW3_max with h3 | h3 | h3 <;> linarith
  · have hM := hmb_R3 hR1; rcases hW3_max with h3 | h3 | h3 <;> linarith
theorem sub3b_arith_case1A_largeU_3out
    {w r sp t c2 c3 g ax1 U e nu tau1 nu_out tau1_out b2 bdef Dm2 slack EC EA ET cb3 eb3 W2 W3 : ℕ}
    (hDm2 : 3 ≤ Dm2) (hsp : 1 ≤ sp) (hEC : 1 ≤ EC) (hax1 : ax1 + g + 1 = w) (hsp_U : sp ≤ U + tau1)
    (hc3_lo : r + 1 ≤ c3) (hc3_c2 : c3 ≤ c2) (hc2_hi : c2 ≤ w + r)
    (ht_lo : r + 1 ≤ t) (ht_hi : t ≤ w) (hc3t : w + r + 2 ≤ c3 + t)
    (hW2_tau : W2 ≤ w + r + U + tau1) (hW2_max : W2 + 1 ≤ c2 + t ∨ W2 ≤ w + r + sp)
    (hW3_le : W3 ≤ w + r + U) (hW3_max : W3 ≤ c2 ∨ W3 + 1 ≤ c3 + t ∨ W3 + g + 1 ≤ w + cb3)
    (htau_nu : tau1 ≤ nu) (hnt : nu + tau1 ≤ e) (he_ub : e ≤ nu + 2 * tau1)
    (hnu_out_le : nu_out ≤ nu) (hnu_bd : nu ≤ nu_out + b2)
    (he_lo_out : nu_out + b2 ≤ e) (he_ub_out : e ≤ b2 + nu_out + 2 * tau1)
    (htau1o_le : tau1_out ≤ tau1) (htau1o_nu : tau1_out ≤ nu_out)
    (he_lo_o2 : nu_out + tau1_out + b2 ≤ e) (he_ub_o2 : e ≤ b2 + nu_out + 2 * tau1_out)
    (hb2_bdef : b2 ≤ bdef) (hbdef_Dm2 : bdef ≤ Dm2) (hslack : Dm2 ≤ 2 * slack + bdef)
    (hnuG : nu_out + 2 ≤ r + sp + t) (h1A : w ≤ g + 1 + r + U + nu)
    (hcb3_lo : g + r + 2 ≤ cb3) (hcb3_ub : cb3 ≤ sp + r + g + 1)
    (heb3_1 : cb3 ≤ r + U + eb3) (heb3_2 : eb3 ≤ cb3) (heb3_ub : eb3 ≤ 2 * g + 2)
    (hHCLOSE : sp + t + tau1 + EC ≤ U + e + 1) (hHCLOSE_nu : sp + t + EC ≤ U + nu + 2)
    (hEA : 1 ≤ EA) (hEA_ET : EA + w ≤ t + ET)
    (hET1 : 2 * sp + 2 * t + ET + 2 * tau1 ≤ 2 * U + 2 * e + 1)
    (hET2 : 2 * sp + 2 * t + ET ≤ 2 * U + 2 * nu + 3)
    (hET3 : 2 * sp + ET + 1 ≤ 2 * U + 2 * tau1)
    (hlargeU : t ≤ r + U)
    (hLU1 : sp + c2 + 2 * t + ET ≤ w + 2 * U + e + 1)
    (hLU2 : ET + 4 * r + Dm2 + 5 ≤ 2 * w + bdef)
    (hLU3 : 3 * c3 + 3 * t + ET + Dm2 ≤ 2 * w + 2 * r + 3 * U + bdef + 4)
    (hLU4 : 3 * c2 + 3 * t + ET + Dm2 ≤ 2 * w + 2 * r + 3 * U + 3 * tau1_out + b2 + bdef + 4)
    (hmb_R1 : r + U + g + 1 ≤ w →
      2 * sp + 2 * t + 2 * cb3 + 2 * EC + r + 2 * tau1 ≤ 2 * U + 2 * e + 3 ∧
      2 * sp + 2 * t + 2 * cb3 + 2 * EC + r ≤ 2 * U + 2 * nu + 5)
    (hmb_R2 : r + g + 1 ≤ w → w ≤ g + r + U →
      2 * sp + 2 * t + 2 * eb3 + 2 * EC + r ≤ 2 * U + 2 * nu + 3 ∧
      2 * sp + 2 * t + 2 * cb3 + 2 * w + 2 * EC ≤ 2 * g + r + 4 * U + 2 * nu + 5)
    (hmb_R3 : w ≤ g + r → 2 * sp + 2 * t + 2 * eb3 + 2 * EC + ax1 ≤ 2 * U + 2 * nu + 3)
    (hreg : Sub3RegimeBounds w r sp t g U nu_out b2 EC cb3 eb3 ax1) :
    sp + t + W2 + W3 + EC + EA ≤ 2 * w + 2 * r + 3 * U + e + slack + 1 := by
  rcases hW2_max with hW | hW
  · exact sub3b_arith_case1A_largeU_3out_c2t hax1 hc2_hi ht_hi hc3t hW hW3_le hW3_max hnt hnu_out_le
      htau1o_le he_lo_o2 hbdef_Dm2 hcb3_lo heb3_1 hHCLOSE hEA_ET hlargeU hLU1 hLU2 hLU3 hLU4 hreg
  · exact sub3b_arith_case1A_largeU_3out_atop hax1 hc2_hi ht_hi hc3t hW hW3_le hW3_max hnt he_lo_o2
      hbdef_Dm2 hcb3_lo heb3_1 hHCLOSE hEA_ET hET1 hET3 hlargeU hLU2 hLU3 hmb_R1 hmb_R2 hmb_R3 hreg
end Erdos561
end Mod68
section Mod69
namespace Erdos561
theorem sub3b_arith_CT_empty_smallU
    {w r sp t c2 c3 U e nu tau1 nu_out tau1_out b2 bdef Dm2 slack EA ET UA Sca W2 W3 : ℕ}
    (hDm2 : 2 ≤ Dm2) (hsp : 1 ≤ sp) (hsp_U : sp ≤ U + tau1)
    (hc3_lo : r + 1 ≤ c3) (hc3_c2 : c3 ≤ c2) (hc2_hi : c2 ≤ w + r)
    (ht_lo : r + 1 ≤ t) (ht_hi : t ≤ w) (hc3t : w + r + 2 ≤ c3 + t)
    (hW2_tau : W2 ≤ w + r + U + tau1) (hW2_max : W2 + 1 ≤ c2 + t ∨ W2 ≤ w + r + sp)
    (htau_nu : tau1 ≤ nu) (hnt : nu + tau1 ≤ e) (he_ub : e ≤ nu + 2 * tau1)
    (hnu_out_le : nu_out ≤ nu) (hnu_bd : nu ≤ nu_out + b2)
    (he_lo_out : nu_out + b2 ≤ e) (he_ub_out : e ≤ b2 + nu_out + 2 * tau1)
    (htau1o_le : tau1_out ≤ tau1) (htau1o_nu : tau1_out ≤ nu_out)
    (he_lo_o2 : nu_out + tau1_out + b2 ≤ e) (he_ub_o2 : e ≤ b2 + nu_out + 2 * tau1_out)
    (hb2_bdef : b2 ≤ bdef) (hbdef_Dm2 : bdef ≤ Dm2) (hslack : Dm2 ≤ 2 * slack + bdef)
    (hnuG : nu_out + 2 ≤ r + sp + t)
    (hEA : 1 ≤ EA) (hEA_ET : EA + w ≤ t + ET)
    (hET1 : 2 * sp + 2 * t + ET + 2 * tau1 ≤ 2 * U + 2 * e + 1)
    (hET2 : 2 * sp + 2 * t + ET ≤ 2 * U + 2 * nu + 3)
    (hET3 : 2 * sp + ET + 1 ≤ 2 * U + 2 * tau1)
    (hU_le : U + r + 1 ≤ t)
    (hma1 : 2 * sp + 2 * t + c3 + Sca + 2 * tau1 ≤ 2 * U + 2 * e + 3)
    (hma2 : 2 * sp + 2 * t + c3 + Sca ≤ 2 * U + 2 * nu + 5)
    (hatop : (c2 + Sca + sp + 2 * t ≤ w + r + 2 * U + e + 2 ∧
              c2 + Sca + 2 * sp + 4 * t ≤ 2 * r + 4 * U + 2 * e + 5 ∧
              2 * t ≤ 2 * r + 2 * U + e + 2 ∧ nu + t ≤ r + U + e + 1 ∧ c3 + Sca ≤ 2 * w + 1) ∨
             (c2 + Sca + sp + t ≤ r + 2 * U + e + 1 ∧
              tau1 + t ≤ r + U + e + 1 ∧ 2 * c2 + Sca ≤ 2 * w + 1)) :
    (EA + UA + Dm2 + w + r ≤ t + Sca → U ≤ UA → w + r + U + 2 ≤ c3 + t →
      sp + t + W2 + EA ≤ w + r + 2 * U + e + slack + 1) ∧
    (EA + UA + Dm2 + c3 + w + r ≤ t + Sca + 1 → W3 ≤ w + r + U →
      sp + t + W2 + W3 + EA ≤ 2 * w + 2 * r + 3 * U + e + slack + 1) := by
  constructor
  · intro h1 h2 h3
    rcases hatop with ⟨hA1, hA2, hA3, hA4, hA5⟩ | ⟨hA1, hA2, hA3⟩ <;>
    rcases hW2_max with hW | hW <;> linarith
  · intro h1 h2
    rcases hatop with ⟨hA1, hA2, hA3, hA4, hA5⟩ | ⟨hA1, hA2, hA3⟩ <;>
    rcases hW2_max with hW | hW <;> linarith
theorem sub3b_arith_caseB_smallU
    {w r sp t c2 c3 g U e nu tau1 nu_out tau1_out b2 bdef Dm2 slack EC EA ET UA cb3 Sca W2 W3 : ℕ}
    (hDm2 : 2 ≤ Dm2) (hsp : 1 ≤ sp) (hEC : 1 ≤ EC) (hg : g + 1 ≤ w) (hsp_U : sp ≤ U + tau1)
    (hc3_lo : r + 1 ≤ c3) (hc3_c2 : c3 ≤ c2) (hc2_hi : c2 ≤ w + r)
    (ht_lo : r + 1 ≤ t) (ht_hi : t ≤ w) (hc3t : w + r + 2 ≤ c3 + t)
    (hW2_tau : W2 ≤ w + r + U + tau1) (hW2_max : W2 + 1 ≤ c2 + t ∨ W2 ≤ w + r + sp)
    (htau_nu : tau1 ≤ nu) (hnt : nu + tau1 ≤ e) (he_ub : e ≤ nu + 2 * tau1)
    (hnu_out_le : nu_out ≤ nu) (hnu_bd : nu ≤ nu_out + b2)
    (he_lo_out : nu_out + b2 ≤ e) (he_ub_out : e ≤ b2 + nu_out + 2 * tau1)
    (htau1o_le : tau1_out ≤ tau1) (htau1o_nu : tau1_out ≤ nu_out)
    (he_lo_o2 : nu_out + tau1_out + b2 ≤ e) (he_ub_o2 : e ≤ b2 + nu_out + 2 * tau1_out)
    (hb2_bdef : b2 ≤ bdef) (hbdef_Dm2 : bdef ≤ Dm2) (hslack : Dm2 ≤ 2 * slack + bdef)
    (hnuG : nu_out + 2 ≤ r + sp + t) (hcaseB : r + g + U + nu + 2 ≤ w)
    (hcb3_ub : cb3 ≤ sp + r + g + 1)
    (hEA : 1 ≤ EA) (hEA_ET : EA + w ≤ t + ET)
    (hET1 : 2 * sp + 2 * t + ET + 2 * tau1 ≤ 2 * U + 2 * e + 1)
    (hET2 : 2 * sp + 2 * t + ET ≤ 2 * U + 2 * nu + 3)
    (hET3 : 2 * sp + ET + 1 ≤ 2 * U + 2 * tau1)
    (hU_le : U + r + 1 ≤ t)
    (hma1 : 2 * sp + 2 * t + c3 + Sca + 2 * tau1 ≤ 2 * U + 2 * e + 3)
    (hma2 : 2 * sp + 2 * t + c3 + Sca ≤ 2 * U + 2 * nu + 5)
    (hatop : (c2 + Sca + sp + 2 * t ≤ w + r + 2 * U + e + 2 ∧
              c2 + Sca + 2 * sp + 4 * t ≤ 2 * r + 4 * U + 2 * e + 5 ∧
              2 * t ≤ 2 * r + 2 * U + e + 2 ∧ nu + t ≤ r + U + e + 1 ∧ c3 + Sca ≤ 2 * w + 1) ∨
             (c2 + Sca + sp + t ≤ r + 2 * U + e + 1 ∧
              tau1 + t ≤ r + U + e + 1 ∧ 2 * c2 + Sca ≤ 2 * w + 1)) :
    (g + r + U + 2 ≤ cb3 → 2 * g + 3 * sp + 3 * r + 2 * t + 2 * EC ≤ w + 1 + nu →
      EA + UA + Dm2 + c3 + w + r ≤ t + Sca + 1 →
      sp + t + W2 + EC + EA ≤ w + r + 2 * U + e + slack + 1) ∧
    (g + r + 2 ≤ cb3 → 2 * g + 3 * sp + 3 * r + 2 * t + cb3 + 2 * EC ≤ w + 1 + U + nu →
      EA + UA + Dm2 + w + r ≤ t + Sca → U ≤ UA → w + r + U + 2 ≤ c3 + t →
      sp + t + W2 + EC + EA ≤ w + r + 2 * U + e + slack + 1) ∧
    (3 ≤ Dm2 → g + r + 2 ≤ cb3 → 2 * g + 3 * sp + 3 * r + 2 * t + cb3 + 2 * EC ≤ w + 1 + U + nu →
      EA + UA + Dm2 + c3 + w + r ≤ t + Sca + 1 → W3 ≤ w + r + U →
      (W3 ≤ c2 ∨ W3 + 1 ≤ c3 + t ∨ W3 + g + 1 ≤ w + cb3) →
      sp + t + W2 + W3 + EC + EA ≤ 2 * w + 2 * r + 3 * U + e + slack + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h1 h2 h3
    rcases hatop with ⟨hA1, hA2, hA3, hA4, hA5⟩ | ⟨hA1, hA2, hA3⟩ <;>
    rcases hW2_max with hW | hW <;> linarith
  · intro h1 h2 h3 h4 h5
    rcases hatop with ⟨hA1, hA2, hA3, hA4, hA5⟩ | ⟨hA1, hA2, hA3⟩ <;>
    rcases hW2_max with hW | hW <;> linarith
  · intro hD3 h1 h2 h3 h4 hW3
    rcases hatop with ⟨hA1, hA2, hA3, hA4, hA5⟩ | ⟨hA1, hA2, hA3⟩ <;>
    rcases hW2_max with hW | hW <;> rcases hW3 with h3' | h3' | h3' <;> linarith
theorem sub3b_arith_case1A_smallU_3inCT
    {w r sp t c2 c3 g U e nu tau1 nu_out tau1_out b2 bdef Dm2 slack EC EA ET UA cb3 Sca W2 : ℕ}
    (hDm2 : 2 ≤ Dm2) (hsp : 1 ≤ sp) (hEC : 1 ≤ EC) (hg : g + 1 ≤ w) (hsp_U : sp ≤ U + tau1)
    (hc3_lo : r + 1 ≤ c3) (hc3_c2 : c3 ≤ c2) (hc2_hi : c2 ≤ w + r)
    (ht_lo : r + 1 ≤ t) (ht_hi : t ≤ w) (hc3t : w + r + 2 ≤ c3 + t)
    (hW2_tau : W2 ≤ w + r + U + tau1) (hW2_max : W2 + 1 ≤ c2 + t ∨ W2 ≤ w + r + sp)
    (htau_nu : tau1 ≤ nu) (hnt : nu + tau1 ≤ e) (he_ub : e ≤ nu + 2 * tau1)
    (hnu_out_le : nu_out ≤ nu) (hnu_bd : nu ≤ nu_out + b2)
    (he_lo_out : nu_out + b2 ≤ e) (he_ub_out : e ≤ b2 + nu_out + 2 * tau1)
    (htau1o_le : tau1_out ≤ tau1) (htau1o_nu : tau1_out ≤ nu_out)
    (he_lo_o2 : nu_out + tau1_out + b2 ≤ e) (he_ub_o2 : e ≤ b2 + nu_out + 2 * tau1_out)
    (hb2_bdef : b2 ≤ bdef) (hbdef_Dm2 : bdef ≤ Dm2) (hslack : Dm2 ≤ 2 * slack + bdef)
    (hnuG : nu_out + 2 ≤ r + sp + t) (h1A : w ≤ g + 1 + r + U + nu)
    (hcb3_lo : g + r + U + 2 ≤ cb3) (hcb3_ub : cb3 ≤ sp + r + g + 1)
    (hHCLOSE : sp + t + tau1 + EC + g ≤ U + e)
    (hHCLOSE_nu : sp + t + EC + g ≤ U + nu + 1)
    (hEA : 1 ≤ EA) (hEA_ET : EA + w ≤ t + ET)
    (hTA_sum : EA + UA + Dm2 + c3 + w + r ≤ t + Sca + 1)
    (hET1 : 2 * sp + 2 * t + ET + 2 * tau1 ≤ 2 * U + 2 * e + 1)
    (hET2 : 2 * sp + 2 * t + ET ≤ 2 * U + 2 * nu + 3)
    (hET3 : 2 * sp + ET + 1 ≤ 2 * U + 2 * tau1)
    (hU_le : U + r + 1 ≤ t)
    (hma1 : 2 * sp + 2 * t + c3 + Sca + 2 * tau1 ≤ 2 * U + 2 * e + 3)
    (hma2 : 2 * sp + 2 * t + c3 + Sca ≤ 2 * U + 2 * nu + 5)
    (hatop : (c2 + Sca + sp + 2 * t ≤ w + r + 2 * U + e + 2 ∧
              c2 + Sca + 2 * sp + 4 * t ≤ 2 * r + 4 * U + 2 * e + 5 ∧
              2 * t ≤ 2 * r + 2 * U + e + 2 ∧ nu + t ≤ r + U + e + 1 ∧ c3 + Sca ≤ 2 * w + 1) ∨
             (c2 + Sca + sp + t ≤ r + 2 * U + e + 1 ∧
              tau1 + t ≤ r + U + e + 1 ∧ 2 * c2 + Sca ≤ 2 * w + 1))
    (hmb_R1 : r + U + g + 1 ≤ w →
      2 * sp + 2 * t + 2 * EC + 2 * g + 2 * r + 2 * tau1 ≤ 2 * e + 1 ∧
      2 * sp + 2 * t + 2 * EC + 2 * g + 2 * r ≤ 2 * nu + 3)
    (hmb_R23 : w ≤ g + r + U → 2 * sp + 2 * t + 2 * EC + 2 * w ≤ 2 * U + 2 * nu + 3)
    (hreg : Sub3TrappedRegimeBounds w r sp t g U nu_out b2 EC) :
    sp + t + W2 + EC + EA ≤ w + r + 2 * U + e + slack + 1 := by
  rcases hreg with ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩
  ·
    rcases hatop with ⟨hA1, hA2, hA3, hA4, hA5⟩ | ⟨hA1, hA2, hA3⟩ <;> rcases hW2_max with hW | hW <;> linarith
  ·
    rcases hatop with ⟨hA1, hA2, hA3, hA4, hA5⟩ | ⟨hA1, hA2, hA3⟩ <;> rcases hW2_max with hW | hW <;> linarith
  · have hM := hmb_R23 hR2
    rcases hatop with ⟨hA1, hA2, hA3, hA4, hA5⟩ | ⟨hA1, hA2, hA3⟩ <;> rcases hW2_max with hW | hW <;> linarith
  · have hM := hmb_R23 (by linarith only [hR1])
    rcases hatop with ⟨hA1, hA2, hA3, hA4, hA5⟩ | ⟨hA1, hA2, hA3⟩ <;> rcases hW2_max with hW | hW <;> linarith
theorem sub3b_arith_case1A_smallU_3inTA
    {w r sp t c2 c3 g ax1 U e nu tau1 nu_out tau1_out b2 bdef Dm2 slack EC EA ET UA cb3 eb3 Sca W2 : ℕ}
    (hDm2 : 2 ≤ Dm2) (hsp : 1 ≤ sp) (hEC : 1 ≤ EC) (hax1 : ax1 + g + 1 = w) (hsp_U : sp ≤ U + tau1)
    (hc3_lo : r + 1 ≤ c3) (hc3_c2 : c3 ≤ c2) (hc2_hi : c2 ≤ w + r)
    (ht_lo : r + 1 ≤ t) (ht_hi : t ≤ w) (hc3t : w + r + 2 ≤ c3 + t)
    (hW2_tau : W2 ≤ w + r + U + tau1) (hW2_max : W2 + 1 ≤ c2 + t ∨ W2 ≤ w + r + sp)
    (htau_nu : tau1 ≤ nu) (hnt : nu + tau1 ≤ e) (he_ub : e ≤ nu + 2 * tau1)
    (hnu_out_le : nu_out ≤ nu) (hnu_bd : nu ≤ nu_out + b2)
    (he_lo_out : nu_out + b2 ≤ e) (he_ub_out : e ≤ b2 + nu_out + 2 * tau1)
    (htau1o_le : tau1_out ≤ tau1) (htau1o_nu : tau1_out ≤ nu_out)
    (he_lo_o2 : nu_out + tau1_out + b2 ≤ e) (he_ub_o2 : e ≤ b2 + nu_out + 2 * tau1_out)
    (hb2_bdef : b2 ≤ bdef) (hbdef_Dm2 : bdef ≤ Dm2) (hslack : Dm2 ≤ 2 * slack + bdef)
    (hnuG : nu_out + 2 ≤ r + sp + t) (h1A : w ≤ g + 1 + r + U + nu)
    (hcb3_lo : g + r + 2 ≤ cb3) (hcb3_ub : cb3 ≤ sp + r + g + 1)
    (heb3_1 : cb3 ≤ r + U + eb3) (heb3_2 : eb3 ≤ cb3) (heb3_ub : eb3 ≤ 2 * g + 2)
    (hHCLOSE : sp + t + tau1 + EC ≤ U + e + 1)
    (hHCLOSE_nu : sp + t + EC ≤ U + nu + 2)
    (hEA : 1 ≤ EA) (hEA_ET : EA + w ≤ t + ET)
    (hTA_sum : EA + UA + Dm2 + w + r ≤ t + Sca) (hU_UA : U ≤ UA) (h3_TA : w + r + U + 2 ≤ c3 + t)
    (hET1 : 2 * sp + 2 * t + ET + 2 * tau1 ≤ 2 * U + 2 * e + 1)
    (hET2 : 2 * sp + 2 * t + ET ≤ 2 * U + 2 * nu + 3)
    (hET3 : 2 * sp + ET + 1 ≤ 2 * U + 2 * tau1)
    (hU_le : U + r + 1 ≤ t)
    (hma1 : 2 * sp + 2 * t + c3 + Sca + 2 * tau1 ≤ 2 * U + 2 * e + 3)
    (hma2 : 2 * sp + 2 * t + c3 + Sca ≤ 2 * U + 2 * nu + 5)
    (hatop : (c2 + Sca + sp + 2 * t ≤ w + r + 2 * U + e + 2 ∧
              c2 + Sca + 2 * sp + 4 * t ≤ 2 * r + 4 * U + 2 * e + 5 ∧
              2 * t ≤ 2 * r + 2 * U + e + 2 ∧ nu + t ≤ r + U + e + 1 ∧ c3 + Sca ≤ 2 * w + 1) ∨
             (c2 + Sca + sp + t ≤ r + 2 * U + e + 1 ∧
              tau1 + t ≤ r + U + e + 1 ∧ 2 * c2 + Sca ≤ 2 * w + 1))
    (hmb_R1 : r + U + g + 1 ≤ w →
      2 * sp + 2 * t + 2 * cb3 + 2 * EC + r + 2 * tau1 ≤ 2 * U + 2 * e + 3 ∧
      2 * sp + 2 * t + 2 * cb3 + 2 * EC + r ≤ 2 * U + 2 * nu + 5)
    (hmb_R2 : r + g + 1 ≤ w → w ≤ g + r + U →
      2 * sp + 2 * t + 2 * eb3 + 2 * EC + r ≤ 2 * U + 2 * nu + 3 ∧
      2 * sp + 2 * t + 2 * cb3 + 2 * w + 2 * EC ≤ 2 * g + r + 4 * U + 2 * nu + 5)
    (hmb_R3 : w ≤ g + r → 2 * sp + 2 * t + 2 * eb3 + 2 * EC + ax1 ≤ 2 * U + 2 * nu + 3)
    (hreg : Sub3RegimeBounds w r sp t g U nu_out b2 EC cb3 eb3 ax1) :
    sp + t + W2 + EC + EA ≤ w + r + 2 * U + e + slack + 1 := by
  rcases hreg with ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3, hR4⟩ | ⟨hR1, hR2⟩
  ·
    rcases hatop with ⟨hA1, hA2, hA3, hA4, hA5⟩ | ⟨hA1, hA2, hA3⟩ <;> rcases hW2_max with hW | hW <;> linarith
  ·
    rcases hatop with ⟨hA1, hA2, hA3, hA4, hA5⟩ | ⟨hA1, hA2, hA3⟩ <;> rcases hW2_max with hW | hW <;> linarith
  ·
    rcases hatop with ⟨hA1, hA2, hA3, hA4, hA5⟩ | ⟨hA1, hA2, hA3⟩ <;> rcases hW2_max with hW | hW <;> linarith
  ·
    rcases hatop with ⟨hA1, hA2, hA3, hA4, hA5⟩ | ⟨hA1, hA2, hA3⟩ <;> rcases hW2_max with hW | hW <;> linarith
set_option maxHeartbeats 400000 in
private lemma sub3b_arith_case1A_smallU_3out_full
    {w r sp t c2 c3 g ax1 U e tau1 nu_out b2 bdef Dm2 slack EC EA ET UA cb3 eb3 Sca W2 W3 : ℕ}
    (hDm2 : 3 ≤ Dm2) (hsp : 1 ≤ sp) (hax1 : ax1 + g + 1 = w)
    (hc3_c2 : c3 ≤ c2) (hc2_hi : c2 ≤ w + r)
    (ht_hi : t ≤ w) (hc3t : w + r + 2 ≤ c3 + t)
    (hW2_max : W2 + 1 ≤ c2 + t ∨ W2 ≤ w + r + sp)
    (hW3_le : W3 ≤ w + r + U) (hW3_max : W3 ≤ c2 ∨ W3 + 1 ≤ c3 + t ∨ W3 + g + 1 ≤ w + cb3)
    (hb2_bdef : b2 ≤ bdef) (hbdef_Dm2 : bdef ≤ Dm2)
    (hnuG : nu_out + 2 ≤ r + sp + t)
    (hcb3_lo : g + r + 2 ≤ cb3)
    (heb3_1 : cb3 ≤ r + U + eb3)
    (hEA_ET : EA + w ≤ t + ET)
    (hTA_sum : EA + UA + Dm2 + c3 + w + r ≤ t + Sca + 1)
    (hET3 : 2 * sp + ET + 1 ≤ 2 * U + 2 * tau1)
    (hU_le : U + r + 1 ≤ t)
    (hma1 : 2 * sp + 2 * t + c3 + Sca + 2 * tau1 ≤ 2 * U + 2 * e + 3)
    (hA1 : c2 + Sca + sp + 2 * t ≤ w + r + 2 * U + e + 2)
    (hreg : Sub3RegimeBounds w r sp t g U nu_out b2 EC cb3 eb3 ax1) :
    sp + t + W2 + W3 + EC + EA ≤ 2 * w + 2 * r + 3 * U + e + slack + 1 := by
  rcases hreg with ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3, hR4⟩ | ⟨hR1, hR2⟩
  · rcases hW2_max with hW | hW <;> rcases hW3_max with h3 | h3 | h3 <;> linarith
  · rcases hW2_max with hW | hW <;> rcases hW3_max with h3 | h3 | h3 <;> linarith
  · rcases hW2_max with hW | hW <;> rcases hW3_max with h3 | h3 | h3 <;> linarith
  · rcases hW2_max with hW | hW <;> rcases hW3_max with h3 | h3 | h3 <;> linarith
set_option maxHeartbeats 400000 in
private lemma sub3b_arith_case1A_smallU_3out_match
    {w r sp t c2 c3 g ax1 U e nu tau1 nu_out b2 bdef Dm2 slack EC EA ET UA cb3 eb3 Sca W2 W3 : ℕ}
    (hDm2 : 3 ≤ Dm2) (hsp : 1 ≤ sp) (hax1 : ax1 + g + 1 = w)
    (hc3_c2 : c3 ≤ c2)
    (ht_hi : t ≤ w) (hc3t : w + r + 2 ≤ c3 + t)
    (hW2_tau : W2 ≤ w + r + U + tau1) (hW2_max : W2 + 1 ≤ c2 + t ∨ W2 ≤ w + r + sp)
    (hW3_le : W3 ≤ w + r + U) (hW3_max : W3 ≤ c2 ∨ W3 + 1 ≤ c3 + t ∨ W3 + g + 1 ≤ w + cb3)
    (hnt : nu + tau1 ≤ e)
    (hnu_out_le : nu_out ≤ nu)
    (he_lo_out : nu_out + b2 ≤ e)
    (hb2_bdef : b2 ≤ bdef) (hbdef_Dm2 : bdef ≤ Dm2)
    (hnuG : nu_out + 2 ≤ r + sp + t)
    (hcb3_lo : g + r + 2 ≤ cb3)
    (heb3_1 : cb3 ≤ r + U + eb3)
    (hEA_ET : EA + w ≤ t + ET)
    (hTA_sum : EA + UA + Dm2 + c3 + w + r ≤ t + Sca + 1)
    (hET1 : 2 * sp + 2 * t + ET + 2 * tau1 ≤ 2 * U + 2 * e + 1)
    (hET3 : 2 * sp + ET + 1 ≤ 2 * U + 2 * tau1)
    (hU_le : U + r + 1 ≤ t)
    (hma1 : 2 * sp + 2 * t + c3 + Sca + 2 * tau1 ≤ 2 * U + 2 * e + 3)
    (hA1 : c2 + Sca + sp + t ≤ r + 2 * U + e + 1)
    (hA3 : 2 * c2 + Sca ≤ 2 * w + 1)
    (hmb_R1 : r + U + g + 1 ≤ w →
      2 * sp + 2 * t + 2 * cb3 + 2 * EC + r + 2 * tau1 ≤ 2 * U + 2 * e + 3 ∧
      2 * sp + 2 * t + 2 * cb3 + 2 * EC + r ≤ 2 * U + 2 * nu + 5)
    (hmb_R2 : r + g + 1 ≤ w → w ≤ g + r + U →
      2 * sp + 2 * t + 2 * eb3 + 2 * EC + r ≤ 2 * U + 2 * nu + 3 ∧
      2 * sp + 2 * t + 2 * cb3 + 2 * w + 2 * EC ≤ 2 * g + r + 4 * U + 2 * nu + 5)
    (hmb_R3 : w ≤ g + r → 2 * sp + 2 * t + 2 * eb3 + 2 * EC + ax1 ≤ 2 * U + 2 * nu + 3)
    (hreg : Sub3RegimeBounds w r sp t g U nu_out b2 EC cb3 eb3 ax1) :
    sp + t + W2 + W3 + EC + EA ≤ 2 * w + 2 * r + 3 * U + e + slack + 1 := by
  rcases hreg with ⟨hR1, hR2, hR3⟩ | ⟨hR1, hR2⟩ | ⟨hR1, hR2, hR3, hR4⟩ | ⟨hR1, hR2⟩
  · obtain ⟨hM1, hM2⟩ := hmb_R1 hR1; rcases hW2_max with hW | hW <;> rcases hW3_max with h3 | h3 | h3 <;> linarith
  · rcases hW2_max with hW | hW <;> rcases hW3_max with h3 | h3 | h3 <;> linarith
  · obtain ⟨hM1, hM2⟩ := hmb_R2 hR1 hR2; rcases hW2_max with hW | hW <;> rcases hW3_max with h3 | h3 | h3 <;> linarith
  · have hM := hmb_R3 hR1; rcases hW2_max with hW | hW <;> rcases hW3_max with h3 | h3 | h3 <;> linarith
theorem sub3b_arith_case1A_smallU_3out
    {w r sp t c2 c3 g ax1 U e nu tau1 nu_out tau1_out b2 bdef Dm2 slack EC EA ET UA cb3 eb3 Sca W2 W3 : ℕ}
    (hDm2 : 3 ≤ Dm2) (hsp : 1 ≤ sp) (hEC : 1 ≤ EC) (hax1 : ax1 + g + 1 = w) (hsp_U : sp ≤ U + tau1)
    (hc3_lo : r + 1 ≤ c3) (hc3_c2 : c3 ≤ c2) (hc2_hi : c2 ≤ w + r)
    (ht_lo : r + 1 ≤ t) (ht_hi : t ≤ w) (hc3t : w + r + 2 ≤ c3 + t)
    (hW2_tau : W2 ≤ w + r + U + tau1) (hW2_max : W2 + 1 ≤ c2 + t ∨ W2 ≤ w + r + sp)
    (hW3_le : W3 ≤ w + r + U) (hW3_max : W3 ≤ c2 ∨ W3 + 1 ≤ c3 + t ∨ W3 + g + 1 ≤ w + cb3)
    (htau_nu : tau1 ≤ nu) (hnt : nu + tau1 ≤ e) (he_ub : e ≤ nu + 2 * tau1)
    (hnu_out_le : nu_out ≤ nu) (hnu_bd : nu ≤ nu_out + b2)
    (he_lo_out : nu_out + b2 ≤ e) (he_ub_out : e ≤ b2 + nu_out + 2 * tau1)
    (htau1o_le : tau1_out ≤ tau1) (htau1o_nu : tau1_out ≤ nu_out)
    (he_lo_o2 : nu_out + tau1_out + b2 ≤ e) (he_ub_o2 : e ≤ b2 + nu_out + 2 * tau1_out)
    (hb2_bdef : b2 ≤ bdef) (hbdef_Dm2 : bdef ≤ Dm2) (hslack : Dm2 ≤ 2 * slack + bdef)
    (hnuG : nu_out + 2 ≤ r + sp + t) (h1A : w ≤ g + 1 + r + U + nu)
    (hcb3_lo : g + r + 2 ≤ cb3) (hcb3_ub : cb3 ≤ sp + r + g + 1)
    (heb3_1 : cb3 ≤ r + U + eb3) (heb3_2 : eb3 ≤ cb3) (heb3_ub : eb3 ≤ 2 * g + 2)
    (hHCLOSE : sp + t + tau1 + EC ≤ U + e + 1) (hHCLOSE_nu : sp + t + EC ≤ U + nu + 2)
    (hEA : 1 ≤ EA) (hEA_ET : EA + w ≤ t + ET)
    (hTA_sum : EA + UA + Dm2 + c3 + w + r ≤ t + Sca + 1)
    (hET1 : 2 * sp + 2 * t + ET + 2 * tau1 ≤ 2 * U + 2 * e + 1)
    (hET2 : 2 * sp + 2 * t + ET ≤ 2 * U + 2 * nu + 3)
    (hET3 : 2 * sp + ET + 1 ≤ 2 * U + 2 * tau1)
    (hU_le : U + r + 1 ≤ t)
    (hma1 : 2 * sp + 2 * t + c3 + Sca + 2 * tau1 ≤ 2 * U + 2 * e + 3)
    (hma2 : 2 * sp + 2 * t + c3 + Sca ≤ 2 * U + 2 * nu + 5)
    (hatop : (c2 + Sca + sp + 2 * t ≤ w + r + 2 * U + e + 2 ∧
              c2 + Sca + 2 * sp + 4 * t ≤ 2 * r + 4 * U + 2 * e + 5 ∧
              2 * t ≤ 2 * r + 2 * U + e + 2 ∧ nu + t ≤ r + U + e + 1 ∧ c3 + Sca ≤ 2 * w + 1) ∨
             (c2 + Sca + sp + t ≤ r + 2 * U + e + 1 ∧
              tau1 + t ≤ r + U + e + 1 ∧ 2 * c2 + Sca ≤ 2 * w + 1))
    (hmb_R1 : r + U + g + 1 ≤ w →
      2 * sp + 2 * t + 2 * cb3 + 2 * EC + r + 2 * tau1 ≤ 2 * U + 2 * e + 3 ∧
      2 * sp + 2 * t + 2 * cb3 + 2 * EC + r ≤ 2 * U + 2 * nu + 5)
    (hmb_R2 : r + g + 1 ≤ w → w ≤ g + r + U →
      2 * sp + 2 * t + 2 * eb3 + 2 * EC + r ≤ 2 * U + 2 * nu + 3 ∧
      2 * sp + 2 * t + 2 * cb3 + 2 * w + 2 * EC ≤ 2 * g + r + 4 * U + 2 * nu + 5)
    (hmb_R3 : w ≤ g + r → 2 * sp + 2 * t + 2 * eb3 + 2 * EC + ax1 ≤ 2 * U + 2 * nu + 3)
    (hreg : Sub3RegimeBounds w r sp t g U nu_out b2 EC cb3 eb3 ax1) :
    sp + t + W2 + W3 + EC + EA ≤ 2 * w + 2 * r + 3 * U + e + slack + 1 := by
  rcases hatop with ⟨hA1, hA2, hA3, hA4, hA5⟩ | ⟨hA1, hA2, hA3⟩
  · exact sub3b_arith_case1A_smallU_3out_full hDm2 hsp hax1 hc3_c2 hc2_hi ht_hi hc3t hW2_max hW3_le
      hW3_max hb2_bdef hbdef_Dm2 hnuG hcb3_lo heb3_1 hEA_ET hTA_sum hET3 hU_le hma1 hA1 hreg
  · exact sub3b_arith_case1A_smallU_3out_match hDm2 hsp hax1 hc3_c2 ht_hi hc3t hW2_tau hW2_max
      hW3_le hW3_max hnt hnu_out_le he_lo_out hb2_bdef hbdef_Dm2 hnuG hcb3_lo heb3_1 hEA_ET hTA_sum
      hET1 hET3 hU_le hma1 hA1 hA3 hmb_R1 hmb_R2 hmb_R3 hreg
end Erdos561
end Mod69
section Mod70
namespace Erdos561
lemma chit_step3_close_nat {LF Slo Smid WD W Δ e_const S_peel H_e G_e h_min D A_pos : ℕ}
    (hmin2 : 2 ≤ h_min) (hmin_le : h_min ≤ D - 1)
    (hLF : LF = Slo + Smid + WD + W)
    (hlo : Slo + S_peel ≤ (h_min - 1) * Δ + H_e)
    (hmid : Smid ≤ (D - h_min) * Δ + A_pos)
    (hclose : A_pos + WD + W ≤ Δ + e_const + S_peel)
    (hGe : D * Δ + e_const + H_e ≤ G_e) :
    LF ≤ G_e := by
  have hDsplit : (h_min - 1) * Δ + (D - h_min) * Δ + Δ = D * Δ := by
    rw [← Nat.add_mul, ← Nat.add_one_mul, show h_min - 1 + (D - h_min) + 1 = D by omega]
  linarith only [hLF, hlo, hmid, hclose, hGe, hDsplit]
lemma chit_small_cb_ub {D v cb w₁ : ℕ}
    (hv : 3 ≤ v) (hw₁D : D ≤ 2 * w₁)
    (hbud : (v + 1) * cb ≤ 2 * w₁ + D - 1) :
    4 * cb ≤ 2 * w₁ + D - 1 ∧ cb ≤ w₁ - 1 := by
  have h4cb : 4 * cb ≤ (v + 1) * cb := Nat.mul_le_mul_right cb (by omega)
  omega
end Erdos561
end Mod70
section Mod71
namespace Erdos561
lemma chit_no2T_err_bounds {D v cb W_blue : ℕ}
    (_hD : 4 ≤ D) (_hv : 3 ≤ v) (hWbD : D ≤ 2 * W_blue)
    (hbud : (v + 1) * cb ≤ 4 * W_blue + 2 * D - 2) :
    (v = 3 → cb - 1 - W_blue ≤ (D - 3) / 2) ∧
    (v = 4 → 10 * (cb - 1 - W_blue) ≤ 3 * D - 14) ∧
    (v = 5 → 6 * (cb - 1 - W_blue) ≤ D - 8) ∧
    (v = 6 → 14 * (cb - 1 - W_blue) ≤ D - 18) ∧
    (7 ≤ v → cb - 1 - W_blue = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hv3; subst hv3; omega
  · intro hv4; subst hv4; omega
  · intro hv5; subst hv5; omega
  · intro hv6; subst hv6; omega
  · intro hv7
    have h8 : 8 * cb ≤ (v + 1) * cb := Nat.mul_le_mul_right cb (by omega)
    omega
lemma chit_no2T_err_sum_W3 {D W e_const e3 e4 e5 e6 : ℕ}
    (hD : 4 ≤ D) (hW3 : 3 ≤ W) (hec : D * W ≤ 2 * e_const)
    (he3 : e3 ≤ (D - 3) / 2) (he4 : 10 * e4 ≤ 3 * D - 14)
    (he5 : 6 * e5 ≤ D - 8) (he6 : 14 * e6 ≤ D - 18) :
    e3 + e4 + e5 + e6 + W ≤ e_const + 1 := by
  by_cases hD18 : D < 18
  · interval_cases D <;> omega
  · have h1 : 210 * e3 ≤ 105 * D - 315 := by omega
    have h2 : 210 * e4 ≤ 63 * D - 294 := by omega
    have h3 : 210 * e5 ≤ 35 * D - 280 := by omega
    have h4 : 210 * e6 ≤ 15 * D - 270 := by omega
    have h6 : 218 * D - 1159 + 420 * W ≤ 105 * (D * W) + 210 := by
      have hge : 1159 ≤ 218 * D := by omega
      zify [hge]
      nlinarith
    omega
lemma chit_no2T_err_sum_W2_drop {D e3 e4 e5 e6 : ℕ}
    (hD : 4 ≤ D)
    (he3 : e3 ≤ (D - 3) / 2) (he4 : 10 * e4 ≤ 3 * D - 14)
    (he5 : 6 * e5 ≤ D - 8) (he6 : 14 * e6 ≤ D - 18) :
    (0 + e4 + e5 + e6 + 1 ≤ D) ∧
    (e3 + e4 + e5 + 0 + 1 ≤ D) ∧
    (8 * e3 ≤ 3 * D - 28 → e3 + e4 + e5 + e6 + 1 ≤ D) := by
  refine ⟨?_, ?_, ?_⟩
  · by_cases hD8 : D < 8
    · interval_cases D <;> omega
    · have h1 : 210 * e4 ≤ 63 * D - 294 := by omega
      have h2 : 210 * e5 ≤ 35 * D - 280 := by omega
      have h3 : 210 * e6 ≤ 15 * D := by omega
      omega
  · by_cases hD8 : D < 8
    · interval_cases D <;> omega
    · have h1 : 210 * e3 ≤ 105 * D - 315 := by omega
      have h2 : 210 * e4 ≤ 63 * D - 294 := by omega
      have h3 : 210 * e5 ≤ 35 * D - 280 := by omega
      omega
  · intro he3'
    by_cases hD18 : D < 18
    · interval_cases D <;> omega
    · have h1 : 840 * e3 ≤ 315 * D - 2940 := by omega
      have h2 : 840 * e4 ≤ 252 * D - 1176 := by omega
      have h3 : 840 * e5 ≤ 140 * D - 1120 := by omega
      have h4 : 840 * e6 ≤ 60 * D - 1080 := by omega
      omega
end Erdos561
end Mod71
section Mod72
namespace Erdos561
lemma br2A_M1_close {D W ec Δ w_star r Whmin WD : ℕ}
    (hD : 4 ≤ D) (hec : D * W ≤ 2 * ec)
    (hWhmin : Whmin + r + 1 ≤ Δ + w_star)
    (hWD : WD + w_star + 1 ≤ Δ + W) :
    Whmin + WD + W ≤ 2 * Δ + ec := by
  have h4W : 4 * W ≤ 2 * ec := le_trans (Nat.mul_le_mul_right W hD) hec
  omega
private lemma br2A_contra_m1 {D h_min W ec w_star δ A_pos S Ks_sum : ℕ}
    (hD : 5 ≤ D) (hmin3 : 3 ≤ h_min) (hW1 : 1 ≤ W) (hec : D * W ≤ 2 * ec)
    (hA_lb : w_star + ec + S + 2 ≤ A_pos + 2 * W)
    (hKs_lb : A_pos + (δ + 1) ≤ Ks_sum + S)
    (hKs_ub : (1 + h_min) * Ks_sum ≤ 2 * w_star + D - 1) :
    False := by
  have h4Ks : 4 * Ks_sum ≤ 2 * w_star + D - 1 :=
    le_trans (Nat.mul_le_mul_right _ (by omega)) hKs_ub
  have h1 : 4 * (w_star + ec + 3) ≤ 4 * Ks_sum + 8 * W := by omega
  have h3 : (2 * D - 8) * 1 ≤ (2 * D - 8) * W := Nat.mul_le_mul_left _ hW1
  have h4 : 2 * (D * W) = (2 * D - 8) * W + 8 * W := by
    rw [← Nat.mul_assoc, ← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  omega
private lemma br2A_contra_m2_b0 {D h_min W ec w_star δ A_pos S Ks_sum : ℕ}
    (hD : 5 ≤ D) (hmin3 : 3 ≤ h_min) (hW1 : 1 ≤ W) (hec : D * W ≤ 2 * ec)
    (hA_lb : w_star + ec + S + 2 ≤ A_pos + 2 * W)
    (hKs_lb : A_pos + 2 * (δ + 1) ≤ Ks_sum + S)
    (hKs_ub : (2 + h_min) * Ks_sum ≤ 2 * (2 * w_star + D - 1)) :
    False := by
  have h5Ks : 5 * Ks_sum ≤ 2 * (2 * w_star + D - 1) :=
    le_trans (Nat.mul_le_mul_right _ (by omega)) hKs_ub
  have h1 : 10 * (w_star + ec + 4) ≤ 10 * Ks_sum + 20 * W := by omega
  have h3 : (5 * D - 20) * 1 ≤ (5 * D - 20) * W := Nat.mul_le_mul_left _ hW1
  have h4 : 5 * (D * W) = (5 * D - 20) * W + 20 * W := by
    rw [← Nat.mul_assoc, ← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  omega
private lemma br2A_contra_m2_b1 {D h_min W ec W2 r w_star δ A_pos S Ks_sum : ℕ}
    (hD : 5 ≤ D) (hmin3 : 3 ≤ h_min) (hec : D * W ≤ 2 * ec)
    (hw_lb : W + r + 1 ≤ w_star)
    (hb_W : W2 + r + 2 ≤ W)
    (hA_lb : w_star + ec + S + 2 ≤ A_pos + 2 * W)
    (hKs_lb : A_pos + (δ + 1) + (W2 + r + 1) ≤ Ks_sum + S + W)
    (hKs_ub : (1 + h_min) * Ks_sum ≤ 2 * w_star + D - 1) :
    False := by
  have h4Ks : 4 * Ks_sum ≤ 2 * w_star + D - 1 :=
    le_trans (Nat.mul_le_mul_right _ (by omega)) hKs_ub
  have hW2 : 2 ≤ W := by omega
  have h3 : (2 * D - 10) * 2 ≤ (2 * D - 10) * W := Nat.mul_le_mul_left _ hW2
  have h4 : 2 * (D * W) = (2 * D - 10) * W + 10 * W := by
    rw [← Nat.mul_assoc, ← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  omega
private lemma br2A_contra_m3_b0 {D h_min m_P W ec W1 r w_star δ A_pos S Kr_sum : ℕ}
    (hmin3 : 3 ≤ h_min) (hm3 : 3 ≤ m_P) (hmp_le : m_P + h_min ≤ D)
    (hW1 : 1 ≤ W) (hec : D * W ≤ 2 * ec)
    (hw_lb : W + r + 1 ≤ w_star)
    (ht_ub : w_star + 1 ≤ δ + W1 + r + W)
    (hA_lb : w_star + ec + S + 2 ≤ A_pos + 2 * W)
    (hA_ub : A_pos + m_P * (r + δ + 1) ≤ m_P * w_star)
    (hKr_lb : A_pos + m_P * (W1 + δ + 1) ≤ Kr_sum + S)
    (hKr_ub : (m_P + h_min) * Kr_sum ≤ m_P * (2 * w_star + 4 * W1 + D - 1)) :
    False := by
  have hsub1 : 1 ≤ 2 * w_star + 4 * W1 + D := by omega
  zify [hsub1] at hmin3 hm3 hmp_le hW1 hec hw_lb ht_ub hA_lb hA_ub hKr_lb hKr_ub
  set m : ℤ := (m_P : ℤ)
  set h : ℤ := (h_min : ℤ)
  set Dz : ℤ := (D : ℤ)
  set Wz : ℤ := (W : ℤ)
  set ecz : ℤ := (ec : ℤ)
  set W1z : ℤ := (W1 : ℤ)
  set rz : ℤ := (r : ℤ)
  set wz : ℤ := (w_star : ℤ)
  set δz : ℤ := (δ : ℤ)
  set Az : ℤ := (A_pos : ℤ)
  set Sz : ℤ := (S : ℤ)
  set Krz : ℤ := (Kr_sum : ℤ)
  have h1 : m * (wz + 1) ≤ m * (δz + W1z + rz + Wz) :=
    mul_le_mul_of_nonneg_left ht_ub (by linarith)
  have hS_nn : (0 : ℤ) ≤ Sz := Nat.cast_nonneg S
  have hδ_nn : (0 : ℤ) ≤ δz := Nat.cast_nonneg δ
  have hr_nn : (0 : ℤ) ≤ rz := Nat.cast_nonneg r
  have hW1_lb : wz + ecz + 2 - (m + 2) * Wz + 2 * m ≤ m * W1z := by linarith
  have hKr_s : wz + ecz + 2 - 2 * Wz + m * (W1z + 1) ≤ Krz := by nlinarith
  have hmul_Kr : (m + h) * (wz + ecz + 2 - 2 * Wz + m * (W1z + 1)) ≤
      m * (2 * wz + 4 * W1z + Dz - 1) :=
    le_trans (mul_le_mul_of_nonneg_left hKr_s (by linarith)) hKr_ub
  have hmul_W1 : (m + h - 4) * (wz + ecz + 2 - (m + 2) * Wz + 2 * m) ≤ (m + h - 4) * (m * W1z) :=
    mul_le_mul_of_nonneg_left hW1_lb (by linarith)
  have h2ec : (2 * m + 2 * h - 4) * (Dz * Wz) ≤ (2 * m + 2 * h - 4) * (2 * ecz) :=
    mul_le_mul_of_nonneg_left hec (by linarith)
  set a : ℤ := m - 3
  set c : ℤ := h - 3
  set d : ℤ := Dz - m - h
  set e : ℤ := Wz - 1
  set f : ℤ := wz - Wz - 1
  have hd : 0 ≤ d := by linarith
  have hf : 0 ≤ f := by linarith
  have hpos : 0 < 74 + 32 * a + 6 * a * c + 2 * a * c * e + 2 * a * d * e + 2 * a * e + 4 * a^2 +
      34 * c + 2 * c * d + 2 * c * d * e + 10 * c * e + 4 * c * f + 2 * c^2 + 2 * c^2 * e +
      2 * d + 8 * d * e + 8 * e + 4 * f := by positivity
  linarith
private lemma poly_b1_pos {m h Dz Wz wz : ℤ}
    (hm3 : 3 ≤ m) (hh3 : 3 ≤ h) (hD : m + h ≤ Dz) (hW : 2 ≤ Wz) (hw : Wz + 1 ≤ wz) :
    0 < 2 * ((m - 1) * ((m + h) * (wz + 3 - 3 * Wz + (m - 1)) - m * (2 * wz + Dz - 1)) +
      ((m + h) * (m - 1) - 4 * m) * (wz + 3 - (m + 2) * Wz + 2 * (m - 1))) +
      ((m - 1) * (m + h) + ((m + h) * (m - 1) - 4 * m)) * (Dz * Wz) := by
  have ha : 0 ≤ m - 3 := by linarith
  have hc : 0 ≤ h - 3 := by linarith
  have hd : 0 ≤ Dz - m - h := by linarith
  have he : 0 ≤ Wz - 2 := by linarith
  have hf : 0 ≤ wz - Wz - 1 := by linarith
  generalize ha_eq : m - 3 = a at ha
  generalize hc_eq : h - 3 = c at hc
  generalize hd_eq : Dz - m - h = d at hd
  generalize he_eq : Wz - 2 = e at he
  generalize hf_eq : wz - Wz - 1 = f at hf
  have hm_eq : m = a + 3 := by linarith
  have hh_eq : h = c + 3 := by linarith
  have hD_eq : Dz = a + c + d + 6 := by linarith
  have hW_eq : Wz = e + 2 := by linarith
  have hw_eq : wz = e + f + 3 := by linarith
  rw [hm_eq, hh_eq, hD_eq, hW_eq, hw_eq]
  have heq : 2 * ((a + 3 - 1) * ((a + 3 + (c + 3)) * (e + f + 3 + 3 - 3 * (e + 2) + (a + 3 - 1)) -
        (a + 3) * (2 * (e + f + 3) + (a + c + d + 6) - 1)) +
      ((a + 3 + (c + 3)) * (a + 3 - 1) - 4 * (a + 3)) *
        (e + f + 3 + 3 - (a + 3 + 2) * (e + 2) + 2 * (a + 3 - 1))) +
      ((a + 3 - 1) * (a + 3 + (c + 3)) + ((a + 3 + (c + 3)) * (a + 3 - 1) - 4 * (a + 3))) *
        ((a + c + d + 6) * (e + 2)) =
      (60 + 102 * a + 54 * a * c + 4 * a * c * d + 2 * a * c * d * e + 12 * a * c * e +
        4 * a * c * f + 4 * a * c^2 + 2 * a * c^2 * e) +
      (14 * a * d + 12 * a * d * e + 4 * a * f + 36 * a^2 + 8 * a^2 * c + 2 * a^2 * c * e +
        2 * a^2 * d + 2 * a^2 * d * e + 4 * a^3) +
      (68 * c + 8 * c * d + 4 * c * d * e + 12 * c * e + 8 * c * f + 8 * c^2 +
        4 * c^2 * e + 12 * d + 12 * d * e) := by ring
  rw [heq]
  have hp1 : 0 < 60 + 102 * a + 54 * a * c + 4 * a * c * d + 2 * a * c * d * e + 12 * a * c * e +
      4 * a * c * f + 4 * a * c^2 + 2 * a * c^2 * e := by positivity
  have hp2 : 0 ≤ 14 * a * d + 12 * a * d * e + 4 * a * f + 36 * a^2 + 8 * a^2 * c + 2 * a^2 * c * e +
      2 * a^2 * d + 2 * a^2 * d * e + 4 * a^3 := by positivity
  have hp3 : 0 ≤ 68 * c + 8 * c * d + 4 * c * d * e + 12 * c * e + 8 * c * f + 8 * c^2 +
      4 * c^2 * e + 12 * d + 12 * d * e := by positivity
  linarith only [hp1, hp2, hp3]
private lemma br2A_contra_m3_b1 {D h_min m_P W ec W1 W2 r w_star δ A_pos S Kr_sum : ℕ}
    (hmin3 : 3 ≤ h_min) (hm3 : 3 ≤ m_P) (hmp_le : m_P + h_min ≤ D)
    (hec : D * W ≤ 2 * ec)
    (hw_lb : W + r + 1 ≤ w_star)
    (ht_ub : w_star + 1 ≤ δ + W1 + r + W)
    (hb_W : W2 + r + 2 ≤ W)
    (hA_lb : w_star + ec + S + 2 ≤ A_pos + 2 * W)
    (hA_ub : A_pos + (m_P - 1) * (r + δ + 1) + (W2 + r + 1) ≤ (m_P - 1) * w_star + W)
    (hKr_lb : A_pos + (m_P - 1) * (W1 + δ + 1) + (W2 + r + 1) ≤ Kr_sum + S + W)
    (hKr_ub : (m_P + h_min) * Kr_sum ≤ m_P * (2 * w_star + 4 * W1 + D - 1)) :
    False := by
  have hsub1 : 1 ≤ 2 * w_star + 4 * W1 + D := by omega
  have hm1 : 1 ≤ m_P := by omega
  zify [hsub1, hm1] at hmin3 hm3 hmp_le hec hw_lb ht_ub hb_W hA_lb hA_ub hKr_lb hKr_ub
  set m : ℤ := (m_P : ℤ)
  set h : ℤ := (h_min : ℤ)
  set j : ℤ := m - 1
  set Dz : ℤ := (D : ℤ)
  set Wz : ℤ := (W : ℤ)
  set ecz : ℤ := (ec : ℤ)
  set W1z : ℤ := (W1 : ℤ)
  set W2z : ℤ := (W2 : ℤ)
  set rz : ℤ := (r : ℤ)
  set wz : ℤ := (w_star : ℤ)
  set δz : ℤ := (δ : ℤ)
  set Az : ℤ := (A_pos : ℤ)
  set Sz : ℤ := (S : ℤ)
  set Krz : ℤ := (Kr_sum : ℤ)
  have hj_pos : (0 : ℤ) ≤ j := by linarith
  have hS_nn : (0 : ℤ) ≤ Sz := Nat.cast_nonneg S
  have hδ_nn : (0 : ℤ) ≤ δz := Nat.cast_nonneg δ
  have hW2_nn : (0 : ℤ) ≤ W2z := Nat.cast_nonneg W2
  have hr_nn : (0 : ℤ) ≤ rz := Nat.cast_nonneg r
  have h1 : j * (wz + 1) ≤ j * (δz + W1z + rz + Wz) := mul_le_mul_of_nonneg_left ht_ub hj_pos
  have hW1_lb : wz + ecz + 3 - (m + 2) * Wz + 2 * j ≤ j * W1z := by linarith
  have hKr_s : wz + ecz + 3 - 3 * Wz + j * (W1z + 1) ≤ Krz := by nlinarith
  have hmul_Kr : (m + h) * (wz + ecz + 3 - 3 * Wz + j * (W1z + 1)) ≤
      m * (2 * wz + 4 * W1z + Dz - 1) :=
    le_trans (mul_le_mul_of_nonneg_left hKr_s (by linarith)) hKr_ub
  set K1 : ℤ := (m + h) * j - 4 * m
  have hK1_nn : 0 ≤ K1 := by
    have heq : K1 = (m - 3)^2 + (m - 3) * (h - 3) + 4 * (m - 3) + 2 * (h - 3) := by
      dsimp only [K1, j]; ring
    rw [heq]; positivity
  have hmul_j : j * ((m + h) * (wz + ecz + 3 - 3 * Wz + j * (W1z + 1))) ≤
      j * (m * (2 * wz + 4 * W1z + Dz - 1)) :=
    mul_le_mul_of_nonneg_left hmul_Kr hj_pos
  have hmul_W1 : K1 * (wz + ecz + 3 - (m + 2) * Wz + 2 * j) ≤ K1 * (j * W1z) :=
    mul_le_mul_of_nonneg_left hW1_lb hK1_nn
  have hcoeff_ec : 0 ≤ j * (m + h) + K1 := by nlinarith
  have h2ec : (j * (m + h) + K1) * (Dz * Wz) ≤ (j * (m + h) + K1) * (2 * ecz) :=
    mul_le_mul_of_nonneg_left hec hcoeff_ec
  have h2comb : 2 * (j * ((m + h) * (wz + 3 - 3 * Wz + j) - m * (2 * wz + Dz - 1)) +
      K1 * (wz + 3 - (m + 2) * Wz + 2 * j)) + (j * (m + h) + K1) * (Dz * Wz) ≤ 0 := by
    linarith
  have hpos : 0 < 2 * (j * ((m + h) * (wz + 3 - 3 * Wz + j) - m * (2 * wz + Dz - 1)) +
      K1 * (wz + 3 - (m + 2) * Wz + 2 * j)) + (j * (m + h) + K1) * (Dz * Wz) :=
    poly_b1_pos hm3 hmin3 hmp_le (by linarith) (by linarith)
  linarith only [h2comb, hpos]
private lemma br2A_contra_m3_b2 {D h_min m_P b j_P W ec W1 W2 r w_star δ A_pos S Kr_sum : ℕ}
    (hmin3 : 3 ≤ h_min) (hm3 : 3 ≤ m_P) (hmp_le : m_P + h_min ≤ D)
    (hj : j_P + b = m_P) (hj1 : 1 ≤ j_P) (hb2 : 2 ≤ b)
    (hec : D * W ≤ 2 * ec)
    (hw_lb : W + r + 1 ≤ w_star)
    (hb_W : W2 + r + 2 ≤ W)
    (hA_lb : w_star + ec + S + 2 ≤ A_pos + 2 * W)
    (hKr_lb : A_pos + j_P * (W1 + δ + 1) + (b - 1) * (W1 + w_star + W2 + 1) + (W2 + r + 1) ≤
      Kr_sum + S + b * W)
    (hKr_ub : (m_P + h_min) * Kr_sum ≤ m_P * (2 * w_star + 4 * W1 + D - 1)) :
    False := by
  have hsub1 : 1 ≤ 2 * w_star + 4 * W1 + D := by omega
  have hb1 : 1 ≤ b := by omega
  zify [hsub1, hb1] at hmin3 hm3 hmp_le hj hj1 hb2 hec hw_lb hb_W hA_lb hKr_lb hKr_ub
  set m : ℤ := (m_P : ℤ)
  set h : ℤ := (h_min : ℤ)
  set bz : ℤ := (b : ℤ)
  set jz : ℤ := (j_P : ℤ)
  set Dz : ℤ := (D : ℤ)
  set Wz : ℤ := (W : ℤ)
  set ecz : ℤ := (ec : ℤ)
  set W1z : ℤ := (W1 : ℤ)
  set W2z : ℤ := (W2 : ℤ)
  set rz : ℤ := (r : ℤ)
  set wz : ℤ := (w_star : ℤ)
  set δz : ℤ := (δ : ℤ)
  set Az : ℤ := (A_pos : ℤ)
  set Sz : ℤ := (S : ℤ)
  set Krz : ℤ := (Kr_sum : ℤ)
  have hδ_nn : (0 : ℤ) ≤ δz := Nat.cast_nonneg δ
  have hW1_nn : (0 : ℤ) ≤ W1z := Nat.cast_nonneg W1
  have hW2_nn : (0 : ℤ) ≤ W2z := Nat.cast_nonneg W2
  have hr_nn : (0 : ℤ) ≤ rz := Nat.cast_nonneg r
  have hKr_s : (m - 1) * W1z + bz * wz + ecz + 2 + m - (bz + 2) * Wz ≤ Krz := by
    nlinarith
  have hmul_Kr : (m + h) * ((m - 1) * W1z + bz * wz + ecz + 2 + m - (bz + 2) * Wz) ≤
      m * (2 * wz + 4 * W1z + Dz - 1) :=
    le_trans (mul_le_mul_of_nonneg_left hKr_s (by linarith)) hKr_ub
  have hK1_nn : 0 ≤ (m + h) * (m - 1) - 4 * m := by
    have heq : (m + h) * (m - 1) - 4 * m = (m - 3)^2 + (m - 3) * (h - 3) + 4 * (m - 3) + 2 * (h - 3) := by ring
    rw [heq]; positivity
  have hdrop_W1 : (m + h) * (bz * wz + ecz + 2 + m - (bz + 2) * Wz) ≤ m * (2 * wz + Dz - 1) := by
    have hW1_term : 0 ≤ ((m + h) * (m - 1) - 4 * m) * W1z := mul_nonneg hK1_nn hW1_nn
    linarith
  have h2ec : (m + h) * (Dz * Wz) ≤ (m + h) * (2 * ecz) :=
    mul_le_mul_of_nonneg_left hec (by linarith)
  have h2comb : 2 * ((m + h) * (bz * wz + 2 + m - (bz + 2) * Wz) - m * (2 * wz + Dz - 1)) +
      (m + h) * (Dz * Wz) ≤ 0 := by linarith
  set u : ℤ := jz - 1
  set v : ℤ := bz - 2
  set c : ℤ := h - 3
  set d : ℤ := Dz - m - h
  set e : ℤ := Wz - 2
  set f : ℤ := wz - Wz - 1
  have hd : 0 ≤ d := by linarith
  have he : 0 ≤ e := by linarith
  have hf : 0 ≤ f := by linarith
  have hpoly : 2 * ((m + h) * (bz * wz + 2 + m - (bz + 2) * Wz) - m * (2 * wz + Dz - 1)) +
      (m + h) * (Dz * Wz) =
      42 + 24 * c + 2 * c * d + c * d * e + 8 * c * e + 2 * c * e * u + 2 * c * e * v +
      4 * c * f + 2 * c * f * v + 4 * c * u + 6 * c * v + 2 * c^2 + c^2 * e +
      6 * d + 6 * d * e + d * e * u + d * e * v + 4 * e * u + 2 * e * u * v + e * u^2 +
      4 * e * v + e * v^2 + 12 * f + 2 * f * u * v + 12 * f * v + 2 * f * v^2 +
      14 * u + 6 * u * v + 2 * u^2 + 26 * v + 4 * v^2 := by
    have hb_eq : bz = v + 2 := by linarith
    have hm_eq : m = u + v + 3 := by linarith
    have hh_eq : h = c + 3 := by linarith
    have hD_eq : Dz = u + v + c + d + 6 := by linarith
    have hW_eq : Wz = e + 2 := by linarith
    have hw_eq : wz = e + f + 3 := by linarith
    rw [hm_eq, hh_eq, hb_eq, hD_eq, hW_eq, hw_eq]; ring
  have hpos : 0 < 42 + 24 * c + 2 * c * d + c * d * e + 8 * c * e + 2 * c * e * u + 2 * c * e * v +
      4 * c * f + 2 * c * f * v + 4 * c * u + 6 * c * v + 2 * c^2 + c^2 * e +
      6 * d + 6 * d * e + d * e * u + d * e * v + 4 * e * u + 2 * e * u * v + e * u^2 +
      4 * e * v + e * v^2 + 12 * f + 2 * f * u * v + 12 * f * v + 2 * f * v^2 +
      14 * u + 6 * u * v + 2 * u^2 + 26 * v + 4 * v^2 := by positivity
  linarith only [h2comb, hpoly, hpos]
theorem br2A_step4_contra {D h_min m_P b j_P W ec W1 W2 r w_star δ A_pos S Ks_sum Kr_sum : ℕ}
    (hD : 5 ≤ D) (hmin3 : 3 ≤ h_min) (hmp1 : 1 ≤ m_P) (hmp_le : m_P + h_min ≤ D)
    (hj : j_P + b = m_P) (hj1 : 1 ≤ j_P)
    (hW1 : 1 ≤ W) (hec : D * W ≤ 2 * ec)
    (hw_lb : W + r + 1 ≤ w_star)
    (ht_ub : w_star + 1 ≤ δ + W1 + r + W)
    (hb_W : 1 ≤ b → W2 + r + 2 ≤ W)
    (hA_lb : w_star + ec + S + 2 ≤ A_pos + 2 * W)
    (hA_ub : A_pos + j_P * (r + δ + 1) + b * (W2 + r + 1) ≤ j_P * w_star + b * W)
    (hKs_lb : A_pos + j_P * (δ + 1) + b * (W2 + r + 1) ≤ Ks_sum + S + b * W)
    (hKs_ub : (j_P + h_min) * Ks_sum ≤ j_P * (2 * w_star + D - 1))
    (hKr_lb_b0 : b = 0 → A_pos + m_P * (W1 + δ + 1) ≤ Kr_sum + S)
    (hKr_lb_b1 : 1 ≤ b →
      A_pos + j_P * (W1 + δ + 1) + (b - 1) * (W1 + w_star + W2 + 1) + (W2 + r + 1) ≤
        Kr_sum + S + b * W)
    (hKr_ub : (m_P + h_min) * Kr_sum ≤ m_P * (2 * w_star + 4 * W1 + D - 1)) :
    False := by
  by_cases hm1 : m_P = 1
  · have hb0 : b = 0 := by omega
    have hj1eq : j_P = 1 := by omega
    subst hm1 hb0 hj1eq
    simp only [one_mul, zero_mul, add_zero] at hKs_lb hKs_ub
    exact br2A_contra_m1 hD hmin3 hW1 hec hA_lb hKs_lb hKs_ub
  · by_cases hm2 : m_P = 2
    · by_cases hb0 : b = 0
      · have hj2 : j_P = 2 := by omega
        subst hm2 hb0 hj2
        simp only [zero_mul, add_zero] at hKs_lb hKs_ub
        exact br2A_contra_m2_b0 hD hmin3 hW1 hec hA_lb hKs_lb hKs_ub
      · have hb1 : b = 1 := by omega
        have hj1eq : j_P = 1 := by omega
        subst hm2 hb1 hj1eq
        simp only [one_mul] at hKs_lb hKs_ub
        exact br2A_contra_m2_b1 hD hmin3 hec hw_lb (hb_W le_rfl) hA_lb hKs_lb hKs_ub
    · have hm3 : 3 ≤ m_P := by omega
      by_cases hb0 : b = 0
      · have hjeq : j_P = m_P := by omega
        subst hb0 hjeq
        simp only [zero_mul, add_zero] at hA_ub
        exact br2A_contra_m3_b0 hmin3 hm3 hmp_le hW1 hec hw_lb ht_ub hA_lb hA_ub (hKr_lb_b0 rfl) hKr_ub
      · by_cases hb1 : b = 1
        · have hjeq : j_P = m_P - 1 := by omega
          have hKr1 := hKr_lb_b1 (by omega)
          subst hb1 hjeq
          simp only [one_mul, Nat.sub_self, zero_mul, add_zero] at hA_ub hKr1
          exact br2A_contra_m3_b1 hmin3 hm3 hmp_le hec hw_lb ht_ub (hb_W le_rfl) hA_lb hA_ub hKr1 hKr_ub
        · have hb2 : 2 ≤ b := by omega
          exact br2A_contra_m3_b2 hmin3 hm3 hmp_le hj hj1 hb2 hec hw_lb (hb_W (by omega))
            hA_lb (hKr_lb_b1 (by omega)) hKr_ub
end Erdos561
end Mod72
section Mod73
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
theorem tauAB_eq_zero_of_bipartite {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    (hbip : ∃ f : Fin N → Bool, ∀ x y, G.Adj x y → f x ≠ f y) :
    tauAB G 1 (D - 1) = 0 := by
  by_contra hne
  have hpos : 1 ≤ tauAB G 1 (D - 1) := by omega
  obtain ⟨Ks, _, _, hKne, hcomp, _, _, _, _⟩ := exists_vd_small_comps_nu hD hdeg hpos
  let K := Ks.head hKne
  have hK : OddDegDComp G D K := hcomp K (List.head_mem hKne)
  obtain ⟨f, hf⟩ := hbip
  let KT := K.filter (fun v => f v = true)
  let KF := K.filter (fun v => f v = false)
  have hpart : KT.card + KF.card = K.card := by
    have h := Finset.card_filter_add_card_filter_not (s := K) (p := fun v => f v = true)
    have heq : K.filter (fun v => ¬ f v = true) = KF := by
      ext v; simp only [Finset.mem_filter, KF]; cases f v <;> simp
    rw [heq] at h; exact h
  have hswap : ∑ v ∈ KT, degIn G K v = ∑ u ∈ KF, degIn G K u := by
    have h1 : ∀ v ∈ KT, degIn G K v = (KF.filter (G.Adj v)).card := fun v hv => by
      unfold degIn; congr 1; ext w; simp only [Finset.mem_filter, KT, KF] at hv ⊢
      refine ⟨fun ⟨hwK, hvw⟩ => ⟨⟨hwK, ?_⟩, hvw⟩, fun ⟨⟨hwK, _⟩, hvw⟩ => ⟨hwK, hvw⟩⟩
      have := hf v w hvw; rw [hv.2] at this; cases hfw : f w <;> simp_all
    have h2 : ∀ u ∈ KF, degIn G K u = (KT.filter (G.Adj u)).card := fun u hu => by
      unfold degIn; congr 1; ext w; simp only [Finset.mem_filter, KT, KF] at hu ⊢
      refine ⟨fun ⟨hwK, huw⟩ => ⟨⟨hwK, ?_⟩, huw⟩, fun ⟨⟨hwK, _⟩, huw⟩ => ⟨hwK, huw⟩⟩
      have := hf u w huw; rw [hu.2] at this; cases hfw : f w <;> simp_all
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
    simp only [Finset.card_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => by simp only [G.adj_comm v u]))
  have hdeg_le : ∀ v ∈ K, degIn G K v ≤ D := fun v hv => by
    have hvd := hK.hdeg_G v hv; rw [← G.card_neighborFinset_eq_degree] at hvd
    have hsub : K.filter (G.Adj v) ⊆ G.neighborFinset v := fun w hw =>
      (mem_neighborFinset ..).mpr (Finset.mem_filter.mp hw).2
    have hcard := Finset.card_le_card hsub
    change degIn G K v ≤ (G.neighborFinset v).card at hcard; omega
  have hbdry_ge_sub : ∀ A ⊆ K, D * A.card - ∑ v ∈ A, degIn G K v ≤ bdryDef G D K := fun A hA => by
    have h1 : ∑ v ∈ A, (D - degIn G K v) ≤ bdryDef G D K := Finset.sum_le_sum_of_subset hA
    have h2 : ∑ v ∈ A, (D - degIn G K v) + ∑ v ∈ A, degIn G K v = D * A.card := by
      rw [← Finset.sum_add_distrib]
      calc ∑ v ∈ A, ((D - degIn G K v) + degIn G K v) = ∑ _v ∈ A, D :=
            Finset.sum_congr rfl (fun v hv => by have := hdeg_le v (hA hv); omega)
        _ = D * A.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  have hsum_le : ∀ A ⊆ K, ∑ v ∈ A, degIn G K v ≤ D * A.card := fun A hA => by
    calc ∑ v ∈ A, degIn G K v ≤ ∑ _v ∈ A, D := Finset.sum_le_sum (fun v hv => hdeg_le v (hA hv))
      _ = D * A.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hbdry_le := hK.hb_le
  rcases hK.hodd with ⟨w, hw⟩
  by_cases hgt : KF.card < KT.card
  · have h1 := hbdry_ge_sub KT (Finset.filter_subset _ _)
    have h2 := hsum_le KF (Finset.filter_subset _ _)
    have h3 : D * KF.card + D ≤ D * KT.card := by
      have : KF.card + 1 ≤ KT.card := by omega
      calc D * KF.card + D = D * (KF.card + 1) := by rw [Nat.mul_add, mul_one]
        _ ≤ D * KT.card := Nat.mul_le_mul_left D this
    omega
  ·
    have h1 := hbdry_ge_sub KF (Finset.filter_subset _ _)
    have h2 := hsum_le KT (Finset.filter_subset _ _)
    have h3 : D * KT.card + D ≤ D * KF.card := by
      have : KT.card + 1 ≤ KF.card := by omega
      calc D * KT.card + D = D * (KT.card + 1) := by rw [Nat.mul_add, mul_one]
        _ ≤ D * KF.card := Nat.mul_le_mul_left D this
    omega
lemma starForestL_edgeCount {a : List ℕ} (ha : IsValidSeq a) :
    (starForestL a).edgeSet.ncard = excessSum a + a.length := by
  have h := starForest_edgeSet_ncard a.length (fun i => a[i])
  change (starForestL a).edgeSet.ncard = ∑ i : Fin a.length, a[i] at h
  rw [h]; unfold excessSum
  have hsum : ∑ i : Fin a.length, a[i] = ∑ i : Fin a.length, ((a[i] - 1) + 1) :=
    Finset.sum_congr rfl (fun i _ => by have := isValidSeq_pos ha i; omega)
  rw [hsum, Finset.sum_add_distrib]; simp
private lemma deleteVertsEdges_indep_degD {N D : ℕ} {G : SimpleGraph (Fin N)}
    {I : Finset (Fin N)} (hI_deg : ∀ v ∈ I, G.degree v = D)
    (hI_indep : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) :
    G.edgeSet.ncard = D * I.card + (deleteVertsEdges G I).edgeSet.ncard := by
  induction I using Finset.induction_on generalizing G with
  | empty => simp [deleteVertsEdges_empty]
  | @insert v S hv ih =>
    rw [Finset.card_insert_of_notMem hv, deleteVertsEdges_insert_left]
    have hdeg_v := hI_deg v (Finset.mem_insert_self v S)
    have hev := edgeSet_ncard_eq_degree_add_deleteVertexEdges G v
    have hS_deg : ∀ u ∈ S, (deleteVertexEdges G v).degree u = D := fun u hu => by
      have hne : u ≠ v := fun h => hv (h ▸ hu)
      have hno : ¬ G.Adj v u := hI_indep v (Finset.mem_insert_self v S) u (Finset.mem_insert_of_mem hu)
      have heq : (deleteVertexEdges G v).neighborFinset u = G.neighborFinset u := by
        ext w; rw [mem_neighborFinset, mem_neighborFinset]; simp only [deleteVertexEdges]
        exact ⟨fun h => h.1, fun h => ⟨h, hne, fun hw => hno (hw ▸ h.symm)⟩⟩
      rw [← (deleteVertexEdges G v).card_neighborFinset_eq_degree, heq, G.card_neighborFinset_eq_degree]
      exact hI_deg u (Finset.mem_insert_of_mem hu)
    have hS_indep : ∀ u ∈ S, ∀ w ∈ S, ¬ (deleteVertexEdges G v).Adj u w := fun u hu w hw h =>
      hI_indep u (Finset.mem_insert_of_mem hu) w (Finset.mem_insert_of_mem hw) h.1
    have hih := ih hS_deg hS_indep
    have hmul : D * (S.card + 1) = D * S.card + D := by rw [Nat.mul_add, mul_one]
    omega
theorem partA_Wtop_one_close {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    (htau_pos : 1 ≤ tauAB G 1 (D - 1))
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (ha0 : a[0]'(isValidSeq_length_pos ha) = D)
    (hArr : Arrows G (starForestL a) (starForestL b)) :
    D * (b.length - 1) + excessSum a + a.length + 1 ≤ G.edgeSet.ncard := by
  let isIndepD : Finset (Fin N) → Prop := fun I =>
    (∀ v ∈ I, G.degree v = D) ∧ (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v)
  let cands := (Finset.univ : Finset (Finset (Fin N))).filter isIndepD
  have hcne : cands.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩⟩⟩
  obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image cands Finset.card hcne
  have hI_prop := (Finset.mem_filter.mp hI_mem).2
  have hcopy_of_lt : ∀ J : Finset (Fin N), J.card < b.length →
      Nonempty ((starForestL a).Copy (deleteVertsEdges G J)) := fun J hJ => by
    let R := deleteVertsEdges G J
    have hRle : R ≤ G := deleteVertsEdges_le G J
    rcases hArr R hRle with hred | hblue
    · exact hred
    · exfalso; obtain ⟨c⟩ := hblue
      have hcov : ∀ x y, (G \ R).Adj x y →
          (∃ K ∈ (∅ : Finset (Finset (Fin N))), x ∈ K ∧ y ∈ K) ∨
            x ∈ J ∨ y ∈ J ∨ x ∈ (∅ : Finset (Fin N)) ∨ y ∈ (∅ : Finset (Fin N)) ∨
            (⊥ : SimpleGraph (Fin N)).Adj x y := fun x y ⟨hG, hnotR⟩ => by
        by_cases hx : x ∈ J
        · exact Or.inr (Or.inl hx)
        · by_cases hy : y ∈ J
          · exact Or.inr (Or.inr (Or.inl hy))
          · exact absurd ⟨hG, hx, hy⟩ hnotR
      have hle := blue_starForest_le_starCover (Ks₂ := ∅) (X := J) (U₂ := ∅) (H₂ := ⊥) hb hcov c
      simp at hle; omega
  have hI_ge : b.length ≤ I.card := by
    by_contra hlt; push Not at hlt
    obtain ⟨c⟩ := hcopy_of_lt I hlt
    let idx0 : Fin a.length := ⟨0, isValidSeq_length_pos ha⟩
    let v0 := c ⟨idx0, 0⟩
    have hv0_degR : D ≤ (deleteVertsEdges G I).degree v0 := by
      rw [← (deleteVertsEdges G I).card_neighborFinset_eq_degree]
      let f : Fin a[idx0] → Fin N := fun l => c ⟨idx0, l.succ⟩
      have hfinj : Function.Injective f := fun l1 l2 h =>
        Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
      have hsub : (Finset.univ : Finset (Fin a[idx0])).image f ⊆ (deleteVertsEdges G I).neighborFinset v0 := by
        intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
        exact (mem_neighborFinset ..).mpr (c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun i => a[i]) idx0 l))
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin] at hcard
      have ha0' : a[idx0] = D := ha0
      omega
    have hv0_degG : G.degree v0 = D := by
      have := hdeg v0; have := degree_le_of_le (deleteVertsEdges_le G I) (v := v0); omega
    have hv0_notI : v0 ∉ I := fun hvI => by
      have h0 : (deleteVertsEdges G I).degree v0 = 0 := by
        rw [← (deleteVertsEdges G I).card_neighborFinset_eq_degree, Finset.card_eq_zero,
            Finset.eq_empty_iff_forall_notMem]
        intro w hw; exact ((mem_neighborFinset ..).mp hw).2.1 hvI
      omega
    have hv0_noAdj : ∀ u ∈ I, ¬ G.Adj v0 u := fun u hu hvu => by
      have hsub : (deleteVertsEdges G I).neighborFinset v0 ⊆ (G.neighborFinset v0).erase u := fun w hw => by
        have h := (mem_neighborFinset ..).mp hw
        exact Finset.mem_erase.mpr ⟨fun hwu => h.2.2 (hwu ▸ hu), (mem_neighborFinset ..).mpr h.1⟩
      have hcard := Finset.card_le_card hsub
      rw [(deleteVertsEdges G I).card_neighborFinset_eq_degree,
          Finset.card_erase_of_mem ((mem_neighborFinset ..).mpr hvu), G.card_neighborFinset_eq_degree] at hcard
      omega
    have hins_mem : insert v0 I ∈ cands := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨fun u hu => (Finset.mem_insert.mp hu).elim (fun h => h ▸ hv0_degG) (hI_prop.1 u),
       fun u hu w hw => by
         rcases Finset.mem_insert.mp hu with rfl | hu' <;> rcases Finset.mem_insert.mp hw with rfl | hw'
         · exact G.loopless.irrefl v0
         · exact hv0_noAdj w hw'
         · exact fun h => hv0_noAdj u hu' h.symm
         · exact hI_prop.2 u hu' w hw'⟩⟩
    have hle := hI_max (insert v0 I) hins_mem
    rw [Finset.card_insert_of_notMem hv0_notI] at hle; omega
  have hb_pos := isValidSeq_length_pos hb
  obtain ⟨I', hI'sub, hI'card⟩ := Finset.exists_subset_card_eq (show b.length - 1 ≤ I.card by omega)
  have hI'_deg : ∀ v ∈ I', G.degree v = D := fun v hv => hI_prop.1 v (hI'sub hv)
  have hI'_indep : ∀ u ∈ I', ∀ v ∈ I', ¬ G.Adj u v := fun u hu v hv => hI_prop.2 u (hI'sub hu) v (hI'sub hv)
  have hG_split := deleteVertsEdges_indep_degD hI'_deg hI'_indep
  rw [hI'card] at hG_split
  obtain ⟨cA⟩ := hcopy_of_lt I' (by omega)
  have hcopy_le : ∀ (H : SimpleGraph (Fin N)) (c : (starForestL a).Copy H),
      excessSum a + a.length ≤ H.edgeSet.ncard := fun H c => by
    let imE := (starForestL a).edgeFinset.image (Sym2.map c)
    have him_sub : imE ⊆ H.edgeFinset := by
      intro e he; rcases Finset.mem_image.mp he with ⟨e0, he0, rfl⟩
      induction e0 using Sym2.ind with | _ x y => rw [mem_edgeFinset] at he0 ⊢; exact c.toHom.map_rel he0
    have hle := Finset.card_le_card him_sub
    dsimp only [imE] at hle
    rw [Finset.card_image_of_injective _ (Sym2.map.injective (show Function.Injective c from c.injective))] at hle
    have h1 : (starForestL a).edgeFinset.card = (starForestL a).edgeSet.ncard := by
      rw [← Set.ncard_coe_finset, (starForestL a).coe_edgeFinset]
    have h2 : H.edgeFinset.card = H.edgeSet.ncard := by
      rw [← Set.ncard_coe_finset, H.coe_edgeFinset]
    rw [h1, starForestL_edgeCount ha, h2] at hle; exact hle
  have hA_edges := hcopy_le (deleteVertsEdges G I') cA
  by_cases hgt : excessSum a + a.length + 1 ≤ (deleteVertsEdges G I').edgeSet.ncard
  · omega
  · exfalso
    have hA_eq : (deleteVertsEdges G I').edgeSet.ncard = excessSum a + a.length := by omega
    have hsf_exact : ∀ (H : SimpleGraph (Fin N)) (c : (starForestL a).Copy H),
        H.edgeSet.ncard = excessSum a + a.length →
        ∀ u v, H.Adj u v → ∃ (i : Fin a.length) (l : Fin a[i]),
          (u = c ⟨i, 0⟩ ∧ v = c ⟨i, l.succ⟩) ∨ (v = c ⟨i, 0⟩ ∧ u = c ⟨i, l.succ⟩) := by
      intro H c hHeq u v huv
      let imE := (starForestL a).edgeFinset.image (Sym2.map c)
      have him_sub : imE ⊆ H.edgeFinset := by
        intro e he; rcases Finset.mem_image.mp he with ⟨e0, he0, rfl⟩
        induction e0 using Sym2.ind with | _ x y => rw [mem_edgeFinset] at he0 ⊢; exact c.toHom.map_rel he0
      have him_card : imE.card = H.edgeFinset.card := by
        dsimp only [imE]
        rw [Finset.card_image_of_injective _ (Sym2.map.injective (show Function.Injective c from c.injective))]
        have h1 : (starForestL a).edgeFinset.card = (starForestL a).edgeSet.ncard := by
          rw [← Set.ncard_coe_finset, (starForestL a).coe_edgeFinset]
        have h2 : H.edgeFinset.card = H.edgeSet.ncard := by
          rw [← Set.ncard_coe_finset, H.coe_edgeFinset]
        rw [h1, starForestL_edgeCount ha, h2, hHeq]
      have him_eq : imE = H.edgeFinset := Finset.eq_of_subset_of_card_le him_sub (by omega)
      have hmem : s(u, v) ∈ imE := by rw [him_eq, mem_edgeFinset]; exact huv
      rcases Finset.mem_image.mp hmem with ⟨e0, he0, hEq⟩
      induction e0 using Sym2.ind with | _ x y =>
        rw [mem_edgeFinset] at he0
        rcases x with ⟨i, lx⟩; rcases y with ⟨j, ly⟩
        have hxy : (c ⟨i, lx⟩ = u ∧ c ⟨j, ly⟩ = v) ∨ (c ⟨i, lx⟩ = v ∧ c ⟨j, ly⟩ = u) := Sym2.eq_iff.mp hEq
        have hne_xy : (⟨i, lx⟩ : Σ r : Fin a.length, Fin (a[r] + 1)) ≠ ⟨j, ly⟩ := he0.1
        have hrel : i = j ∧ (lx.val = 0 ∨ ly.val = 0) := by
          rcases he0.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨h1, h2⟩
          · exact ⟨h1.symm, h2.symm⟩
        rcases hrel with ⟨rfl, h0⟩
        have hne_l : lx ≠ ly := fun h => hne_xy (by rw [h])
        rcases h0 with hlx | hly
        · have hlx0 : lx = 0 := Fin.ext hlx
          have hly_pos : 0 < ly.val := by
            by_contra h0'; push Not at h0'; exact hne_l (hlx0.trans (Fin.ext (by omega)).symm)
          let l : Fin a[i] := ⟨ly.val - 1, by omega⟩
          have hly_eq : ly = l.succ := Fin.ext (by simp [l]; omega)
          refine ⟨i, l, ?_⟩
          rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨by rw [← h1, hlx0], by rw [← h2, hly_eq]⟩
          · exact Or.inr ⟨by rw [← h1, hlx0], by rw [← h2, hly_eq]⟩
        · have hly0 : ly = 0 := Fin.ext hly
          have hlx_pos : 0 < lx.val := by
            by_contra h0'; push Not at h0'; exact hne_l ((Fin.ext (by omega)).trans hly0.symm)
          let l : Fin a[i] := ⟨lx.val - 1, by omega⟩
          have hlx_eq : lx = l.succ := Fin.ext (by simp [l]; omega)
          refine ⟨i, l, ?_⟩
          rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr ⟨by rw [← h2, hly0], by rw [← h1, hlx_eq]⟩
          · exact Or.inl ⟨by rw [← h2, hly0], by rw [← h1, hlx_eq]⟩
    let idx0 : Fin a.length := ⟨0, isValidSeq_length_pos ha⟩
    let v0 := cA ⟨idx0, 0⟩
    have hv0_degR : D ≤ (deleteVertsEdges G I').degree v0 := by
      rw [← (deleteVertsEdges G I').card_neighborFinset_eq_degree]
      let f : Fin a[idx0] → Fin N := fun l => cA ⟨idx0, l.succ⟩
      have hfinj : Function.Injective f := fun l1 l2 h =>
        Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cA.injective h)).2)
      have hsub : (Finset.univ : Finset (Fin a[idx0])).image f ⊆ (deleteVertsEdges G I').neighborFinset v0 := by
        intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
        exact (mem_neighborFinset ..).mpr (cA.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun i => a[i]) idx0 l))
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin] at hcard
      have ha0' : a[idx0] = D := ha0
      omega
    have hv0_degG : G.degree v0 = D := by
      have := hdeg v0; have := degree_le_of_le (deleteVertsEdges_le G I') (v := v0); omega
    have hv0_notI' : v0 ∉ I' := fun hv => by
      have h0 : (deleteVertsEdges G I').degree v0 = 0 := by
        rw [← (deleteVertsEdges G I').card_neighborFinset_eq_degree, Finset.card_eq_zero,
            Finset.eq_empty_iff_forall_notMem]
        intro w hw; exact ((mem_neighborFinset ..).mp hw).2.1 hv
      omega
    have hv0_noAdj : ∀ x ∈ I', ¬ G.Adj v0 x := fun x hx hvx => by
      have hsub : (deleteVertsEdges G I').neighborFinset v0 ⊆ (G.neighborFinset v0).erase x := fun w hw => by
        have h := (mem_neighborFinset ..).mp hw
        exact Finset.mem_erase.mpr ⟨fun hwx => h.2.2 (hwx ▸ hx), (mem_neighborFinset ..).mpr h.1⟩
      have hcard := Finset.card_le_card hsub
      rw [(deleteVertsEdges G I').card_neighborFinset_eq_degree,
          Finset.card_erase_of_mem ((mem_neighborFinset ..).mpr hvx), G.card_neighborFinset_eq_degree] at hcard
      omega
    let centersA : Finset (Fin N) := (Finset.univ : Finset (Fin a.length)).image (fun i => cA ⟨i, 0⟩)
    let P := I' ∪ centersA
    have hcA_notI' : ∀ (i : Fin a.length) (l : Fin (a[i] + 1)), cA ⟨i, l⟩ ∉ I' := fun i l hmem => by
      rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨l', rfl⟩
      · let l0 : Fin a[i] := ⟨0, isValidSeq_pos ha i⟩
        exact (cA.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l0)).2.1 hmem
      · exact (cA.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l')).2.2 hmem
    have hno_center_adj : ∀ x ∈ I', ∀ i : Fin a.length, ¬ G.Adj x (cA ⟨i, 0⟩) := fun x hx i hxi => by
      by_cases hi0 : i = idx0
      · subst hi0; exact hv0_noAdj x hx hxi.symm
      · let I_star := insert v0 (I'.erase x)
        have hIs_card : I_star.card = b.length - 1 := by
          have hv0_not : v0 ∉ I'.erase x := fun h => hv0_notI' (Finset.mem_of_mem_erase h)
          have hposI' : 1 ≤ I'.card := Finset.card_pos.mpr ⟨x, hx⟩
          rw [Finset.card_insert_of_notMem hv0_not, Finset.card_erase_of_mem hx]; omega
        have hIs_deg : ∀ u ∈ I_star, G.degree u = D := fun u hu =>
          (Finset.mem_insert.mp hu).elim (fun h => h ▸ hv0_degG) (fun h => hI'_deg u (Finset.mem_of_mem_erase h))
        have hIs_indep : ∀ u ∈ I_star, ∀ w ∈ I_star, ¬ G.Adj u w := fun u hu w hw => by
          rcases Finset.mem_insert.mp hu with rfl | hu' <;> rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact G.loopless.irrefl v0
          · exact hv0_noAdj w (Finset.mem_of_mem_erase hw')
          · exact fun h => hv0_noAdj u (Finset.mem_of_mem_erase hu') h.symm
          · exact hI'_indep u (Finset.mem_of_mem_erase hu') w (Finset.mem_of_mem_erase hw')
        have hIs_split := deleteVertsEdges_indep_degD hIs_deg hIs_indep
        rw [hIs_card] at hIs_split
        have hIs_eq : (deleteVertsEdges G I_star).edgeSet.ncard = excessSum a + a.length := by omega
        obtain ⟨cB⟩ := hcopy_of_lt I_star (by omega)
        have hx_notIs : x ∉ I_star := fun h =>
          (Finset.mem_insert.mp h).elim (fun hx0 => hv0_notI' (hx0 ▸ hx)) (fun h' => (Finset.notMem_erase x I') h')
        have hci_notIs : cA ⟨i, 0⟩ ∉ I_star := fun h =>
          (Finset.mem_insert.mp h).elim (fun heq => hi0 (congrArg Sigma.fst (cA.injective heq)))
            (fun h' => hcA_notI' i 0 (Finset.mem_of_mem_erase h'))
        let l0 : Fin a[i] := ⟨0, isValidSeq_pos ha i⟩
        have hcl_notIs : cA ⟨i, l0.succ⟩ ∉ I_star := fun h =>
          (Finset.mem_insert.mp h).elim (fun heq => hi0 (congrArg Sigma.fst (cA.injective heq)))
            (fun h' => hcA_notI' i l0.succ (Finset.mem_of_mem_erase h'))
        have hx_degB : (deleteVertsEdges G I_star).degree x = D := by
          have heq : (deleteVertsEdges G I_star).neighborFinset x = G.neighborFinset x := by
            ext w; rw [mem_neighborFinset, mem_neighborFinset]; simp only [deleteVertsEdges]
            refine ⟨fun h => h.1, fun h => ⟨h, hx_notIs, fun hw => ?_⟩⟩
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact hv0_noAdj x hx h.symm
            · exact hI'_indep x hx w (Finset.mem_of_mem_erase hw') h
          rw [← (deleteVertsEdges G I_star).card_neighborFinset_eq_degree, heq, G.card_neighborFinset_eq_degree]
          exact hI'_deg x hx
        have hadj1 : (deleteVertsEdges G I_star).Adj x (cA ⟨i, 0⟩) := ⟨hxi, hx_notIs, hci_notIs⟩
        have hadj2 : (deleteVertsEdges G I_star).Adj (cA ⟨i, 0⟩) (cA ⟨i, l0.succ⟩) :=
          ⟨(cA.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l0)).1,
            hci_notIs, hcl_notIs⟩
        obtain ⟨j1, l1, h1⟩ := hsf_exact _ cB hIs_eq _ _ hadj1
        obtain ⟨j2, l2, h2⟩ := hsf_exact _ cB hIs_eq _ _ hadj2
        have hx_center : x = cB ⟨j1, 0⟩ := by
          rcases h1 with ⟨hx1, _⟩ | ⟨_, hleaf⟩
          · exact hx1
          · exfalso
            have hsub : (deleteVertsEdges G I_star).neighborFinset x ⊆ {cB ⟨j1, 0⟩} := fun w hw => by
              rw [Finset.mem_singleton]
              obtain ⟨j3, l3, h3⟩ := hsf_exact _ cB hIs_eq x w ((mem_neighborFinset ..).mp hw)
              rcases h3 with ⟨hx3, _⟩ | ⟨hw3, hx3⟩
              · exfalso
                have heq := cB.injective (hleaf.symm.trans hx3)
                have hjEq : j1 = j3 := congrArg Sigma.fst heq
                subst hjEq
                exact Fin.succ_ne_zero l1 (eq_of_heq (Sigma.ext_iff.mp heq).2)
              · have heq := cB.injective (hleaf.symm.trans hx3)
                have hjEq : j1 = j3 := congrArg Sigma.fst heq
                rw [hw3, hjEq]
            have hle := Finset.card_le_card hsub
            rw [(deleteVertsEdges G I_star).card_neighborFinset_eq_degree, Finset.card_singleton] at hle
            omega
        have hci_leaf : cA ⟨i, 0⟩ = cB ⟨j1, l1.succ⟩ := by
          rcases h1 with ⟨_, hc1⟩ | ⟨_, hx1⟩
          · exact hc1
          · exfalso
            have heq := cB.injective (hx_center.symm.trans hx1)
            exact Fin.succ_ne_zero l1 (eq_of_heq (Sigma.ext_iff.mp heq).2).symm
        rcases h2 with ⟨hci2, _⟩ | ⟨hcl2, hci2⟩
        · have heq := cB.injective (hci_leaf.symm.trans hci2)
          have hjEq : j1 = j2 := congrArg Sigma.fst heq
          subst hjEq
          exact Fin.succ_ne_zero l1 (eq_of_heq (Sigma.ext_iff.mp heq).2)
        · have heq := cB.injective (hci_leaf.symm.trans hci2)
          have hjEq : j1 = j2 := congrArg Sigma.fst heq
          have hxl : x = cA ⟨i, l0.succ⟩ := hx_center.trans (by rw [hjEq, ← hcl2])
          exact hcA_notI' i l0.succ (hxl ▸ hx)
    have hbip : ∃ f : Fin N → Bool, ∀ u w, G.Adj u w → f u ≠ f w := by
      refine ⟨fun v => decide (v ∈ P), fun u w huw => ?_⟩
      by_cases huI : u ∈ I'
      · have hw_notI : w ∉ I' := fun hwI => hI'_indep u huI w hwI huw
        have hw_notC : w ∉ centersA := fun hwC => by
          rcases Finset.mem_image.mp hwC with ⟨i, _, rfl⟩
          exact hno_center_adj u huI i huw
        have huP : u ∈ P := Finset.mem_union_left _ huI
        have hwP : w ∉ P := fun h => (Finset.mem_union.mp h).elim hw_notI hw_notC
        simp [huP, hwP]
      · by_cases hwI : w ∈ I'
        · have hu_notC : u ∉ centersA := fun huC => by
            rcases Finset.mem_image.mp huC with ⟨i, _, rfl⟩
            exact hno_center_adj w hwI i huw.symm
          have huP : u ∉ P := fun h => (Finset.mem_union.mp h).elim huI hu_notC
          have hwP : w ∈ P := Finset.mem_union_left _ hwI
          simp [huP, hwP]
        · have hadjA : (deleteVertsEdges G I').Adj u w := ⟨huw, huI, hwI⟩
          obtain ⟨i, l, h1 | h2⟩ := hsf_exact _ cA hA_eq u w hadjA
          · have huP : u ∈ P := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h1.1.symm⟩)
            have hw_notC : w ∉ centersA := fun hwC => by
              rcases Finset.mem_image.mp hwC with ⟨j, _, hj⟩
              have heq := cA.injective (h1.2.symm.trans hj.symm)
              have hij : i = j := congrArg Sigma.fst heq
              subst hij
              exact Fin.succ_ne_zero l (eq_of_heq (Sigma.ext_iff.mp heq).2)
            have hwP : w ∉ P := fun h => (Finset.mem_union.mp h).elim hwI hw_notC
            simp [huP, hwP]
          · have hwP : w ∈ P := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h2.1.symm⟩)
            have hu_notC : u ∉ centersA := fun huC => by
              rcases Finset.mem_image.mp huC with ⟨j, _, hj⟩
              have heq := cA.injective (h2.2.symm.trans hj.symm)
              have hij : i = j := congrArg Sigma.fst heq
              subst hij
              exact Fin.succ_ne_zero l (eq_of_heq (Sigma.ext_iff.mp heq).2)
            have huP : u ∉ P := fun h => (Finset.mem_union.mp h).elim huI hu_notC
            simp [huP, hwP]
    have h0 := tauAB_eq_zero_of_bipartite hD hdeg hbip
    omega
theorem vertex_isolation_bound_with_U {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (_hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (_hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X U₂ : Finset (Fin N)}
    (htau_lt : U₂.card + (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U₂).edgeSet.ncard <
      b.length - ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card))
    (hU_fit : (b.length - ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) - 1 -
      (U₂.card + (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U₂).edgeSet.ncard) ≤ K_star.card) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let t' := b.length - (W₂ + X.card)
    let tau_H := U₂.card + (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U₂).edgeSet.ncard
    let a' := a.drop W₁
    excessSum a' + 2 * a'.length + t' ≤ K_star.card + 1 + tau_H := by
  intro W₁ W₂ t' tau_H a'
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set H₂ := deleteVertsEdges H U₂
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hU_fit
  let K_rem := K_star \ U
  have hKrem_card : K_rem.card + U.card = K_star.card := Finset.card_sdiff_add_card_eq_card hUsub
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => G.Adj x y ∧ ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_rem ∧ y ∈ K_rem))
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨K, hK, hx, hy⟩ => Or.inl ⟨K, hK, hy, hx⟩) (fun ⟨hx, hy⟩ => Or.inr ⟨hy, hx⟩)⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  have hRle : R ≤ G := fun _ _ h => h.1
  rcases hArr R hRle with hred | hblue
  · obtain ⟨c⟩ := hred
    have h := (red_Kstar_HR_edge_bounds (R := R) (H_R := (⊥ : SimpleGraph (Fin N))) (Ks₁ := Ks₁) (K_star := K_rem)
      (fun x y hxy => by rcases hxy.2 with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inl h2)) ha c).2
      (fun v => by simp)
    have hb0 : bdryEdgeCount (⊥ : SimpleGraph (Fin N)) K_rem = 0 := by unfold bdryEdgeCount; simp
    have he0 : (⊥ : SimpleGraph (Fin N)).edgeSet.ncard = 0 := by simp
    rw [hb0, he0] at h
    dsimp only [a', W₁, t', W₂, tau_H, Ks₂, H₂, H] at h htau_lt hUcard hKrem_card ⊢
    omega
  · exfalso; obtain ⟨c⟩ := hblue
    have hB_cov : ∀ x y, (G \ R).Adj x y →
        (∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K) ∨ x ∈ X ∨ y ∈ X ∨ x ∈ U₂ ∪ U ∨ y ∈ U₂ ∪ U ∨ H₂.Adj x y := by
      intro x y ⟨hG, hnotR⟩
      by_cases hexK : ∃ K ∈ Ks, x ∈ K ∧ y ∈ K
      · obtain ⟨K, hKm, hxK, hyK⟩ := hexK
        by_cases hEq : K = K_star
        · subst hEq
          by_cases hxU : x ∈ U
          · exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_union_right _ hxU))))
          · by_cases hyU : y ∈ U
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_union_right _ hyU)))))
            · exact absurd ⟨hG, Or.inr ⟨Finset.mem_sdiff.mpr ⟨hxK, hxU⟩, Finset.mem_sdiff.mpr ⟨hyK, hyU⟩⟩⟩ hnotR
        · by_cases h1 : K ∈ Ks₁
          · exact absurd ⟨hG, Or.inl ⟨K, h1, hxK, hyK⟩⟩ hnotR
          · exact Or.inl ⟨K, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hEq, List.mem_toFinset.mpr hKm⟩, h1⟩, hxK, hyK⟩
      · have hGrem : (delIntEdgesList G Ks).Adj x y := by
          by_contra hn
          exact hexK (adj_sdiff_delIntEdgesList (G := G) (Ks := Ks) ⟨hG, hn⟩).2
        by_cases hxX : x ∈ X; · exact Or.inr (Or.inl hxX)
        by_cases hyX : y ∈ X; · exact Or.inr (Or.inr (Or.inl hyX))
        by_cases hxU : x ∈ U₂; · exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_union_left _ hxU))))
        by_cases hyU : y ∈ U₂; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_union_left _ hyU)))))
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨hGrem, hxX, hyX⟩, hxU, hyU⟩))))
    have hle := blue_starForest_le_starCover (Ks₂ := Ks₂) (X := X) (U₂ := U₂ ∪ U) (H₂ := H₂) hb hB_cov c
    have hun := Finset.card_union_le U₂ U
    dsimp only [Ks₂, H₂, H] at hle htau_lt hUcard hun
    omega
lemma blue_countGe2_le_starCover {N : ℕ} {B H₂ : SimpleGraph (Fin N)}
    (hH₂_deg : ∀ v : Fin N, H₂.degree v ≤ 1)
    {Ks₂ : Finset (Finset (Fin N))} {X U₂ : Finset (Fin N)} {b : List ℕ}
    (hB_cov : ∀ x y, B.Adj x y →
      (∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K) ∨ x ∈ X ∨ y ∈ X ∨ x ∈ U₂ ∨ y ∈ U₂ ∨ H₂.Adj x y)
    (c : (starForestL b).Copy B) :
    countGe b 2 ≤ (∑ K ∈ Ks₂, K.card / 2) + X.card + U₂.card := by
  let I2 := (Finset.univ : Finset (Fin b.length)).filter (fun i => 2 ≤ b[i])
  have hI2_card : I2.card = countGe b 2 := (countGe_eq_card_fin b 2).symm
  let I_X := I2.filter (fun i => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ X)
  let I_U := (I2 \ I_X).filter (fun i => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ U₂)
  let I_K := I2 \ (I_X ∪ I_U)
  have hIX : I_X.card ≤ X.card := by
    have hex : ∀ i : {i // i ∈ I_X}, ∃ l : Fin (b[i.1] + 1), c ⟨i.1, l⟩ ∈ X := fun i => (Finset.mem_filter.mp i.2).2
    choose fl hfl using hex
    let g : {i // i ∈ I_X} → Fin N := fun i => c ⟨i.1, fl i⟩
    have hginj : Function.Injective g := fun i₁ i₂ h => Subtype.ext (congrArg Sigma.fst (c.injective h))
    calc I_X.card = Fintype.card {i // i ∈ I_X} := (Fintype.card_coe _).symm
      _ = (Finset.univ.image g).card := by rw [Finset.card_image_of_injective _ hginj, Finset.card_univ]
      _ ≤ X.card := Finset.card_le_card (fun u hu => by rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact hfl i)
  have hIU : I_U.card ≤ U₂.card := by
    have hex : ∀ i : {i // i ∈ I_U}, ∃ l : Fin (b[i.1] + 1), c ⟨i.1, l⟩ ∈ U₂ := fun i => (Finset.mem_filter.mp i.2).2
    choose fl hfl using hex
    let g : {i // i ∈ I_U} → Fin N := fun i => c ⟨i.1, fl i⟩
    have hginj : Function.Injective g := fun i₁ i₂ h => Subtype.ext (congrArg Sigma.fst (c.injective h))
    calc I_U.card = Fintype.card {i // i ∈ I_U} := (Fintype.card_coe _).symm
      _ = (Finset.univ.image g).card := by rw [Finset.card_image_of_injective _ hginj, Finset.card_univ]
      _ ≤ U₂.card := Finset.card_le_card (fun u hu => by rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact hfl i)
  have hIK : I_K.card ≤ ∑ K ∈ Ks₂, K.card / 2 := by
    let RK : SimpleGraph (Fin N) :=
      { Adj := fun x y => B.Adj x y ∧ ∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K
        symm := ⟨fun _ _ ⟨h1, K, hK, hx, hy⟩ => ⟨h1.symm, K, hK, hy, hx⟩⟩
        loopless := ⟨fun x h => B.loopless.irrefl x h.1⟩ }
    have hsub : I_K ⊆ Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin b[i], RK.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩)) := by
      intro i hi
      have hi2 : i ∈ I2 := (Finset.mem_sdiff.mp hi).1
      have hbi : 2 ≤ b[i] := (Finset.mem_filter.mp hi2).2
      have hnot := (Finset.mem_sdiff.mp hi).2
      have hnotX : i ∉ I_X := fun h => hnot (Finset.mem_union_left _ h)
      have hnotU : i ∉ I_U := fun h => hnot (Finset.mem_union_right _ h)
      have hnoXU : ∀ l : Fin (b[i] + 1), c ⟨i, l⟩ ∉ X ∧ c ⟨i, l⟩ ∉ U₂ := fun l =>
        ⟨fun h => hnotX (Finset.mem_filter.mpr ⟨hi2, l, h⟩),
         fun h => hnotU (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hi2, hnotX⟩, l, h⟩)⟩
      let l0 : Fin b[i] := ⟨0, by omega⟩
      let l1 : Fin b[i] := ⟨1, by omega⟩
      have hadj0 := c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l0)
      have hadj1 := c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l1)
      rcases hB_cov _ _ hadj0 with hK | hxX | hyX | hxU | hyU | hH0
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, l0, hadj0, hK⟩
      · exact absurd hxX (hnoXU 0).1
      · exact absurd hyX (hnoXU l0.succ).1
      · exact absurd hxU (hnoXU 0).2
      · exact absurd hyU (hnoXU l0.succ).2
      · rcases hB_cov _ _ hadj1 with hK | hxX | hyX | hxU | hyU | hH1
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, l1, hadj1, hK⟩
        · exact absurd hxX (hnoXU 0).1
        · exact absurd hyX (hnoXU l1.succ).1
        · exact absurd hxU (hnoXU 0).2
        · exact absurd hyU (hnoXU l1.succ).2
        · exfalso
          have hne : c ⟨i, l0.succ⟩ ≠ c ⟨i, l1.succ⟩ := fun h => by
            have := eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2
            have := congrArg Fin.val this; simp [l0, l1] at this
          have h2le : 2 ≤ H₂.degree (c ⟨i, 0⟩) := by
            rw [← H₂.card_neighborFinset_eq_degree]
            have hs : ({c ⟨i, l0.succ⟩, c ⟨i, l1.succ⟩} : Finset (Fin N)) ⊆ H₂.neighborFinset (c ⟨i, 0⟩) := by
              intro z hz; rw [mem_neighborFinset]
              rcases Finset.mem_insert.mp hz with rfl | hz2
              · exact hH0
              · rw [Finset.mem_singleton.mp hz2]; exact hH1
            have := Finset.card_le_card hs; rw [Finset.card_pair hne] at this; exact this
          have := hH₂_deg (c ⟨i, 0⟩); omega
    have h2 := star_absorb_le_half_sum (R_K := RK) c (fun _ _ h => h.2)
    have h1 := Finset.card_le_card hsub
    have h3 : (Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin b[i], RK.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))).card ≤ ∑ K ∈ Ks₂, K.card / 2 := by
      convert h2
    exact le_trans h1 h3
  have hcov : I2 ⊆ I_X ∪ I_U ∪ I_K := fun i hi => by
    by_cases h : i ∈ I_X ∪ I_U
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi, h⟩)
  have hle := Finset.card_le_card hcov
  have hu1 := Finset.card_union_le (I_X ∪ I_U) I_K
  have hu2 := Finset.card_union_le I_X I_U
  omega
theorem vertex_isolation_bound_with_U_deg2 {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (_hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (_hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X U₂ : Finset (Fin N)}
    (hH₂_deg : ∀ v : Fin N, (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G Ks) X) U₂).degree v ≤ 1)
    (hk2_lt : U₂.card < countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2)
    (hU_fit : countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2 - 1 -
      U₂.card ≤ K_star.card) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    excessSum a' + 2 * a'.length + countGe b' 2 ≤ K_star.card + 1 + U₂.card := by
  intro W₁ W₂ a' b'
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set H₂ := deleteVertsEdges H U₂
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hU_fit
  let K_rem := K_star \ U
  have hKrem_card : K_rem.card + U.card = K_star.card := Finset.card_sdiff_add_card_eq_card hUsub
  let R : SimpleGraph (Fin N) :=
    { Adj := fun x y => G.Adj x y ∧ ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_rem ∧ y ∈ K_rem))
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨K, hK, hx, hy⟩ => Or.inl ⟨K, hK, hy, hx⟩) (fun ⟨hx, hy⟩ => Or.inr ⟨hy, hx⟩)⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  have hRle : R ≤ G := fun _ _ h => h.1
  rcases hArr R hRle with hred | hblue
  · obtain ⟨c⟩ := hred
    have h := (red_Kstar_HR_edge_bounds (R := R) (H_R := (⊥ : SimpleGraph (Fin N))) (Ks₁ := Ks₁) (K_star := K_rem)
      (fun x y hxy => by rcases hxy.2 with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inl h2)) ha c).2
      (fun v => by simp)
    have hb0 : bdryEdgeCount (⊥ : SimpleGraph (Fin N)) K_rem = 0 := by unfold bdryEdgeCount; simp
    have he0 : (⊥ : SimpleGraph (Fin N)).edgeSet.ncard = 0 := by simp
    rw [hb0, he0] at h
    dsimp only [a', b', W₁, W₂, Ks₂, H₂, H] at h hk2_lt hUcard hKrem_card ⊢
    omega
  · exfalso; obtain ⟨c⟩ := hblue
    have hB_cov : ∀ x y, (G \ R).Adj x y →
        (∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K) ∨ x ∈ X ∨ y ∈ X ∨ x ∈ U₂ ∪ U ∨ y ∈ U₂ ∪ U ∨ H₂.Adj x y := by
      intro x y ⟨hG, hnotR⟩
      by_cases hexK : ∃ K ∈ Ks, x ∈ K ∧ y ∈ K
      · obtain ⟨K, hKm, hxK, hyK⟩ := hexK
        by_cases hEq : K = K_star
        · subst hEq
          by_cases hxU : x ∈ U
          · exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_union_right _ hxU))))
          · by_cases hyU : y ∈ U
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_union_right _ hyU)))))
            · exact absurd ⟨hG, Or.inr ⟨Finset.mem_sdiff.mpr ⟨hxK, hxU⟩, Finset.mem_sdiff.mpr ⟨hyK, hyU⟩⟩⟩ hnotR
        · by_cases h1 : K ∈ Ks₁
          · exact absurd ⟨hG, Or.inl ⟨K, h1, hxK, hyK⟩⟩ hnotR
          · exact Or.inl ⟨K, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hEq, List.mem_toFinset.mpr hKm⟩, h1⟩, hxK, hyK⟩
      · have hGrem : (delIntEdgesList G Ks).Adj x y := by
          by_contra hn
          exact hexK (adj_sdiff_delIntEdgesList (G := G) (Ks := Ks) ⟨hG, hn⟩).2
        by_cases hxX : x ∈ X; · exact Or.inr (Or.inl hxX)
        by_cases hyX : y ∈ X; · exact Or.inr (Or.inr (Or.inl hyX))
        by_cases hxU : x ∈ U₂; · exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_union_left _ hxU))))
        by_cases hyU : y ∈ U₂; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_union_left _ hyU)))))
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨hGrem, hxX, hyX⟩, hxU, hyU⟩))))
    have hle := blue_countGe2_le_starCover hH₂_deg (Ks₂ := Ks₂) (X := X) (U₂ := U₂ ∪ U) (H₂ := H₂) hB_cov c
    have hun := Finset.card_union_le U₂ U
    have hcg : countGe b' 2 = countGe b 2 - (W₂ + X.card) := ns_countGe_drop_antitone hb.2.2 (W₂ + X.card) 2
    dsimp only [b', W₂, Ks₂, H₂, H] at hle hk2_lt hUcard hun hcg
    omega
end Erdos561
end Mod73
section Mod74
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
theorem single_K_trapped_bounds {N : ℕ} {K_star X : Finset (Fin N)}
    {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hgt : K_star.card / 2 + X.card < A + B - 1)
    (hno : ∀ y ∈ achievableSet [K_star] X, y < A → K_star.card / 2 + X.card - y < B → False) :
    X.card < A ∧ A ≤ K_star.card / 2 ∧ X.card < B ∧ B ≤ K_star.card / 2 := by
  set w_star := K_star.card / 2
  set r := X.card
  set Δ := w_star + r
  have hmem_low : ∀ z, z ≤ r → z ∈ achievableSet [K_star] X := fun z hz => by
    unfold achievableSet
    refine Finset.mem_biUnion.mpr ⟨0, ?_, Finset.mem_image.mpr ⟨z, Finset.mem_range.mpr (by omega), by omega⟩⟩
    exact Finset.mem_image.mpr ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩
  have hmem_hi : ∀ z, z ≤ r → w_star + z ∈ achievableSet [K_star] X := fun z hz => by
    unfold achievableSet
    refine Finset.mem_biUnion.mpr ⟨w_star, ?_, Finset.mem_image.mpr ⟨z, Finset.mem_range.mpr (by omega), rfl⟩⟩
    refine Finset.mem_image.mpr ⟨({K_star} : Finset (Finset (Fin N))),
      Finset.mem_powerset.mpr (fun K hK => by simp at hK ⊢; exact hK), by simp [w_star]⟩
  have hrA : r < A := by
    by_contra hle; push Not at hle
    exact hno (A - 1) (hmem_low (A - 1) (by omega)) (by omega) (by omega)
  have hrB : r < B := by
    by_contra hle; push Not at hle
    exact hno (w_star + (r + 1 - B)) (hmem_hi (r + 1 - B) (by omega)) (by omega) (by omega)
  have hAw : A ≤ w_star := by
    by_contra hgt'; push Not at hgt'
    exact hno w_star (by simpa using hmem_hi 0 (Nat.zero_le r)) (by omega) (by omega)
  have hBw : B ≤ w_star := by
    by_contra hgt'; push Not at hgt'
    exact hno r (hmem_low r le_rfl) (by omega) (by omega)
  exact ⟨hrA, hAw, hrB, hBw⟩
end Erdos561
end Mod74
