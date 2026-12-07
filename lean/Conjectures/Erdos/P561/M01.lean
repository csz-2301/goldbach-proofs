import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Data.Set.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/- Adapted from github.com/rleshner/erdos-561 (1abd4cd12c3782d22916dbf41f4dfaf26c8f4cbc), MIT License, Copyright (c) 2026 Robert Leshner. -/
section SizeRamseyDef
namespace SimpleGraph
noncomputable def sizeRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { m | ∃ (n : ℕ) (F : SimpleGraph (Fin n)),
    F.edgeSet.ncard = m ∧
    ∀ (R : SimpleGraph (Fin n)), R ≤ F →
      G.IsContained R ∨ H.IsContained (F \ R) }
end SimpleGraph
end SizeRamseyDef

section Mod0
namespace Erdos561
open SimpleGraph Finset
def starForest (s : ℕ) (n : Fin s → ℕ) : SimpleGraph (Σ i : Fin s, Fin (n i + 1)) :=
  fromRel (fun u v ↦
    u.1 = v.1 ∧ (u.2.val = 0 ∨ v.2.val = 0))
def ell (s t : ℕ) (n : Fin s → ℕ) (m : Fin t → ℕ) (k : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin s × Fin t)).filter
    (fun p ↦ (p.1.val + 1) + (p.2.val + 1) = k)).sup
      (fun p ↦ n p.1 + m p.2 - 1)
def targetL (s t : ℕ) (n : Fin s → ℕ) (m : Fin t → ℕ) (d : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc (d + 2) (s + t), ell s t n m k
def Arrows {V α β : Type*} (F : SimpleGraph V) (G : SimpleGraph α) (H : SimpleGraph β) : Prop :=
  ∀ R : SimpleGraph V, R ≤ F → G.IsContained R ∨ H.IsContained (F \ R)
lemma sizeRamsey_le_of_arrows {α β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph α} {H : SimpleGraph β} {N : ℕ} (F : SimpleGraph (Fin N))
    (hF : Arrows F G H) :
    sizeRamsey G H ≤ F.edgeSet.ncard := by
  unfold sizeRamsey
  exact Nat.sInf_le ⟨N, F, rfl, hF⟩
lemma le_sizeRamsey_of_forall_arrows {α β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph α} {H : SimpleGraph β} {M : ℕ}
    (hnonempty : ∃ (N : ℕ) (F : SimpleGraph (Fin N)), Arrows F G H)
    (hlb : ∀ (N : ℕ) (F : SimpleGraph (Fin N)), Arrows F G H → M ≤ F.edgeSet.ncard) :
    M ≤ sizeRamsey G H := by
  unfold sizeRamsey
  apply le_csInf
  · rcases hnonempty with ⟨N, F, hF⟩
    exact ⟨F.edgeSet.ncard, N, F, rfl, hF⟩
  · rintro m ⟨N, F, rfl, hF⟩
    exact hlb N F hF
lemma le_ell_of_add {s t : ℕ} {n : Fin s → ℕ} {m : Fin t → ℕ} {k : ℕ}
    (i : Fin s) (j : Fin t) (hij : (i.val + 1) + (j.val + 1) = k) :
    n i + m j - 1 ≤ ell s t n m k := by
  unfold ell
  exact Finset.le_sup (f := fun p : Fin s × Fin t ↦ n p.1 + m p.2 - 1)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩)
lemma ell_filter_nonempty {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (k : ℕ)
    (hk1 : 2 ≤ k) (hk2 : k ≤ s + t) :
    ((Finset.univ : Finset (Fin s × Fin t)).filter
      (fun p ↦ (p.1.val + 1) + (p.2.val + 1) = k)).Nonempty := by
  by_cases h : k - 1 ≤ t
  · refine ⟨(⟨0, by omega⟩, ⟨k - 2, by omega⟩), ?_⟩
    simp [Finset.mem_filter]
    omega
  · refine ⟨(⟨k - t - 1, by omega⟩, ⟨t - 1, by omega⟩), ?_⟩
    simp [Finset.mem_filter]
    omega
lemma ell_achieved {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) {n : Fin s → ℕ} {m : Fin t → ℕ} {k : ℕ}
    (hk1 : 2 ≤ k) (hk2 : k ≤ s + t) :
    ∃ (i : Fin s) (j : Fin t), (i.val + 1) + (j.val + 1) = k ∧
      ell s t n m k = n i + m j - 1 := by
  have hne := ell_filter_nonempty hs ht k hk1 hk2
  obtain ⟨⟨i, j⟩, hmem, hmax⟩ := Finset.exists_mem_eq_sup _ hne (fun p : Fin s × Fin t ↦ n p.1 + m p.2 - 1)
  refine ⟨i, j, (Finset.mem_filter.mp hmem).2, ?_⟩
  simpa [ell] using hmax
lemma ell_ge_of_le_add {s t : ℕ} {n : Fin s → ℕ} {m : Fin t → ℕ}
    (hn : Antitone n) (hm : Antitone m)
    {k : ℕ} (hk : 2 ≤ k) (i : Fin s) (j : Fin t) (hle : k ≤ (i.val + 1) + (j.val + 1)) :
    n i + m j - 1 ≤ ell s t n m k := by
  have hi_lt := i.isLt
  have hj_lt := j.isLt
  by_cases h : k ≤ j.val + 2
  · let i' : Fin s := ⟨0, by omega⟩
    let j' : Fin t := ⟨k - 2, by omega⟩
    have hi' : i' ≤ i := by show i'.val ≤ i.val; simp [i']
    have hj' : j' ≤ j := by show j'.val ≤ j.val; simp [j']; omega
    have h1 : n i ≤ n i' := hn hi'
    have h2 : m j ≤ m j' := hm hj'
    have hsum : (i'.val + 1) + (j'.val + 1) = k := by simp [i', j']; omega
    have hle' := le_ell_of_add (n := n) (m := m) i' j' hsum
    omega
  · let i' : Fin s := ⟨k - (j.val + 2), by omega⟩
    have hi' : i' ≤ i := by show i'.val ≤ i.val; simp [i']; omega
    have h1 : n i ≤ n i' := hn hi'
    have hsum : (i'.val + 1) + (j.val + 1) = k := by simp [i']; omega
    have hle' := le_ell_of_add (n := n) (m := m) i' j hsum
    omega
lemma ell_antitone {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) {n : Fin s → ℕ} {m : Fin t → ℕ}
    (hn : Antitone n) (hm : Antitone m)
    {k₁ k₂ : ℕ} (hk₁ : 2 ≤ k₁) (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ s + t) :
    ell s t n m k₂ ≤ ell s t n m k₁ := by
  obtain ⟨i, j, hij, heq⟩ := ell_achieved hs ht (n := n) (m := m) (by omega) hk₂
  rw [heq]
  exact ell_ge_of_le_add hn hm hk₁ i j (by omega)
end Erdos561
end Mod0
section Mod1
namespace Erdos561
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
def crossEdges (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) : Finset (V × V) :=
  (X ×ˢ Y).filter (fun p => G.Adj p.1 p.2)
omit [Fintype V] [DecidableEq V] in
lemma crossEdges_symm (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) :
    (crossEdges G X Y).card = (crossEdges G Y X).card := by
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro ⟨x, y⟩ hp
    simp only [crossEdges, mem_filter, mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2 h.1
  · intro ⟨y, x⟩ hp
    simp only [crossEdges, mem_filter, mem_product] at hp
    refine ⟨(x, y), ?_, rfl⟩
    simp only [crossEdges, mem_filter, mem_product]
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
omit [Fintype V] [DecidableEq V] in
lemma card_crossEdges_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) :
    (crossEdges G X Y).card = ∑ x ∈ X, (Y.filter (fun y => G.Adj x y)).card := by
  unfold crossEdges
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
omit [DecidableEq V] in
lemma sum_degree_eq_crossEdges_univ (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    ∑ x ∈ X, G.degree x = (crossEdges G X Finset.univ).card := by
  rw [card_crossEdges_eq_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [← G.card_neighborFinset_eq_degree x]
  congr 1
  ext y
  simp [mem_neighborFinset]
omit [Fintype V] in
lemma crossEdges_union_right (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y₁ Y₂ : Finset V) (hdisj : Disjoint Y₁ Y₂) :
    (crossEdges G X (Y₁ ∪ Y₂)).card = (crossEdges G X Y₁).card + (crossEdges G X Y₂).card := by
  rw [card_crossEdges_eq_sum, card_crossEdges_eq_sum, card_crossEdges_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter hdisj
lemma sum_degree_partition (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) (hST : Disjoint S T) :
    ∑ v ∈ S, G.degree v =
      (crossEdges G S S).card + (crossEdges G S T).card +
        (crossEdges G S (Finset.univ \ (S ∪ T))).card := by
  have h1 : (Finset.univ : Finset V) = (S ∪ T) ∪ (Finset.univ \ (S ∪ T)) := by
    ext v; simp
  have hdisj1 : Disjoint (S ∪ T) (Finset.univ \ (S ∪ T)) := disjoint_sdiff
  rw [sum_degree_eq_crossEdges_univ]
  conv_lhs => rw [h1]
  rw [crossEdges_union_right G S _ _ hdisj1, crossEdges_union_right G S S T hST]
def lovaszA (G : SimpleGraph V) [DecidableRel G.Adj] (α β : ℕ) (S T : Finset V) : ℤ :=
  (α : ℤ) * S.card + ∑ v ∈ T, (min (G.degree v) β : ℤ) - (crossEdges G S T).card
theorem lovaszA_ineq (G : SimpleGraph V) [DecidableRel G.Adj] (α β : ℕ)
    (hdeg : ∀ v : V, G.degree v ≤ α + β)
    (S T : Finset V) (hST : Disjoint S T) :
    (α : ℤ) * (crossEdges G S (Finset.univ \ (S ∪ T))).card +
      (β : ℤ) * (crossEdges G T (Finset.univ \ (S ∪ T))).card ≤
      ((α + β : ℕ) : ℤ) * lovaszA G α β S T := by
  set Y := Finset.univ \ (S ∪ T)
  have hS_deg : ∑ v ∈ S, (G.degree v : ℤ) ≤ ((α + β : ℕ) : ℤ) * S.card := by
    calc ∑ v ∈ S, (G.degree v : ℤ)
        ≤ ∑ _v ∈ S, ((α + β : ℕ) : ℤ) := by
          apply Finset.sum_le_sum
          intro v _; exact_mod_cast hdeg v
      _ = ((α + β : ℕ) : ℤ) * S.card := by simp [mul_comm]
  have hT_min : (β : ℤ) * ∑ v ∈ T, (G.degree v : ℤ) ≤
      ((α + β : ℕ) : ℤ) * ∑ v ∈ T, (min (G.degree v) β : ℤ) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v _
    have hv := hdeg v
    by_cases hle : G.degree v ≤ β
    · rw [min_eq_left (by exact_mod_cast hle : (G.degree v : ℤ) ≤ (β : ℤ))]
      have : (β : ℤ) ≤ ((α + β : ℕ) : ℤ) := by omega
      nlinarith
    · rw [min_eq_right (by exact_mod_cast le_of_not_ge hle : (β : ℤ) ≤ (G.degree v : ℤ))]
      have : (G.degree v : ℤ) ≤ ((α + β : ℕ) : ℤ) := by exact_mod_cast hv
      nlinarith
  have hS_part : ∑ v ∈ S, (G.degree v : ℤ) =
      (crossEdges G S S).card + (crossEdges G S T).card + (crossEdges G S Y).card := by
    exact_mod_cast sum_degree_partition G S T hST
  have hT_part : ∑ v ∈ T, (G.degree v : ℤ) =
      (crossEdges G T T).card + (crossEdges G T S).card + (crossEdges G T Y).card := by
    have hEq : Finset.univ \ (T ∪ S) = Y := by
      simp [Y, Finset.union_comm]
    have h := sum_degree_partition G T S hST.symm
    rw [hEq] at h
    exact_mod_cast h
  have hST_symm : ((crossEdges G T S).card : ℤ) = ((crossEdges G S T).card : ℤ) := by
    exact_mod_cast crossEdges_symm G T S
  unfold lovaszA
  have hα0 : (0 : ℤ) ≤ α := Nat.cast_nonneg α
  have hβ0 : (0 : ℤ) ≤ β := Nat.cast_nonneg β
  have hSS0 : (0 : ℤ) ≤ (crossEdges G S S).card := Nat.cast_nonneg _
  have hTT0 : (0 : ℤ) ≤ (crossEdges G T T).card := Nat.cast_nonneg _
  have hcast : ((α + β : ℕ) : ℤ) = (α : ℤ) + (β : ℤ) := by push_cast; ring
  nlinarith
theorem component_card_ge_of_boundary_lt (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : ℕ) (C : Finset V) (hCne : C.Nonempty)
    (hdegC : ∀ v ∈ C, G.degree v = D)
    (hb : (crossEdges G C (Finset.univ \ C)).card < D) :
    D + 1 ≤ C.card := by
  by_contra hlt
  push Not at hlt
  have hCpos : 1 ≤ C.card := Finset.Nonempty.card_pos hCne
  have hCle : C.card ≤ D := by omega
  have hCle1 : C.card ≤ D + 1 := by omega
  have hsum : ∑ v ∈ C, G.degree v =
      (crossEdges G C C).card + (crossEdges G C (Finset.univ \ C)).card := by
    have h1 : (Finset.univ : Finset V) = C ∪ (Finset.univ \ C) := by ext v; simp
    rw [sum_degree_eq_crossEdges_univ]
    conv_lhs => rw [h1]
    rw [crossEdges_union_right G C _ _ disjoint_sdiff]
  have hint : (crossEdges G C C).card ≤ C.card * (C.card - 1) := by
    rw [card_crossEdges_eq_sum]
    calc ∑ x ∈ C, (C.filter (fun y => G.Adj x y)).card
        ≤ ∑ x ∈ C, (C.erase x).card := by
          apply Finset.sum_le_sum
          intro x _
          apply Finset.card_le_card
          intro y hy
          rw [mem_filter] at hy
          rw [mem_erase]
          exact ⟨fun h => G.loopless.irrefl x (h ▸ hy.2), hy.1⟩
      _ = ∑ _x ∈ C, (C.card - 1) := by
          apply Finset.sum_congr rfl
          intro x hx
          exact Finset.card_erase_of_mem hx
      _ = C.card * (C.card - 1) := by simp
  have hdeg_sum : ∑ v ∈ C, G.degree v = C.card * D := by
    calc ∑ v ∈ C, G.degree v = ∑ _v ∈ C, D := Finset.sum_congr rfl hdegC
      _ = C.card * D := by simp
  have hquad : D ≤ C.card * (D + 1 - C.card) := by
    have h1 : (C.card - 1) * (D - C.card) ≥ 0 := Nat.zero_le _
    zify [hCpos, hCle, hCle1] at h1 ⊢
    nlinarith
  have hbound : C.card * (D + 1 - C.card) ≤ (crossEdges G C (Finset.univ \ C)).card := by
    zify [hCpos, hCle, hCle1] at hsum hint hdeg_sum ⊢
    nlinarith
  omega
end Erdos561
end Mod1
section Mod2
namespace Erdos561
open SimpleGraph Finset
lemma exists_inj_mem_of_card_ge {α : Type*} [DecidableEq α] :
    ∀ {s : ℕ} (A : Fin s → Finset α),
      (∀ i : Fin s, i.val + 1 ≤ (A i).card) →
      ∃ f : Fin s → α, Function.Injective f ∧ ∀ i, f i ∈ A i
  | 0, _, _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | s + 1, A, hA => by
    obtain ⟨f', hf'inj, hf'mem⟩ :=
      exists_inj_mem_of_card_ge (fun i : Fin s => A i.castSucc) (fun i => hA i.castSucc)
    let used : Finset α := Finset.univ.image f'
    have hused : used.card ≤ s := by
      calc used.card ≤ (Finset.univ : Finset (Fin s)).card := Finset.card_image_le
        _ = s := by simp
    have hlast : s + 1 ≤ (A (Fin.last s)).card := hA (Fin.last s)
    have hdiff : (A (Fin.last s) \ used).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub : A (Fin.last s) ⊆ used := Finset.sdiff_eq_empty_iff_subset.mp hempty
      have hcard := Finset.card_le_card hsub
      omega
    obtain ⟨x, hx⟩ := hdiff
    rw [Finset.mem_sdiff] at hx
    refine ⟨Fin.snoc f' x, ?_, ?_⟩
    · intro i j hij
      revert hij
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · refine Fin.lastCases (fun _ => rfl) (fun j' h => ?_) j
        simp [Fin.snoc] at h
        exfalso
        exact hx.2 (Finset.mem_image.mpr ⟨j', Finset.mem_univ _, h.symm⟩)
      · refine Fin.lastCases (fun h => ?_) (fun j' h => ?_) j
        · simp [Fin.snoc] at h
          exfalso
          exact hx.2 (Finset.mem_image.mpr ⟨i', Finset.mem_univ _, h⟩)
        · simp [Fin.snoc] at h
          exact congrArg Fin.castSucc (hf'inj h)
    · intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simpa [Fin.snoc] using hx.1
      · simpa [Fin.snoc] using hf'mem i'
lemma starForest_adj {s : ℕ} {n : Fin s → ℕ}
    {u v : Σ i : Fin s, Fin (n i + 1)} :
    (starForest s n).Adj u v ↔
      u ≠ v ∧ u.1 = v.1 ∧ (u.2.val = 0 ∨ v.2.val = 0) := by
  unfold starForest
  simp only [fromRel_adj, ne_eq]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, h.1, h.2⟩
    · exact ⟨hne, h.1.symm, h.2.symm⟩
  · rintro ⟨hne, h1, h2⟩
    exact ⟨hne, Or.inl ⟨h1, h2⟩⟩
lemma starForest_adj_center_leaf {s : ℕ} {n : Fin s → ℕ}
    (i : Fin s) (l : Fin (n i)) :
    (starForest s n).Adj ⟨i, 0⟩ ⟨i, l.succ⟩ := by
  rw [starForest_adj]
  refine ⟨?_, rfl, Or.inl rfl⟩
  intro h
  have h2 := congrArg (fun x : Σ i : Fin s, Fin (n i + 1) => x.2.val) h
  simp at h2
def starForestEdgeFun (K : ℕ) (L : Fin K → ℕ)
    (p : Σ idx : Fin K, Fin (L idx)) : (starForest K L).edgeSet :=
  ⟨s(⟨p.1, (0 : Fin (L p.1 + 1))⟩, ⟨p.1, p.2.succ⟩), starForest_adj_center_leaf p.1 p.2⟩
private lemma starForestEdgeFun_bijective (K : ℕ) (L : Fin K → ℕ) :
    Function.Bijective (starForestEdgeFun K L) := by
  constructor
  · intro p q h
    have hq : s((⟨p.1, (0 : Fin (L p.1 + 1))⟩ : Σ idx : Fin K, Fin (L idx + 1)),
        ⟨p.1, p.2.succ⟩) =
        s(⟨q.1, (0 : Fin (L q.1 + 1))⟩, ⟨q.1, q.2.succ⟩) := congrArg Subtype.val h
    rw [Sym2.eq_iff] at hq
    rcases hq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · have hf : p.1 = q.1 := congrArg (fun x : Σ idx : Fin K, Fin (L idx + 1) => x.1) h1
      rcases p with ⟨pi, pl⟩
      rcases q with ⟨qi, ql⟩
      simp only at hf
      subst hf
      have h2' : pl.succ = ql.succ := eq_of_heq (Sigma.ext_iff.mp h2).2
      exact congrArg (Sigma.mk pi) (Fin.succ_injective _ h2')
    · have h0 := congrArg (fun x : Σ idx : Fin K, Fin (L idx + 1) => x.2.val) h1
      simp at h0
  · rintro ⟨ed, hed⟩
    induction ed using Sym2.ind with
    | _ u v =>
      rw [mem_edgeSet, starForest_adj] at hed
      rcases hed with ⟨hne, h1, h0 | h0⟩
      · rcases u with ⟨i, ui⟩
        rcases v with ⟨j, vj⟩
        simp only at h1 h0
        subst h1
        have hv0 : vj.val ≠ 0 := fun hv => hne (congrArg (Sigma.mk i) (Fin.ext (by omega)))
        refine ⟨⟨i, ⟨vj.val - 1, by omega⟩⟩, Subtype.ext ?_⟩
        dsimp only [starForestEdgeFun]
        have hui : (0 : Fin (L i + 1)) = ui := Fin.ext h0.symm
        have hvj : (⟨vj.val - 1, by omega⟩ : Fin (L i)).succ = vj := Fin.ext (by simp; omega)
        rw [hui, hvj]
      · rcases u with ⟨i, ui⟩
        rcases v with ⟨j, vj⟩
        simp only at h1 h0
        subst h1
        have hu0 : ui.val ≠ 0 := fun hu => hne (congrArg (Sigma.mk i) (Fin.ext (by omega)))
        refine ⟨⟨i, ⟨ui.val - 1, by omega⟩⟩, Subtype.ext ?_⟩
        dsimp only [starForestEdgeFun]
        have hvj : (0 : Fin (L i + 1)) = vj := Fin.ext h0.symm
        have hui : (⟨ui.val - 1, by omega⟩ : Fin (L i)).succ = ui := Fin.ext (by simp; omega)
        rw [hvj, hui, Sym2.eq_swap]
lemma starForest_edgeSet_ncard (K : ℕ) (L : Fin K → ℕ) :
    (starForest K L).edgeSet.ncard = ∑ idx : Fin K, L idx := by
  let e : (Σ idx : Fin K, Fin (L idx)) ≃ (starForest K L).edgeSet :=
    Equiv.ofBijective (starForestEdgeFun K L) (starForestEdgeFun_bijective K L)
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp
lemma starForest_isContained_of_inj {s K : ℕ} {n : Fin s → ℕ} {L : Fin K → ℕ}
    {C : SimpleGraph (Σ idx : Fin K, Fin (L idx + 1))} [DecidableRel C.Adj]
    (f : Fin s → Fin K) (hfinj : Function.Injective f)
    (hcard : ∀ i : Fin s,
      n i ≤ (Finset.univ.filter (fun l : Fin (L (f i)) => C.Adj ⟨f i, 0⟩ ⟨f i, l.succ⟩)).card) :
    (starForest s n).IsContained C := by
  classical
  have hg : ∀ i : Fin s, ∃ g : Fin (n i) ↪ Fin (L (f i)),
      ∀ l : Fin (n i), C.Adj ⟨f i, 0⟩ ⟨f i, (g l).succ⟩ := by
    intro i
    set S := Finset.univ.filter (fun l : Fin (L (f i)) => C.Adj ⟨f i, 0⟩ ⟨f i, l.succ⟩)
    let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (by simp)).symm
    refine ⟨⟨fun l => (eS ⟨l.val, lt_of_lt_of_le l.isLt (hcard i)⟩).1, ?_⟩, ?_⟩
    · intro l₁ l₂ h
      have h1 : eS ⟨l₁.val, lt_of_lt_of_le l₁.isLt (hcard i)⟩ =
          eS ⟨l₂.val, lt_of_lt_of_le l₂.isLt (hcard i)⟩ := Subtype.ext h
      have h2 := eS.injective h1
      exact Fin.ext (by simpa using congrArg Fin.val h2)
    · intro l
      have hmem := (eS ⟨l.val, lt_of_lt_of_le l.isLt (hcard i)⟩).2
      exact (Finset.mem_filter.mp hmem).2
  choose g hg_adj using hg
  let φ : (Σ i : Fin s, Fin (n i + 1)) → (Σ idx : Fin K, Fin (L idx + 1)) := fun u =>
    if h0 : u.2.val = 0 then ⟨f u.1, 0⟩
    else ⟨f u.1, (g u.1 ⟨u.2.val - 1, by omega⟩).succ⟩
  have hφ_inj : Function.Injective φ := by
    intro u v huv
    rcases u with ⟨i, ui⟩
    rcases v with ⟨j, vj⟩
    have hfij : f i = f j := by
      have := congrArg Sigma.fst huv
      dsimp only [φ] at this
      split_ifs at this <;> exact this
    have hij : i = j := hfinj hfij
    subst hij
    apply congrArg (Sigma.mk i)
    dsimp only [φ] at huv
    by_cases hui : ui.val = 0 <;> by_cases hvj : vj.val = 0
    · exact Fin.ext (by omega)
    · simp only [hui, hvj, ↓reduceDIte] at huv
      have h2 := congrArg (fun x : Σ idx : Fin K, Fin (L idx + 1) => x.2.val) huv
      simp at h2
    · simp only [hui, hvj, ↓reduceDIte] at huv
      have h2 := congrArg (fun x : Σ idx : Fin K, Fin (L idx + 1) => x.2.val) huv
      simp at h2
    · simp only [hui, hvj, ↓reduceDIte] at huv
      have h2 : (g i ⟨ui.val - 1, by omega⟩).succ = (g i ⟨vj.val - 1, by omega⟩).succ :=
        eq_of_heq (Sigma.ext_iff.mp huv).2
      have h3 := (g i).injective (Fin.succ_injective _ h2)
      have h4 := congrArg Fin.val h3
      simp at h4
      exact Fin.ext (by omega)
  have hφ_hom : ∀ {u v}, (starForest s n).Adj u v → C.Adj (φ u) (φ v) := by
    intro u v hadj
    rw [starForest_adj] at hadj
    rcases hadj with ⟨hne, h1, h0 | h0⟩
    · rcases u with ⟨i, ui⟩
      rcases v with ⟨j, vj⟩
      simp only at h1 h0
      subst h1
      have hv0 : vj.val ≠ 0 := fun hv => hne (congrArg (Sigma.mk i) (Fin.ext (by omega)))
      dsimp only [φ]
      simp only [h0, hv0, ↓reduceDIte]
      exact hg_adj i ⟨vj.val - 1, by omega⟩
    · rcases u with ⟨i, ui⟩
      rcases v with ⟨j, vj⟩
      simp only at h1 h0
      subst h1
      have hu0 : ui.val ≠ 0 := fun hu => hne (congrArg (Sigma.mk i) (Fin.ext (by omega)))
      dsimp only [φ]
      simp only [hu0, h0, ↓reduceDIte]
      exact (hg_adj i ⟨ui.val - 1, by omega⟩).symm
  exact ⟨⟨⟨φ, hφ_hom⟩, hφ_inj⟩⟩
theorem starForest_arrows_host (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (n : Fin s → ℕ) (m : Fin t → ℕ)
    (hn : Antitone n) (hm : Antitone m) :
    Arrows (starForest (s + t - 1) (fun idx => ell s t n m (idx.val + 2)))
      (starForest s n) (starForest t m) := by
  classical
  let K := s + t - 1
  let L : Fin K → ℕ := fun idx => ell s t n m (idx.val + 2)
  let H0 := starForest K L
  intro R hRF
  let redLeaves : (idx : Fin K) → Finset (Fin (L idx)) := fun idx =>
    Finset.univ.filter (fun l : Fin (L idx) => R.Adj ⟨idx, 0⟩ ⟨idx, l.succ⟩)
  let blueLeaves : (idx : Fin K) → Finset (Fin (L idx)) := fun idx =>
    Finset.univ.filter (fun l : Fin (L idx) => (H0 \ R).Adj ⟨idx, 0⟩ ⟨idx, l.succ⟩)
  have hsum : ∀ idx : Fin K, (redLeaves idx).card + (blueLeaves idx).card = L idx := by
    intro idx
    have hdisj : Disjoint (redLeaves idx) (blueLeaves idx) := by
      rw [Finset.disjoint_left]
      intro l h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact h2.2.2 h1.2
    have hunion : redLeaves idx ∪ blueLeaves idx = Finset.univ := by
      ext l
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        redLeaves, blueLeaves]
      by_cases hr : R.Adj ⟨idx, 0⟩ ⟨idx, l.succ⟩
      · exact Or.inl hr
      · exact Or.inr ⟨starForest_adj_center_leaf idx l, hr⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  let A : Fin s → Finset (Fin K) := fun i =>
    Finset.univ.filter (fun idx : Fin K => n i ≤ (redLeaves idx).card)
  let B : Fin t → Finset (Fin K) := fun j =>
    Finset.univ.filter (fun idx : Fin K => m j ≤ (blueLeaves idx).card)
  by_cases hA : ∀ i : Fin s, i.val + 1 ≤ (A i).card
  · left
    obtain ⟨f, hfinj, hfmem⟩ := exists_inj_mem_of_card_ge A hA
    exact starForest_isContained_of_inj (C := R) f hfinj (fun i => (Finset.mem_filter.mp (hfmem i)).2)
  · by_cases hB : ∀ j : Fin t, j.val + 1 ≤ (B j).card
    · right
      obtain ⟨f, hfinj, hfmem⟩ := exists_inj_mem_of_card_ge B hB
      exact starForest_isContained_of_inj (C := H0 \ R) f hfinj (fun j => (Finset.mem_filter.mp (hfmem j)).2)
    · exfalso
      push Not at hA hB
      obtain ⟨i, hi⟩ := hA
      obtain ⟨j, hj⟩ := hB
      let I : Finset (Fin K) :=
        Finset.univ.filter (fun idx : Fin K => idx.val < i.val + j.val + 1)
      have hIcard : I.card = i.val + j.val + 1 := by
        have hlt : i.val + j.val + 1 ≤ K := by omega
        let emb : Fin (i.val + j.val + 1) ↪ Fin K :=
          ⟨fun x => ⟨x.val, lt_of_lt_of_le x.isLt hlt⟩, fun x y h => by
            have := congrArg Fin.val h
            exact Fin.ext this⟩
        have hbij : I = (Finset.univ : Finset (Fin (i.val + j.val + 1))).map emb := by
          ext idx
          simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
          constructor
          · intro hidx
            exact ⟨⟨idx.val, hidx⟩, rfl⟩
          · rintro ⟨x, rfl⟩
            exact x.isLt
        rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      have hIsub : I ⊆ A i ∪ B j := by
        intro idx hidx
        rw [Finset.mem_filter] at hidx
        have hle : idx.val + 2 ≤ (i.val + 1) + (j.val + 1) := by omega
        have hell : n i + m j - 1 ≤ L idx := ell_ge_of_le_add hn hm (by omega) i j hle
        have hs' := hsum idx
        rw [Finset.mem_union]
        by_cases hr : n i ≤ (redLeaves idx).card
        · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
        · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      have hcard_le := Finset.card_le_card hIsub
      have hunion_le := Finset.card_union_le (A i) (B j)
      omega
theorem exists_host_arrows_card_eq (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (n : Fin s → ℕ) (m : Fin t → ℕ)
    (hn : Antitone n) (hm : Antitone m) :
    ∃ (N : ℕ) (H : SimpleGraph (Fin N)),
      Arrows H (starForest s n) (starForest t m) ∧ H.edgeSet.ncard = targetL s t n m 0 := by
  classical
  set K := s + t - 1
  set L : Fin K → ℕ := fun idx => ell s t n m (idx.val + 2)
  set H0 := starForest K L
  let V0 := Σ idx : Fin K, Fin (L idx + 1)
  let N := Fintype.card V0
  let e : V0 ≃ Fin N := Fintype.equivFin V0
  let H : SimpleGraph (Fin N) := H0.comap e.symm
  have hIso : H ≃g H0 :=
    { toEquiv := e.symm
      map_rel_iff' := fun {a b} => Iff.rfl }
  have hArrows : Arrows H (starForest s n) (starForest t m) := by
    intro R hRH
    let R0 : SimpleGraph V0 := R.comap e
    have hR0 : R0 ≤ H0 := by
      intro u v huv
      have h1 : H.Adj (e u) (e v) := hRH huv
      simpa [H] using h1
    rcases starForest_arrows_host s t hs ht n m hn hm R0 hR0 with h1 | h2
    · left
      obtain ⟨c⟩ := h1
      let f : R0.Copy R := ⟨⟨e, fun {u v} h => h⟩, e.injective⟩
      exact ⟨f.comp c⟩
    · right
      obtain ⟨c⟩ := h2
      let f : (H0 \ R0).Copy (H \ R) := ⟨⟨e, fun {u v} h => ⟨by simpa [H] using h.1, h.2⟩⟩, e.injective⟩
      exact ⟨f.comp c⟩
  have hEdges : H.edgeSet.ncard = targetL s t n m 0 := by
    have h1 : H.edgeSet.ncard = H0.edgeSet.ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact Nat.card_congr hIso.mapEdgeSet
    rw [h1, starForest_edgeSet_ncard]
    unfold targetL
    have hsum : ∑ idx : Fin K, ell s t n m (idx.val + 2) =
        ∑ k ∈ Finset.Icc 2 (s + t), ell s t n m k := by
      refine Finset.sum_nbij (fun idx : Fin K => idx.val + 2) ?_ ?_ ?_ ?_
      · intro idx _; rw [Finset.mem_Icc]; omega
      · intro a _ b _ h; exact Fin.ext (by dsimp at h; omega)
      · intro k hk
        rw [Finset.mem_coe, Finset.mem_Icc] at hk
        exact ⟨⟨k - 2, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), by dsimp; omega⟩
      · intro _ _; rfl
    simpa [L] using hsum
  exact ⟨N, H, hArrows, hEdges⟩
lemma exists_host_arrows (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (n : Fin s → ℕ) (m : Fin t → ℕ) (hn : Antitone n) (hm : Antitone m) :
    ∃ (N : ℕ) (F : SimpleGraph (Fin N)), Arrows F (starForest s n) (starForest t m) := by
  obtain ⟨N, H, hArr, _⟩ := exists_host_arrows_card_eq s t hs ht n m hn hm
  exact ⟨N, H, hArr⟩
theorem erdos_561_upper_bound (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (n : Fin s → ℕ) (m : Fin t → ℕ)
    (hn : Antitone n) (hm : Antitone m) :
    sizeRamsey (starForest s n) (starForest t m) ≤ targetL s t n m 0 := by
  obtain ⟨N, H, hArr, hcard⟩ := exists_host_arrows_card_eq s t hs ht n m hn hm
  exact (sizeRamsey_le_of_arrows H hArr).trans_eq hcard
end Erdos561
end Mod2
section Mod3
namespace Erdos561
open SimpleGraph Finset
def tailSeq {s : ℕ} (n : Fin s → ℕ) (a : ℕ) : Fin (s - a) → ℕ :=
  fun i => n ⟨i.val + a, by omega⟩
def SimArrows {V : Type*} (G : SimpleGraph V) (s t : ℕ)
    (n : Fin s → ℕ) (m : Fin t → ℕ) (d : ℕ) : Prop :=
  ∀ a b : ℕ, a + b = d → a < s → b < t →
    Arrows G (starForest (s - a) (tailSeq n a)) (starForest (t - b) (tailSeq m b))
lemma arrows_symm {V α β : Type*} {F : SimpleGraph V} {G : SimpleGraph α} {H : SimpleGraph β}
    (h : Arrows F G H) : Arrows F H G := by
  intro R sub
  rcases h (F \ R) sdiff_le with red | blue
  · exact Or.inr red
  · exact Or.inl (sdiff_sdiff_eq_self sub ▸ blue)
def starForest_tailSeq_zero {s : ℕ} (n : Fin s → ℕ) :
    starForest s n ≃g starForest (s - 0) (tailSeq n 0) where
  toFun := fun u => ⟨⟨u.1.val, by omega⟩, ⟨u.2.val, by simpa [tailSeq] using u.2.isLt⟩⟩
  invFun := fun u => ⟨⟨u.1.val, by omega⟩, ⟨u.2.val, by simpa [tailSeq] using u.2.isLt⟩⟩
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  map_rel_iff' := by
    intro u v
    simp only [starForest_adj, ne_eq]
    constructor
    · rintro ⟨hne, h1, h2⟩
      refine ⟨?_, Fin.ext (congrArg Fin.val h1), h2⟩
      intro h; subst h; exact hne rfl
    · rintro ⟨hne, h1, h2⟩
      refine ⟨?_, Fin.ext (congrArg Fin.val h1), h2⟩
      intro h; apply hne
      rcases u with ⟨i, ui⟩; rcases v with ⟨j, vj⟩
      have hij : i = j := Fin.ext (congrArg (fun x => x.1.val) h)
      subst hij
      exact congrArg (Sigma.mk i) (Fin.ext (congrArg (fun x => x.2.val) h))
def deleteVertexEdges {V : Type*} (G : SimpleGraph V) (v : V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ≠ v ∧ y ≠ v
  symm := ⟨fun _ _ ⟨h, hx, hy⟩ => ⟨h.symm, hy, hx⟩⟩
  loopless := ⟨fun _ ⟨h, _, _⟩ => G.loopless.irrefl _ h⟩
lemma deleteVertexEdges_le {V : Type*} (G : SimpleGraph V) (v : V) :
    deleteVertexEdges G v ≤ G := fun _ _ h => h.1
lemma edgeSet_ncard_eq_degree_add_deleteVertexEdges {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.edgeSet.ncard = G.degree v + (deleteVertexEdges G v).edgeSet.ncard := by
  classical
  have same : deleteVertexEdges G v = G.deleteIncidenceSet v := by
    ext x y
    exact deleteIncidenceSet_adj.symm
  rw [same, ← G.coe_edgeFinset, ← (G.deleteIncidenceSet v).coe_edgeFinset,
    Set.ncard_coe_finset, Set.ncard_coe_finset, card_edgeFinset_deleteIncidenceSet]
  have bounded := G.degree_le_card_edgeFinset v
  omega
lemma arrows_deleteVertexEdges_left {V α : Type*} {G : SimpleGraph V} {H : SimpleGraph α}
    {s : ℕ} (hs : 2 ≤ s) {n : Fin s → ℕ} (hn : Antitone n)
    (hG : Arrows G (starForest s n) H) (v : V) :
    Arrows (deleteVertexEdges G v) (starForest (s - 1) (tailSeq n 1)) H := by
  classical
  intro R' hR'
  let R : SimpleGraph V := R' ⊔ (G \ deleteVertexEdges G v)
  have hRle : R ≤ G := sup_le (le_trans hR' (deleteVertexEdges_le G v)) sdiff_le
  have hdiff : G \ R = deleteVertexEdges G v \ R' := by
    ext x y
    simp only [sdiff_adj, sup_adj, R, deleteVertexEdges]
    constructor
    · rintro ⟨hxy, hnot⟩
      have hx : x ≠ v := by
        intro rfl; exact hnot (Or.inr ⟨hxy, fun h => h.2.1 rfl⟩)
      have hy : y ≠ v := by
        intro rfl; exact hnot (Or.inr ⟨hxy, fun h => h.2.2 rfl⟩)
      exact ⟨⟨hxy, hx, hy⟩, fun h => hnot (Or.inl h)⟩
    · rintro ⟨⟨hxy, hx, hy⟩, hnot⟩
      refine ⟨hxy, ?_⟩
      rintro (h1 | ⟨_, h2⟩)
      · exact hnot h1
      · exact h2 ⟨hxy, hx, hy⟩
  rcases hG R hRle with h1 | hH
  · left
    obtain ⟨c⟩ := h1
    have hcomp : ∃ i₀ : Fin s, ∀ (i : Fin s) (l : Fin (n i + 1)), i ≠ i₀ → c ⟨i, l⟩ ≠ v := by
      by_cases hex : ∃ u : Σ i : Fin s, Fin (n i + 1), c u = v
      · obtain ⟨u, hu⟩ := hex
        refine ⟨u.1, fun i l hi hEq => hi ?_⟩
        have hEq' : (⟨i, l⟩ : Σ i : Fin s, Fin (n i + 1)) = u := c.injective (hEq.trans hu.symm)
        exact congrArg Sigma.fst hEq'
      · push Not at hex
        exact ⟨⟨0, by omega⟩, fun i l _ => hex ⟨i, l⟩⟩
    obtain ⟨i₀, hi₀⟩ := hcomp
    let idxMap : Fin (s - 1) → Fin s := fun j =>
      if h : j.val < i₀.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩
    have hidx_inj : Function.Injective idxMap := by
      intro j₁ j₂ h
      dsimp only [idxMap] at h
      split_ifs at h with h1 h2 h2
      · exact Fin.ext (by simpa using congrArg Fin.val h)
      · have := congrArg Fin.val h; simp at this; omega
      · have := congrArg Fin.val h; simp at this; omega
      · have := congrArg Fin.val h; simp at this; omega
    have hidx_ne : ∀ j : Fin (s - 1), idxMap j ≠ i₀ := by
      intro j h
      dsimp only [idxMap] at h
      split_ifs at h with h1
      · have := congrArg Fin.val h; simp at this; omega
      · have := congrArg Fin.val h; simp at this; omega
    have hidx_le : ∀ j : Fin (s - 1), tailSeq n 1 j ≤ n (idxMap j) := by
      intro j
      apply hn
      show (idxMap j).val ≤ j.val + 1
      dsimp only [idxMap]
      split_ifs <;> simp
    let φ : (Σ j : Fin (s - 1), Fin (tailSeq n 1 j + 1)) → V := fun u =>
      c ⟨idxMap u.1, ⟨u.2.val, by have := hidx_le u.1; omega⟩⟩
    have hφ_inj : Function.Injective φ := by
      intro u w h
      have hc := c.injective h
      rcases u with ⟨j₁, l₁⟩; rcases w with ⟨j₂, l₂⟩
      have hj : j₁ = j₂ := hidx_inj (congrArg Sigma.fst hc)
      subst hj
      have hl : l₁.val = l₂.val := congrArg (fun x => x.2.val) hc
      exact congrArg (Sigma.mk j₁) (Fin.ext hl)
    have hφ_hom : ∀ {u w}, (starForest (s - 1) (tailSeq n 1)).Adj u w → R'.Adj (φ u) (φ w) := by
      intro u w huw
      have hadj_sf : (starForest s n).Adj
          ⟨idxMap u.1, ⟨u.2.val, by have := hidx_le u.1; omega⟩⟩
          ⟨idxMap w.1, ⟨w.2.val, by have := hidx_le w.1; omega⟩⟩ := by
        rw [starForest_adj] at huw ⊢
        refine ⟨?_, ?_, huw.2.2⟩
        · intro heq
          apply huw.1
          rcases u with ⟨j₁, l₁⟩; rcases w with ⟨j₂, l₂⟩
          have hj : j₁ = j₂ := hidx_inj (congrArg Sigma.fst heq)
          subst hj
          exact congrArg (Sigma.mk j₁) (Fin.ext (congrArg (fun x => x.2.val) heq))
        · exact congrArg idxMap huw.2.1
      have hadjR : R.Adj (φ u) (φ w) := c.toHom.map_rel hadj_sf
      rcases hadjR with h1 | ⟨hG', hnotdel⟩
      · exact h1
      · exfalso
        apply hnotdel
        exact ⟨hG', hi₀ (idxMap u.1) _ (hidx_ne u.1), hi₀ (idxMap w.1) _ (hidx_ne w.1)⟩
    exact ⟨⟨⟨φ, hφ_hom⟩, hφ_inj⟩⟩
  · right
    rwa [← hdiff]
lemma arrows_deleteVertexEdges_right {V α : Type*} {G : SimpleGraph V} {H : SimpleGraph α}
    {t : ℕ} (ht : 2 ≤ t) {m : Fin t → ℕ} (hm : Antitone m)
    (hG : Arrows G H (starForest t m)) (v : V) :
    Arrows (deleteVertexEdges G v) H (starForest (t - 1) (tailSeq m 1)) :=
  arrows_symm (arrows_deleteVertexEdges_left ht hm (arrows_symm hG) v)
def starForest_tailSeq_succ {s : ℕ} (n : Fin s → ℕ) (a : ℕ) :
    starForest (s - a - 1) (tailSeq (tailSeq n a) 1) ≃g
      starForest (s - (a + 1)) (tailSeq n (a + 1)) where
  toFun := fun u => ⟨⟨u.1.val, by omega⟩, ⟨u.2.val, by
      have h := u.2.isLt
      simp only [tailSeq] at h ⊢
      have hidx : (⟨u.1.val + 1 + a, by omega⟩ : Fin s) = ⟨u.1.val + (a + 1), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rwa [← hidx]⟩⟩
  invFun := fun u => ⟨⟨u.1.val, by omega⟩, ⟨u.2.val, by
      have h := u.2.isLt
      simp only [tailSeq] at h ⊢
      have hidx : (⟨u.1.val + 1 + a, by omega⟩ : Fin s) = ⟨u.1.val + (a + 1), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rwa [hidx]⟩⟩
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  map_rel_iff' := by
    intro u v
    simp only [starForest_adj, ne_eq]
    constructor
    · rintro ⟨hne, h1, h2⟩
      refine ⟨?_, Fin.ext (congrArg Fin.val h1), h2⟩
      intro h; subst h; exact hne rfl
    · rintro ⟨hne, h1, h2⟩
      refine ⟨?_, Fin.ext (congrArg Fin.val h1), h2⟩
      intro h; apply hne
      rcases u with ⟨i, ui⟩; rcases v with ⟨j, vj⟩
      have hij : i = j := Fin.ext (congrArg (fun x => x.1.val) h)
      subst hij
      exact congrArg (Sigma.mk i) (Fin.ext (congrArg (fun x => x.2.val) h))
lemma exists_matching_of_isContained_starForest {N s : ℕ} {G : SimpleGraph (Fin N)}
    {n : Fin s → ℕ} (hn1 : ∀ r, 1 ≤ n r) (hcopy : (starForest s n).IsContained G) :
    ∃ M : SimpleGraph (Fin N), M ≤ G ∧
      (∀ [DecidableRel M.Adj] (v : Fin N), M.degree v ≤ 1) ∧
      M.edgeSet.ncard = s := by
  classical
  obtain ⟨c⟩ := hcopy
  let E : Finset (Sym2 (Fin N)) :=
    (Finset.univ : Finset (Fin s)).image (fun r => s(c ⟨r, 0⟩, c ⟨r, ⟨1, by have := hn1 r; omega⟩⟩))
  let M : SimpleGraph (Fin N) := SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin N)))
  have hE_sub : ∀ e ∈ E, e ∈ G.edgeSet := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨r, _, rfl⟩
    rw [mem_edgeSet]
    exact c.toHom.map_rel (starForest_adj_center_leaf r ⟨0, hn1 r⟩)
  have hM_adj : ∀ u v : Fin N, M.Adj u v ↔ s(u, v) ∈ E := by
    intro u v
    simp only [M, fromEdgeSet_adj, Finset.mem_coe]
    constructor
    · exact fun h => h.1
    · intro h; exact ⟨h, G.ne_of_adj (hE_sub _ h)⟩
  have hMle : M ≤ G := fun u v huv => hE_sub _ ((hM_adj u v).mp huv)
  have hE_inj : Function.Injective (fun r : Fin s => s(c ⟨r, 0⟩, c ⟨r, ⟨1, by have := hn1 r; omega⟩⟩)) := by
    intro r₁ r₂ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨ha, _⟩ | ⟨ha, _⟩
    · exact congrArg Sigma.fst (c.injective ha)
    · exact congrArg Sigma.fst (c.injective ha)
  have hM_card : M.edgeSet.ncard = s := by
    have heq : M.edgeSet = (E : Set (Sym2 (Fin N))) := by
      ext e
      induction e using Sym2.ind with
      | _ u v => rw [mem_edgeSet, Finset.mem_coe, hM_adj]
    rw [heq, Set.ncard_coe_finset, Finset.card_image_of_injective _ hE_inj, Finset.card_univ, Fintype.card_fin]
  have hM_deg : ∀ [DecidableRel M.Adj] (v : Fin N), M.degree v ≤ 1 := by
    intro _ v
    rw [← M.card_neighborFinset_eq_degree v]
    by_contra hgt
    push Not at hgt
    obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.mp hgt
    rw [mem_neighborFinset, hM_adj] at hw₁ hw₂
    rcases Finset.mem_image.mp hw₁ with ⟨r₁, _, h1⟩
    rcases Finset.mem_image.mp hw₂ with ⟨r₂, _, h2⟩
    rw [Sym2.eq_iff] at h1 h2
    have hr : r₁ = r₂ := by
      rcases h1 with ⟨ha, _⟩ | ⟨_, hb⟩ <;> rcases h2 with ⟨hc, _⟩ | ⟨_, hd⟩
      · exact congrArg Sigma.fst (c.injective (ha.trans hc.symm))
      · exact congrArg Sigma.fst (c.injective (ha.trans hd.symm))
      · exact congrArg Sigma.fst (c.injective (hb.trans hc.symm))
      · exact congrArg Sigma.fst (c.injective (hb.trans hd.symm))
    subst hr
    rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases h2 with ⟨hc, hd⟩ | ⟨hc, hd⟩
    · exact hne (hb.symm.trans hd)
    · exfalso
      have := congrArg (fun x : Σ i : Fin s, Fin (n i + 1) => x.2.val) (c.injective (ha.trans hd.symm))
      simp at this
    · exfalso
      have := congrArg (fun x : Σ i : Fin s, Fin (n i + 1) => x.2.val) (c.injective (hb.trans hc.symm))
      simp at this
    · exact hne (ha.symm.trans hc)
  exact ⟨M, hMle, hM_deg, hM_card⟩
def HasABColoring {V : Type*} [Fintype V] (G : SimpleGraph V) (α β : ℕ) : Prop :=
  ∃ R : SimpleGraph V, R ≤ G ∧
    (∀ [DecidableRel R.Adj] (v : V), R.degree v ≤ α) ∧
    (∀ [DecidableRel (G \ R).Adj] (v : V), (G \ R).degree v ≤ β)
lemma not_isContained_starForest_of_degree_le {V : Type*} [Fintype V]
    {C : SimpleGraph V} [DecidableRel C.Adj]
    {s : ℕ} (hs : 1 ≤ s) {n : Fin s → ℕ} {α : ℕ}
    (hdeg : ∀ v : V, C.degree v ≤ α) (hα : α < n ⟨0, by omega⟩) :
    ¬ (starForest s n).IsContained C := by
  classical
  rintro ⟨c⟩
  let i0 : Fin s := ⟨0, by omega⟩
  have hsub : (Finset.univ : Finset (Fin (n i0))).image (fun l : Fin (n i0) => c ⟨i0, l.succ⟩) ⊆
      C.neighborFinset (c ⟨i0, 0⟩) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨l, _, rfl⟩
    rw [mem_neighborFinset]
    exact c.toHom.map_rel (starForest_adj_center_leaf i0 l)
  have hinj : Function.Injective (fun l : Fin (n i0) => c ⟨i0, l.succ⟩) := by
    intro l₁ l₂ h
    have hc := c.injective h
    exact Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp hc).2)
  have hcard : n ⟨0, by omega⟩ ≤ C.degree (c ⟨i0, 0⟩) := by
    calc n ⟨0, by omega⟩ = (Finset.univ : Finset (Fin (n i0))).card := by simp [i0]
      _ = ((Finset.univ : Finset (Fin (n i0))).image (fun l : Fin (n i0) => c ⟨i0, l.succ⟩)).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (C.neighborFinset (c ⟨i0, 0⟩)).card := Finset.card_le_card hsub
      _ = C.degree (c ⟨i0, 0⟩) := rfl
  have := hdeg (c ⟨i0, 0⟩)
  omega
lemma not_arrows_of_hasABColoring {V : Type*} [Fintype V] {G : SimpleGraph V}
    {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) {n : Fin s → ℕ} {m : Fin t → ℕ} {α β : ℕ}
    (hcol : HasABColoring G α β) (hα : α < n ⟨0, by omega⟩) (hβ : β < m ⟨0, by omega⟩) :
    ¬ Arrows G (starForest s n) (starForest t m) := by
  classical
  intro hArr
  rcases hcol with ⟨R, hRG, hR, hB⟩
  rcases hArr R hRG with h1 | h2
  · exact not_isContained_starForest_of_degree_le hs hR hα h1
  · exact not_isContained_starForest_of_degree_le ht hB hβ h2
end Erdos561
end Mod3
section Mod4
namespace Erdos561
open SimpleGraph Finset
section BalancedOrientation
variable {V : Type*} [Fintype V] [DecidableEq V]
structure Orientation (G : SimpleGraph V) where
  dir : V → V → Bool
  loopless : ∀ v, dir v v = false
  antisym : ∀ u v, dir u v = true → dir v u = false
  covers : ∀ u v, G.Adj u v ↔ dir u v = true ∨ dir v u = true
def Orientation.outDeg {G : SimpleGraph V} (o : Orientation G) (v : V) : ℕ :=
  (Finset.univ.filter (fun w => o.dir v w = true)).card
def Orientation.inDeg {G : SimpleGraph V} (o : Orientation G) (v : V) : ℕ :=
  (Finset.univ.filter (fun w => o.dir w v = true)).card
lemma Orientation.outDeg_add_inDeg {G : SimpleGraph V} [DecidableRel G.Adj]
    (o : Orientation G) (v : V) :
    o.outDeg v + o.inDeg v = G.degree v := by
  unfold Orientation.outDeg Orientation.inDeg
  have hdisj : Disjoint (Finset.univ.filter (fun w => o.dir v w = true))
      (Finset.univ.filter (fun w => o.dir w v = true)) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    rw [Finset.mem_filter] at h1 h2
    have := o.antisym v w h1.2
    rw [h2.2] at this
    cases this
  rw [← Finset.card_union_of_disjoint hdisj, ← G.card_neighborFinset_eq_degree v]
  congr 1
  ext w
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, mem_neighborFinset]
  exact (o.covers v w).symm
def Orientation.rev {G : SimpleGraph V} (o : Orientation G) : Orientation G where
  dir u v := o.dir v u
  loopless v := o.loopless v
  antisym u v h := o.antisym v u h
  covers u v := by rw [o.covers u v, or_comm]
omit [DecidableEq V] in
lemma Orientation.rev_outDeg {G : SimpleGraph V} (o : Orientation G) (v : V) :
    o.rev.outDeg v = o.inDeg v := rfl
omit [DecidableEq V] in
lemma Orientation.rev_inDeg {G : SimpleGraph V} (o : Orientation G) (v : V) :
    o.rev.inDeg v = o.outDeg v := rfl
noncomputable def Orientation.initial (G : SimpleGraph V) [DecidableRel G.Adj] : Orientation G := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  refine
    { dir := fun u v => decide (G.Adj u v ∧ e u < e v)
      loopless := fun v => by simp
      antisym := fun u v h => by
        simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢
        intro h2
        exact lt_asymm h.2 h2.2
      covers := fun u v => by
        simp only [decide_eq_true_eq]
        constructor
        · intro huv
          have hne : e u ≠ e v := fun h => G.loopless.irrefl u (e.injective h ▸ huv)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inl ⟨huv, hlt⟩
          · exact Or.inr ⟨huv.symm, hgt⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩)
          · exact h
          · exact h.symm }
def Orientation.potential {G : SimpleGraph V} (o : Orientation G) : ℕ :=
  ∑ v : V, ((o.outDeg v : ℤ) - (o.inDeg v : ℤ)).natAbs ^ 2
omit [DecidableEq V] in
lemma Orientation.rev_potential {G : SimpleGraph V} (o : Orientation G) :
    o.rev.potential = o.potential := by
  unfold Orientation.potential
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [o.rev_outDeg, o.rev_inDeg, ← Int.natAbs_neg]
  congr 2
  ring
def Orientation.flipEdge {G : SimpleGraph V} (o : Orientation G) (a b : V)
    (hab : o.dir a b = true) : Orientation G where
  dir u v :=
    if u = a ∧ v = b then false
    else if u = b ∧ v = a then true
    else o.dir u v
  loopless v := by
    have hne : a ≠ b := by
      intro h; subst h; rw [o.loopless a] at hab; cases hab
    by_cases h1 : v = a ∧ v = b
    · exact absurd (h1.1.symm.trans h1.2) hne
    · by_cases h2 : v = b ∧ v = a
      · exact absurd (h2.2.symm.trans h2.1) hne
      · simp [h1, h2, o.loopless v]
  antisym u v h := by
    have hne : a ≠ b := by
      intro h0; subst h0; rw [o.loopless a] at hab; cases hab
    by_cases h1 : u = a ∧ v = b
    · simp [h1] at h
    · by_cases h2 : u = b ∧ v = a
      · rcases h2 with ⟨rfl, rfl⟩
        simp
      · simp [h1, h2] at h
        have h1' : ¬ (v = a ∧ u = b) := fun ⟨hv, hu⟩ => h2 ⟨hu, hv⟩
        have h2' : ¬ (v = b ∧ u = a) := fun ⟨hv, hu⟩ => h1 ⟨hu, hv⟩
        simp [h1', h2', o.antisym u v h]
  covers u v := by
    have hne : a ≠ b := by
      intro h0; subst h0; rw [o.loopless a] at hab; cases hab
    rw [o.covers u v]
    by_cases h1 : u = a ∧ v = b
    · rcases h1 with ⟨rfl, rfl⟩
      simp [hab, hne.symm]
    · by_cases h2 : u = b ∧ v = a
      · rcases h2 with ⟨rfl, rfl⟩
        simp [hab, hne]
      · have h1' : ¬ (v = a ∧ u = b) := fun ⟨hv, hu⟩ => h2 ⟨hu, hv⟩
        have h2' : ¬ (v = b ∧ u = a) := fun ⟨hv, hu⟩ => h1 ⟨hu, hv⟩
        simp [h1, h2, h1', h2']
lemma Orientation.flipEdge_diff {G : SimpleGraph V} (o : Orientation G) (a b : V)
    (hab : o.dir a b = true) (v : V) :
    ((o.flipEdge a b hab).outDeg v : ℤ) - ((o.flipEdge a b hab).inDeg v : ℤ) =
      ((o.outDeg v : ℤ) - (o.inDeg v : ℤ)) +
        (if v = b then 2 else 0) - (if v = a then 2 else 0) := by
  have hne : a ≠ b := by
    intro h0; subst h0; rw [o.loopless a] at hab; cases hab
  have hba : o.dir b a = false := o.antisym a b hab
  have hout : ∀ x : V, (o.flipEdge a b hab).outDeg x =
      if x = a then o.outDeg a - 1
      else if x = b then o.outDeg b + 1
      else o.outDeg x := by
    intro x
    unfold Orientation.outDeg Orientation.flipEdge
    by_cases hxa : x = a
    · subst hxa
      simp only [↓reduceIte, true_and, hne, false_and]
      have hsub : (Finset.univ.filter (fun w => (if w = b then false else o.dir x w) = true)) =
          (Finset.univ.filter (fun w => o.dir x w = true)).erase b := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hwb : w = b
        · subst hwb; simp
        · simp [hwb]
      rw [hsub]
      exact Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab⟩)
    · by_cases hxb : x = b
      · subst hxb
        simp only [hxa, ↓reduceIte, false_and, true_and]
        have hins : (Finset.univ.filter (fun w => (if w = a then true else o.dir x w) = true)) =
            insert a (Finset.univ.filter (fun w => o.dir x w = true)) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          by_cases hwa : w = a
          · subst hwa; simp
          · simp [hwa]
        rw [hins, Finset.card_insert_of_notMem (by simp [hba])]
      · simp only [hxa, hxb, ↓reduceIte, false_and]
  have hin : ∀ x : V, (o.flipEdge a b hab).inDeg x =
      if x = a then o.inDeg a + 1
      else if x = b then o.inDeg b - 1
      else o.inDeg x := by
    intro x
    unfold Orientation.inDeg Orientation.flipEdge
    by_cases hxa : x = a
    · subst hxa
      simp only [↓reduceIte, hne, and_false, and_true]
      have hins : (Finset.univ.filter (fun w => (if w = b then true else o.dir w x) = true)) =
          insert b (Finset.univ.filter (fun w => o.dir w x = true)) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hwb : w = b
        · subst hwb; simp
        · simp [hwb]
      rw [hins, Finset.card_insert_of_notMem (by simp [hba])]
    · by_cases hxb : x = b
      · subst hxb
        simp only [hxa, ↓reduceIte, and_false, and_true]
        have hsub : (Finset.univ.filter (fun w => (if w = a then false else o.dir w x) = true)) =
            (Finset.univ.filter (fun w => o.dir w x = true)).erase a := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          by_cases hwa : w = a
          · subst hwa; simp
          · simp [hwa]
        rw [hsub]
        exact Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩)
      · simp only [hxa, hxb, ↓reduceIte, and_false]
  have ha_pos : 1 ≤ o.outDeg a :=
    Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
  have hb_pos : 1 ≤ o.inDeg b :=
    Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
  rw [hout v, hin v]
  by_cases hva : v = a
  · subst hva; simp [hne]; omega
  · by_cases hvb : v = b
    · subst hvb; simp [hne.symm]; omega
    · simp [hva, hvb]
omit [Fintype V] in
private lemma exists_nodup_path {R : V → V → Prop} {u w : V}
    (hreach : Relation.ReflTransGen R u w) :
    ∃ l : List V, l.Nodup ∧ l.IsChain R ∧ l.head? = some u ∧ l.getLast? = some w := by
  induction hreach with
  | refl =>
    exact ⟨[u], List.nodup_singleton u, List.isChain_singleton u, rfl, rfl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨l, hnodup, hchain, hhead, hlast⟩ := ih
    by_cases hc : c ∈ l
    ·
      obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hc
      refine ⟨l₁ ++ [c], ?_, ?_, ?_, ?_⟩
      · have hnd : (l₁ ++ c :: l₂).Nodup := hl ▸ hnodup
        rw [List.nodup_append] at hnd ⊢
        refine ⟨hnd.1, List.nodup_singleton c, ?_⟩
        intro x hx y hy
        simp only [List.mem_singleton] at hy
        subst hy
        exact hnd.2.2 x hx y List.mem_cons_self
      · have hch : (l₁ ++ c :: l₂).IsChain R := hl ▸ hchain
        cases l₁ with
        | nil => exact List.isChain_singleton c
        | cons x xs =>
          exact (List.isChain_append.mp (by simpa [List.append_assoc] using hch)).1
      · cases l₁ with
        | nil =>
          simp only [List.nil_append] at hl
          rw [hl] at hhead
          simpa using hhead
        | cons x xs =>
          rw [hl] at hhead
          simpa using hhead
      · simp
    · refine ⟨l ++ [c], ?_, ?_, ?_, by simp⟩
      · rw [List.nodup_append]
        refine ⟨hnodup, List.nodup_singleton c, fun x hx y hy => ?_⟩
        simp only [List.mem_singleton] at hy
        subst hy
        exact fun h => hc (h ▸ hx)
      · cases l with
        | nil => simp at hhead
        | cons x xs =>
          rw [List.isChain_append]
          refine ⟨hchain, List.isChain_singleton c, fun y hy z hz => ?_⟩
          have hyb : y = b := by
            rw [hlast] at hy
            exact Option.some_injective _ hy.symm
          have hzc : z = c := by
            simp at hz; exact hz.symm
          rw [hyb, hzc]; exact hbc
      · cases l with
        | nil => simp at hhead
        | cons x xs => simpa using hhead
private lemma Orientation.exists_flip_nodup_path {G : SimpleGraph V} :
    ∀ (l : List V) (o : Orientation G) (u w : V),
      l.Nodup → l.IsChain (fun x y => o.dir x y = true) →
      l.head? = some u → l.getLast? = some w →
      ∃ o' : Orientation G,
        (∀ x y, x ∉ l → o'.dir x y = o.dir x y) ∧
        (∀ v : V, ((o'.outDeg v : ℤ) - (o'.inDeg v : ℤ)) =
          ((o.outDeg v : ℤ) - (o.inDeg v : ℤ)) +
            (if v = w then 2 else 0) - (if v = u then 2 else 0))
  | [], _, _, _, _, _, hhead, _ => by simp at hhead
  | [x], o, u, w, _, _, hhead, hlast => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhead; subst hlast
    refine ⟨o, fun _ _ _ => rfl, fun v => ?_⟩
    by_cases h : v = x <;> simp [h]
  | a :: b :: rest, o, u, w, hnodup, hchain, hhead, hlast => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    rw [List.nodup_cons] at hnodup
    rw [List.isChain_cons_cons] at hchain
    have hlast' : (b :: rest).getLast? = some w := by simpa using hlast
    obtain ⟨o₁, ho₁_pres, ho₁_diff⟩ :=
      Orientation.exists_flip_nodup_path (b :: rest) o b w hnodup.2 hchain.2 rfl hlast'
    have hab₁ : o₁.dir a b = true := by
      rw [ho₁_pres a b hnodup.1]
      exact hchain.1
    refine ⟨o₁.flipEdge a b hab₁, ?_, ?_⟩
    · intro x y hx
      have hxa : x ≠ a := fun h => hx (h ▸ List.mem_cons_self)
      have hxrest : x ∉ b :: rest := fun h => hx (List.mem_cons_of_mem a h)
      have hxb : x ≠ b := fun h => hxrest (h ▸ List.mem_cons_self)
      dsimp only [Orientation.flipEdge]
      simp only [hxa, hxb, false_and, ↓reduceIte]
      exact ho₁_pres x y hxrest
    · intro v
      rw [o₁.flipEdge_diff a b hab₁ v, ho₁_diff v]
      by_cases hva : v = a <;> by_cases hvb : v = b <;> by_cases hvw : v = w <;>
        simp [hva, hvb, hvw]
theorem exists_balanced_orientation (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ o : Orientation G, ∀ v : V, ((o.outDeg v : ℤ) - (o.inDeg v : ℤ)).natAbs ≤ 1 := by
  suffices h : ∀ (p : ℕ) (o : Orientation G), o.potential = p →
      ∃ o' : Orientation G, ∀ v : V, ((o'.outDeg v : ℤ) - (o'.inDeg v : ℤ)).natAbs ≤ 1 by
    exact h (Orientation.initial G).potential (Orientation.initial G) rfl
  intro p
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro o hp
    by_cases hbal : ∀ v : V, ((o.outDeg v : ℤ) - (o.inDeg v : ℤ)).natAbs ≤ 1
    · exact ⟨o, hbal⟩
    · push Not at hbal
      obtain ⟨u, hu⟩ := hbal
      suffices hpos : ∀ (o₀ : Orientation G), o₀.potential = p →
          (∃ u₀ : V, (2 : ℤ) ≤ (o₀.outDeg u₀ : ℤ) - (o₀.inDeg u₀ : ℤ)) →
          ∃ o' : Orientation G, ∀ v : V, ((o'.outDeg v : ℤ) - (o'.inDeg v : ℤ)).natAbs ≤ 1 by
        by_cases hsign : (2 : ℤ) ≤ (o.outDeg u : ℤ) - (o.inDeg u : ℤ)
        · exact hpos o hp ⟨u, hsign⟩
        · apply hpos o.rev (o.rev_potential.trans hp)
          refine ⟨u, ?_⟩
          rw [o.rev_outDeg, o.rev_inDeg]
          omega
      intro o₀ hp₀ ⟨u₀, hu₀⟩
      classical
      let S : Finset V := Finset.univ.filter
        (fun x => Relation.ReflTransGen (fun a b => o₀.dir a b = true) u₀ x)
      have hu₀S : u₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
      have hno_out : ∀ x ∈ S, ∀ y ∉ S, o₀.dir x y = false := by
        intro x hx y hy
        by_contra hdir
        have htrue : o₀.dir x y = true := by cases h : o₀.dir x y <;> simp_all
        have hrx := (Finset.mem_filter.mp hx).2
        exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrx.tail htrue⟩)
      have hsum_le : ∑ v ∈ S, ((o₀.outDeg v : ℤ) - (o₀.inDeg v : ℤ)) ≤ 0 := by
        have hout_eq : ∑ v ∈ S, o₀.outDeg v = ((S ×ˢ S).filter (fun q => o₀.dir q.1 q.2 = true)).card := by
          rw [Finset.card_eq_sum_ones, Finset.sum_filter (p := fun q : V × V => o₀.dir q.1 q.2 = true),
            Finset.sum_product]
          refine Finset.sum_congr rfl (fun x hx => ?_)
          unfold Orientation.outDeg
          rw [Finset.card_eq_sum_ones, Finset.sum_filter (p := fun w => o₀.dir x w = true)]
          symm
          rw [Finset.sum_subset (Finset.subset_univ S)]
          intro y _ hyS
          simp [hno_out x hx y hyS]
        have hin_ge : ((S ×ˢ S).filter (fun q => o₀.dir q.1 q.2 = true)).card ≤ ∑ v ∈ S, o₀.inDeg v := by
          have h1 : ((S ×ˢ S).filter (fun q => o₀.dir q.1 q.2 = true)).card =
              ∑ y ∈ S, (S.filter (fun x => o₀.dir x y = true)).card := by
            rw [Finset.card_eq_sum_ones, Finset.sum_filter (p := fun q : V × V => o₀.dir q.1 q.2 = true),
              Finset.sum_product_right]
            refine Finset.sum_congr rfl (fun y _ => ?_)
            rw [Finset.card_eq_sum_ones, Finset.sum_filter (p := fun x => o₀.dir x y = true)]
          rw [h1]
          apply Finset.sum_le_sum
          intro y _
          exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))
        rw [Finset.sum_sub_distrib]
        have hle : (∑ v ∈ S, o₀.outDeg v : ℤ) ≤ (∑ v ∈ S, o₀.inDeg v : ℤ) := by
          exact_mod_cast (hout_eq ▸ hin_ge)
        simpa using sub_nonpos.mpr hle
      have hw_ex : ∃ w ∈ S, (o₀.outDeg w : ℤ) - (o₀.inDeg w : ℤ) ≤ -1 := by
        by_contra hall
        push Not at hall
        have hge : (2 : ℤ) ≤ ∑ v ∈ S, ((o₀.outDeg v : ℤ) - (o₀.inDeg v : ℤ)) := by
          rw [← Finset.add_sum_erase _ _ hu₀S]
          have hrest : (0 : ℤ) ≤ ∑ v ∈ S.erase u₀, ((o₀.outDeg v : ℤ) - (o₀.inDeg v : ℤ)) := by
            apply Finset.sum_nonneg
            intro v hv
            have := hall v (Finset.mem_of_mem_erase hv)
            omega
          linarith
        linarith
      obtain ⟨w, hwS, hw_neg⟩ := hw_ex
      have hne_uw : u₀ ≠ w := by intro h; subst h; omega
      have hreach : Relation.ReflTransGen (fun a b => o₀.dir a b = true) u₀ w :=
        (Finset.mem_filter.mp hwS).2
      obtain ⟨l, hnodup, hchain, hhead, hlast⟩ := exists_nodup_path hreach
      obtain ⟨o₁, _, ho₁_diff⟩ := o₀.exists_flip_nodup_path l u₀ w hnodup hchain hhead hlast
      have hpot_lt : o₁.potential < o₀.potential := by
        have hsq : ∀ v : V, ((o₁.outDeg v : ℤ) - (o₁.inDeg v : ℤ)) ^ 2 ≤
            ((o₀.outDeg v : ℤ) - (o₀.inDeg v : ℤ)) ^ 2 := by
          intro v
          rw [ho₁_diff v]
          by_cases hvu : v = u₀
          · subst hvu; simp [hne_uw]; nlinarith
          · by_cases hvw : v = w
            · subst hvw; simp [hne_uw.symm]; nlinarith
            · simp [hvu, hvw]
        have hsq_u : ((o₁.outDeg u₀ : ℤ) - (o₁.inDeg u₀ : ℤ)) ^ 2 <
            ((o₀.outDeg u₀ : ℤ) - (o₀.inDeg u₀ : ℤ)) ^ 2 := by
          rw [ho₁_diff u₀]; simp [hne_uw]; nlinarith
        have hsum_lt : ∑ v : V, ((o₁.outDeg v : ℤ) - (o₁.inDeg v : ℤ)) ^ 2 <
            ∑ v : V, ((o₀.outDeg v : ℤ) - (o₀.inDeg v : ℤ)) ^ 2 :=
          Finset.sum_lt_sum (fun v _ => hsq v) ⟨u₀, Finset.mem_univ _, hsq_u⟩
        have hcast : ∀ (o' : Orientation G), (o'.potential : ℤ) =
            ∑ v : V, ((o'.outDeg v : ℤ) - (o'.inDeg v : ℤ)) ^ 2 := by
          intro o'
          unfold Orientation.potential
          push_cast
          refine Finset.sum_congr rfl (fun v _ => ?_)
          exact sq_abs _
        rw [← hcast o₁, ← hcast o₀] at hsum_lt
        exact_mod_cast hsum_lt
      exact ih o₁.potential (hp₀ ▸ hpot_lt) o₁ rfl
end BalancedOrientation
section Deg2Peel
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem exists_deg2_peel (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (hk : 1 ≤ k)
    (hdeg : ∀ v : V, G.degree v ≤ 2 * k) :
    ∃ H : SimpleGraph V, H ≤ G ∧
      (∀ [DecidableRel H.Adj] (v : V), H.degree v ≤ 2) ∧
      (∀ [DecidableRel (G \ H).Adj] (v : V), (G \ H).degree v ≤ 2 * (k - 1)) := by
  classical
  obtain ⟨o, hbal⟩ := exists_balanced_orientation G
  have hout_le : ∀ v : V, o.outDeg v ≤ k := by
    intro v
    have hsum := o.outDeg_add_inDeg v
    have hd := hdeg v
    have hb := hbal v
    omega
  have hin_le : ∀ v : V, o.inDeg v ≤ k := by
    intro v
    have hsum := o.outDeg_add_inDeg v
    have hd := hdeg v
    have hb := hbal v
    omega
  let L : Finset V := Finset.univ.filter (fun v => o.outDeg v = k)
  let R : Finset V := Finset.univ.filter (fun v => o.inDeg v = k)
  have hHallL : ∀ A : Finset L, A.card ≤ (A.biUnion (fun u => Finset.univ.filter (fun w => o.dir u.1 w = true))).card := by
    intro A
    set N := A.biUnion (fun u => Finset.univ.filter (fun w => o.dir u.1 w = true))
    have h1 : k * A.card = ∑ u ∈ A, o.outDeg u.1 := by
      calc k * A.card = ∑ _u ∈ A, k := by simp [mul_comm]
        _ = ∑ u ∈ A, o.outDeg u.1 := Finset.sum_congr rfl (fun u _ => (Finset.mem_filter.mp u.2).2.symm)
    have h2 : ∑ u ∈ A, o.outDeg u.1 ≤ ∑ w ∈ N, o.inDeg w := by
      have hpair : ∑ u ∈ A, o.outDeg u.1 =
          ((A ×ˢ N).filter (fun p => o.dir p.1.1 p.2 = true)).card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl (fun u hu => ?_)
        unfold Orientation.outDeg
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        symm
        rw [Finset.sum_subset (Finset.subset_univ N)]
        intro w _ hwN
        have hfalse : o.dir u.1 w ≠ true := by
          intro ht
          exact hwN (Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩)
        simp [hfalse]
      rw [hpair, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
      apply Finset.sum_le_sum
      intro w _
      unfold Orientation.inDeg
      have hsub : (A.filter (fun u => o.dir u.1 w = true)).image Subtype.val ⊆
          Finset.univ.filter (fun x => o.dir x w = true) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
      calc ∑ x ∈ A, (if o.dir x.1 w = true then 1 else 0)
          = (A.filter (fun u => o.dir u.1 w = true)).card := by
              rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        _ = ((A.filter (fun u => o.dir u.1 w = true)).image Subtype.val).card :=
              (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ (Finset.univ.filter (fun x => o.dir x w = true)).card := Finset.card_le_card hsub
    have h3 : ∑ w ∈ N, o.inDeg w ≤ k * N.card := by
      calc ∑ w ∈ N, o.inDeg w ≤ ∑ _w ∈ N, k := Finset.sum_le_sum (fun w _ => hin_le w)
        _ = k * N.card := by simp [mul_comm]
    have h4 : k * A.card ≤ k * N.card := by omega
    exact Nat.le_of_mul_le_mul_left h4 (by omega)
  obtain ⟨fL, hfL_inj, hfL_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective
      (fun u : L => Finset.univ.filter (fun w => o.dir u.1 w = true))).mp hHallL
  have hHallR : ∀ B : Finset R, B.card ≤ (B.biUnion (fun w => Finset.univ.filter (fun u => o.dir u w.1 = true))).card := by
    intro B
    set N := B.biUnion (fun w => Finset.univ.filter (fun u => o.dir u w.1 = true))
    have h1 : k * B.card = ∑ w ∈ B, o.inDeg w.1 := by
      calc k * B.card = ∑ _w ∈ B, k := by simp [mul_comm]
        _ = ∑ w ∈ B, o.inDeg w.1 := Finset.sum_congr rfl (fun w _ => (Finset.mem_filter.mp w.2).2.symm)
    have h2 : ∑ w ∈ B, o.inDeg w.1 ≤ ∑ u ∈ N, o.outDeg u := by
      have hpair : ∑ w ∈ B, o.inDeg w.1 =
          ((B ×ˢ N).filter (fun p => o.dir p.2 p.1.1 = true)).card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl (fun w hw => ?_)
        unfold Orientation.inDeg
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        symm
        rw [Finset.sum_subset (Finset.subset_univ N)]
        intro u _ huN
        have hfalse : o.dir u w.1 ≠ true := by
          intro ht
          exact huN (Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩)
        simp [hfalse]
      rw [hpair, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
      apply Finset.sum_le_sum
      intro u _
      unfold Orientation.outDeg
      have hsub : (B.filter (fun w => o.dir u w.1 = true)).image Subtype.val ⊆
          Finset.univ.filter (fun y => o.dir u y = true) := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨w, hw, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
      calc ∑ w ∈ B, (if o.dir u w.1 = true then 1 else 0)
          = (B.filter (fun w => o.dir u w.1 = true)).card := by
              rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        _ = ((B.filter (fun w => o.dir u w.1 = true)).image Subtype.val).card :=
              (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ (Finset.univ.filter (fun y => o.dir u y = true)).card := Finset.card_le_card hsub
    have h3 : ∑ u ∈ N, o.outDeg u ≤ k * N.card := by
      calc ∑ u ∈ N, o.outDeg u ≤ ∑ _u ∈ N, k := Finset.sum_le_sum (fun u _ => hout_le u)
        _ = k * N.card := by simp [mul_comm]
    have h4 : k * B.card ≤ k * N.card := by omega
    exact Nat.le_of_mul_le_mul_left h4 (by omega)
  obtain ⟨gR, hgR_inj, hgR_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective
      (fun w : R => Finset.univ.filter (fun u => o.dir u w.1 = true))).mp hHallR
  let M1 : V → V → Prop := fun u w => ∃ hu : u ∈ L, fL ⟨u, hu⟩ = w
  let M2 : V → V → Prop := fun u w => ∃ hw : w ∈ R, gR ⟨w, hw⟩ = u
  have hM1_dir : ∀ u w, M1 u w → o.dir u w = true := by
    rintro u w ⟨hu, rfl⟩
    exact (Finset.mem_filter.mp (hfL_mem ⟨u, hu⟩)).2
  have hM2_dir : ∀ u w, M2 u w → o.dir u w = true := by
    rintro u w ⟨hw, rfl⟩
    exact (Finset.mem_filter.mp (hgR_mem ⟨w, hw⟩)).2
  have hM1_out : ∀ u w₁ w₂, M1 u w₁ → M1 u w₂ → w₁ = w₂ := by
    rintro u w₁ w₂ ⟨hu, rfl⟩ ⟨_, rfl⟩; rfl
  have hM1_in : ∀ u₁ u₂ w, M1 u₁ w → M1 u₂ w → u₁ = u₂ := by
    rintro u₁ u₂ w ⟨h1, rfl⟩ ⟨h2, h⟩
    exact congrArg Subtype.val (hfL_inj h.symm)
  have hM2_out : ∀ u w₁ w₂, M2 u w₁ → M2 u w₂ → w₁ = w₂ := by
    rintro u w₁ w₂ ⟨h1, h1'⟩ ⟨h2, h2'⟩
    exact congrArg Subtype.val (hgR_inj (h1'.trans h2'.symm))
  have hM2_in : ∀ u₁ u₂ w, M2 u₁ w → M2 u₂ w → u₁ = u₂ := by
    rintro u₁ u₂ w ⟨hw, rfl⟩ ⟨_, rfl⟩; rfl
  let step : V → V → Prop := fun u₁ u₂ => ∃ w : V, M1 u₁ w ∧ M2 u₂ w
  let Z : V → Prop := fun u =>
    ∃ u₀ ∈ L, (∀ w, ¬ M2 u₀ w) ∧ Relation.ReflTransGen step u₀ u
  let M : V → V → Prop := fun u w => (Z u ∧ M1 u w) ∨ (¬ Z u ∧ M2 u w)
  have hM_dir : ∀ u w, M u w → o.dir u w = true := by
    rintro u w (⟨_, h⟩ | ⟨_, h⟩)
    · exact hM1_dir u w h
    · exact hM2_dir u w h
  have hM_out : ∀ u w₁ w₂, M u w₁ → M u w₂ → w₁ = w₂ := by
    rintro u w₁ w₂ (⟨hZ, h1⟩ | ⟨hnZ, h1⟩) (⟨hZ', h2⟩ | ⟨hnZ', h2⟩)
    · exact hM1_out u w₁ w₂ h1 h2
    · exact absurd hZ hnZ'
    · exact absurd hZ' hnZ
    · exact hM2_out u w₁ w₂ h1 h2
  have hM_in : ∀ u₁ u₂ w, M u₁ w → M u₂ w → u₁ = u₂ := by
    rintro u₁ u₂ w (⟨hZ1, h1⟩ | ⟨hnZ1, h1⟩) (⟨hZ2, h2⟩ | ⟨hnZ2, h2⟩)
    · exact hM1_in u₁ u₂ w h1 h2
    · exfalso
      rcases hZ1 with ⟨u₀, hu₀L, hu₀M2, hreach⟩
      exact hnZ2 ⟨u₀, hu₀L, hu₀M2, hreach.tail ⟨w, h1, h2⟩⟩
    · exfalso
      rcases hZ2 with ⟨u₀, hu₀L, hu₀M2, hreach⟩
      exact hnZ1 ⟨u₀, hu₀L, hu₀M2, hreach.tail ⟨w, h2, h1⟩⟩
    · exact hM2_in u₁ u₂ w h1 h2
  have hM_covL : ∀ u ∈ L, ∃ w, M u w := by
    intro u huL
    by_cases hZu : Z u
    · exact ⟨fL ⟨u, huL⟩, Or.inl ⟨hZu, ⟨huL, rfl⟩⟩⟩
    · have hex : ∃ w, M2 u w := by
        by_contra hno
        push Not at hno
        exact hZu ⟨u, huL, hno, Relation.ReflTransGen.refl⟩
      obtain ⟨w, hw⟩ := hex
      exact ⟨w, Or.inr ⟨hZu, hw⟩⟩
  have hM_covR : ∀ w ∈ R, ∃ u, M u w := by
    intro w hwR
    let u₂ := gR ⟨w, hwR⟩
    have hM2_u2w : M2 u₂ w := ⟨hwR, rfl⟩
    by_cases hZu2 : Z u₂
    · rcases hZu2 with ⟨u₀, hu₀L, hu₀M2, hreach⟩
      cases hreach with
      | refl => exact absurd hM2_u2w (hu₀M2 w)
      | @tail u₁ _ hreach1 hstep =>
        rcases hstep with ⟨w', hM1_u1w', hM2_u2w'⟩
        have hww' : w' = w := hM2_out u₂ w' w hM2_u2w' hM2_u2w
        subst hww'
        exact ⟨u₁, Or.inl ⟨⟨u₀, hu₀L, hu₀M2, hreach1⟩, hM1_u1w'⟩⟩
    · exact ⟨u₂, Or.inr ⟨hZu2, hM2_u2w⟩⟩
  let H : SimpleGraph V :=
    { Adj := fun x y => M x y ∨ M y x
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun x h => by
        rcases h with h | h <;> (have hd := hM_dir x x h; rw [o.loopless x] at hd; cases hd)⟩ }
  have hHG : H ≤ G := by
    intro x y hxy
    rw [o.covers x y]
    rcases hxy with h | h
    · exact Or.inl (hM_dir x y h)
    · exact Or.inr (hM_dir y x h)
  have hH_deg : ∀ v : V, H.degree v ≤ 2 := by
    intro v
    let Sout := Finset.univ.filter (fun w => M v w)
    let Sin := Finset.univ.filter (fun w => M w v)
    have hSout : Sout.card ≤ 1 := Finset.card_le_one.mpr (fun w₁ hw₁ w₂ hw₂ =>
      hM_out v w₁ w₂ (Finset.mem_filter.mp hw₁).2 (Finset.mem_filter.mp hw₂).2)
    have hSin : Sin.card ≤ 1 := Finset.card_le_one.mpr (fun u₁ hu₁ u₂ hu₂ =>
      hM_in u₁ u₂ v (Finset.mem_filter.mp hu₁).2 (Finset.mem_filter.mp hu₂).2)
    have hsub : H.neighborFinset v ⊆ Sout ∪ Sin := by
      intro w hw
      rw [mem_neighborFinset] at hw
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases hw with h | h
      · left; exact ⟨Finset.mem_univ _, h⟩
      · right; exact ⟨Finset.mem_univ _, h⟩
    calc H.degree v = (H.neighborFinset v).card := rfl
      _ ≤ (Sout ∪ Sin).card := Finset.card_le_card hsub
      _ ≤ Sout.card + Sin.card := Finset.card_union_le _ _
      _ ≤ 2 := by omega
  have hGH_deg : ∀ v : V, (G \ H).degree v ≤ 2 * (k - 1) := by
    intro v
    have hpart : (G \ H).degree v + H.degree v = G.degree v := by
      have hdisj : Disjoint ((G \ H).neighborFinset v) (H.neighborFinset v) := by
        rw [Finset.disjoint_left]
        intro w h1 h2
        rw [mem_neighborFinset] at h1 h2
        exact h1.2 h2
      have hunion : (G \ H).neighborFinset v ∪ H.neighborFinset v = G.neighborFinset v := by
        ext w
        simp only [Finset.mem_union, mem_neighborFinset, sdiff_adj]
        constructor
        · rintro (⟨hG, _⟩ | hH)
          · exact hG
          · exact hHG hH
        · intro hG
          by_cases hH : H.Adj v w
          · exact Or.inr hH
          · exact Or.inl ⟨hG, hH⟩
      rw [← G.card_neighborFinset_eq_degree v, ← hunion, Finset.card_union_of_disjoint hdisj]
      rfl
    have hd := hdeg v
    have hsum := o.outDeg_add_inDeg v
    have hout := hout_le v
    have hin := hin_le v
    by_cases h2k : G.degree v = 2 * k
    · have hvL : v ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      have hvR : v ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      obtain ⟨w₁, hw₁⟩ := hM_covL v hvL
      obtain ⟨w₂, hw₂⟩ := hM_covR v hvR
      have hne : w₁ ≠ w₂ := by
        intro h; subst h
        have h1 := hM_dir v w₁ hw₁
        have h2 := hM_dir w₁ v hw₂
        have := o.antisym v w₁ h1
        rw [h2] at this; cases this
      have hH2 : 2 ≤ H.degree v := by
        have hsub : ({w₁, w₂} : Finset V) ⊆ H.neighborFinset v := by
          intro x hx
          rw [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [mem_neighborFinset]
          rcases hx with rfl | rfl
          · exact Or.inl hw₁
          · exact Or.inr hw₂
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair hne] at hc
        exact hc
      omega
    · by_cases h2k1 : G.degree v = 2 * k - 1
      · have hH1 : 1 ≤ H.degree v := by
          by_cases hL : o.outDeg v = k
          · obtain ⟨w, hw⟩ := hM_covL v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩)
            exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset H v w).mpr (Or.inl hw)⟩
          · have hR : o.inDeg v = k := by omega
            obtain ⟨u, hu⟩ := hM_covR v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR⟩)
            exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset H v u).mpr (Or.inr hu)⟩
        omega
      · omega
  refine ⟨H, hHG, ?_, ?_⟩
  · intro _ v; convert hH_deg v
  · intro _ v; convert hGH_deg v
theorem hasABColoring_even_even (G : SimpleGraph V) [DecidableRel G.Adj] (p q : ℕ)
    (hdeg : ∀ v : V, G.degree v ≤ 2 * p + 2 * q) :
    HasABColoring G (2 * p) (2 * q) := by
  classical
  induction p generalizing G with
  | zero =>
    refine ⟨⊥, bot_le, ?_, ?_⟩
    · intro _ v; simp
    · intro _ v
      have h1 : (G \ ⊥).degree v = G.degree v := by
        rw [← (G \ ⊥).card_neighborFinset_eq_degree v, ← G.card_neighborFinset_eq_degree v]
        congr 1; ext w; simp [mem_neighborFinset]
      rw [h1]
      have := hdeg v
      omega
  | succ p ih =>
    have hdeg' : ∀ v : V, G.degree v ≤ 2 * (p + q + 1) := by
      intro v; have := hdeg v; omega
    obtain ⟨H, hHG, hH, hGH⟩ := exists_deg2_peel G (p + q + 1) (by omega) hdeg'
    have hGH' : ∀ v : V, (G \ H).degree v ≤ 2 * p + 2 * q := by
      intro v; have := hGH v; omega
    obtain ⟨R', hR'le, hR'deg, hB'deg⟩ := ih (G \ H) hGH'
    let R : SimpleGraph V := R' ⊔ H
    have hRle : R ≤ G := sup_le (le_trans hR'le sdiff_le) hHG
    have hdiff : G \ R = (G \ H) \ R' := by
      ext x y; simp only [sdiff_adj, sup_adj, R]; tauto
    refine ⟨R, hRle, ?_, ?_⟩
    · intro _ v
      have hsub : R.neighborFinset v ⊆ R'.neighborFinset v ∪ H.neighborFinset v := by
        intro w hw
        rw [mem_neighborFinset] at hw
        rw [Finset.mem_union, mem_neighborFinset, mem_neighborFinset]
        exact hw
      calc R.degree v = (R.neighborFinset v).card := rfl
        _ ≤ (R'.neighborFinset v ∪ H.neighborFinset v).card := Finset.card_le_card hsub
        _ ≤ (R'.neighborFinset v).card + (H.neighborFinset v).card := Finset.card_union_le _ _
        _ = R'.degree v + H.degree v := rfl
        _ ≤ 2 * p + 2 := Nat.add_le_add (hR'deg v) (hH v)
        _ = 2 * (p + 1) := by omega
    · intro _ v
      have h1 : (G \ R).degree v = ((G \ H) \ R').degree v := by
        rw [← (G \ R).card_neighborFinset_eq_degree v, ← ((G \ H) \ R').card_neighborFinset_eq_degree v]
        congr 1; ext w; simp only [mem_neighborFinset, sdiff_adj, sup_adj, R]; tauto
      rw [h1]
      exact hB'deg v
end Deg2Peel
end Erdos561
end Mod4
section Mod5
namespace Erdos561
open SimpleGraph Finset
open scoped Classical
noncomputable def compEdgeFinset {N : ℕ} (G : SimpleGraph (Fin N)) (C : G.ConnectedComponent) :
    Finset (Sym2 (Fin N)) :=
  G.edgeFinset.filter (fun e => ∃ u ∈ C.supp, u ∈ e)
lemma compEdgeFinset_card_eq_induce {N : ℕ} (G : SimpleGraph (Fin N)) (C : G.ConnectedComponent) :
    (compEdgeFinset G C).card = (G.induce C.supp).edgeFinset.card := by
  classical
  rw [← Finset.card_map (Function.Embedding.subtype (· ∈ C.supp)).sym2Map,
    SimpleGraph.map_edgeFinset_induce]
  congr 1
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [compEdgeFinset, Finset.mem_filter, Finset.mem_inter, mem_edgeFinset, mem_edgeSet,
      Finset.mk_mem_sym2_iff, Set.mem_toFinset, Sym2.mem_iff]
    constructor
    · rintro ⟨adj, w, hw, rfl | rfl⟩
      · exact ⟨adj, hw, C.mem_supp_of_adj_mem_supp hw adj⟩
      · exact ⟨adj, C.mem_supp_of_adj_mem_supp hw adj.symm, hw⟩
    · rintro ⟨adj, hu, _⟩
      exact ⟨adj, u, hu, Or.inl rfl⟩
lemma degree_induce_component {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (C : G.ConnectedComponent)
    (v : C.supp) : (G.induce C.supp).degree v = G.degree v.1 :=
  SimpleGraph.degree_induce_of_neighborSet_subset (fun _ adj => C.mem_supp_of_adj_mem_supp v.2 adj)
lemma compEdgeFinset_pairwiseDisjoint {N : ℕ} (G : SimpleGraph (Fin N)) (S : Finset G.ConnectedComponent) :
    (S : Set G.ConnectedComponent).PairwiseDisjoint (compEdgeFinset G) := by
  intro C₁ _ C₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
  intro e h1 h2
  induction e using Sym2.ind with
  | _ u v =>
    have hGuv : G.Adj u v := mem_edgeFinset.mp (Finset.mem_filter.mp h1).1
    obtain ⟨w₁, hw1C, hw1m⟩ := (Finset.mem_filter.mp h1).2
    obtain ⟨w₂, hw2C, hw2m⟩ := (Finset.mem_filter.mp h2).2
    have hreach : G.Reachable w₁ w₂ := by
      rw [Sym2.mem_iff] at hw1m hw2m
      rcases hw1m with rfl | rfl <;> rcases hw2m with rfl | rfl
      · exact Reachable.refl _
      · exact hGuv.reachable
      · exact hGuv.reachable.symm
      · exact Reachable.refl _
    rw [ConnectedComponent.mem_supp_iff] at hw1C hw2C
    exact hne (hw1C.symm.trans ((ConnectedComponent.eq.mpr hreach).trans hw2C))
lemma starForest_noniso_card_le {N s : ℕ} {R : SimpleGraph (Fin N)} [DecidableRel R.Adj]
    {n : Fin s → ℕ} (hn1 : ∀ i, 1 ≤ n i) (h : (starForest s n).IsContained R) :
    (∑ i : Fin s, (n i + 1)) ≤ (Finset.univ.filter (fun v : Fin N => 1 ≤ R.degree v)).card := by
  obtain ⟨c⟩ := h
  have hsub : (Finset.univ : Finset (Σ i : Fin s, Fin (n i + 1))).image c ⊆
      Finset.univ.filter (fun v : Fin N => 1 ≤ R.degree v) := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨⟨i, k⟩, _, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← R.card_neighborFinset_eq_degree]
    by_cases hk0 : k.val = 0
    · have hk : k = 0 := Fin.ext hk0; subst hk
      exact Finset.card_pos.mpr ⟨c ⟨i, (⟨0, hn1 i⟩ : Fin (n i)).succ⟩,
        (mem_neighborFinset _ _ _).mpr (c.toHom.map_rel (starForest_adj_center_leaf i ⟨0, hn1 i⟩))⟩
    · have hadj := c.toHom.map_rel (starForest_adj_center_leaf i ⟨k.val - 1, by have := k.isLt; omega⟩)
      have hsucc : (⟨k.val - 1, by have := k.isLt; omega⟩ : Fin (n i)).succ = k := Fin.ext (by dsimp; omega)
      rw [hsucc] at hadj
      exact Finset.card_pos.mpr ⟨c ⟨i, 0⟩, (mem_neighborFinset _ _ _).mpr hadj.symm⟩
  have hcard := Finset.card_le_card hsub
  have hinj : Function.Injective (fun x : Σ i : Fin s, Fin (n i + 1) => c x) := fun x y hxy => c.injective hxy
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_sigma] at hcard
  simpa using hcard
lemma edgeSet_ncard_add_sdiff {N : ℕ} {H_2 M_H : SimpleGraph (Fin N)} (hle : M_H ≤ H_2) :
    M_H.edgeSet.ncard + (H_2 \ M_H).edgeSet.ncard = H_2.edgeSet.ncard := by
  rw [edgeSet_sdiff, Nat.add_comm]
  exact Set.ncard_sdiff_add_ncard_of_subset (edgeSet_mono hle)
def compSubgraph {N : ℕ} (G : SimpleGraph (Fin N)) (S : Finset G.ConnectedComponent) :
    SimpleGraph (Fin N) where
  Adj u v := G.Adj u v ∧ G.connectedComponentMk u ∈ S
  symm := ⟨fun _ _ ⟨h, hu⟩ => ⟨h.symm, by rwa [ConnectedComponent.eq.mpr h.reachable.symm]⟩⟩
  loopless := ⟨fun u ⟨h, _⟩ => G.loopless.irrefl u h⟩
lemma compSubgraph_le {N : ℕ} (G : SimpleGraph (Fin N)) (S : Finset G.ConnectedComponent) :
    compSubgraph G S ≤ G := fun _ _ h => h.1
lemma compSubgraph_edgeSet_ncard {N : ℕ} (G : SimpleGraph (Fin N)) (S : Finset G.ConnectedComponent) :
    (compSubgraph G S).edgeSet.ncard = ∑ C ∈ S, (compEdgeFinset G C).card := by
  rw [← (compSubgraph G S).coe_edgeFinset, Set.ncard_coe_finset,
    ← Finset.card_biUnion (compEdgeFinset_pairwiseDisjoint G S)]
  congr 1; ext e; induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet, Finset.mem_biUnion]
    constructor
    · rintro ⟨hGuv, huS⟩
      refine ⟨G.connectedComponentMk u, huS, Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hGuv, u, ?_, Sym2.mem_mk_left _ _⟩⟩
      rw [ConnectedComponent.mem_supp_iff]
    · rintro ⟨C, hCS, hmem⟩
      have hGuv : G.Adj u v := mem_edgeFinset.mp (Finset.mem_filter.mp hmem).1
      obtain ⟨w, hwC, hwmem⟩ := (Finset.mem_filter.mp hmem).2
      refine ⟨hGuv, ?_⟩
      rw [Sym2.mem_iff] at hwmem
      rw [ConnectedComponent.mem_supp_iff] at hwC
      rcases hwmem with rfl | rfl
      · rwa [hwC]
      · have : G.connectedComponentMk u = C := (ConnectedComponent.eq.mpr hGuv.reachable).trans hwC
        rwa [this]
end Erdos561
end Mod5
section Mod6
namespace Erdos561
open SimpleGraph Finset
lemma hasABColoring_right_zero {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : ℕ) (hdeg : ∀ v : V, G.degree v ≤ α) :
    HasABColoring G α 0 := by
  classical
  refine ⟨G, le_rfl, ?_, ?_⟩
  · intro _ v
    have h1 : G.degree v = G.degree v := rfl
    convert hdeg v
  · intro _ v
    have h1 : (G \ G).degree v = 0 := by
      rw [← (G \ G).card_neighborFinset_eq_degree v]
      simp [SimpleGraph.neighborFinset]
    omega
lemma hasABColoring_left_zero {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℕ) (hdeg : ∀ v : V, G.degree v ≤ β) :
    HasABColoring G 0 β := by
  classical
  refine ⟨⊥, bot_le, ?_, ?_⟩
  · intro _ v; simp
  · intro _ v
    have h1 : (G \ ⊥).degree v = G.degree v := by
      rw [← (G \ ⊥).card_neighborFinset_eq_degree v, ← G.card_neighborFinset_eq_degree v]
      congr 1; ext w; simp [mem_neighborFinset]
    rw [h1]
    exact hdeg v
def LovaszABFactorCriterion : Prop :=
  ∀ (N : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (α β : ℕ),
    1 ≤ α → 1 ≤ β →
    (∀ v : Fin N, G.degree v ≤ α + β) →
    ¬ HasABColoring G α β →
    ∃ (S T : Finset (Fin N)) (Cs : Finset (Finset (Fin N))),
      Disjoint S T ∧
      (∀ C ∈ Cs, C ⊆ Finset.univ \ (S ∪ T)) ∧
      (∀ C ∈ Cs, C.Nonempty) ∧
      (Cs : Set (Finset (Fin N))).PairwiseDisjoint id ∧
      (∀ C ∈ Cs, ∀ u ∈ C, ∀ w ∈ Finset.univ \ (S ∪ T), G.Adj u w → w ∈ C) ∧
      (∀ C ∈ Cs, ∀ v ∈ C, G.degree v = α + β) ∧
      lovaszA G α β S T < (Cs.card : ℤ)
end Erdos561
end Mod6
section Mod7
namespace Erdos561
open SimpleGraph Finset
section OneVertexRemoval
noncomputable def oddCompCount {W : Type*} [Fintype W] (Γ : SimpleGraph W) (U : Finset W) : ℕ :=
  ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).coe.oddComponents.ncard
lemma oddCompCount_parity {W : Type*} [Fintype W] [DecidableEq W]
    (Γ : SimpleGraph W) (U : Finset W) :
    (oddCompCount Γ U + U.card) % 2 = Fintype.card W % 2 := by
  classical
  set H := ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).coe
  have hodd_iff : Odd (oddCompCount Γ U) ↔ Odd (Fintype.card W - U.card) := by
    unfold oddCompCount
    have h := SimpleGraph.odd_ncard_oddComponents H
    have hV : (Set.univ \ (U : Set W)).ncard = Fintype.card W - U.card := by
      rw [Set.ncard_sdiff (Set.subset_univ _) (Set.toFinite _), Set.ncard_univ,
        Nat.card_eq_fintype_card, Set.ncard_coe_finset]
    simpa [H, Subgraph.deleteVerts_verts, hV] using h
  have hUle : U.card ≤ Fintype.card W := Finset.card_le_univ U
  rw [Nat.odd_iff, Nat.odd_iff] at hodd_iff
  omega
lemma mem_of_reachable_of_adj_closed {V : Type*} {G : SimpleGraph V} {S : Set V}
    (closed : ∀ ⦃a b⦄, a ∈ S → G.Adj a b → b ∈ S)
    {u v : V} (hu : u ∈ S) (reach : G.Reachable u v) : v ∈ S := by
  have path := (G.reachable_iff_reflTransGen u v).mp reach
  clear reach
  induction path with
  | refl => exact hu
  | tail _ adj ih => exact closed ih adj
lemma oddComponents_ncard_le_add_exceptions {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) (inj : Function.Injective f)
    (exceptions : Finset G.ConnectedComponent)
    (closed : ∀ C ∉ exceptions, ∀ ⦃u v⦄, u ∈ C.supp → H.Adj (f u) v → v ∈ f '' C.supp) :
    G.oddComponents.ncard ≤ H.oddComponents.ncard + exceptions.card := by
  classical
  have image : ∀ C ∉ exceptions, (C.map f).supp = f '' C.supp := by
    rintro C hc
    obtain ⟨a, rfl⟩ := C.exists_rep
    ext v
    constructor
    · intro hv
      apply mem_of_reachable_of_adj_closed (S := f '' (G.connectedComponentMk a).supp)
        (fun ⦃_ _⦄ ⟨u, hu, eq⟩ adj => closed _ hc hu (eq ▸ adj)) ⟨a, rfl, rfl⟩
      exact (ConnectedComponent.eq.mp hv).symm
    · rintro ⟨u, hu, rfl⟩
      exact congrArg (ConnectedComponent.map f) hu
  have count : (G.oddComponents.toFinset \ exceptions).card ≤ H.oddComponents.toFinset.card := by
    apply Finset.card_le_card_of_injOn (ConnectedComponent.map f)
    · intro C hC
      obtain ⟨hodd, hc⟩ := Finset.mem_sdiff.mp hC
      apply Set.mem_toFinset.mpr
      change Odd (C.map f).supp.ncard
      rw [image C hc, Set.ncard_image_of_injective _ inj]
      exact (Set.mem_toFinset.mp hodd : C ∈ G.oddComponents)
    · intro A hA B hB eq
      apply ConnectedComponent.supp_injective
      apply inj.image_injective
      rw [← image A (Finset.mem_sdiff.mp hA).2, ← image B (Finset.mem_sdiff.mp hB).2, eq]
  have split := Finset.card_sdiff_add_card_inter G.oddComponents.toFinset exceptions
  have overlap : (G.oddComponents.toFinset ∩ exceptions).card ≤ exceptions.card :=
    Finset.card_le_card Finset.inter_subset_right
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  omega
lemma oddCompCount_erase_ge {W : Type*} [Fintype W] [DecidableEq W]
    (Γ : SimpleGraph W) [DecidableRel Γ.Adj] (U : Finset W) (x : W) (hx : x ∈ U)
    (htouch : ∃ c₁ c₂ : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).coe.ConnectedComponent,
      ∀ y : {w : W // w ∈ ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts},
        Γ.Adj x y.1 →
          ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).coe.connectedComponentMk y = c₁ ∨
          ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).coe.connectedComponentMk y = c₂) :
    oddCompCount Γ U ≤ oddCompCount Γ (U.erase x) + 1 := by
  classical
  obtain ⟨c₁, c₂, touch⟩ := htouch
  let H := ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).coe
  let H' := ((⊤ : Γ.Subgraph).deleteVerts ((U.erase x : Finset W) : Set W)).coe
  let incl : H →g H' :=
    { toFun a := ⟨a.val, by
        have ha : a.val ∉ U := (a.property).2
        simp [ha]⟩
      map_rel' := fun {a b} adj => ⟨⟨trivial, fun h => a.2.2 (Finset.mem_erase.mp h).2⟩,
        ⟨trivial, fun h => b.2.2 (Finset.mem_erase.mp h).2⟩, adj.2.2⟩ }
  have inj : Function.Injective incl := fun _ _ eq => Subtype.ext (congrArg (fun z : ((⊤ : Γ.Subgraph).deleteVerts ((U.erase x : Finset W) : Set W)).verts => z.val) eq)
  have bound := oddComponents_ncard_le_add_exceptions incl inj {c₁, c₂} (by
    intro C hc a b ha adj
    have edge : Γ.Adj a.val b.val := adj.2.2
    have outside : b.val ∉ U := by
      intro hb
      have bx : b.val = x := by
        by_contra hne
        exact b.property.2 (Finset.mem_erase.mpr ⟨hne, hb⟩)
      have touched := touch a (bx ▸ edge.symm)
      change H.connectedComponentMk a = C at ha
      exact hc (by simpa only [Finset.mem_insert, Finset.mem_singleton, ← ha] using touched)
    let z : ((⊤ : Γ.Subgraph).deleteVerts (U : Set W)).verts := ⟨b.val, by simp [outside]⟩
    exact ⟨z, C.mem_supp_of_adj_mem_supp ha ⟨a.property, z.property, edge⟩, Subtype.ext rfl⟩)
  change oddCompCount Γ U ≤ oddCompCount Γ (U.erase x) + _ at bound
  have small : ({c₁, c₂} : Finset _).card ≤ 2 := Finset.card_le_two
  have before := oddCompCount_parity Γ U
  have after := oddCompCount_parity Γ (U.erase x)
  have erased := Finset.card_erase_of_mem hx
  have positive := Finset.card_pos.mpr ⟨x, hx⟩
  omega
end OneVertexRemoval
section TutteGadget
inductive GadgetVert {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (α β : ℕ) : Type
  | half (u v : Fin N) (h : G.Adj u v)
  | must (v : Fin N) (i : Fin (G.degree v - β))
  | flex (v : Fin N) (j : Fin (α - (G.degree v - β)))
  | parity (h : Odd (α * N))
  deriving DecidableEq
def gadgetVertEquiv {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (α β : ℕ) :
    GadgetVert G α β ≃
      (((u : Fin N) × {v : Fin N // G.Adj u v}) ⊕
       ((v : Fin N) × Fin (G.degree v - β))) ⊕
      (((v : Fin N) × Fin (α - (G.degree v - β))) ⊕ PLift (Odd (α * N))) where
  toFun
    | .half u v h => Sum.inl (Sum.inl ⟨u, ⟨v, h⟩⟩)
    | .must v i => Sum.inl (Sum.inr ⟨v, i⟩)
    | .flex v j => Sum.inr (Sum.inl ⟨v, j⟩)
    | .parity h => Sum.inr (Sum.inr ⟨h⟩)
  invFun
    | Sum.inl (Sum.inl ⟨u, ⟨v, h⟩⟩) => .half u v h
    | Sum.inl (Sum.inr ⟨v, i⟩) => .must v i
    | Sum.inr (Sum.inl ⟨v, j⟩) => .flex v j
    | Sum.inr (Sum.inr ⟨h⟩) => .parity h
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with (⟨u, ⟨v, h⟩⟩ | ⟨v, i⟩) | (⟨v, j⟩ | ⟨h⟩) <;> rfl
noncomputable instance gadgetVertFintype {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (α β : ℕ) :
    Fintype (GadgetVert G α β) := by
  classical
  exact Fintype.ofEquiv _ (gadgetVertEquiv G α β).symm
lemma card_gadgetVert_even {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α β : ℕ) (hdeg : ∀ v : Fin N, G.degree v ≤ α + β) :
    Even (Fintype.card (GadgetVert G α β)) := by
  classical
  rw [Fintype.card_congr (gadgetVertEquiv G α β)]
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
  have hhalf : ∑ u : Fin N, Fintype.card {v : Fin N // G.Adj u v} = 2 * G.edgeFinset.card := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [← G.card_neighborFinset_eq_degree u]
    have h1 : Fintype.card {v : Fin N // G.Adj u v} = (G.neighborFinset u).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ?_
      exact
        { toFun := fun ⟨v, hv⟩ => ⟨v, (mem_neighborFinset G u v).mpr hv⟩
          invFun := fun ⟨v, hv⟩ => ⟨v, (mem_neighborFinset G u v).mp hv⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    exact h1
  have hcore : (∑ v : Fin N, (G.degree v - β)) + (∑ v : Fin N, (α - (G.degree v - β))) = α * N := by
    rw [← Finset.sum_add_distrib]
    calc ∑ v : Fin N, ((G.degree v - β) + (α - (G.degree v - β)))
        = ∑ _v : Fin N, α := Finset.sum_congr rfl (fun v _ => by have := hdeg v; omega)
      _ = α * N := by simp [mul_comm]
  rw [hhalf]
  by_cases hodd : Odd (α * N)
  · have hplift : Fintype.card (PLift (Odd (α * N))) = 1 := by
      have : Unique (PLift (Odd (α * N))) := ⟨⟨⟨hodd⟩⟩, fun ⟨_⟩ => rfl⟩
      exact Fintype.card_unique
    rw [hplift]
    rcases hodd with ⟨k, hk⟩
    exact ⟨G.edgeFinset.card + k + 1, by omega⟩
  · have hplift : Fintype.card (PLift (Odd (α * N))) = 0 := by
      have : IsEmpty (PLift (Odd (α * N))) := ⟨fun ⟨h⟩ => hodd h⟩
      exact Fintype.card_eq_zero
    rw [hplift]
    rw [Nat.not_odd_iff_even] at hodd
    rcases hodd with ⟨k, hk⟩
    exact ⟨G.edgeFinset.card + k, by omega⟩
def gadgetAdj {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (α β : ℕ) :
    GadgetVert G α β → GadgetVert G α β → Prop
  | .half u v _, .half u' v' _ => u' = v ∧ v' = u
  | .half u _ _, .must v _ => u = v
  | .must v _, .half u _ _ => u = v
  | .half u _ _, .flex v _ => u = v
  | .flex v _, .half u _ _ => u = v
  | .flex u j₁, .flex v j₂ => ¬ (u = v ∧ HEq j₁ j₂)
  | .flex _ _, .parity _ => True
  | .parity _, .flex _ _ => True
  | _, _ => False
def gadgetGraph {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (α β : ℕ) :
    SimpleGraph (GadgetVert G α β) where
  Adj := gadgetAdj G α β
  symm := ⟨by
    intro x y h
    cases x <;> cases y <;> simp only [gadgetAdj] at h ⊢
    · exact ⟨h.2.symm, h.1.symm⟩
    · exact h
    · exact h
    · exact h
    · exact h
    · intro ⟨h1, h2⟩; exact h ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨by
    intro x h
    cases x <;> simp only [gadgetAdj] at h
    · exact G.ne_of_adj ‹_› h.1
    · exact h ⟨trivial, HEq.rfl⟩⟩
noncomputable def coreFinset {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α β : ℕ) (v : Fin N) : Finset (GadgetVert G α β) := by
  classical
  exact (Finset.univ.image (GadgetVert.must (G := G) (α := α) (β := β) v)) ∪
    (Finset.univ.image (GadgetVert.flex (G := G) (α := α) (β := β) v))
lemma card_coreFinset {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α β : ℕ) (hdeg : ∀ v : Fin N, G.degree v ≤ α + β) (v : Fin N) :
    (coreFinset G α β v).card = α := by
  classical
  unfold coreFinset
  have hdisj : Disjoint (Finset.univ.image (GadgetVert.must (G := G) (α := α) (β := β) v))
      (Finset.univ.image (GadgetVert.flex (G := G) (α := α) (β := β) v)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨j, _, h⟩
    cases h
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun i₁ i₂ h => by injection h),
    Finset.card_image_of_injective _ (fun j₁ j₂ h => by injection h)]
  simp only [Finset.card_univ, Fintype.card_fin]
  have := hdeg v
  omega
theorem hasABColoring_of_perfectMatching {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α β : ℕ) (hdeg : ∀ v : Fin N, G.degree v ≤ α + β)
    (M : (gadgetGraph G α β).Subgraph) (hM : M.IsPerfectMatching) :
    HasABColoring G α β := by
  classical
  let R : SimpleGraph (Fin N) :=
    { Adj := fun u v => ∃ h : G.Adj u v, ¬ M.Adj (.half u v h) (.half v u h.symm)
      symm := ⟨fun u v ⟨h, hnot⟩ => ⟨h.symm, fun h' => hnot h'.symm⟩⟩
      loopless := ⟨fun u ⟨h, _⟩ => G.loopless.irrefl u h⟩ }
  have hRle : R ≤ G := fun _ _ ⟨h, _⟩ => h
  have hRdeg : ∀ v : Fin N, R.degree v ≤ α := by
    intro v
    have hpartner : ∀ w : {x : Fin N // x ∈ R.neighborFinset v},
        ∃ y ∈ coreFinset G α β v, M.Adj (.half v w.1 ((mem_neighborFinset R v w.1).mp w.2).1) y := by
      rintro ⟨w, hw⟩
      have hRw : R.Adj v w := (mem_neighborFinset R v w).mp hw
      obtain ⟨y, hy, _⟩ := hM.1 (hM.2 (.half v w hRw.1))
      have hadj : (gadgetGraph G α β).Adj (.half v w hRw.1) y := hy.adj_sub
      cases y with
      | half u' w' h' =>
        simp only [gadgetGraph, gadgetAdj] at hadj
        rcases hadj with ⟨rfl, rfl⟩
        exact absurd hy hRw.2
      | must u' i =>
        simp only [gadgetGraph, gadgetAdj] at hadj
        subst hadj
        exact ⟨.must v i, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩), hy⟩
      | flex u' j =>
        simp only [gadgetGraph, gadgetAdj] at hadj
        subst hadj
        exact ⟨.flex v j, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩), hy⟩
      | parity h' =>
        simp [gadgetGraph, gadgetAdj] at hadj
    choose py hpy_mem hpy_M using hpartner
    have hpy_inj : Function.Injective py := by
      intro w₁ w₂ heq
      have h1 := hpy_M w₁
      have h2 := heq ▸ hpy_M w₂
      have hhalf := hM.1.eq_of_adj_right h1 h2
      apply Subtype.ext
      injection hhalf
    calc R.degree v = (R.neighborFinset v).card := rfl
      _ = Fintype.card {x : Fin N // x ∈ R.neighborFinset v} := (Fintype.card_coe _).symm
      _ = (Finset.univ.image py).card := by
            rw [Finset.card_image_of_injective _ hpy_inj, Finset.card_univ]
      _ ≤ (coreFinset G α β v).card := Finset.card_le_card (fun y hy => by
            rcases Finset.mem_image.mp hy with ⟨w, _, rfl⟩; exact hpy_mem w)
      _ = α := card_coreFinset G α β hdeg v
  have hBdeg : ∀ v : Fin N, (G \ R).degree v ≤ β := by
    intro v
    have hpart : (G \ R).degree v + R.degree v = G.degree v := by
      have hdisj : Disjoint ((G \ R).neighborFinset v) (R.neighborFinset v) := by
        rw [Finset.disjoint_left]
        intro w h1 h2; rw [mem_neighborFinset] at h1 h2; exact h1.2 h2
      have hunion : (G \ R).neighborFinset v ∪ R.neighborFinset v = G.neighborFinset v := by
        ext w; simp only [Finset.mem_union, mem_neighborFinset, sdiff_adj]
        constructor
        · rintro (⟨hG, _⟩ | hR); exact hG; exact hRle hR
        · intro hG; by_cases hR : R.Adj v w; exact Or.inr hR; exact Or.inl ⟨hG, hR⟩
      rw [← G.card_neighborFinset_eq_degree v, ← hunion, Finset.card_union_of_disjoint hdisj]; rfl
    have hmatch_must : ∀ i : Fin (G.degree v - β), ∃ w : Fin N,
        ∃ h : G.Adj v w, M.Adj (.must v i) (.half v w h) := by
      intro i
      obtain ⟨y, hy, _⟩ := hM.1 (hM.2 (.must v i))
      have hadj : (gadgetGraph G α β).Adj (.must v i) y := hy.adj_sub
      cases y with
      | half u w h =>
        simp only [gadgetGraph, gadgetAdj] at hadj
        subst hadj
        exact ⟨w, h, hy⟩
      | must _ _ => simp [gadgetGraph, gadgetAdj] at hadj
      | flex _ _ => simp [gadgetGraph, gadgetAdj] at hadj
      | parity _ => simp [gadgetGraph, gadgetAdj] at hadj
    choose fw hfw_adj hfw_M using hmatch_must
    have hfw_in : ∀ i : Fin (G.degree v - β), fw i ∈ R.neighborFinset v := by
      intro i
      rw [mem_neighborFinset]
      refine ⟨hfw_adj i, fun hMhalf => ?_⟩
      have h1 : (GadgetVert.must (G := G) (α := α) (β := β) v i) = .half (fw i) v (hfw_adj i).symm :=
        hM.1.eq_of_adj_left (hfw_M i).symm hMhalf
      cases h1
    have hfw_inj : Function.Injective fw := by
      intro i₁ i₂ heq
      have h1 : GadgetVert.half (G := G) (α := α) (β := β) v (fw i₁) (hfw_adj i₁) =
          .half v (fw i₂) (hfw_adj i₂) := by congr 1
      have h2 : GadgetVert.must (G := G) (α := α) (β := β) v i₁ = .must v i₂ :=
        hM.1.eq_of_adj_right (hfw_M i₁) (h1 ▸ hfw_M i₂)
      injection h2
    have hRge : G.degree v - β ≤ R.degree v := by
      calc G.degree v - β = (Finset.univ : Finset (Fin (G.degree v - β))).card := by simp
        _ = (Finset.univ.image fw).card := (Finset.card_image_of_injective _ hfw_inj).symm
        _ ≤ (R.neighborFinset v).card := Finset.card_le_card (fun w hw => by
            rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩; exact hfw_in i)
        _ = R.degree v := rfl
    omega
  refine ⟨R, hRle, ?_, ?_⟩
  · intro _ v; convert hRdeg v
  · intro _ v; convert hBdeg v
end TutteGadget
end Erdos561
end Mod7
