import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

-- Adapted from aminouahchiao-lab/erdos757-eight-fifteenths (commit c7e4f6785ac09c1636f9aaa63546f5990e16d8a7).
-- Licensed under the Apache License, Version 2.0.
-- Includes progression-hypergraph lemmas adapted from kyleglsn22-spec/Erdos757-palomar (Apache-2.0)
-- and hypergraph definitions following open-problems-lab (Apache-2.0).
-- Ported to v4.36.0 with helper tactic inlined for clean-room verification.

/-!
# Erdős problem #757: `8/15 ≤ c` (proof)

Proof of the statement in `Challenge`. The file has three parts.

1. Namespace `E757`: Theorem 1 of A. Ouahchi, *Sidon subsets of (4,5)-sets: the constant is
   at least 8/15* (2026): every linear, 3-uniform, `F₇`-free hypergraph has
   `15τ ≤ 3n + 4m + 2c` (`E757.main_ineq`), proved by a minimal-counterexample argument, and the
   corollary `E757.small_transversal`. The hypergraph definitions `verts`, `IsL3`,
   `IsTransversal`, `deg`, `F7Free` follow open-problems-lab (`Lab/HenningYeo/Basic.lean`,
   Apache-2.0).
2. The progression hypergraph of a `(4,5)`-set (Ma–Tang): it is linear, `F₇`-free and sparse,
   and progression-free subsets are Sidon. These lemmas are copied, with the hypergraph notions
   replaced by those of part 1, from kyleglsn22-spec/Erdos757-palomar (C. Gilson), commit
   `0e256b516bda5c2f4c2b18f5b81cbc39dfc8e7c8`, files `OPL/Erdos757/LowerBound.lean`, `EightN.lean` and
   `ConjectureA.lean` (Apache-2.0).
3. The definitions of the Challenge, repeated verbatim, and the theorem
   `Erdos757EightFifteenths.eight_fifteenths_le_sSup`.
-/


/-!
# Shared header: the 8/15 bound for Erdős #757

Target (Theorem 1 of the paper): every linear, 3-uniform, F₇-free hypergraph has
15τ ≤ 3n + 4m + 2c, i.e. `0 ≤ phi E`.

`verts`, `IsL3`, `IsTransversal`, `deg`, `del` and `F7Free` are copied from
open-problems-lab `Lab/HenningYeo/Basic.lean`, and `tau` from `Lab/Erdos757/EdgeDrop.lean`
(Apache-2.0), so the last step can reuse that lab's formal facts about progression hypergraphs.
-/

namespace E757

variable {α : Type*} [DecidableEq α]

/-- The vertex set: the union of the edges (vertices in no edge are ignored). -/
def verts (E : Finset (Finset α)) : Finset α := E.biUnion id

/-- 3-uniform and linear: every edge has 3 vertices, and two edges share at most one. -/
structure IsL3 (E : Finset (Finset α)) : Prop where
  card3 : ∀ e ∈ E, e.card = 3
  linear : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1

/-- `T` meets every edge. -/
def IsTransversal (E : Finset (Finset α)) (T : Finset α) : Prop :=
  ∀ e ∈ E, (e ∩ T).Nonempty

/-- Degree of a vertex: the number of edges containing it. -/
def deg (E : Finset (Finset α)) (x : α) : ℕ := (E.filter (x ∈ ·)).card

/-- `H - X`: delete the vertices in `X` and every edge meeting `X`. -/
def del (E : Finset (Finset α)) (X : Finset α) : Finset (Finset α) :=
  E.filter (fun e => Disjoint e X)

/-- No copy of `F₇` (edges 012, 034, 056, 135, 246 on seven distinct vertices). -/
def F7Free (E : Finset (Finset α)) : Prop :=
  ∀ g : Fin 7 → α, Function.Injective g →
    ¬ (({g 0, g 1, g 2} : Finset α) ∈ E ∧ ({g 0, g 3, g 4} : Finset α) ∈ E ∧
      ({g 0, g 5, g 6} : Finset α) ∈ E ∧ ({g 1, g 3, g 5} : Finset α) ∈ E ∧
      ({g 2, g 4, g 6} : Finset α) ∈ E)

/-- The transversal number `τ`. -/
noncomputable def tau (E : Finset (Finset α)) : ℕ :=
  sInf {k | ∃ T : Finset α, IsTransversal E T ∧ T.card = k}

/-- A `τ`-set: a transversal with exactly `τ` elements. -/
def IsTauSet (E : Finset (Finset α)) (T : Finset α) : Prop :=
  IsTransversal E T ∧ T.card = tau E

/-- Two different vertices are adjacent when some edge contains both. -/
def adjGraph (E : Finset (Finset α)) : SimpleGraph α :=
  SimpleGraph.fromRel (fun x y => ∃ e ∈ E, x ∈ e ∧ y ∈ e)

/-- `c`: the number of components. Only vertices in some edge count. -/
noncomputable def ncomp (E : Finset (Finset α)) : ℕ :=
  ((adjGraph E).connectedComponentMk '' (↑(verts E) : Set α)).ncard

/-- The class `𝒜`: linear, 3-uniform and `F₇`-free. -/
def InA (E : Finset (Finset α)) : Prop := IsL3 E ∧ F7Free E

/-- `φ = 3n + 4m + 2c − 15τ`. Theorem 1 says `0 ≤ φ` on `𝒜`. -/
noncomputable def phi (E : Finset (Finset α)) : ℤ :=
  3 * ((verts E).card : ℤ) + 4 * (E.card : ℤ) + 2 * (ncomp E : ℤ) - 15 * (tau E : ℤ)

/- Final target (for reference only, not for a single session):
theorem main [Infinite α] (E : Finset (Finset α)) (hE : InA E) : 0 ≤ phi E -/

theorem tau_le_card {E : Finset (Finset α)} {T : Finset α} (hT : IsTransversal E T) :
    tau E ≤ T.card := by
  unfold tau
  exact Nat.sInf_le ⟨T, hT, rfl⟩

theorem exists_tauSet {E : Finset (Finset α)} (hne : ∀ e ∈ E, e.Nonempty) :
    ∃ T : Finset α, IsTauSet E T ∧ T ⊆ verts E := by
  have hv : IsTransversal E (verts E) := by
    intro e he
    obtain ⟨x, hx⟩ := hne e he
    exact ⟨x, Finset.mem_inter.mpr ⟨hx, Finset.mem_biUnion.mpr ⟨e, he, hx⟩⟩⟩
  have hs : {k | ∃ T : Finset α, IsTransversal E T ∧ T.card = k}.Nonempty :=
    ⟨(verts E).card, ⟨verts E, hv, rfl⟩⟩
  have hm : tau E ∈ {k | ∃ T : Finset α, IsTransversal E T ∧ T.card = k} := by
    unfold tau
    exact Nat.sInf_mem hs
  rcases hm with ⟨T, hT, hcard⟩
  let U := T ∩ verts E
  have hU : IsTransversal E U := by
    intro e he
    obtain ⟨x, hx⟩ := hT e he
    have hx' : x ∈ e ∧ x ∈ T := Finset.mem_inter.mp hx
    exact ⟨x, Finset.mem_inter.mpr ⟨hx'.1,
      Finset.mem_inter.mpr ⟨hx'.2, Finset.mem_biUnion.mpr ⟨e, he, hx'.1⟩⟩⟩⟩
  have hU_le : U.card ≤ tau E := by
    calc
      U.card ≤ T.card := Finset.card_le_card Finset.inter_subset_left
      _ = tau E := hcard
  have htau_le : tau E ≤ U.card := tau_le_card hU
  have hEq : U.card = tau E := Nat.le_antisymm hU_le htau_le
  refine ⟨U, ?_, Finset.inter_subset_right⟩
  exact ⟨hU, hEq⟩

theorem tau_mono {E F : Finset (Finset α)} (hne : ∀ e ∈ E, e.Nonempty) (hFE : F ⊆ E) :
    tau F ≤ tau E := by
  obtain ⟨T, hT, hTv⟩ := exists_tauSet hne
  have hTF : IsTransversal F T := by
    intro e he
    exact hT.1 e (hFE he)
  calc
    tau F ≤ T.card := tau_le_card hTF
    _ = tau E := hT.2

lemma mem_verts_of_mem {E : Finset (Finset α)} {e : Finset α} (he : e ∈ E)
    {x : α} (hx : x ∈ e) : x ∈ verts E := by
  exact Finset.mem_biUnion.mpr ⟨e, he, hx⟩

theorem tau_union_of_disjoint {E F : Finset (Finset α)}
    (hE : ∀ e ∈ E, e.Nonempty) (hF : ∀ e ∈ F, e.Nonempty)
    (hdisj : Disjoint (verts E) (verts F)) :
    tau (E ∪ F) = tau E + tau F := by
  obtain ⟨TE, hTE, hTEv⟩ := exists_tauSet hE
  obtain ⟨TF, hTF, hTFv⟩ := exists_tauSet hF
  let T := TE ∪ TF
  have hdisjT : Disjoint TE TF := by
    refine Finset.disjoint_left.mpr ?_
    intro x hxE hxF
    exact (Finset.disjoint_left.mp hdisj) (hTEv hxE) (hTFv hxF)
  have hTtrans : IsTransversal (E ∪ F) T := by
    intro e he
    rcases Finset.mem_union.mp he with heE | heF
    · obtain ⟨x, hx⟩ := hTE.1 e heE
      have hx' : x ∈ e ∧ x ∈ TE := Finset.mem_inter.mp hx
      exact ⟨x, Finset.mem_inter.mpr ⟨hx'.1, Finset.mem_union.mpr (Or.inl hx'.2)⟩⟩
    · obtain ⟨x, hx⟩ := hTF.1 e heF
      have hx' : x ∈ e ∧ x ∈ TF := Finset.mem_inter.mp hx
      exact ⟨x, Finset.mem_inter.mpr ⟨hx'.1, Finset.mem_union.mpr (Or.inr hx'.2)⟩⟩
  have hTcard : T.card = tau E + tau F := by
    dsimp [T]
    rw [Finset.card_union_of_disjoint hdisjT, hTE.2, hTF.2]
  have hupper : tau (E ∪ F) ≤ tau E + tau F := by
    calc
      tau (E ∪ F) ≤ T.card := tau_le_card hTtrans
      _ = tau E + tau F := hTcard
  have hne_union : ∀ e ∈ E ∪ F, e.Nonempty := by
    intro e he
    rcases Finset.mem_union.mp he with heE | heF
    · exact hE e heE
    · exact hF e heF
  obtain ⟨U, hU, _⟩ := exists_tauSet hne_union
  let A := U ∩ verts E
  let B := U ∩ verts F
  have hAtrans : IsTransversal E A := by
    intro e he
    obtain ⟨x, hx⟩ := hU.1 e (Finset.mem_union.mpr (Or.inl he))
    have hx' : x ∈ e ∧ x ∈ U := Finset.mem_inter.mp hx
    exact ⟨x, Finset.mem_inter.mpr ⟨hx'.1,
      Finset.mem_inter.mpr ⟨hx'.2, mem_verts_of_mem he hx'.1⟩⟩⟩
  have hBtrans : IsTransversal F B := by
    intro e he
    obtain ⟨x, hx⟩ := hU.1 e (Finset.mem_union.mpr (Or.inr he))
    have hx' : x ∈ e ∧ x ∈ U := Finset.mem_inter.mp hx
    exact ⟨x, Finset.mem_inter.mpr ⟨hx'.1,
      Finset.mem_inter.mpr ⟨hx'.2, mem_verts_of_mem he hx'.1⟩⟩⟩
  have hdisjAB : Disjoint A B := by
    refine Finset.disjoint_left.mpr ?_
    intro x hxA hxB
    have hxA' : x ∈ U ∧ x ∈ verts E := Finset.mem_inter.mp hxA
    have hxB' : x ∈ U ∧ x ∈ verts F := Finset.mem_inter.mp hxB
    exact (Finset.disjoint_left.mp hdisj) hxA'.2 hxB'.2
  have hsub : A ∪ B ⊆ U := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxA | hxB
    · exact (Finset.mem_inter.mp hxA).1
    · exact (Finset.mem_inter.mp hxB).1
  have hcardAB : A.card + B.card ≤ U.card := by
    calc
      A.card + B.card = (A ∪ B).card := by
        rw [Finset.card_union_of_disjoint hdisjAB]
      _ ≤ U.card := Finset.card_le_card hsub
  have hlower : tau E + tau F ≤ tau (E ∪ F) := by
    calc
      tau E + tau F ≤ A.card + B.card :=
        Nat.add_le_add (tau_le_card hAtrans) (tau_le_card hBtrans)
      _ ≤ U.card := hcardAB
      _ = tau (E ∪ F) := hU.2
  exact Nat.le_antisymm hupper hlower

lemma verts_union (E F : Finset (Finset α)) :
    verts (E ∪ F) = verts E ∪ verts F := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_biUnion.mp hx with ⟨e, he, hxe⟩
    rcases Finset.mem_union.mp he with heE | heF
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨e, heE, hxe⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨e, heF, hxe⟩))
  · intro hx
    rcases Finset.mem_union.mp hx with hxE | hxF
    · rcases Finset.mem_biUnion.mp hxE with ⟨e, he, hxe⟩
      exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_union.mpr (Or.inl he), hxe⟩
    · rcases Finset.mem_biUnion.mp hxF with ⟨e, he, hxe⟩
      exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_union.mpr (Or.inr he), hxe⟩

lemma adj_mem_verts {E : Finset (Finset α)} {x y : α}
    (hxy : (adjGraph E).Adj x y) : y ∈ verts E := by
  have h' : x ≠ y ∧
      ((∃ e ∈ E, x ∈ e ∧ y ∈ e) ∨ (∃ e ∈ E, y ∈ e ∧ x ∈ e)) := by
    simpa only [adjGraph, SimpleGraph.fromRel_adj] using hxy
  rcases h'.2 with hxy | hyx
  · rcases hxy with ⟨e, he, hxe, hye⟩
    exact mem_verts_of_mem he hye
  · rcases hyx with ⟨e, he, hye, hxe⟩
    exact mem_verts_of_mem he hye

lemma adj_union_to_E {E F : Finset (Finset α)} (hdisj : Disjoint (verts E) (verts F))
    {x y : α} (hx : x ∈ verts E) (hxy : (adjGraph (E ∪ F)).Adj x y) :
    (adjGraph E).Adj x y := by
  have h' : x ≠ y ∧
      ((∃ e ∈ E ∪ F, x ∈ e ∧ y ∈ e) ∨ (∃ e ∈ E ∪ F, y ∈ e ∧ x ∈ e)) := by
    simpa only [adjGraph, SimpleGraph.fromRel_adj] using hxy
  rcases h' with ⟨hne, hxy | hyx⟩
  · rcases hxy with ⟨e, he, hxe, hye⟩
    rcases Finset.mem_union.mp he with heE | heF
    · have h'' : x ≠ y ∧
          ((∃ e ∈ E, x ∈ e ∧ y ∈ e) ∨ (∃ e ∈ E, y ∈ e ∧ x ∈ e)) :=
        ⟨hne, Or.inl ⟨e, heE, hxe, hye⟩⟩
      simpa only [adjGraph, SimpleGraph.fromRel_adj] using h''
    · have hxf : x ∈ verts F := mem_verts_of_mem heF hxe
      exact False.elim ((Finset.disjoint_left.mp hdisj) hx hxf)
  · rcases hyx with ⟨e, he, hye, hxe⟩
    rcases Finset.mem_union.mp he with heE | heF
    · have h'' : x ≠ y ∧
          ((∃ e ∈ E, x ∈ e ∧ y ∈ e) ∨ (∃ e ∈ E, y ∈ e ∧ x ∈ e)) :=
        ⟨hne, Or.inr ⟨e, heE, hye, hxe⟩⟩
      simpa only [adjGraph, SimpleGraph.fromRel_adj] using h''
    · have hxf : x ∈ verts F := mem_verts_of_mem heF hxe
      exact False.elim ((Finset.disjoint_left.mp hdisj) hx hxf)

lemma adj_E_to_union {E F : Finset (Finset α)} {x y : α}
    (hxy : (adjGraph E).Adj x y) : (adjGraph (E ∪ F)).Adj x y := by
  have h' : x ≠ y ∧
      ((∃ e ∈ E, x ∈ e ∧ y ∈ e) ∨ (∃ e ∈ E, y ∈ e ∧ x ∈ e)) := by
    simpa only [adjGraph, SimpleGraph.fromRel_adj] using hxy
  rcases h' with ⟨hne, hxy | hyx⟩
  · rcases hxy with ⟨e, he, hxe, hye⟩
    have h'' : x ≠ y ∧
        ((∃ e ∈ E ∪ F, x ∈ e ∧ y ∈ e) ∨ (∃ e ∈ E ∪ F, y ∈ e ∧ x ∈ e)) :=
      ⟨hne, Or.inl ⟨e, Finset.mem_union.mpr (Or.inl he), hxe, hye⟩⟩
    simpa only [adjGraph, SimpleGraph.fromRel_adj] using h''
  · rcases hyx with ⟨e, he, hye, hxe⟩
    have h'' : x ≠ y ∧
        ((∃ e ∈ E ∪ F, x ∈ e ∧ y ∈ e) ∨ (∃ e ∈ E ∪ F, y ∈ e ∧ x ∈ e)) :=
      ⟨hne, Or.inr ⟨e, Finset.mem_union.mpr (Or.inl he), hye, hxe⟩⟩
    simpa only [adjGraph, SimpleGraph.fromRel_adj] using h''

lemma reachable_mem_verts {E : Finset (Finset α)} {x y : α}
    (hxy : (adjGraph E).Reachable x y) (hx : x ∈ verts E) : y ∈ verts E := by
  rcases hxy with ⟨p⟩
  induction p with
  | nil => exact hx
  | cons hadj p ih =>
      exact ih (adj_mem_verts hadj)

lemma reachable_union_to_E {E F : Finset (Finset α)}
    (hdisj : Disjoint (verts E) (verts F)) {x y : α} (hx : x ∈ verts E)
    (hxy : (adjGraph (E ∪ F)).Reachable x y) : (adjGraph E).Reachable x y := by
  rcases hxy with ⟨p⟩
  induction p with
  | nil => exact ⟨SimpleGraph.Walk.nil⟩
  | cons hadj p ih =>
      have hadjE := adj_union_to_E hdisj hx hadj
      have hv := adj_mem_verts hadjE
      rcases ih hv with ⟨q⟩
      exact ⟨SimpleGraph.Walk.cons hadjE q⟩

lemma reachable_E_to_union {E F : Finset (Finset α)} {x y : α}
    (hxy : (adjGraph E).Reachable x y) : (adjGraph (E ∪ F)).Reachable x y := by
  rcases hxy with ⟨p⟩
  induction p with
  | nil => exact ⟨SimpleGraph.Walk.nil⟩
  | cons hadj p ih =>
      rcases ih with ⟨q⟩
      exact ⟨SimpleGraph.Walk.cons (adj_E_to_union hadj) q⟩

lemma component_image_ncard_left {E F : Finset (Finset α)}
    (hdisj : Disjoint (verts E) (verts F)) :
    ((adjGraph (E ∪ F)).connectedComponentMk '' (↑(verts E) : Set α)).ncard =
      ((adjGraph E).connectedComponentMk '' (↑(verts E) : Set α)).ncard := by
  let G := adjGraph (E ∪ F)
  let H := adjGraph E
  let s : Set H.ConnectedComponent := H.connectedComponentMk '' (↑(verts E) : Set α)
  let t : Set G.ConnectedComponent := G.connectedComponentMk '' (↑(verts E) : Set α)
  let rep : (c : H.ConnectedComponent) → c ∈ s → α := fun c hc =>
    Classical.choose (show ∃ x, x ∈ (↑(verts E) : Set α) ∧ H.connectedComponentMk x = c from by
      change c ∈ H.connectedComponentMk '' (↑(verts E) : Set α) at hc
      exact hc)
  let f : (c : H.ConnectedComponent) → c ∈ s → G.ConnectedComponent :=
    fun c hc => G.connectedComponentMk (rep c hc)
  have hrep : ∀ c (hc : c ∈ s),
      rep c hc ∈ (↑(verts E) : Set α) ∧ H.connectedComponentMk (rep c hc) = c := by
    intro c hc
    exact Classical.choose_spec (show ∃ x, x ∈ (↑(verts E) : Set α) ∧ H.connectedComponentMk x = c from by
      change c ∈ H.connectedComponentMk '' (↑(verts E) : Set α) at hc
      exact hc)
  have hfmem : ∀ c (hc : c ∈ s), f c hc ∈ t := by
    intro c hc
    exact ⟨rep c hc, (hrep c hc).1, rfl⟩
  have hfinj : ∀ a b (ha : a ∈ s) (hb : b ∈ s), f a ha = f b hb → a = b := by
    intro a b ha hb hab
    have ⟨hxa, hca⟩ := hrep a ha
    have ⟨hxb, hcb⟩ := hrep b hb
    have hr : G.Reachable (rep a ha) (rep b hb) :=
      SimpleGraph.ConnectedComponent.eq.mp hab
    have hrE : H.Reachable (rep a ha) (rep b hb) := reachable_union_to_E hdisj hxa hr
    have hEq : H.connectedComponentMk (rep a ha) = H.connectedComponentMk (rep b hb) :=
      SimpleGraph.ConnectedComponent.eq.mpr hrE
    calc
      a = H.connectedComponentMk (rep a ha) := hca.symm
      _ = H.connectedComponentMk (rep b hb) := hEq
      _ = b := hcb
  have hfsurj : ∀ b, b ∈ t → ∃ a, ∃ ha : a ∈ s, f a ha = b := by
    intro b hb
    change ∃ x, x ∈ (↑(verts E) : Set α) ∧ G.connectedComponentMk x = b at hb
    rcases hb with ⟨x, hx, hxb⟩
    let a := H.connectedComponentMk x
    have ha : a ∈ s := ⟨x, hx, rfl⟩
    refine ⟨a, ha, ?_⟩
    have ⟨hx', hxa⟩ := hrep a ha
    have hclass : H.connectedComponentMk (rep a ha) = H.connectedComponentMk x := by
      calc
        H.connectedComponentMk (rep a ha) = a := hxa
        _ = H.connectedComponentMk x := rfl
    have hr : H.Reachable (rep a ha) x := SimpleGraph.ConnectedComponent.eq.mp hclass
    have hr' : G.Reachable (rep a ha) x := reachable_E_to_union hr
    have hcomp : G.connectedComponentMk (rep a ha) = G.connectedComponentMk x :=
      SimpleGraph.ConnectedComponent.eq.mpr hr'
    calc
      f a ha = G.connectedComponentMk (rep a ha) := rfl
      _ = G.connectedComponentMk x := hcomp
      _ = b := hxb
  change t.ncard = s.ncard
  exact (Set.ncard_congr f hfmem hfinj hfsurj).symm

theorem ncomp_union_of_disjoint {E F : Finset (Finset α)}
    (hdisj : Disjoint (verts E) (verts F)) :
    ncomp (E ∪ F) = ncomp E + ncomp F := by
  let G := adjGraph (E ∪ F)
  let sE : Set G.ConnectedComponent := G.connectedComponentMk '' (↑(verts E) : Set α)
  let sF : Set G.ConnectedComponent := G.connectedComponentMk '' (↑(verts F) : Set α)
  have hverts : verts (E ∪ F) = verts E ∪ verts F := verts_union E F
  have hdecomp : G.connectedComponentMk '' (↑(verts (E ∪ F)) : Set α) = sE ∪ sF := by
    rw [hverts]
    simp only [Finset.coe_union, Set.image_union, sE, sF]
  have hdisjComp : Disjoint sE sF := by
    refine Set.disjoint_left.mpr ?_
    intro c hcE hcF
    change ∃ x, x ∈ (↑(verts E) : Set α) ∧ G.connectedComponentMk x = c at hcE
    change ∃ y, y ∈ (↑(verts F) : Set α) ∧ G.connectedComponentMk y = c at hcF
    rcases hcE with ⟨x, hx, hxc⟩
    rcases hcF with ⟨y, hy, hyc⟩
    have hclass : G.connectedComponentMk x = G.connectedComponentMk y := hxc.trans hyc.symm
    have hreach : G.Reachable x y := SimpleGraph.ConnectedComponent.eq.mp hclass
    have hreachE : (adjGraph E).Reachable x y := reachable_union_to_E hdisj hx hreach
    have hyE : y ∈ verts E := reachable_mem_verts hreachE hx
    exact (Finset.disjoint_left.mp hdisj) hyE hy
  have hcountE := component_image_ncard_left (E := E) (F := F) hdisj
  have hdisjFE : Disjoint (verts F) (verts E) := hdisj.symm
  have hcountF0 := component_image_ncard_left (E := F) (F := E) hdisjFE
  have hgraph : adjGraph (F ∪ E) = G := by
    dsimp [G]
    rw [Finset.union_comm]
  rw [hgraph] at hcountF0
  unfold ncomp
  rw [hdecomp, Set.ncard_union_eq hdisjComp, hcountE, ← hcountF0]

theorem phi_singleton {e : Finset α} (he : e.card = 3) :
    phi ({e} : Finset (Finset α)) = 0 := by
  have hverts : verts ({e} : Finset (Finset α)) = e := by
    simp [verts]
  have he_nonempty : e.Nonempty := by
    apply Finset.card_pos.mp
    omega
  obtain ⟨x, hx⟩ := he_nonempty
  have htrans : IsTransversal ({e} : Finset (Finset α)) ({x} : Finset α) := by
    intro f hf
    have hfe : f = e := Finset.mem_singleton.mp hf
    subst f
    exact ⟨x, Finset.mem_inter.mpr ⟨hx, Finset.mem_singleton.mpr rfl⟩⟩
  have htau_upper : tau ({e} : Finset (Finset α)) ≤ 1 := by
    unfold tau
    exact Nat.sInf_le ⟨{x}, htrans, by simp⟩
  have hs : {k | ∃ T : Finset α, IsTransversal ({e} : Finset (Finset α)) T ∧ T.card = k}.Nonempty :=
    ⟨1, ⟨{x}, htrans, by simp⟩⟩
  have hmem : tau ({e} : Finset (Finset α)) ∈
      {k | ∃ T : Finset α, IsTransversal ({e} : Finset (Finset α)) T ∧ T.card = k} := by
    unfold tau
    exact Nat.sInf_mem hs
  rcases hmem with ⟨T, hT, hTcard⟩
  have hT_nonempty : T.Nonempty := by
    obtain ⟨y, hy⟩ := hT e (by simp)
    exact ⟨y, (Finset.mem_inter.mp hy).2⟩
  have htau_lower : 1 ≤ tau ({e} : Finset (Finset α)) := by
    rw [← hTcard]
    have hp : 0 < T.card := Finset.card_pos.mpr hT_nonempty
    omega
  have htau : tau ({e} : Finset (Finset α)) = 1 := Nat.le_antisymm htau_upper htau_lower
  have hncomp : ncomp ({e} : Finset (Finset α)) = 1 := by
    rw [ncomp, hverts]
    have himage :
        (adjGraph ({e} : Finset (Finset α))).connectedComponentMk '' (↑e : Set α) =
          { (adjGraph ({e} : Finset (Finset α))).connectedComponentMk x } := by
      ext z
      constructor
      · intro hz
        change ∃ y, y ∈ (↑e : Set α) ∧
          (adjGraph ({e} : Finset (Finset α))).connectedComponentMk y = z at hz
        rcases hz with ⟨y, hy, hzy⟩
        subst z
        apply Set.mem_singleton_iff.mpr
        by_cases hyx : y = x
        · subst y
          rfl
        · have hadj : (adjGraph ({e} : Finset (Finset α))).Adj y x := by
            have hrel : y ≠ x ∧
                ((∃ f ∈ ({e} : Finset (Finset α)), y ∈ f ∧ x ∈ f) ∨
                  (∃ f ∈ ({e} : Finset (Finset α)), x ∈ f ∧ y ∈ f)) :=
              ⟨hyx, Or.inl ⟨e, by simp, hy, hx⟩⟩
            simpa only [adjGraph, SimpleGraph.fromRel_adj] using hrel
          have hreach : (adjGraph ({e} : Finset (Finset α))).Reachable y x :=
            ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil⟩
          exact SimpleGraph.ConnectedComponent.eq.mpr hreach
      · intro hz
        have hz' := Set.mem_singleton_iff.mp hz
        subst z
        exact ⟨x, hx, rfl⟩
    rw [himage]
    simp
  have hverts_card : (verts ({e} : Finset (Finset α))).card = 3 := by
    rw [hverts]
    exact he
  have hedge_card : ({e} : Finset (Finset α)).card = 1 := Finset.card_singleton e
  unfold phi
  rw [hverts_card, hedge_card, hncomp, htau]
  norm_num

/-- The neighbours of `y`: the vertices other than `y` on edges through `y`. -/
def nbrs (E : Finset (Finset α)) (y : α) : Finset α :=
  ((E.filter (y ∈ ·)).biUnion id).erase y

theorem card_nbrs_le {E : Finset (Finset α)} (hE : IsL3 E) (y : α) :
    (nbrs E y).card ≤ 2 * deg E y := by
  let A := E.filter (y ∈ ·)
  have hsub : nbrs E y ⊆ A.biUnion (fun e => e.erase y) := by
    intro x hx
    rcases Finset.mem_erase.mp hx with ⟨hxy, hxA⟩
    rcases Finset.mem_biUnion.mp hxA with ⟨e, heA, hxe⟩
    exact Finset.mem_biUnion.mpr ⟨e, heA, Finset.mem_erase.mpr ⟨hxy, hxe⟩⟩
  calc
    (nbrs E y).card ≤ (A.biUnion (fun e => e.erase y)).card := Finset.card_le_card hsub
    _ ≤ ∑ e ∈ A, (e.erase y).card := Finset.card_biUnion_le
    _ ≤ ∑ e ∈ A, 2 := Finset.sum_le_sum fun e he => by
      have heE : e ∈ E := (Finset.mem_filter.mp he).1
      have hye : y ∈ e := (Finset.mem_filter.mp he).2
      have hcard : e.card = 3 := hE.card3 e heE
      simp [Finset.card_erase_of_mem hye, hcard]
    _ = 2 * deg E y := by
      simp [A, deg, Nat.mul_comm]

theorem card_eq_card_del_add_deg (E : Finset (Finset α)) (y : α) :
    E.card = (del E {y}).card + deg E y := by
  have hdel : del E {y} = E.filter (fun e => y ∉ e) := by
    ext e
    simp [del]
  let A := E.filter (fun e => y ∈ e)
  let B := E.filter (fun e => y ∉ e)
  have hdisj : Disjoint A B := by
    refine Finset.disjoint_left.mpr ?_
    intro e heA heB
    exact (Finset.mem_filter.mp heB).2 (Finset.mem_filter.mp heA).2
  have hunion : A ∪ B = E := by
    ext e
    by_cases hye : y ∈ e <;> simp [A, B, hye]
  have hsplit : E.card = A.card + B.card := by
    calc
      E.card = (A ∪ B).card := congrArg Finset.card hunion.symm
      _ = A.card + B.card := Finset.card_union_of_disjoint hdisj
  calc
    E.card = A.card + B.card := hsplit
    _ = (del E {y}).card + deg E y := by
      simp [A, B, deg, hdel, Nat.add_comm]

theorem card_verts_del {E : Finset (Finset α)} {y : α} (hy : y ∈ verts E) :
    (verts E).card =
      (verts (del E {y})).card + 1 + ((verts E \ verts (del E {y})).erase y).card := by
  let V := verts E
  let W := verts (del E {y})
  let D := V \ W
  have hsub : W ⊆ V := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨e, he, hxe⟩
    exact Finset.mem_biUnion.mpr ⟨e, (Finset.mem_filter.mp he).1, hxe⟩
  have hyW : y ∉ W := by
    intro hyW
    rcases Finset.mem_biUnion.mp hyW with ⟨e, he, hye⟩
    exact (Finset.disjoint_left.mp (Finset.mem_filter.mp he).2) hye (by simp)
  have hyD : y ∈ D := Finset.mem_sdiff.mpr ⟨hy, hyW⟩
  have hdisj : Disjoint W D := by
    refine Finset.disjoint_left.mpr ?_
    intro x hxW hxD
    exact (Finset.mem_sdiff.mp hxD).2 hxW
  have hunion : W ∪ D = V := by
    ext x
    simp only [Finset.mem_union, D, Finset.mem_sdiff]
    constructor
    · rintro (hxW | ⟨hxV, hxnotW⟩)
      · exact hsub hxW
      · exact hxV
    · intro hxV
      by_cases hxW : x ∈ W
      · exact Or.inl hxW
      · exact Or.inr ⟨hxV, hxW⟩
  have hcard : V.card = W.card + D.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hcardErase : D.card = 1 + (D.erase y).card := by
    have hpos : 0 < D.card := Finset.card_pos.mpr ⟨y, hyD⟩
    rw [Finset.card_erase_of_mem hyD]
    omega
  dsimp [V, W, D] at hcard hcardErase ⊢
  rw [hcard, hcardErase]
  omega

theorem lost_subset_nbrs (E : Finset (Finset α)) (y : α) :
    (verts E \ verts (del E {y})).erase y ⊆ nbrs E y := by
  intro x hx
  rcases Finset.mem_erase.mp hx with ⟨hxy, hxDiff⟩
  have hxE : x ∈ verts E := (Finset.mem_sdiff.mp hxDiff).1
  have hxNotDel : x ∉ verts (del E {y}) := (Finset.mem_sdiff.mp hxDiff).2
  rcases Finset.mem_biUnion.mp hxE with ⟨e, he, hxe⟩
  have hye : y ∈ e := by
    by_contra hny
    have heDisj : Disjoint e ({y} : Finset α) := by
      refine Finset.disjoint_left.mpr ?_
      intro z hz hzY
      have hzy : z = y := Finset.mem_singleton.mp hzY
      subst z
      exact hny hz
    have heDel : e ∈ del E {y} := Finset.mem_filter.mpr ⟨he, heDisj⟩
    exact hxNotDel (Finset.mem_biUnion.mpr ⟨e, heDel, hxe⟩)
  change x ∈ ((E.filter (y ∈ ·)).biUnion id).erase y
  exact Finset.mem_erase.mpr ⟨hxy, Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hye⟩, hxe⟩⟩

theorem one_le_deg {E : Finset (Finset α)} {y : α} (hy : y ∈ verts E) :
    1 ≤ deg E y := by
  rcases Finset.mem_biUnion.mp hy with ⟨e, he, hye⟩
  have hnonempty : (E.filter (y ∈ ·)).Nonempty :=
    ⟨e, Finset.mem_filter.mpr ⟨he, hye⟩⟩
  unfold deg
  have hp : 0 < (E.filter (y ∈ ·)).card := Finset.card_pos.mpr hnonempty
  omega

/-- A smallest counterexample: in the class `𝒜`, negative score, and every member of
`𝒜` with fewer edges has score at least `0`. -/
def MinCounter (E : Finset (Finset α)) : Prop :=
  InA E ∧ phi E < 0 ∧ ∀ K : Finset (Finset α), InA K → K.card < E.card → 0 ≤ phi K

theorem phi_union_of_disjoint {E F : Finset (Finset α)}
    (hE : ∀ e ∈ E, e.Nonempty) (hF : ∀ e ∈ F, e.Nonempty)
    (hdisj : Disjoint (verts E) (verts F)) :
    phi (E ∪ F) = phi E + phi F := by
  have hdisjEF : Disjoint E F := by
    refine Finset.disjoint_left.mpr ?_
    intro e heE heF
    obtain ⟨x, hx⟩ := hE e heE
    have hxE := mem_verts_of_mem heE hx
    have hxF := mem_verts_of_mem heF hx
    exact (Finset.disjoint_left.mp hdisj) hxE hxF
  have hcardV : (verts E ∪ verts F).card = (verts E).card + (verts F).card :=
    Finset.card_union_of_disjoint hdisj
  have hcardE : (E ∪ F).card = E.card + F.card :=
    Finset.card_union_of_disjoint hdisjEF
  unfold phi
  rw [verts_union, hcardV, hcardE, ncomp_union_of_disjoint hdisj,
    tau_union_of_disjoint hE hF hdisj]
  push_cast
  ring_nf

theorem InA.mono {E F : Finset (Finset α)} (hE : InA E) (hFE : F ⊆ E) : InA F := by
  rcases hE with ⟨hL, hF⟩
  constructor
  · constructor
    · intro e he
      exact hL.card3 e (hFE he)
    · intro e he f hf hef
      exact hL.linear e (hFE he) f (hFE hf) hef
  · intro g hg hcopy
    apply hF g hg
    rcases hcopy with ⟨h0, h1, h2, h3, h4⟩
    exact ⟨hFE h0, hFE h1, hFE h2, hFE h3, hFE h4⟩

theorem InA.edges_nonempty {E : Finset (Finset α)} (hE : InA E) :
    ∀ e ∈ E, e.Nonempty := by
  intro e he
  have hc := hE.1.card3 e he
  have hp : 0 < e.card := by omega
  exact Finset.card_pos.mp hp

theorem phi_empty : phi (∅ : Finset (Finset α)) = 0 := by
  have hτ : tau (∅ : Finset (Finset α)) = 0 := by
    have hle : tau (∅ : Finset (Finset α)) ≤ 0 :=
      tau_le_card (E := ∅) (T := ∅) (by intro e he; simp at he)
    omega
  simp [phi, verts, ncomp, hτ]

theorem MinCounter.nonempty {H : Finset (Finset α)} (hH : MinCounter H) : H.Nonempty := by
  rcases hH with ⟨_, hneg, _⟩
  by_contra hn
  have hEq : H = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
  rw [hEq, phi_empty] at hneg
  norm_num at hneg

theorem tau_del_le {K : Finset (Finset α)} (hne : ∀ e ∈ K, e.Nonempty) (y : α) :
    tau (del K {y}) ≤ tau K := by
  apply tau_mono hne
  intro e he
  exact (Finset.mem_filter.mp he).1

theorem one_le_ncomp {E : Finset (Finset α)} (hne : ∀ e ∈ E, e.Nonempty)
    (hE : E.Nonempty) : 1 ≤ ncomp E := by
  classical
  unfold ncomp
  obtain ⟨e, heE⟩ := hE
  obtain ⟨x, hx⟩ := hne e heE
  have hxv : x ∈ verts E := mem_verts_of_mem heE hx
  have hfin : ((adjGraph E).connectedComponentMk '' (↑(verts E) : Set α)).Finite :=
    (Finset.finite_toSet (verts E)).image _
  have hne' : ((adjGraph E).connectedComponentMk '' (↑(verts E) : Set α)).Nonempty := by
    refine ⟨(adjGraph E).connectedComponentMk x, ?_⟩
    exact ⟨x, hxv, rfl⟩
  exact Nat.succ_le_iff.mpr ((Set.ncard_pos hfin).2 hne')

theorem nonneg_of_no_minCounter
    (h : ∀ E : Finset (Finset α), ¬ MinCounter E)
    (E : Finset (Finset α)) (hE : InA E) : 0 ≤ phi E := by
  classical
  by_contra hnonneg
  have hneg : phi E < 0 := lt_of_not_ge hnonneg
  let P : ℕ → Prop := fun n => ∃ K : Finset (Finset α), InA K ∧ phi K < 0 ∧ K.card = n
  have hP : ∃ n, P n := ⟨E.card, E, hE, hneg, rfl⟩
  obtain ⟨K, hKA, hKneg, hKcard⟩ := Nat.find_spec hP
  have hKmin : MinCounter K := by
    refine ⟨hKA, hKneg, ?_⟩
    intro L hLA hLc
    by_contra hL
    have hLneg : phi L < 0 := lt_of_not_ge hL
    have hLP : P L.card := ⟨L, hLA, hLneg, rfl⟩
    have hleast : Nat.find hP ≤ L.card := Nat.find_min' hP hLP
    omega
  exact (h K hKmin).elim

theorem tau_le_tau_del_add_one {K : Finset (Finset α)} (hne : ∀ e ∈ K, e.Nonempty)
    (y : α) : tau K ≤ tau (del K {y}) + 1 := by
  classical
  have hdelne : ∀ e ∈ del K {y}, e.Nonempty := by
    intro e he
    exact hne e (Finset.mem_filter.mp he).1
  obtain ⟨T, hT, _⟩ := exists_tauSet hdelne
  have htrans : IsTransversal K (insert y T) := by
    intro e he
    by_cases hy : y ∈ e
    · exact ⟨y, by simp [hy]⟩
    · have hde : e ∈ del K {y} := by simp [del, he, hy]
      obtain ⟨x, hx⟩ := hT.1 e hde
      refine ⟨x, Finset.mem_inter.mpr ?_⟩
      rcases Finset.mem_inter.mp hx with ⟨hxe, hxT⟩
      exact ⟨hxe, Finset.mem_insert_of_mem hxT⟩
  calc
    tau K ≤ (insert y T).card := tau_le_card htrans
    _ ≤ T.card + 1 := Finset.card_insert_le _ _
    _ = tau (del K {y}) + 1 := by rw [hT.2]

theorem tau_del_of_forced {K : Finset (Finset α)} (hne : ∀ e ∈ K, e.Nonempty) {y : α}
    (hy : ∀ T : Finset α, IsTauSet K T → y ∉ T) :
    tau (del K {y}) = tau K := by
  classical
  apply le_antisymm (tau_del_le hne y)
  by_contra hnot
  have hlt : tau (del K {y}) < tau K := Nat.lt_of_not_ge hnot
  have hstep := tau_le_tau_del_add_one hne y
  have heq : tau K = tau (del K {y}) + 1 := by omega
  have hdelne : ∀ e ∈ del K {y}, e.Nonempty := by
    intro e he
    exact hne e (Finset.mem_filter.mp he).1
  obtain ⟨T, hT, hTsub⟩ := exists_tauSet hdelne
  have hyV : y ∉ verts (del K {y}) := by
    intro hyv
    change y ∈ (del K {y}).biUnion id at hyv
    rcases Finset.mem_biUnion.mp hyv with ⟨e, he, hye⟩
    have hdis : Disjoint e ({y} : Finset α) := (Finset.mem_filter.mp he).2
    have hyne : y ∉ e := by simpa using hdis
    exact hyne hye
  have hyT : y ∉ T := fun hyt => hyV (hTsub hyt)
  have htrans : IsTransversal K (insert y T) := by
    intro e he
    by_cases hyE : y ∈ e
    · exact ⟨y, by simp [hyE]⟩
    · have hde : e ∈ del K {y} := by simp [del, he, hyE]
      obtain ⟨x, hx⟩ := hT.1 e hde
      refine ⟨x, Finset.mem_inter.mpr ?_⟩
      rcases Finset.mem_inter.mp hx with ⟨hxe, hxT⟩
      exact ⟨hxe, Finset.mem_insert_of_mem hxT⟩
  have hcard : (insert y T).card = tau K := by
    simp [hyT, hT.2]
    omega
  exact (hy (insert y T) ⟨htrans, hcard⟩) (Finset.mem_insert_self y T)

theorem IsL3_insert {K : Finset (Finset α)} (hK : IsL3 K) {f : Finset α}
    (hf : f.card = 3) (hlin : ∀ e ∈ K, (e ∩ f).card ≤ 1) : IsL3 (insert f K) := by
  refine ⟨?_, ?_⟩
  · intro e he
    rcases Finset.mem_insert.mp he with heq | heK
    · subst e
      exact hf
    · exact hK.card3 e heK
  · intro e₁ he₁ e₂ he₂ hne
    rcases Finset.mem_insert.mp he₁ with he₁new | he₁old
    · subst e₁
      rcases Finset.mem_insert.mp he₂ with he₂new | he₂old
      · subst e₂
        exact (hne rfl).elim
      · simpa [Finset.inter_comm] using hlin e₂ he₂old
    · rcases Finset.mem_insert.mp he₂ with he₂new | he₂old
      · subst e₂
        simpa [Finset.inter_comm] using hlin e₁ he₁old
      · exact hK.linear e₁ he₁old e₂ he₂old hne

private lemma mem_verts_iff_exists {E : Finset (Finset α)} {x : α} :
    x ∈ verts E ↔ ∃ e ∈ E, x ∈ e := by
  simp [verts]

omit [DecidableEq α] in
private lemma adjGraph_adj_iff {E : Finset (Finset α)} {x y : α} :
    (adjGraph E).Adj x y ↔ x ≠ y ∧ ∃ e ∈ E, x ∈ e ∧ y ∈ e := by
  rw [adjGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, h⟩
    · obtain ⟨e, he, hy, hx⟩ := h
      exact ⟨hne, e, he, hx, hy⟩
  · rintro ⟨hne, h⟩
    exact ⟨hne, Or.inl h⟩

private lemma all_edges_nonempty_insert {K : Finset (Finset α)} {f : Finset α}
    (hf : f.Nonempty) (hK : ∀ e ∈ K, e.Nonempty) : ∀ e ∈ insert f K, e.Nonempty := by
  intro e he
  rcases Finset.mem_insert.mp he with rfl | he
  · exact hf
  · exact hK e he

private lemma all_edges_nonempty_of_l3 {K : Finset (Finset α)} (hK : IsL3 K) :
    ∀ e ∈ K, e.Nonempty := by
  intro e he
  rw [← Finset.card_pos, hK.card3 e he]
  decide

private lemma tauSet_nonempty_of_edges_nonempty {K : Finset (Finset α)}
    (hne : ∀ e ∈ K, e.Nonempty) : ∃ T : Finset α, IsTauSet K T := by
  let S : Set ℕ := {k | ∃ T : Finset α, IsTransversal K T ∧ T.card = k}
  have hS : S.Nonempty := by
    refine ⟨(verts K).card, verts K, ?_, rfl⟩
    intro e he
    obtain ⟨x, hx⟩ := hne e he
    exact ⟨x, Finset.mem_inter.mpr ⟨hx, mem_verts_iff_exists.mpr ⟨e, he, hx⟩⟩⟩
  change sInf S ∈ S
  exact Nat.sInf_mem hS

private lemma tauSet_of_transversal_of_card_le {K : Finset (Finset α)} {T : Finset α}
    (hT : IsTransversal K T) (hcard : T.card ≤ tau K) : IsTauSet K T ∧ T ⊆ verts K := by
  have hmin (U : Finset α) (hU : IsTransversal K U) : tau K ≤ U.card := by
    unfold tau
    refine Nat.sInf_le ?_
    exact ⟨U, hU, rfl⟩
  have hI : IsTransversal K (T ∩ verts K) := by
    intro e he
    obtain ⟨x, hx⟩ := hT e he
    obtain ⟨hxe, hxT⟩ := Finset.mem_inter.mp hx
    exact ⟨x, Finset.mem_inter.mpr ⟨hxe,
      Finset.mem_inter.mpr ⟨hxT, mem_verts_iff_exists.mpr ⟨e, he, hxe⟩⟩⟩⟩
  have heq : T ∩ verts K = T :=
    Finset.eq_of_subset_of_card_le (fun _ hx => (Finset.mem_inter.mp hx).1)
      (hcard.trans (hmin _ hI))
  refine ⟨⟨hT, hcard.antisymm (hmin _ hT)⟩, ?_⟩
  intro x hx
  have hx' : x ∈ T ∩ verts K := heq.symm ▸ hx
  exact (Finset.mem_inter.mp hx').2

private lemma fresh_triple_data {K : Finset (Finset α)} {a b c : α} (hK : IsL3 K)
    (ha : a ∈ verts K) (hb : b ∈ verts K) (hab : a ≠ b) (hc : c ∉ verts K)
    (hn : ∀ e ∈ K, ¬ (a ∈ e ∧ b ∈ e)) :
    IsL3 (insert {a, b, c} K) ∧ ({a, b, c} : Finset α) ∉ K ∧
      ({a, b, c} : Finset α) ∪ verts K = insert c (verts K) := by
  have hac : a ≠ c := fun h => hc (h ▸ ha)
  have hbc : b ≠ c := fun h => hc (h ▸ hb)
  have hcard : ({a, b, c} : Finset α).card = 3 := by
    have ha' : a ∉ ({b, c} : Finset α) := by simp [hab, hac]
    have hb' : b ∉ ({c} : Finset α) := by simp [hbc]
    rw [Finset.card_insert_of_notMem ha', Finset.card_insert_of_notMem hb',
      Finset.card_singleton]
  have hlin : ∀ e ∈ K, (e ∩ ({a, b, c} : Finset α)).card ≤ 1 := by
    intro e he
    have hc' : c ∉ e := fun h => hc (mem_verts_iff_exists.mpr ⟨e, he, h⟩)
    rw [Finset.card_le_one]
    intro x hx y hy
    obtain ⟨hxe, hxt⟩ := Finset.mem_inter.mp hx
    obtain ⟨hye, hyt⟩ := Finset.mem_inter.mp hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxt hyt
    rcases hxt with rfl | rfl | rfl <;> rcases hyt with rfl | rfl | rfl
    all_goals
      first
      | rfl
      | exact (hc' (by assumption)).elim
      | exact (hn e he ⟨by assumption, by assumption⟩).elim
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | he
      · exact hcard
      · exact hK.card3 e he
    · intro e he d hd hed
      rcases Finset.mem_insert.mp he with rfl | he
      · rcases Finset.mem_insert.mp hd with rfl | hd
        · exact (hed rfl).elim
        · rw [Finset.inter_comm]
          exact hlin d hd
      · rcases Finset.mem_insert.mp hd with rfl | hd
        · exact hlin e he
        · exact hK.linear e he d hd hed
  · exact fun he => hc (mem_verts_iff_exists.mpr ⟨{a, b, c}, he, by simp⟩)
  · ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ((rfl | rfl | rfl) | hx)
      · exact Or.inr ha
      · exact Or.inr hb
      · exact Or.inl rfl
      · exact Or.inr hx
    · rintro (rfl | hx)
      · exact Or.inl (Or.inr (Or.inr rfl))
      · exact Or.inr hx

theorem reachable_of_ncomp_one {E : Finset (Finset α)} (hc : ncomp E = 1) {x z : α}
    (hx : x ∈ verts E) (hz : z ∈ verts E) : (adjGraph E).Reachable x z := by
  unfold ncomp at hc
  obtain ⟨c, hc⟩ := Set.ncard_eq_one.mp hc
  have hx' : (adjGraph E).connectedComponentMk x ∈
      (adjGraph E).connectedComponentMk '' (↑(verts E) : Set α) := ⟨x, hx, rfl⟩
  have hz' : (adjGraph E).connectedComponentMk z ∈
      (adjGraph E).connectedComponentMk '' (↑(verts E) : Set α) := ⟨z, hz, rfl⟩
  rw [hc, Set.mem_singleton_iff] at hx' hz'
  exact SimpleGraph.ConnectedComponent.eq.mp (hx'.trans hz'.symm)

theorem reachable_of_mem_edge {E : Finset (Finset α)} {e : Finset α} (he : e ∈ E)
    {z w : α} (hz : z ∈ e) (hw : w ∈ e) : (adjGraph E).Reachable z w := by
  by_cases h : z = w
  · subst w
    exact SimpleGraph.Reachable.refl z
  · exact (adjGraph_adj_iff.mpr ⟨h, e, he, hz, hw⟩).reachable

theorem ncomp_eq_one_of_reachable {E : Finset (Finset α)} {a : α} (ha : a ∈ verts E)
    (h : ∀ v ∈ verts E, (adjGraph E).Reachable a v) : ncomp E = 1 := by
  have hImage : (adjGraph E).connectedComponentMk '' (↑(verts E) : Set α) =
      {(adjGraph E).connectedComponentMk a} := by
    ext c
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact Set.mem_singleton_iff.mpr (SimpleGraph.ConnectedComponent.eq.mpr (h v hv).symm)
    · intro hc
      exact ⟨a, ha, (Set.mem_singleton_iff.mp hc).symm⟩
  rw [ncomp, hImage, Set.ncard_singleton]

theorem verts_insert (K : Finset (Finset α)) (f : Finset α) :
    verts (insert f K) = f ∪ verts K := by
  unfold verts
  rw [Finset.biUnion_insert, id_eq]

theorem reachable_insert_of_reachable {K : Finset (Finset α)} {f : Finset α} {x z : α}
    (h : (adjGraph K).Reachable x z) : (adjGraph (insert f K)).Reachable x z := by
  apply SimpleGraph.Reachable.mono _ h
  intro a b hab
  obtain ⟨hne, e, he, ha, hb⟩ := adjGraph_adj_iff.mp hab
  exact adjGraph_adj_iff.mpr ⟨hne, e, Finset.mem_insert_of_mem he, ha, hb⟩

theorem mem_verts_of_two_edges {K : Finset (Finset α)} {e s t : Finset α} {w : α}
    (hs : s ∈ insert e K) (ht : t ∈ insert e K) (hst : s ≠ t) (hws : w ∈ s) (hwt : w ∈ t) :
    w ∈ verts K := by
  by_cases hse : s = e
  · rcases Finset.mem_insert.mp ht with hte | ht'
    · exact (hst (hse.trans hte.symm)).elim
    · exact mem_verts_iff_exists.mpr ⟨t, ht', hwt⟩
  · exact mem_verts_iff_exists.mpr ⟨s, (Finset.mem_insert.mp hs).resolve_left hse, hws⟩

theorem exists_nbr_reachable_del {E : Finset (Finset α)} {y z : α}
    (hzy : (adjGraph E).Reachable z y) (hne : z ≠ y) :
    ∃ u ∈ nbrs E y, (adjGraph (del E {y})).Reachable z u := by
  obtain ⟨walk⟩ := hzy
  induction walk with
  | nil => exact (hne rfl).elim
  | @cons a b c hab _ ih =>
    obtain ⟨hab', e, he, ha, hb⟩ := adjGraph_adj_iff.mp hab
    by_cases hce : c ∈ e
    · refine ⟨a, ?_, SimpleGraph.Reachable.refl a⟩
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_biUnion.mpr
        ⟨e, Finset.mem_filter.mpr ⟨he, hce⟩, ha⟩⟩
    · have hbc : b ≠ c := fun h => hce (h ▸ hb)
      have hed : e ∈ del E {c} := by
        refine Finset.mem_filter.mpr ⟨he, Finset.disjoint_left.mpr ?_⟩
        intro x hx hxc
        exact hce (Finset.mem_singleton.mp hxc ▸ hx)
      obtain ⟨u, hu, hbu⟩ := ih hbc
      exact ⟨u, hu, (adjGraph_adj_iff.mpr ⟨hab', e, hed, ha, hb⟩).reachable.trans hbu⟩

theorem exists_split {E : Finset (Finset α)} (h2 : 2 ≤ ncomp E) :
    ∃ E₁ E₂ : Finset (Finset α), E₁ ∪ E₂ = E ∧ Disjoint E₁ E₂ ∧
      Disjoint (verts E₁) (verts E₂) ∧ E₁.Nonempty ∧ E₂.Nonempty := by
  classical
  have hlt : 1 < ((adjGraph E).connectedComponentMk '' (↑(verts E) : Set α)).ncard := h2
  obtain ⟨c, hc, d, hd, hcd⟩ :=
    (Set.one_lt_ncard ((Finset.finite_toSet (verts E)).image _)).mp hlt
  obtain ⟨x, hx, rfl⟩ := hc
  obtain ⟨y, hy, rfl⟩ := hd
  have hxy : ¬ (adjGraph E).Reachable x y :=
    fun h => hcd (SimpleGraph.ConnectedComponent.eq.mpr h)
  let P (e : Finset α) : Prop := ∃ z ∈ e, (adjGraph E).Reachable x z
  refine ⟨E.filter P, E.filter (fun e => ¬ P e), ?_, ?_, ?_, ?_, ?_⟩
  · ext e
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (he | he)
      · exact he.1
      · exact he.1
    · intro he
      by_cases h : P e
      · exact Or.inl ⟨he, h⟩
      · exact Or.inr ⟨he, h⟩
  · refine Finset.disjoint_left.mpr ?_
    intro e he hf
    exact (Finset.mem_filter.mp hf).2 (Finset.mem_filter.mp he).2
  · refine Finset.disjoint_left.mpr ?_
    intro z hz₁ hz₂
    obtain ⟨e, he, hze⟩ := mem_verts_iff_exists.mp hz₁
    obtain ⟨f, hf, hzf⟩ := mem_verts_iff_exists.mp hz₂
    obtain ⟨heE, v, hve, hxv⟩ := Finset.mem_filter.mp he
    exact (Finset.mem_filter.mp hf).2
      ⟨z, hzf, hxv.trans (reachable_of_mem_edge heE hve hze)⟩
  · obtain ⟨e, he, hxe⟩ := mem_verts_iff_exists.mp hx
    exact ⟨e, Finset.mem_filter.mpr ⟨he, x, hxe, SimpleGraph.Reachable.refl x⟩⟩
  · obtain ⟨e, he, hye⟩ := mem_verts_iff_exists.mp hy
    refine ⟨e, Finset.mem_filter.mpr ⟨he, ?_⟩⟩
    rintro ⟨z, hze, hxz⟩
    exact hxy (hxz.trans (reachable_of_mem_edge he hze hye))

theorem ncomp_del_le {E : Finset (Finset α)} (hc : ncomp E = 1) {y : α}
    (hy : y ∈ verts E) :
    ncomp (del E {y}) ≤ (nbrs E y ∩ verts (del E {y})).card := by
  let D := del E {y}
  let mk := (adjGraph D).connectedComponentMk
  have hsub : mk '' (↑(verts D) : Set α) ⊆ mk '' (↑(nbrs E y ∩ verts D) : Set α) := by
    rintro c ⟨v, hv, rfl⟩
    obtain ⟨e, he, hve⟩ := mem_verts_iff_exists.mp hv
    have he' : e ∈ E ∧ Disjoint e ({y} : Finset α) := Finset.mem_filter.mp he
    have hne : v ≠ y := by
      intro h
      subst v
      exact (Finset.disjoint_left.mp he'.2 hve) (Finset.mem_singleton_self y)
    obtain ⟨u, hu, hvu⟩ := exists_nbr_reachable_del
      (reachable_of_ncomp_one hc (mem_verts_iff_exists.mpr ⟨e, he'.1, hve⟩) hy) hne
    have huD : u ∈ verts D := by
      obtain ⟨p⟩ := hvu.symm
      cases p with
      | nil => exact hv
      | cons h _ =>
        obtain ⟨_, f, hf, huf, _⟩ := adjGraph_adj_iff.mp h
        exact mem_verts_iff_exists.mpr ⟨f, hf, huf⟩
    exact ⟨u, Finset.mem_inter.mpr ⟨hu, huD⟩, SimpleGraph.ConnectedComponent.eq.mpr hvu.symm⟩
  have hfin := Finset.finite_toSet (nbrs E y ∩ verts D)
  calc
    ncomp (del E {y}) = (mk '' (↑(verts D) : Set α)).ncard := rfl
    _ ≤ (mk '' (↑(nbrs E y ∩ verts D) : Set α)).ncard :=
      Set.ncard_le_ncard hsub (hfin.image mk)
    _ ≤ (↑(nbrs E y ∩ verts D) : Set α).ncard := Set.ncard_image_le hfin
    _ = _ := Set.ncard_coe_finset _

theorem ncomp_del_add_lost_le {E : Finset (Finset α)} (hc : ncomp E = 1) {y : α}
    (hy : y ∈ verts E) :
    ncomp (del E {y}) + ((verts E \ verts (del E {y})).erase y).card ≤ (nbrs E y).card := by
  have hl : (verts E \ verts (del E {y})).erase y ⊆ nbrs E y \ verts (del E {y}) := by
    intro x hx
    obtain ⟨hxy, hx⟩ := Finset.mem_erase.mp hx
    obtain ⟨hxE, hxD⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨e, he, hxe⟩ := mem_verts_iff_exists.mp hxE
    have hye : y ∈ e := by
      by_contra hny
      have hed : e ∈ del E {y} := Finset.mem_filter.mpr
        ⟨he, Finset.disjoint_left.mpr
          (fun _ hz hzy => hny (Finset.mem_singleton.mp hzy ▸ hz))⟩
      exact hxD (mem_verts_iff_exists.mpr ⟨e, hed, hxe⟩)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hxy,
      Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hye⟩, hxe⟩⟩, hxD⟩
  calc
    _ ≤ (nbrs E y ∩ verts (del E {y})).card + (nbrs E y \ verts (del E {y})).card :=
      Nat.add_le_add (ncomp_del_le hc hy) (Finset.card_le_card hl)
    _ = _ := Finset.card_inter_add_card_sdiff _ _

theorem F7Free_insert_of_fresh {K : Finset (Finset α)} (hK : F7Free K)
    {e : Finset α} {w : α} (hwe : w ∈ e) (hw : w ∉ verts K) : F7Free (insert e K) := by
  intro g hg h
  obtain ⟨hA, hB, hC, hD, hF⟩ := h
  have hdiff (i : Fin 7) {a : Finset α} {j k l : Fin 7} (hi : g i ∈ a)
      (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) : a ≠ ({g j, g k, g l} : Finset α) := by
    intro heq
    rw [heq] at hi
    simp [hg.ne hij, hg.ne hik, hg.ne hil] at hi
  have h0 : g 0 ∈ verts K := mem_verts_of_two_edges hA hB
    (hdiff 1 (by simp) (by decide) (by decide) (by decide)) (by simp) (by simp)
  have h1 : g 1 ∈ verts K := mem_verts_of_two_edges hA hD
    (hdiff 0 (by simp) (by decide) (by decide) (by decide)) (by simp) (by simp)
  have h2 : g 2 ∈ verts K := mem_verts_of_two_edges hA hF
    (hdiff 0 (by simp) (by decide) (by decide) (by decide)) (by simp) (by simp)
  have h3 : g 3 ∈ verts K := mem_verts_of_two_edges hB hD
    (hdiff 0 (by simp) (by decide) (by decide) (by decide)) (by simp) (by simp)
  have h4 : g 4 ∈ verts K := mem_verts_of_two_edges hB hF
    (hdiff 0 (by simp) (by decide) (by decide) (by decide)) (by simp) (by simp)
  have h5 : g 5 ∈ verts K := mem_verts_of_two_edges hC hD
    (hdiff 0 (by simp) (by decide) (by decide) (by decide)) (by simp) (by simp)
  have h6 : g 6 ∈ verts K := mem_verts_of_two_edges hC hF
    (hdiff 0 (by simp) (by decide) (by decide) (by decide)) (by simp) (by simp)
  have keep (i j k : Fin 7) (hi : g i ∈ verts K) (hj : g j ∈ verts K)
      (hk : g k ∈ verts K) (hmem : ({g i, g j, g k} : Finset α) ∈ insert e K) :
      ({g i, g j, g k} : Finset α) ∈ K := by
    refine (Finset.mem_insert.mp hmem).resolve_left ?_
    intro heq
    have hw' : w ∈ ({g i, g j, g k} : Finset α) := heq.symm ▸ hwe
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw'
    rcases hw' with h | h | h
    · exact hw (h.symm ▸ hi)
    · exact hw (h.symm ▸ hj)
    · exact hw (h.symm ▸ hk)
  exact hK g hg ⟨keep 0 1 2 h0 h1 h2 hA, keep 0 3 4 h0 h3 h4 hB,
    keep 0 5 6 h0 h5 h6 hC, keep 1 3 5 h1 h3 h5 hD, keep 2 4 6 h2 h4 h6 hF⟩

theorem ncomp_insert_of_meets {K : Finset (Finset α)} (hK : ncomp K = 1)
    {f : Finset α} (hf : (f ∩ verts K).Nonempty) : ncomp (insert f K) = 1 := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨haf, haK⟩ := Finset.mem_inter.mp ha
  apply ncomp_eq_one_of_reachable (a := a)
  · rw [verts_insert]
    exact Finset.mem_union_left _ haf
  · intro z hz
    rw [verts_insert] at hz
    rcases Finset.mem_union.mp hz with hzf | hzK
    · exact reachable_of_mem_edge (Finset.mem_insert_self _ _) haf hzf
    · exact reachable_insert_of_reachable (reachable_of_ncomp_one hK haK hzK)

theorem tau_insert_fresh_ge {K : Finset (Finset α)} (hne : ∀ e ∈ K, e.Nonempty)
    {p q w : α} (hw : w ∉ verts K) (hpT : ∀ T : Finset α, IsTauSet K T → p ∉ T)
    (hqT : ∀ T : Finset α, IsTauSet K T → q ∉ T) :
    tau K + 1 ≤ tau (insert {p, q, w} K) := by
  let f : Finset α := {p, q, w}
  have hn := all_edges_nonempty_insert (f := f) ⟨p, by simp [f]⟩ hne
  obtain ⟨T, hT⟩ := tauSet_nonempty_of_edges_nonempty hn
  by_contra hsmall
  have hcard : T.card = tau (insert {p, q, w} K) := hT.2
  have hTT : IsTransversal K T := fun e he => hT.1 e (Finset.mem_insert_of_mem he)
  obtain ⟨hTK, hsub⟩ := tauSet_of_transversal_of_card_le hTT (by omega)
  obtain ⟨z, hz⟩ := hT.1 f (Finset.mem_insert_self _ _)
  obtain ⟨hzf, hzT⟩ := Finset.mem_inter.mp hz
  change z ∈ ({p, q, w} : Finset α) at hzf
  simp only [Finset.mem_insert, Finset.mem_singleton] at hzf
  rcases hzf with rfl | rfl | rfl
  · exact hpT T hTK hzT
  · exact hqT T hTK hzT
  · exact hw (hsub hzT)

theorem tau_insert_two_fresh_ge {K : Finset (Finset α)} (hne : ∀ e ∈ K, e.Nonempty)
    {v p q w w' : α} (hw : w ∉ verts K) (hw' : w' ∉ verts K)
    (hvpT : ∀ T : Finset α, IsTauSet K T → ¬ (v ∈ T ∧ p ∈ T))
    (hvqT : ∀ T : Finset α, IsTauSet K T → ¬ (v ∈ T ∧ q ∈ T)) :
    tau K + 1 ≤ tau (insert {w, v, w'} (insert {p, q, w} K)) := by
  let f : Finset α := {p, q, w}
  let f' : Finset α := {w, v, w'}
  have hn := all_edges_nonempty_insert (f := f') ⟨w, by simp [f']⟩
    (all_edges_nonempty_insert (f := f) ⟨p, by simp [f]⟩ hne)
  obtain ⟨T, hT⟩ := tauSet_nonempty_of_edges_nonempty hn
  by_contra hsmall
  have hcard : T.card = tau (insert {w, v, w'} (insert {p, q, w} K)) := hT.2
  have hTT : IsTransversal K T := fun e he =>
    hT.1 e (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he))
  obtain ⟨hTK, hsub⟩ := tauSet_of_transversal_of_card_le hTT (by omega)
  have hvT : v ∈ T := by
    obtain ⟨z, hz⟩ := hT.1 f' (Finset.mem_insert_self _ _)
    obtain ⟨hzf, hzT⟩ := Finset.mem_inter.mp hz
    change z ∈ ({w, v, w'} : Finset α) at hzf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzf
    rcases hzf with rfl | rfl | rfl
    · exact (hw (hsub hzT)).elim
    · exact hzT
    · exact (hw' (hsub hzT)).elim
  obtain ⟨z, hz⟩ := hT.1 f (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  obtain ⟨hzf, hzT⟩ := Finset.mem_inter.mp hz
  change z ∈ ({p, q, w} : Finset α) at hzf
  simp only [Finset.mem_insert, Finset.mem_singleton] at hzf
  rcases hzf with rfl | rfl | rfl
  · exact hvpT T hTK ⟨hvT, hzT⟩
  · exact hvqT T hTK ⟨hvT, hzT⟩
  · exact hw (hsub hzT)

theorem lemma1b [Infinite α] {H K : Finset (Finset α)} (hH : MinCounter H) (hK : InA K)
    (hKc : ncomp K = 1) (hm : K.card + 2 ≤ H.card) {p q : α}
    (hp : p ∈ verts K) (hq : q ∈ verts K) (hpq : p ≠ q)
    (hnadj : ∀ e ∈ K, ¬ (p ∈ e ∧ q ∈ e))
    (hpT : ∀ T : Finset α, IsTauSet K T → p ∉ T)
    (hqT : ∀ T : Finset α, IsTauSet K T → q ∉ T) : 8 ≤ phi K := by
  obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset (verts K)
  obtain ⟨hL3, hnew, hu⟩ := fresh_triple_data hK.1 hp hq hpq hw hnadj
  let f : Finset α := {p, q, w}
  let L := insert f K
  have hwf : w ∈ f := by simp [f]
  have hpf : p ∈ f := by simp [f]
  have hLA : InA L := ⟨hL3, F7Free_insert_of_fresh hK.2 hwf hw⟩
  have hLc : ncomp L = 1 := ncomp_insert_of_meets hKc ⟨p, Finset.mem_inter.mpr ⟨hpf, hp⟩⟩
  have hmL : L.card = K.card + 1 := Finset.card_insert_of_notMem hnew
  have hVL : verts L = insert w (verts K) := (verts_insert K f).trans hu
  have hvL : (verts L).card = (verts K).card + 1 := by
    rw [hVL, Finset.card_insert_of_notMem hw]
  have hphi := hH.2.2 L hLA (by omega)
  have ht : tau K + 1 ≤ tau L := tau_insert_fresh_ge (all_edges_nonempty_of_l3 hK.1) hw hpT hqT
  rw [phi, hLc] at hphi
  rw [phi, hKc]
  omega

theorem lemma1c [Infinite α] {H K : Finset (Finset α)} (hH : MinCounter H) (hK : InA K)
    (hKc : ncomp K = 1) (hm : K.card + 3 ≤ H.card) {v p q : α}
    (hv : v ∈ verts K) (hp : p ∈ verts K) (hq : q ∈ verts K)
    (hvp : v ≠ p) (hvq : v ≠ q) (hpq : p ≠ q)
    (hnadj : ∀ e ∈ K, ¬ (p ∈ e ∧ q ∈ e))
    (hvpT : ∀ T : Finset α, IsTauSet K T → ¬ (v ∈ T ∧ p ∈ T))
    (hvqT : ∀ T : Finset α, IsTauSet K T → ¬ (v ∈ T ∧ q ∈ T)) : 1 ≤ phi K := by
  obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset (verts K)
  obtain ⟨w', hw'⟩ := Infinite.exists_notMem_finset (insert w (verts K))
  obtain ⟨hL3, hnew, hu⟩ := fresh_triple_data hK.1 hp hq hpq hw hnadj
  let f : Finset α := {p, q, w}
  let L := insert f K
  have hwf : w ∈ f := by simp [f]
  have hpf : p ∈ f := by simp [f]
  have hLA : InA L := ⟨hL3, F7Free_insert_of_fresh hK.2 hwf hw⟩
  have hLc : ncomp L = 1 := ncomp_insert_of_meets hKc ⟨p, Finset.mem_inter.mpr ⟨hpf, hp⟩⟩
  have hVL : verts L = insert w (verts K) := (verts_insert K f).trans hu
  have hwL : w ∈ verts L := by rw [hVL]; exact Finset.mem_insert_self _ _
  have hvL : v ∈ verts L := by rw [hVL]; exact Finset.mem_insert_of_mem hv
  have hwfresh : w' ∉ verts L := by rw [hVL]; exact hw'
  have hwv : w ≠ v := fun h => hw (h.symm ▸ hv)
  have hvf : v ∉ f := by simp [f, hvp, hvq, hwv.symm]
  have hnL : ∀ e ∈ L, ¬ (w ∈ e ∧ v ∈ e) := by
    intro e he h
    rcases Finset.mem_insert.mp he with rfl | he
    · exact hvf h.2
    · exact hw (mem_verts_iff_exists.mpr ⟨e, he, h.1⟩)
  obtain ⟨hM3, hnew', hu'⟩ := fresh_triple_data hL3 hwL hvL hwv hwfresh hnL
  let f' : Finset α := {w, v, w'}
  let M := insert f' L
  have hw'f' : w' ∈ f' := by simp [f']
  have hwf' : w ∈ f' := by simp [f']
  have hMA : InA M := ⟨hM3, F7Free_insert_of_fresh hLA.2 hw'f' hwfresh⟩
  have hMc : ncomp M = 1 := ncomp_insert_of_meets hLc ⟨w, Finset.mem_inter.mpr ⟨hwf', hwL⟩⟩
  have hmL : L.card = K.card + 1 := Finset.card_insert_of_notMem hnew
  have hmM : M.card = L.card + 1 := Finset.card_insert_of_notMem hnew'
  have hVM : verts M = insert w' (verts L) := (verts_insert L f').trans hu'
  have hnLcard : (verts L).card = (verts K).card + 1 := by
    rw [hVL, Finset.card_insert_of_notMem hw]
  have hnMcard : (verts M).card = (verts L).card + 1 := by
    rw [hVM, Finset.card_insert_of_notMem hwfresh]
  have hphi := hH.2.2 M hMA (by omega)
  have ht : tau K + 1 ≤ tau M :=
    tau_insert_two_fresh_ge (all_edges_nonempty_of_l3 hK.1) hw
      (fun hx => hw' (Finset.mem_insert_of_mem hx)) hvpT hvqT
  rw [phi, hMc] at hphi
  rw [phi, hKc]
  omega

theorem MinCounter.ncomp_eq_one {H : Finset (Finset α)} (hH : MinCounter H) :
    ncomp H = 1 := by
  classical
  have hnon : H.Nonempty := MinCounter.nonempty hH
  have hne : ∀ e ∈ H, e.Nonempty := InA.edges_nonempty hH.1
  have hpos : 1 ≤ ncomp H := one_le_ncomp hne hnon
  by_contra hnecomp
  have h2 : 2 ≤ ncomp H := by omega
  obtain ⟨E₁, E₂, hunion, hdisjE, hdisjV, hne₁, hne₂⟩ := exists_split h2
  have hE₁ : InA E₁ := InA.mono hH.1 (by rw [← hunion]; exact Finset.subset_union_left)
  have hE₂ : InA E₂ := InA.mono hH.1 (by rw [← hunion]; exact Finset.subset_union_right)
  have hcard : H.card = E₁.card + E₂.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisjE]
  have hcard₁ : 0 < E₁.card := Finset.card_pos.mpr hne₁
  have hcard₂ : 0 < E₂.card := Finset.card_pos.mpr hne₂
  have hlt₁ : E₁.card < H.card := by omega
  have hlt₂ : E₂.card < H.card := by omega
  have hphi₁ : 0 ≤ phi E₁ := hH.2.2 E₁ hE₁ hlt₁
  have hphi₂ : 0 ≤ phi E₂ := hH.2.2 E₂ hE₂ hlt₂
  have hphi : phi H = phi E₁ + phi E₂ := by
    rw [← hunion]
    exact phi_union_of_disjoint
      (InA.edges_nonempty hE₁) (InA.edges_nonempty hE₂) hdisjV
  have hnonnegH : 0 ≤ phi H := by rw [hphi]; omega
  have hneg : phi H < 0 := hH.2.1
  omega

theorem Phi_del_add_five_le {E : Finset (Finset α)} (hE : IsL3 E) (hc : ncomp E = 1)
    {y : α} (hy : y ∈ verts E) :
    3 * (verts (del E {y})).card + 4 * (del E {y}).card + 2 * ncomp (del E {y}) + 5 ≤
      3 * (verts E).card + 4 * E.card + 2 * ncomp E := by
  classical
  have hv := card_verts_del hy
  have he := card_eq_card_del_add_deg E y
  have hn := ncomp_del_add_lost_le hc hy
  have hb := card_nbrs_le hE y
  omega

theorem lemma1a {H K : Finset (Finset α)} (hH : MinCounter H) (hK : InA K)
    (hKc : ncomp K = 1) (hm : K.card ≤ H.card) {y : α} (hy : y ∈ verts K)
    (hyT : ∀ T : Finset α, IsTauSet K T → y ∉ T) : 5 ≤ phi K := by
  classical
  let K' := del K {y}
  have hsub : K' ⊆ K := by
    intro e he
    exact (Finset.mem_filter.mp he).1
  have hK' : InA K' := InA.mono hK hsub
  have hdeg : 1 ≤ deg K y := one_le_deg hy
  have hcard : K.card = K'.card + deg K y := card_eq_card_del_add_deg K y
  have hltK : K'.card < K.card := by omega
  have hlt : K'.card < H.card := lt_of_lt_of_le hltK hm
  have hnonneg : 0 ≤ phi K' := hH.2.2 K' hK' hlt
  have hne : ∀ e ∈ K, e.Nonempty := InA.edges_nonempty hK
  have htau : tau K' = tau K := tau_del_of_forced hne hyT
  have hnum := Phi_del_add_five_le hK.1 hKc hy
  have hscore : phi K' + 5 ≤ phi K := by
    unfold phi
    dsimp [K'] at hnum ⊢
    rw [htau]
    have hnumZ : (3 : ℤ) * (verts (del K {y})).card + 4 * (del K {y}).card +
        2 * ncomp (del K {y}) + 5 ≤ 3 * (verts K).card + 4 * K.card + 2 * ncomp K := by
      exact_mod_cast hnum
    omega
  omega

/-! ## Components, consequences (1)–(2), Lemmas 2–4, and the counting step -/

/-- The edges of `E` in the component of the vertex `v`: edges with a vertex reachable from `v`. -/
noncomputable def compOf (E : Finset (Finset α)) (v : α) : Finset (Finset α) := by
  classical exact E.filter (fun e => ∃ z ∈ e, (adjGraph E).Reachable v z)

/-- The components of `E`, as edge sets. -/
noncomputable def comps (E : Finset (Finset α)) : Finset (Finset (Finset α)) :=
  (verts E).image (compOf E)

/-- `F` is a union of components of `E`: no edge of `E` outside `F` meets a vertex of `F`
(`IsClosed` in open-problems-lab). -/
def IsClosedIn (E F : Finset (Finset α)) : Prop :=
  F ⊆ E ∧ ∀ e ∈ E, ¬ Disjoint e (verts F) → e ∈ F

/-- A light hypergraph: in `𝒜`, connected, and `φ ≤ 4`. -/
def IsLight (K : Finset (Finset α)) : Prop := InA K ∧ ncomp K = 1 ∧ phi K ≤ 4

/-- The terminals of `C` (a component of `H - x`): its vertices adjacent to `x`. -/
def terms (H C : Finset (Finset α)) (x : α) : Finset α := verts C ∩ nbrs H x

/-- The five edges of the copy of `F₇` given by `g` (the same five edges as in `F7Free`). -/
def f7edges (g : Fin 7 → α) : Finset (Finset α) :=
  {{g 0, g 1, g 2}, {g 0, g 3, g 4}, {g 0, g 5, g 6}, {g 1, g 3, g 5}, {g 2, g 4, g 6}}

/-- Every vertex set `S` with at least two vertices spans at most `|S| - 2` edges (the sparsity of
progression hypergraphs of `(4,5)`-sets, `apEdges_sparse` in open-problems-lab). -/
def Sparse (E : Finset (Finset α)) : Prop :=
  ∀ S : Finset α, 2 ≤ S.card → (E.filter (· ⊆ S)).card + 2 ≤ S.card

theorem exists_reach_of_sep {E F : Finset (Finset α)} {S : Finset α}
    (hsep : ∀ g ∈ E, ∀ u ∈ g, u ∈ verts F → u ∉ S → g ∈ F) {w z : α}
    (hw : w ∈ verts F) (hz : z ∈ S) (hwz : (adjGraph E).Reachable w z) :
    ∃ s ∈ S, s ∈ verts F ∧ (adjGraph F).Reachable w s := by
  obtain ⟨walk⟩ := hwz
  induction walk with
  | nil => exact ⟨_, hz, hw, SimpleGraph.Reachable.refl _⟩
  | @cons a b c hab _ ih =>
    by_cases haS : a ∈ S
    · exact ⟨a, haS, hw, SimpleGraph.Reachable.refl a⟩
    · obtain ⟨hab', e, he, ha, hb⟩ := adjGraph_adj_iff.mp hab
      have heF : e ∈ F := hsep e he a ha hw haS
      have hbF : b ∈ verts F := mem_verts_iff_exists.mpr ⟨e, heF, hb⟩
      obtain ⟨s, hs, hsF, hbs⟩ := ih hbF hz
      exact ⟨s, hs, hsF, (adjGraph_adj_iff.mpr ⟨hab', e, heF, ha, hb⟩).reachable.trans hbs⟩

theorem ncomp_le_of_sep {E F : Finset (Finset α)} {S : Finset α} (hFE : F ⊆ E)
    (hsep : ∀ g ∈ E, ∀ u ∈ g, u ∈ verts F → u ∉ S → g ∈ F) (hc : ncomp E = 1)
    {z : α} (hz : z ∈ S) (hzE : z ∈ verts E) :
    ncomp F ≤ (S ∩ verts F).card := by
  let mk := (adjGraph F).connectedComponentMk
  have hsub : mk '' (↑(verts F) : Set α) ⊆ mk '' (↑(S ∩ verts F) : Set α) := by
    rintro c ⟨v, hv, rfl⟩
    have hvF : v ∈ verts F := hv
    obtain ⟨e, he, hve⟩ := mem_verts_iff_exists.mp hvF
    have hvE : v ∈ verts E := mem_verts_iff_exists.mpr ⟨e, hFE he, hve⟩
    obtain ⟨s, hs, hsF, hvs⟩ :=
      exists_reach_of_sep hsep hvF hz (reachable_of_ncomp_one hc hvE hzE)
    exact ⟨s, Finset.mem_inter.mpr ⟨hs, hsF⟩, SimpleGraph.ConnectedComponent.eq.mpr hvs.symm⟩
  have hfin := Finset.finite_toSet (S ∩ verts F)
  calc
    ncomp F = (mk '' (↑(verts F) : Set α)).ncard := rfl
    _ ≤ (mk '' (↑(S ∩ verts F) : Set α)).ncard :=
      Set.ncard_le_ncard hsub (hfin.image mk)
    _ ≤ (↑(S ∩ verts F) : Set α).ncard := Set.ncard_image_le hfin
    _ = _ := Set.ncard_coe_finset _

theorem ncomp_erase_le {E : Finset (Finset α)} (hc : ncomp E = 1) {f : Finset α}
    (hf : f ∈ E) (hfne : f.Nonempty) :
    ncomp (E.erase f) ≤ (f ∩ verts (E.erase f)).card := by
  obtain ⟨z, hz⟩ := hfne
  refine ncomp_le_of_sep (Finset.erase_subset f E) ?_ hc hz (mem_verts_of_mem hf hz)
  intro g hg u hug _ huf
  exact Finset.mem_erase.mpr ⟨fun hgf => huf (hgf ▸ hug), hg⟩

theorem card_verts_erase {E : Finset (Finset α)} {f : Finset α} (hf : f ∈ E) :
    (verts E).card = (verts (E.erase f)).card + (f \ verts (E.erase f)).card := by
  classical
  have hE : insert f (E.erase f) = E := Finset.insert_erase hf
  rw [← hE, verts_insert]
  let V := verts (E.erase f)
  have hunion : f ∪ V = V ∪ (f \ V) := by
    ext x
    by_cases hx : x ∈ V <;> simp [hx]
  rw [hunion, Finset.card_union_of_disjoint]
  · simp [V]
  · apply Finset.disjoint_left.mpr
    intro x hxV hxf
    exact (Finset.mem_sdiff.mp hxf).2 hxV

theorem MinCounter.exists_tauSet_mem {H : Finset (Finset α)} (hH : MinCounter H) {y : α}
    (hy : y ∈ verts H) : ∃ T : Finset α, IsTauSet H T ∧ y ∈ T := by
  by_contra h
  simp only [not_exists, not_and] at h
  have hlow : 5 ≤ phi H := lemma1a hH hH.1 (MinCounter.ncomp_eq_one hH) le_rfl hy h
  have hneg : phi H < 0 := hH.2.1
  omega

theorem MinCounter.tau_del {H : Finset (Finset α)} (hH : MinCounter H) {y : α}
    (hy : y ∈ verts H) : tau (del H {y}) + 1 = tau H := by
  have hne := InA.edges_nonempty hH.1
  have hle := tau_le_tau_del_add_one hne y
  obtain ⟨T, hT, hyT⟩ := MinCounter.exists_tauSet_mem hH hy
  have htrans : IsTransversal (del H {y}) (T.erase y) := by
    intro e he
    have heH : e ∈ H := (Finset.mem_filter.mp he).1
    have hedge : Disjoint e ({y} : Finset α) := (Finset.mem_filter.mp he).2
    obtain ⟨x, hx⟩ := hT.1 e heH
    have hx' : x ∈ e ∧ x ∈ T := Finset.mem_inter.mp hx
    change ∃ x, x ∈ e ∩ (T.erase y)
    refine ⟨x, Finset.mem_inter.mpr ⟨hx'.1, ?_⟩⟩
    have hxy : x ≠ y := by
      intro hxy
      have hyin : x ∈ ({y} : Finset α) := by simp [hxy]
      exact (Finset.disjoint_left.mp hedge) hx'.1 hyin
    exact Finset.mem_erase.mpr ⟨hxy, hx'.2⟩
  have hcard : (T.erase y).card = T.card - 1 := Finset.card_erase_of_mem hyT
  have hlow : tau (del H {y}) ≤ (T.erase y).card := tau_le_card htrans
  have hTcardpos : 1 ≤ T.card := Finset.one_le_card.mpr ⟨y, hyT⟩
  have hlow' : tau (del H {y}) ≤ T.card - 1 := by simpa [hcard] using hlow
  have hlt : tau (del H {y}) < T.card := by omega
  have hlt' : tau (del H {y}) < tau H := by simpa [hT.2] using hlt
  have hlo : tau (del H {y}) + 1 ≤ tau H := Nat.succ_le_of_lt hlt'
  exact Nat.le_antisymm hlo hle

theorem IsLight.exists_tauSet_mem {H K : Finset (Finset α)} (hH : MinCounter H)
    (hK : IsLight K) (hm : K.card ≤ H.card) {y : α} (hy : y ∈ verts K) :
    ∃ T : Finset α, IsTauSet K T ∧ y ∈ T := by
  by_contra h
  simp only [not_exists, not_and] at h
  have hlow : 5 ≤ phi K := lemma1a hH hK.1 hK.2.1 hm hy h
  have hupper : phi K ≤ 4 := hK.2.2
  omega

theorem IsLight.exists_transversal_superset {H K : Finset (Finset α)} (hH : MinCounter H)
    (hK : IsLight K) (hm : K.card ≤ H.card) {S : Finset α} (hS : S ⊆ verts K)
    (hSne : S.Nonempty) :
    ∃ T : Finset α, IsTransversal K T ∧ S ⊆ T ∧ T.card + 1 ≤ tau K + S.card := by
  obtain ⟨y, hyS⟩ := hSne
  have hyK : y ∈ verts K := hS hyS
  obtain ⟨T₀, hT₀, hyT₀⟩ := IsLight.exists_tauSet_mem hH hK hm hyK
  refine ⟨T₀ ∪ S, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨x, hx⟩ := hT₀.1 e he
    have hx' : x ∈ e ∧ x ∈ T₀ := Finset.mem_inter.mp hx
    change ∃ x, x ∈ e ∩ (T₀ ∪ S)
    exact ⟨x, Finset.mem_inter.mpr ⟨hx'.1, Finset.mem_union.mpr (Or.inl hx'.2)⟩⟩
  · intro x hx
    exact Finset.mem_union.mpr (Or.inr hx)
  · have hinter : (T₀ ∩ S).Nonempty := by
      change ∃ x, x ∈ T₀ ∩ S
      exact ⟨y, Finset.mem_inter.mpr ⟨hyT₀, hyS⟩⟩
    have hcard : (T₀ ∪ S).card + (T₀ ∩ S).card = T₀.card + S.card := by
      exact Finset.card_union_add_card_inter T₀ S
    have hpos : 1 ≤ (T₀ ∩ S).card := Finset.one_le_card.mpr hinter
    rw [hT₀.2] at hcard
    omega

theorem MinCounter.tau_erase {H : Finset (Finset α)} (hH : MinCounter H) {f : Finset α}
    (hf : f ∈ H) : tau (H.erase f) + 1 = tau H := by
  have hne := InA.edges_nonempty hH.1
  have hneE : ∀ e ∈ H.erase f, e.Nonempty := fun e he => hne e (Finset.mem_of_mem_erase he)
  have hf3 : f.card = 3 := hH.1.1.card3 f hf
  have hmono : tau (H.erase f) ≤ tau H := tau_mono hne (Finset.erase_subset f H)
  have hup : tau H ≤ tau (H.erase f) + 1 := by
    obtain ⟨T, hT, -⟩ := exists_tauSet hneE
    obtain ⟨a, ha⟩ := hne f hf
    have htr : IsTransversal H (insert a T) := by
      intro e he
      by_cases hef : e = f
      · rw [hef]
        exact ⟨a, Finset.mem_inter.mpr ⟨ha, Finset.mem_insert_self a T⟩⟩
      · obtain ⟨b, hb⟩ := hT.1 e (Finset.mem_erase.mpr ⟨hef, he⟩)
        rw [Finset.mem_inter] at hb
        exact ⟨b, Finset.mem_inter.mpr ⟨hb.1, Finset.mem_insert_of_mem hb.2⟩⟩
    calc tau H ≤ (insert a T).card := tau_le_card htr
      _ ≤ T.card + 1 := Finset.card_insert_le a T
      _ = tau (H.erase f) + 1 := by rw [hT.2]
  by_contra hne1
  have heq : tau (H.erase f) = tau H := by omega
  have hlt : (H.erase f).card < H.card := Finset.card_erase_lt_of_mem hf
  have hA : InA (H.erase f) := InA.mono hH.1 (Finset.erase_subset f H)
  have h0 : 0 ≤ phi (H.erase f) := hH.2.2 _ hA hlt
  have hneg : phi H < 0 := hH.2.1
  have hc : ncomp H = 1 := MinCounter.ncomp_eq_one hH
  have hcv := card_verts_erase hf
  have hm : (H.erase f).card + 1 = H.card := Finset.card_erase_add_one hf
  have hce := ncomp_erase_le hc hf (hne f hf)
  have hsplit : (f ∩ verts (H.erase f)).card + (f \ verts (H.erase f)).card = f.card :=
    Finset.card_inter_add_card_sdiff f (verts (H.erase f))
  unfold phi at h0 hneg
  rw [heq] at h0
  omega

theorem phi_add_phi_le {H A B : Finset (Finset α)} {e : Finset α}
    (hne : ∀ g ∈ H, g.Nonempty) (hA : A ⊆ H) (hB : B ⊆ H) (he : e ∈ H) (heA : e ∉ A)
    (heB : e ∉ B) (hdisj : Disjoint (verts A) (verts B)) (hcH : ncomp H = 1)
    (hcA : ncomp A = 1) (hcB : ncomp B ≤ 2) (htau : tau H ≤ tau A + tau B) :
    phi A + phi B ≤ phi H := by
  classical
  have hAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro g hgA hgB
    obtain ⟨x, hx⟩ := hne g (hA hgA)
    have hxA : x ∈ verts A := mem_verts_of_mem hgA hx
    have hxB : x ∈ verts B := mem_verts_of_mem hgB hx
    exact (Finset.disjoint_left.mp hdisj) hxA hxB
  have heAB : e ∉ A ∪ B := by
    simp [heA, heB]
  have hsubAB : A ∪ B ⊆ H := Finset.union_subset hA hB
  have hcardE : A.card + B.card + 1 ≤ H.card := by
    have hsub : insert e (A ∪ B) ⊆ H := by
      intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hgAB
      · exact he
      · rcases Finset.mem_union.mp hgAB with hgA | hgB
        · exact hA hgA
        · exact hB hgB
    have hcard := Finset.card_le_card hsub
    have hins : (insert e (A ∪ B)).card = (A ∪ B).card + 1 := by simp [heAB]
    rw [hins, Finset.card_union_of_disjoint hAB] at hcard
    omega
  have hverts : verts (A ∪ B) ⊆ verts H := by
    intro x hx
    change x ∈ (A ∪ B).biUnion id at hx
    change x ∈ H.biUnion id
    obtain ⟨g, hg, hxg⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨g, hsubAB hg, hxg⟩
  have hverts' : verts A ∪ verts B ⊆ verts H := by
    rw [← verts_union]
    exact hverts
  have hcardV : (verts A).card + (verts B).card ≤ (verts H).card := by
    have hcard := Finset.card_le_card hverts'
    rw [Finset.card_union_of_disjoint hdisj] at hcard
    exact hcard
  unfold phi
  have hcompB : (ncomp B : ℤ) ≤ 2 := by exact_mod_cast hcB
  have hcompA : (ncomp A : ℤ) = 1 := by exact_mod_cast hcA
  have hcompH : (ncomp H : ℤ) = 1 := by exact_mod_cast hcH
  have htau' : (tau H : ℤ) ≤ (tau A : ℤ) + (tau B : ℤ) := by exact_mod_cast htau
  have hcardE' : (A.card : ℤ) + (B.card : ℤ) + 1 ≤ (H.card : ℤ) := by exact_mod_cast hcardE
  have hcardV' : (verts A).card + (verts B).card ≤ (verts H).card := by exact_mod_cast hcardV
  omega

omit [DecidableEq α] in
theorem mem_compOf {E : Finset (Finset α)} {v : α} {e : Finset α} :
    e ∈ compOf E v ↔ e ∈ E ∧ ∃ z ∈ e, (adjGraph E).Reachable v z := by
  classical
  unfold compOf
  exact Finset.mem_filter

theorem isClosedIn_compOf (E : Finset (Finset α)) (v : α) : IsClosedIn E (compOf E v) := by
  refine ⟨fun e he => (mem_compOf.mp he).1, ?_⟩
  intro e he hmeet
  obtain ⟨w, hwe, hwC⟩ := Finset.not_disjoint_iff.mp hmeet
  obtain ⟨g, hg, hwg⟩ := mem_verts_iff_exists.mp hwC
  obtain ⟨hgE, z, hzg, hvz⟩ := mem_compOf.mp hg
  exact mem_compOf.mpr ⟨he, w, hwe, hvz.trans (reachable_of_mem_edge hgE hzg hwg)⟩

theorem phi_eq_of_isClosedIn {E F : Finset (Finset α)} (hne : ∀ e ∈ E, e.Nonempty)
    (hF : IsClosedIn E F) : phi E = phi F + phi (E \ F) := by
  have hdisj : Disjoint (verts F) (verts (E \ F)) := by
    rw [Finset.disjoint_left]
    intro w hwF hwD
    obtain ⟨g, hg, hwg⟩ := mem_verts_iff_exists.mp hwD
    have hg' := Finset.mem_sdiff.mp hg
    exact hg'.2 (hF.2 g hg'.1 (Finset.not_disjoint_iff.mpr ⟨w, hwg, hwF⟩))
  have h := phi_union_of_disjoint (fun e he => hne e (hF.1 he))
    (fun e he => hne e (Finset.mem_sdiff.mp he).1) hdisj
  rw [Finset.union_sdiff_of_subset hF.1] at h
  exact h

theorem mem_verts_compOf {E : Finset (Finset α)} {v : α} (hv : v ∈ verts E) :
    v ∈ verts (compOf E v) := by
  obtain ⟨e, he, hve⟩ := mem_verts_iff_exists.mp hv
  exact mem_verts_iff_exists.mpr
    ⟨e, mem_compOf.mpr ⟨he, v, hve, SimpleGraph.Reachable.refl v⟩, hve⟩

theorem compOf_eq_compOf_iff {E : Finset (Finset α)} {u v : α} (hu : u ∈ verts E)
    (hv : v ∈ verts E) : compOf E u = compOf E v ↔ (adjGraph E).Reachable u v := by
  have _hv : v ∈ verts E := hv
  constructor
  · intro h
    have hu' : u ∈ verts (compOf E v) := h ▸ mem_verts_compOf hu
    obtain ⟨g, hg, hug⟩ := mem_verts_iff_exists.mp hu'
    obtain ⟨hgE, z, hzg, hvz⟩ := mem_compOf.mp hg
    exact (hvz.trans (reachable_of_mem_edge hgE hzg hug)).symm
  · intro h
    ext e
    simp only [mem_compOf]
    constructor
    · rintro ⟨he, z, hz, huz⟩
      exact ⟨he, z, hz, h.symm.trans huz⟩
    · rintro ⟨he, z, hz, hvz⟩
      exact ⟨he, z, hz, h.trans hvz⟩

theorem ncomp_compOf {E : Finset (Finset α)} {v : α} (hv : v ∈ verts E) :
    ncomp (compOf E v) = 1 := by
  apply ncomp_eq_one_of_reachable (mem_verts_compOf hv)
  intro w hw
  obtain ⟨g, hg, hwg⟩ := mem_verts_iff_exists.mp hw
  obtain ⟨hgE, z, hzg, hvz⟩ := mem_compOf.mp hg
  have hvw : (adjGraph E).Reachable v w := hvz.trans (reachable_of_mem_edge hgE hzg hwg)
  have hsep : ∀ g ∈ E, ∀ u ∈ g, u ∈ verts (compOf E v) → u ∉ ({v} : Finset α) →
      g ∈ compOf E v := by
    intro g' hg' u hug' hu _
    obtain ⟨g'', hg'', hug''⟩ := mem_verts_iff_exists.mp hu
    obtain ⟨hg''E, z', hz', hvz'⟩ := mem_compOf.mp hg''
    exact mem_compOf.mpr ⟨hg', u, hug', hvz'.trans (reachable_of_mem_edge hg''E hz' hug'')⟩
  obtain ⟨s, hs, -, hws⟩ :=
    exists_reach_of_sep hsep hw (Finset.mem_singleton_self v) hvw.symm
  rw [Finset.mem_singleton] at hs
  rw [hs] at hws
  exact hws.symm

theorem phi_biUnion (P : Finset (Finset (Finset α)))
    (hne : ∀ C ∈ P, ∀ e ∈ C, e.Nonempty)
    (hdisj : (P : Set (Finset (Finset α))).PairwiseDisjoint verts) :
    phi (P.biUnion id) = ∑ C ∈ P, phi C := by
  induction P using Finset.induction_on with
  | empty => simp [phi_empty]
  | @insert C P hCP ih =>
    have hneP : ∀ C' ∈ P, ∀ e ∈ C', e.Nonempty :=
      fun C' hC' => hne C' (Finset.mem_insert_of_mem hC')
    have hdisjP : (P : Set (Finset (Finset α))).PairwiseDisjoint verts :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert C P))
    have hneU : ∀ e ∈ P.biUnion id, e.Nonempty := by
      intro e he
      obtain ⟨C', hC', heC'⟩ := Finset.mem_biUnion.mp he
      exact hneP C' hC' e heC'
    have hCd : Disjoint (verts C) (verts (P.biUnion id)) := by
      rw [Finset.disjoint_left]
      intro w hwC hwP
      obtain ⟨e, he, hwe⟩ := mem_verts_iff_exists.mp hwP
      obtain ⟨C', hC', heC'⟩ := Finset.mem_biUnion.mp he
      have hne' : C ≠ C' := fun h => hCP (h ▸ hC')
      have hd := hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self C P))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hC')) hne'
      exact Finset.disjoint_left.mp hd hwC (mem_verts_of_mem heC' hwe)
    rw [Finset.biUnion_insert, id_eq, Finset.sum_insert hCP,
      phi_union_of_disjoint (hne C (Finset.mem_insert_self C P)) hneU hCd, ih hneP hdisjP]

theorem biUnion_comps {E : Finset (Finset α)} (hne : ∀ e ∈ E, e.Nonempty) :
    (comps E).biUnion id = E := by
  ext e
  simp only [Finset.mem_biUnion, id]
  constructor
  · rintro ⟨C, hC, heC⟩
    unfold comps at hC
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hC
    exact (mem_compOf.mp heC).1
  · intro he
    obtain ⟨v, hv⟩ := hne e he
    refine ⟨compOf E v, ?_, mem_compOf.mpr ⟨he, v, hv, SimpleGraph.Reachable.refl v⟩⟩
    unfold comps
    exact Finset.mem_image_of_mem _ (mem_verts_iff_exists.mpr ⟨e, he, hv⟩)

theorem comps_pairwiseDisjoint (E : Finset (Finset α)) :
    (comps E : Set (Finset (Finset α))).PairwiseDisjoint verts := by
  intro C₁ h₁ C₂ h₂ hne
  rw [Finset.mem_coe] at h₁ h₂
  unfold comps at h₁ h₂
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h₁
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h₂
  show Disjoint (verts (compOf E u)) (verts (compOf E v))
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  apply hne
  rw [compOf_eq_compOf_iff hu hv]
  obtain ⟨g₁, hg₁, hwg₁⟩ := mem_verts_iff_exists.mp hw₁
  obtain ⟨hg₁E, z₁, hz₁, huz₁⟩ := mem_compOf.mp hg₁
  obtain ⟨g₂, hg₂, hwg₂⟩ := mem_verts_iff_exists.mp hw₂
  obtain ⟨hg₂E, z₂, hz₂, hvz₂⟩ := mem_compOf.mp hg₂
  exact (huz₁.trans (reachable_of_mem_edge hg₁E hz₁ hwg₁)).trans
    (hvz₂.trans (reachable_of_mem_edge hg₂E hz₂ hwg₂)).symm

theorem phi_eq_sum_comps {E : Finset (Finset α)} (hne : ∀ e ∈ E, e.Nonempty) :
    phi E = ∑ C ∈ comps E, phi C := by
  have hneC : ∀ C ∈ comps E, ∀ e ∈ C, e.Nonempty := by
    intro C hC e he
    unfold comps at hC
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hC
    exact hne e (mem_compOf.mp he).1
  have h := phi_biUnion (comps E) hneC (comps_pairwiseDisjoint E)
  rw [biUnion_comps hne] at h
  exact h

theorem ncomp_eq_card_comps (E : Finset (Finset α)) : ncomp E = (comps E).card := by
  classical
  have hkey : ∀ u ∈ verts E, ∀ v ∈ verts E,
      ((adjGraph E).connectedComponentMk u = (adjGraph E).connectedComponentMk v ↔
        compOf E u = compOf E v) := by
    intro u hu v hv
    rw [compOf_eq_compOf_iff hu hv, SimpleGraph.ConnectedComponent.eq]
  have h1 : ncomp E = ((verts E).image (adjGraph E).connectedComponentMk).card := by
    unfold ncomp
    rw [← Finset.coe_image, Set.ncard_coe_finset]
  have hfst : ((verts E).image
      (fun v => ((adjGraph E).connectedComponentMk v, compOf E v))).image Prod.fst =
      (verts E).image (adjGraph E).connectedComponentMk := by
    simp [Finset.image_image, Function.comp_def]
  have hsnd : ((verts E).image
      (fun v => ((adjGraph E).connectedComponentMk v, compOf E v))).image Prod.snd =
      (verts E).image (compOf E) := by
    simp [Finset.image_image, Function.comp_def]
  have injfst : Set.InjOn Prod.fst
      (↑((verts E).image
        (fun v => ((adjGraph E).connectedComponentMk v, compOf E v))) :
        Set ((adjGraph E).ConnectedComponent × Finset (Finset α))) := by
    intro p hp q hq hpq
    rw [Finset.mem_coe, Finset.mem_image] at hp hq
    obtain ⟨u, hu, rfl⟩ := hp
    obtain ⟨v, hv, rfl⟩ := hq
    exact Prod.ext hpq ((hkey u hu v hv).mp hpq)
  have injsnd : Set.InjOn Prod.snd
      (↑((verts E).image
        (fun v => ((adjGraph E).connectedComponentMk v, compOf E v))) :
        Set ((adjGraph E).ConnectedComponent × Finset (Finset α))) := by
    intro p hp q hq hpq
    rw [Finset.mem_coe, Finset.mem_image] at hp hq
    obtain ⟨u, hu, rfl⟩ := hp
    obtain ⟨v, hv, rfl⟩ := hq
    exact Prod.ext ((hkey u hu v hv).mpr hpq) hpq
  rw [h1, comps, ← hfst, ← hsnd, Finset.card_image_of_injOn injfst,
    Finset.card_image_of_injOn injsnd]

theorem mem_comps {E C : Finset (Finset α)} :
    C ∈ comps E ↔ ∃ v ∈ verts E, compOf E v = C := by
  unfold comps
  exact Finset.mem_image

theorem isClosedIn_of_mem_comps {E C : Finset (Finset α)} (hC : C ∈ comps E) :
    IsClosedIn E C := by
  obtain ⟨v, -, rfl⟩ := mem_comps.mp hC
  exact isClosedIn_compOf E v

theorem ncomp_of_mem_comps {E C : Finset (Finset α)} (hC : C ∈ comps E) : ncomp C = 1 := by
  obtain ⟨v, hv, rfl⟩ := mem_comps.mp hC
  exact ncomp_compOf hv

theorem nonempty_of_mem_comps {E C : Finset (Finset α)} (hC : C ∈ comps E) : C.Nonempty := by
  obtain ⟨v, hv, rfl⟩ := mem_comps.mp hC
  obtain ⟨g, hg, -⟩ := mem_verts_iff_exists.mp (mem_verts_compOf hv)
  exact ⟨g, hg⟩

theorem lemma2_sum {H : Finset (Finset α)} (hH : MinCounter H) {x : α} (hx : x ∈ verts H) :
    (∑ C ∈ comps (del H {x}), phi C) +
        3 * (((verts H \ verts (del H {x})).erase x).card : ℤ) + 4 * (deg H x : ℤ) =
      phi H + 10 + 2 * ((comps (del H {x})).card : ℤ) := by
  have hne := InA.edges_nonempty hH.1
  have hneD : ∀ e ∈ del H {x}, e.Nonempty := fun e he => hne e (Finset.mem_filter.mp he).1
  rw [← phi_eq_sum_comps hneD, ← ncomp_eq_card_comps]
  have hv : ((verts H).card : ℤ) = (verts (del H {x})).card + 1 +
      ((verts H \ verts (del H {x})).erase x).card := by exact_mod_cast card_verts_del hx
  have hm : (H.card : ℤ) = (del H {x}).card + deg H x := by
    exact_mod_cast card_eq_card_del_add_deg H x
  have ht : (tau H : ℤ) = tau (del H {x}) + 1 := by exact_mod_cast (MinCounter.tau_del hH hx).symm
  have hc : (ncomp H : ℤ) = 1 := by exact_mod_cast MinCounter.ncomp_eq_one hH
  unfold phi
  linarith

theorem lemma2_count {H : Finset (Finset α)} (hH : MinCounter H) {x : α}
    (hx : x ∈ verts H) :
    (comps (del H {x})).card + ((verts H \ verts (del H {x})).erase x).card ≤ 2 * deg H x := by
  rw [← ncomp_eq_card_comps]
  have h1 := ncomp_del_add_lost_le (MinCounter.ncomp_eq_one hH) hx
  have h2 := card_nbrs_le hH.1.1 x
  omega

theorem lemma3_zero {H : Finset (Finset α)} (hH : MinCounter H) {x : α} (hx : x ∈ verts H)
    {C : Finset (Finset α)} (hC : C ∈ comps (del H {x}))
    (hnone : ∀ g ∈ H, x ∈ g → Disjoint g (verts C)) : False := by
  have hne := InA.edges_nonempty hH.1
  have hcl := isClosedIn_of_mem_comps hC
  have hCH : C ⊆ H := fun g hg => (Finset.mem_filter.mp (hcl.1 hg)).1
  have hxC : ∀ g ∈ C, x ∉ g := by
    intro g hg hxg
    have hd : Disjoint g ({x} : Finset α) := (Finset.mem_filter.mp (hcl.1 hg)).2
    exact Finset.disjoint_left.mp hd hxg (Finset.mem_singleton_self x)
  have hclH : IsClosedIn H C := by
    refine ⟨hCH, fun g hg hmeet => ?_⟩
    have hxg : x ∉ g := fun hxg => hmeet (hnone g hg hxg)
    exact hcl.2 g (Finset.mem_filter.mpr ⟨hg, Finset.disjoint_singleton_right.mpr hxg⟩) hmeet
  have hsplit := phi_eq_of_isClosedIn hne hclH
  obtain ⟨g₀, hg₀, hxg₀⟩ := mem_verts_iff_exists.mp hx
  have hg₀C : g₀ ∉ C := fun h => hxC g₀ h hxg₀
  have hlt1 : C.card < H.card := Finset.card_lt_card ⟨hCH, fun h => hg₀C (h hg₀)⟩
  obtain ⟨g₁, hg₁⟩ := nonempty_of_mem_comps hC
  have hlt2 : (H \ C).card < H.card :=
    Finset.card_lt_card ⟨Finset.sdiff_subset,
      fun h => (Finset.mem_sdiff.mp (h (hCH hg₁))).2 hg₁⟩
  have h1 := hH.2.2 C (InA.mono hH.1 hCH) hlt1
  have h2 := hH.2.2 (H \ C) (InA.mono hH.1 Finset.sdiff_subset) hlt2
  have h3 := hH.2.1
  linarith

theorem lemma3_one {H : Finset (Finset α)} (hH : MinCounter H) {x : α}
    {C : Finset (Finset α)} (hC : C ∈ comps (del H {x})) (hCl : phi C ≤ 4)
    {e : Finset α} (he : e ∈ H) (hxe : x ∈ e) (hmeet : ¬ Disjoint e (verts C))
    (honly : ∀ g ∈ H, x ∈ g → ¬ Disjoint g (verts C) → g = e) : False := by
  have hne := InA.edges_nonempty hH.1
  have hcl := isClosedIn_of_mem_comps hC
  have hCH : C ⊆ H := fun g hg => (Finset.mem_filter.mp (hcl.1 hg)).1
  have hxC : ∀ g ∈ C, x ∉ g := by
    intro g hg hxg
    have hd : Disjoint g ({x} : Finset α) := (Finset.mem_filter.mp (hcl.1 hg)).2
    exact Finset.disjoint_left.mp hd hxg (Finset.mem_singleton_self x)
  have heC : e ∉ C := fun h => hxC e h hxe
  obtain ⟨p, hpe, hpC⟩ := Finset.not_disjoint_iff.mp hmeet
  have hH₂H : (H.erase e) \ C ⊆ H :=
    fun g hg => Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hg).1
  have heH₂ : e ∉ (H.erase e) \ C :=
    fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
  have hmeetC : ∀ g ∈ H, ¬ Disjoint g (verts C) → g ∈ C ∨ g = e := by
    intro g hg hgm
    by_cases hxg : x ∈ g
    · exact Or.inr (honly g hg hxg hgm)
    · exact Or.inl (hcl.2 g
        (Finset.mem_filter.mpr ⟨hg, Finset.disjoint_singleton_right.mpr hxg⟩) hgm)
  have hdisj : Disjoint (verts C) (verts ((H.erase e) \ C)) := by
    rw [Finset.disjoint_left]
    intro u huC huH₂
    obtain ⟨g, hg, hug⟩ := mem_verts_iff_exists.mp huH₂
    have hg' := Finset.mem_sdiff.mp hg
    have hg'' := Finset.mem_erase.mp hg'.1
    rcases hmeetC g hg''.2 (Finset.not_disjoint_iff.mpr ⟨u, hug, huC⟩) with h | h
    · exact hg'.2 h
    · exact hg''.1 h
  have hc := MinCounter.ncomp_eq_one hH
  have hxH : x ∈ verts H := mem_verts_iff_exists.mpr ⟨e, he, hxe⟩
  have hsep : ∀ g ∈ H, ∀ u ∈ g, u ∈ verts ((H.erase e) \ C) → u ∉ e →
      g ∈ (H.erase e) \ C := by
    intro g hg u hug huH₂ hue
    have hge : g ≠ e := fun h => hue (h ▸ hug)
    have hgC : g ∉ C := fun h =>
      Finset.disjoint_left.mp hdisj (mem_verts_iff_exists.mpr ⟨g, h, hug⟩) huH₂
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hge, hg⟩, hgC⟩
  have hcB : ncomp ((H.erase e) \ C) ≤ 2 := by
    have h1 := ncomp_le_of_sep hH₂H hsep hc hxe hxH
    have h2 : e ∩ verts ((H.erase e) \ C) ⊆ e.erase p := by
      intro u hu
      rw [Finset.mem_inter] at hu
      refine Finset.mem_erase.mpr ⟨?_, hu.1⟩
      rintro rfl
      exact Finset.disjoint_left.mp hdisj hpC hu.2
    have h3 := Finset.card_le_card h2
    rw [Finset.card_erase_of_mem hpe, hH.1.1.card3 e he] at h3
    omega
  have hCA : InA C := InA.mono hH.1 hCH
  have hCL : IsLight C := ⟨hCA, ncomp_of_mem_comps hC, hCl⟩
  obtain ⟨TC, hTC, hpTC⟩ := IsLight.exists_tauSet_mem hH hCL (Finset.card_le_card hCH) hpC
  obtain ⟨T₂, hT₂, -⟩ := exists_tauSet (fun g hg => hne g (hH₂H hg))
  have htr : IsTransversal H (TC ∪ T₂) := by
    intro g hg
    by_cases hgC : g ∈ C
    · obtain ⟨u, hu⟩ := hTC.1 g hgC
      rw [Finset.mem_inter] at hu
      exact ⟨u, Finset.mem_inter.mpr ⟨hu.1, Finset.mem_union_left _ hu.2⟩⟩
    · by_cases hge : g = e
      · rw [hge]
        exact ⟨p, Finset.mem_inter.mpr ⟨hpe, Finset.mem_union_left _ hpTC⟩⟩
      · have hgH₂ : g ∈ (H.erase e) \ C :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hge, hg⟩, hgC⟩
        obtain ⟨u, hu⟩ := hT₂.1 g hgH₂
        rw [Finset.mem_inter] at hu
        exact ⟨u, Finset.mem_inter.mpr ⟨hu.1, Finset.mem_union_right _ hu.2⟩⟩
  have htau : tau H ≤ tau C + tau ((H.erase e) \ C) := by
    calc tau H ≤ (TC ∪ T₂).card := tau_le_card htr
      _ ≤ TC.card + T₂.card := Finset.card_union_le TC T₂
      _ = tau C + tau ((H.erase e) \ C) := by rw [hTC.2, hT₂.2]
  have hle := phi_add_phi_le hne hCH hH₂H he heC heH₂ hdisj hc (ncomp_of_mem_comps hC) hcB htau
  have hltC : C.card < H.card := Finset.card_lt_card ⟨hCH, fun h => heC (h he)⟩
  have hltB : ((H.erase e) \ C).card < H.card :=
    Finset.card_lt_card ⟨hH₂H, fun h => heH₂ (h he)⟩
  have h1 := hH.2.2 C hCA hltC
  have h2 := hH.2.2 _ (InA.mono hH.1 hH₂H) hltB
  have h3 := hH.2.1
  linarith

/-- Lemma 3: a light component of `H - x` meets at least two edges through `x`. -/
theorem lemma3 {H : Finset (Finset α)} (hH : MinCounter H) {x : α} (hx : x ∈ verts H)
    {C : Finset (Finset α)} (hC : C ∈ comps (del H {x})) (hCl : phi C ≤ 4) :
    2 ≤ (H.filter (fun e => x ∈ e ∧ ¬ Disjoint e (verts C))).card := by
  by_contra hlt
  have hle : (H.filter (fun e => x ∈ e ∧ ¬ Disjoint e (verts C))).card ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · apply lemma3_zero hH hx hC
    intro g hg hxg
    by_contra hgm
    have hmem : g ∈ H.filter (fun e => x ∈ e ∧ ¬ Disjoint e (verts C)) :=
      Finset.mem_filter.mpr ⟨hg, hxg, hgm⟩
    rw [Finset.card_eq_zero.mp h0] at hmem
    simp at hmem
  · obtain ⟨e, he⟩ := Finset.card_eq_one.mp h1
    have hemem : e ∈ H.filter (fun e => x ∈ e ∧ ¬ Disjoint e (verts C)) := by
      rw [he]
      exact Finset.mem_singleton_self e
    obtain ⟨heH, hxe, hmeet⟩ := Finset.mem_filter.mp hemem
    apply lemma3_one hH hC hCl heH hxe hmeet
    intro g hg hxg hgm
    have hmem : g ∈ H.filter (fun e => x ∈ e ∧ ¬ Disjoint e (verts C)) :=
      Finset.mem_filter.mpr ⟨hg, hxg, hgm⟩
    rw [he] at hmem
    exact Finset.mem_singleton.mp hmem

theorem comp_subset {H C : Finset (Finset α)} {x : α} (hC : C ∈ comps (del H {x})) : C ⊆ H := by
  intro g hg
  exact (Finset.mem_filter.mp ((isClosedIn_of_mem_comps hC).1 hg)).1

theorem x_not_mem_of_mem_comp {H C : Finset (Finset α)} {x : α} (hC : C ∈ comps (del H {x}))
    {g : Finset α} (hg : g ∈ C) : x ∉ g := by
  intro hxg
  have hd : Disjoint g ({x} : Finset α) :=
    (Finset.mem_filter.mp ((isClosedIn_of_mem_comps hC).1 hg)).2
  exact Finset.disjoint_left.mp hd hxg (Finset.mem_singleton_self x)

theorem x_not_mem_verts_comp {H C : Finset (Finset α)} {x : α} (hC : C ∈ comps (del H {x})) : x ∉ verts C := by
  intro hx
  obtain ⟨g, hg, hxg⟩ := mem_verts_iff_exists.mp hx
  exact x_not_mem_of_mem_comp hC hg hxg

theorem comp_or_x {H C : Finset (Finset α)} {x : α} (hC : C ∈ comps (del H {x}))
    {g : Finset α} (hg : g ∈ H) (hgC : ¬ Disjoint g (verts C)) : g ∈ C ∨ x ∈ g := by
  by_cases hxg : x ∈ g
  · exact Or.inr hxg
  · left
    exact (isClosedIn_of_mem_comps hC).2 g
      (Finset.mem_filter.mpr ⟨hg, Finset.disjoint_singleton_right.mpr hxg⟩) hgC

theorem mem_nbrs {E : Finset (Finset α)} {y v : α} :
    v ∈ nbrs E y ↔ v ≠ y ∧ ∃ e ∈ E, y ∈ e ∧ v ∈ e := by
  unfold nbrs
  simp only [Finset.mem_erase, Finset.mem_biUnion, Finset.mem_filter, id]
  constructor
  · rintro ⟨hvy, e, he, hve⟩
    exact ⟨hvy, e, he.1, he.2, hve⟩
  · rintro ⟨hvy, e, he, hye, hve⟩
    exact ⟨hvy, e, ⟨he, hye⟩, hve⟩

theorem mem_comp_of_nonterm {H C : Finset (Finset α)} {x : α} (hC : C ∈ comps (del H {x}))
    {g : Finset α} (hg : g ∈ H) {u : α} (hug : u ∈ g) (huC : u ∈ verts C)
    (hu : u ∉ terms H C x) : g ∈ C := by
  by_contra hgC
  rcases comp_or_x hC hg (Finset.not_disjoint_iff.mpr ⟨u, hug, huC⟩) with h | h
  · exact hgC h
  · apply hu
    have hux : u ≠ x := fun h' => x_not_mem_verts_comp hC (h' ▸ huC)
    exact Finset.mem_inter.mpr ⟨huC, mem_nbrs.mpr ⟨hux, g, hg, h, hug⟩⟩

theorem eq_of_two_common {H : Finset (Finset α)} (hL : IsL3 H) {e₁ e₂ : Finset α}
    (h₁ : e₁ ∈ H) (h₂ : e₂ ∈ H) {a b : α} (hab : a ≠ b) (ha₁ : a ∈ e₁) (hb₁ : b ∈ e₁)
    (ha₂ : a ∈ e₂) (hb₂ : b ∈ e₂) : e₁ = e₂ := by
  by_contra h
  have h1 := hL.linear e₁ h₁ e₂ h₂ h
  have hsub : ({a, b} : Finset α) ⊆ e₁ ∩ e₂ := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨ha₁, ha₂⟩
    · exact Finset.mem_inter.mpr ⟨hb₁, hb₂⟩
  have h2 := Finset.card_le_card hsub
  rw [Finset.card_pair hab] at h2
  omega

theorem terms_subset_verts_sdiff {H C : Finset (Finset α)} {x : α} (hC : C ∈ comps (del H {x})) :
    terms H C x ⊆ verts (H \ C) := by
  intro p hp
  obtain ⟨-, e, he, hxe, hpe⟩ := mem_nbrs.mp (Finset.mem_inter.mp hp).2
  have heC : e ∉ C := fun h => x_not_mem_of_mem_comp hC h hxe
  exact mem_verts_of_mem (Finset.mem_sdiff.mpr ⟨he, heC⟩) hpe

theorem inter_verts_sdiff_comp {H C : Finset (Finset α)} {x : α} (hC : C ∈ comps (del H {x})) :
    verts (H \ C) ∩ verts C = terms H C x := by
  ext u
  constructor
  · intro hu
    obtain ⟨huD, huC⟩ := Finset.mem_inter.mp hu
    obtain ⟨g, hg, hug⟩ := mem_verts_iff_exists.mp huD
    obtain ⟨hgH, hgC⟩ := Finset.mem_sdiff.mp hg
    rcases comp_or_x hC hgH (Finset.not_disjoint_iff.mpr ⟨u, hug, huC⟩) with h | h
    · exact absurd h hgC
    · have hux : u ≠ x := fun h' => x_not_mem_verts_comp hC (h' ▸ huC)
      exact Finset.mem_inter.mpr ⟨huC, mem_nbrs.mpr ⟨hux, g, hgH, h, hug⟩⟩
  · intro hu
    exact Finset.mem_inter.mpr ⟨terms_subset_verts_sdiff hC hu, (Finset.mem_inter.mp hu).1⟩

theorem card_verts_sdiff_comp {H C : Finset (Finset α)} {x : α} (hC : C ∈ comps (del H {x})) :
    (verts (H \ C)).card + (verts C).card = (verts H).card + (terms H C x).card := by
  have hU : verts (H \ C) ∪ verts C = verts H := by
    rw [← verts_union, Finset.sdiff_union_of_subset (comp_subset hC)]
  have h := Finset.card_union_add_card_inter (verts (H \ C)) (verts C)
  rw [hU, inter_verts_sdiff_comp hC] at h
  omega

theorem ncomp_sdiff_comp {H C : Finset (Finset α)} (hH : MinCounter H) {x : α}
    (hx : x ∈ verts H) (hC : C ∈ comps (del H {x})) : ncomp (H \ C) = 1 := by
  have hc := MinCounter.ncomp_eq_one hH
  obtain ⟨e₀, he₀, hxe₀⟩ := mem_verts_iff_exists.mp hx
  have he₀C : e₀ ∉ C := fun h => x_not_mem_of_mem_comp hC h hxe₀
  have hxD : x ∈ verts (H \ C) := mem_verts_of_mem (Finset.mem_sdiff.mpr ⟨he₀, he₀C⟩) hxe₀
  apply ncomp_eq_one_of_reachable hxD
  intro v hv
  obtain ⟨e, he, hve⟩ := mem_verts_iff_exists.mp hv
  have hvH : v ∈ verts H := mem_verts_of_mem (Finset.mem_sdiff.mp he).1 hve
  have hsep : ∀ g ∈ H, ∀ u ∈ g, u ∈ verts (H \ C) → u ∉ insert x (terms H C x) →
      g ∈ H \ C := by
    intro g hg u hug hu hnot
    refine Finset.mem_sdiff.mpr ⟨hg, fun hgC => hnot ?_⟩
    have huC : u ∈ verts C := mem_verts_of_mem hgC hug
    have hu2 : u ∈ verts (H \ C) ∩ verts C := Finset.mem_inter.mpr ⟨hu, huC⟩
    rw [inter_verts_sdiff_comp hC] at hu2
    exact Finset.mem_insert_of_mem hu2
  obtain ⟨s, hs, -, hvs⟩ := exists_reach_of_sep hsep hv (Finset.mem_insert_self x _)
    (reachable_of_ncomp_one hc hvH hx)
  rcases Finset.mem_insert.mp hs with rfl | hsT
  · exact hvs.symm
  · obtain ⟨-, e', he', hxe', hse'⟩ := mem_nbrs.mp (Finset.mem_inter.mp hsT).2
    have he'C : e' ∉ C := fun h => x_not_mem_of_mem_comp hC h hxe'
    have hD : e' ∈ H \ C := Finset.mem_sdiff.mpr ⟨he', he'C⟩
    exact (hvs.trans (reachable_of_mem_edge hD hse' hxe')).symm

theorem tau_glue {H C : Finset (Finset α)} (hH : MinCounter H) {x : α}
    (hC : C ∈ comps (del H {x})) (hCl : phi C ≤ 4) {f : Finset α} (hfne : f.Nonempty)
    (hfresh : ∀ v ∈ f, v ∉ terms H C x → v ∉ verts H) :
    tau H + 1 ≤ tau (insert f (H \ C)) + tau C := by
  have hCH : C ⊆ H := comp_subset hC
  have hCL : IsLight C := ⟨InA.mono hH.1 hCH, ncomp_of_mem_comps hC, hCl⟩
  have hm : C.card ≤ H.card := Finset.card_le_card hCH
  have hneH := InA.edges_nonempty hH.1
  have hne' : ∀ e ∈ insert f (H \ C), e.Nonempty := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he'
    · exact hfne
    · exact hneH e (Finset.mem_sdiff.mp he').1
  obtain ⟨T', hT', -⟩ := exists_tauSet hne'
  have hTf : (f ∩ T').Nonempty := hT'.1 f (Finset.mem_insert_self f _)
  have hTg : ∀ g ∈ H, g ∉ C → (g ∩ T').Nonempty := fun g hg hgC =>
    hT'.1 g (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hg, hgC⟩))
  by_cases hS : (T' ∩ terms H C x).Nonempty
  · obtain ⟨TS, hTS, hSTS, hTScard⟩ := IsLight.exists_transversal_superset hH hCL hm
      (fun v hv => (Finset.mem_inter.mp (Finset.mem_inter.mp hv).2).1) hS
    have htr : IsTransversal H ((T' \ terms H C x) ∪ TS) := by
      intro g hg
      by_cases hgC : g ∈ C
      · obtain ⟨u, hu⟩ := hTS g hgC
        rw [Finset.mem_inter] at hu
        exact ⟨u, Finset.mem_inter.mpr ⟨hu.1, Finset.mem_union_right _ hu.2⟩⟩
      · obtain ⟨u, hu⟩ := hTg g hg hgC
        rw [Finset.mem_inter] at hu
        by_cases huP : u ∈ terms H C x
        · exact ⟨u, Finset.mem_inter.mpr ⟨hu.1, Finset.mem_union_right _
            (hSTS (Finset.mem_inter.mpr ⟨hu.2, huP⟩))⟩⟩
        · exact ⟨u, Finset.mem_inter.mpr ⟨hu.1, Finset.mem_union_left _
            (Finset.mem_sdiff.mpr ⟨hu.2, huP⟩)⟩⟩
    have h1 := tau_le_card htr
    have h2 := Finset.card_union_le (T' \ terms H C x) TS
    have h3 := Finset.card_sdiff_add_card_inter T' (terms H C x)
    rw [hT'.2] at h3
    change TS.card + 1 ≤ tau C + (T' ∩ terms H C x).card at hTScard
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    obtain ⟨t, ht⟩ := hTf
    rw [Finset.mem_inter] at ht
    have htP : t ∉ terms H C x := fun h => by
      have h' : t ∈ T' ∩ terms H C x := Finset.mem_inter.mpr ⟨ht.2, h⟩
      rw [hS] at h'
      simp at h'
    have htH : t ∉ verts H := hfresh t ht.1 htP
    obtain ⟨TC, hTC, -⟩ := exists_tauSet (fun e he => hneH e (hCH he))
    have htr : IsTransversal H (T'.erase t ∪ TC) := by
      intro g hg
      by_cases hgC : g ∈ C
      · obtain ⟨u, hu⟩ := hTC.1 g hgC
        rw [Finset.mem_inter] at hu
        exact ⟨u, Finset.mem_inter.mpr ⟨hu.1, Finset.mem_union_right _ hu.2⟩⟩
      · obtain ⟨u, hu⟩ := hTg g hg hgC
        rw [Finset.mem_inter] at hu
        have hut : u ≠ t := fun h => htH (h ▸ mem_verts_of_mem hg hu.1)
        exact ⟨u, Finset.mem_inter.mpr ⟨hu.1, Finset.mem_union_left _
          (Finset.mem_erase.mpr ⟨hut, hu.2⟩)⟩⟩
    have h1 := tau_le_card htr
    have h2 := Finset.card_union_le (T'.erase t) TC
    have h3 := Finset.card_erase_of_mem ht.2
    have h4 : 0 < T'.card := Finset.card_pos.mpr ⟨t, ht.2⟩
    rw [hT'.2] at h3 h4
    rw [hTC.2] at h2
    omega

theorem card_verts_glue {H C : Finset (Finset α)} {x : α} (hC : C ∈ comps (del H {x})) {f : Finset α}
    (hPf : terms H C x ⊆ f) (hfresh : ∀ v ∈ f, v ∉ terms H C x → v ∉ verts H) :
    (verts (insert f (H \ C))).card + (terms H C x).card = (verts (H \ C)).card + f.card := by
  have hI : f ∩ verts (H \ C) = terms H C x := by
    ext v
    constructor
    · intro hv
      obtain ⟨hvf, hvD⟩ := Finset.mem_inter.mp hv
      by_contra hvT
      apply hfresh v hvf hvT
      obtain ⟨g, hg, hvg⟩ := mem_verts_iff_exists.mp hvD
      exact mem_verts_of_mem (Finset.mem_sdiff.mp hg).1 hvg
    · intro hv
      exact Finset.mem_inter.mpr ⟨hPf hv, terms_subset_verts_sdiff hC hv⟩
  rw [verts_insert]
  have h := Finset.card_union_add_card_inter f (verts (H \ C))
  rw [hI] at h
  omega

theorem glue_not_mem {H C : Finset (Finset α)} {x : α} (hx : x ∈ verts H)
    (hC : C ∈ comps (del H {x})) {f : Finset α} (hPne : (terms H C x).Nonempty)
    (hPf : terms H C x ⊆ f) (hfresh : ∀ v ∈ f, v ∉ terms H C x → v ∉ verts H) : f ∉ H \ C := by
  intro hf
  obtain ⟨hfH, hfC⟩ := Finset.mem_sdiff.mp hf
  obtain ⟨p, hp⟩ := hPne
  have hpC : p ∈ verts C := (Finset.mem_inter.mp hp).1
  rcases comp_or_x hC hfH (Finset.not_disjoint_iff.mpr ⟨p, hPf hp, hpC⟩) with h | h
  · exact hfC h
  · have hxT : x ∉ terms H C x := fun h' =>
      x_not_mem_verts_comp hC (Finset.mem_inter.mp h').1
    exact hfresh x h hxT hx

theorem phi_glue {H C : Finset (Finset α)} (hH : MinCounter H) {x : α} (hx : x ∈ verts H)
    (hC : C ∈ comps (del H {x})) (hCl : phi C ≤ 4) {f : Finset α} (hfc : f.card = 3)
    (hPf : terms H C x ⊆ f) (hPne : (terms H C x).Nonempty)
    (hfresh : ∀ v ∈ f, v ∉ terms H C x → v ∉ verts H) :
    phi (insert f (H \ C)) ≤ phi H - phi C := by
  have hfne : f.Nonempty := Finset.card_pos.mp (by omega)
  have hCH := comp_subset hC
  have htau := tau_glue hH hC hCl hfne hfresh
  have hv1 := card_verts_glue hC hPf hfresh
  have hv2 := card_verts_sdiff_comp hC
  have hm1 : (insert f (H \ C)).card = (H \ C).card + 1 :=
    Finset.card_insert_of_notMem (glue_not_mem hx hC hPne hPf hfresh)
  have hm2 := Finset.card_sdiff_add_card_eq_card hCH
  obtain ⟨p, hp⟩ := hPne
  have hc1 : ncomp (insert f (H \ C)) = 1 :=
    ncomp_insert_of_meets (ncomp_sdiff_comp hH hx hC)
      ⟨p, Finset.mem_inter.mpr ⟨hPf hp, terms_subset_verts_sdiff hC hp⟩⟩
  have hc2 := ncomp_of_mem_comps hC
  have hc3 := MinCounter.ncomp_eq_one hH
  unfold phi
  omega

theorem glue_not_InA {H C : Finset (Finset α)} (hH : MinCounter H) {x : α} (hx : x ∈ verts H)
    (hC : C ∈ comps (del H {x})) (hCl : phi C ≤ 4) {f : Finset α} (hfc : f.card = 3)
    (hPf : terms H C x ⊆ f) (hPne : (terms H C x).Nonempty)
    (hfresh : ∀ v ∈ f, v ∉ terms H C x → v ∉ verts H) (h2 : 2 ≤ C.card) :
    ¬ InA (insert f (H \ C)) := by
  intro hA
  have hCH := comp_subset hC
  have hm1 : (insert f (H \ C)).card = (H \ C).card + 1 :=
    Finset.card_insert_of_notMem (glue_not_mem hx hC hPne hPf hfresh)
  have hm2 := Finset.card_sdiff_add_card_eq_card hCH
  have h0 := hH.2.2 _ hA (by omega)
  obtain ⟨e₀, he₀, hxe₀⟩ := mem_verts_iff_exists.mp hx
  have he₀D : e₀ ∈ H \ C :=
    Finset.mem_sdiff.mpr ⟨he₀, fun h => x_not_mem_of_mem_comp hC h hxe₀⟩
  have hDpos : 0 < (H \ C).card := Finset.card_pos.mpr ⟨e₀, he₀D⟩
  have hC0 := hH.2.2 C (InA.mono hH.1 hCH) (by omega)
  have hle := phi_glue hH hx hC hCl hfc hPf hPne hfresh
  have hneg := hH.2.1
  linarith

theorem IsL3_glue {H C : Finset (Finset α)} (hH : MinCounter H) {x : α}
    (hC : C ∈ comps (del H {x})) {f : Finset α} (hfc : f.card = 3) (hfresh : ∀ v ∈ f, v ∉ terms H C x → v ∉ verts H)
    (hone : ∀ e ∈ H, x ∈ e → (e ∩ terms H C x).card ≤ 1) : IsL3 (insert f (H \ C)) := by
  have hL : IsL3 (H \ C) := (InA.mono hH.1 Finset.sdiff_subset).1
  refine IsL3_insert hL hfc ?_
  intro e he
  obtain ⟨heH, heC⟩ := Finset.mem_sdiff.mp he
  have hsub : e ∩ f ⊆ e ∩ terms H C x := by
    intro v hv
    obtain ⟨hve, hvf⟩ := Finset.mem_inter.mp hv
    refine Finset.mem_inter.mpr ⟨hve, ?_⟩
    by_contra hvT
    exact hfresh v hvf hvT (mem_verts_of_mem heH hve)
  refine (Finset.card_le_card hsub).trans ?_
  by_cases hne : (e ∩ terms H C x).Nonempty
  · obtain ⟨v, hv⟩ := hne
    obtain ⟨hve, hvT⟩ := Finset.mem_inter.mp hv
    rcases comp_or_x hC heH
        (Finset.not_disjoint_iff.mpr ⟨v, hve, (Finset.mem_inter.mp hvT).1⟩) with h | h
    · exact absurd h heC
    · exact hone e heH h
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- Lemma 4(a), first part: the two terminals lie on different edges through `x`. -/
theorem lemma4_sep {H C : Finset (Finset α)} (hH : MinCounter H) {x : α} (hx : x ∈ verts H)
    (hC : C ∈ comps (del H {x})) (hCl : phi C ≤ 4) {p p' : α}
    (hP : terms H C x = {p, p'}) {e : Finset α} (he : e ∈ H) (hxe : x ∈ e) :
    ¬ (p ∈ e ∧ p' ∈ e) := by
  rintro ⟨hpe, hp'e⟩
  have h3 := lemma3 hH hx hC hCl
  have hsub : H.filter (fun e' => x ∈ e' ∧ ¬ Disjoint e' (verts C)) ⊆ {e} := by
    intro g hg
    obtain ⟨hgH, hxg, hgC⟩ := Finset.mem_filter.mp hg
    obtain ⟨u, hug, huC⟩ := Finset.not_disjoint_iff.mp hgC
    have hux : u ≠ x := fun h => x_not_mem_verts_comp hC (h ▸ huC)
    have huT : u ∈ terms H C x :=
      Finset.mem_inter.mpr ⟨huC, mem_nbrs.mpr ⟨hux, g, hgH, hxg, hug⟩⟩
    rw [hP] at huT
    have hue : u ∈ e := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at huT
      rcases huT with h | h
      · rw [h]; exact hpe
      · rw [h]; exact hp'e
    exact Finset.mem_singleton.mpr
      (eq_of_two_common hH.1.1 hgH he (Ne.symm hux) hxg hug hxe hue)
  have h4 := Finset.card_le_card hsub
  rw [Finset.card_singleton] at h4
  omega

/-- Lemma 4(a): a light component with exactly two terminals is a single edge. -/
theorem lemma4a [Infinite α] {H C : Finset (Finset α)} (hH : MinCounter H) {x : α} (hx : x ∈ verts H)
    (hC : C ∈ comps (del H {x})) (hCl : phi C ≤ 4)
    {p p' : α} (hpp' : p ≠ p') (hP : terms H C x = {p, p'}) :
    ∃ c ∈ H, C = {c} ∧ p ∈ c ∧ p' ∈ c := by
  have hCH : C ⊆ H := comp_subset hC
  have hpT : p ∈ terms H C x := by rw [hP]; simp
  have hp'T : p' ∈ terms H C x := by rw [hP]; simp
  by_cases h2 : 2 ≤ C.card
  · exfalso
    obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (verts H)
    have hvH : ∀ v ∈ terms H C x, v ∈ verts H := by
      intro v hv
      obtain ⟨e, he, hve⟩ := mem_verts_iff_exists.mp (Finset.mem_inter.mp hv).1
      exact mem_verts_of_mem (hCH he) hve
    have hzp : z ≠ p := fun h => hz (h ▸ hvH p hpT)
    have hzp' : z ≠ p' := fun h => hz (h ▸ hvH p' hp'T)
    have hcard : ({p, p', z} : Finset α).card = 3 :=
      Finset.card_eq_three.mpr ⟨p, p', z, hpp', hzp.symm, hzp'.symm, rfl⟩
    have hPf : terms H C x ⊆ {p, p', z} := by
      rw [hP]
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      tauto
    have hPne : (terms H C x).Nonempty := ⟨p, hpT⟩
    have hfresh : ∀ v ∈ ({p, p', z} : Finset α), v ∉ terms H C x → v ∉ verts H := by
      intro v hv hvT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact absurd hpT hvT
      · exact absurd hp'T hvT
      · exact hz
    have hone : ∀ e ∈ H, x ∈ e → (e ∩ terms H C x).card ≤ 1 := by
      intro e he hxe
      have hsep := lemma4_sep hH hx hC hCl hP he hxe
      rw [hP]
      by_cases hpe : p ∈ e
      · have hp'e : p' ∉ e := fun h => hsep ⟨hpe, h⟩
        calc (e ∩ {p, p'}).card ≤ ({p} : Finset α).card := by
              apply Finset.card_le_card
              intro v hv
              simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
              rcases hv with ⟨hve, rfl | rfl⟩
              · rfl
              · exact absurd hve hp'e
          _ = 1 := Finset.card_singleton p
      · calc (e ∩ {p, p'}).card ≤ ({p'} : Finset α).card := by
              apply Finset.card_le_card
              intro v hv
              simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
              rcases hv with ⟨hve, rfl | rfl⟩
              · exact absurd hve hpe
              · rfl
          _ = 1 := Finset.card_singleton p'
    have hzD : z ∉ verts (H \ C) := fun h => by
      obtain ⟨e, he, hze⟩ := mem_verts_iff_exists.mp h
      exact hz (mem_verts_of_mem (Finset.mem_sdiff.mp he).1 hze)
    have hF : F7Free (insert {p, p', z} (H \ C)) :=
      F7Free_insert_of_fresh (InA.mono hH.1 Finset.sdiff_subset).2 (by simp) hzD
    exact glue_not_InA hH hx hC hCl hcard hPf hPne hfresh h2
      ⟨IsL3_glue hH hC hcard hfresh hone, hF⟩
  · have hC1 : C.card = 1 := by
      have := Finset.card_pos.mpr (nonempty_of_mem_comps hC)
      omega
    obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hC1
    have hcv : ∀ v ∈ terms H {c} x, v ∈ c := by
      intro v hv
      have hv' := (Finset.mem_inter.mp hv).1
      simpa [verts] using hv'
    exact ⟨c, hCH (Finset.mem_singleton_self c), rfl, hcv p hpT, hcv p' hp'T⟩

theorem deg_eq_one_of_single {H C : Finset (Finset α)} {x : α} (hC : C ∈ comps (del H {x}))
    {c : Finset α} (hc : C = {c}) {z : α} (hzc : z ∈ c) (hz : z ∉ terms H C x) : deg H z = 1 := by
  have hcC : c ∈ C := by rw [hc]; exact Finset.mem_singleton_self c
  have hzC : z ∈ verts C := mem_verts_of_mem hcC hzc
  unfold deg
  have hfil : H.filter (z ∈ ·) = {c} := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hg, hzg⟩
      have h := mem_comp_of_nonterm hC hg hzg hzC hz
      rw [hc] at h
      exact Finset.mem_singleton.mp h
    · rintro rfl
      exact ⟨comp_subset hC hcC, hzc⟩
  rw [hfil, Finset.card_singleton]

theorem deg_eq_two_of_single {H C : Finset (Finset α)} (hH : MinCounter H) {x : α}
    (hC : C ∈ comps (del H {x})) {c : Finset α} (hc : C = {c}) {p : α}
    (hp : p ∈ terms H C x) : deg H p = 2 := by
  have hL := hH.1.1
  have hcC : c ∈ C := by rw [hc]; exact Finset.mem_singleton_self c
  have hcH : c ∈ H := comp_subset hC hcC
  obtain ⟨hpC, hpN⟩ := Finset.mem_inter.mp hp
  obtain ⟨hpx, ep, hep, hxep, hpep⟩ := mem_nbrs.mp hpN
  have hpc : p ∈ c := by
    have h := hpC
    rw [hc] at h
    simpa [verts] using h
  have hcep : c ≠ ep := fun h => x_not_mem_of_mem_comp hC hcC (h ▸ hxep)
  unfold deg
  have hfil : H.filter (p ∈ ·) = {c, ep} := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hg, hpg⟩
      rcases comp_or_x hC hg (Finset.not_disjoint_iff.mpr ⟨p, hpg, hpC⟩) with h | h
      · rw [hc] at h
        exact Or.inl (Finset.mem_singleton.mp h)
      · exact Or.inr (eq_of_two_common hL hg hep (Ne.symm hpx) h hpg hxep hpep)
    · rintro (rfl | rfl)
      · exact ⟨hcH, hpc⟩
      · exact ⟨hep, hpep⟩
  rw [hfil, Finset.card_pair hcep]

theorem triple_ne {H : Finset (Finset α)} (hL : IsL3 H) {a b c : α}
    (he : ({a, b, c} : Finset α) ∈ H) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have h := hL.card3 _ he
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    have h2 : ({a, a, c} : Finset α).card ≤ 2 := by
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_self a {c})]
      exact Finset.card_le_two
    omega
  · rintro rfl
    have h2 : ({a, b, a} : Finset α).card ≤ 2 := by
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self a))]
      exact Finset.card_le_two
    omega
  · rintro rfl
    have h2 : ({a, b, b} : Finset α).card ≤ 2 := by
      rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self b)]
      exact Finset.card_le_two
    omega

theorem f7_two_edges {g : Fin 7 → α} (hg : Function.Injective g) {E : Finset α}
    (hE : E ∈ f7edges g) {v : α} (hv : v ∈ E) : ∃ E' ∈ f7edges g, E' ≠ E ∧ v ∈ E' := by
  have key : ∀ {E E' : Finset α} {w : α}, w ∈ E' → w ∉ E → E' ≠ E :=
    fun hw hwE h => hwE (h ▸ hw)
  simp only [f7edges, Finset.mem_insert, Finset.mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv <;>
    rcases hv with rfl | rfl | rfl
  · exact ⟨{g 0, g 3, g 4}, by simp [f7edges], key (w := g 3) (by simp) (by simp [hg.eq_iff]), by simp⟩
  · exact ⟨{g 1, g 3, g 5}, by simp [f7edges], key (w := g 3) (by simp) (by simp [hg.eq_iff]), by simp⟩
  · exact ⟨{g 2, g 4, g 6}, by simp [f7edges], key (w := g 4) (by simp) (by simp [hg.eq_iff]), by simp⟩
  · exact ⟨{g 0, g 1, g 2}, by simp [f7edges], key (w := g 1) (by simp) (by simp [hg.eq_iff]), by simp⟩
  · exact ⟨{g 1, g 3, g 5}, by simp [f7edges], key (w := g 1) (by simp) (by simp [hg.eq_iff]), by simp⟩
  · exact ⟨{g 2, g 4, g 6}, by simp [f7edges], key (w := g 2) (by simp) (by simp [hg.eq_iff]), by simp⟩
  · exact ⟨{g 0, g 1, g 2}, by simp [f7edges], key (w := g 1) (by simp) (by simp [hg.eq_iff]), by simp⟩
  · exact ⟨{g 1, g 3, g 5}, by simp [f7edges], key (w := g 1) (by simp) (by simp [hg.eq_iff]), by simp⟩
  · exact ⟨{g 2, g 4, g 6}, by simp [f7edges], key (w := g 2) (by simp) (by simp [hg.eq_iff]), by simp⟩
  · exact ⟨{g 0, g 1, g 2}, by simp [f7edges], key (w := g 0) (by simp) (by simp [hg.eq_iff]), by simp⟩
  · exact ⟨{g 0, g 3, g 4}, by simp [f7edges], key (w := g 0) (by simp) (by simp [hg.eq_iff]), by simp⟩
  · exact ⟨{g 0, g 5, g 6}, by simp [f7edges], key (w := g 0) (by simp) (by simp [hg.eq_iff]), by simp⟩
  · exact ⟨{g 0, g 1, g 2}, by simp [f7edges], key (w := g 0) (by simp) (by simp [hg.eq_iff]), by simp⟩
  · exact ⟨{g 0, g 3, g 4}, by simp [f7edges], key (w := g 0) (by simp) (by simp [hg.eq_iff]), by simp⟩
  · exact ⟨{g 0, g 5, g 6}, by simp [f7edges], key (w := g 0) (by simp) (by simp [hg.eq_iff]), by simp⟩

theorem f7_card_le (g : Fin 7 → α) : (f7edges g).card ≤ 5 := by
  unfold f7edges
  have h1 := Finset.card_insert_le ({g 0, g 1, g 2} : Finset α)
    {{g 0, g 3, g 4}, {g 0, g 5, g 6}, {g 1, g 3, g 5}, {g 2, g 4, g 6}}
  have h2 := Finset.card_insert_le ({g 0, g 3, g 4} : Finset α)
    {{g 0, g 5, g 6}, {g 1, g 3, g 5}, {g 2, g 4, g 6}}
  have h3 := Finset.card_insert_le ({g 0, g 5, g 6} : Finset α)
    {{g 1, g 3, g 5}, {g 2, g 4, g 6}}
  have h4 := Finset.card_insert_le ({g 1, g 3, g 5} : Finset α) {{g 2, g 4, g 6}}
  have h5 := Finset.card_singleton ({g 2, g 4, g 6} : Finset α)
  omega

theorem exists_copy_of_not_F7Free {K : Finset (Finset α)} (h : ¬ F7Free K) :
    ∃ g : Fin 7 → α, Function.Injective g ∧ f7edges g ⊆ K := by
  by_contra hno
  apply h
  intro g hg hall
  apply hno
  refine ⟨g, hg, ?_⟩
  obtain ⟨h0, h1, h2, h3, h4⟩ := hall
  intro E hE
  simp only [f7edges, Finset.mem_insert, Finset.mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl <;> assumption

theorem not_subset_of_F7Free {K : Finset (Finset α)} (hK : F7Free K) {g : Fin 7 → α}
    (hg : Function.Injective g) : ¬ f7edges g ⊆ K := by
  intro h
  exact hK g hg ⟨h (by simp [f7edges]), h (by simp [f7edges]), h (by simp [f7edges]),
    h (by simp [f7edges]), h (by simp [f7edges])⟩

theorem fifth_edge {A : Finset (Finset α)} (hA5 : A.card ≤ 5)
    (hA2 : ∀ E ∈ A, ∀ v ∈ E, ∃ E' ∈ A, E' ≠ E ∧ v ∈ E')
    {P e₁ e₂ e₃ : Finset α} (hP : P ∈ A) (h₁ : e₁ ∈ A) (h₂ : e₂ ∈ A) (h₃ : e₃ ∈ A)
    (hP₁ : P ≠ e₁) (hP₂ : P ≠ e₂) (hP₃ : P ≠ e₃) (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃)
    (h₂₃ : e₂ ≠ e₃) {r₁ r₂ r₃ : α} (hr₁ : r₁ ∈ e₁) (hr₂ : r₂ ∈ e₂) (hr₃ : r₃ ∈ e₃)
    (hr₁' : r₁ ∉ P ∧ r₁ ∉ e₂ ∧ r₁ ∉ e₃) (hr₂' : r₂ ∉ P ∧ r₂ ∉ e₁ ∧ r₂ ∉ e₃)
    (hr₃' : r₃ ∉ P ∧ r₃ ∉ e₁ ∧ r₃ ∉ e₂) :
    ∃ q ∈ A, r₁ ∈ q ∧ r₂ ∈ q ∧ r₃ ∈ q := by
  obtain ⟨q₁, hq₁A, hq₁e, hrq₁⟩ := hA2 e₁ h₁ r₁ hr₁
  obtain ⟨q₂, hq₂A, hq₂e, hrq₂⟩ := hA2 e₂ h₂ r₂ hr₂
  obtain ⟨q₃, hq₃A, hq₃e, hrq₃⟩ := hA2 e₃ h₃ r₃ hr₃
  have hSA : ({P, e₁, e₂, e₃} : Finset (Finset α)) ⊆ A := by
    intro E hE
    simp only [Finset.mem_insert, Finset.mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption
  have hS4 : ({P, e₁, e₂, e₃} : Finset (Finset α)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hP₁, hP₂, hP₃]),
      Finset.card_insert_of_notMem (by simp [h₁₂, h₁₃]),
      Finset.card_insert_of_notMem (by simp [h₂₃]), Finset.card_singleton]
  have hle : (A \ {P, e₁, e₂, e₃}).card ≤ 1 := by
    have := Finset.card_sdiff_add_card_eq_card hSA
    omega
  have hout : ∀ q ∈ A, q ≠ P → q ≠ e₁ → q ≠ e₂ → q ≠ e₃ → q ∈ A \ {P, e₁, e₂, e₃} := by
    intro q hq h0 h1 h2 h3
    refine Finset.mem_sdiff.mpr ⟨hq, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h0, h1, h2, h3⟩
  have hq₁ := hout q₁ hq₁A (fun h => hr₁'.1 (h ▸ hrq₁)) hq₁e
    (fun h => hr₁'.2.1 (h ▸ hrq₁)) (fun h => hr₁'.2.2 (h ▸ hrq₁))
  have hq₂ := hout q₂ hq₂A (fun h => hr₂'.1 (h ▸ hrq₂)) (fun h => hr₂'.2.1 (h ▸ hrq₂))
    hq₂e (fun h => hr₂'.2.2 (h ▸ hrq₂))
  have hq₃ := hout q₃ hq₃A (fun h => hr₃'.1 (h ▸ hrq₃)) (fun h => hr₃'.2.1 (h ▸ hrq₃))
    (fun h => hr₃'.2.2 (h ▸ hrq₃)) hq₃e
  have e12 : q₁ = q₂ := Finset.card_le_one.mp hle q₁ hq₁ q₂ hq₂
  have e13 : q₁ = q₃ := Finset.card_le_one.mp hle q₁ hq₁ q₃ hq₃
  exact ⟨q₁, hq₁A, hrq₁, e12 ▸ hrq₂, e13 ▸ hrq₃⟩

theorem terms_le_one_of_three {H C : Finset (Finset α)} (hH : MinCounter H) {x : α}
    {p₁ p₂ p₃ r₁ r₂ r₃ : α}
    (hP : terms H C x = {p₁, p₂, p₃})
    (he₁ : ({x, p₁, r₁} : Finset α) ∈ H) (he₂ : ({x, p₂, r₂} : Finset α) ∈ H)
    (he₃ : ({x, p₃, r₃} : Finset α) ∈ H)
    (h₁₂ : ({x, p₁, r₁} : Finset α) ≠ {x, p₂, r₂}) (h₁₃ : ({x, p₁, r₁} : Finset α) ≠ {x, p₃, r₃})
    (h₂₃ : ({x, p₂, r₂} : Finset α) ≠ {x, p₃, r₃}) :
    ∀ e ∈ H, x ∈ e → (e ∩ terms H C x).card ≤ 1 := by
  have hL := hH.1.1
  have hTx : ∀ v ∈ terms H C x, v ≠ x := fun v hv => (mem_nbrs.mp (Finset.mem_inter.mp hv).2).1
  have hp₁ : p₁ ≠ x := hTx p₁ (by rw [hP]; simp)
  have hp₂ : p₂ ≠ x := hTx p₂ (by rw [hP]; simp)
  have hp₃ : p₃ ≠ x := hTx p₃ (by rw [hP]; simp)
  intro e he hxe
  have hu₁ : p₁ ∈ e → e = {x, p₁, r₁} := fun h =>
    eq_of_two_common hL he he₁ (Ne.symm hp₁) hxe h (by simp) (by simp)
  have hu₂ : p₂ ∈ e → e = {x, p₂, r₂} := fun h =>
    eq_of_two_common hL he he₂ (Ne.symm hp₂) hxe h (by simp) (by simp)
  have hu₃ : p₃ ∈ e → e = {x, p₃, r₃} := fun h =>
    eq_of_two_common hL he he₃ (Ne.symm hp₃) hxe h (by simp) (by simp)
  rw [hP]
  by_contra hlt
  have htwo : 1 < (e ∩ ({p₁, p₂, p₃} : Finset α)).card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp htwo
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at ha hb
  obtain ⟨hae, ha'⟩ := ha
  obtain ⟨hbe, hb'⟩ := hb
  rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl
  all_goals first
    | exact hab rfl
    | exact h₁₂ ((hu₁ hae).symm.trans (hu₂ hbe))
    | exact h₁₂ ((hu₁ hbe).symm.trans (hu₂ hae))
    | exact h₁₃ ((hu₁ hae).symm.trans (hu₃ hbe))
    | exact h₁₃ ((hu₁ hbe).symm.trans (hu₃ hae))
    | exact h₂₃ ((hu₂ hae).symm.trans (hu₃ hbe))
    | exact h₂₃ ((hu₂ hbe).symm.trans (hu₃ hae))

theorem lemma4b_r {H C : Finset (Finset α)} (hH : MinCounter H) {x : α}
    (hC : C ∈ comps (del H {x})) {p₁ p₂ p₃ r₁ r₂ r₃ : α}
    (hP : terms H C x = {p₁, p₂, p₃})
    (he₁ : ({x, p₁, r₁} : Finset α) ∈ H) (he₂ : ({x, p₂, r₂} : Finset α) ∈ H)
    (he₃ : ({x, p₃, r₃} : Finset α) ∈ H)
    (h₁₂ : ({x, p₁, r₁} : Finset α) ≠ {x, p₂, r₂}) (h₁₃ : ({x, p₁, r₁} : Finset α) ≠ {x, p₃, r₃})
    (h₂₃ : ({x, p₂, r₂} : Finset α) ≠ {x, p₃, r₃})
    (hnF : ¬ F7Free (insert {p₁, p₂, p₃} (H \ C))) : ({r₁, r₂, r₃} : Finset α) ∈ H := by
  have hL : IsL3 H := hH.1.1
  have hPC : ∀ v ∈ ({p₁, p₂, p₃} : Finset α), v ∈ verts C := by
    intro v hv
    rw [← hP] at hv
    exact (Finset.mem_inter.mp hv).1
  obtain ⟨hxp₁, hxr₁, hpr₁⟩ := triple_ne hL he₁
  obtain ⟨hxp₂, hxr₂, hpr₂⟩ := triple_ne hL he₂
  obtain ⟨hxp₃, hxr₃, hpr₃⟩ := triple_ne hL he₃
  have hu₁ : ∀ g ∈ H, x ∈ g → p₁ ∈ g → g = {x, p₁, r₁} := fun g hg hxg hpg =>
    eq_of_two_common hL hg he₁ hxp₁ hxg hpg (by simp) (by simp)
  have hu₂ : ∀ g ∈ H, x ∈ g → p₂ ∈ g → g = {x, p₂, r₂} := fun g hg hxg hpg =>
    eq_of_two_common hL hg he₂ hxp₂ hxg hpg (by simp) (by simp)
  have hu₃ : ∀ g ∈ H, x ∈ g → p₃ ∈ g → g = {x, p₃, r₃} := fun g hg hxg hpg =>
    eq_of_two_common hL hg he₃ hxp₃ hxg hpg (by simp) (by simp)
  obtain ⟨g, hg, hA⟩ := exists_copy_of_not_F7Free hnF
  have hPA : ({p₁, p₂, p₃} : Finset α) ∈ f7edges g := by
    by_contra hPA
    apply not_subset_of_F7Free hH.1.2 hg
    intro E hE
    rcases Finset.mem_insert.mp (hA hE) with h | h
    · exact absurd (h ▸ hE) hPA
    · exact (Finset.mem_sdiff.mp h).1
  have hek : ∀ p ∈ ({p₁, p₂, p₃} : Finset α), ∃ E ∈ f7edges g, E ∈ H ∧ x ∈ E ∧ p ∈ E := by
    intro p hp
    obtain ⟨E, hE, hEP, hpE⟩ := f7_two_edges hg hPA hp
    rcases Finset.mem_insert.mp (hA hE) with h | h
    · exact absurd h hEP
    · have hEH := (Finset.mem_sdiff.mp h).1
      rcases comp_or_x hC hEH (Finset.not_disjoint_iff.mpr ⟨p, hpE, hPC p hp⟩) with h' | h'
      · exact absurd h' (Finset.mem_sdiff.mp h).2
      · exact ⟨E, hE, hEH, h', hpE⟩
  obtain ⟨E₁, hE₁, hE₁H, hxE₁, hpE₁⟩ := hek p₁ (by simp)
  obtain ⟨E₂, hE₂, hE₂H, hxE₂, hpE₂⟩ := hek p₂ (by simp)
  obtain ⟨E₃, hE₃, hE₃H, hxE₃, hpE₃⟩ := hek p₃ (by simp)
  rw [hu₁ E₁ hE₁H hxE₁ hpE₁] at hE₁
  rw [hu₂ E₂ hE₂H hxE₂ hpE₂] at hE₂
  rw [hu₃ E₃ hE₃H hxE₃ hpE₃] at hE₃
  have hxP : x ∉ ({p₁, p₂, p₃} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hxp₁, hxp₂, hxp₃⟩
  have hP₁ : ({p₁, p₂, p₃} : Finset α) ≠ {x, p₁, r₁} := fun h => hxP (h ▸ by simp)
  have hP₂ : ({p₁, p₂, p₃} : Finset α) ≠ {x, p₂, r₂} := fun h => hxP (h ▸ by simp)
  have hP₃ : ({p₁, p₂, p₃} : Finset α) ≠ {x, p₃, r₃} := fun h => hxP (h ▸ by simp)
  have hsame : ∀ {e e' : Finset α}, e ∈ H → e' ∈ H → x ∈ e → x ∈ e' → ∀ {v : α}, v ≠ x →
      v ∈ e → v ∈ e' → e = e' := by
    intro e e' he he' hxe hxe' v hv hve hve'
    exact eq_of_two_common hL he he' (Ne.symm hv) hxe hve hxe' hve'
  have n₁₂ : r₁ ∉ ({x, p₂, r₂} : Finset α) := fun h =>
    h₁₂ (hsame he₁ he₂ (by simp) (by simp) (Ne.symm hxr₁) (by simp) h)
  have n₁₃ : r₁ ∉ ({x, p₃, r₃} : Finset α) := fun h =>
    h₁₃ (hsame he₁ he₃ (by simp) (by simp) (Ne.symm hxr₁) (by simp) h)
  have n₂₁ : r₂ ∉ ({x, p₁, r₁} : Finset α) := fun h =>
    h₁₂ (hsame he₁ he₂ (by simp) (by simp) (Ne.symm hxr₂) h (by simp))
  have n₂₃ : r₂ ∉ ({x, p₃, r₃} : Finset α) := fun h =>
    h₂₃ (hsame he₂ he₃ (by simp) (by simp) (Ne.symm hxr₂) (by simp) h)
  have n₃₁ : r₃ ∉ ({x, p₁, r₁} : Finset α) := fun h =>
    h₁₃ (hsame he₁ he₃ (by simp) (by simp) (Ne.symm hxr₃) h (by simp))
  have n₃₂ : r₃ ∉ ({x, p₂, r₂} : Finset α) := fun h =>
    h₂₃ (hsame he₂ he₃ (by simp) (by simp) (Ne.symm hxr₃) h (by simp))
  have m₁ : r₁ ∉ ({p₁, p₂, p₃} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h => hpr₁ h.symm, fun h => h₁₂ ?_, fun h => h₁₃ ?_⟩
    · exact hu₂ _ he₁ (by simp) (by rw [← h]; simp)
    · exact hu₃ _ he₁ (by simp) (by rw [← h]; simp)
  have m₂ : r₂ ∉ ({p₁, p₂, p₃} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h => h₁₂ ?_, fun h => hpr₂ h.symm, fun h => h₂₃ ?_⟩
    · exact (hu₁ _ he₂ (by simp) (by rw [← h]; simp)).symm
    · exact hu₃ _ he₂ (by simp) (by rw [← h]; simp)
  have m₃ : r₃ ∉ ({p₁, p₂, p₃} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h => h₁₃ ?_, fun h => h₂₃ ?_, fun h => hpr₃ h.symm⟩
    · exact (hu₁ _ he₃ (by simp) (by rw [← h]; simp)).symm
    · exact (hu₂ _ he₃ (by simp) (by rw [← h]; simp)).symm
  obtain ⟨q, hqA, hr₁q, hr₂q, hr₃q⟩ := fifth_edge (f7_card_le g)
    (fun E hE v hv => f7_two_edges hg hE hv) hPA hE₁ hE₂ hE₃ hP₁ hP₂ hP₃ h₁₂ h₁₃ h₂₃
    (by simp) (by simp) (by simp) ⟨m₁, n₁₂, n₁₃⟩ ⟨m₂, n₂₁, n₂₃⟩ ⟨m₃, n₃₁, n₃₂⟩
  have hqH : q ∈ H := by
    rcases Finset.mem_insert.mp (hA hqA) with h | h
    · exact absurd (h ▸ hr₁q) m₁
    · exact (Finset.mem_sdiff.mp h).1
  have hr12 : r₁ ≠ r₂ := fun h => n₁₂ (by rw [h]; simp)
  have hr13 : r₁ ≠ r₃ := fun h => n₁₃ (by rw [h]; simp)
  have hr23 : r₂ ≠ r₃ := fun h => n₂₃ (by rw [h]; simp)
  have hsub : ({r₁, r₂, r₃} : Finset α) ⊆ q := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  have hc3 : ({r₁, r₂, r₃} : Finset α).card = 3 :=
    Finset.card_eq_three.mpr ⟨r₁, r₂, r₃, hr12, hr13, hr23, rfl⟩
  have heq : ({r₁, r₂, r₃} : Finset α) = q :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hL.card3 q hqH, hc3])
  rw [heq]
  exact hqH

/-- Lemma 4(b): three terminals on three different edges `{x, pₖ, rₖ}`. -/
theorem lemma4b {H C : Finset (Finset α)} (hH : MinCounter H) {x : α} (hx : x ∈ verts H)
    (hC : C ∈ comps (del H {x})) (hCl : phi C ≤ 4) {p₁ p₂ p₃ r₁ r₂ r₃ : α}
    (hP : terms H C x = {p₁, p₂, p₃})
    (he₁ : ({x, p₁, r₁} : Finset α) ∈ H) (he₂ : ({x, p₂, r₂} : Finset α) ∈ H)
    (he₃ : ({x, p₃, r₃} : Finset α) ∈ H)
    (h₁₂ : ({x, p₁, r₁} : Finset α) ≠ {x, p₂, r₂}) (h₁₃ : ({x, p₁, r₁} : Finset α) ≠ {x, p₃, r₃})
    (h₂₃ : ({x, p₂, r₂} : Finset α) ≠ {x, p₃, r₃}) :
    C = {{p₁, p₂, p₃}} ∨ ({r₁, r₂, r₃} : Finset α) ∈ H := by
  have hL : IsL3 H := hH.1.1
  have hCH : C ⊆ H := comp_subset hC
  obtain ⟨hxp₁, -, -⟩ := triple_ne hL he₁
  obtain ⟨hxp₂, -, -⟩ := triple_ne hL he₂
  have hp12 : p₁ ≠ p₂ := fun h => h₁₂ (eq_of_two_common hL he₁ he₂ hxp₁ (by simp) (by simp)
    (by simp) (by rw [h]; simp))
  have hp13 : p₁ ≠ p₃ := fun h => h₁₃ (eq_of_two_common hL he₁ he₃ hxp₁ (by simp) (by simp)
    (by simp) (by rw [h]; simp))
  have hp23 : p₂ ≠ p₃ := fun h => h₂₃ (eq_of_two_common hL he₂ he₃ hxp₂ (by simp) (by simp)
    (by simp) (by rw [h]; simp))
  have hcard : ({p₁, p₂, p₃} : Finset α).card = 3 :=
    Finset.card_eq_three.mpr ⟨p₁, p₂, p₃, hp12, hp13, hp23, rfl⟩
  by_cases h2 : 2 ≤ C.card
  · right
    have hPf : terms H C x ⊆ {p₁, p₂, p₃} := by rw [hP]
    have hPne : (terms H C x).Nonempty := by rw [hP]; simp
    have hfresh : ∀ v ∈ ({p₁, p₂, p₃} : Finset α), v ∉ terms H C x → v ∉ verts H := by
      intro v hv hvP
      rw [hP] at hvP
      exact absurd hv hvP
    have hnA := glue_not_InA hH hx hC hCl hcard hPf hPne hfresh h2
    have hL' := IsL3_glue hH hC hcard hfresh
      (terms_le_one_of_three hH hP he₁ he₂ he₃ h₁₂ h₁₃ h₂₃)
    exact lemma4b_r hH hC hP he₁ he₂ he₃ h₁₂ h₁₃ h₂₃ (fun hF => hnA ⟨hL', hF⟩)
  · left
    have hC1 : C.card = 1 := by
      have := Finset.card_pos.mpr (nonempty_of_mem_comps hC)
      omega
    obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hC1
    have hcH : c ∈ H := hCH (Finset.mem_singleton_self c)
    have hsub : ({p₁, p₂, p₃} : Finset α) ⊆ c := by
      intro v hv
      rw [← hP] at hv
      have hv' := (Finset.mem_inter.mp hv).1
      simpa [verts] using hv'
    have hceq : ({p₁, p₂, p₃} : Finset α) = c :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hL.card3 c hcH, hcard])
    rw [hceq]

theorem comp_card_add_two_le {E : Finset (Finset α)} (h3 : ∀ e ∈ E, e.card = 3)
    (hsp : Sparse E) {C : Finset (Finset α)} (hC : C ∈ comps E) : C.card + 2 ≤ (verts C).card := by
  have hCE : C ⊆ E := (isClosedIn_of_mem_comps hC).1
  obtain ⟨e, he⟩ := nonempty_of_mem_comps hC
  have hev : e ⊆ verts C := fun v hv => mem_verts_of_mem he hv
  have h3C : 3 ≤ (verts C).card := by
    have := Finset.card_le_card hev
    rw [h3 e (hCE he)] at this
    exact this
  have hs := hsp (verts C) (by omega)
  have hsub : C ⊆ E.filter (· ⊆ verts C) := fun g hg =>
    Finset.mem_filter.mpr ⟨hCE hg, fun v hv => mem_verts_of_mem hg hv⟩
  have := Finset.card_le_card hsub
  omega

theorem sum_card_comps {E : Finset (Finset α)} (hne : ∀ e ∈ E, e.Nonempty) :
    ∑ C ∈ comps E, C.card = E.card := by
  have hdisj : ∀ C₁ ∈ comps E, ∀ C₂ ∈ comps E, C₁ ≠ C₂ → Disjoint (id C₁) (id C₂) := by
    intro C₁ h₁ C₂ h₂ hne12
    rw [Finset.disjoint_left]
    intro g hg₁ hg₂
    have hgE : g ∈ E := (isClosedIn_of_mem_comps h₁).1 hg₁
    obtain ⟨v, hv⟩ := hne g hgE
    have hd := comps_pairwiseDisjoint E (Finset.mem_coe.mpr h₁) (Finset.mem_coe.mpr h₂) hne12
    exact Finset.disjoint_left.mp hd (mem_verts_of_mem hg₁ hv) (mem_verts_of_mem hg₂ hv)
  have h := Finset.card_biUnion hdisj
  rw [biUnion_comps hne] at h
  simpa using h.symm

theorem sum_card_verts_comps {E : Finset (Finset α)} (hne : ∀ e ∈ E, e.Nonempty) :
    ∑ C ∈ comps E, (verts C).card = (verts E).card := by
  have hv : verts E = (comps E).biUnion verts := by
    conv_lhs => rw [← biUnion_comps hne]
    simp only [verts, Finset.biUnion_biUnion, id]
    rfl
  rw [hv, Finset.card_biUnion]
  intro C₁ h₁ C₂ h₂ hne12
  exact comps_pairwiseDisjoint E (Finset.mem_coe.mpr h₁) (Finset.mem_coe.mpr h₂) hne12

/-- Sparsity gives `m ≤ n − 2c`. -/
theorem card_add_two_ncomp_le {E : Finset (Finset α)} (h3 : ∀ e ∈ E, e.card = 3)
    (hsp : Sparse E) : E.card + 2 * ncomp E ≤ (verts E).card := by
  have hne : ∀ e ∈ E, e.Nonempty := fun e he => Finset.card_pos.mp (by rw [h3 e he]; norm_num)
  have h1 := sum_card_comps hne
  have h2 := sum_card_verts_comps hne
  have h3' : ∑ C ∈ comps E, (C.card + 2) ≤ ∑ C ∈ comps E, (verts C).card :=
    Finset.sum_le_sum fun C hC => comp_card_add_two_le h3 hsp hC
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h3'
  rw [ncomp_eq_card_comps]
  omega

/-- From the main theorem (`0 ≤ φ` on the class) and sparsity: `15τ + 6c ≤ 7n`. -/
theorem tau_bound_of_sparse (hmain : ∀ K : Finset (Finset α), InA K → 0 ≤ phi K)
    {E : Finset (Finset α)} (hE : InA E) (hsp : Sparse E) :
    15 * tau E + 6 * ncomp E ≤ 7 * (verts E).card := by
  have h := hmain E hE
  have h4 := card_add_two_ncomp_le hE.1.card3 hsp
  unfold phi at h
  omega

/-- A transversal with at most `7n/15` vertices, all inside `V(E)`. -/
theorem exists_small_transversal (hmain : ∀ K : Finset (Finset α), InA K → 0 ≤ phi K)
    {E : Finset (Finset α)} (hE : InA E) (hsp : Sparse E) :
    ∃ T : Finset α, IsTransversal E T ∧ T ⊆ verts E ∧ 15 * T.card ≤ 7 * (verts E).card := by
  obtain ⟨T, hT, hTv⟩ := exists_tauSet (InA.edges_nonempty hE)
  refine ⟨T, hT.1, hTv, ?_⟩
  have h := tau_bound_of_sparse hmain hE hsp
  rw [hT.2]
  omega

-- Lemma 5 (round M10, targets 1-20; checked with AXLE, v4.33.1)

theorem tau_empty : tau (∅ : Finset (Finset α)) = 0 := by
  have h := tau_le_card (E := (∅ : Finset (Finset α))) (T := ∅) (fun e he => by simp at he)
  simpa using h

theorem tau_biUnion (P : Finset (Finset (Finset α)))
    (hne : ∀ C ∈ P, ∀ e ∈ C, e.Nonempty)
    (hdisj : (P : Set (Finset (Finset α))).PairwiseDisjoint verts) :
    tau (P.biUnion id) = ∑ C ∈ P, tau C := by
  induction P using Finset.induction_on with
  | empty => simp [tau_empty]
  | @insert C P hCP ih =>
    have hneP : ∀ C' ∈ P, ∀ e ∈ C', e.Nonempty :=
      fun C' hC' => hne C' (Finset.mem_insert_of_mem hC')
    have hdisjP : (P : Set (Finset (Finset α))).PairwiseDisjoint verts :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert C P))
    have hneU : ∀ e ∈ P.biUnion id, e.Nonempty := by
      intro e he
      obtain ⟨C', hC', heC'⟩ := Finset.mem_biUnion.mp he
      exact hneP C' hC' e heC'
    have hCd : Disjoint (verts C) (verts (P.biUnion id)) := by
      rw [Finset.disjoint_left]
      intro w hwC hwP
      obtain ⟨e, he, hwe⟩ := mem_verts_iff_exists.mp hwP
      obtain ⟨C', hC', heC'⟩ := Finset.mem_biUnion.mp he
      have hne' : C ≠ C' := fun h => hCP (h ▸ hC')
      have hd := hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self C P))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hC')) hne'
      exact Finset.disjoint_left.mp hd hwC (mem_verts_of_mem heC' hwe)
    rw [Finset.biUnion_insert, id_eq, Finset.sum_insert hCP,
      tau_union_of_disjoint (hne C (Finset.mem_insert_self C P)) hneU hCd, ih hneP hdisjP]

theorem tau_eq_sum_comps {E : Finset (Finset α)} (hne : ∀ e ∈ E, e.Nonempty) :
    tau E = ∑ C ∈ comps E, tau C := by
  have hneC : ∀ C ∈ comps E, ∀ e ∈ C, e.Nonempty := by
    intro C hC e he
    unfold comps at hC
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hC
    exact hne e (mem_compOf.mp he).1
  have h := tau_biUnion (comps E) hneC (comps_pairwiseDisjoint E)
  rw [biUnion_comps hne] at h
  exact h

theorem one_le_tau {E : Finset (Finset α)} (hne : ∀ e ∈ E, e.Nonempty) (hE : E.Nonempty) :
    1 ≤ tau E := by
  obtain ⟨T, hT, -⟩ := exists_tauSet hne
  obtain ⟨e, he⟩ := hE
  obtain ⟨v, hv⟩ := hT.1 e he
  rw [← hT.2]
  exact Finset.card_pos.mpr ⟨v, (Finset.mem_inter.mp hv).2⟩

theorem card_comps_le_tau {E : Finset (Finset α)} (hne : ∀ e ∈ E, e.Nonempty) :
    (comps E).card ≤ tau E := by
  rw [tau_eq_sum_comps hne]
  have h : ∀ C ∈ comps E, 1 ≤ tau C := fun C hC =>
    one_le_tau (fun e he => hne e ((isClosedIn_of_mem_comps hC).1 he)) (nonempty_of_mem_comps hC)
  calc (comps E).card = ∑ C ∈ comps E, 1 := by simp
    _ ≤ ∑ C ∈ comps E, tau C := Finset.sum_le_sum h

theorem card_comps_add_one_le_tau {H : Finset (Finset α)} (hH : MinCounter H) {x : α}
    (hx : x ∈ verts H) : (comps (del H {x})).card + 1 ≤ tau H := by
  have hne := InA.edges_nonempty hH.1
  have hneD : ∀ e ∈ del H {x}, e.Nonempty := fun e he => hne e (Finset.mem_filter.mp he).1
  have h1 := card_comps_le_tau hneD
  have h2 := MinCounter.tau_del hH hx
  omega

theorem phi_nonneg_of_mem_comps {H : Finset (Finset α)} (hH : MinCounter H) {x : α}
    (hx : x ∈ verts H) {C : Finset (Finset α)} (hC : C ∈ comps (del H {x})) : 0 ≤ phi C := by
  have hCH := comp_subset hC
  obtain ⟨e₀, he₀, hxe₀⟩ := mem_verts_iff_exists.mp hx
  have he₀C : e₀ ∉ C := fun h => x_not_mem_of_mem_comp hC h hxe₀
  exact hH.2.2 C (InA.mono hH.1 hCH) (Finset.card_lt_card ⟨hCH, fun h => he₀C (h he₀)⟩)

theorem terms_nonempty {H : Finset (Finset α)} (hH : MinCounter H) {x : α} (hx : x ∈ verts H)
    {C : Finset (Finset α)} (hC : C ∈ comps (del H {x})) : (terms H C x).Nonempty := by
  by_contra hT
  apply lemma3_zero hH hx hC
  intro g hg hxg
  by_contra hgm
  obtain ⟨u, hug, huC⟩ := Finset.not_disjoint_iff.mp hgm
  have hux : u ≠ x := fun h => x_not_mem_verts_comp hC (h ▸ huC)
  exact hT ⟨u, Finset.mem_inter.mpr ⟨huC, mem_nbrs.mpr ⟨hux, g, hg, hxg, hug⟩⟩⟩

theorem two_le_card_terms {H : Finset (Finset α)} (hH : MinCounter H) {x : α}
    (hx : x ∈ verts H) {C : Finset (Finset α)} (hC : C ∈ comps (del H {x})) (hCl : phi C ≤ 4) :
    2 ≤ (terms H C x).card := by
  by_contra hlt
  have h1 : (terms H C x).card = 1 := by
    have := Finset.card_pos.mpr (terms_nonempty hH hx hC)
    omega
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
  have h3 := lemma3 hH hx hC hCl
  have hpx : p ≠ x := by
    have hpT : p ∈ terms H C x := by rw [hp]; exact Finset.mem_singleton_self p
    exact (mem_nbrs.mp (Finset.mem_inter.mp hpT).2).1
  have key : ∀ f ∈ H, x ∈ f → ¬ Disjoint f (verts C) → p ∈ f := by
    intro f hf hxf hfm
    obtain ⟨u, huf, huC⟩ := Finset.not_disjoint_iff.mp hfm
    have hux : u ≠ x := fun h => x_not_mem_verts_comp hC (h ▸ huC)
    have huT : u ∈ terms H C x :=
      Finset.mem_inter.mpr ⟨huC, mem_nbrs.mpr ⟨hux, f, hf, hxf, huf⟩⟩
    rw [hp, Finset.mem_singleton] at huT
    exact huT ▸ huf
  have hle : (H.filter (fun e => x ∈ e ∧ ¬ Disjoint e (verts C))).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro g hg g' hg'
    obtain ⟨hgH, hxg, hgm⟩ := Finset.mem_filter.mp hg
    obtain ⟨hg'H, hxg', hgm'⟩ := Finset.mem_filter.mp hg'
    exact eq_of_two_common hH.1.1 hgH hg'H (Ne.symm hpx) hxg (key g hgH hxg hgm) hxg'
      (key g' hg'H hxg' hgm')
  omega

theorem sum_card_terms_add_lost_le {H : Finset (Finset α)} (hH : MinCounter H) {x : α} :
    (∑ C ∈ comps (del H {x}), (terms H C x).card) +
      ((verts H \ verts (del H {x})).erase x).card ≤ 2 * deg H x := by
  have hdisj : ∀ C₁ ∈ comps (del H {x}), ∀ C₂ ∈ comps (del H {x}), C₁ ≠ C₂ →
      Disjoint (terms H C₁ x) (terms H C₂ x) := by
    intro C₁ h₁ C₂ h₂ hne
    have hd := comps_pairwiseDisjoint (del H {x}) (Finset.mem_coe.mpr h₁) (Finset.mem_coe.mpr h₂) hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    exact Finset.disjoint_left.mp hd (Finset.mem_inter.mp hv₁).1 (Finset.mem_inter.mp hv₂).1
  have hU : (comps (del H {x})).biUnion (fun C => terms H C x) ⊆ nbrs H x ∩ verts (del H {x}) := by
    intro v hv
    obtain ⟨C, hC, hvC⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨hvC', hvN⟩ := Finset.mem_inter.mp hvC
    obtain ⟨g, hg, hvg⟩ := mem_verts_iff_exists.mp hvC'
    exact Finset.mem_inter.mpr ⟨hvN, mem_verts_of_mem ((isClosedIn_of_mem_comps hC).1 hg) hvg⟩
  have hL : (verts H \ verts (del H {x})).erase x ⊆ nbrs H x \ verts (del H {x}) := by
    intro v hv
    refine Finset.mem_sdiff.mpr ⟨lost_subset_nbrs H x hv, ?_⟩
    exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hv)).2
  have h1 := Finset.card_biUnion hdisj
  have h2 := Finset.card_le_card hU
  have h3 := Finset.card_le_card hL
  have h4 := Finset.card_inter_add_card_sdiff (nbrs H x) (verts (del H {x}))
  have h5 := card_nbrs_le hH.1.1 x
  omega

theorem card_heavy_add_light (P : Finset (Finset (Finset α))) :
    (P.filter (fun C => 4 < phi C)).card + (P.filter (fun C => phi C ≤ 4)).card = P.card := by
  simpa [not_lt] using
    Finset.sum_filter_add_sum_filter_not P (fun C => 4 < phi C) (fun _ => (1 : ℕ))

/-- Lemma 5, inequality (i) (with `k = h + ℓ` components): `5h + 3i + 4d ≤ 9 + 2k`. -/
theorem lemma5_ineq_i {H : Finset (Finset α)} (hH : MinCounter H) {x : α} (hx : x ∈ verts H) :
    5 * ((comps (del H {x})).filter (fun C => 4 < phi C)).card +
      3 * ((verts H \ verts (del H {x})).erase x).card + 4 * deg H x ≤
      9 + 2 * (comps (del H {x})).card := by
  have h2 := lemma2_sum hH hx
  have hneg : phi H ≤ -1 := by have := hH.2.1; omega
  have hsplit := Finset.sum_filter_add_sum_filter_not (comps (del H {x})) (fun C => 4 < phi C) phi
  have hheavy : 5 * (((comps (del H {x})).filter (fun C => 4 < phi C)).card : ℤ) ≤
      ∑ C ∈ (comps (del H {x})).filter (fun C => 4 < phi C), phi C := by
    have := Finset.card_nsmul_le_sum ((comps (del H {x})).filter (fun C => 4 < phi C)) phi 5
      (fun C hC => by have := (Finset.mem_filter.mp hC).2; omega)
    simpa [nsmul_eq_mul, mul_comm] using this
  have hlight : 0 ≤ ∑ C ∈ (comps (del H {x})).filter (fun C => ¬ 4 < phi C), phi C :=
    Finset.sum_nonneg (fun C hC => phi_nonneg_of_mem_comps hH hx (Finset.mem_filter.mp hC).1)
  have key : (5 * ((comps (del H {x})).filter (fun C => 4 < phi C)).card +
      3 * ((verts H \ verts (del H {x})).erase x).card + 4 * deg H x : ℤ) ≤
      9 + 2 * (comps (del H {x})).card := by
    linarith
  exact_mod_cast key

/-- Lemma 5, inequality (ii): `2ℓ + h + i ≤ 2d`. -/
theorem lemma5_ineq_ii {H : Finset (Finset α)} (hH : MinCounter H) {x : α} (hx : x ∈ verts H) :
    2 * ((comps (del H {x})).filter (fun C => phi C ≤ 4)).card +
      ((comps (del H {x})).filter (fun C => 4 < phi C)).card +
      ((verts H \ verts (del H {x})).erase x).card ≤ 2 * deg H x := by
  have h1 := sum_card_terms_add_lost_le hH (x := x)
  have hsplit := Finset.sum_filter_add_sum_filter_not (comps (del H {x})) (fun C => phi C ≤ 4)
    (fun C => (terms H C x).card)
  have hl : 2 * ((comps (del H {x})).filter (fun C => phi C ≤ 4)).card ≤
      ∑ C ∈ (comps (del H {x})).filter (fun C => phi C ≤ 4), (terms H C x).card := by
    have := Finset.card_nsmul_le_sum ((comps (del H {x})).filter (fun C => phi C ≤ 4))
      (fun C => (terms H C x).card) 2
      (fun C hC => two_le_card_terms hH hx (Finset.mem_filter.mp hC).1 (Finset.mem_filter.mp hC).2)
    simpa [smul_eq_mul, mul_comm] using this
  have hh : ((comps (del H {x})).filter (fun C => ¬ phi C ≤ 4)).card ≤
      ∑ C ∈ (comps (del H {x})).filter (fun C => ¬ phi C ≤ 4), (terms H C x).card := by
    have := Finset.card_nsmul_le_sum ((comps (del H {x})).filter (fun C => ¬ phi C ≤ 4))
      (fun C => (terms H C x).card) 1
      (fun C hC => Finset.card_pos.mpr (terms_nonempty hH hx (Finset.mem_filter.mp hC).1))
    simpa using this
  have hfe : (comps (del H {x})).filter (fun C => ¬ phi C ≤ 4) =
      (comps (del H {x})).filter (fun C => 4 < phi C) := by
    apply Finset.filter_congr
    intro C _
    exact not_le
  rw [hfe] at hh hsplit
  omega

theorem eq_two_of_sum_le {ι : Type*} {s : Finset ι} {f : ι → ℕ} (hge : ∀ i ∈ s, 2 ≤ f i)
    (hsum : ∑ i ∈ s, f i ≤ 2 * s.card) : ∀ i ∈ s, f i = 2 := by
  classical
  intro i hi
  by_contra hne
  have h3 : 3 ≤ f i := by have := hge i hi; omega
  have hrest : (s.erase i).card • 2 ≤ ∑ j ∈ s.erase i, f j :=
    Finset.card_nsmul_le_sum (s.erase i) f 2 (fun j hj => hge j (Finset.mem_of_mem_erase hj))
  rw [smul_eq_mul] at hrest
  have hsplit := Finset.add_sum_erase s f hi
  have hcard := Finset.card_erase_add_one hi
  omega

theorem card_comps_meeting_le_two {H : Finset (Finset α)} (hH : MinCounter H) {x : α}
    {e : Finset α} (he : e ∈ H) (hxe : x ∈ e) :
    ((comps (del H {x})).filter (fun C => ¬ Disjoint e (verts C))).card ≤ 2 := by
  have : Nonempty α := ⟨x⟩
  have hpick : ∀ C ∈ (comps (del H {x})).filter (fun C => ¬ Disjoint e (verts C)),
      ∃ v ∈ e.erase x, v ∈ verts C := by
    intro C hC
    obtain ⟨hC', hmeet⟩ := Finset.mem_filter.mp hC
    obtain ⟨v, hve, hvC⟩ := Finset.not_disjoint_iff.mp hmeet
    have hvx : v ≠ x := fun h => x_not_mem_verts_comp hC' (h ▸ hvC)
    exact ⟨v, Finset.mem_erase.mpr ⟨hvx, hve⟩, hvC⟩
  choose! f hf hfC using hpick
  have hinj : Set.InjOn f ((comps (del H {x})).filter (fun C => ¬ Disjoint e (verts C)) :
      Set (Finset (Finset α))) := by
    intro C₁ h₁ C₂ h₂ heq
    rw [Finset.mem_coe] at h₁ h₂
    by_contra hne
    have hd := comps_pairwiseDisjoint (del H {x}) (Finset.mem_coe.mpr (Finset.mem_filter.mp h₁).1)
      (Finset.mem_coe.mpr (Finset.mem_filter.mp h₂).1) hne
    exact Finset.disjoint_left.mp hd (hfC C₁ h₁) (heq ▸ hfC C₂ h₂)
  have hle := Finset.card_le_card_of_injOn f (fun C hC => hf C hC) hinj
  have h3 : (e.erase x).card = 2 := by
    rw [Finset.card_erase_of_mem hxe, hH.1.1.card3 e he]
  omega

/-- Hall's theorem: different light components of `H - x` can be matched to different edges
through `x` that meet them. -/
theorem exists_xedge_injOn {H : Finset (Finset α)} (hH : MinCounter H) {x : α}
    (hx : x ∈ verts H) (hlight : ∀ C ∈ comps (del H {x}), phi C ≤ 4) :
    ∃ f : Finset (Finset α) → Finset α,
      (∀ C ∈ comps (del H {x}), f C ∈ H ∧ x ∈ f C ∧ ¬ Disjoint (f C) (verts C)) ∧
      Set.InjOn f (comps (del H {x}) : Set (Finset (Finset α))) := by
  classical
  set P := comps (del H {x})
  let t : P → Finset (Finset α) := fun C => H.filter (fun e => x ∈ e ∧ ¬ Disjoint e (verts C.1))
  have hall : ∀ s : Finset P, s.card ≤ (s.biUnion t).card := by
    intro s
    have hm : ∀ C ∈ s, 2 ≤ ((s.biUnion t).bipartiteAbove (fun C e => e ∈ t C) C).card := by
      intro C hC
      calc 2 ≤ (t C).card := lemma3 hH hx C.2 (hlight C.1 C.2)
        _ ≤ _ := by
          apply Finset.card_le_card
          intro e he
          change e ∈ (s.biUnion t).filter (fun e => e ∈ t C)
          exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨C, hC, he⟩, he⟩
    have hn : ∀ e ∈ s.biUnion t, (s.bipartiteBelow (fun C e => e ∈ t C) e).card ≤ 2 := by
      intro e he
      obtain ⟨C₀, -, he₀⟩ := Finset.mem_biUnion.mp he
      obtain ⟨heH, hxe, -⟩ := Finset.mem_filter.mp he₀
      have hmaps : ∀ C ∈ s.bipartiteBelow (fun C e => e ∈ t C) e,
          C.1 ∈ P.filter (fun C => ¬ Disjoint e (verts C)) := by
        intro C hC
        change C ∈ s.filter (fun C => e ∈ t C) at hC
        have hCe := (Finset.mem_filter.mp hC).2
        exact Finset.mem_filter.mpr ⟨C.2, (Finset.mem_filter.mp hCe).2.2⟩
      have hinj : Set.InjOn (fun C : P => C.1)
          (s.bipartiteBelow (fun C e => e ∈ t C) e : Set P) := fun C₁ _ C₂ _ h => Subtype.ext h
      exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans
        (card_comps_meeting_le_two hH heH hxe)
    have := Finset.card_mul_le_card_mul (fun (C : P) (e : Finset α) => e ∈ t C) hm hn
    omega
  obtain ⟨f, hfinj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
  refine ⟨fun C => if h : C ∈ P then f ⟨C, h⟩ else ∅, ?_, ?_⟩
  · intro C hC
    simp only [dite_eq_left hC]
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp (hft ⟨C, hC⟩)
    exact ⟨h1, h2, h3⟩
  · intro C₁ h₁ C₂ h₂ heq
    rw [Finset.mem_coe] at h₁ h₂
    simp only [dite_eq_left h₁, dite_eq_left h₂] at heq
    exact congrArg Subtype.val (hfinj heq)

/-- If every component of `H - x` is light with exactly two terminals and there are `deg x` of
them, then `τ(H) ≤ deg x` (the even cycles step of Lemma 5). -/
theorem tau_le_deg_of_critical [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H) {x : α}
    (hx : x ∈ verts H) (hlight : ∀ C ∈ comps (del H {x}), phi C ≤ 4)
    (htwo : ∀ C ∈ comps (del H {x}), (terms H C x).card = 2)
    (hk : (comps (del H {x})).card = deg H x) : tau H ≤ deg H x := by
  classical
  obtain ⟨f, hf, hfinj⟩ := exists_xedge_injOn hH hx hlight
  have hsingle : ∀ C ∈ comps (del H {x}), ∃ c ∈ H, C = {c} := by
    intro C hC
    obtain ⟨p, p', hpp', hP⟩ := Finset.card_eq_two.mp (htwo C hC)
    obtain ⟨c, hc, hCc, -, -⟩ := lemma4a hH hx hC (hlight C hC) hpp' hP
    exact ⟨c, hc, hCc⟩
  have himg : (comps (del H {x})).image f = H.filter (x ∈ ·) := by
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_filter.mpr ⟨(hf C hC).1, (hf C hC).2.1⟩
    · rw [Finset.card_image_of_injOn hfinj, hk]
      exact le_rfl
  have hpick : ∀ C ∈ comps (del H {x}), ∃ v, v ∈ f C ∧ v ∈ verts C := fun C hC =>
    Finset.not_disjoint_iff.mp (hf C hC).2.2
  have : Nonempty α := ⟨x⟩
  choose! v hvf hvC using hpick
  have htr : IsTransversal H ((comps (del H {x})).image v) := by
    intro g hg
    by_cases hxg : x ∈ g
    · have hgimg : g ∈ (comps (del H {x})).image f := by
        rw [himg]
        exact Finset.mem_filter.mpr ⟨hg, hxg⟩
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hgimg
      exact ⟨v C, Finset.mem_inter.mpr ⟨hvf C hC, Finset.mem_image_of_mem v hC⟩⟩
    · have hgD : g ∈ del H {x} :=
        Finset.mem_filter.mpr ⟨hg, Finset.disjoint_singleton_right.mpr hxg⟩
      have hneD : ∀ e ∈ del H {x}, e.Nonempty :=
        fun e he => InA.edges_nonempty hH.1 e (Finset.mem_filter.mp he).1
      have hgU : g ∈ (comps (del H {x})).biUnion id := by
        rw [biUnion_comps hneD]
        exact hgD
      obtain ⟨C, hC, hgC⟩ := Finset.mem_biUnion.mp hgU
      obtain ⟨c, -, hCc⟩ := hsingle C hC
      have hverts : verts C = c := by simp [hCc, verts]
      have hvc : v C ∈ c := hverts ▸ hvC C hC
      have hgc : g = c := by
        rw [hCc] at hgC
        simpa using hgC
      exact ⟨v C, Finset.mem_inter.mpr ⟨hgc ▸ hvc, Finset.mem_image_of_mem v hC⟩⟩
  calc tau H ≤ ((comps (del H {x})).image v).card := tau_le_card htr
    _ ≤ (comps (del H {x})).card := Finset.card_image_le
    _ = deg H x := hk

theorem not_critical [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H) {x : α}
    (hx : x ∈ verts H) (hlight : ∀ C ∈ comps (del H {x}), phi C ≤ 4)
    (htwo : ∀ C ∈ comps (del H {x}), (terms H C x).card = 2)
    (hk : (comps (del H {x})).card = deg H x) : False := by
  have h1 := tau_le_deg_of_critical hH hx hlight htwo hk
  have h2 := card_comps_add_one_le_tau hH hx
  omega

/-- Lemma 5: every vertex has degree at most 3. -/
theorem lemma5 [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H) (x : α) : deg H x ≤ 3 := by
  by_cases hx : x ∈ verts H
  · have hi := lemma5_ineq_i hH hx
    have hii := lemma5_ineq_ii hH hx
    have hkl := card_heavy_add_light (comps (del H {x}))
    by_contra h4
    have hd : deg H x = 4 := by omega
    have hh0 : ((comps (del H {x})).filter (fun C => 4 < phi C)).card = 0 := by omega
    have hl : ∀ C ∈ comps (del H {x}), phi C ≤ 4 := by
      intro C hC
      by_contra hC4
      have hmem : C ∈ (comps (del H {x})).filter (fun C => 4 < phi C) :=
        Finset.mem_filter.mpr ⟨hC, not_le.mp hC4⟩
      rw [Finset.card_eq_zero.mp hh0] at hmem
      simp at hmem
    have hsum := sum_card_terms_add_lost_le hH (x := x)
    have htwo : ∀ C ∈ comps (del H {x}), (terms H C x).card = 2 :=
      eq_two_of_sum_le (fun C hC => two_le_card_terms hH hx hC (hl C hC)) (by omega)
    exact not_critical hH hx hl htwo (by omega)
  · have hfil : H.filter (x ∈ ·) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro e he hxe
      exact hx (mem_verts_of_mem he hxe)
    unfold deg
    rw [hfil]
    simp

/-- Lemma 5, degree 3: `H - u` has exactly two components, both light, no vertex is lost,
`φ(C₁) + φ(C₂) = φ(H) + 2` and `τ(H) = τ(C₁) + τ(C₂) + 1`. -/
theorem lemma5_three [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H) {u : α}
    (hu3 : deg H u = 3) :
    (comps (del H {u})).card = 2 ∧ (∀ C ∈ comps (del H {u}), phi C ≤ 4) ∧
      (verts H \ verts (del H {u})).erase u = ∅ ∧
      (∑ C ∈ comps (del H {u}), phi C) = phi H + 2 ∧
      tau H = (∑ C ∈ comps (del H {u}), tau C) + 1 := by
  have hu : u ∈ verts H := by
    have hpos : 0 < (H.filter (u ∈ ·)).card := by
      have hdeg : deg H u = (H.filter (u ∈ ·)).card := rfl
      omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
    exact mem_verts_of_mem (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2
  have hi := lemma5_ineq_i hH hu
  have hii := lemma5_ineq_ii hH hu
  have hkl := card_heavy_add_light (comps (del H {u}))
  have hh0 : ((comps (del H {u})).filter (fun C => 4 < phi C)).card = 0 := by omega
  have hi0 : ((verts H \ verts (del H {u})).erase u).card = 0 := by omega
  have hl : ∀ C ∈ comps (del H {u}), phi C ≤ 4 := by
    intro C hC
    by_contra hC4
    have hmem : C ∈ (comps (del H {u})).filter (fun C => 4 < phi C) :=
      Finset.mem_filter.mpr ⟨hC, not_le.mp hC4⟩
    rw [Finset.card_eq_zero.mp hh0] at hmem
    simp at hmem
  have hk2 : (comps (del H {u})).card = 2 := by
    by_contra hk
    have hsum := sum_card_terms_add_lost_le hH (x := u)
    have htwo : ∀ C ∈ comps (del H {u}), (terms H C u).card = 2 :=
      eq_two_of_sum_le (fun C hC => two_le_card_terms hH hu hC (hl C hC)) (by omega)
    exact not_critical hH hu hl htwo (by omega)
  have hne := InA.edges_nonempty hH.1
  have hneD : ∀ e ∈ del H {u}, e.Nonempty := fun e he => hne e (Finset.mem_filter.mp he).1
  refine ⟨hk2, hl, Finset.card_eq_zero.mp hi0, ?_, ?_⟩
  · have h2 := lemma2_sum hH hu
    rw [hk2, hu3, hi0] at h2
    push_cast at h2
    linarith
  · rw [← tau_eq_sum_comps hneD]
    exact (MinCounter.tau_del hH hu).symm

-- Lemma 6: definitions

/-- `u` has exactly the three edges `{u, aₖ, bₖ}` (`k = 1, 2, 3`), and they are different. -/
structure Star3 (H : Finset (Finset α)) (u a₁ b₁ a₂ b₂ a₃ b₃ : α) : Prop where
  mem₁ : ({u, a₁, b₁} : Finset α) ∈ H
  mem₂ : ({u, a₂, b₂} : Finset α) ∈ H
  mem₃ : ({u, a₃, b₃} : Finset α) ∈ H
  ne₁₂ : ({u, a₁, b₁} : Finset α) ≠ {u, a₂, b₂}
  ne₁₃ : ({u, a₁, b₁} : Finset α) ≠ {u, a₃, b₃}
  ne₂₃ : ({u, a₂, b₂} : Finset α) ≠ {u, a₃, b₃}
  eq_of_mem : ∀ e ∈ H, u ∈ e → e = {u, a₁, b₁} ∨ e = {u, a₂, b₂} ∨ e = {u, a₃, b₃}

/-- `p` and `q` are incompatible in `K`: no `τ`-set of `K` contains both. -/
def Incomp (K : Finset (Finset α)) (p q : α) : Prop :=
  ∀ T : Finset α, IsTauSet K T → ¬ (p ∈ T ∧ q ∈ T)

/-- `H - u` consists of the single edge `f` (the cap of `u`) and one more component `K`, with
`m(K) = m(H) - 4`, `τ(H) = τ(K) + 2` and `φ(K) = φ(H) + 2`; `K` is connected and in `𝒜`. -/
structure CapSplit (H : Finset (Finset α)) (u : α) (f : Finset α) (K : Finset (Finset α)) : Prop where
  comps_eq : comps (del H {u}) = {{f}, K}
  ne : ({f} : Finset (Finset α)) ≠ K
  mem : f ∈ H
  card_eq : K.card + 4 = H.card
  tau_eq : tau H = tau K + 2
  phi_eq : phi K = phi H + 2
  conn : ncomp K = 1
  inA : InA K

/-- Type I at `u` (Lemma 6): the cap is `{a₁, a₂, z}` with `deg z = 1`; the other component `K`
contains `b₁, b₂, a₃, b₃`, and each of `b₁, b₂` is incompatible in `K` with each of `a₃, b₃`. -/
def TypeI (H : Finset (Finset α)) (u a₁ b₁ a₂ b₂ a₃ b₃ z : α) (K : Finset (Finset α)) : Prop :=
  Star3 H u a₁ b₁ a₂ b₂ a₃ b₃ ∧ CapSplit H u {a₁, a₂, z} K ∧ deg H z = 1 ∧
    b₁ ∈ verts K ∧ b₂ ∈ verts K ∧ a₃ ∈ verts K ∧ b₃ ∈ verts K ∧
    Incomp K b₁ a₃ ∧ Incomp K b₁ b₃ ∧ Incomp K b₂ a₃ ∧ Incomp K b₂ b₃

/-- Type II at `u` (Lemma 6): the cap is `{a₁, a₂, a₃}`, `{b₁, b₂, b₃}` is not an edge, and
`b₁, b₂, b₃` lie in the other component `K` and are pairwise incompatible there. -/
def TypeII (H : Finset (Finset α)) (u a₁ b₁ a₂ b₂ a₃ b₃ : α) (K : Finset (Finset α)) : Prop :=
  Star3 H u a₁ b₁ a₂ b₂ a₃ b₃ ∧ CapSplit H u {a₁, a₂, a₃} K ∧ ({b₁, b₂, b₃} : Finset α) ∉ H ∧
    b₁ ∈ verts K ∧ b₂ ∈ verts K ∧ b₃ ∈ verts K ∧
    Incomp K b₁ b₂ ∧ Incomp K b₁ b₃ ∧ Incomp K b₂ b₃

-- Lemma 6 (round M11, targets 29-68; checked with AXLE, v4.33.1)

theorem exists_eq_triple {e : Finset α} {u : α} (he : e.card = 3) (hu : u ∈ e) :
    ∃ a b : α, u ≠ a ∧ u ≠ b ∧ a ≠ b ∧ e = {u, a, b} := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp he
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl
  · exact ⟨y, z, hxy, hxz, hyz, rfl⟩
  · refine ⟨x, z, Ne.symm hxy, hyz, hxz, ?_⟩
    ext w
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · refine ⟨x, y, Ne.symm hxz, Ne.symm hyz, hxy, ?_⟩
    ext w
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto

theorem exists_third {H : Finset (Finset α)} (hL : IsL3 H) {e : Finset α} (he : e ∈ H)
    {u v : α} (hu : u ∈ e) (hv : v ∈ e) (huv : u ≠ v) : ∃ w : α, u ≠ w ∧ v ≠ w ∧ e = {u, v, w} := by
  obtain ⟨a, b, hua, hub, hab, rfl⟩ := exists_eq_triple (hL.card3 e he) hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact absurd rfl huv
  · exact ⟨b, hub, hab, rfl⟩
  · refine ⟨a, hua, Ne.symm hab, ?_⟩
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto

theorem tau_singleton {e : Finset α} (he : e.card = 3) : tau ({e} : Finset (Finset α)) = 1 := by
  have hne : e.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x, hx⟩ := hne
  have h1 : tau ({e} : Finset (Finset α)) ≤ 1 := by
    have h := tau_le_card (E := {e}) (T := {x}) (by
      intro f hf
      rw [Finset.mem_singleton] at hf
      subst hf
      exact ⟨x, Finset.mem_inter.mpr ⟨hx, Finset.mem_singleton_self x⟩⟩)
    simpa using h
  have h2 := one_le_tau (E := {e}) (by
    intro f hf
    rw [Finset.mem_singleton] at hf
    subst hf
    exact ⟨x, hx⟩) (Finset.singleton_nonempty e)
  omega

theorem mem_verts_of_deg_pos {H : Finset (Finset α)} {u : α} (hu : 0 < deg H u) :
    u ∈ verts H := by
  have h : 0 < (H.filter (u ∈ ·)).card := hu
  obtain ⟨e, he⟩ := Finset.card_pos.mp h
  obtain ⟨heH, hue⟩ := Finset.mem_filter.mp he
  exact mem_verts_of_mem heH hue

theorem del_eq_union {E C K : Finset (Finset α)} (hne : ∀ e ∈ E, e.Nonempty)
    (h : comps E = {C, K}) : E = C ∪ K := by
  have h1 := biUnion_comps hne
  rw [h] at h1
  rw [← h1]
  ext e
  simp

theorem disjoint_verts_of_comps {E C₁ C₂ : Finset (Finset α)} (h₁ : C₁ ∈ comps E)
    (h₂ : C₂ ∈ comps E) (hne : C₁ ≠ C₂) : Disjoint (verts C₁) (verts C₂) := by
  have h := comps_pairwiseDisjoint E (Finset.mem_coe.mpr h₁) (Finset.mem_coe.mpr h₂) hne
  exact h

theorem disjoint_of_comps {E C₁ C₂ : Finset (Finset α)} (hne : ∀ e ∈ E, e.Nonempty)
    (h₁ : C₁ ∈ comps E) (h₂ : C₂ ∈ comps E) (h : C₁ ≠ C₂) : Disjoint C₁ C₂ := by
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  have hd := disjoint_verts_of_comps h₁ h₂ h
  have heE : e ∈ E := (isClosedIn_of_mem_comps h₁).1 he₁
  obtain ⟨x, hx⟩ := hne e heE
  exact Finset.disjoint_left.mp hd (mem_verts_of_mem he₁ hx) (mem_verts_of_mem he₂ hx)

theorem isTransversal_mono {E : Finset (Finset α)} {T T' : Finset α} (hTT' : T ⊆ T')
    (hT : IsTransversal E T) : IsTransversal E T' := by
  intro e he
  obtain ⟨x, hx⟩ := hT e he
  exact ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hTT' (Finset.mem_inter.mp hx).2⟩⟩

/-- Three different edges through a vertex of degree 3, in any order and orientation. -/
theorem star3_of_edges {H : Finset (Finset α)} {u : α} (hu3 : deg H u = 3)
    {a₁ b₁ a₂ b₂ a₃ b₃ : α} (h₁ : ({u, a₁, b₁} : Finset α) ∈ H)
    (h₂ : ({u, a₂, b₂} : Finset α) ∈ H) (h₃ : ({u, a₃, b₃} : Finset α) ∈ H)
    (h₁₂ : ({u, a₁, b₁} : Finset α) ≠ {u, a₂, b₂}) (h₁₃ : ({u, a₁, b₁} : Finset α) ≠ {u, a₃, b₃})
    (h₂₃ : ({u, a₂, b₂} : Finset α) ≠ {u, a₃, b₃}) : Star3 H u a₁ b₁ a₂ b₂ a₃ b₃ := by
  refine ⟨h₁, h₂, h₃, h₁₂, h₁₃, h₂₃, ?_⟩
  intro e he hue
  have hsub : ({{u, a₁, b₁}, {u, a₂, b₂}, {u, a₃, b₃}} : Finset (Finset α)) ⊆
      H.filter (u ∈ ·) := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨h₁, by simp⟩
    · exact Finset.mem_filter.mpr ⟨h₂, by simp⟩
    · exact Finset.mem_filter.mpr ⟨h₃, by simp⟩
  have h3 : ({{u, a₁, b₁}, {u, a₂, b₂}, {u, a₃, b₃}} : Finset (Finset α)).card = 3 :=
    Finset.card_eq_three.mpr ⟨_, _, _, h₁₂, h₁₃, h₂₃, rfl⟩
  have hd : (H.filter (u ∈ ·)).card = 3 := hu3
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hmem : e ∈ H.filter (u ∈ ·) := Finset.mem_filter.mpr ⟨he, hue⟩
  rw [← heq] at hmem
  simpa using hmem

theorem exists_star3 {H : Finset (Finset α)} (hL : IsL3 H) {u : α} (hu3 : deg H u = 3) :
    ∃ a₁ b₁ a₂ b₂ a₃ b₃ : α, Star3 H u a₁ b₁ a₂ b₂ a₃ b₃ := by
  have h3 : (H.filter (u ∈ ·)).card = 3 := hu3
  obtain ⟨e₁, e₂, e₃, h12, h13, h23, hE⟩ := Finset.card_eq_three.mp h3
  have hmem : ∀ e ∈ ({e₁, e₂, e₃} : Finset (Finset α)), e ∈ H ∧ u ∈ e := by
    intro e he
    rw [← hE] at he
    exact Finset.mem_filter.mp he
  obtain ⟨he₁, hu₁⟩ := hmem e₁ (by simp)
  obtain ⟨he₂, hu₂⟩ := hmem e₂ (by simp)
  obtain ⟨he₃, hu₃⟩ := hmem e₃ (by simp)
  obtain ⟨a₁, b₁, -, -, -, rfl⟩ := exists_eq_triple (hL.card3 e₁ he₁) hu₁
  obtain ⟨a₂, b₂, -, -, -, rfl⟩ := exists_eq_triple (hL.card3 e₂ he₂) hu₂
  obtain ⟨a₃, b₃, -, -, -, rfl⟩ := exists_eq_triple (hL.card3 e₃ he₃) hu₃
  exact ⟨a₁, b₁, a₂, b₂, a₃, b₃, star3_of_edges hu3 he₁ he₂ he₃ h12 h13 h23⟩

/-- The seven vertices `u, a₁, b₁, a₂, b₂, a₃, b₃` are distinct. -/
theorem Star3.distinct {H : Finset (Finset α)} (hL : IsL3 H) {u a₁ b₁ a₂ b₂ a₃ b₃ : α}
    (hs : Star3 H u a₁ b₁ a₂ b₂ a₃ b₃) :
    (u ≠ a₁ ∧ u ≠ b₁ ∧ u ≠ a₂ ∧ u ≠ b₂ ∧ u ≠ a₃ ∧ u ≠ b₃) ∧
      (a₁ ≠ b₁ ∧ a₁ ≠ a₂ ∧ a₁ ≠ b₂ ∧ a₁ ≠ a₃ ∧ a₁ ≠ b₃) ∧
      (b₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ b₁ ≠ a₃ ∧ b₁ ≠ b₃) ∧
      (a₂ ≠ b₂ ∧ a₂ ≠ a₃ ∧ a₂ ≠ b₃) ∧ (b₂ ≠ a₃ ∧ b₂ ≠ b₃) ∧ a₃ ≠ b₃ := by
  obtain ⟨hua₁, hub₁, hab₁⟩ := triple_ne hL hs.mem₁
  obtain ⟨hua₂, hub₂, hab₂⟩ := triple_ne hL hs.mem₂
  obtain ⟨hua₃, hub₃, hab₃⟩ := triple_ne hL hs.mem₃
  have key : ∀ {p q r s : α}, ({u, p, q} : Finset α) ∈ H → ({u, r, s} : Finset α) ∈ H →
      ({u, p, q} : Finset α) ≠ {u, r, s} → u ≠ p → u ≠ q →
      p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s := by
    intro p q r s h₁ h₂ hne hup huq
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> subst h <;> apply hne
    · exact eq_of_two_common hL h₁ h₂ hup (by simp) (by simp) (by simp) (by simp)
    · exact eq_of_two_common hL h₁ h₂ hup (by simp) (by simp) (by simp) (by simp)
    · exact eq_of_two_common hL h₁ h₂ huq (by simp) (by simp) (by simp) (by simp)
    · exact eq_of_two_common hL h₁ h₂ huq (by simp) (by simp) (by simp) (by simp)
  obtain ⟨h1, h2, h3, h4⟩ := key hs.mem₁ hs.mem₂ hs.ne₁₂ hua₁ hub₁
  obtain ⟨h5, h6, h7, h8⟩ := key hs.mem₁ hs.mem₃ hs.ne₁₃ hua₁ hub₁
  obtain ⟨h9, h10, h11, h12⟩ := key hs.mem₂ hs.mem₃ hs.ne₂₃ hua₂ hub₂
  exact ⟨⟨hua₁, hub₁, hua₂, hub₂, hua₃, hub₃⟩, ⟨hab₁, h1, h2, h5, h6⟩, ⟨h3, h4, h7, h8⟩,
    ⟨hab₂, h9, h10⟩, ⟨h11, h12⟩, hab₃⟩

theorem Star3.swap {H : Finset (Finset α)} {u a₁ b₁ a₂ b₂ a₃ b₃ : α}
    (hs : Star3 H u a₁ b₁ a₂ b₂ a₃ b₃) : Star3 H u b₁ a₁ b₂ a₂ b₃ a₃ := by
  have h : ∀ p q : α, ({u, q, p} : Finset α) = {u, p, q} := by
    intro p q
    ext w
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  obtain ⟨m₁, m₂, m₃, n₁₂, n₁₃, n₂₃, ho⟩ := hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h a₁ b₁]; exact m₁
  · rw [h a₂ b₂]; exact m₂
  · rw [h a₃ b₃]; exact m₃
  · rw [h a₁ b₁, h a₂ b₂]; exact n₁₂
  · rw [h a₁ b₁, h a₃ b₃]; exact n₁₃
  · rw [h a₂ b₂, h a₃ b₃]; exact n₂₃
  · intro e he hue
    rw [h a₁ b₁, h a₂ b₂, h a₃ b₃]
    exact ho e he hue

theorem injective_seven {u a₁ b₁ a₂ b₂ a₃ b₃ : α}
    (h : (u ≠ a₁ ∧ u ≠ b₁ ∧ u ≠ a₂ ∧ u ≠ b₂ ∧ u ≠ a₃ ∧ u ≠ b₃) ∧
      (a₁ ≠ b₁ ∧ a₁ ≠ a₂ ∧ a₁ ≠ b₂ ∧ a₁ ≠ a₃ ∧ a₁ ≠ b₃) ∧
      (b₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ b₁ ≠ a₃ ∧ b₁ ≠ b₃) ∧
      (a₂ ≠ b₂ ∧ a₂ ≠ a₃ ∧ a₂ ≠ b₃) ∧ (b₂ ≠ a₃ ∧ b₂ ≠ b₃) ∧ a₃ ≠ b₃) :
    Function.Injective ![u, a₁, b₁, a₂, b₂, a₃, b₃] := by
  obtain ⟨⟨h01, h02, h03, h04, h05, h06⟩, ⟨h12, h13, h14, h15, h16⟩, ⟨h23, h24, h25, h26⟩,
    ⟨h34, h35, h36⟩, ⟨h45, h46⟩, h56⟩ := h
  intro i j hij
  by_contra hne
  have hcheck : decide ((![u, a₁, b₁, a₂, b₂, a₃, b₃] : Fin 7 → α) i =
      ![u, a₁, b₁, a₂, b₂, a₃, b₃] j) = false := by
    apply decide_eq_false
    intro hval
    apply hne
    fin_cases i <;> fin_cases j <;> simp_all
  exact of_decide_eq_false hcheck hij

/-- The three edges at `u` and the triples `{a₁, a₂, a₃}`, `{b₁, b₂, b₃}` would form `F₇`. -/
theorem not_both_triples {H : Finset (Finset α)} (hH : InA H) {u a₁ b₁ a₂ b₂ a₃ b₃ : α}
    (hs : Star3 H u a₁ b₁ a₂ b₂ a₃ b₃) (hA : ({a₁, a₂, a₃} : Finset α) ∈ H)
    (hB : ({b₁, b₂, b₃} : Finset α) ∈ H) : False := by
  have hinj := injective_seven (hs.distinct hH.1)
  exact hH.2 _ hinj ⟨by simpa using hs.mem₁, by simpa using hs.mem₂, by simpa using hs.mem₃,
    by simpa using hA, by simpa using hB⟩

theorem nbrs_eq_of_star3 {H : Finset (Finset α)} (hL : IsL3 H) {u a₁ b₁ a₂ b₂ a₃ b₃ : α}
    (hs : Star3 H u a₁ b₁ a₂ b₂ a₃ b₃) : nbrs H u = {a₁, b₁, a₂, b₂, a₃, b₃} := by
  obtain ⟨hua₁, hub₁, -⟩ := triple_ne hL hs.mem₁
  obtain ⟨hua₂, hub₂, -⟩ := triple_ne hL hs.mem₂
  obtain ⟨hua₃, hub₃, -⟩ := triple_ne hL hs.mem₃
  ext v
  rw [mem_nbrs]
  constructor
  · rintro ⟨hvu, e, he, hue, hve⟩
    rcases hs.eq_of_mem e he hue with rfl | rfl | rfl <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hve ⊢ <;> tauto
  · intro hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Ne.symm hua₁, _, hs.mem₁, by simp, by simp⟩
    · exact ⟨Ne.symm hub₁, _, hs.mem₁, by simp, by simp⟩
    · exact ⟨Ne.symm hua₂, _, hs.mem₂, by simp, by simp⟩
    · exact ⟨Ne.symm hub₂, _, hs.mem₂, by simp, by simp⟩
    · exact ⟨Ne.symm hua₃, _, hs.mem₃, by simp, by simp⟩
    · exact ⟨Ne.symm hub₃, _, hs.mem₃, by simp, by simp⟩

theorem exists_third_edge {H : Finset (Finset α)} (hL : IsL3 H) {u : α} (hu3 : deg H u = 3)
    {e e' : Finset α} (he : e ∈ H) (he' : e' ∈ H) (hue : u ∈ e) (hue' : u ∈ e') :
    ∃ r s : α, ({u, r, s} : Finset α) ∈ H ∧ ({u, r, s} : Finset α) ≠ e ∧
      ({u, r, s} : Finset α) ≠ e' := by
  have h3 : (H.filter (u ∈ ·)).card = 3 := hu3
  have h2 : ({e, e'} : Finset (Finset α)).card ≤ 2 := by
    calc ({e, e'} : Finset (Finset α)).card ≤ ({e'} : Finset (Finset α)).card + 1 :=
          Finset.card_insert_le _ _
      _ = 2 := by simp
  have hsub : ({e, e'} : Finset (Finset α)) ⊆ H.filter (u ∈ ·) := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨he, hue⟩
    · exact Finset.mem_filter.mpr ⟨he', hue'⟩
  have hdiff : 0 < (H.filter (u ∈ ·) \ {e, e'}).card := by
    rw [Finset.card_sdiff_of_subset hsub]
    omega
  obtain ⟨f, hf⟩ := Finset.card_pos.mp hdiff
  obtain ⟨hf, hfee'⟩ := Finset.mem_sdiff.mp hf
  obtain ⟨hfH, huf⟩ := Finset.mem_filter.mp hf
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hfee'
  obtain ⟨r, s, -, -, -, rfl⟩ := exists_eq_triple (hL.card3 f hfH) huf
  exact ⟨r, s, hfH, hfee'.1, hfee'.2⟩

theorem mem_comps_of_nbr [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H) {u : α}
    (hu3 : deg H u = 3) {v : α} (hv : v ∈ nbrs H u) :
    ∃ C ∈ comps (del H {u}), v ∈ verts C := by
  obtain ⟨-, -, hlost, -, -⟩ := lemma5_three hH hu3
  obtain ⟨hvu, e, he, hue, hve⟩ := mem_nbrs.mp hv
  have hvH : v ∈ verts H := mem_verts_of_mem he hve
  have hvD : v ∈ verts (del H {u}) := by
    by_contra h
    have hl : v ∈ (verts H \ verts (del H {u})).erase u :=
      Finset.mem_erase.mpr ⟨hvu, Finset.mem_sdiff.mpr ⟨hvH, h⟩⟩
    rw [hlost] at hl
    simp at hl
  obtain ⟨g, hg, hvg⟩ := mem_verts_iff_exists.mp hvD
  have hne : ∀ f ∈ del H {u}, f.Nonempty := fun f hf =>
    InA.edges_nonempty hH.1 f (Finset.mem_filter.mp hf).1
  rw [← biUnion_comps hne] at hg
  obtain ⟨C, hC, hgC⟩ := Finset.mem_biUnion.mp hg
  exact ⟨C, hC, mem_verts_of_mem hgC hvg⟩

theorem mem_or_mem_of_nbr [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H) {u : α}
    (hu3 : deg H u = 3) {C K : Finset (Finset α)} (hcomps : comps (del H {u}) = {C, K})
    {v : α} (hv : v ∈ nbrs H u) : v ∈ verts C ∨ v ∈ verts K := by
  obtain ⟨D, hD, hvD⟩ := mem_comps_of_nbr hH hu3 hv
  rw [hcomps] at hD
  simp only [Finset.mem_insert, Finset.mem_singleton] at hD
  rcases hD with rfl | rfl
  · exact Or.inl hvD
  · exact Or.inr hvD

theorem mem_verts_other [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H) {u : α}
    (hu3 : deg H u = 3) {C K : Finset (Finset α)} (hcomps : comps (del H {u}) = {C, K})
    {v : α} (hv : v ∈ nbrs H u) (hvC : v ∉ terms H C u) : v ∈ verts K := by
  rcases mem_or_mem_of_nbr hH hu3 hcomps hv with h | h
  · exact absurd (Finset.mem_inter.mpr ⟨h, hv⟩) hvC
  · exact h

/-- The two neighbours of `u` on an edge through `u` are not adjacent in a component of `H - u`. -/
theorem not_adj_in_comp {H K : Finset (Finset α)} (hL : IsL3 H) {u a b : α}
    (hK : K ∈ comps (del H {u})) (he : ({u, a, b} : Finset α) ∈ H) :
    ∀ g ∈ K, ¬ (a ∈ g ∧ b ∈ g) := by
  intro g hg hab
  obtain ⟨-, -, hne⟩ := triple_ne hL he
  have h1 : g = {u, a, b} :=
    eq_of_two_common hL (comp_subset hK hg) he hne hab.1 hab.2 (by simp) (by simp)
  exact x_not_mem_of_mem_comp hK hg (by rw [h1]; simp)

theorem capSplit_of [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H) {u : α}
    (hu3 : deg H u = 3) {f : Finset α} {K : Finset (Finset α)}
    (hcomps : comps (del H {u}) = {{f}, K}) (hne : ({f} : Finset (Finset α)) ≠ K) :
    CapSplit H u f K := by
  have hL := hH.1.1
  obtain ⟨-, -, -, hsum, htau⟩ := lemma5_three hH hu3
  have hfC : ({f} : Finset (Finset α)) ∈ comps (del H {u}) := by rw [hcomps]; simp
  have hKC : K ∈ comps (del H {u}) := by rw [hcomps]; simp
  have hfH : f ∈ H := comp_subset hfC (Finset.mem_singleton_self f)
  have hKH : K ⊆ H := comp_subset hKC
  have hf3 : f.card = 3 := hL.card3 f hfH
  have hne' : ∀ e ∈ del H {u}, e.Nonempty := fun e he =>
    InA.edges_nonempty hH.1 e (Finset.mem_filter.mp he).1
  have hdel : del H {u} = {f} ∪ K := del_eq_union hne' hcomps
  have hdisj : Disjoint ({f} : Finset (Finset α)) K := disjoint_of_comps hne' hfC hKC hne
  have hcard : H.card = (del H {u}).card + deg H u := card_eq_card_del_add_deg H u
  rw [hdel, Finset.card_union_of_disjoint hdisj, Finset.card_singleton, hu3] at hcard
  rw [hcomps, Finset.sum_pair hne] at hsum htau
  rw [phi_singleton hf3] at hsum
  rw [tau_singleton hf3] at htau
  exact ⟨hcomps, hne, hfH, by omega, by omega, by omega, ncomp_of_mem_comps hKC,
    InA.mono hH.1 hKH⟩

theorem CapSplit.isLight {H K : Finset (Finset α)} (hH : MinCounter H) {u : α} {f : Finset α}
    (hcs : CapSplit H u f K) : IsLight K ∧ phi K ≤ 1 := by
  have h := hH.2.1
  have h2 := hcs.phi_eq
  exact ⟨⟨hcs.inA, hcs.conn, by omega⟩, by omega⟩

/-- The neighbours of `u` on its cap have degree 2. -/
theorem CapSplit.deg_eq_two {H K : Finset (Finset α)} (hH : MinCounter H) {u : α} {f : Finset α}
    (hcs : CapSplit H u f K) {p : α} (hpf : p ∈ f) (hp : p ∈ nbrs H u) : deg H p = 2 := by
  have hC : ({f} : Finset (Finset α)) ∈ comps (del H {u}) := by rw [hcs.comps_eq]; simp
  exact deg_eq_two_of_single hH hC rfl
    (Finset.mem_inter.mpr ⟨mem_verts_of_mem (Finset.mem_singleton_self f) hpf, hp⟩)

theorem isTransversal_of_star {H C K : Finset (Finset α)} {u a₁ b₁ a₂ b₂ a₃ b₃ : α}
    {T : Finset α} (hs : Star3 H u a₁ b₁ a₂ b₂ a₃ b₃) (hdel : del H {u} = C ∪ K)
    (hC : IsTransversal C T) (hK : IsTransversal K T) (h₁ : a₁ ∈ T ∨ b₁ ∈ T)
    (h₂ : a₂ ∈ T ∨ b₂ ∈ T) (h₃ : a₃ ∈ T ∨ b₃ ∈ T) : IsTransversal H T := by
  intro e he
  by_cases hue : u ∈ e
  · have key : ∀ p q : α, (p ∈ T ∨ q ∈ T) → (({u, p, q} : Finset α) ∩ T).Nonempty := by
      rintro p q (h | h)
      · exact ⟨p, Finset.mem_inter.mpr ⟨by simp, h⟩⟩
      · exact ⟨q, Finset.mem_inter.mpr ⟨by simp, h⟩⟩
    rcases hs.eq_of_mem e he hue with rfl | rfl | rfl
    · exact key a₁ b₁ h₁
    · exact key a₂ b₂ h₂
    · exact key a₃ b₃ h₃
  · have hed : e ∈ del H {u} :=
      Finset.mem_filter.mpr ⟨he, Finset.disjoint_singleton_right.mpr hue⟩
    rw [hdel] at hed
    rcases Finset.mem_union.mp hed with h | h
    · exact hC e h
    · exact hK e h

theorem isTransversal_of_capSplit {H K : Finset (Finset α)} (hL : IsL3 H)
    {u a₁ b₁ a₂ b₂ a₃ b₃ : α} {f T : Finset α} (hs : Star3 H u a₁ b₁ a₂ b₂ a₃ b₃)
    (hcs : CapSplit H u f K) (hf : (f ∩ T).Nonempty) (hK : IsTransversal K T)
    (h₁ : a₁ ∈ T ∨ b₁ ∈ T) (h₂ : a₂ ∈ T ∨ b₂ ∈ T) (h₃ : a₃ ∈ T ∨ b₃ ∈ T) :
    IsTransversal H T := by
  have hne : ∀ e ∈ del H {u}, e.Nonempty := by
    intro e he
    have h3 := hL.card3 e (Finset.mem_filter.mp he).1
    exact Finset.card_pos.mp (by omega)
  have hdel : del H {u} = {f} ∪ K := del_eq_union hne hcs.comps_eq
  have hC : IsTransversal {f} T := by
    intro e he
    rw [Finset.mem_singleton] at he
    rw [he]
    exact hf
  exact isTransversal_of_star hs hdel hC hK h₁ h₂ h₃

theorem incomp_of_extend {H K : Finset (Finset α)} {u : α} {f : Finset α}
    (hcs : CapSplit H u f K) {p q w : α}
    (hext : ∀ T : Finset α, IsTransversal K T → p ∈ T → q ∈ T → IsTransversal H (insert w T)) :
    Incomp K p q := by
  intro T hT hpq
  have h1 := tau_le_card (hext T hT.1 hpq.1 hpq.2)
  have h2 := Finset.card_insert_le w T
  have h3 := hcs.tau_eq
  have h4 := hT.2
  omega

theorem incomp_of_cover {H K : Finset (Finset α)} (hL : IsL3 H) {u a₁ b₁ a₂ b₂ a₃ b₃ : α}
    {f : Finset α} (hs : Star3 H u a₁ b₁ a₂ b₂ a₃ b₃) (hcs : CapSplit H u f K) {p q w : α}
    (hw : w ∈ f) (hcov : ∀ T : Finset α, p ∈ T → q ∈ T → w ∈ T →
      (a₁ ∈ T ∨ b₁ ∈ T) ∧ (a₂ ∈ T ∨ b₂ ∈ T) ∧ (a₃ ∈ T ∨ b₃ ∈ T)) : Incomp K p q := by
  apply incomp_of_extend hcs (w := w)
  intro T hT hp hq
  have hwT : w ∈ insert w T := Finset.mem_insert_self w T
  obtain ⟨c₁, c₂, c₃⟩ :=
    hcov (insert w T) (Finset.mem_insert_of_mem hp) (Finset.mem_insert_of_mem hq) hwT
  exact isTransversal_of_capSplit hL hs hcs ⟨w, Finset.mem_inter.mpr ⟨hw, hwT⟩⟩
    (isTransversal_mono (Finset.subset_insert w T) hT) c₁ c₂ c₃

theorem typeI_incomp {H K : Finset (Finset α)} (hL : IsL3 H) {u a₁ b₁ a₂ b₂ a₃ b₃ z : α}
    (hs : Star3 H u a₁ b₁ a₂ b₂ a₃ b₃) (hcs : CapSplit H u {a₁, a₂, z} K) :
    Incomp K b₁ a₃ ∧ Incomp K b₁ b₃ ∧ Incomp K b₂ a₃ ∧ Incomp K b₂ b₃ := by
  refine ⟨incomp_of_cover hL hs hcs (w := a₂) (by simp) ?_,
    incomp_of_cover hL hs hcs (w := a₂) (by simp) ?_,
    incomp_of_cover hL hs hcs (w := a₁) (by simp) ?_,
    incomp_of_cover hL hs hcs (w := a₁) (by simp) ?_⟩ <;> intro T hp hq hw
  · exact ⟨Or.inr hp, Or.inl hw, Or.inl hq⟩
  · exact ⟨Or.inr hp, Or.inl hw, Or.inr hq⟩
  · exact ⟨Or.inl hw, Or.inr hp, Or.inl hq⟩
  · exact ⟨Or.inl hw, Or.inr hp, Or.inr hq⟩

theorem typeII_incomp {H K : Finset (Finset α)} (hL : IsL3 H) {u a₁ b₁ a₂ b₂ a₃ b₃ : α}
    (hs : Star3 H u a₁ b₁ a₂ b₂ a₃ b₃) (hcs : CapSplit H u {a₁, a₂, a₃} K) :
    Incomp K b₁ b₂ ∧ Incomp K b₁ b₃ ∧ Incomp K b₂ b₃ := by
  refine ⟨incomp_of_cover hL hs hcs (w := a₃) (by simp) ?_,
    incomp_of_cover hL hs hcs (w := a₂) (by simp) ?_,
    incomp_of_cover hL hs hcs (w := a₁) (by simp) ?_⟩ <;> intro T hp hq hw
  · exact ⟨Or.inr hp, Or.inr hq, Or.inl hw⟩
  · exact ⟨Or.inr hp, Or.inl hw, Or.inr hq⟩
  · exact ⟨Or.inl hw, Or.inr hp, Or.inr hq⟩

/-- Case 6.1: a component with exactly two terminals is the cap of a Type I vertex. -/
theorem typeI_of_two [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H) {u : α}
    (hu3 : deg H u = 3) {C K : Finset (Finset α)} (hcomps : comps (del H {u}) = {C, K})
    (hCK : C ≠ K) (htwo : (terms H C u).card = 2) :
    ∃ a₁ b₁ a₂ b₂ a₃ b₃ z : α, TypeI H u a₁ b₁ a₂ b₂ a₃ b₃ z K := by
  have hL := hH.1.1
  have hu : u ∈ verts H := mem_verts_of_deg_pos (by omega)
  obtain ⟨-, hlight, -, -, -⟩ := lemma5_three hH hu3
  have hC : C ∈ comps (del H {u}) := by rw [hcomps]; simp
  obtain ⟨p, p', hpp', hP⟩ := Finset.card_eq_two.mp htwo
  obtain ⟨c, hcH, hCc, hpc, hp'c⟩ := lemma4a hH hu hC (hlight C hC) hpp' hP
  have hpT : p ∈ terms H C u := by rw [hP]; simp
  have hp'T : p' ∈ terms H C u := by rw [hP]; simp
  obtain ⟨hpu, e, he, hue, hpe⟩ := mem_nbrs.mp (Finset.mem_inter.mp hpT).2
  obtain ⟨hp'u, e', he', hue', hp'e'⟩ := mem_nbrs.mp (Finset.mem_inter.mp hp'T).2
  obtain ⟨q, -, -, rfl⟩ := exists_third hL he hue hpe (Ne.symm hpu)
  obtain ⟨q', -, -, rfl⟩ := exists_third hL he' hue' hp'e' (Ne.symm hp'u)
  have hsep := lemma4_sep hH hu hC (hlight C hC) hP he' hue'
  have hne₁₂ : ({u, p, q} : Finset α) ≠ {u, p', q'} := by
    intro h
    exact hsep ⟨by rw [← h]; simp, hp'e'⟩
  obtain ⟨r, s, hrs, hne₁₃, hne₂₃⟩ := exists_third_edge hL hu3 he he' hue hue'
  have hs : Star3 H u p q p' q' r s :=
    star3_of_edges hu3 he he' hrs hne₁₂ (Ne.symm hne₁₃) (Ne.symm hne₂₃)
  obtain ⟨⟨-, huq, -, huq', hur, hus⟩, ⟨hpq, -, hpq', hpr, hps⟩, ⟨hqp', -, -, -⟩,
    ⟨hp'q', hp'r, hp's⟩, -, -⟩ := hs.distinct hL
  obtain ⟨z, hpz, hp'z, rfl⟩ := exists_third hL hcH hpc hp'c hpp'
  have hzT : z ∉ terms H C u := by
    rw [hP]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm hpz, Ne.symm hp'z⟩
  have hz1 : deg H z = 1 := deg_eq_one_of_single hC hCc (by simp) hzT
  have hout : ∀ v : α, v ∈ nbrs H u → v ≠ p → v ≠ p' → v ∈ verts K := by
    intro v hv hvp hvp'
    apply mem_verts_other hH hu3 hcomps hv
    rw [hP]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hvp, hvp'⟩
  have hqK : q ∈ verts K :=
    hout q (mem_nbrs.mpr ⟨Ne.symm huq, _, he, by simp, by simp⟩) (Ne.symm hpq) hqp'
  have hq'K : q' ∈ verts K :=
    hout q' (mem_nbrs.mpr ⟨Ne.symm huq', _, he', by simp, by simp⟩) (Ne.symm hpq')
      (Ne.symm hp'q')
  have hrK : r ∈ verts K :=
    hout r (mem_nbrs.mpr ⟨Ne.symm hur, _, hrs, by simp, by simp⟩) (Ne.symm hpr) (Ne.symm hp'r)
  have hsK : s ∈ verts K :=
    hout s (mem_nbrs.mpr ⟨Ne.symm hus, _, hrs, by simp, by simp⟩) (Ne.symm hps) (Ne.symm hp's)
  have hcs : CapSplit H u {p, p', z} K :=
    capSplit_of hH hu3 (by rw [hcomps, hCc]) (by rw [← hCc]; exact hCK)
  obtain ⟨i₁, i₂, i₃, i₄⟩ := typeI_incomp hL hs hcs
  exact ⟨p, q, p', q', r, s, z, hs, hcs, hz1, hqK, hq'K, hrK, hsK, i₁, i₂, i₃, i₄⟩

theorem terms_eq_of_split {H C₁ C₂ : Finset (Finset α)} (hL : IsL3 H) {u a₁ b₁ a₂ b₂ a₃ b₃ : α}
    (hs : Star3 H u a₁ b₁ a₂ b₂ a₃ b₃) (hdisj : Disjoint (verts C₁) (verts C₂))
    (ha₁ : a₁ ∈ verts C₁) (ha₂ : a₂ ∈ verts C₁) (ha₃ : a₃ ∈ verts C₁)
    (hb₁ : b₁ ∈ verts C₂) (hb₂ : b₂ ∈ verts C₂) (hb₃ : b₃ ∈ verts C₂) :
    terms H C₁ u = {a₁, a₂, a₃} := by
  have hN := nbrs_eq_of_star3 hL hs
  ext v
  unfold terms
  rw [Finset.mem_inter, hN]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hv, h⟩
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd hv (Finset.disjoint_right.mp hdisj hb₁)
    · exact Or.inr (Or.inl rfl)
    · exact absurd hv (Finset.disjoint_right.mp hdisj hb₂)
    · exact Or.inr (Or.inr rfl)
    · exact absurd hv (Finset.disjoint_right.mp hdisj hb₃)
  · rintro (rfl | rfl | rfl)
    · exact ⟨ha₁, Or.inl rfl⟩
    · exact ⟨ha₂, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨ha₃, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩

theorem typeII_of_cap [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H) {u : α}
    (hu3 : deg H u = 3) {a₁ b₁ a₂ b₂ a₃ b₃ : α} (hs : Star3 H u a₁ b₁ a₂ b₂ a₃ b₃)
    {K : Finset (Finset α)} (hcomps : comps (del H {u}) = {{{a₁, a₂, a₃}}, K})
    (hne : ({{a₁, a₂, a₃}} : Finset (Finset α)) ≠ K) (hB : ({b₁, b₂, b₃} : Finset α) ∉ H)
    (hb₁ : b₁ ∈ verts K) (hb₂ : b₂ ∈ verts K) (hb₃ : b₃ ∈ verts K) :
    TypeII H u a₁ b₁ a₂ b₂ a₃ b₃ K := by
  have hcs := capSplit_of hH hu3 hcomps hne
  obtain ⟨i₁, i₂, i₃⟩ := typeII_incomp hH.1.1 hs hcs
  exact ⟨hs, hcs, hB, hb₁, hb₂, hb₃, i₁, i₂, i₃⟩

/-- Case 6.2: each component has one neighbour of `u` on each edge through `u`. -/
theorem typeII_of_split [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H) {u : α}
    (hu3 : deg H u = 3) {C₁ C₂ : Finset (Finset α)} (hcomps : comps (del H {u}) = {C₁, C₂})
    (hne : C₁ ≠ C₂) {a₁ b₁ a₂ b₂ a₃ b₃ : α} (hs : Star3 H u a₁ b₁ a₂ b₂ a₃ b₃)
    (ha₁ : a₁ ∈ verts C₁) (ha₂ : a₂ ∈ verts C₁) (ha₃ : a₃ ∈ verts C₁)
    (hb₁ : b₁ ∈ verts C₂) (hb₂ : b₂ ∈ verts C₂) (hb₃ : b₃ ∈ verts C₂) :
    ∃ a₁ b₁ a₂ b₂ a₃ b₃ : α, ∃ K : Finset (Finset α), TypeII H u a₁ b₁ a₂ b₂ a₃ b₃ K := by
  have hL := hH.1.1
  have hu : u ∈ verts H := mem_verts_of_deg_pos (by omega)
  obtain ⟨-, hlight, -, -, -⟩ := lemma5_three hH hu3
  have hC₁ : C₁ ∈ comps (del H {u}) := by rw [hcomps]; simp
  have hC₂ : C₂ ∈ comps (del H {u}) := by rw [hcomps]; simp
  have hdisj := disjoint_verts_of_comps hC₁ hC₂ hne
  have hs' := hs.swap
  have hT₁ : terms H C₁ u = {a₁, a₂, a₃} :=
    terms_eq_of_split hL hs hdisj ha₁ ha₂ ha₃ hb₁ hb₂ hb₃
  have hT₂ : terms H C₂ u = {b₁, b₂, b₃} :=
    terms_eq_of_split hL hs' hdisj.symm hb₁ hb₂ hb₃ ha₁ ha₂ ha₃
  have h₁ := lemma4b hH hu hC₁ (hlight C₁ hC₁) hT₁ hs.mem₁ hs.mem₂ hs.mem₃ hs.ne₁₂ hs.ne₁₃
    hs.ne₂₃
  have h₂ := lemma4b hH hu hC₂ (hlight C₂ hC₂) hT₂ hs'.mem₁ hs'.mem₂ hs'.mem₃ hs'.ne₁₂
    hs'.ne₁₃ hs'.ne₂₃
  rcases h₁ with hcap | hB
  · have hA : ({a₁, a₂, a₃} : Finset α) ∈ H := comp_subset hC₁ (by rw [hcap]; simp)
    have hB : ({b₁, b₂, b₃} : Finset α) ∉ H := fun hB => not_both_triples hH.1 hs hA hB
    refine ⟨a₁, b₁, a₂, b₂, a₃, b₃, C₂, typeII_of_cap hH hu3 hs ?_ ?_ hB hb₁ hb₂ hb₃⟩
    · rw [hcomps, hcap]
    · rw [← hcap]; exact hne
  · rcases h₂ with hcap | hA
    · have hA : ({a₁, a₂, a₃} : Finset α) ∉ H := fun hA => not_both_triples hH.1 hs hA hB
      refine ⟨b₁, a₁, b₂, a₂, b₃, a₃, C₁, typeII_of_cap hH hu3 hs' ?_ ?_ hA ha₁ ha₂ ha₃⟩
      · rw [hcomps, hcap, Finset.pair_comm C₁]
      · rw [← hcap]; exact Ne.symm hne
    · exact (not_both_triples hH.1 hs hA hB).elim

/-- Case 6.3 is impossible: `C₁ ∋ a₁, b₁, a₂` and `C₂ ∋ b₂, a₃, b₃` would give
`φ(C₁) ≥ 1` and `φ(C₂) ≥ 1` by Lemma 1(c), against `φ(C₁) + φ(C₂) = φ(H) + 2 ≤ 1`. -/
theorem not_case3 [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H) {u : α}
    (hu3 : deg H u = 3) {a₁ b₁ a₂ b₂ a₃ b₃ : α} (hs : Star3 H u a₁ b₁ a₂ b₂ a₃ b₃)
    {C₁ C₂ : Finset (Finset α)} (hcomps : comps (del H {u}) = {C₁, C₂}) (hne : C₁ ≠ C₂)
    (ha₁ : a₁ ∈ verts C₁) (hb₁ : b₁ ∈ verts C₁) (ha₂ : a₂ ∈ verts C₁)
    (hb₂ : b₂ ∈ verts C₂) (ha₃ : a₃ ∈ verts C₂) (hb₃ : b₃ ∈ verts C₂) : False := by
  have hL := hH.1.1
  obtain ⟨-, hlight, -, hsum, htau⟩ := lemma5_three hH hu3
  have hC₁ : C₁ ∈ comps (del H {u}) := by rw [hcomps]; simp
  have hC₂ : C₂ ∈ comps (del H {u}) := by rw [hcomps]; simp
  rw [hcomps, Finset.sum_pair hne] at hsum htau
  have hne' : ∀ e ∈ del H {u}, e.Nonempty := fun e he =>
    InA.edges_nonempty hH.1 e (Finset.mem_filter.mp he).1
  have hdel : del H {u} = C₁ ∪ C₂ := del_eq_union hne' hcomps
  have hdisj : Disjoint C₁ C₂ := disjoint_of_comps hne' hC₁ hC₂ hne
  have hcard : H.card = (del H {u}).card + deg H u := card_eq_card_del_add_deg H u
  rw [hdel, Finset.card_union_of_disjoint hdisj, hu3] at hcard
  have hC₁H : C₁ ⊆ H := comp_subset hC₁
  have hC₂H : C₂ ⊆ H := comp_subset hC₂
  have hl₁ : IsLight C₁ := ⟨InA.mono hH.1 hC₁H, ncomp_of_mem_comps hC₁, hlight C₁ hC₁⟩
  have hl₂ : IsLight C₂ := ⟨InA.mono hH.1 hC₂H, ncomp_of_mem_comps hC₂, hlight C₂ hC₂⟩
  obtain ⟨-, ⟨hab₁, ha₁a₂, -, -, -⟩, ⟨hb₁a₂, -, -, -⟩, -, ⟨hb₂a₃, hb₂b₃⟩, hab₃⟩ :=
    hs.distinct hL
  have cover : ∀ T₁ T₂ : Finset α, IsTransversal C₁ T₁ → IsTransversal C₂ T₂ →
      (a₁ ∈ T₁ ∪ T₂ ∨ b₁ ∈ T₁ ∪ T₂) → (a₂ ∈ T₁ ∪ T₂ ∨ b₂ ∈ T₁ ∪ T₂) →
      (a₃ ∈ T₁ ∪ T₂ ∨ b₃ ∈ T₁ ∪ T₂) → tau H ≤ T₁.card + T₂.card := by
    intro T₁ T₂ hT₁ hT₂ h₁ h₂ h₃
    have hT : IsTransversal H (T₁ ∪ T₂) :=
      isTransversal_of_star hs hdel (isTransversal_mono Finset.subset_union_left hT₁)
        (isTransversal_mono Finset.subset_union_right hT₂) h₁ h₂ h₃
    exact (tau_le_card hT).trans (Finset.card_union_le T₁ T₂)
  obtain ⟨T₂, hT₂, ha₃T⟩ := IsLight.exists_tauSet_mem hH hl₂ (by omega) ha₃
  have i₁ : ∀ T : Finset α, IsTauSet C₁ T → ¬ (a₂ ∈ T ∧ a₁ ∈ T) := by
    intro T hT h
    have h' := cover T T₂ hT.1 hT₂.1 (Or.inl (Finset.mem_union_left _ h.2))
      (Or.inl (Finset.mem_union_left _ h.1)) (Or.inl (Finset.mem_union_right _ ha₃T))
    rw [hT.2, hT₂.2] at h'
    omega
  have i₂ : ∀ T : Finset α, IsTauSet C₁ T → ¬ (a₂ ∈ T ∧ b₁ ∈ T) := by
    intro T hT h
    have h' := cover T T₂ hT.1 hT₂.1 (Or.inr (Finset.mem_union_left _ h.2))
      (Or.inl (Finset.mem_union_left _ h.1)) (Or.inl (Finset.mem_union_right _ ha₃T))
    rw [hT.2, hT₂.2] at h'
    omega
  have hφ₁ : 1 ≤ phi C₁ := lemma1c hH hl₁.1 hl₁.2.1 (by omega) ha₂ ha₁ hb₁
    (Ne.symm ha₁a₂) (Ne.symm hb₁a₂) hab₁ (not_adj_in_comp hL hC₁ hs.mem₁) i₁ i₂
  obtain ⟨T₁, hT₁, ha₁T⟩ := IsLight.exists_tauSet_mem hH hl₁ (by omega) ha₁
  have j₁ : ∀ T : Finset α, IsTauSet C₂ T → ¬ (b₂ ∈ T ∧ a₃ ∈ T) := by
    intro T hT h
    have h' := cover T₁ T hT₁.1 hT.1 (Or.inl (Finset.mem_union_left _ ha₁T))
      (Or.inr (Finset.mem_union_right _ h.1)) (Or.inl (Finset.mem_union_right _ h.2))
    rw [hT₁.2, hT.2] at h'
    omega
  have j₂ : ∀ T : Finset α, IsTauSet C₂ T → ¬ (b₂ ∈ T ∧ b₃ ∈ T) := by
    intro T hT h
    have h' := cover T₁ T hT₁.1 hT.1 (Or.inl (Finset.mem_union_left _ ha₁T))
      (Or.inr (Finset.mem_union_right _ h.1)) (Or.inr (Finset.mem_union_right _ h.2))
    rw [hT₁.2, hT.2] at h'
    omega
  have hφ₂ : 1 ≤ phi C₂ := lemma1c hH hl₂.1 hl₂.2.1 (by omega) hb₂ ha₃ hb₃
    hb₂a₃ hb₂b₃ hab₃ (not_adj_in_comp hL hC₂ hs.mem₃) j₁ j₂
  have hneg : phi H < 0 := hH.2.1
  omega

/-- If both components have three terminals, no edge through `u` has both of its other
vertices in the same component (otherwise we are in case 6.3). -/
theorem case3_of_pair [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H) {u : α}
    (hu3 : deg H u = 3) {C K : Finset (Finset α)} (hcomps : comps (del H {u}) = {C, K})
    (hCK : C ≠ K) (h3 : (terms H C u).card = 3) {a b : α}
    (he : ({u, a, b} : Finset α) ∈ H) (ha : a ∈ verts C) (hb : b ∈ verts C) : False := by
  have hL := hH.1.1
  obtain ⟨hua, hub, hab⟩ := triple_ne hL he
  have haT : a ∈ terms H C u :=
    Finset.mem_inter.mpr ⟨ha, mem_nbrs.mpr ⟨Ne.symm hua, _, he, by simp, by simp⟩⟩
  have hbT : b ∈ terms H C u :=
    Finset.mem_inter.mpr ⟨hb, mem_nbrs.mpr ⟨Ne.symm hub, _, he, by simp, by simp⟩⟩
  obtain ⟨p, hpT, hpab⟩ := Finset.exists_mem_notMem_of_card_lt_card (by
    rw [Finset.card_pair hab, h3]; omega :
      ({a, b} : Finset α).card < (terms H C u).card)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hpab
  obtain ⟨hpa, hpb⟩ := hpab
  have hpC : p ∈ verts C := (Finset.mem_inter.mp hpT).1
  obtain ⟨hpu, e', he', hue', hpe'⟩ := mem_nbrs.mp (Finset.mem_inter.mp hpT).2
  obtain ⟨q, -, -, rfl⟩ := exists_third hL he' hue' hpe' (Ne.symm hpu)
  have hne₁₂ : ({u, a, b} : Finset α) ≠ {u, p, q} := by
    intro h
    have hp' : p ∈ ({u, a, b} : Finset α) := by rw [h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
    rcases hp' with h' | h' | h'
    · exact hpu h'
    · exact hpa h'
    · exact hpb h'
  obtain ⟨r, s, hrs, hne₁₃, hne₂₃⟩ := exists_third_edge hL hu3 he he' (by simp) (by simp)
  have hs : Star3 H u a b p q r s :=
    star3_of_edges hu3 he he' hrs hne₁₂ (Ne.symm hne₁₃) (Ne.symm hne₂₃)
  obtain ⟨⟨-, -, -, huq, hur, hus⟩, ⟨-, -, haq, har, has⟩, ⟨-, hbq, hbr, hbs⟩,
    ⟨hpq, hpr, hps⟩, -, -⟩ := hs.distinct hL
  have hT : terms H C u = {a, b, p} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact haT
      · exact hbT
      · exact hpT
    · have hc : ({a, b, p} : Finset α).card = 3 :=
        Finset.card_eq_three.mpr ⟨a, b, p, hab, Ne.symm hpa, Ne.symm hpb, rfl⟩
      omega
  have hout : ∀ v : α, v ∈ nbrs H u → v ≠ a → v ≠ b → v ≠ p → v ∈ verts K := by
    intro v hv hva hvb hvp
    apply mem_verts_other hH hu3 hcomps hv
    rw [hT]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hva, hvb, hvp⟩
  have hqK : q ∈ verts K := hout q (mem_nbrs.mpr ⟨Ne.symm huq, _, he', by simp, by simp⟩)
    (Ne.symm haq) (Ne.symm hbq) (Ne.symm hpq)
  have hrK : r ∈ verts K := hout r (mem_nbrs.mpr ⟨Ne.symm hur, _, hrs, by simp, by simp⟩)
    (Ne.symm har) (Ne.symm hbr) (Ne.symm hpr)
  have hsK : s ∈ verts K := hout s (mem_nbrs.mpr ⟨Ne.symm hus, _, hrs, by simp, by simp⟩)
    (Ne.symm has) (Ne.symm hbs) (Ne.symm hps)
  exact not_case3 hH hu3 hs hcomps hCK ha hb hpC hqK hrK hsK

/-- Lemma 6 (two types): at a vertex of degree 3, after renaming, Type I or Type II holds. -/
theorem lemma6 [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H) {u : α}
    (hu3 : deg H u = 3) :
    (∃ a₁ b₁ a₂ b₂ a₃ b₃ z : α, ∃ K : Finset (Finset α), TypeI H u a₁ b₁ a₂ b₂ a₃ b₃ z K) ∨
      (∃ a₁ b₁ a₂ b₂ a₃ b₃ : α, ∃ K : Finset (Finset α), TypeII H u a₁ b₁ a₂ b₂ a₃ b₃ K) := by
  have hL := hH.1.1
  have hu : u ∈ verts H := mem_verts_of_deg_pos (by omega)
  obtain ⟨hc2, hlight, -, -, -⟩ := lemma5_three hH hu3
  obtain ⟨C₁, C₂, hne, hcomps⟩ := Finset.card_eq_two.mp hc2
  have hcomps' : comps (del H {u}) = {C₂, C₁} := by rw [hcomps, Finset.pair_comm C₁ C₂]
  have hC₁ : C₁ ∈ comps (del H {u}) := by rw [hcomps]; simp
  have hC₂ : C₂ ∈ comps (del H {u}) := by rw [hcomps]; simp
  by_cases h₁ : (terms H C₁ u).card = 2
  · obtain ⟨a₁, b₁, a₂, b₂, a₃, b₃, z, h⟩ := typeI_of_two hH hu3 hcomps hne h₁
    exact Or.inl ⟨a₁, b₁, a₂, b₂, a₃, b₃, z, C₂, h⟩
  by_cases h₂ : (terms H C₂ u).card = 2
  · obtain ⟨a₁, b₁, a₂, b₂, a₃, b₃, z, h⟩ := typeI_of_two hH hu3 hcomps' (Ne.symm hne) h₂
    exact Or.inl ⟨a₁, b₁, a₂, b₂, a₃, b₃, z, C₁, h⟩
  have hge₁ := two_le_card_terms hH hu hC₁ (hlight C₁ hC₁)
  have hge₂ := two_le_card_terms hH hu hC₂ (hlight C₂ hC₂)
  have hsum := sum_card_terms_add_lost_le hH (x := u)
  rw [hcomps, Finset.sum_pair hne, hu3] at hsum
  have h3₁ : (terms H C₁ u).card = 3 := by omega
  have h3₂ : (terms H C₂ u).card = 3 := by omega
  obtain ⟨a₁, b₁, a₂, b₂, a₃, b₃, hs⟩ := exists_star3 hL hu3
  obtain ⟨⟨hua₁, hub₁, hua₂, hub₂, hua₃, hub₃⟩, -⟩ := hs.distinct hL
  have orient : ∀ {a b : α}, ({u, a, b} : Finset α) ∈ H → u ≠ a → u ≠ b →
      ∃ p q : α, ({u, p, q} : Finset α) = {u, a, b} ∧ p ∈ verts C₁ ∧ q ∈ verts C₂ := by
    intro a b he hua hub
    have haN : a ∈ nbrs H u := mem_nbrs.mpr ⟨Ne.symm hua, _, he, by simp, by simp⟩
    have hbN : b ∈ nbrs H u := mem_nbrs.mpr ⟨Ne.symm hub, _, he, by simp, by simp⟩
    rcases mem_or_mem_of_nbr hH hu3 hcomps haN with ha | ha <;>
      rcases mem_or_mem_of_nbr hH hu3 hcomps hbN with hb | hb
    · exact (case3_of_pair hH hu3 hcomps hne h3₁ he ha hb).elim
    · exact ⟨a, b, rfl, ha, hb⟩
    · refine ⟨b, a, ?_, hb, ha⟩
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    · exact (case3_of_pair hH hu3 hcomps' (Ne.symm hne) h3₂ he ha hb).elim
  obtain ⟨p₁, q₁, he₁, hp₁, hq₁⟩ := orient hs.mem₁ hua₁ hub₁
  obtain ⟨p₂, q₂, he₂, hp₂, hq₂⟩ := orient hs.mem₂ hua₂ hub₂
  obtain ⟨p₃, q₃, he₃, hp₃, hq₃⟩ := orient hs.mem₃ hua₃ hub₃
  have hs' : Star3 H u p₁ q₁ p₂ q₂ p₃ q₃ := by
    refine star3_of_edges hu3 ?_ ?_ ?_ ?_ ?_ ?_
    · rw [he₁]; exact hs.mem₁
    · rw [he₂]; exact hs.mem₂
    · rw [he₃]; exact hs.mem₃
    · rw [he₁, he₂]; exact hs.ne₁₂
    · rw [he₁, he₃]; exact hs.ne₁₃
    · rw [he₂, he₃]; exact hs.ne₂₃
  exact Or.inr (typeII_of_split hH hu3 hcomps hne hs' hp₁ hp₂ hp₃ hq₁ hq₂ hq₃)

/-- (⋆): at every vertex of degree 3, `H - v` is a cap edge and one more component. -/
theorem exists_capSplit [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H) {v : α}
    (hv3 : deg H v = 3) : ∃ f : Finset α, ∃ K : Finset (Finset α), CapSplit H v f K := by
  rcases lemma6 hH hv3 with ⟨a₁, b₁, a₂, b₂, a₃, b₃, z, K, h⟩ | ⟨a₁, b₁, a₂, b₂, a₃, b₃, K, h⟩
  · obtain ⟨-, hcs, -⟩ := h
    exact ⟨_, K, hcs⟩
  · obtain ⟨-, hcs, -⟩ := h
    exact ⟨_, K, hcs⟩

theorem Incomp.symm {K : Finset (Finset α)} {p q : α} (h : Incomp K p q) : Incomp K q p := by
  intro T hT hqp
  exact h T hT ⟨hqp.2, hqp.1⟩

/-- In Type I the cap vertices `a₁, a₂` have degree 2 (and `z` has degree 1). -/
theorem TypeI.deg_cap {H K : Finset (Finset α)} (hH : MinCounter H) {u a₁ b₁ a₂ b₂ a₃ b₃ z : α}
    (h : TypeI H u a₁ b₁ a₂ b₂ a₃ b₃ z K) : deg H a₁ = 2 ∧ deg H a₂ = 2 := by
  obtain ⟨hs, hcs, -⟩ := h
  have hN := nbrs_eq_of_star3 hH.1.1 hs
  exact ⟨hcs.deg_eq_two hH (by simp) (by rw [hN]; simp),
    hcs.deg_eq_two hH (by simp) (by rw [hN]; simp)⟩

/-- In Type II the three cap vertices have degree 2. -/
theorem TypeII.deg_cap {H K : Finset (Finset α)} (hH : MinCounter H) {u a₁ b₁ a₂ b₂ a₃ b₃ : α}
    (h : TypeII H u a₁ b₁ a₂ b₂ a₃ b₃ K) : deg H a₁ = 2 ∧ deg H a₂ = 2 ∧ deg H a₃ = 2 := by
  obtain ⟨hs, hcs, -⟩ := h
  have hN := nbrs_eq_of_star3 hH.1.1 hs
  refine ⟨hcs.deg_eq_two hH (by simp) (by rw [hN]; simp), hcs.deg_eq_two hH (by simp) (by rw [hN]; simp),
    hcs.deg_eq_two hH (by simp) (by rw [hN]; simp)⟩

-- Lemma 7 (round M13): no vertex of Type I

theorem tri_eq_of_perm {a b c a' b' c' : α}
    (hp : ∀ v : α, (v = a' ∨ v = b' ∨ v = c') ↔ (v = a ∨ v = b ∨ v = c)) :
    ({a', b', c'} : Finset α) = {a, b, c} := by
  ext v
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact hp v

theorem mem_of_perm {E : Finset (Finset α)} {a b c a' b' c' : α}
    (h : ({a, b, c} : Finset α) ∈ E)
    (hp : ∀ v : α, (v = a' ∨ v = b' ∨ v = c') ↔ (v = a ∨ v = b ∨ v = c)) :
    ({a', b', c'} : Finset α) ∈ E := by
  rw [tri_eq_of_perm hp]
  exact h

omit [DecidableEq α] in
theorem ne_of_mem_not_mem {s t : Finset α} {y : α} (hs : y ∈ s) (ht : y ∉ t) : s ≠ t := by
  rintro rfl
  exact ht hs

theorem verts_singleton (e : Finset α) : verts ({e} : Finset (Finset α)) = e := by
  simp [verts]

theorem verts_mono {E F : Finset (Finset α)} (h : E ⊆ F) : verts E ⊆ verts F := by
  intro x hx
  obtain ⟨e, he, hxe⟩ := mem_verts_iff_exists.mp hx
  exact mem_verts_of_mem (h he) hxe

theorem mem_del_of_not_mem {H : Finset (Finset α)} {e : Finset α} (he : e ∈ H) {v : α}
    (hv : v ∉ e) : e ∈ del H {v} := by
  exact Finset.mem_filter.mpr ⟨he, Finset.disjoint_singleton_right.mpr hv⟩

theorem reach_del {H : Finset (Finset α)} {e : Finset α} (he : e ∈ H) {v : α} (hv : v ∉ e)
    {y y' : α} (hy : y ∈ e) (hy' : y' ∈ e) : (adjGraph (del H {v})).Reachable y y' := by
  exact reachable_of_mem_edge (mem_del_of_not_mem he hv) hy hy'

theorem mem_verts_of_reachable_ne {E : Finset (Finset α)} {a b : α}
    (h : (adjGraph E).Reachable a b) (hab : a ≠ b) : a ∈ verts E := by
  obtain ⟨p⟩ := h
  cases p with
  | nil => exact absurd rfl hab
  | cons hadj _ => exact adj_mem_verts hadj.symm

theorem mem_verts_compOf_of_reachable {E : Finset (Finset α)} {t y : α} (ht : t ∈ verts E)
    (h : (adjGraph E).Reachable t y) : y ∈ verts (compOf E t) := by
  have hy : y ∈ verts E := reachable_mem_verts h ht
  rw [(compOf_eq_compOf_iff ht hy).mpr h]
  exact mem_verts_compOf hy

theorem eq_of_two_of_deg {H : Finset (Finset α)} {v : α} (hdeg : deg H v ≤ 2)
    {e₁ e₂ : Finset α} (h₁ : e₁ ∈ H) (h₂ : e₂ ∈ H) (hv₁ : v ∈ e₁) (hv₂ : v ∈ e₂)
    (h₁₂ : e₁ ≠ e₂) {g : Finset α} (hg : g ∈ H) (hvg : v ∈ g) : g = e₁ ∨ g = e₂ := by
  by_contra hne
  simp only [not_or] at hne
  have hsub : ({g, e₁, e₂} : Finset (Finset α)) ⊆ H.filter (v ∈ ·) := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hg, hvg⟩
    · exact Finset.mem_filter.mpr ⟨h₁, hv₁⟩
    · exact Finset.mem_filter.mpr ⟨h₂, hv₂⟩
  have h3 : ({g, e₁, e₂} : Finset (Finset α)).card = 3 :=
    Finset.card_eq_three.mpr ⟨_, _, _, hne.1, hne.2, h₁₂, rfl⟩
  have h4 := Finset.card_le_card hsub
  have h5 : (H.filter (v ∈ ·)).card = deg H v := rfl
  omega

theorem eq_of_three_of_deg {H : Finset (Finset α)} {v : α} (hdeg : deg H v ≤ 3)
    {e₁ e₂ e₃ : Finset α} (h₁ : e₁ ∈ H) (h₂ : e₂ ∈ H) (h₃ : e₃ ∈ H) (hv₁ : v ∈ e₁)
    (hv₂ : v ∈ e₂) (hv₃ : v ∈ e₃) (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)
    {g : Finset α} (hg : g ∈ H) (hvg : v ∈ g) : g = e₁ ∨ g = e₂ ∨ g = e₃ := by
  by_contra hne
  simp only [not_or] at hne
  have hsub : ({g, e₁, e₂, e₃} : Finset (Finset α)) ⊆ H.filter (v ∈ ·) := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hg, hvg⟩
    · exact Finset.mem_filter.mpr ⟨h₁, hv₁⟩
    · exact Finset.mem_filter.mpr ⟨h₂, hv₂⟩
    · exact Finset.mem_filter.mpr ⟨h₃, hv₃⟩
  have hg' : g ∉ ({e₁, e₂, e₃} : Finset (Finset α)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne.1, hne.2.1, hne.2.2⟩
  have h4 : ({g, e₁, e₂, e₃} : Finset (Finset α)).card = 4 := by
    rw [Finset.card_insert_of_notMem hg',
      Finset.card_eq_three.mpr ⟨_, _, _, h₁₂, h₁₃, h₂₃, rfl⟩]
  have h5 := Finset.card_le_card hsub
  have h6 : (H.filter (v ∈ ·)).card = deg H v := rfl
  omega

theorem deg_le_two_of_only {H : Finset (Finset α)} {v : α} {e e' : Finset α}
    (h : ∀ g ∈ H, v ∈ g → g = e ∨ g = e') : deg H v ≤ 2 := by
  have hsub : H.filter (v ∈ ·) ⊆ {e, e'} := by
    intro g hg
    obtain ⟨hgH, hvg⟩ := Finset.mem_filter.mp hg
    rcases h g hgH hvg with rfl | rfl <;> simp
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

omit [DecidableEq α] in
theorem distinct_of_injective_seven {a₀ a₁ a₂ a₃ a₄ a₅ a₆ : α}
    (h : Function.Injective ![a₀, a₁, a₂, a₃, a₄, a₅, a₆]) :
    (a₀ ≠ a₁ ∧ a₀ ≠ a₂ ∧ a₀ ≠ a₃ ∧ a₀ ≠ a₄ ∧ a₀ ≠ a₅ ∧ a₀ ≠ a₆) ∧
      (a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₁ ≠ a₄ ∧ a₁ ≠ a₅ ∧ a₁ ≠ a₆) ∧
      (a₂ ≠ a₃ ∧ a₂ ≠ a₄ ∧ a₂ ≠ a₅ ∧ a₂ ≠ a₆) ∧ (a₃ ≠ a₄ ∧ a₃ ≠ a₅ ∧ a₃ ≠ a₆) ∧
      (a₄ ≠ a₅ ∧ a₄ ≠ a₆) ∧ a₅ ≠ a₆ := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_⟩, ?_⟩
  · exact h.ne (show (0 : Fin 7) ≠ 1 by decide)
  · exact h.ne (show (0 : Fin 7) ≠ 2 by decide)
  · exact h.ne (show (0 : Fin 7) ≠ 3 by decide)
  · exact h.ne (show (0 : Fin 7) ≠ 4 by decide)
  · exact h.ne (show (0 : Fin 7) ≠ 5 by decide)
  · exact h.ne (show (0 : Fin 7) ≠ 6 by decide)
  · exact h.ne (show (1 : Fin 7) ≠ 2 by decide)
  · exact h.ne (show (1 : Fin 7) ≠ 3 by decide)
  · exact h.ne (show (1 : Fin 7) ≠ 4 by decide)
  · exact h.ne (show (1 : Fin 7) ≠ 5 by decide)
  · exact h.ne (show (1 : Fin 7) ≠ 6 by decide)
  · exact h.ne (show (2 : Fin 7) ≠ 3 by decide)
  · exact h.ne (show (2 : Fin 7) ≠ 4 by decide)
  · exact h.ne (show (2 : Fin 7) ≠ 5 by decide)
  · exact h.ne (show (2 : Fin 7) ≠ 6 by decide)
  · exact h.ne (show (3 : Fin 7) ≠ 4 by decide)
  · exact h.ne (show (3 : Fin 7) ≠ 5 by decide)
  · exact h.ne (show (3 : Fin 7) ≠ 6 by decide)
  · exact h.ne (show (4 : Fin 7) ≠ 5 by decide)
  · exact h.ne (show (4 : Fin 7) ≠ 6 by decide)
  · exact h.ne (show (5 : Fin 7) ≠ 6 by decide)

theorem TypeI.sub {H K : Finset (Finset α)} {u a₁ b₁ a₂ b₂ a₃ b₃ z : α}
    (h : TypeI H u a₁ b₁ a₂ b₂ a₃ b₃ z K) : K ∈ comps (del H {u}) ∧ K ⊆ H := by
  obtain ⟨-, hcs, -⟩ := h
  have hK : K ∈ comps (del H {u}) := by rw [hcs.comps_eq]; simp
  exact ⟨hK, comp_subset hK⟩

theorem TypeI.not_mem {H K : Finset (Finset α)} {u a₁ b₁ a₂ b₂ a₃ b₃ z : α}
    (h : TypeI H u a₁ b₁ a₂ b₂ a₃ b₃ z K) :
    u ∉ verts K ∧ a₁ ∉ verts K ∧ a₂ ∉ verts K ∧ z ∉ verts K ∧ (∀ e ∈ K, u ∉ e) := by
  obtain ⟨-, hcs, -⟩ := h
  have hK : K ∈ comps (del H {u}) := by rw [hcs.comps_eq]; simp
  have hf : ({{a₁, a₂, z}} : Finset (Finset α)) ∈ comps (del H {u}) := by
    rw [hcs.comps_eq]; simp
  have hd := disjoint_verts_of_comps hf hK hcs.ne
  rw [verts_singleton] at hd
  refine ⟨x_not_mem_verts_comp hK, Finset.disjoint_left.mp hd (by simp),
    Finset.disjoint_left.mp hd (by simp), Finset.disjoint_left.mp hd (by simp),
    fun e he => x_not_mem_of_mem_comp hK he⟩

theorem TypeI.ne_z {H K : Finset (Finset α)} (hL : IsL3 H) {u a₁ b₁ a₂ b₂ a₃ b₃ z : α}
    (h : TypeI H u a₁ b₁ a₂ b₂ a₃ b₃ z K) :
    z ≠ u ∧ z ≠ a₁ ∧ z ≠ a₂ ∧ z ≠ b₁ ∧ z ≠ b₂ ∧ z ≠ a₃ ∧ z ≠ b₃ := by
  obtain ⟨-, -, -, hzK, -⟩ := TypeI.not_mem h
  obtain ⟨-, hcs, -, hb₁, hb₂, ha₃, hb₃, -⟩ := h
  obtain ⟨-, h1, h2⟩ := triple_ne hL hcs.mem
  have hf : ({{a₁, a₂, z}} : Finset (Finset α)) ∈ comps (del H {u}) := by
    rw [hcs.comps_eq]; simp
  have huf : u ∉ ({a₁, a₂, z} : Finset α) :=
    x_not_mem_of_mem_comp hf (Finset.mem_singleton_self _)
  refine ⟨?_, Ne.symm h1, Ne.symm h2, ?_, ?_, ?_, ?_⟩
  · rintro rfl
    exact huf (by simp)
  · rintro rfl
    exact hzK hb₁
  · rintro rfl
    exact hzK hb₂
  · rintro rfl
    exact hzK ha₃
  · rintro rfl
    exact hzK hb₃

theorem TypeI.swap12 {H K : Finset (Finset α)} {u a₁ b₁ a₂ b₂ a₃ b₃ z : α}
    (h : TypeI H u a₁ b₁ a₂ b₂ a₃ b₃ z K) : TypeI H u a₂ b₂ a₁ b₁ a₃ b₃ z K := by
  obtain ⟨hs, hcs, hz, hb₁, hb₂, ha₃, hb₃, i₁, i₂, i₃, i₄⟩ := h
  obtain ⟨m₁, m₂, m₃, n₁₂, n₁₃, n₂₃, ho⟩ := hs
  have hf : ({a₂, a₁, z} : Finset α) = {a₁, a₂, z} := Finset.insert_comm _ _ _
  refine ⟨⟨m₂, m₁, m₃, Ne.symm n₁₂, n₂₃, n₁₃, ?_⟩, ?_, hz, hb₂, hb₁, ha₃, hb₃, i₃, i₄, i₁, i₂⟩
  · intro e he hue
    rcases ho e he hue with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · rw [hf]
    exact hcs

theorem TypeI.swap3 {H K : Finset (Finset α)} {u a₁ b₁ a₂ b₂ a₃ b₃ z : α}
    (h : TypeI H u a₁ b₁ a₂ b₂ a₃ b₃ z K) : TypeI H u a₁ b₁ a₂ b₂ b₃ a₃ z K := by
  obtain ⟨hs, hcs, hz, hb₁, hb₂, ha₃, hb₃, i₁, i₂, i₃, i₄⟩ := h
  obtain ⟨m₁, m₂, m₃, n₁₂, n₁₃, n₂₃, ho⟩ := hs
  have he : ({u, b₃, a₃} : Finset α) = {u, a₃, b₃} := tri_eq_of_perm (by intro v; tauto)
  refine ⟨⟨m₁, m₂, (by rw [he]; exact m₃), n₁₂, (by rw [he]; exact n₁₃), (by rw [he]; exact n₂₃),
    ?_⟩,
    hcs, hz, hb₁, hb₂, hb₃, ha₃, i₂, i₁, i₄, i₃⟩
  intro e he' hue
  rw [he]
  exact ho e he' hue

theorem one_comp_false [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H) {v : α}
    (hv3 : deg H v = 3) {e e' : Finset α} (he : e ∈ H) (he' : e' ∈ H) (hve : v ∈ e)
    (hve' : v ∈ e') (hee' : e ≠ e') {C : Finset (Finset α)} (hC : C ∈ comps (del H {v}))
    (hin : ∀ y ∈ e ∪ e', y ≠ v → y ∈ verts C) : False := by
  obtain ⟨hcard, hlight, -, -, -⟩ := lemma5_three hH hv3
  have hv : v ∈ verts H := mem_verts_of_mem he hve
  obtain ⟨C₂, hC₂, hne⟩ : ∃ C₂ ∈ comps (del H {v}), C₂ ≠ C := by
    obtain ⟨X, Y, hXY, hXYeq⟩ := Finset.card_eq_two.mp hcard
    rw [hXYeq] at hC ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl
    · exact ⟨Y, by simp, Ne.symm hXY⟩
    · exact ⟨X, by simp, hXY⟩
  have h2 := lemma3 hH hv hC₂ (hlight C₂ hC₂)
  have hd : Disjoint (verts C) (verts C₂) := disjoint_verts_of_comps hC hC₂ (Ne.symm hne)
  have hvC₂ : v ∉ verts C₂ := x_not_mem_verts_comp hC₂
  have hfar : ∀ f, f = e ∨ f = e' → Disjoint f (verts C₂) := by
    intro f hf
    rw [Finset.disjoint_left]
    intro y hyf hyC₂
    have hyv : y ≠ v := fun h => hvC₂ (h ▸ hyC₂)
    have hy : y ∈ e ∪ e' := by
      rcases hf with rfl | rfl
      · exact Finset.mem_union_left _ hyf
      · exact Finset.mem_union_right _ hyf
    exact Finset.disjoint_left.mp hd (hin y hy hyv) hyC₂
  have hsub : H.filter (fun g => v ∈ g ∧ ¬ Disjoint g (verts C₂)) ⊆
      ((H.filter (v ∈ ·)).erase e).erase e' := by
    intro g hg
    obtain ⟨hgH, hvg, hgd⟩ := Finset.mem_filter.mp hg
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hgH, hvg⟩⟩⟩
    · rintro rfl
      exact hgd (hfar _ (Or.inr rfl))
    · rintro rfl
      exact hgd (hfar _ (Or.inl rfl))
  have hc := Finset.card_le_card hsub
  have he₁ : e ∈ H.filter (v ∈ ·) := Finset.mem_filter.mpr ⟨he, hve⟩
  have he₂ : e' ∈ (H.filter (v ∈ ·)).erase e :=
    Finset.mem_erase.mpr ⟨Ne.symm hee', Finset.mem_filter.mpr ⟨he', hve'⟩⟩
  rw [Finset.card_erase_of_mem he₂, Finset.card_erase_of_mem he₁] at hc
  have hd3 : (H.filter (v ∈ ·)).card = 3 := hv3
  omega

theorem mem_verts_del_of_deg3 [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H) {v : α}
    (hv3 : deg H v = 3) {y : α} (hy : y ∈ verts H) (hyv : y ≠ v) : y ∈ verts (del H {v}) := by
  obtain ⟨-, -, hlost, -, -⟩ := lemma5_three hH hv3
  by_contra h
  have hl : y ∈ (verts H \ verts (del H {v})).erase v :=
    Finset.mem_erase.mpr ⟨hyv, Finset.mem_sdiff.mpr ⟨hy, h⟩⟩
  rw [hlost] at hl
  simp at hl

theorem only_two_edges [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H)
    {v p₁ q₁ p₂ q₂ : α} (he : ({v, p₁, q₁} : Finset α) ∈ H) (he' : ({v, p₂, q₂} : Finset α) ∈ H)
    (hne : ({v, p₁, q₁} : Finset α) ≠ {v, p₂, q₂})
    (hq₁ : (adjGraph (del H {v})).Reachable p₁ q₁) (hp₂ : (adjGraph (del H {v})).Reachable p₁ p₂)
    (hq₂ : (adjGraph (del H {v})).Reachable p₁ q₂) {g : Finset α} (hg : g ∈ H) (hvg : v ∈ g) :
    g = {v, p₁, q₁} ∨ g = {v, p₂, q₂} := by
  by_contra hno
  simp only [not_or] at hno
  have hL := hH.1.1
  have hge : 3 ≤ deg H v := by
    have hsub : ({g, {v, p₁, q₁}, {v, p₂, q₂}} : Finset (Finset α)) ⊆ H.filter (v ∈ ·) := by
      intro f hf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hg, hvg⟩
      · exact Finset.mem_filter.mpr ⟨he, by simp⟩
      · exact Finset.mem_filter.mpr ⟨he', by simp⟩
    have h3 : ({g, {v, p₁, q₁}, {v, p₂, q₂}} : Finset (Finset α)).card = 3 :=
      Finset.card_eq_three.mpr ⟨_, _, _, hno.1, hno.2, hne, rfl⟩
    have h4 := Finset.card_le_card hsub
    have h5 : (H.filter (v ∈ ·)).card = deg H v := rfl
    omega
  have h3 : deg H v = 3 := le_antisymm (lemma5 hH v) hge
  obtain ⟨-, -, hpq⟩ := triple_ne hL he
  have hp₁ : p₁ ∈ verts (del H {v}) := mem_verts_of_reachable_ne hq₁ hpq
  have hC : compOf (del H {v}) p₁ ∈ comps (del H {v}) := mem_comps.mpr ⟨p₁, hp₁, rfl⟩
  refine one_comp_false hH h3 he he' (by simp) (by simp) hne hC ?_
  intro y hy hyv
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with (rfl | rfl | rfl) | (rfl | rfl | rfl)
  · exact absurd rfl hyv
  · exact mem_verts_compOf hp₁
  · exact mem_verts_compOf_of_reachable hp₁ hq₁
  · exact absurd rfl hyv
  · exact mem_verts_compOf_of_reachable hp₁ hp₂
  · exact mem_verts_compOf_of_reachable hp₁ hq₂

theorem deg_le_two_of_reach [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H)
    {v p₁ q₁ p₂ q₂ : α} (he : ({v, p₁, q₁} : Finset α) ∈ H) (he' : ({v, p₂, q₂} : Finset α) ∈ H)
    (hne : ({v, p₁, q₁} : Finset α) ≠ {v, p₂, q₂})
    (hq₁ : (adjGraph (del H {v})).Reachable p₁ q₁) (hp₂ : (adjGraph (del H {v})).Reachable p₁ p₂)
    (hq₂ : (adjGraph (del H {v})).Reachable p₁ q₂) : deg H v ≤ 2 := by
  exact deg_le_two_of_only (fun g hg hvg => only_two_edges hH he he' hne hq₁ hp₂ hq₂ hg hvg)

theorem CapSplit.del_eq {H K : Finset (Finset α)} (hH : MinCounter H) {v : α} {c : Finset α}
    (hcs : CapSplit H v c K) : del H {v} = {c} ∪ K := by
  have hne : ∀ f ∈ del H {v}, f.Nonempty := fun f hf =>
    InA.edges_nonempty hH.1 f (Finset.mem_filter.mp hf).1
  exact del_eq_union hne hcs.comps_eq

theorem CapSplit.disj {H K : Finset (Finset α)} {v : α} {c : Finset α} (hcs : CapSplit H v c K) :
    Disjoint c (verts K) ∧ v ∉ c ∧ K ∈ comps (del H {v}) ∧
      ({c} : Finset (Finset α)) ∈ comps (del H {v}) := by
  have hc : ({c} : Finset (Finset α)) ∈ comps (del H {v}) := by rw [hcs.comps_eq]; simp
  have hK : K ∈ comps (del H {v}) := by rw [hcs.comps_eq]; simp
  have hd := disjoint_verts_of_comps hc hK hcs.ne
  rw [verts_singleton] at hd
  exact ⟨hd, x_not_mem_of_mem_comp hc (Finset.mem_singleton_self c), hK, hc⟩

theorem CapSplit.mem_of_meet {H K : Finset (Finset α)} (hH : MinCounter H) {v : α}
    {c : Finset α} (hcs : CapSplit H v c K) {e e' : Finset α} (he : e ∈ del H {v})
    (he' : e' ∈ del H {v}) (hee' : e ≠ e') (hmeet : ¬ Disjoint e e') : e ∈ K := by
  have hdel := hcs.del_eq hH
  obtain ⟨hd, -, -, -⟩ := hcs.disj
  rw [hdel] at he he'
  rcases Finset.mem_union.mp he with h1 | h1
  · rw [Finset.mem_singleton] at h1
    subst h1
    rcases Finset.mem_union.mp he' with h2 | h2
    · exact absurd (Finset.mem_singleton.mp h2).symm hee'
    · obtain ⟨y, hye, hye'⟩ := Finset.not_disjoint_iff.mp hmeet
      exact absurd (mem_verts_of_mem h2 hye') (Finset.disjoint_left.mp hd hye)
  · exact h1

theorem join_isL3 {K : Finset (Finset α)} (hK : IsL3 K) {p q r s w : α} (hw : w ∉ verts K)
    (hp : p ∈ verts K) (hq : q ∈ verts K) (hr : r ∈ verts K) (hs : s ∈ verts K)
    (hpq : p ≠ q) (hrs : r ≠ s) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s)
    (hpqK : ∀ e ∈ K, ¬ (p ∈ e ∧ q ∈ e)) (hrsK : ∀ e ∈ K, ¬ (r ∈ e ∧ s ∈ e)) :
    IsL3 (insert {r, s, w} (insert {p, q, w} K)) := by
  obtain ⟨hL1, -, -⟩ := fresh_triple_data hK hp hq hpq hw hpqK
  have hrw : r ≠ w := fun h => hw (h ▸ hr)
  have hsw : s ≠ w := fun h => hw (h ▸ hs)
  have hpw : p ≠ w := fun h => hw (h ▸ hp)
  have hqw : q ≠ w := fun h => hw (h ▸ hq)
  have hcard : ({r, s, w} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hrs, hrw]), Finset.card_pair hsw]
  apply IsL3_insert hL1 hcard
  intro e he
  rw [Finset.card_le_one]
  intro a ha b hb
  obtain ⟨hae, har⟩ := Finset.mem_inter.mp ha
  obtain ⟨hbe, hbr⟩ := Finset.mem_inter.mp hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at har hbr
  rcases Finset.mem_insert.mp he with rfl | he
  · -- the only common vertex of {p, q, w} and {r, s, w} is w
    simp only [Finset.mem_insert, Finset.mem_singleton] at hae hbe
    have key : ∀ y, (y = p ∨ y = q ∨ y = w) → (y = r ∨ y = s ∨ y = w) → y = w := by
      rintro y (rfl | rfl | rfl) (h | h | h)
      · exact absurd h hpr
      · exact absurd h hps
      · exact h
      · exact absurd h hqr
      · exact absurd h hqs
      · exact h
      · rfl
      · rfl
      · rfl
    rw [key a hae har, key b hbe hbr]
  · have hwe : w ∉ e := fun h => hw (mem_verts_of_mem he h)
    rcases har with rfl | rfl | rfl <;> rcases hbr with rfl | rfl | rfl
    all_goals first
      | rfl
      | exact absurd hae hwe
      | exact absurd hbe hwe
      | exact ((hrsK e he) ⟨hae, hbe⟩).elim
      | exact ((hrsK e he) ⟨hbe, hae⟩).elim

theorem join_tau {K : Finset (Finset α)} (hne : ∀ e ∈ K, e.Nonempty) {p q r s w : α}
    (hw : w ∉ verts K) (hpr : Incomp K p r) (hps : Incomp K p s) (hqr : Incomp K q r)
    (hqs : Incomp K q s) : tau K + 1 ≤ tau (insert {r, s, w} (insert {p, q, w} K)) := by
  have hn := all_edges_nonempty_insert (f := ({r, s, w} : Finset α)) ⟨w, by simp⟩
    (all_edges_nonempty_insert (f := ({p, q, w} : Finset α)) ⟨w, by simp⟩ hne)
  obtain ⟨T, hT⟩ := tauSet_nonempty_of_edges_nonempty hn
  by_contra hsmall
  have hcard : T.card = tau (insert {r, s, w} (insert {p, q, w} K)) := hT.2
  have hTT : IsTransversal K T := fun e he =>
    hT.1 e (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he))
  obtain ⟨hTK, hsub⟩ := tauSet_of_transversal_of_card_le hTT (by omega)
  have hwT : w ∉ T := fun h => hw (hsub h)
  have h1 : r ∈ T ∨ s ∈ T := by
    obtain ⟨y, hy⟩ := hT.1 {r, s, w} (Finset.mem_insert_self _ _)
    obtain ⟨hyf, hyT⟩ := Finset.mem_inter.mp hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hyf
    rcases hyf with rfl | rfl | rfl
    · exact Or.inl hyT
    · exact Or.inr hyT
    · exact absurd hyT hwT
  have h2 : p ∈ T ∨ q ∈ T := by
    obtain ⟨y, hy⟩ := hT.1 {p, q, w} (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    obtain ⟨hyf, hyT⟩ := Finset.mem_inter.mp hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hyf
    rcases hyf with rfl | rfl | rfl
    · exact Or.inl hyT
    · exact Or.inr hyT
    · exact absurd hyT hwT
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact hpr T hTK ⟨h2, h1⟩
  · exact hqr T hTK ⟨h2, h1⟩
  · exact hps T hTK ⟨h2, h1⟩
  · exact hqs T hTK ⟨h2, h1⟩

theorem join_not_F7Free {H K : Finset (Finset α)} (hH : MinCounter H) (hK : InA K)
    (hKc : ncomp K = 1) (hm : K.card + 3 ≤ H.card) (hphi : phi K ≤ 1) {p q r s w : α}
    (hw : w ∉ verts K) (hp : p ∈ verts K) (hq : q ∈ verts K) (hr : r ∈ verts K)
    (hs : s ∈ verts K) (hpq : p ≠ q) (hrs : r ≠ s) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r)
    (hqs : q ≠ s) (hpqK : ∀ e ∈ K, ¬ (p ∈ e ∧ q ∈ e)) (hrsK : ∀ e ∈ K, ¬ (r ∈ e ∧ s ∈ e))
    (i₁ : Incomp K p r) (i₂ : Incomp K p s) (i₃ : Incomp K q r) (i₄ : Incomp K q s) :
    ¬ F7Free (insert {r, s, w} (insert {p, q, w} K)) := by
  intro hfree
  have hL := join_isL3 hK.1 hw hp hq hr hs hpq hrs hpr hps hqr hqs hpqK hrsK
  have ht := join_tau (InA.edges_nonempty hK) hw i₁ i₂ i₃ i₄
  have hc1 : ncomp (insert {p, q, w} K) = 1 :=
    ncomp_insert_of_meets hKc ⟨p, Finset.mem_inter.mpr ⟨by simp, hp⟩⟩
  have hc : ncomp (insert {r, s, w} (insert {p, q, w} K)) = 1 := by
    refine ncomp_insert_of_meets hc1 ⟨r, Finset.mem_inter.mpr ⟨by simp, ?_⟩⟩
    rw [verts_insert]
    exact Finset.mem_union_right _ hr
  have hcard : (insert {r, s, w} (insert {p, q, w} K)).card ≤ K.card + 2 := by
    have h1 := Finset.card_insert_le ({r, s, w} : Finset α) (insert {p, q, w} K)
    have h2 := Finset.card_insert_le ({p, q, w} : Finset α) K
    omega
  have hverts : (verts (insert {r, s, w} (insert {p, q, w} K))).card ≤ (verts K).card + 1 := by
    have hsub : verts (insert {r, s, w} (insert {p, q, w} K)) ⊆ insert w (verts K) := by
      rw [verts_insert, verts_insert]
      intro v hv
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with (rfl | rfl | rfl) | (rfl | rfl | rfl) | hv
      · exact Finset.mem_insert_of_mem hr
      · exact Finset.mem_insert_of_mem hs
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem hp
      · exact Finset.mem_insert_of_mem hq
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem hv
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have h0 := hH.2.2 _ ⟨hL, hfree⟩ (by omega)
  unfold phi at h0 hphi
  rw [hc] at h0
  rw [hKc] at hphi
  push_cast at h0 hphi
  omega

theorem pair_of_tri_eq {a b c d w : α} (h : ({a, b, w} : Finset α) = {c, d, w}) (ha : a ≠ w)
    (hb : b ≠ w) (hab : a ≠ b) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha' : a ∈ ({c, d, w} : Finset α) := by rw [← h]; simp
  have hb' : b ∈ ({c, d, w} : Finset α) := by rw [← h]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
  rcases ha' with rfl | rfl | rfl
  · rcases hb' with rfl | rfl | rfl
    · exact absurd rfl hab
    · exact Or.inl ⟨rfl, rfl⟩
    · exact absurd rfl hb
  · rcases hb' with rfl | rfl | rfl
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hab
    · exact absurd rfl hb
  · exact absurd rfl ha

theorem f7_noncentre {g : Fin 7 → α} (hg : Function.Injective g) {E : Finset α}
    (hE : E ∈ f7edges g) {w : α} (hwE : w ∈ E) (hw0 : w ≠ g 0) :
    ∃ x' y₁ y₂ s₁ s₂ : α, Function.Injective ![g 0, x', y₁, y₂, s₁, s₂, w] ∧
      ({g 0, x', w} : Finset α) ∈ f7edges g ∧ ({y₁, y₂, w} : Finset α) ∈ f7edges g ∧
      ({g 0, y₁, s₁} : Finset α) ∈ f7edges g ∧ ({g 0, y₂, s₂} : Finset α) ∈ f7edges g ∧
      ({x', s₁, s₂} : Finset α) ∈ f7edges g := by
  have e012 : ({g 0, g 1, g 2} : Finset α) ∈ f7edges g := by simp [f7edges]
  have e034 : ({g 0, g 3, g 4} : Finset α) ∈ f7edges g := by simp [f7edges]
  have e056 : ({g 0, g 5, g 6} : Finset α) ∈ f7edges g := by simp [f7edges]
  have e135 : ({g 1, g 3, g 5} : Finset α) ∈ f7edges g := by simp [f7edges]
  have e246 : ({g 2, g 4, g 6} : Finset α) ∈ f7edges g := by simp [f7edges]
  have hw : w = g 1 ∨ w = g 2 ∨ w = g 3 ∨ w = g 4 ∨ w = g 5 ∨ w = g 6 := by
    simp only [f7edges, Finset.mem_insert, Finset.mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwE <;>
      rcases hwE with hh | hh | hh <;>
      first
        | exact absurd hh hw0
        | simp only [hh, true_or, or_true]
  have I : ∀ i₀ i₁ i₂ i₃ i₄ i₅ i₆ : Fin 7,
      ((i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ i₀ ≠ i₃ ∧ i₀ ≠ i₄ ∧ i₀ ≠ i₅ ∧ i₀ ≠ i₆) ∧
        (i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₁ ≠ i₄ ∧ i₁ ≠ i₅ ∧ i₁ ≠ i₆) ∧
        (i₂ ≠ i₃ ∧ i₂ ≠ i₄ ∧ i₂ ≠ i₅ ∧ i₂ ≠ i₆) ∧ (i₃ ≠ i₄ ∧ i₃ ≠ i₅ ∧ i₃ ≠ i₆) ∧
        (i₄ ≠ i₅ ∧ i₄ ≠ i₆) ∧ i₅ ≠ i₆) →
      Function.Injective ![g i₀, g i₁, g i₂, g i₃, g i₄, g i₅, g i₆] := by
    intro i₀ i₁ i₂ i₃ i₄ i₅ i₆ h
    obtain ⟨⟨h01, h02, h03, h04, h05, h06⟩, ⟨h12, h13, h14, h15, h16⟩, ⟨h23, h24, h25, h26⟩,
      ⟨h34, h35, h36⟩, ⟨h45, h46⟩, h56⟩ := h
    exact injective_seven ⟨⟨hg.ne h01, hg.ne h02, hg.ne h03, hg.ne h04, hg.ne h05, hg.ne h06⟩,
      ⟨hg.ne h12, hg.ne h13, hg.ne h14, hg.ne h15, hg.ne h16⟩,
      ⟨hg.ne h23, hg.ne h24, hg.ne h25, hg.ne h26⟩, ⟨hg.ne h34, hg.ne h35, hg.ne h36⟩,
      ⟨hg.ne h45, hg.ne h46⟩, hg.ne h56⟩
  -- the table of (F-iii): for w = g i the copy has the edges {x, x', w}, {y₁, y₂, w},
  -- {x, y₁, s₁}, {x, y₂, s₂}, {x', s₁, s₂} with x = g 0
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨g 2, g 3, g 5, g 4, g 6, I 0 2 3 5 4 6 1 (by decide),
      mem_of_perm e012 (fun _ => or_congr Iff.rfl or_comm),
      mem_of_perm e135 (fun _ => or_assoc.symm.trans or_comm),
      mem_of_perm e034 (fun _ => Iff.rfl),
      mem_of_perm e056 (fun _ => Iff.rfl),
      mem_of_perm e246 (fun _ => Iff.rfl)⟩
  · exact ⟨g 1, g 4, g 6, g 3, g 5, I 0 1 4 6 3 5 2 (by decide),
      mem_of_perm e012 (fun _ => Iff.rfl),
      mem_of_perm e246 (fun _ => or_assoc.symm.trans or_comm),
      mem_of_perm e034 (fun _ => or_congr Iff.rfl or_comm),
      mem_of_perm e056 (fun _ => or_congr Iff.rfl or_comm),
      mem_of_perm e135 (fun _ => Iff.rfl)⟩
  · exact ⟨g 4, g 1, g 5, g 2, g 6, I 0 4 1 5 2 6 3 (by decide),
      mem_of_perm e034 (fun _ => or_congr Iff.rfl or_comm),
      mem_of_perm e135 (fun _ => or_congr Iff.rfl or_comm),
      mem_of_perm e012 (fun _ => Iff.rfl),
      mem_of_perm e056 (fun _ => Iff.rfl),
      mem_of_perm e246 (fun _ => or_left_comm)⟩
  · exact ⟨g 3, g 2, g 6, g 1, g 5, I 0 3 2 6 1 5 4 (by decide),
      mem_of_perm e034 (fun _ => Iff.rfl),
      mem_of_perm e246 (fun _ => or_congr Iff.rfl or_comm),
      mem_of_perm e012 (fun _ => or_congr Iff.rfl or_comm),
      mem_of_perm e056 (fun _ => or_congr Iff.rfl or_comm),
      mem_of_perm e135 (fun _ => or_left_comm)⟩
  · exact ⟨g 6, g 1, g 3, g 2, g 4, I 0 6 1 3 2 4 5 (by decide),
      mem_of_perm e056 (fun _ => or_congr Iff.rfl or_comm),
      mem_of_perm e135 (fun _ => Iff.rfl),
      mem_of_perm e012 (fun _ => Iff.rfl),
      mem_of_perm e034 (fun _ => Iff.rfl),
      mem_of_perm e246 (fun _ => or_comm.trans or_assoc)⟩
  · exact ⟨g 5, g 2, g 4, g 1, g 3, I 0 5 2 4 1 3 6 (by decide),
      mem_of_perm e056 (fun _ => Iff.rfl),
      mem_of_perm e246 (fun _ => Iff.rfl),
      mem_of_perm e012 (fun _ => or_congr Iff.rfl or_comm),
      mem_of_perm e034 (fun _ => or_congr Iff.rfl or_comm),
      mem_of_perm e135 (fun _ => or_comm.trans or_assoc)⟩

theorem gadget_copy {K : Finset (Finset α)} (hK : F7Free K) {p q r s w : α} (hw : w ∉ verts K)
    (hnot : ¬ F7Free (insert {r, s, w} (insert {p, q, w} K))) :
    ∃ x x' y₁ y₂ s₁ s₂ : α, Function.Injective ![x, x', y₁, y₂, s₁, s₂, w] ∧
      (({x, x', w} : Finset α) = {r, s, w} ∨ ({x, x', w} : Finset α) = {p, q, w}) ∧
      (({y₁, y₂, w} : Finset α) = {r, s, w} ∨ ({y₁, y₂, w} : Finset α) = {p, q, w}) ∧
      ({x, x', w} : Finset α) ≠ {y₁, y₂, w} ∧
      ({x, y₁, s₁} : Finset α) ∈ K ∧ ({x, y₂, s₂} : Finset α) ∈ K ∧
      ({x', s₁, s₂} : Finset α) ∈ K := by
  have hwK : ∀ e ∈ K, w ∉ e := fun e he h => hw (mem_verts_of_mem he h)
  have hthrough : ∀ e ∈ insert {r, s, w} (insert {p, q, w} K), w ∈ e →
      e = {r, s, w} ∨ e = {p, q, w} := by
    intro e he hwe
    rcases Finset.mem_insert.mp he with h | he
    · exact Or.inl h
    rcases Finset.mem_insert.mp he with h | he
    · exact Or.inr h
    exact absurd hwe (hwK e he)
  have hoff : ∀ e ∈ insert {r, s, w} (insert {p, q, w} K), w ∉ e → e ∈ K := by
    intro e he hwe
    rcases Finset.mem_insert.mp he with rfl | he
    · simp at hwe
    rcases Finset.mem_insert.mp he with rfl | he
    · simp at hwe
    exact he
  obtain ⟨g, hg, hsub⟩ := exists_copy_of_not_F7Free hnot
  obtain ⟨E, hE, hEK⟩ : ∃ E ∈ f7edges g, E ∉ K := by
    by_contra hno
    refine not_subset_of_F7Free hK hg ?_
    intro E hE
    by_contra hEK
    exact hno ⟨E, hE, hEK⟩
  have hwE : w ∈ E := by
    by_contra hwE
    exact hEK (hoff E (hsub hE) hwE)
  -- w is not the centre: only two edges of the new hypergraph contain w
  have hw0 : w ≠ g 0 := by
    intro h0
    have m1 : ({g 0, g 1, g 2} : Finset α) ∈ f7edges g := by simp [f7edges]
    have m2 : ({g 0, g 3, g 4} : Finset α) ∈ f7edges g := by simp [f7edges]
    have m3 : ({g 0, g 5, g 6} : Finset α) ∈ f7edges g := by simp [f7edges]
    have n12 : ({g 0, g 1, g 2} : Finset α) ≠ {g 0, g 3, g 4} :=
      ne_of_mem_not_mem (y := g 1) (by simp) (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hg.ne (by decide), hg.ne (by decide), hg.ne (by decide)⟩)
    have n13 : ({g 0, g 1, g 2} : Finset α) ≠ {g 0, g 5, g 6} :=
      ne_of_mem_not_mem (y := g 1) (by simp) (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hg.ne (by decide), hg.ne (by decide), hg.ne (by decide)⟩)
    have n23 : ({g 0, g 3, g 4} : Finset α) ≠ {g 0, g 5, g 6} :=
      ne_of_mem_not_mem (y := g 3) (by simp) (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hg.ne (by decide), hg.ne (by decide), hg.ne (by decide)⟩)
    rcases hthrough _ (hsub m1) (by rw [h0]; simp) with h1 | h1 <;>
      rcases hthrough _ (hsub m2) (by rw [h0]; simp) with h2 | h2 <;>
      rcases hthrough _ (hsub m3) (by rw [h0]; simp) with h3 | h3
    all_goals first
      | exact n12 (h1.trans h2.symm)
      | exact n13 (h1.trans h3.symm)
      | exact n23 (h2.trans h3.symm)
  obtain ⟨x', y₁, y₂, s₁, s₂, hinj, hA, hB, hC₁, hC₂, hC₃⟩ := f7_noncentre hg hE hwE hw0
  obtain ⟨⟨h01, h02, h03, h04, h05, h06⟩, ⟨h12, h13, h14, h15, h16⟩, ⟨h23, h24, h25, h26⟩,
    ⟨h34, h35, h36⟩, ⟨h45, h46⟩, h56⟩ := distinct_of_injective_seven hinj
  refine ⟨g 0, x', y₁, y₂, s₁, s₂, hinj, hthrough _ (hsub hA) (by simp),
    hthrough _ (hsub hB) (by simp), ?_, hoff _ (hsub hC₁) ?_, hoff _ (hsub hC₂) ?_,
    hoff _ (hsub hC₃) ?_⟩
  · exact ne_of_mem_not_mem (y := g 0) (by simp) (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h02, h03, h06⟩)
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm h06, Ne.symm h26, Ne.symm h46⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm h06, Ne.symm h36, Ne.symm h56⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm h16, Ne.symm h46, Ne.symm h56⟩

theorem gadget_cases {K : Finset (Finset α)} (hK : F7Free K) {p q r s w : α} (hw : w ∉ verts K)
    (hnot : ¬ F7Free (insert {r, s, w} (insert {p, q, w} K))) :
    (∃ x x' s₁ s₂ : α, ((x = r ∧ x' = s) ∨ (x = s ∧ x' = r)) ∧
        ({x, p, s₁} : Finset α) ∈ K ∧ ({x, q, s₂} : Finset α) ∈ K ∧
        ({x', s₁, s₂} : Finset α) ∈ K ∧
        s₁ ≠ p ∧ s₁ ≠ q ∧ s₂ ≠ p ∧ s₂ ≠ q ∧ s₁ ≠ s₂ ∧ s₁ ≠ r ∧ s₁ ≠ s ∧ s₂ ≠ r ∧ s₂ ≠ s) ∨
    (∃ x x' s₁ s₂ : α, ((x = p ∧ x' = q) ∨ (x = q ∧ x' = p)) ∧
        ({x, r, s₁} : Finset α) ∈ K ∧ ({x, s, s₂} : Finset α) ∈ K ∧
        ({x', s₁, s₂} : Finset α) ∈ K ∧
        s₁ ≠ p ∧ s₁ ≠ q ∧ s₂ ≠ p ∧ s₂ ≠ q ∧ s₁ ≠ s₂ ∧ s₁ ≠ r ∧ s₁ ≠ s ∧ s₂ ≠ r ∧ s₂ ≠ s) := by
  obtain ⟨x, x', y₁, y₂, s₁, s₂, hinj, hA, hB, hAB, hC₁, hC₂, hC₃⟩ := gadget_copy hK hw hnot
  obtain ⟨⟨h01, h02, h03, h04, h05, h06⟩, ⟨h12, h13, h14, h15, h16⟩, ⟨h23, h24, h25, h26⟩,
    ⟨h34, h35, h36⟩, ⟨h45, h46⟩, h56⟩ := distinct_of_injective_seven hinj
  have swap : ({x', s₂, s₁} : Finset α) ∈ K := mem_of_perm hC₃ (by intro v; tauto)
  have h54 : s₂ ≠ s₁ := Ne.symm h45
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · exact absurd (hA.trans hB.symm) hAB
  · -- the edge through w and the centre is {r, s, w}: the centre is r or s
    left
    rcases pair_of_tri_eq hA h06 h16 h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases pair_of_tri_eq hB h26 h36 h23 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨_, _, s₁, s₂, Or.inl ⟨rfl, rfl⟩, hC₁, hC₂, hC₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first | assumption | exact Ne.symm (by assumption)
    · refine ⟨_, _, s₂, s₁, Or.inl ⟨rfl, rfl⟩, hC₂, hC₁, swap, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first | assumption | exact Ne.symm (by assumption)
    · refine ⟨_, _, s₁, s₂, Or.inr ⟨rfl, rfl⟩, hC₁, hC₂, hC₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first | assumption | exact Ne.symm (by assumption)
    · refine ⟨_, _, s₂, s₁, Or.inr ⟨rfl, rfl⟩, hC₂, hC₁, swap, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first | assumption | exact Ne.symm (by assumption)
  · -- the edge through w and the centre is {p, q, w}: the centre is p or q
    right
    rcases pair_of_tri_eq hA h06 h16 h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases pair_of_tri_eq hB h26 h36 h23 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨_, _, s₁, s₂, Or.inl ⟨rfl, rfl⟩, hC₁, hC₂, hC₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first | assumption | exact Ne.symm (by assumption)
    · refine ⟨_, _, s₂, s₁, Or.inl ⟨rfl, rfl⟩, hC₂, hC₁, swap, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first | assumption | exact Ne.symm (by assumption)
    · refine ⟨_, _, s₁, s₂, Or.inr ⟨rfl, rfl⟩, hC₁, hC₂, hC₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first | assumption | exact Ne.symm (by assumption)
    · refine ⟨_, _, s₂, s₁, Or.inr ⟨rfl, rfl⟩, hC₂, hC₁, swap, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first | assumption | exact Ne.symm (by assumption)
  · exact absurd (hA.trans hB.symm) hAB

theorem eq_of_closed {E F : Finset (Finset α)} (hFE : F ⊆ E) (hF : F.Nonempty)
    (hne : ∀ e ∈ E, e.Nonempty) (hc : ncomp E = 1)
    (hcl : ∀ e ∈ E, ¬ Disjoint e (verts F) → e ∈ F) : F = E := by
  apply Finset.Subset.antisymm hFE
  intro e he
  by_contra heF
  obtain ⟨v, hv⟩ := hne e he
  have hvF : v ∉ verts F := fun h => heF (hcl e he (Finset.not_disjoint_iff.mpr ⟨v, hv, h⟩))
  obtain ⟨f, hf⟩ := hF
  obtain ⟨t, ht⟩ := hne f (hFE hf)
  have htF : t ∈ verts F := mem_verts_of_mem hf ht
  have hreach :=
    reachable_of_ncomp_one hc (mem_verts_of_mem (hFE hf) ht) (mem_verts_of_mem he hv)
  obtain ⟨y, hy, hyF, -⟩ := exists_reach_of_sep (F := F) (S := {v})
    (fun g hg u hug huF _ => hcl g hg (Finset.not_disjoint_iff.mpr ⟨u, hug, huF⟩)) htF
    (Finset.mem_singleton_self v) hreach
  rw [Finset.mem_singleton] at hy
  exact hvF (hy ▸ hyF)

theorem two_le_phi_tri {x x' y₁ y₂ s₁ s₂ : α} (hxx' : x ≠ x') (hxy₁ : x ≠ y₁) (hxy₂ : x ≠ y₂)
    (hxs₁ : x ≠ s₁) (hxs₂ : x ≠ s₂) (hx'y₁ : x' ≠ y₁) (hx'y₂ : x' ≠ y₂) (hx's₁ : x' ≠ s₁)
    (hx's₂ : x' ≠ s₂) (hy₁y₂ : y₁ ≠ y₂) (hy₁s₁ : y₁ ≠ s₁) (hy₁s₂ : y₁ ≠ s₂) (hy₂s₁ : y₂ ≠ s₁)
    (hy₂s₂ : y₂ ≠ s₂) (hs₁s₂ : s₁ ≠ s₂) :
    2 ≤ phi ({{x, y₁, s₁}, {x, y₂, s₂}, {x', s₁, s₂}} : Finset (Finset α)) := by
  set K₀ : Finset (Finset α) := {{x, y₁, s₁}, {x, y₂, s₂}, {x', s₁, s₂}} with hK₀
  have hm1 : ({x, y₁, s₁} : Finset α) ∈ K₀ := by simp [hK₀]
  have hm2 : ({x, y₂, s₂} : Finset α) ∈ K₀ := by simp [hK₀]
  have hm3 : ({x', s₁, s₂} : Finset α) ∈ K₀ := by simp [hK₀]
  have hn : 6 ≤ (verts K₀).card := by
    have hsub : ({x, x', y₁, y₂, s₁, s₂} : Finset α) ⊆ verts K₀ := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
      · exact mem_verts_of_mem hm1 (by simp)
      · exact mem_verts_of_mem hm3 (by simp)
      · exact mem_verts_of_mem hm1 (by simp)
      · exact mem_verts_of_mem hm2 (by simp)
      · exact mem_verts_of_mem hm1 (by simp)
      · exact mem_verts_of_mem hm2 (by simp)
    have h6 : ({x, x', y₁, y₂, s₁, s₂} : Finset α).card = 6 := by
      rw [Finset.card_insert_of_notMem (by simp [hxx', hxy₁, hxy₂, hxs₁, hxs₂]),
        Finset.card_insert_of_notMem (by simp [hx'y₁, hx'y₂, hx's₁, hx's₂]),
        Finset.card_insert_of_notMem (by simp [hy₁y₂, hy₁s₁, hy₁s₂]),
        Finset.card_insert_of_notMem (by simp [hy₂s₁, hy₂s₂]), Finset.card_pair hs₁s₂]
    rw [← h6]
    exact Finset.card_le_card hsub
  have hm : K₀.card = 3 := by
    refine Finset.card_eq_three.mpr ⟨_, _, _, ?_, ?_, ?_, rfl⟩
    · exact ne_of_mem_not_mem (y := y₁) (by simp) (by simp [Ne.symm hxy₁, hy₁y₂, hy₁s₂])
    · exact ne_of_mem_not_mem (y := x) (by simp) (by simp [hxx', hxs₁, hxs₂])
    · exact ne_of_mem_not_mem (y := x) (by simp) (by simp [hxx', hxs₁, hxs₂])
  have hc : 1 ≤ ncomp K₀ := by
    refine one_le_ncomp ?_ ⟨_, hm1⟩
    intro e he
    simp only [hK₀, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> exact ⟨_, Finset.mem_insert_self _ _⟩
  have ht : tau K₀ ≤ 2 := by
    have h := tau_le_card (E := K₀) (T := {x, s₁}) (by
      intro e he
      simp only [hK₀, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact ⟨x, by simp⟩
      · exact ⟨x, by simp⟩
      · exact ⟨s₁, by simp⟩)
    exact h.trans Finset.card_le_two
  unfold phi
  rw [hm]
  push_cast
  omega

theorem case71a_a₃ [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H)
    {u a₁ b₁ a₂ b₂ a₃ b₃ z : α} {K : Finset (Finset α)} (h : TypeI H u a₁ b₁ a₂ b₂ a₃ b₃ z K)
    {s₁ s₂ : α}
    (hE₁ : ({a₃, b₁, s₁} : Finset α) ∈ K) (hE₂ : ({a₃, b₂, s₂} : Finset α) ∈ K) (h3 : s₂ ≠ b₁) :
    ∀ g ∈ K, a₃ ∈ g → g = {a₃, b₁, s₁} ∨ g = {a₃, b₂, s₂} := by
  have hL := hH.1.1
  obtain ⟨-, hKH⟩ := TypeI.sub h
  obtain ⟨huK, -, -, -, huE⟩ := TypeI.not_mem h
  obtain ⟨hs, -, -⟩ := h
  obtain ⟨⟨-, hub₁, -, hub₂, hua₃, -⟩, ⟨-, -, -, -, -⟩,
    ⟨-, hb₁b₂, hb₁a₃, -⟩, ⟨-, -, -⟩, ⟨-, -⟩, -⟩ :=
    hs.distinct hL
  have hs₁K : s₁ ∈ verts K := mem_verts_of_mem hE₁ (by simp)
  have hs₂K : s₂ ∈ verts K := mem_verts_of_mem hE₂ (by simp)
  have hs₁u : s₁ ≠ u := fun h' => huK (h' ▸ hs₁K)
  have hs₂u : s₂ ≠ u := fun h' => huK (h' ▸ hs₂K)
  have e₃ := hs.mem₃
  have E₁ := hKH hE₁
  have E₂ := hKH hE₂
  intro g hg ha₃g
  have n1 : ({u, a₃, b₃} : Finset α) ≠ {a₃, b₁, s₁} := ne_of_mem_not_mem (y := u) (by simp) (by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hua₃, hub₁, Ne.symm hs₁u⟩)
  have n2 : ({u, a₃, b₃} : Finset α) ≠ {a₃, b₂, s₂} := ne_of_mem_not_mem (y := u) (by simp) (by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hua₃, hub₂, Ne.symm hs₂u⟩)
  have n3 : ({a₃, b₁, s₁} : Finset α) ≠ {a₃, b₂, s₂} := ne_of_mem_not_mem (y := b₁) (by simp) (by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hb₁a₃, hb₁b₂, Ne.symm h3⟩)
  rcases eq_of_three_of_deg (lemma5 hH a₃) e₃ E₁ E₂ (by simp) (by simp) (by simp) n1 n2 n3
      (hKH hg) ha₃g with h' | h' | h'
  · exact (huE g hg (by rw [h']; simp)).elim
  · exact Or.inl h'
  · exact Or.inr h'

theorem case71a_b₃ [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H)
    {u a₁ b₁ a₂ b₂ a₃ b₃ z : α} {K : Finset (Finset α)} (h : TypeI H u a₁ b₁ a₂ b₂ a₃ b₃ z K)
    {s₁ s₂ : α}
    (hE₁ : ({a₃, b₁, s₁} : Finset α) ∈ K) (hE₂ : ({a₃, b₂, s₂} : Finset α) ∈ K)
    (hE₃ : ({b₃, s₁, s₂} : Finset α) ∈ K) (h7 : s₁ ≠ b₃) (h9 : s₂ ≠ b₃) :
    ∀ g ∈ K, b₃ ∈ g → g = {b₃, s₁, s₂} := by
  have hL := hH.1.1
  obtain ⟨-, hKH⟩ := TypeI.sub h
  obtain ⟨huK, -, -, -, huE⟩ := TypeI.not_mem h
  obtain ⟨hs, -, -⟩ := h
  obtain ⟨⟨-, -, -, -, -, hub₃⟩, ⟨-, -, -, -, ha₁b₃⟩,
    ⟨-, -, -, hb₁b₃⟩, ⟨-, -, -⟩, ⟨-, hb₂b₃⟩, ha₃b₃⟩ :=
    hs.distinct hL
  have hs₁K : s₁ ∈ verts K := mem_verts_of_mem hE₁ (by simp)
  have hs₂K : s₂ ∈ verts K := mem_verts_of_mem hE₂ (by simp)
  have hs₁u : s₁ ≠ u := fun h' => huK (h' ▸ hs₁K)
  have hs₂u : s₂ ≠ u := fun h' => huK (h' ▸ hs₂K)
  have e₁ := hs.mem₁
  have e₃ := hs.mem₃
  have E₁ := hKH hE₁
  have E₂ := hKH hE₂
  have E₃ := hKH hE₃
  intro g hg hb₃g
  -- paths in H - b₃: u - b₁ (e₁), b₁ - a₃, s₁ ({a₃, b₁, s₁}), a₃ - s₂ ({a₃, b₂, s₂})
  have n₁ : b₃ ∉ ({u, a₁, b₁} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm hub₃, Ne.symm ha₁b₃, Ne.symm hb₁b₃⟩
  have n₂ : b₃ ∉ ({a₃, b₁, s₁} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm ha₃b₃, Ne.symm hb₁b₃, Ne.symm h7⟩
  have n₃ : b₃ ∉ ({a₃, b₂, s₂} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm ha₃b₃, Ne.symm hb₂b₃, Ne.symm h9⟩
  have Rub₁ := reach_del e₁ n₁ (y := u) (y' := b₁) (by simp) (by simp)
  have Rb₁a₃ := reach_del E₁ n₂ (y := b₁) (y' := a₃) (by simp) (by simp)
  have Rb₁s₁ := reach_del E₁ n₂ (y := b₁) (y' := s₁) (by simp) (by simp)
  have Ra₃s₂ := reach_del E₂ n₃ (y := a₃) (y' := s₂) (by simp) (by simp)
  have hm₁ : ({b₃, u, a₃} : Finset α) ∈ H := mem_of_perm e₃ (by intro v; tauto)
  have hne : ({b₃, u, a₃} : Finset α) ≠ {b₃, s₁, s₂} := ne_of_mem_not_mem (y := u) (by simp) (by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hub₃, Ne.symm hs₁u, Ne.symm hs₂u⟩)
  rcases only_two_edges hH hm₁ E₃ hne (Rub₁.trans Rb₁a₃) (Rub₁.trans Rb₁s₁)
      ((Rub₁.trans Rb₁a₃).trans Ra₃s₂) (hKH hg) hb₃g with h' | h'
  · exact (huE g hg (by rw [h']; simp)).elim
  · exact h'

theorem case71a_s₁ [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H)
    {u a₁ b₁ a₂ b₂ a₃ b₃ z : α} {K : Finset (Finset α)} (h : TypeI H u a₁ b₁ a₂ b₂ a₃ b₃ z K)
    {s₁ s₂ : α}
    (hE₁ : ({a₃, b₁, s₁} : Finset α) ∈ K) (hE₂ : ({a₃, b₂, s₂} : Finset α) ∈ K)
    (hE₃ : ({b₃, s₁, s₂} : Finset α) ∈ K) (h1 : s₁ ≠ b₁) (h2 : s₁ ≠ b₂) (h5 : s₁ ≠ s₂)
    (h6 : s₁ ≠ a₃) (h7 : s₁ ≠ b₃) (h8 : s₂ ≠ a₃) :
    ∀ g ∈ K, s₁ ∈ g → g = {a₃, b₁, s₁} ∨ g = {b₃, s₁, s₂} := by
  have hL := hH.1.1
  obtain ⟨-, hKH⟩ := TypeI.sub h
  obtain ⟨huK, ha₁K, -, -, -⟩ := TypeI.not_mem h
  obtain ⟨hs, -, -⟩ := h
  obtain ⟨⟨-, -, -, -, -, -⟩, ⟨-, -, -, -, -⟩,
    ⟨-, -, -, -⟩, ⟨-, -, -⟩, ⟨-, -⟩, ha₃b₃⟩ :=
    hs.distinct hL
  have hs₁K : s₁ ∈ verts K := mem_verts_of_mem hE₁ (by simp)
  have hs₁u : s₁ ≠ u := fun h' => huK (h' ▸ hs₁K)
  have hs₁a₁ : s₁ ≠ a₁ := fun h' => ha₁K (h' ▸ hs₁K)
  have e₁ := hs.mem₁
  have e₃ := hs.mem₃
  have E₁ := hKH hE₁
  have E₂ := hKH hE₂
  have E₃ := hKH hE₃
  intro g hg hs₁g
  -- paths in H - s₁: a₃ - u, b₃ (e₃), u - b₁ (e₁), a₃ - s₂ ({a₃, b₂, s₂})
  have n₁ : s₁ ∉ ({u, a₃, b₃} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hs₁u, h6, h7⟩
  have n₂ : s₁ ∉ ({u, a₁, b₁} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hs₁u, hs₁a₁, h1⟩
  have n₃ : s₁ ∉ ({a₃, b₂, s₂} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h6, h2, h5⟩
  have Ra₃u := reach_del e₃ n₁ (y := a₃) (y' := u) (by simp) (by simp)
  have Ra₃b₃ := reach_del e₃ n₁ (y := a₃) (y' := b₃) (by simp) (by simp)
  have Rub₁ := reach_del e₁ n₂ (y := u) (y' := b₁) (by simp) (by simp)
  have Ra₃s₂ := reach_del E₂ n₃ (y := a₃) (y' := s₂) (by simp) (by simp)
  have hm₁ : ({s₁, a₃, b₁} : Finset α) ∈ H := mem_of_perm E₁ (by intro v; tauto)
  have hm₂ : ({s₁, b₃, s₂} : Finset α) ∈ H := mem_of_perm E₃ (by intro v; tauto)
  have hne : ({s₁, a₃, b₁} : Finset α) ≠ {s₁, b₃, s₂} := ne_of_mem_not_mem (y := a₃) (by simp) (by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm h6, ha₃b₃, Ne.symm h8⟩)
  rcases only_two_edges hH hm₁ hm₂ hne (Ra₃u.trans Rub₁) Ra₃b₃ Ra₃s₂ (hKH hg) hs₁g with h' | h'
  · left
    rw [h']
    exact tri_eq_of_perm (by intro v; tauto)
  · right
    rw [h']
    exact tri_eq_of_perm (by intro v; tauto)

theorem case71a_b₁ [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H)
    {u a₁ b₁ a₂ b₂ a₃ b₃ z : α} {K : Finset (Finset α)} (h : TypeI H u a₁ b₁ a₂ b₂ a₃ b₃ z K)
    {s₁ s₂ : α}
    (hE₁ : ({a₃, b₁, s₁} : Finset α) ∈ K) (hE₃ : ({b₃, s₁, s₂} : Finset α) ∈ K) (h1 : s₁ ≠ b₁) (h3 : s₂ ≠ b₁) :
    ∀ g ∈ K, b₁ ∈ g → g = {a₃, b₁, s₁} := by
  have hL := hH.1.1
  obtain ⟨-, hKH⟩ := TypeI.sub h
  obtain ⟨huK, -, -, -, huE⟩ := TypeI.not_mem h
  obtain ⟨-, -, -, hzb₁, -, -, -⟩ := TypeI.ne_z hL h
  obtain ⟨hs, hcs, -⟩ := h
  obtain ⟨⟨-, hub₁, -, -, hua₃, -⟩, ⟨ha₁b₁, -, -, -, -⟩,
    ⟨hb₁a₂, hb₁b₂, hb₁a₃, hb₁b₃⟩, ⟨-, -, -⟩, ⟨-, -⟩, -⟩ :=
    hs.distinct hL
  have hs₁K : s₁ ∈ verts K := mem_verts_of_mem hE₁ (by simp)
  have hs₁u : s₁ ≠ u := fun h' => huK (h' ▸ hs₁K)
  have e₁ := hs.mem₁
  have e₂ := hs.mem₂
  have e₃ := hs.mem₃
  have ef := hcs.mem
  have E₁ := hKH hE₁
  have E₃ := hKH hE₃
  intro g hg hb₁g
  -- paths in H - b₁: u - a₂ (e₂), a₂ - a₁ (cap), u - a₃, b₃ (e₃), b₃ - s₁ ({b₃, s₁, s₂})
  have n₁ : b₁ ∉ ({u, a₂, b₂} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm hub₁, hb₁a₂, hb₁b₂⟩
  have n₂ : b₁ ∉ ({a₁, a₂, z} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm ha₁b₁, hb₁a₂, Ne.symm hzb₁⟩
  have n₃ : b₁ ∉ ({u, a₃, b₃} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm hub₁, hb₁a₃, hb₁b₃⟩
  have n₄ : b₁ ∉ ({b₃, s₁, s₂} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hb₁b₃, Ne.symm h1, Ne.symm h3⟩
  have Rua₂ := reach_del e₂ n₁ (y := u) (y' := a₂) (by simp) (by simp)
  have Ra₂a₁ := reach_del ef n₂ (y := a₂) (y' := a₁) (by simp) (by simp)
  have Rua₃ := reach_del e₃ n₃ (y := u) (y' := a₃) (by simp) (by simp)
  have Rub₃ := reach_del e₃ n₃ (y := u) (y' := b₃) (by simp) (by simp)
  have Rb₃s₁ := reach_del E₃ n₄ (y := b₃) (y' := s₁) (by simp) (by simp)
  have hm₁ : ({b₁, u, a₁} : Finset α) ∈ H := mem_of_perm e₁ (by intro v; tauto)
  have hm₂ : ({b₁, a₃, s₁} : Finset α) ∈ H := mem_of_perm E₁ (by intro v; tauto)
  have hne : ({b₁, u, a₁} : Finset α) ≠ {b₁, a₃, s₁} := ne_of_mem_not_mem (y := u) (by simp) (by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hub₁, hua₃, Ne.symm hs₁u⟩)
  rcases only_two_edges hH hm₁ hm₂ hne (Rua₂.trans Ra₂a₁) Rua₃ (Rub₃.trans Rb₃s₁) (hKH hg) hb₁g
    with h' | h'
  · exact (huE g hg (by rw [h']; simp)).elim
  · rw [h']
    exact tri_eq_of_perm (by intro v; tauto)

theorem case71a [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H)
    {u a₁ b₁ a₂ b₂ a₃ b₃ z : α} {K : Finset (Finset α)} (h : TypeI H u a₁ b₁ a₂ b₂ a₃ b₃ z K)
    {s₁ s₂ : α}
    (hE₁ : ({a₃, b₁, s₁} : Finset α) ∈ K) (hE₂ : ({a₃, b₂, s₂} : Finset α) ∈ K)
    (hE₃ : ({b₃, s₁, s₂} : Finset α) ∈ K) (h1 : s₁ ≠ b₁) (h2 : s₁ ≠ b₂) (h3 : s₂ ≠ b₁)
    (h4 : s₂ ≠ b₂) (h5 : s₁ ≠ s₂) (h6 : s₁ ≠ a₃) (h7 : s₁ ≠ b₃) (h8 : s₂ ≠ a₃)
    (h9 : s₂ ≠ b₃) : False := by
  have Ca₃ := case71a_a₃ hH h hE₁ hE₂ h3
  have Cb₃ := case71a_b₃ hH h hE₁ hE₂ hE₃ h7 h9
  have Cs₁ := case71a_s₁ hH h hE₁ hE₂ hE₃ h1 h2 h5 h6 h7 h8
  have Cb₁ := case71a_b₁ hH h hE₁ hE₃ h1 h3
  -- the same facts for s₂ and b₂, by the symmetry (a₁, b₁, s₁) ↔ (a₂, b₂, s₂)
  have hE₃' : ({b₃, s₂, s₁} : Finset α) ∈ K := mem_of_perm hE₃ (fun _ => or_congr Iff.rfl or_comm)
  have Cs₂ := case71a_s₁ hH (TypeI.swap12 h) hE₂ hE₁ hE₃' h4 h3 (Ne.symm h5) h8 h9 h6
  have Cb₂ := case71a_b₁ hH (TypeI.swap12 h) hE₂ hE₃' h4 h2
  have hL := hH.1.1
  obtain ⟨hs, hcs, -⟩ := h
  obtain ⟨-, -, ⟨-, hb₁b₂, hb₁a₃, hb₁b₃⟩, -, ⟨hb₂a₃, hb₂b₃⟩, ha₃b₃⟩ := hs.distinct hL
  -- K is exactly the three edges
  have heq : ({{a₃, b₁, s₁}, {a₃, b₂, s₂}, {b₃, s₁, s₂}} : Finset (Finset α)) = K := by
    refine eq_of_closed (E := K)
      (F := ({{a₃, b₁, s₁}, {a₃, b₂, s₂}, {b₃, s₁, s₂}} : Finset (Finset α)))
      ?_ ⟨_, Finset.mem_insert_self _ _⟩ (InA.edges_nonempty hcs.inA) hcs.conn ?_
    · intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact hE₁
      · exact hE₂
      · exact hE₃
    · intro e he hmeet
      obtain ⟨y, hye, hyV⟩ := Finset.not_disjoint_iff.mp hmeet
      obtain ⟨f, hf, hyf⟩ := mem_verts_iff_exists.mp hyV
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      have hy : y = a₃ ∨ y = b₁ ∨ y = s₁ ∨ y = b₂ ∨ y = s₂ ∨ y = b₃ := by
        rcases hf with rfl | rfl | rfl <;>
          simp only [Finset.mem_insert, Finset.mem_singleton] at hyf <;>
          rcases hyf with hh | hh | hh <;> simp only [hh, true_or, or_true]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hy with h | h | h | h | h | h <;> rw [h] at hye
      · rcases Ca₃ e he hye with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
      · exact Or.inl (Cb₁ e he hye)
      · rcases Cs₁ e he hye with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inr h')
      · exact Or.inr (Or.inl (Cb₂ e he hye))
      · rcases Cs₂ e he hye with h' | h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr (h'.trans (tri_eq_of_perm (fun _ => or_congr Iff.rfl or_comm))))
      · exact Or.inr (Or.inr (Cb₃ e he hye))
  have h2' := two_le_phi_tri ha₃b₃ (Ne.symm hb₁a₃) (Ne.symm hb₂a₃) (Ne.symm h6) (Ne.symm h8)
    (Ne.symm hb₁b₃) (Ne.symm hb₂b₃) (Ne.symm h7) (Ne.symm h9) hb₁b₂ (Ne.symm h1) (Ne.symm h3)
    (Ne.symm h2) (Ne.symm h4) h5
  rw [heq] at h2'
  have := (hcs.isLight hH).2
  omega

theorem case71b [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H)
    {u a₁ b₁ a₂ b₂ a₃ b₃ z : α} {K : Finset (Finset α)} (h : TypeI H u a₁ b₁ a₂ b₂ a₃ b₃ z K)
    {s₁ s₂ : α}
    (hE₁ : ({b₁, a₃, s₁} : Finset α) ∈ K) (hE₂ : ({b₁, b₃, s₂} : Finset α) ∈ K)
    (hE₃ : ({b₂, s₁, s₂} : Finset α) ∈ K) (h1 : s₁ ≠ b₁) (h3 : s₂ ≠ b₁) (h7 : s₁ ≠ b₃) : False := by
  have hL := hH.1.1
  obtain ⟨-, hKH⟩ := TypeI.sub h
  obtain ⟨huK, -, -, -, -⟩ := TypeI.not_mem h
  obtain ⟨-, -, -, hzb₁, -, -, -⟩ := TypeI.ne_z hL h
  obtain ⟨hs, hcs, -⟩ := h
  obtain ⟨⟨-, hub₁, -, -, hua₃, hub₃⟩, ⟨ha₁b₁, -, -, -, ha₁b₃⟩,
    ⟨hb₁a₂, hb₁b₂, hb₁a₃, hb₁b₃⟩, ⟨-, -, -⟩, ⟨-, -⟩, ha₃b₃⟩ :=
    hs.distinct hL
  have hs₁K : s₁ ∈ verts K := mem_verts_of_mem hE₁ (by simp)
  have hs₁u : s₁ ≠ u := fun h' => huK (h' ▸ hs₁K)
  have e₁ := hs.mem₁
  have e₂ := hs.mem₂
  have e₃ := hs.mem₃
  have ef := hcs.mem
  have E₁ := hKH hE₁
  have E₂ := hKH hE₂
  have E₃ := hKH hE₃
  -- paths in H - b₁: u - a₂ (e₂), a₂ - a₁ (cap), u - a₃ (e₃), u - b₂ (e₂), b₂ - s₁ ({b₂, s₁, s₂});
  -- so b₁ has only the edges e₁ and {b₁, a₃, s₁}, but {b₁, b₃, s₂} is a third one
  have n₁ : b₁ ∉ ({u, a₂, b₂} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm hub₁, hb₁a₂, hb₁b₂⟩
  have n₂ : b₁ ∉ ({a₁, a₂, z} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm ha₁b₁, hb₁a₂, Ne.symm hzb₁⟩
  have n₃ : b₁ ∉ ({u, a₃, b₃} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm hub₁, hb₁a₃, hb₁b₃⟩
  have n₄ : b₁ ∉ ({b₂, s₁, s₂} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hb₁b₂, Ne.symm h1, Ne.symm h3⟩
  have Rua₂ := reach_del e₂ n₁ (y := u) (y' := a₂) (by simp) (by simp)
  have Ra₂a₁ := reach_del ef n₂ (y := a₂) (y' := a₁) (by simp) (by simp)
  have Rua₃ := reach_del e₃ n₃ (y := u) (y' := a₃) (by simp) (by simp)
  have Rub₂ := reach_del e₂ n₁ (y := u) (y' := b₂) (by simp) (by simp)
  have Rb₂s₁ := reach_del E₃ n₄ (y := b₂) (y' := s₁) (by simp) (by simp)
  have hm₁ : ({b₁, u, a₁} : Finset α) ∈ H := mem_of_perm e₁ (by intro v; tauto)
  have hne : ({b₁, u, a₁} : Finset α) ≠ {b₁, a₃, s₁} := ne_of_mem_not_mem (y := u) (by simp) (by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hub₁, hua₃, Ne.symm hs₁u⟩)
  have hb₃ : b₃ ∈ ({b₁, b₃, s₂} : Finset α) := by simp
  rcases only_two_edges hH hm₁ E₁ hne (Rua₂.trans Ra₂a₁) Rua₃ (Rub₂.trans Rb₂s₁) E₂ (by simp)
    with h' | h'
  · rw [h'] at hb₃
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb₃
    rcases hb₃ with h'' | h'' | h''
    · exact hb₁b₃ h''.symm
    · exact hub₃ h''.symm
    · exact ha₁b₃ h''.symm
  · rw [h'] at hb₃
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb₃
    rcases hb₃ with h'' | h'' | h''
    · exact hb₁b₃ h''.symm
    · exact ha₃b₃ h''.symm
    · exact h7 h''.symm

theorem case71 [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H)
    {u a₁ b₁ a₂ b₂ a₃ b₃ z : α} {K : Finset (Finset α)} (h : TypeI H u a₁ b₁ a₂ b₂ a₃ b₃ z K)
    (hnadj : ∀ g ∈ K, ¬ (b₁ ∈ g ∧ b₂ ∈ g)) : False := by
  have hL := hH.1.1
  have h' := h
  obtain ⟨hKc, -⟩ := TypeI.sub h
  obtain ⟨hs, hcs, -, hb₁K, hb₂K, ha₃K, hb₃K, i₁, i₂, i₃, i₄⟩ := h
  obtain ⟨-, -, ⟨-, hb₁b₂, hb₁a₃, hb₁b₃⟩, -, ⟨hb₂a₃, hb₂b₃⟩, ha₃b₃⟩ := hs.distinct hL
  have hphi : phi K ≤ 1 := (hcs.isLight hH).2
  obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset (verts K)
  -- the gadget K + {b₁, b₂, w} + {a₃, b₃, w} is not F₇-free
  have hnot := join_not_F7Free hH hcs.inA hcs.conn (by have := hcs.card_eq; omega) hphi hw
    hb₁K hb₂K ha₃K hb₃K hb₁b₂ ha₃b₃ hb₁a₃ hb₁b₃ hb₂a₃ hb₂b₃ hnadj
    (not_adj_in_comp hL hKc hs.mem₃) i₁ i₂ i₃ i₄
  rcases gadget_cases hcs.inA.2 hw hnot with
    ⟨x, x', s₁, s₂, hxx, hA, hB, hC, n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉⟩ |
    ⟨x, x', s₁, s₂, hxx, hA, hB, hC, n₁, n₂, n₃, n₄, -, -, n₇, -, -⟩
  · -- the centre of the copy is a₃ or b₃
    rcases hxx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact case71a hH h' hA hB hC n₁ n₂ n₃ n₄ n₅ n₆ n₇ n₈ n₉
    · exact case71a hH (TypeI.swap3 h') hA hB hC n₁ n₂ n₃ n₄ n₅ n₇ n₆ n₉ n₈
  · -- the centre of the copy is b₁ or b₂
    rcases hxx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact case71b hH h' hA hB hC n₁ n₃ n₇
    · exact case71b hH (TypeI.swap12 h') hA hB hC n₂ n₄ n₇

theorem del_gadget_tau {K : Finset (Finset α)} (hne : ∀ e ∈ K, e.Nonempty) {v p q w : α}
    (hw : w ∉ verts K) (hvp : Incomp K v p) (hvq : Incomp K v q) :
    tau K ≤ tau (insert {p, q, w} (del K {v})) := by
  have hnD : ∀ e ∈ del K {v}, e.Nonempty := fun e he => hne e (Finset.mem_filter.mp he).1
  have hn := all_edges_nonempty_insert (f := ({p, q, w} : Finset α)) ⟨w, by simp⟩ hnD
  obtain ⟨T, hT⟩ := tauSet_nonempty_of_edges_nonempty hn
  by_contra hlt
  have hcard : T.card = tau (insert {p, q, w} (del K {v})) := hT.2
  have hwe : ∀ e ∈ K, w ∉ e := fun e he h => hw (mem_verts_of_mem he h)
  -- adding v to a set that meets every edge of K - v gives a transversal of K
  have htrans : ∀ S : Finset α, (∀ e ∈ del K {v}, (e ∩ S).Nonempty) →
      IsTransversal K (insert v S) := by
    intro S hS e he
    by_cases hve : v ∈ e
    · exact ⟨v, Finset.mem_inter.mpr ⟨hve, Finset.mem_insert_self v S⟩⟩
    · obtain ⟨y, hy⟩ := hS e (mem_del_of_not_mem he hve)
      exact ⟨y, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy).1,
        Finset.mem_insert_of_mem (Finset.mem_inter.mp hy).2⟩⟩
  by_cases hwT : w ∈ T
  · have h1 : IsTransversal K (insert v (T.erase w)) := htrans _ (by
      intro e he
      obtain ⟨y, hy⟩ := hT.1 e (Finset.mem_insert_of_mem he)
      obtain ⟨hye, hyT⟩ := Finset.mem_inter.mp hy
      have hyw : y ≠ w := fun h => hwe e (Finset.mem_filter.mp he).1 (h ▸ hye)
      exact ⟨y, Finset.mem_inter.mpr ⟨hye, Finset.mem_erase.mpr ⟨hyw, hyT⟩⟩⟩)
    have h2 := tau_le_card h1
    have h3 := Finset.card_insert_le v (T.erase w)
    have h4 := Finset.card_erase_add_one hwT
    omega
  · have hpq : p ∈ T ∨ q ∈ T := by
      obtain ⟨y, hy⟩ := hT.1 {p, q, w} (Finset.mem_insert_self _ _)
      obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy1
      rcases hy1 with rfl | rfl | rfl
      · exact Or.inl hy2
      · exact Or.inr hy2
      · exact absurd hy2 hwT
    have h1 : IsTransversal K (insert v T) :=
      htrans T (fun e he => hT.1 e (Finset.mem_insert_of_mem he))
    have h2 := tau_le_card h1
    have h3 := Finset.card_insert_le v T
    have hτ : IsTauSet K (insert v T) := ⟨h1, by omega⟩
    rcases hpq with hp | hq
    · exact hvp _ hτ ⟨Finset.mem_insert_self v T, Finset.mem_insert_of_mem hp⟩
    · exact hvq _ hτ ⟨Finset.mem_insert_self v T, Finset.mem_insert_of_mem hq⟩

theorem del_gadget_verts {K : Finset (Finset α)} {v t p q w : α} (hvK : v ∈ verts K)
    (htK : t ∈ verts K) (hvt : v ≠ t) (ht : ∀ e ∈ K, t ∈ e → v ∈ e) (hp : p ∈ verts K)
    (hq : q ∈ verts K) (hpv : p ≠ v) (hqv : q ≠ v) (hpt : p ≠ t) (hqt : q ≠ t) :
    (verts (insert {p, q, w} (del K {v}))).card + 1 ≤ (verts K).card := by
  have hsub : verts (insert {p, q, w} (del K {v})) ⊆ insert w (((verts K).erase v).erase t) := by
    rw [verts_insert]
    intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hpt, Finset.mem_erase.mpr ⟨hpv, hp⟩⟩)
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hqt, Finset.mem_erase.mpr ⟨hqv, hq⟩⟩)
      · exact Finset.mem_insert_self _ _
    · obtain ⟨e, he, hye⟩ := mem_verts_iff_exists.mp hy
      obtain ⟨heK, hev⟩ := Finset.mem_filter.mp he
      have hve : v ∉ e := Finset.disjoint_singleton_right.mp hev
      refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_,
        mem_verts_of_mem heK hye⟩⟩)
      · rintro rfl
        exact hve (ht e heK hye)
      · rintro rfl
        exact hve hye
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_insert_le w (((verts K).erase v).erase t)
  have h3 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨Ne.symm hvt, htK⟩)
  have h4 := Finset.card_erase_add_one hvK
  omega

theorem del_gadget_ncomp {K : Finset (Finset α)} (hK : IsL3 K) (hKc : ncomp K = 1)
    {v t p q w : α} (hvK : v ∈ verts K) (htv : t ∈ nbrs K v) (ht : ∀ e ∈ K, t ∈ e → v ∈ e)
    (hp : p ∈ verts K) (hpv : p ≠ v) (hqv : q ≠ v) (hwv : w ≠ v) (htp : t ≠ p) (htq : t ≠ q)
    (htw : t ≠ w) : ncomp (insert {p, q, w} (del K {v})) + 1 ≤ 2 * deg K v := by
  have hvN : v ∉ ({p, q, w} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm hpv, Ne.symm hqv, Ne.symm hwv⟩
  -- work in the connected hypergraph K + {p, q, w} and delete v there
  have hK2 : ncomp (insert {p, q, w} K) = 1 :=
    ncomp_insert_of_meets hKc ⟨p, Finset.mem_inter.mpr ⟨by simp, hp⟩⟩
  have hdel : del (insert {p, q, w} K) {v} = insert {p, q, w} (del K {v}) := by
    ext e
    simp only [del, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | he, hd⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨he, hd⟩
    · rintro (rfl | ⟨he, hd⟩)
      · exact ⟨Or.inl rfl, Finset.disjoint_singleton_right.mpr hvN⟩
      · exact ⟨Or.inr he, hd⟩
  have hnb : nbrs (insert {p, q, w} K) v = nbrs K v := by
    ext y
    simp only [mem_nbrs, Finset.mem_insert]
    constructor
    · rintro ⟨hyv, e, he | he, hve, hye⟩
      · subst he
        exact absurd hve hvN
      · exact ⟨hyv, e, he, hve, hye⟩
    · rintro ⟨hyv, e, he, hve, hye⟩
      exact ⟨hyv, e, Or.inr he, hve, hye⟩
  have hvK2 : v ∈ verts (insert {p, q, w} K) := by
    rw [verts_insert]
    exact Finset.mem_union_right _ hvK
  have h1 := ncomp_del_le hK2 hvK2
  rw [hdel, hnb] at h1
  -- t is lost: all its edges in K contain v, and t is not on the new edge
  have htD : t ∉ verts (insert {p, q, w} (del K {v})) := by
    rw [verts_insert]
    intro h
    rcases Finset.mem_union.mp h with h | h
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h
      · exact htp h
      · exact htq h
      · exact htw h
    · obtain ⟨e, he, hte⟩ := mem_verts_iff_exists.mp h
      obtain ⟨heK, hev⟩ := Finset.mem_filter.mp he
      exact Finset.disjoint_left.mp hev (ht e heK hte) (Finset.mem_singleton_self v)
  have h2 : nbrs K v ∩ verts (insert {p, q, w} (del K {v})) ⊆ (nbrs K v).erase t := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
    exact Finset.mem_erase.mpr ⟨fun h => htD (h ▸ hy2), hy1⟩
  have h3 := Finset.card_le_card h2
  have h4 := Finset.card_erase_add_one htv
  have h5 := card_nbrs_le hK v
  omega

theorem del_gadget [Infinite α] {H K : Finset (Finset α)} (hH : MinCounter H) (hK : InA K)
    (hKc : ncomp K = 1) (hm : K.card < H.card) (hphi : phi K ≤ 1) {v t p q : α}
    (hvK : v ∈ verts K) (htv : t ∈ nbrs K v) (ht : ∀ e ∈ K, t ∈ e → v ∈ e)
    (hp : p ∈ verts K) (hq : q ∈ verts K) (hpq : p ≠ q) (hpv : p ≠ v) (hqv : q ≠ v)
    (hpt : p ≠ t) (hqt : q ≠ t) (hnadj : ∀ e ∈ K, ¬ (p ∈ e ∧ q ∈ e))
    (hvp : Incomp K v p) (hvq : Incomp K v q) : False := by
  obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset (verts K)
  have hwp : w ≠ p := fun h => hw (h ▸ hp)
  have hwq : w ≠ q := fun h => hw (h ▸ hq)
  have hwv : w ≠ v := fun h => hw (h ▸ hvK)
  obtain ⟨htv', e₀, he₀, -, hte₀⟩ := mem_nbrs.mp htv
  have htK : t ∈ verts K := mem_verts_of_mem he₀ hte₀
  have htw : t ≠ w := fun h => hw (h ▸ htK)
  have hD : InA (del K {v}) := InA.mono hK (Finset.filter_subset _ _)
  have hwD : w ∉ verts (del K {v}) := fun h => hw (verts_mono (Finset.filter_subset _ _) h)
  have hcard3 : ({p, q, w} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hpq, Ne.symm hwp]), Finset.card_pair (Ne.symm hwq)]
  -- K₁ = (K - v) + {p, q, w} is in the class
  have hL1 : IsL3 (insert {p, q, w} (del K {v})) := by
    apply IsL3_insert hD.1 hcard3
    intro e he
    have heK : e ∈ K := (Finset.mem_filter.mp he).1
    have hwe : w ∉ e := fun h => hw (mem_verts_of_mem heK h)
    rw [Finset.card_le_one]
    intro a ha b hb
    obtain ⟨hae, ha⟩ := Finset.mem_inter.mp ha
    obtain ⟨hbe, hb⟩ := Finset.mem_inter.mp hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals first
      | rfl
      | exact absurd hae hwe
      | exact absurd hbe hwe
      | exact ((hnadj e heK) ⟨hae, hbe⟩).elim
      | exact ((hnadj e heK) ⟨hbe, hae⟩).elim
  have hF1 : F7Free (insert {p, q, w} (del K {v})) :=
    F7Free_insert_of_fresh hD.2 (by simp) hwD
  have hdeg : 1 ≤ deg K v := one_le_deg hvK
  have hcard : (insert {p, q, w} (del K {v})).card + deg K v ≤ K.card + 1 := by
    have h1 := card_eq_card_del_add_deg K v
    have h2 := Finset.card_insert_le ({p, q, w} : Finset α) (del K {v})
    omega
  -- one vertex fewer, deg v - 1 edges fewer, at most 2 deg v - 1 components, τ not smaller
  have hn := del_gadget_verts (w := w) hvK htK (Ne.symm htv') ht hp hq hpv hqv hpt hqt
  have hc := del_gadget_ncomp hK.1 hKc hvK htv ht hp hpv hqv hwv (Ne.symm hpt) (Ne.symm hqt) htw
  have htau := del_gadget_tau (InA.edges_nonempty hK) hw hvp hvq
  have h0 := hH.2.2 _ ⟨hL1, hF1⟩ (by omega)
  unfold phi at h0 hphi
  rw [hKc] at hphi
  push_cast at h0 hphi
  omega

theorem reach_r_of_deg3 [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H)
    {u a₁ b₁ a₂ b₂ a₃ b₃ z : α} {K : Finset (Finset α)} (h : TypeI H u a₁ b₁ a₂ b₂ a₃ b₃ z K)
    {r : α} (hg : ({b₁, b₂, r} : Finset α) ∈ K) (hb₁3 : deg H b₁ = 3) :
    (adjGraph (del H {b₂})).Reachable b₁ r := by
  have hL := hH.1.1
  obtain ⟨-, hKH⟩ := TypeI.sub h
  obtain ⟨huK, -, -, -, -⟩ := TypeI.not_mem h
  obtain ⟨-, -, -, hzb₁, -, -, -⟩ := TypeI.ne_z hL h
  obtain ⟨hs, hcs, -⟩ := h
  obtain ⟨⟨hua₁, hub₁, -, hub₂, -, -⟩, ⟨ha₁b₁, ha₁a₂, ha₁b₂, -, -⟩,
    ⟨hb₁a₂, hb₁b₂, hb₁a₃, hb₁b₃⟩, -, -, -⟩ := hs.distinct hL
  have hgH : ({b₁, b₂, r} : Finset α) ∈ H := hKH hg
  obtain ⟨-, hb₁r, -⟩ := triple_ne hL hgH
  have hrK : r ∈ verts K := mem_verts_of_mem hg (by simp)
  have hur : u ≠ r := fun h' => huK (h' ▸ hrK)
  -- the cap Γ of b₁ and the other component K₁ of H - b₁
  obtain ⟨Γ, K₁, hcs₁⟩ := exists_capSplit hH hb₁3
  obtain ⟨hdisj, hb₁Γ, hK₁c, hΓc⟩ := hcs₁.disj
  have hdel := hcs₁.del_eq hH
  have he₂D : ({u, a₂, b₂} : Finset α) ∈ del H {b₁} := mem_del_of_not_mem hs.mem₂ (by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm hub₁, hb₁a₂, hb₁b₂⟩)
  have he₃D : ({u, a₃, b₃} : Finset α) ∈ del H {b₁} := mem_del_of_not_mem hs.mem₃ (by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm hub₁, hb₁a₃, hb₁b₃⟩)
  have hfD : ({a₁, a₂, z} : Finset α) ∈ del H {b₁} := mem_del_of_not_mem hcs.mem (by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm ha₁b₁, hb₁a₂, Ne.symm hzb₁⟩)
  -- e₂, e₃ meet, so they lie in K₁; the cap edge {a₁, a₂, z} meets e₂, so it lies in K₁ too
  have he₂K₁ : ({u, a₂, b₂} : Finset α) ∈ K₁ :=
    hcs₁.mem_of_meet hH he₂D he₃D hs.ne₂₃ (Finset.not_disjoint_iff.mpr ⟨u, by simp, by simp⟩)
  have hfK₁ : ({a₁, a₂, z} : Finset α) ∈ K₁ :=
    hcs₁.mem_of_meet hH hfD he₂D (ne_of_mem_not_mem (y := a₁) (by simp) (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm hua₁, ha₁a₂, ha₁b₂⟩)) (Finset.not_disjoint_iff.mpr ⟨a₂, by simp, by simp⟩)
  have huV : u ∈ verts K₁ := mem_verts_of_mem he₂K₁ (by simp)
  have hb₂V : b₂ ∈ verts K₁ := mem_verts_of_mem he₂K₁ (by simp)
  have ha₁V : a₁ ∈ verts K₁ := mem_verts_of_mem hfK₁ (by simp)
  -- r is not in K₁: otherwise the edges e₁ and {b₁, b₂, r} of b₁ would lie in one component
  have hrV : r ∉ verts K₁ := by
    intro hrV
    refine one_comp_false hH hb₁3 hs.mem₁ hgH (by simp) (by simp) ?_ hK₁c ?_
    · exact ne_of_mem_not_mem (y := u) (by simp) (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hub₁, hub₂, hur⟩)
    · intro y hy hyb
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with (rfl | rfl | rfl) | (rfl | rfl | rfl)
      · exact huV
      · exact ha₁V
      · exact absurd rfl hyb
      · exact absurd rfl hyb
      · exact hb₂V
      · exact hrV
  -- so r lies on the cap
  have hrΓ : r ∈ Γ := by
    have hrD : r ∈ verts (del H {b₁}) :=
      mem_verts_del_of_deg3 hH hb₁3 (mem_verts_of_mem hgH (by simp)) (Ne.symm hb₁r)
    rw [hdel, verts_union, verts_singleton] at hrD
    rcases Finset.mem_union.mp hrD with h' | h'
    · exact h'
    · exact absurd h' hrV
  -- the third edge {b₁, c, d} of b₁ meets the cap (each component meets two edges at b₁)
  obtain ⟨c, d, hcd, hne₁, hne₂⟩ := exists_third_edge hL hb₁3 hs.mem₁ hgH (by simp) (by simp)
  have hmeet : ¬ Disjoint ({b₁, c, d} : Finset α) Γ := by
    intro hd
    have hlight := (lemma5_three hH hb₁3).2.1 _ hΓc
    refine lemma3_one hH hΓc hlight hgH (by simp) ?_ ?_
    · rw [verts_singleton]
      exact Finset.not_disjoint_iff.mpr ⟨r, by simp, hrΓ⟩
    · intro e he hb₁e hme
      rw [verts_singleton] at hme
      rcases eq_of_three_of_deg (le_of_eq hb₁3) hs.mem₁ hgH hcd (by simp) (by simp) (by simp)
          (ne_of_mem_not_mem (y := u) (by simp) (by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hub₁, hub₂, hur⟩)) (Ne.symm hne₁) (Ne.symm hne₂) he hb₁e with rfl | rfl | rfl
      · exfalso
        obtain ⟨y, hy, hyΓ⟩ := Finset.not_disjoint_iff.mp hme
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact Finset.disjoint_left.mp hdisj hyΓ huV
        · exact Finset.disjoint_left.mp hdisj hyΓ ha₁V
        · exact hb₁Γ hyΓ
      · rfl
      · exact absurd hd hme
  obtain ⟨x, hxc, hxΓ⟩ := Finset.not_disjoint_iff.mp hmeet
  -- the path b₁ - x - r avoids b₂
  have hb₂cd : b₂ ∉ ({b₁, c, d} : Finset α) := by
    intro hb₂
    exact hne₂ (eq_of_two_common hL hcd hgH hb₁b₂ (by simp) hb₂ (by simp) (by simp))
  have hb₂Γ : b₂ ∉ Γ := fun h' => Finset.disjoint_left.mp hdisj h' hb₂V
  exact (reach_del hcd hb₂cd (by simp) hxc).trans (reach_del hcs₁.mem hb₂Γ hxΓ hrΓ)

theorem case72 [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H)
    {u a₁ b₁ a₂ b₂ a₃ b₃ z : α} {K : Finset (Finset α)} (h : TypeI H u a₁ b₁ a₂ b₂ a₃ b₃ z K)
    {g : Finset α} (hgK : g ∈ K) (hb₁g : b₁ ∈ g) (hb₂g : b₂ ∈ g) : False := by
  have hL := hH.1.1
  have h' := h
  obtain ⟨hKc, hKH⟩ := TypeI.sub h
  obtain ⟨huK, -, -, -, huE⟩ := TypeI.not_mem h
  obtain ⟨-, -, -, -, hzb₂, -, -⟩ := TypeI.ne_z hL h
  obtain ⟨hs, hcs, -, hb₁K, hb₂K, ha₃K, hb₃K, i₁, i₂, i₃, i₄⟩ := h
  obtain ⟨⟨-, hub₁, -, hub₂, -, -⟩, ⟨-, -, ha₁b₂, -, -⟩, ⟨-, hb₁b₂, hb₁a₃, hb₁b₃⟩,
    ⟨ha₂b₂, -, -⟩, ⟨hb₂a₃, hb₂b₃⟩, ha₃b₃⟩ := hs.distinct hL
  obtain ⟨r, -, -, rfl⟩ := exists_third hL (hKH hgK) hb₁g hb₂g hb₁b₂
  have hgH := hKH hgK
  have hrK : r ∈ verts K := mem_verts_of_mem hgK (by simp)
  have hur : u ≠ r := fun h'' => huK (h'' ▸ hrK)
  have hphi : phi K ≤ 1 := (hcs.isLight hH).2
  have hm : K.card < H.card := by have := hcs.card_eq; omega
  have hnadj := not_adj_in_comp hL hKc hs.mem₃
  have hne₁ : ({u, a₁, b₁} : Finset α) ≠ {b₁, b₂, r} := ne_of_mem_not_mem (y := u) (by simp) (by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hub₁, hub₂, hur⟩)
  have hne₂ : ({u, a₂, b₂} : Finset α) ≠ {b₁, b₂, r} := ne_of_mem_not_mem (y := u) (by simp) (by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hub₁, hub₂, hur⟩)
  -- deg b₂ = 2: its only edge in K is g, which contains b₁; delete b₁ (Lemma: del_gadget)
  by_cases d₂ : deg H b₂ ≤ 2
  · refine del_gadget hH hcs.inA hcs.conn hm hphi (v := b₁) (t := b₂) (p := a₃) (q := b₃) hb₁K
      (mem_nbrs.mpr ⟨Ne.symm hb₁b₂, _, hgK, by simp, by simp⟩) ?_ ha₃K hb₃K ha₃b₃
      (Ne.symm hb₁a₃) (Ne.symm hb₁b₃) (Ne.symm hb₂a₃) (Ne.symm hb₂b₃) hnadj i₁ i₂
    intro e he hb₂e
    rcases eq_of_two_of_deg d₂ hs.mem₂ hgH (by simp) (by simp) hne₂ (hKH he) hb₂e with h'' | h''
    · exact (huE e he (by rw [h'']; simp)).elim
    · rw [h'']
      simp
  -- deg b₁ = 2: the same with b₁ and b₂ exchanged
  by_cases d₁ : deg H b₁ ≤ 2
  · refine del_gadget hH hcs.inA hcs.conn hm hphi (v := b₂) (t := b₁) (p := a₃) (q := b₃) hb₂K
      (mem_nbrs.mpr ⟨hb₁b₂, _, hgK, by simp, by simp⟩) ?_ ha₃K hb₃K ha₃b₃
      (Ne.symm hb₂a₃) (Ne.symm hb₂b₃) (Ne.symm hb₁a₃) (Ne.symm hb₁b₃) hnadj i₃ i₄
    intro e he hb₁e
    rcases eq_of_two_of_deg d₁ hs.mem₁ hgH (by simp) (by simp) hne₁ (hKH he) hb₁e with h'' | h''
    · exact (huE e he (by rw [h'']; simp)).elim
    · rw [h'']
      simp
  -- both have degree 3: r is reachable from b₁ in H - b₂, so b₂ has only e₂ and g
  have h13 : deg H b₁ = 3 := by have := lemma5 hH b₁; omega
  have hreach := reach_r_of_deg3 hH h' hgK h13
  have n₁ : b₂ ∉ ({u, a₁, b₁} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm hub₂, Ne.symm ha₁b₂, Ne.symm hb₁b₂⟩
  have n₂ : b₂ ∉ ({a₁, a₂, z} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm ha₁b₂, Ne.symm ha₂b₂, Ne.symm hzb₂⟩
  have Rua₁ := reach_del hs.mem₁ n₁ (y := u) (y' := a₁) (by simp) (by simp)
  have Rub₁ := reach_del hs.mem₁ n₁ (y := u) (y' := b₁) (by simp) (by simp)
  have Ra₁a₂ := reach_del hcs.mem n₂ (y := a₁) (y' := a₂) (by simp) (by simp)
  have hle := deg_le_two_of_reach hH (v := b₂) (p₁ := u) (q₁ := a₂) (p₂ := b₁) (q₂ := r)
    (mem_of_perm hs.mem₂ (by intro v; tauto)) (mem_of_perm hgH (by intro v; tauto))
    (ne_of_mem_not_mem (y := u) (by simp) (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hub₂, hub₁, hur⟩))
    (Rua₁.trans Ra₁a₂) Rub₁ (Rub₁.trans hreach)
  exact d₂ hle

theorem lemma7 [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H)
    {u a₁ b₁ a₂ b₂ a₃ b₃ z : α} {K : Finset (Finset α)}
    (h : TypeI H u a₁ b₁ a₂ b₂ a₃ b₃ z K) : False := by
  by_cases hadj : ∃ g ∈ K, b₁ ∈ g ∧ b₂ ∈ g
  · obtain ⟨g, hg, h1, h2⟩ := hadj
    exact case72 hH h hg h1 h2
  · exact case71 hH h (fun g hg hb => hadj ⟨g, hg, hb.1, hb.2⟩)

-- Lemma 8 (round M14): no vertex of Type II

/-- Case 8.B of Lemma 8 after reading off a copy of `F₇`: the edges of `b₁` and `b₂` in `K` are
`{b₁, x, x'}` and `{b₂, y₁, y₂}` (disjoint), and `K` has `{x, y₁, s₁}`, `{x, y₂, s₂}`,
`{x', s₁, s₂}`; `s₁, s₂, b₃` lie on neither of the first two edges. -/
structure IdentCfg (H K : Finset (Finset α)) (u a₁ b₁ a₂ b₂ a₃ b₃ x x' y₁ y₂ s₁ s₂ : α) : Prop where
  ty : TypeII H u a₁ b₁ a₂ b₂ a₃ b₃ K
  g₁ : ({b₁, x, x'} : Finset α) ∈ K
  g₂ : ({b₂, y₁, y₂} : Finset α) ∈ K
  e₁ : ({x, y₁, s₁} : Finset α) ∈ K
  e₂ : ({x, y₂, s₂} : Finset α) ∈ K
  e₃ : ({x', s₁, s₂} : Finset α) ∈ K
  disj : Disjoint ({b₁, x, x'} : Finset α) {b₂, y₁, y₂}
  s₁g₁ : s₁ ∉ ({b₁, x, x'} : Finset α)
  s₁g₂ : s₁ ∉ ({b₂, y₁, y₂} : Finset α)
  s₂g₁ : s₂ ∉ ({b₁, x, x'} : Finset α)
  s₂g₂ : s₂ ∉ ({b₂, y₁, y₂} : Finset α)
  s₁₂ : s₁ ≠ s₂
  b₃g₁ : b₃ ∉ ({b₁, x, x'} : Finset α)
  b₃g₂ : b₃ ∉ ({b₂, y₁, y₂} : Finset α)

/-- The triangle of Lemma 8: the edges of `b₁, b₂, b₃` in `K` are `{b₁, t₂, t₃}`, `{b₂, t₃, t₁}`,
`{b₃, t₁, t₂}`, and no `tₖ` lies on all three. -/
structure TriCfg (H K : Finset (Finset α)) (u a₁ b₁ a₂ b₂ a₃ b₃ t₁ t₂ t₃ : α) : Prop where
  ty : TypeII H u a₁ b₁ a₂ b₂ a₃ b₃ K
  g₁ : ({b₁, t₂, t₃} : Finset α) ∈ K
  g₂ : ({b₂, t₃, t₁} : Finset α) ∈ K
  g₃ : ({b₃, t₁, t₂} : Finset α) ∈ K
  n₁ : t₁ ∉ ({b₁, t₂, t₃} : Finset α)
  n₂ : t₂ ∉ ({b₂, t₃, t₁} : Finset α)
  n₃ : t₃ ∉ ({b₃, t₁, t₂} : Finset α)

theorem m14aux28_mem₁ (a b c : α) : a ∈ ({a, b, c} : Finset α) := Finset.mem_insert_self _ _

theorem m14aux28_mem₂ (a b c : α) : b ∈ ({a, b, c} : Finset α) :=
  Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

theorem m14aux28_mem₃ (a b c : α) : c ∈ ({a, b, c} : Finset α) :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

theorem m14aux28_sub {K : Finset (Finset α)} {A B C D E : Finset α} (hA : A ∈ K) (hB : B ∈ K)
    (hC : C ∈ K) (hD : D ∈ K) (hE : E ∈ K) : ({A, B, C, D, E} : Finset (Finset α)) ⊆ K := by
  intro f hf
  simp only [Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact hA
  · exact hB
  · exact hC
  · exact hD
  · exact hE

theorem m14aux28_vert {b₁ x x' b₂ y₁ y₂ s₁ s₂ y : α}
    (hy : y ∈ verts ({{b₁, x, x'}, {b₂, y₁, y₂}, {x, y₁, s₁}, {x, y₂, s₂}, {x', s₁, s₂}} :
      Finset (Finset α))) :
    y = b₁ ∨ y = x ∨ y = x' ∨ y = b₂ ∨ y = y₁ ∨ y = y₂ ∨ y = s₁ ∨ y = s₂ := by
  obtain ⟨f, hf, hyf⟩ := mem_verts_iff_exists.mp hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hyf <;>
    rcases hyf with h | h | h <;> simp only [h, true_or, or_true]

theorem m14aux28_close {H K : Finset (Finset α)} {b₁ x x' b₂ y₁ y₂ s₁ s₂ : α}
    (hKH : K ⊆ H) (hg₁ : ({b₁, x, x'} : Finset α) ∈ K) (hg₂ : ({b₂, y₁, y₂} : Finset α) ∈ K)
    (hE₁ : ({x, y₁, s₁} : Finset α) ∈ K) (hE₂ : ({x, y₂, s₂} : Finset α) ∈ K)
    (hE₃ : ({x', s₁, s₂} : Finset α) ∈ K)
    (U₁ : ∀ e ∈ K, ∀ e' ∈ K, b₁ ∈ e → b₁ ∈ e' → e = e')
    (U₂ : ∀ e ∈ K, ∀ e' ∈ K, b₂ ∈ e → b₂ ∈ e' → e = e')
    (dx : deg H x = 3) (dx' : deg H x' = 2) (dy₁ : deg H y₁ = 2) (dy₂ : deg H y₂ = 2)
    (ds₁ : deg H s₁ = 2) (ds₂ : deg H s₂ = 2)
    (n₁ : ({b₁, x, x'} : Finset α) ≠ {x, y₁, s₁}) (n₂ : ({b₁, x, x'} : Finset α) ≠ {x, y₂, s₂})
    (n₃ : ({x, y₁, s₁} : Finset α) ≠ {x, y₂, s₂}) (n₄ : ({b₁, x, x'} : Finset α) ≠ {x', s₁, s₂})
    (n₅ : ({b₂, y₁, y₂} : Finset α) ≠ {x, y₁, s₁}) (n₆ : ({b₂, y₁, y₂} : Finset α) ≠ {x, y₂, s₂})
    (n₇ : ({x, y₁, s₁} : Finset α) ≠ {x', s₁, s₂}) (n₈ : ({x, y₂, s₂} : Finset α) ≠ {x', s₁, s₂})
    {e : Finset α} (he : e ∈ K) {y : α} (hye : y ∈ e)
    (hy : y = b₁ ∨ y = x ∨ y = x' ∨ y = b₂ ∨ y = y₁ ∨ y = y₂ ∨ y = s₁ ∨ y = s₂) :
    e = {b₁, x, x'} ∨ e = {b₂, y₁, y₂} ∨ e = {x, y₁, s₁} ∨ e = {x, y₂, s₂} ∨
      e = {x', s₁, s₂} := by
  have heH := hKH he
  rcases hy with h | h | h | h | h | h | h | h <;> rw [h] at hye
  · exact Or.inl (U₁ e he _ hg₁ hye (m14aux28_mem₁ _ _ _))
  · rcases eq_of_three_of_deg (le_of_eq dx) (hKH hg₁) (hKH hE₁) (hKH hE₂) (m14aux28_mem₂ _ _ _)
        (m14aux28_mem₁ _ _ _) (m14aux28_mem₁ _ _ _) n₁ n₂ n₃ heH hye with h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inr (Or.inl h'))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
  · rcases eq_of_two_of_deg (le_of_eq dx') (hKH hg₁) (hKH hE₃) (m14aux28_mem₃ _ _ _)
        (m14aux28_mem₁ _ _ _) n₄ heH hye with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inr (Or.inr (Or.inr h')))
  · exact Or.inr (Or.inl (U₂ e he _ hg₂ hye (m14aux28_mem₁ _ _ _)))
  · rcases eq_of_two_of_deg (le_of_eq dy₁) (hKH hg₂) (hKH hE₁) (m14aux28_mem₂ _ _ _)
        (m14aux28_mem₂ _ _ _) n₅ heH hye with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (Or.inl h'))
  · rcases eq_of_two_of_deg (le_of_eq dy₂) (hKH hg₂) (hKH hE₂) (m14aux28_mem₃ _ _ _)
        (m14aux28_mem₂ _ _ _) n₆ heH hye with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
  · rcases eq_of_two_of_deg (le_of_eq ds₁) (hKH hE₁) (hKH hE₃) (m14aux28_mem₃ _ _ _)
        (m14aux28_mem₂ _ _ _) n₇ heH hye with h' | h'
    · exact Or.inr (Or.inr (Or.inl h'))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h')))
  · rcases eq_of_two_of_deg (le_of_eq ds₂) (hKH hE₂) (hKH hE₃) (m14aux28_mem₃ _ _ _)
        (m14aux28_mem₃ _ _ _) n₈ heH hye with h' | h'
    · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h')))

theorem m14aux28_in₁ (A B C D E : Finset α) : A ∈ ({A, B, C, D, E} : Finset (Finset α)) :=
  Finset.mem_insert_self _ _

theorem m14aux28_in₂ (A B C D E : Finset α) : B ∈ ({A, B, C, D, E} : Finset (Finset α)) :=
  Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

theorem m14aux28_in₃ (A B C D E : Finset α) : C ∈ ({A, B, C, D, E} : Finset (Finset α)) :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))

theorem m14aux28_in₄ (A B C D E : Finset α) : D ∈ ({A, B, C, D, E} : Finset (Finset α)) :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_insert_self _ _)))

theorem m14aux28_in₅ (A B C D E : Finset α) : E ∈ ({A, B, C, D, E} : Finset (Finset α)) :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))

theorem m14aux28_cl {H K : Finset (Finset α)} {b₁ x x' b₂ y₁ y₂ s₁ s₂ : α} (hKH : K ⊆ H)
    (hg₁ : ({b₁, x, x'} : Finset α) ∈ K) (hg₂ : ({b₂, y₁, y₂} : Finset α) ∈ K)
    (hE₁ : ({x, y₁, s₁} : Finset α) ∈ K) (hE₂ : ({x, y₂, s₂} : Finset α) ∈ K)
    (hE₃ : ({x', s₁, s₂} : Finset α) ∈ K)
    (U₁ : ∀ e ∈ K, ∀ e' ∈ K, b₁ ∈ e → b₁ ∈ e' → e = e')
    (U₂ : ∀ e ∈ K, ∀ e' ∈ K, b₂ ∈ e → b₂ ∈ e' → e = e')
    (dx : deg H x = 3) (dx' : deg H x' = 2) (dy₁ : deg H y₁ = 2) (dy₂ : deg H y₂ = 2)
    (ds₁ : deg H s₁ = 2) (ds₂ : deg H s₂ = 2)
    (n₁ : ({b₁, x, x'} : Finset α) ≠ {x, y₁, s₁}) (n₂ : ({b₁, x, x'} : Finset α) ≠ {x, y₂, s₂})
    (n₃ : ({x, y₁, s₁} : Finset α) ≠ {x, y₂, s₂}) (n₄ : ({b₁, x, x'} : Finset α) ≠ {x', s₁, s₂})
    (n₅ : ({b₂, y₁, y₂} : Finset α) ≠ {x, y₁, s₁}) (n₆ : ({b₂, y₁, y₂} : Finset α) ≠ {x, y₂, s₂})
    (n₇ : ({x, y₁, s₁} : Finset α) ≠ {x', s₁, s₂}) (n₈ : ({x, y₂, s₂} : Finset α) ≠ {x', s₁, s₂}) :
    ∀ e ∈ K, ¬ Disjoint e (verts ({{b₁, x, x'}, {b₂, y₁, y₂}, {x, y₁, s₁}, {x, y₂, s₂}, {x', s₁, s₂}} : Finset (Finset α))) → e ∈ ({{b₁, x, x'}, {b₂, y₁, y₂}, {x, y₁, s₁}, {x, y₂, s₂}, {x', s₁, s₂}} : Finset (Finset α)) := by
  intro e he hmeet
  obtain ⟨y, hye, hyV⟩ := Finset.not_disjoint_iff.mp hmeet
  rcases m14aux28_close hKH hg₁ hg₂ hE₁ hE₂ hE₃ U₁ U₂ dx dx' dy₁ dy₂ ds₁ ds₂ n₁ n₂ n₃ n₄ n₅ n₆ n₇ n₈ he hye (m14aux28_vert hyV) with h | h | h | h | h <;>
    rw [h]
  · exact m14aux28_in₁ _ _ _ _ _
  · exact m14aux28_in₂ _ _ _ _ _
  · exact m14aux28_in₃ _ _ _ _ _
  · exact m14aux28_in₄ _ _ _ _ _
  · exact m14aux28_in₅ _ _ _ _ _

theorem m14aux28_main {H K : Finset (Finset α)} {b₁ x x' b₂ y₁ y₂ s₁ s₂ : α} (hKH : K ⊆ H)
    (hne : ∀ e ∈ K, e.Nonempty) (hKc : ncomp K = 1)
    (hg₁ : ({b₁, x, x'} : Finset α) ∈ K) (hg₂ : ({b₂, y₁, y₂} : Finset α) ∈ K)
    (hE₁ : ({x, y₁, s₁} : Finset α) ∈ K) (hE₂ : ({x, y₂, s₂} : Finset α) ∈ K)
    (hE₃ : ({x', s₁, s₂} : Finset α) ∈ K)
    (U₁ : ∀ e ∈ K, ∀ e' ∈ K, b₁ ∈ e → b₁ ∈ e' → e = e')
    (U₂ : ∀ e ∈ K, ∀ e' ∈ K, b₂ ∈ e → b₂ ∈ e' → e = e')
    (dx : deg H x = 3) (dx' : deg H x' = 2) (dy₁ : deg H y₁ = 2) (dy₂ : deg H y₂ = 2)
    (ds₁ : deg H s₁ = 2) (ds₂ : deg H s₂ = 2)
    (n₁ : ({b₁, x, x'} : Finset α) ≠ {x, y₁, s₁}) (n₂ : ({b₁, x, x'} : Finset α) ≠ {x, y₂, s₂})
    (n₃ : ({x, y₁, s₁} : Finset α) ≠ {x, y₂, s₂}) (n₄ : ({b₁, x, x'} : Finset α) ≠ {x', s₁, s₂})
    (n₅ : ({b₂, y₁, y₂} : Finset α) ≠ {x, y₁, s₁}) (n₆ : ({b₂, y₁, y₂} : Finset α) ≠ {x, y₂, s₂})
    (n₇ : ({x, y₁, s₁} : Finset α) ≠ {x', s₁, s₂}) (n₈ : ({x, y₂, s₂} : Finset α) ≠ {x', s₁, s₂}) :
    ({{b₁, x, x'}, {b₂, y₁, y₂}, {x, y₁, s₁}, {x, y₂, s₂}, {x', s₁, s₂}} : Finset (Finset α)) = K :=
  eq_of_closed (m14aux28_sub hg₁ hg₂ hE₁ hE₂ hE₃) ⟨_, Finset.mem_insert_self _ _⟩ hne hKc
    (m14aux28_cl hKH hg₁ hg₂ hE₁ hE₂ hE₃ U₁ U₂ dx dx' dy₁ dy₂ ds₁ ds₂ n₁ n₂ n₃ n₄ n₅ n₆ n₇ n₈)

theorem three_le_deg {H : Finset (Finset α)} {v : α} {e₁ e₂ e₃ : Finset α} (h₁ : e₁ ∈ H)
    (h₂ : e₂ ∈ H) (h₃ : e₃ ∈ H) (hv₁ : v ∈ e₁) (hv₂ : v ∈ e₂) (hv₃ : v ∈ e₃) (h₁₂ : e₁ ≠ e₂)
    (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) : 3 ≤ deg H v := by
  have hsub : ({e₁, e₂, e₃} : Finset (Finset α)) ⊆ H.filter (v ∈ ·) := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨h₁, hv₁⟩
    · exact Finset.mem_filter.mpr ⟨h₂, hv₂⟩
    · exact Finset.mem_filter.mpr ⟨h₃, hv₃⟩
  have h3 : ({e₁, e₂, e₃} : Finset (Finset α)).card = 3 :=
    Finset.card_eq_three.mpr ⟨_, _, _, h₁₂, h₁₃, h₂₃, rfl⟩
  have h4 := Finset.card_le_card hsub
  have h5 : (H.filter (v ∈ ·)).card = deg H v := rfl
  omega

theorem two_le_deg {H : Finset (Finset α)} {v : α} {e₁ e₂ : Finset α} (h₁ : e₁ ∈ H) (h₂ : e₂ ∈ H)
    (hv₁ : v ∈ e₁) (hv₂ : v ∈ e₂) (h₁₂ : e₁ ≠ e₂) : 2 ≤ deg H v := by
  have hsub : ({e₁, e₂} : Finset (Finset α)) ⊆ H.filter (v ∈ ·) := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨h₁, hv₁⟩
    · exact Finset.mem_filter.mpr ⟨h₂, hv₂⟩
  have h2 : ({e₁, e₂} : Finset (Finset α)).card = 2 := Finset.card_pair h₁₂
  have h4 := Finset.card_le_card hsub
  have h5 : (H.filter (v ∈ ·)).card = deg H v := rfl
  omega

theorem Star3.deg_eq {H : Finset (Finset α)} {u a₁ b₁ a₂ b₂ a₃ b₃ : α}
    (hs : Star3 H u a₁ b₁ a₂ b₂ a₃ b₃) : deg H u = 3 := by
  have hE : H.filter (u ∈ ·) = {{u, a₁, b₁}, {u, a₂, b₂}, {u, a₃, b₃}} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨he, hue⟩
      exact hs.eq_of_mem e he hue
    · rintro (rfl | rfl | rfl)
      · exact ⟨hs.mem₁, by simp⟩
      · exact ⟨hs.mem₂, by simp⟩
      · exact ⟨hs.mem₃, by simp⟩
  unfold deg
  rw [hE]
  exact Finset.card_eq_three.mpr ⟨_, _, _, hs.ne₁₂, hs.ne₁₃, hs.ne₂₃, rfl⟩

theorem tri_eq_of_subset {e : Finset α} {a b c : α} (he : e.card = 3) (ha : a ∈ e) (hb : b ∈ e)
    (hc : c ∈ e) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Finset α) = e := by
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> assumption
  · have h3 : ({a, b, c} : Finset α).card = 3 :=
      Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
    omega

theorem TypeII.sub {H K : Finset (Finset α)} {u a₁ b₁ a₂ b₂ a₃ b₃ : α}
    (h : TypeII H u a₁ b₁ a₂ b₂ a₃ b₃ K) : K ∈ comps (del H {u}) ∧ K ⊆ H := by
  obtain ⟨-, hcs, -⟩ := h
  have hK : K ∈ comps (del H {u}) := by rw [hcs.comps_eq]; simp
  exact ⟨hK, comp_subset hK⟩

theorem TypeII.not_mem {H K : Finset (Finset α)} {u a₁ b₁ a₂ b₂ a₃ b₃ : α}
    (h : TypeII H u a₁ b₁ a₂ b₂ a₃ b₃ K) :
    u ∉ verts K ∧ a₁ ∉ verts K ∧ a₂ ∉ verts K ∧ a₃ ∉ verts K ∧ (∀ e ∈ K, u ∉ e) := by
  obtain ⟨-, hcs, -⟩ := h
  obtain ⟨hd, -, hK, -⟩ := hcs.disj
  refine ⟨x_not_mem_verts_comp hK, Finset.disjoint_left.mp hd (by simp),
    Finset.disjoint_left.mp hd (by simp), Finset.disjoint_left.mp hd (by simp),
    fun e he => x_not_mem_of_mem_comp hK he⟩

theorem TypeII.swap12 {H K : Finset (Finset α)} {u a₁ b₁ a₂ b₂ a₃ b₃ : α}
    (h : TypeII H u a₁ b₁ a₂ b₂ a₃ b₃ K) : TypeII H u a₂ b₂ a₁ b₁ a₃ b₃ K := by
  obtain ⟨hs, hcs, hB, hb₁, hb₂, hb₃, i₁₂, i₁₃, i₂₃⟩ := h
  obtain ⟨m₁, m₂, m₃, n₁₂, n₁₃, n₂₃, ho⟩ := hs
  have hc : ({a₂, a₁, a₃} : Finset α) = {a₁, a₂, a₃} := Finset.insert_comm _ _ _
  have hb : ({b₂, b₁, b₃} : Finset α) = {b₁, b₂, b₃} := Finset.insert_comm _ _ _
  refine ⟨⟨m₂, m₁, m₃, Ne.symm n₁₂, n₂₃, n₁₃, ?_⟩, ?_, ?_, hb₂, hb₁, hb₃, i₁₂.symm, i₂₃, i₁₃⟩
  · intro e he hue
    rcases ho e he hue with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · rw [hc]
    exact hcs
  · rw [hb]
    exact hB

theorem TypeII.swap23 {H K : Finset (Finset α)} {u a₁ b₁ a₂ b₂ a₃ b₃ : α}
    (h : TypeII H u a₁ b₁ a₂ b₂ a₃ b₃ K) : TypeII H u a₁ b₁ a₃ b₃ a₂ b₂ K := by
  obtain ⟨hs, hcs, hB, hb₁, hb₂, hb₃, i₁₂, i₁₃, i₂₃⟩ := h
  obtain ⟨m₁, m₂, m₃, n₁₂, n₁₃, n₂₃, ho⟩ := hs
  have hc : ({a₁, a₃, a₂} : Finset α) = {a₁, a₂, a₃} := tri_eq_of_perm (by intro v; tauto)
  have hb : ({b₁, b₃, b₂} : Finset α) = {b₁, b₂, b₃} := tri_eq_of_perm (by intro v; tauto)
  refine ⟨⟨m₁, m₃, m₂, n₁₃, n₁₂, Ne.symm n₂₃, ?_⟩, ?_, ?_, hb₁, hb₃, hb₂, i₁₃, i₁₂, i₂₃.symm⟩
  · intro e he hue
    rcases ho e he hue with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  · rw [hc]
    exact hcs
  · rw [hb]
    exact hB

theorem typeII_cap [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H) {v : α}
    (hv3 : deg H v = 3) :
    ∃ c : Finset α, ∃ K₁ : Finset (Finset α), CapSplit H v c K₁ ∧
      (∀ e ∈ H, v ∈ e → ¬ Disjoint e c) ∧ ∀ y ∈ c, deg H y = 2 := by
  rcases lemma6 hH hv3 with ⟨a₁, b₁, a₂, b₂, a₃, b₃, z, K, h⟩ | ⟨a₁, b₁, a₂, b₂, a₃, b₃, K, h⟩
  · exact (lemma7 hH h).elim
  · obtain ⟨d₁, d₂, d₃⟩ := TypeII.deg_cap hH h
    obtain ⟨hs, hcs, -⟩ := h
    refine ⟨_, K, hcs, ?_, ?_⟩
    · intro e he hve
      rcases hs.eq_of_mem e he hve with rfl | rfl | rfl
      · exact Finset.not_disjoint_iff.mpr ⟨a₁, by simp, by simp⟩
      · exact Finset.not_disjoint_iff.mpr ⟨a₂, by simp, by simp⟩
      · exact Finset.not_disjoint_iff.mpr ⟨a₃, by simp, by simp⟩
    · intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with h' | h' | h' <;> rw [h'] <;> assumption

theorem TypeII.deg_b [Infinite α] {H K : Finset (Finset α)} (hH : MinCounter H)
    {u a₁ b₁ a₂ b₂ a₃ b₃ : α} (h : TypeII H u a₁ b₁ a₂ b₂ a₃ b₃ K) : deg H b₁ = 2 := by
  have hL := hH.1.1
  obtain ⟨da₁, -, -⟩ := TypeII.deg_cap hH h
  obtain ⟨-, hKH⟩ := TypeII.sub h
  obtain ⟨-, ha₁K, ha₂K, ha₃K, huE⟩ := TypeII.not_mem h
  obtain ⟨hs, hcs, -, hb₁K, -⟩ := h
  obtain ⟨⟨hua₁, -, hua₂, -, hua₃, -⟩, -⟩ := hs.distinct hL
  have hu3 : deg H u = 3 := hs.deg_eq
  obtain ⟨g, hgK, hb₁g⟩ := mem_verts_iff_exists.mp hb₁K
  have hge : 2 ≤ deg H b₁ := two_le_deg hs.mem₁ (hKH hgK) (by simp) hb₁g
    (ne_of_mem_not_mem (y := u) (by simp) (huE g hgK))
  have hle := lemma5 hH b₁
  by_contra hne
  have h3 : deg H b₁ = 3 := by omega
  -- by Lemma 7, b₁ is of Type II: its cap meets every edge at b₁ and has vertices of degree 2
  obtain ⟨Γ, K₁, hcs₁, hmeet, hdeg2⟩ := typeII_cap hH h3
  obtain ⟨-, hb₁Γ, -, -⟩ := hcs₁.disj
  obtain ⟨y, hy, hyΓ⟩ := Finset.not_disjoint_iff.mp (hmeet _ hs.mem₁ (by simp))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with h' | h' | h'
  · -- the cap contains u, of degree 3
    rw [h'] at hyΓ
    have := hdeg2 _ hyΓ
    omega
  · -- the cap contains a₁; the only edges at a₁ are e₁ and {a₁, a₂, a₃}, so it is the latter
    rw [h'] at hyΓ
    have hne₁ : ({u, a₁, b₁} : Finset α) ≠ {a₁, a₂, a₃} :=
      ne_of_mem_not_mem (y := u) (by simp) (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hua₁, hua₂, hua₃⟩)
    have hΓ : Γ = {a₁, a₂, a₃} := by
      rcases eq_of_two_of_deg (le_of_eq da₁) hs.mem₁ hcs.mem (by simp) (by simp) hne₁ hcs₁.mem hyΓ
        with h'' | h''
      · exact absurd (show b₁ ∈ Γ by rw [h'']; simp) hb₁Γ
      · exact h''
    -- but the cap also meets the edge g of K at b₁, and {a₁, a₂, a₃} has no vertex in K
    obtain ⟨y', hy'g, hy'Γ⟩ := Finset.not_disjoint_iff.mp (hmeet g (hKH hgK) hb₁g)
    have hy'K : y' ∈ verts K := mem_verts_of_mem hgK hy'g
    rw [hΓ] at hy'Γ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy'Γ
    rcases hy'Γ with h'' | h'' | h''
    · exact ha₁K (h'' ▸ hy'K)
    · exact ha₂K (h'' ▸ hy'K)
    · exact ha₃K (h'' ▸ hy'K)
  · rw [h'] at hyΓ
    exact hb₁Γ hyΓ

theorem TypeII.uniq₁ [Infinite α] {H K : Finset (Finset α)} (hH : MinCounter H)
    {u a₁ b₁ a₂ b₂ a₃ b₃ : α} (h : TypeII H u a₁ b₁ a₂ b₂ a₃ b₃ K) :
    ∀ e ∈ K, ∀ e' ∈ K, b₁ ∈ e → b₁ ∈ e' → e = e' := by
  have d := TypeII.deg_b hH h
  obtain ⟨-, hKH⟩ := TypeII.sub h
  obtain ⟨-, -, -, -, huE⟩ := TypeII.not_mem h
  obtain ⟨hs, -⟩ := h
  intro e he e' he' hbe hbe'
  have hne : ({u, a₁, b₁} : Finset α) ≠ e := ne_of_mem_not_mem (y := u) (by simp) (huE e he)
  rcases eq_of_two_of_deg (le_of_eq d) hs.mem₁ (hKH he) (by simp) hbe hne (hKH he') hbe'
    with h' | h'
  · exact (huE e' he' (by rw [h']; simp)).elim
  · exact h'.symm

theorem nbr_deg2 [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H) {v y : α}
    (hv3 : deg H v = 3) (hy : y ∈ nbrs H v) : deg H y = 2 := by
  rcases lemma6 hH hv3 with ⟨a₁, b₁, a₂, b₂, a₃, b₃, z, K, h⟩ | ⟨a₁, b₁, a₂, b₂, a₃, b₃, K, h⟩
  · exact (lemma7 hH h).elim
  · -- Step 8.1 at v: all six neighbours of a Type II vertex have degree 2
    have db₁ := TypeII.deg_b hH h
    have db₂ := TypeII.deg_b hH (TypeII.swap12 h)
    have db₃ := TypeII.deg_b hH (TypeII.swap12 (TypeII.swap23 h))
    obtain ⟨d₁, d₂, d₃⟩ := TypeII.deg_cap hH h
    obtain ⟨hs, -⟩ := h
    rw [nbrs_eq_of_star3 hH.1.1 hs] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with h' | h' | h' | h' | h' | h' <;> rw [h'] <;> assumption

theorem incomp_of_pendant {K : Finset (Finset α)} {b r : α} (hbr : b ≠ r)
    (h : ∀ e ∈ K, b ∈ e → r ∈ e) : Incomp K r b := by
  intro T hT hrb
  obtain ⟨hr, hb⟩ := hrb
  have htr : IsTransversal K (T.erase b) := by
    intro e he
    by_cases hbe : b ∈ e
    · exact ⟨r, Finset.mem_inter.mpr ⟨h e he hbe, Finset.mem_erase.mpr ⟨Ne.symm hbr, hr⟩⟩⟩
    · obtain ⟨y, hy⟩ := hT.1 e he
      obtain ⟨hye, hyT⟩ := Finset.mem_inter.mp hy
      exact ⟨y, Finset.mem_inter.mpr ⟨hye, Finset.mem_erase.mpr ⟨fun h' => hbe (h' ▸ hye), hyT⟩⟩⟩
  have h1 := tau_le_card htr
  have h2 := Finset.card_erase_add_one hb
  have h3 := hT.2
  omega

theorem case8A [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H)
    {u a₁ b₁ a₂ b₂ a₃ b₃ : α} {K : Finset (Finset α)} (h : TypeII H u a₁ b₁ a₂ b₂ a₃ b₃ K)
    {g : Finset α} (hgK : g ∈ K) (hb₁g : b₁ ∈ g) (hb₂g : b₂ ∈ g) : False := by
  have hL := hH.1.1
  have U₁ := TypeII.uniq₁ hH h
  have U₂ := TypeII.uniq₁ hH (TypeII.swap12 h)
  have U₃ := TypeII.uniq₁ hH (TypeII.swap12 (TypeII.swap23 h))
  obtain ⟨-, hKH⟩ := TypeII.sub h
  obtain ⟨hs, hcs, hB, hb₁K, -, hb₃K, -, i₁₃, i₂₃⟩ := h
  obtain ⟨-, -, ⟨-, hb₁b₂, -, hb₁b₃⟩, -, ⟨-, hb₂b₃⟩, -⟩ := hs.distinct hL
  obtain ⟨r, hb₁r, hb₂r, rfl⟩ := exists_third hL (hKH hgK) hb₁g hb₂g hb₁b₂
  have hrK : r ∈ verts K := mem_verts_of_mem hgK (by simp)
  have hrb₃ : r ≠ b₃ := by
    rintro rfl
    exact hB (hKH hgK)
  obtain ⟨g₃, hg₃K, hb₃g₃⟩ := mem_verts_iff_exists.mp hb₃K
  have hphi : phi K ≤ 1 := (hcs.isLight hH).2
  have hm : K.card < H.card := by have := hcs.card_eq; omega
  by_cases hr : r ∈ g₃
  · -- a τ-set through b₃ must meet g at b₁, b₂ or r; all three are incompatible with b₃
    have i₃r : Incomp K r b₃ := incomp_of_pendant (Ne.symm hrb₃) (fun e he hb₃e => by
      rw [U₃ e he g₃ hg₃K hb₃e hb₃g₃]
      exact hr)
    obtain ⟨T, hT, hb₃T⟩ := IsLight.exists_tauSet_mem hH (hcs.isLight hH).1 (le_of_lt hm) hb₃K
    obtain ⟨y, hy⟩ := hT.1 _ hgK
    obtain ⟨hyg, hyT⟩ := Finset.mem_inter.mp hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hyg
    rcases hyg with h' | h' | h'
    · exact i₁₃ T hT ⟨h' ▸ hyT, hb₃T⟩
    · exact i₂₃ T hT ⟨h' ▸ hyT, hb₃T⟩
    · exact i₃r T hT ⟨h' ▸ hyT, hb₃T⟩
  · -- delete b₁ (b₂ is lost) and add {r, b₃, w}: `del_gadget`
    have i₁r : Incomp K b₁ r := (incomp_of_pendant hb₁r (fun e he hb₁e => by
      rw [U₁ e he _ hgK hb₁e (by simp)]
      simp)).symm
    refine del_gadget hH hcs.inA hcs.conn hm hphi (v := b₁) (t := b₂) (p := r) (q := b₃) hb₁K
      (mem_nbrs.mpr ⟨Ne.symm hb₁b₂, _, hgK, by simp, by simp⟩) ?_ hrK hb₃K hrb₃ (Ne.symm hb₁r)
      (Ne.symm hb₁b₃) (Ne.symm hb₂r) (Ne.symm hb₂b₃) ?_ i₁r i₁₃
    · intro e he hb₂e
      rw [U₂ e he _ hgK hb₂e (by simp)]
      simp
    · rintro e he ⟨hre, hb₃e⟩
      exact hr (by rw [← U₃ e he g₃ hg₃K hb₃e hb₃g₃]; exact hre)

theorem case8star [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H)
    {u a₁ b₁ a₂ b₂ a₃ b₃ : α} {K : Finset (Finset α)} (h : TypeII H u a₁ b₁ a₂ b₂ a₃ b₃ K)
    {g₁ g₂ g₃ : Finset α} (hg₁ : g₁ ∈ K) (hg₂ : g₂ ∈ K) (hg₃ : g₃ ∈ K) (hb₁ : b₁ ∈ g₁)
    (hb₂ : b₂ ∈ g₂) (hb₃ : b₃ ∈ g₃) (h₁₂ : g₁ ≠ g₂) (h₁₃ : g₁ ≠ g₃) (h₂₃ : g₂ ≠ g₃) {x₀ : α}
    (hx₁ : x₀ ∈ g₁) (hx₂ : x₀ ∈ g₂) (hx₃ : x₀ ∈ g₃) : False := by
  have hL := hH.1.1
  have U₁ := TypeII.uniq₁ hH h
  have U₂ := TypeII.uniq₁ hH (TypeII.swap12 h)
  have U₃ := TypeII.uniq₁ hH (TypeII.swap12 (TypeII.swap23 h))
  obtain ⟨hs, hcs, -, -, hb₂K, hb₃K, -⟩ := h
  obtain ⟨-, -, ⟨-, hb₁b₂, -, hb₁b₃⟩, -, ⟨-, hb₂b₃⟩, -⟩ := hs.distinct hL
  have hxb₁ : x₀ ≠ b₁ := fun h' => h₁₂ (U₁ _ hg₁ _ hg₂ hb₁ (h' ▸ hx₂))
  have hxb₂ : x₀ ≠ b₂ := fun h' => h₁₂ (U₂ _ hg₁ _ hg₂ (h' ▸ hx₁) hb₂)
  have hxb₃ : x₀ ≠ b₃ := fun h' => h₁₃ (U₃ _ hg₁ _ hg₃ (h' ▸ hx₁) hb₃)
  have hxK : x₀ ∈ verts K := mem_verts_of_mem hg₁ hx₁
  have hphi : phi K ≤ 1 := (hcs.isLight hH).2
  have hm : K.card < H.card := by have := hcs.card_eq; omega
  -- b₂ and b₃ lie only on edges through x₀, so they are incompatible with x₀
  have i₂ : Incomp K x₀ b₂ := incomp_of_pendant (Ne.symm hxb₂) (fun e he hb₂e => by
    rw [U₂ e he g₂ hg₂ hb₂e hb₂]
    exact hx₂)
  have i₃ : Incomp K x₀ b₃ := incomp_of_pendant (Ne.symm hxb₃) (fun e he hb₃e => by
    rw [U₃ e he g₃ hg₃ hb₃e hb₃]
    exact hx₃)
  -- delete the centre x₀ (b₁ is lost) and add {b₂, b₃, w}: `del_gadget`
  refine del_gadget hH hcs.inA hcs.conn hm hphi (v := x₀) (t := b₁) (p := b₂) (q := b₃) hxK
    (mem_nbrs.mpr ⟨Ne.symm hxb₁, g₁, hg₁, hx₁, hb₁⟩) ?_ hb₂K hb₃K hb₂b₃ (Ne.symm hxb₂)
    (Ne.symm hxb₃) (Ne.symm hb₁b₂) (Ne.symm hb₁b₃) ?_ i₂ i₃
  · intro e he hb₁e
    rw [U₁ e he g₁ hg₁ hb₁e hb₁]
    exact hx₁
  · rintro e he ⟨hb₂e, hb₃e⟩
    exact h₂₃ ((U₂ e he g₂ hg₂ hb₂e hb₂).symm.trans (U₃ e he g₃ hg₃ hb₃e hb₃))

theorem TriCfg.rot {H K : Finset (Finset α)} {u a₁ b₁ a₂ b₂ a₃ b₃ t₁ t₂ t₃ : α}
    (c : TriCfg H K u a₁ b₁ a₂ b₂ a₃ b₃ t₁ t₂ t₃) : TriCfg H K u a₂ b₂ a₃ b₃ a₁ b₁ t₂ t₃ t₁ := by
  exact ⟨TypeII.swap23 (TypeII.swap12 c.ty), c.g₂, c.g₃, c.g₁, c.n₂, c.n₃, c.n₁⟩

theorem tri_close [Infinite α] {H K : Finset (Finset α)} (hH : MinCounter H)
    {u a₁ b₁ a₂ b₂ a₃ b₃ t₁ t₂ t₃ : α} (c : TriCfg H K u a₁ b₁ a₂ b₂ a₃ b₃ t₁ t₂ t₃) :
    ∀ e ∈ K, t₁ ∈ e → e = {b₂, t₃, t₁} ∨ e = {b₃, t₁, t₂} := by
  obtain ⟨hty, hg₁, hg₂, hg₃, hn₁, hn₂, -⟩ := c
  have hL := hH.1.1
  obtain ⟨-, hKH⟩ := TypeII.sub hty
  obtain ⟨huK, ha₁K, ha₂K, ha₃K, -⟩ := TypeII.not_mem hty
  obtain ⟨hs, -⟩ := hty
  obtain ⟨-, -, -, -, ⟨-, hb₂b₃⟩, -⟩ := hs.distinct hL
  have ht₁K : t₁ ∈ verts K := mem_verts_of_mem hg₂ (by simp)
  obtain ⟨-, hb₂t₁, -⟩ := triple_ne hL (hKH hg₂)
  obtain ⟨hb₃t₁, -, -⟩ := triple_ne hL (hKH hg₃)
  have m₄ := hn₁
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn₁ hn₂
  have nu : t₁ ≠ u := fun h' => huK (h' ▸ ht₁K)
  have na₁ : t₁ ≠ a₁ := fun h' => ha₁K (h' ▸ ht₁K)
  have na₂ : t₁ ≠ a₂ := fun h' => ha₂K (h' ▸ ht₁K)
  have na₃ : t₁ ≠ a₃ := fun h' => ha₃K (h' ▸ ht₁K)
  have m₁ : t₁ ∉ ({u, a₁, b₁} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨nu, na₁, hn₁.1⟩
  have m₂ : t₁ ∉ ({u, a₂, b₂} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨nu, na₂, Ne.symm hb₂t₁⟩
  have m₃ : t₁ ∉ ({u, a₃, b₃} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨nu, na₃, Ne.symm hb₃t₁⟩
  -- paths in H - t₁: b₂ - u (e₂), u - b₁, b₃ (e₁, e₃), b₁ - t₂, t₃ ({b₁, t₂, t₃})
  have Rb₂u := reach_del hs.mem₂ m₂ (y := b₂) (y' := u) (by simp) (by simp)
  have Rub₁ := reach_del hs.mem₁ m₁ (y := u) (y' := b₁) (by simp) (by simp)
  have Rub₃ := reach_del hs.mem₃ m₃ (y := u) (y' := b₃) (by simp) (by simp)
  have Rb₁t₃ := reach_del (hKH hg₁) m₄ (y := b₁) (y' := t₃) (by simp) (by simp)
  have Rb₁t₂ := reach_del (hKH hg₁) m₄ (y := b₁) (y' := t₂) (by simp) (by simp)
  have he : ({t₁, b₂, t₃} : Finset α) ∈ H := mem_of_perm (hKH hg₂) (by intro v; tauto)
  have he' : ({t₁, b₃, t₂} : Finset α) ∈ H := mem_of_perm (hKH hg₃) (by intro v; tauto)
  have hne : ({t₁, b₂, t₃} : Finset α) ≠ {t₁, b₃, t₂} := ne_of_mem_not_mem (y := b₂) (by simp) (by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hb₂t₁, hb₂b₃, Ne.symm hn₂.1⟩)
  intro e he₀ ht₁e
  rcases only_two_edges hH he he' hne ((Rb₂u.trans Rub₁).trans Rb₁t₃) (Rb₂u.trans Rub₃)
      ((Rb₂u.trans Rub₁).trans Rb₁t₂) (hKH he₀) ht₁e with h' | h'
  · left
    rw [h']
    exact tri_eq_of_perm (by intro v; tauto)
  · right
    rw [h']
    exact tri_eq_of_perm (by intro v; tauto)

theorem tri_eq [Infinite α] {H K : Finset (Finset α)} (hH : MinCounter H)
    {u a₁ b₁ a₂ b₂ a₃ b₃ t₁ t₂ t₃ : α} (c : TriCfg H K u a₁ b₁ a₂ b₂ a₃ b₃ t₁ t₂ t₃) :
    ({{t₃, b₁, t₂}, {t₃, b₂, t₁}, {b₃, t₂, t₁}} : Finset (Finset α)) = K := by
  have C₁ := tri_close hH c
  have C₂ := tri_close hH c.rot
  have C₃ := tri_close hH c.rot.rot
  have U₁ := TypeII.uniq₁ hH c.ty
  have U₂ := TypeII.uniq₁ hH c.rot.ty
  have U₃ := TypeII.uniq₁ hH c.rot.rot.ty
  obtain ⟨hty, hg₁, hg₂, hg₃, -, -, -⟩ := c
  obtain ⟨-, hcs, -⟩ := hty
  have q₁ : ({t₃, b₁, t₂} : Finset α) = {b₁, t₂, t₃} :=
    tri_eq_of_perm (fun _ => or_comm.trans or_assoc)
  have q₂ : ({t₃, b₂, t₁} : Finset α) = {b₂, t₃, t₁} :=
    tri_eq_of_perm (fun _ => or_left_comm)
  have q₃ : ({b₃, t₂, t₁} : Finset α) = {b₃, t₁, t₂} :=
    tri_eq_of_perm (fun _ => or_congr Iff.rfl or_comm)
  rw [q₁, q₂, q₃]
  -- K is connected and no edge of K leaves the six vertices
  refine eq_of_closed (E := K)
    (F := ({{b₁, t₂, t₃}, {b₂, t₃, t₁}, {b₃, t₁, t₂}} : Finset (Finset α)))
    ?_ ⟨_, Finset.mem_insert_self _ _⟩ (InA.edges_nonempty hcs.inA) hcs.conn ?_
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> assumption
  · intro e he hmeet
    obtain ⟨y, hye, hyV⟩ := Finset.not_disjoint_iff.mp hmeet
    obtain ⟨f, hf, hyf⟩ := mem_verts_iff_exists.mp hyV
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    have hy : y = b₁ ∨ y = b₂ ∨ y = b₃ ∨ y = t₁ ∨ y = t₂ ∨ y = t₃ := by
      rcases hf with rfl | rfl | rfl <;>
        simp only [Finset.mem_insert, Finset.mem_singleton] at hyf <;>
        rcases hyf with h | h | h <;> simp [h]
    have key : e = {b₁, t₂, t₃} ∨ e = {b₂, t₃, t₁} ∨ e = {b₃, t₁, t₂} := by
      rcases hy with h' | h' | h' | h' | h' | h' <;> rw [h'] at hye
      · exact Or.inl (U₁ e he _ hg₁ hye (by simp))
      · exact Or.inr (Or.inl (U₂ e he _ hg₂ hye (by simp)))
      · exact Or.inr (Or.inr (U₃ e he _ hg₃ hye (by simp)))
      · rcases C₁ e he hye with h'' | h''
        · exact Or.inr (Or.inl h'')
        · exact Or.inr (Or.inr h'')
      · rcases C₂ e he hye with h'' | h''
        · exact Or.inr (Or.inr h'')
        · exact Or.inl h''
      · rcases C₃ e he hye with h'' | h''
        · exact Or.inl h''
        · exact Or.inr (Or.inl h'')
    simpa only [Finset.mem_insert, Finset.mem_singleton] using key

theorem case8tri [Infinite α] {H K : Finset (Finset α)} (hH : MinCounter H)
    {u a₁ b₁ a₂ b₂ a₃ b₃ t₁ t₂ t₃ : α} (c : TriCfg H K u a₁ b₁ a₂ b₂ a₃ b₃ t₁ t₂ t₃) : False := by
  have heq := tri_eq hH c
  obtain ⟨hty, hg₁, hg₂, hg₃, hn₁, hn₂, hn₃⟩ := c
  have hL := hH.1.1
  obtain ⟨-, hKH⟩ := TypeII.sub hty
  obtain ⟨hs, hcs, -⟩ := hty
  obtain ⟨-, -, ⟨-, hb₁b₂, -, hb₁b₃⟩, -, ⟨-, hb₂b₃⟩, -⟩ := hs.distinct hL
  obtain ⟨hb₁t₂, hb₁t₃, -⟩ := triple_ne hL (hKH hg₁)
  obtain ⟨hb₂t₃, hb₂t₁, -⟩ := triple_ne hL (hKH hg₂)
  obtain ⟨hb₃t₁, hb₃t₂, ht₁t₂⟩ := triple_ne hL (hKH hg₃)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn₁ hn₂ hn₃
  -- K is the triangle, so φ(K) = 2
  have h2 := two_le_phi_tri hn₃.1 (Ne.symm hb₁t₃) (Ne.symm hb₂t₃) hn₃.2.2 hn₃.2.1
    (Ne.symm hb₁b₃) (Ne.symm hb₂b₃) hb₃t₂ hb₃t₁ hb₁b₂ hb₁t₂ (Ne.symm hn₁.1) (Ne.symm hn₂.1)
    hb₂t₁ (Ne.symm ht₁t₂)
  rw [heq] at h2
  have := (hcs.isLight hH).2
  omega

theorem join_isL3' {K : Finset (Finset α)} (hK : IsL3 K) {p q r s w : α} (hw : ∀ e ∈ K, w ∉ e)
    (hpq : p ≠ q) (hrs : r ≠ s) (hpw : p ≠ w) (hqw : q ≠ w) (hrw : r ≠ w) (hsw : s ≠ w)
    (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s)
    (hpqK : ∀ e ∈ K, ¬ (p ∈ e ∧ q ∈ e)) (hrsK : ∀ e ∈ K, ¬ (r ∈ e ∧ s ∈ e)) :
    IsL3 (insert {r, s, w} (insert {p, q, w} K)) := by
  have hcard₁ : ({p, q, w} : Finset α).card = 3 :=
    Finset.card_eq_three.mpr ⟨p, q, w, hpq, hpw, hqw, rfl⟩
  have hcard₂ : ({r, s, w} : Finset α).card = 3 :=
    Finset.card_eq_three.mpr ⟨r, s, w, hrs, hrw, hsw, rfl⟩
  have L1 : IsL3 (insert {p, q, w} K) := by
    apply IsL3_insert hK hcard₁
    intro e he
    have hwe := hw e he
    rw [Finset.card_le_one]
    intro a ha b hb
    obtain ⟨hae, ha⟩ := Finset.mem_inter.mp ha
    obtain ⟨hbe, hb⟩ := Finset.mem_inter.mp hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals first
      | rfl
      | exact absurd hae hwe
      | exact absurd hbe hwe
      | exact ((hpqK e he) ⟨hae, hbe⟩).elim
      | exact ((hpqK e he) ⟨hbe, hae⟩).elim
  apply IsL3_insert L1 hcard₂
  intro e he
  rw [Finset.card_le_one]
  intro a ha b hb
  obtain ⟨hae, ha⟩ := Finset.mem_inter.mp ha
  obtain ⟨hbe, hb⟩ := Finset.mem_inter.mp hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases Finset.mem_insert.mp he with rfl | he
  · -- the only common vertex of {p, q, w} and {r, s, w} is w
    have key : ∀ y ∈ ({p, q, w} : Finset α) ∩ {r, s, w}, y = w := by
      intro y hy
      obtain ⟨hleft, hright⟩ := Finset.mem_inter.mp hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hleft hright
      rcases hleft with hp | hq | hww
      · rcases hright with hr | hs | hww
        · exact (hpr (hp.symm.trans hr)).elim
        · exact (hps (hp.symm.trans hs)).elim
        · exact hww
      · rcases hright with hr | hs | hww
        · exact (hqr (hq.symm.trans hr)).elim
        · exact (hqs (hq.symm.trans hs)).elim
        · exact hww
      · exact hww
    exact (key a ha).trans (key b hb).symm
  · have hwe := hw e he
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals first
      | rfl
      | exact absurd hae hwe
      | exact absurd hbe hwe
      | exact ((hrsK e he) ⟨hae, hbe⟩).elim
      | exact ((hrsK e he) ⟨hbe, hae⟩).elim

theorem ident_tau {K : Finset (Finset α)} (hne : ∀ e ∈ K, e.Nonempty) {b₁ b₂ p q r s : α}
    (hP₁ : ∀ e ∈ K, b₁ ∈ e → e = {b₁, p, q}) (hP₂ : ∀ e ∈ K, b₂ ∈ e → e = {b₂, r, s})
    (hI : Incomp K b₁ b₂) : tau K ≤ tau (insert {r, s, b₁} (insert {p, q, b₁} (del K {b₁, b₂}))) := by
  have hnK₀ : ∀ e ∈ del K {b₁, b₂}, e.Nonempty := fun e he => hne e (Finset.mem_filter.mp he).1
  have hn := all_edges_nonempty_insert (f := ({r, s, b₁} : Finset α)) ⟨b₁, by simp⟩
    (all_edges_nonempty_insert (f := ({p, q, b₁} : Finset α)) ⟨b₁, by simp⟩ hnK₀)
  obtain ⟨T, hT⟩ := tauSet_nonempty_of_edges_nonempty hn
  have hcard : T.card = tau (insert {r, s, b₁} (insert {p, q, b₁} (del K {b₁, b₂}))) := hT.2
  -- every edge of K lies in K - {b₁, b₂}, or is {b₁, p, q} or {b₂, r, s}
  have hsplit : ∀ e ∈ K, e ∈ del K {b₁, b₂} ∨ e = {b₁, p, q} ∨ e = {b₂, r, s} := by
    intro e he
    by_cases h₁ : b₁ ∈ e
    · exact Or.inr (Or.inl (hP₁ e he h₁))
    by_cases h₂ : b₂ ∈ e
    · exact Or.inr (Or.inr (hP₂ e he h₂))
    left
    refine Finset.mem_filter.mpr ⟨he, ?_⟩
    rw [Finset.disjoint_right]
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact h₁
    · exact h₂
  have hT₀ : ∀ e ∈ del K {b₁, b₂}, (e ∩ T).Nonempty := fun e he =>
    hT.1 e (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he))
  have hTpq : (({p, q, b₁} : Finset α) ∩ T).Nonempty :=
    hT.1 _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hTrs : (({r, s, b₁} : Finset α) ∩ T).Nonempty := hT.1 _ (Finset.mem_insert_self _ _)
  by_cases hb₁T : b₁ ∈ T
  · -- adding b₂ gives a transversal of K through b₁ and b₂, which is not a τ-set
    have htr : IsTransversal K (insert b₂ T) := by
      intro e he
      rcases hsplit e he with h | rfl | rfl
      · obtain ⟨y, hy⟩ := hT₀ e h
        exact ⟨y, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy).1,
          Finset.mem_insert_of_mem (Finset.mem_inter.mp hy).2⟩⟩
      · exact ⟨b₁, Finset.mem_inter.mpr ⟨by simp, Finset.mem_insert_of_mem hb₁T⟩⟩
      · exact ⟨b₂, Finset.mem_inter.mpr ⟨by simp, Finset.mem_insert_self _ _⟩⟩
    have h1 := tau_le_card htr
    have h2 := Finset.card_insert_le b₂ T
    by_contra hlt
    have hτ : IsTauSet K (insert b₂ T) := ⟨htr, by omega⟩
    exact hI _ hτ ⟨Finset.mem_insert_of_mem hb₁T, Finset.mem_insert_self _ _⟩
  · -- otherwise T itself meets {b₁, p, q} and {b₂, r, s}
    have htr : IsTransversal K T := by
      intro e he
      rcases hsplit e he with h | rfl | rfl
      · exact hT₀ e h
      · obtain ⟨y, hy⟩ := hTpq
        obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy1
        rcases hy1 with h' | h' | h'
        · exact ⟨y, Finset.mem_inter.mpr ⟨(by rw [h']; simp), hy2⟩⟩
        · exact ⟨y, Finset.mem_inter.mpr ⟨(by rw [h']; simp), hy2⟩⟩
        · exact absurd (h' ▸ hy2) hb₁T
      · obtain ⟨y, hy⟩ := hTrs
        obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy1
        rcases hy1 with h' | h' | h'
        · exact ⟨y, Finset.mem_inter.mpr ⟨(by rw [h']; simp), hy2⟩⟩
        · exact ⟨y, Finset.mem_inter.mpr ⟨(by rw [h']; simp), hy2⟩⟩
        · exact absurd (h' ▸ hy2) hb₁T
    have h1 := tau_le_card htr
    omega

theorem ident_verts {K : Finset (Finset α)} (hK : IsL3 K) {b₁ b₂ p q r s : α}
    (hg₁ : ({b₁, p, q} : Finset α) ∈ K) (hg₂ : ({b₂, r, s} : Finset α) ∈ K)
    (hdisj : Disjoint ({b₁, p, q} : Finset α) {b₂, r, s}) :
    (verts (insert {r, s, b₁} (insert {p, q, b₁} (del K {b₁, b₂})))).card + 1 ≤
      (verts K).card := by
  obtain ⟨hb₂r, hb₂s, -⟩ := triple_ne hK hg₂
  have hd : ∀ y ∈ ({b₁, p, q} : Finset α), y ≠ b₂ := fun y hy h' =>
    Finset.disjoint_left.mp hdisj hy (by rw [h']; simp)
  have hsub : verts (insert {r, s, b₁} (insert {p, q, b₁} (del K {b₁, b₂}))) ⊆
      (verts K).erase b₂ := by
    rw [verts_insert, verts_insert]
    intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with h' | h' | h' <;> rw [h']
      · exact Finset.mem_erase.mpr ⟨Ne.symm hb₂r, mem_verts_of_mem hg₂ (by simp)⟩
      · exact Finset.mem_erase.mpr ⟨Ne.symm hb₂s, mem_verts_of_mem hg₂ (by simp)⟩
      · exact Finset.mem_erase.mpr ⟨hd _ (by simp), mem_verts_of_mem hg₁ (by simp)⟩
    rcases Finset.mem_union.mp hy with hy | hy
    · have hy' : y ∈ ({b₁, p, q} : Finset α) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with h | h | h <;> simp [h]
      exact Finset.mem_erase.mpr ⟨hd y hy', mem_verts_of_mem hg₁ hy'⟩
    · obtain ⟨e, he, hye⟩ := mem_verts_iff_exists.mp hy
      obtain ⟨heK, hed⟩ := Finset.mem_filter.mp he
      refine Finset.mem_erase.mpr ⟨?_, mem_verts_of_mem heK hye⟩
      intro h'
      exact Finset.disjoint_left.mp hed hye (by rw [h']; simp)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_erase_add_one (mem_verts_of_mem hg₂ (by simp) : b₂ ∈ verts K)
  omega

theorem ident_card {K : Finset (Finset α)} {b₁ b₂ p q r s : α}
    (hg₁ : ({b₁, p, q} : Finset α) ∈ K) (hg₂ : ({b₂, r, s} : Finset α) ∈ K)
    (hdisj : Disjoint ({b₁, p, q} : Finset α) {b₂, r, s}) :
    (insert {r, s, b₁} (insert {p, q, b₁} (del K {b₁, b₂}))).card ≤ K.card := by
  have hsub : del K {b₁, b₂} ⊆ (K.erase {b₁, p, q}).erase {b₂, r, s} := by
    intro e he
    obtain ⟨heK, hd⟩ := Finset.mem_filter.mp he
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, heK⟩⟩
    · rintro rfl
      exact Finset.disjoint_left.mp hd (by simp : b₂ ∈ ({b₂, r, s} : Finset α)) (by simp)
    · rintro rfl
      exact Finset.disjoint_left.mp hd (by simp : b₁ ∈ ({b₁, p, q} : Finset α)) (by simp)
  have hne : ({b₁, p, q} : Finset α) ≠ {b₂, r, s} :=
    ne_of_mem_not_mem (y := b₁) (by simp) (Finset.disjoint_left.mp hdisj (by simp))
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨Ne.symm hne, hg₂⟩)
  have h3 := Finset.card_erase_add_one hg₁
  have h4 := Finset.card_insert_le ({r, s, b₁} : Finset α) (insert {p, q, b₁} (del K {b₁, b₂}))
  have h5 := Finset.card_insert_le ({p, q, b₁} : Finset α) (del K {b₁, b₂})
  omega

theorem ident_ncomp {K : Finset (Finset α)} (hKc : ncomp K = 1) {b₁ b₂ p q r s : α}
    (hg₁ : ({b₁, p, q} : Finset α) ∈ K) (hP₁ : ∀ e ∈ K, b₁ ∈ e → e = {b₁, p, q})
    (hP₂ : ∀ e ∈ K, b₂ ∈ e → e = {b₂, r, s}) :
    ncomp (insert {r, s, b₁} (insert {p, q, b₁} (del K {b₁, b₂}))) = 1 := by
  have hR₁ : ∀ y ∈ ({r, s, b₁} : Finset α),
      (adjGraph (insert {r, s, b₁} (insert {p, q, b₁} (del K {b₁, b₂})))).Reachable b₁ y :=
    fun y hy => reachable_of_mem_edge (Finset.mem_insert_self _ _) (by simp) hy
  have hR₂ : ∀ y ∈ ({p, q, b₁} : Finset α),
      (adjGraph (insert {r, s, b₁} (insert {p, q, b₁} (del K {b₁, b₂})))).Reachable b₁ y :=
    fun y hy => reachable_of_mem_edge (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (by simp) hy
  have hb₁ : b₁ ∈ verts (insert {r, s, b₁} (insert {p, q, b₁} (del K {b₁, b₂}))) := by
    rw [verts_insert]
    exact Finset.mem_union_left _ (by simp)
  apply ncomp_eq_one_of_reachable hb₁
  intro v hv
  rw [verts_insert, verts_insert] at hv
  rcases Finset.mem_union.mp hv with hv | hv
  · exact hR₁ v hv
  rcases Finset.mem_union.mp hv with hv | hv
  · exact hR₂ v hv
  -- v is a vertex of K - {b₁, b₂}: a path in K from v to p leaves it only at p, q, r or s
  have hsep : ∀ g ∈ K, ∀ y ∈ g, y ∈ verts (del K {b₁, b₂}) →
      y ∉ ({p, q, r, s} : Finset α) → g ∈ del K {b₁, b₂} := by
    intro g hg y hyg hyD hyS
    obtain ⟨e', he', hye'⟩ := mem_verts_iff_exists.mp hyD
    have hd := (Finset.mem_filter.mp he').2
    have hyb₁ : y ≠ b₁ := fun h' => Finset.disjoint_left.mp hd hye' (by rw [h']; simp)
    have hyb₂ : y ≠ b₂ := fun h' => Finset.disjoint_left.mp hd hye' (by rw [h']; simp)
    by_cases h₁ : b₁ ∈ g
    · rw [hP₁ g hg h₁] at hyg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hyg hyS
      rcases hyg with h | h | h
      · exact absurd h hyb₁
      · exact absurd (Or.inl h) hyS
      · exact absurd (Or.inr (Or.inl h)) hyS
    by_cases h₂ : b₂ ∈ g
    · rw [hP₂ g hg h₂] at hyg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hyg hyS
      rcases hyg with h | h | h
      · exact absurd h hyb₂
      · exact absurd (Or.inr (Or.inr (Or.inl h))) hyS
      · exact absurd (Or.inr (Or.inr (Or.inr h))) hyS
    refine Finset.mem_filter.mpr ⟨hg, ?_⟩
    rw [Finset.disjoint_right]
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact h₁
    · exact h₂
  have hsub₀ : del K {b₁, b₂} ⊆ K := Finset.filter_subset _ _
  have hvK : v ∈ verts K := verts_mono hsub₀ hv
  obtain ⟨z, hz, -, hvz⟩ := exists_reach_of_sep hsep hv
    (show p ∈ ({p, q, r, s} : Finset α) by simp)
    (reachable_of_ncomp_one hKc hvK (mem_verts_of_mem hg₁ (by simp)))
  have hzb : (adjGraph (insert {r, s, b₁} (insert {p, q, b₁} (del K {b₁, b₂})))).Reachable
      b₁ z := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h' | h' | h' | h' <;> rw [h']
    · exact hR₂ _ (by simp)
    · exact hR₂ _ (by simp)
    · exact hR₁ _ (by simp)
    · exact hR₁ _ (by simp)
  have hvz' : (adjGraph (insert {r, s, b₁} (insert {p, q, b₁} (del K {b₁, b₂})))).Reachable
      v z := reachable_insert_of_reachable (reachable_insert_of_reachable hvz)
  exact hzb.trans hvz'.symm

theorem ident_not_F7Free {H K : Finset (Finset α)} (hH : MinCounter H) (hK : InA K)
    (hKc : ncomp K = 1) (hm : K.card < H.card) (hphi : phi K ≤ 1) {b₁ b₂ p q r s : α}
    (hg₁ : ({b₁, p, q} : Finset α) ∈ K) (hg₂ : ({b₂, r, s} : Finset α) ∈ K)
    (hP₁ : ∀ e ∈ K, b₁ ∈ e → e = {b₁, p, q}) (hP₂ : ∀ e ∈ K, b₂ ∈ e → e = {b₂, r, s})
    (hdisj : Disjoint ({b₁, p, q} : Finset α) {b₂, r, s}) (hI : Incomp K b₁ b₂) :
    ¬ F7Free (insert {r, s, b₁} (insert {p, q, b₁} (del K {b₁, b₂}))) := by
  intro hfree
  have hL := hK.1
  obtain ⟨hb₁p, hb₁q, hpq⟩ := triple_ne hL hg₁
  obtain ⟨-, -, hrs⟩ := triple_ne hL hg₂
  have d₁ := Finset.disjoint_left.mp hdisj (show b₁ ∈ ({b₁, p, q} : Finset α) by simp)
  have d₂ := Finset.disjoint_left.mp hdisj (show p ∈ ({b₁, p, q} : Finset α) by simp)
  have d₃ := Finset.disjoint_left.mp hdisj (show q ∈ ({b₁, p, q} : Finset α) by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at d₁ d₂ d₃
  have hsub₀ : del K {b₁, b₂} ⊆ K := Finset.filter_subset _ _
  have hK₀ : IsL3 (del K {b₁, b₂}) := (InA.mono hK hsub₀).1
  have hw : ∀ e ∈ del K {b₁, b₂}, b₁ ∉ e := fun e he hb =>
    Finset.disjoint_left.mp (Finset.mem_filter.mp he).2 hb (by simp)
  have hw₂ : ∀ e ∈ del K {b₁, b₂}, b₂ ∉ e := fun e he hb =>
    Finset.disjoint_left.mp (Finset.mem_filter.mp he).2 hb (by simp)
  -- p, q (and r, s) have no common edge in K - {b₁, b₂}: their common edge contains b₁ (b₂)
  have hpqK : ∀ e ∈ del K {b₁, b₂}, ¬ (p ∈ e ∧ q ∈ e) := by
    rintro e he ⟨hpe, hqe⟩
    have h' := eq_of_two_common hL (hsub₀ he) hg₁ hpq hpe hqe (by simp) (by simp)
    exact hw e he (by rw [h']; simp)
  have hrsK : ∀ e ∈ del K {b₁, b₂}, ¬ (r ∈ e ∧ s ∈ e) := by
    rintro e he ⟨hre, hse⟩
    have h' := eq_of_two_common hL (hsub₀ he) hg₂ hrs hre hse (by simp) (by simp)
    exact hw₂ e he (by rw [h']; simp)
  have hL' := join_isL3' hK₀ hw hpq hrs (Ne.symm hb₁p) (Ne.symm hb₁q) (Ne.symm d₁.2.1)
    (Ne.symm d₁.2.2) d₂.2.1 d₂.2.2 d₃.2.1 d₃.2.2 hpqK hrsK
  have ht := ident_tau (InA.edges_nonempty hK) hP₁ hP₂ hI
  have hn := ident_verts hL hg₁ hg₂ hdisj
  have hc := ident_ncomp hKc hg₁ hP₁ hP₂
  have hcard := ident_card hg₁ hg₂ hdisj
  -- one vertex fewer, no more edges, connected, τ not smaller: φ drops by 3
  have h0 := hH.2.2 _ ⟨hL', hfree⟩ (by omega)
  unfold phi at h0 hphi
  omega

theorem IdentCfg.edges_ne {H K : Finset (Finset α)} (hL : IsL3 H)
    {u a₁ b₁ a₂ b₂ a₃ b₃ x x' y₁ y₂ s₁ s₂ : α}
    (c : IdentCfg H K u a₁ b₁ a₂ b₂ a₃ b₃ x x' y₁ y₂ s₁ s₂) :
    ({b₁, x, x'} : Finset α) ≠ {x, y₁, s₁} ∧ ({b₁, x, x'} : Finset α) ≠ {x, y₂, s₂} ∧
      ({x, y₁, s₁} : Finset α) ≠ {x, y₂, s₂} ∧ ({b₁, x, x'} : Finset α) ≠ {x', s₁, s₂} ∧
      ({b₂, y₁, y₂} : Finset α) ≠ {x, y₁, s₁} ∧ ({b₂, y₁, y₂} : Finset α) ≠ {x, y₂, s₂} ∧
      ({x, y₁, s₁} : Finset α) ≠ {x', s₁, s₂} ∧ ({x, y₂, s₂} : Finset α) ≠ {x', s₁, s₂} := by
  obtain ⟨hty, hg₁, hg₂, -, -, -, hdisj, hs₁₁, hs₁₂, hs₂₁, hs₂₂, -, -, -⟩ := c
  obtain ⟨-, hKH⟩ := TypeII.sub hty
  obtain ⟨hb₁x, hb₁x', hxx'⟩ := triple_ne hL (hKH hg₁)
  obtain ⟨hb₂y₁, hb₂y₂, hy₁y₂⟩ := triple_ne hL (hKH hg₂)
  have dx := Finset.disjoint_left.mp hdisj (show x ∈ ({b₁, x, x'} : Finset α) by simp)
  have db₁ := Finset.disjoint_left.mp hdisj (show b₁ ∈ ({b₁, x, x'} : Finset α) by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at dx db₁ hs₁₁ hs₁₂ hs₂₁ hs₂₂
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ne_of_mem_not_mem (y := b₁) (by simp) ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hb₁x, db₁.2.1, Ne.symm hs₁₁.1⟩
  · refine ne_of_mem_not_mem (y := b₁) (by simp) ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hb₁x, db₁.2.2, Ne.symm hs₂₁.1⟩
  · refine ne_of_mem_not_mem (y := y₁) (by simp) ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm dx.2.1, hy₁y₂, Ne.symm hs₂₂.2.1⟩
  · refine ne_of_mem_not_mem (y := b₁) (by simp) ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hb₁x', Ne.symm hs₁₁.1, Ne.symm hs₂₁.1⟩
  · refine ne_of_mem_not_mem (y := b₂) (by simp) ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm dx.1, hb₂y₁, Ne.symm hs₁₂.1⟩
  · refine ne_of_mem_not_mem (y := b₂) (by simp) ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm dx.1, hb₂y₂, Ne.symm hs₂₂.1⟩
  · refine ne_of_mem_not_mem (y := x) (by simp) ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hxx', Ne.symm hs₁₁.2.1, Ne.symm hs₂₁.2.1⟩
  · refine ne_of_mem_not_mem (y := x) (by simp) ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hxx', Ne.symm hs₁₁.2.1, Ne.symm hs₂₁.2.1⟩

theorem ident_deg [Infinite α] {H K : Finset (Finset α)} (hH : MinCounter H)
    {u a₁ b₁ a₂ b₂ a₃ b₃ x x' y₁ y₂ s₁ s₂ : α}
    (c : IdentCfg H K u a₁ b₁ a₂ b₂ a₃ b₃ x x' y₁ y₂ s₁ s₂) :
    deg H x = 3 ∧ deg H x' = 2 ∧ deg H y₁ = 2 ∧ deg H y₂ = 2 ∧ deg H s₁ = 2 ∧ deg H s₂ = 2 := by
  have hL := hH.1.1
  obtain ⟨n₁, n₂, n₃, -⟩ := c.edges_ne hL
  obtain ⟨hty, hg₁, -, hE₁, hE₂, -, hdisj, hs₁₁, -, hs₂₁, -, -, -, -⟩ := c
  obtain ⟨-, hKH⟩ := TypeII.sub hty
  obtain ⟨-, -, hxx'⟩ := triple_ne hL (hKH hg₁)
  have dx := Finset.disjoint_left.mp hdisj (show x ∈ ({b₁, x, x'} : Finset α) by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at dx hs₁₁ hs₂₁
  have hx3 : deg H x = 3 := le_antisymm (lemma5 hH x)
    (three_le_deg (hKH hg₁) (hKH hE₁) (hKH hE₂) (by simp) (by simp) (by simp) n₁ n₂ n₃)
  -- by Step 8.1 at x, the neighbours of x have degree 2
  refine ⟨hx3, ?_, ?_, ?_, ?_, ?_⟩
  · exact nbr_deg2 hH hx3 (mem_nbrs.mpr ⟨Ne.symm hxx', _, hKH hg₁, by simp, by simp⟩)
  · exact nbr_deg2 hH hx3 (mem_nbrs.mpr ⟨Ne.symm dx.2.1, _, hKH hE₁, by simp, by simp⟩)
  · exact nbr_deg2 hH hx3 (mem_nbrs.mpr ⟨Ne.symm dx.2.2, _, hKH hE₂, by simp, by simp⟩)
  · exact nbr_deg2 hH hx3 (mem_nbrs.mpr ⟨hs₁₁.2.1, _, hKH hE₁, by simp, by simp⟩)
  · exact nbr_deg2 hH hx3 (mem_nbrs.mpr ⟨hs₂₁.2.1, _, hKH hE₂, by simp, by simp⟩)

theorem ident_eq [Infinite α] {H K : Finset (Finset α)} (hH : MinCounter H)
    {u a₁ b₁ a₂ b₂ a₃ b₃ x x' y₁ y₂ s₁ s₂ : α}
    (c : IdentCfg H K u a₁ b₁ a₂ b₂ a₃ b₃ x x' y₁ y₂ s₁ s₂) :
    ({{b₁, x, x'}, {b₂, y₁, y₂}, {x, y₁, s₁}, {x, y₂, s₂}, {x', s₁, s₂}} : Finset (Finset α)) = K := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈⟩ := c.edges_ne hH.1.1
  obtain ⟨dx, dx', dy₁, dy₂, ds₁, ds₂⟩ := ident_deg hH c
  have U₁ := TypeII.uniq₁ hH c.ty
  have U₂ := TypeII.uniq₁ hH (TypeII.swap12 c.ty)
  obtain ⟨hty, hg₁, hg₂, hE₁, hE₂, hE₃, -, -, -, -, -, -, -, -⟩ := c
  obtain ⟨-, hKH⟩ := TypeII.sub hty
  obtain ⟨-, hcs, -⟩ := hty
  -- K is connected and every edge of K meeting the eight vertices is one of the five
  exact m14aux28_main hKH (InA.edges_nonempty hcs.inA) hcs.conn hg₁ hg₂ hE₁ hE₂ hE₃ U₁ U₂ dx dx' dy₁ dy₂ ds₁ ds₂ n₁ n₂ n₃ n₄ n₅ n₆ n₇ n₈

theorem ident_final [Infinite α] {H K : Finset (Finset α)} (hH : MinCounter H)
    {u a₁ b₁ a₂ b₂ a₃ b₃ x x' y₁ y₂ s₁ s₂ : α}
    (c : IdentCfg H K u a₁ b₁ a₂ b₂ a₃ b₃ x x' y₁ y₂ s₁ s₂) : False := by
  have heq := ident_eq hH c
  obtain ⟨-, -, -, -, -, -, n₇, n₈⟩ := c.edges_ne hH.1.1
  have U₃ := TypeII.uniq₁ hH (TypeII.swap12 (TypeII.swap23 c.ty))
  obtain ⟨hty, -, -, hE₁, hE₂, hE₃, -, -, -, -, -, -, hb₃₁, hb₃₂⟩ := c
  obtain ⟨-, -, -, -, -, hb₃K, -⟩ := hty
  -- b₃ is a vertex of K, so it lies on one of the five edges, but on neither g₁ nor g₂;
  -- s₁ and s₂ lie on two edges of K, while b₃ lies on only one
  rw [← heq] at hb₃K
  obtain ⟨f, hf, hb₃f⟩ := mem_verts_iff_exists.mp hb₃K
  simp only [Finset.mem_insert, Finset.mem_singleton] at hf
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb₃₁ hb₃₂
  have hS₁ (hs : b₃ = s₁) : False :=
    n₇ (U₃ _ hE₁ _ hE₃ (by rw [hs]; simp) (by rw [hs]; simp))
  have hS₂ (hs : b₃ = s₂) : False :=
    n₈ (U₃ _ hE₂ _ hE₃ (by rw [hs]; simp) (by rw [hs]; simp))
  rcases hf with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb₃f
  · rcases hb₃f with h | h | h
    · exact hb₃₁.1 h
    · exact hb₃₁.2.1 h
    · exact hb₃₁.2.2 h
  · rcases hb₃f with h | h | h
    · exact hb₃₂.1 h
    · exact hb₃₂.2.1 h
    · exact hb₃₂.2.2 h
  · rcases hb₃f with h | h | h
    · exact hb₃₁.2.1 h
    · exact hb₃₂.2.1 h
    · exact hS₁ h
  · rcases hb₃f with h | h | h
    · exact hb₃₁.2.1 h
    · exact hb₃₂.2.2 h
    · exact hS₂ h
  · rcases hb₃f with h | h | h
    · exact hb₃₁.2.2 h
    · exact hS₁ h
    · exact hS₂ h

theorem case8disj [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H)
    {u a₁ b₁ a₂ b₂ a₃ b₃ : α} {K : Finset (Finset α)} (h : TypeII H u a₁ b₁ a₂ b₂ a₃ b₃ K)
    {p q r s : α} (hg₁ : ({b₁, p, q} : Finset α) ∈ K) (hg₂ : ({b₂, r, s} : Finset α) ∈ K)
    (hdisj : Disjoint ({b₁, p, q} : Finset α) {b₂, r, s})
    (hb₃₁ : b₃ ∉ ({b₁, p, q} : Finset α)) (hb₃₂ : b₃ ∉ ({b₂, r, s} : Finset α)) : False := by
  have U₁ := TypeII.uniq₁ hH h
  have U₂ := TypeII.uniq₁ hH (TypeII.swap12 h)
  have h' := h
  obtain ⟨-, hcs, -, -, -, -, i₁₂, -, -⟩ := h'
  have hP₁ : ∀ e ∈ K, b₁ ∈ e → e = {b₁, p, q} := fun e he hb => U₁ e he _ hg₁ hb (by simp)
  have hP₂ : ∀ e ∈ K, b₂ ∈ e → e = {b₂, r, s} := fun e he hb => U₂ e he _ hg₂ hb (by simp)
  have hphi : phi K ≤ 1 := (hcs.isLight hH).2
  have hm : K.card < H.card := by have := hcs.card_eq; omega
  -- identify b₂ with b₁: the result is not F₇-free
  have hnot := ident_not_F7Free hH hcs.inA hcs.conn hm hphi hg₁ hg₂ hP₁ hP₂ hdisj i₁₂
  have hsub : del K {b₁, b₂} ⊆ K := Finset.filter_subset _ _
  have hF₀ : F7Free (del K {b₁, b₂}) := (InA.mono hcs.inA hsub).2
  have hw : b₁ ∉ verts (del K {b₁, b₂}) := by
    intro hb
    obtain ⟨e, he, hbe⟩ := mem_verts_iff_exists.mp hb
    exact Finset.disjoint_left.mp (Finset.mem_filter.mp he).2 hbe (by simp)
  have hw₂ : b₂ ∉ verts (del K {b₁, b₂}) := by
    intro hb
    obtain ⟨e, he, hbe⟩ := mem_verts_iff_exists.mp hb
    exact Finset.disjoint_left.mp (Finset.mem_filter.mp he).2 hbe (by simp)
  rcases gadget_cases hF₀ hw hnot with
    ⟨x, x', s₁, s₂, hxx, hA, hB, hC, n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉⟩ |
    ⟨x, x', s₁, s₂, hxx, hA, hB, hC, n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉⟩
  · -- the centre lies on the edge of b₂: the configuration with b₁ and b₂ exchanged
    have hs₁ : s₁ ∈ verts (del K {b₁, b₂}) := mem_verts_of_mem hA (by simp)
    have hs₂ : s₂ ∈ verts (del K {b₁, b₂}) := mem_verts_of_mem hB (by simp)
    have hxe : ({b₂, x, x'} : Finset α) = {b₂, r, s} := by
      rcases hxx with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂]
      exact tri_eq_of_perm (fun _ => or_congr Iff.rfl or_comm)
    have k₁ : ({b₂, x, x'} : Finset α) ∈ K := by rw [hxe]; exact hg₂
    have k₂ : Disjoint ({b₂, x, x'} : Finset α) {b₁, p, q} := by rw [hxe]; exact hdisj.symm
    have k₃ : s₁ ∉ ({b₂, x, x'} : Finset α) := by
      rw [hxe]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h'' => hw₂ (by rwa [h''] at hs₁), n₆, n₇⟩
    have k₄ : s₁ ∉ ({b₁, p, q} : Finset α) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h'' => hw (by rwa [h''] at hs₁), n₁, n₂⟩
    have k₅ : s₂ ∉ ({b₂, x, x'} : Finset α) := by
      rw [hxe]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h'' => hw₂ (by rwa [h''] at hs₂), n₈, n₉⟩
    have k₆ : s₂ ∉ ({b₁, p, q} : Finset α) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h'' => hw (by rwa [h''] at hs₂), n₃, n₄⟩
    have k₇ : b₃ ∉ ({b₂, x, x'} : Finset α) := by rw [hxe]; exact hb₃₂
    have c : IdentCfg H K u a₂ b₂ a₁ b₁ a₃ b₃ x x' p q s₁ s₂ :=
      ⟨TypeII.swap12 h, k₁, hg₁, hsub hA, hsub hB, hsub hC, k₂, k₃, k₄, k₅, k₆, n₅, k₇, hb₃₁⟩
    exact ident_final hH c
  · -- the centre lies on the edge of b₁
    have hs₁ : s₁ ∈ verts (del K {b₁, b₂}) := mem_verts_of_mem hA (by simp)
    have hs₂ : s₂ ∈ verts (del K {b₁, b₂}) := mem_verts_of_mem hB (by simp)
    have hxe : ({b₁, x, x'} : Finset α) = {b₁, p, q} := by
      rcases hxx with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂]
      exact tri_eq_of_perm (fun _ => or_congr Iff.rfl or_comm)
    have k₁ : ({b₁, x, x'} : Finset α) ∈ K := by rw [hxe]; exact hg₁
    have k₂ : Disjoint ({b₁, x, x'} : Finset α) {b₂, r, s} := by rw [hxe]; exact hdisj
    have k₃ : s₁ ∉ ({b₁, x, x'} : Finset α) := by
      rw [hxe]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h'' => hw (by rwa [h''] at hs₁), n₁, n₂⟩
    have k₄ : s₁ ∉ ({b₂, r, s} : Finset α) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h'' => hw₂ (by rwa [h''] at hs₁), n₆, n₇⟩
    have k₅ : s₂ ∉ ({b₁, x, x'} : Finset α) := by
      rw [hxe]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h'' => hw (by rwa [h''] at hs₂), n₃, n₄⟩
    have k₆ : s₂ ∉ ({b₂, r, s} : Finset α) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h'' => hw₂ (by rwa [h''] at hs₂), n₈, n₉⟩
    have k₇ : b₃ ∉ ({b₁, x, x'} : Finset α) := by rw [hxe]; exact hb₃₁
    have c : IdentCfg H K u a₁ b₁ a₂ b₂ a₃ b₃ x x' r s s₁ s₂ :=
      ⟨h, k₁, hg₂, hsub hA, hsub hB, hsub hC, k₂, k₃, k₄, k₅, k₆, n₅, k₇, hb₃₂⟩
    exact ident_final hH c

theorem case8B_meet [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H)
    {u a₁ b₁ a₂ b₂ a₃ b₃ : α} {K : Finset (Finset α)} (h : TypeII H u a₁ b₁ a₂ b₂ a₃ b₃ K)
    {g₁ g₂ g₃ : Finset α} (hg₁ : g₁ ∈ K) (hg₂ : g₂ ∈ K) (hg₃ : g₃ ∈ K) (hb₁ : b₁ ∈ g₁)
    (hb₂ : b₂ ∈ g₂) (hb₃ : b₃ ∈ g₃) (h₁₂ : b₂ ∉ g₁) (h₁₃ : b₃ ∉ g₁) (h₂₃ : b₃ ∉ g₂)
    {t₁ t₂ t₃ : α} (ht₃ : t₃ ∈ g₁ ∧ t₃ ∈ g₂) (ht₂ : t₂ ∈ g₁ ∧ t₂ ∈ g₃)
    (ht₁ : t₁ ∈ g₂ ∧ t₁ ∈ g₃) : False := by
  have hL := hH.1.1
  have U₁ := TypeII.uniq₁ hH h
  have U₂ := TypeII.uniq₁ hH (TypeII.swap12 h)
  obtain ⟨-, hKH⟩ := TypeII.sub h
  have hb₁₂ : b₁ ∉ g₂ := fun h' => h₁₂ (U₁ _ hg₁ _ hg₂ hb₁ h' ▸ hb₂)
  have hb₁₃ : b₁ ∉ g₃ := fun h' => h₁₃ (U₁ _ hg₁ _ hg₃ hb₁ h' ▸ hb₃)
  have hb₂₃ : b₂ ∉ g₃ := fun h' => h₂₃ (U₂ _ hg₂ _ hg₃ hb₂ h' ▸ hb₃)
  have e₁₂ : g₁ ≠ g₂ := ne_of_mem_not_mem hb₁ hb₁₂
  have e₁₃ : g₁ ≠ g₃ := ne_of_mem_not_mem hb₁ hb₁₃
  have e₂₃ : g₂ ≠ g₃ := ne_of_mem_not_mem hb₂ hb₂₃
  -- a point on all three edges: the star
  by_cases s₃ : t₃ ∈ g₃
  · exact case8star hH h hg₁ hg₂ hg₃ hb₁ hb₂ hb₃ e₁₂ e₁₃ e₂₃ ht₃.1 ht₃.2 s₃
  by_cases s₂ : t₂ ∈ g₂
  · exact case8star hH h hg₁ hg₂ hg₃ hb₁ hb₂ hb₃ e₁₂ e₁₃ e₂₃ ht₂.1 s₂ ht₂.2
  by_cases s₁ : t₁ ∈ g₁
  · exact case8star hH h hg₁ hg₂ hg₃ hb₁ hb₂ hb₃ e₁₂ e₁₃ e₂₃ s₁ ht₁.1 ht₁.2
  -- otherwise the triangle
  have q₁ : ({b₁, t₂, t₃} : Finset α) = g₁ := tri_eq_of_subset (hL.card3 _ (hKH hg₁)) hb₁ ht₂.1
    ht₃.1 (fun h' => hb₁₃ (h' ▸ ht₂.2)) (fun h' => hb₁₂ (h' ▸ ht₃.2))
    (fun h' => s₃ (h' ▸ ht₂.2))
  have q₂ : ({b₂, t₃, t₁} : Finset α) = g₂ := tri_eq_of_subset (hL.card3 _ (hKH hg₂)) hb₂ ht₃.2
    ht₁.1 (fun h' => h₁₂ (h' ▸ ht₃.1)) (fun h' => hb₂₃ (h' ▸ ht₁.2))
    (fun h' => s₃ (h' ▸ ht₁.2))
  have q₃ : ({b₃, t₁, t₂} : Finset α) = g₃ := tri_eq_of_subset (hL.card3 _ (hKH hg₃)) hb₃ ht₁.2
    ht₂.2 (fun h' => h₂₃ (h' ▸ ht₁.1)) (fun h' => h₁₃ (h' ▸ ht₂.1))
    (fun h' => s₂ (h' ▸ ht₁.1))
  have k₁ : ({b₁, t₂, t₃} : Finset α) ∈ K := by rw [q₁]; exact hg₁
  have k₂ : ({b₂, t₃, t₁} : Finset α) ∈ K := by rw [q₂]; exact hg₂
  have k₃ : ({b₃, t₁, t₂} : Finset α) ∈ K := by rw [q₃]; exact hg₃
  have k₄ : t₁ ∉ ({b₁, t₂, t₃} : Finset α) := by rw [q₁]; exact s₁
  have k₅ : t₂ ∉ ({b₂, t₃, t₁} : Finset α) := by rw [q₂]; exact s₂
  have k₆ : t₃ ∉ ({b₃, t₁, t₂} : Finset α) := by rw [q₃]; exact s₃
  exact case8tri hH (⟨h, k₁, k₂, k₃, k₄, k₅, k₆⟩ : TriCfg H K u a₁ b₁ a₂ b₂ a₃ b₃ t₁ t₂ t₃)

theorem case8B [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H)
    {u a₁ b₁ a₂ b₂ a₃ b₃ : α} {K : Finset (Finset α)} (h : TypeII H u a₁ b₁ a₂ b₂ a₃ b₃ K)
    {g₁ g₂ g₃ : Finset α} (hg₁ : g₁ ∈ K) (hg₂ : g₂ ∈ K) (hg₃ : g₃ ∈ K) (hb₁ : b₁ ∈ g₁)
    (hb₂ : b₂ ∈ g₂) (hb₃ : b₃ ∈ g₃) (h₁₂ : b₂ ∉ g₁) (h₁₃ : b₃ ∉ g₁) (h₂₃ : b₃ ∉ g₂) : False := by
  have hL := hH.1.1
  have U₁ := TypeII.uniq₁ hH h
  have U₂ := TypeII.uniq₁ hH (TypeII.swap12 h)
  obtain ⟨-, hKH⟩ := TypeII.sub h
  have hb₁₂ : b₁ ∉ g₂ := fun h' => h₁₂ (U₁ _ hg₁ _ hg₂ hb₁ h' ▸ hb₂)
  have hb₁₃ : b₁ ∉ g₃ := fun h' => h₁₃ (U₁ _ hg₁ _ hg₃ hb₁ h' ▸ hb₃)
  have hb₂₃ : b₂ ∉ g₃ := fun h' => h₂₃ (U₂ _ hg₂ _ hg₃ hb₂ h' ▸ hb₃)
  -- if two of the edges are disjoint, identify their b's (`case8disj`)
  by_cases d₁₂ : Disjoint g₁ g₂
  · obtain ⟨p, q, -, -, -, rfl⟩ := exists_eq_triple (hL.card3 _ (hKH hg₁)) hb₁
    obtain ⟨r, s, -, -, -, rfl⟩ := exists_eq_triple (hL.card3 _ (hKH hg₂)) hb₂
    exact case8disj hH h hg₁ hg₂ d₁₂ h₁₃ h₂₃
  by_cases d₁₃ : Disjoint g₁ g₃
  · obtain ⟨p, q, -, -, -, rfl⟩ := exists_eq_triple (hL.card3 _ (hKH hg₁)) hb₁
    obtain ⟨r, s, -, -, -, rfl⟩ := exists_eq_triple (hL.card3 _ (hKH hg₃)) hb₃
    exact case8disj hH (TypeII.swap23 h) hg₁ hg₃ d₁₃ h₁₂ hb₂₃
  by_cases d₂₃ : Disjoint g₂ g₃
  · obtain ⟨p, q, -, -, -, rfl⟩ := exists_eq_triple (hL.card3 _ (hKH hg₂)) hb₂
    obtain ⟨r, s, -, -, -, rfl⟩ := exists_eq_triple (hL.card3 _ (hKH hg₃)) hb₃
    exact case8disj hH (TypeII.swap23 (TypeII.swap12 h)) hg₂ hg₃ d₂₃ hb₁₂ hb₁₃
  -- otherwise the three edges meet pairwise
  obtain ⟨t₃, ht₃₁, ht₃₂⟩ := Finset.not_disjoint_iff.mp d₁₂
  obtain ⟨t₂, ht₂₁, ht₂₃⟩ := Finset.not_disjoint_iff.mp d₁₃
  obtain ⟨t₁, ht₁₂, ht₁₃⟩ := Finset.not_disjoint_iff.mp d₂₃
  exact case8B_meet hH h hg₁ hg₂ hg₃ hb₁ hb₂ hb₃ h₁₂ h₁₃ h₂₃ ⟨ht₃₁, ht₃₂⟩ ⟨ht₂₁, ht₂₃⟩
    ⟨ht₁₂, ht₁₃⟩

theorem lemma8 [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H)
    {u a₁ b₁ a₂ b₂ a₃ b₃ : α} {K : Finset (Finset α)}
    (h : TypeII H u a₁ b₁ a₂ b₂ a₃ b₃ K) : False := by
  have h' := h
  obtain ⟨-, -, -, hb₁K, hb₂K, hb₃K, -⟩ := h'
  obtain ⟨g₁, hg₁, hb₁⟩ := mem_verts_iff_exists.mp hb₁K
  obtain ⟨g₂, hg₂, hb₂⟩ := mem_verts_iff_exists.mp hb₂K
  obtain ⟨g₃, hg₃, hb₃⟩ := mem_verts_iff_exists.mp hb₃K
  -- Case 8.A: two of b₁, b₂, b₃ share their edge in K
  by_cases c₁₂ : b₂ ∈ g₁
  · exact case8A hH h hg₁ hb₁ c₁₂
  by_cases c₁₃ : b₃ ∈ g₁
  · exact case8A hH (TypeII.swap23 h) hg₁ hb₁ c₁₃
  by_cases c₂₃ : b₃ ∈ g₂
  · exact case8A hH (TypeII.swap23 (TypeII.swap12 h)) hg₂ hb₂ c₂₃
  -- Case 8.B: three different edges
  exact case8B hH h hg₁ hg₂ hg₃ hb₁ hb₂ hb₃ c₁₂ c₁₃ c₂₃

-- Lemma 9 and Theorem 1 (round M12)

/-- `M` is a matching of the line graph of `H`, given by vertices of degree 2: each vertex of `M`
lies on exactly two edges, and no edge contains two vertices of `M`. -/
def IsMatching (H : Finset (Finset α)) (M : Finset α) : Prop :=
  (∀ v ∈ M, deg H v = 2) ∧ ∀ e ∈ H, (e ∩ M).card ≤ 1

/-- A matching of maximum size. -/
def IsMaxMatching (H : Finset (Finset α)) (M : Finset α) : Prop :=
  IsMatching H M ∧ ∀ M' : Finset α, IsMatching H M' → M'.card ≤ M.card

/-- The edges of `H` that contain no vertex of `M`. -/
def missed (H : Finset (Finset α)) (M : Finset α) : Finset (Finset α) :=
  H.filter (fun e => Disjoint e M)

/-- The line graph of `H`: two different edges of `H` are adjacent when they meet. -/
def lineGraph (H : Finset (Finset α)) : SimpleGraph (Finset α) :=
  SimpleGraph.fromRel (fun f g => f ∈ H ∧ g ∈ H ∧ ¬ Disjoint f g)

theorem lineGraph_adj {H : Finset (Finset α)} {f g : Finset α} :
    (lineGraph H).Adj f g ↔ f ≠ g ∧ f ∈ H ∧ g ∈ H ∧ ¬ Disjoint f g := by
  unfold lineGraph
  rw [SimpleGraph.fromRel_adj]
  cases (inferInstance : Decidable (f = g)) with
  | isTrue heq => simp [heq]
  | isFalse hne =>
    constructor
    · rintro ⟨_, h | h⟩
      · exact ⟨hne, h⟩
      · exact ⟨hne, h.2.1, h.1, fun hd => h.2.2 hd.symm⟩
    · rintro ⟨_, h⟩
      exact ⟨hne, Or.inl h⟩

theorem deg_mono {E F : Finset (Finset α)} (h : E ⊆ F) (v : α) : deg E v ≤ deg F v := by
  unfold deg
  exact Finset.card_le_card (Finset.filter_subset_filter _ h)

theorem deg_erase_add_one {H : Finset (Finset α)} {f : Finset α} (hf : f ∈ H) {v : α}
    (hv : v ∈ f) : deg (H.erase f) v + 1 = deg H v := by
  unfold deg
  rw [Finset.filter_erase]
  exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hf, hv⟩)

theorem deg_erase_of_not_mem {H : Finset (Finset α)} {f : Finset α} {v : α} (hv : v ∉ f) :
    deg (H.erase f) v = deg H v := by
  unfold deg
  rw [Finset.filter_erase]
  apply congrArg Finset.card
  apply Finset.erase_eq_of_notMem
  intro h
  exact hv (Finset.mem_filter.mp h).2

theorem IsMatching.subset_verts {H : Finset (Finset α)} {M : Finset α} (hM : IsMatching H M) :
    M ⊆ verts H := by
  intro v hv
  have h := hM.1 v hv
  exact mem_verts_of_deg_pos (by omega)

/-- A vertex of degree 2 whose two edges are missed by `M` can be added to `M`. -/
theorem IsMatching.insert {H : Finset (Finset α)} {M : Finset α} (hM : IsMatching H M) {v : α}
    (hv : deg H v = 2) (hfree : ∀ e ∈ H, v ∈ e → Disjoint e M) : IsMatching H (insert v M) := by
  refine ⟨fun x hx => ?_, fun e he => ?_⟩
  · rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hv
    · exact hM.1 x hx
  · by_cases hve : v ∈ e
    · have hd := hfree e he hve
      have hsub : e ∩ Insert.insert v M ⊆ {v} := by
        intro x hx
        obtain ⟨hxe, hxM⟩ := Finset.mem_inter.mp hx
        rcases Finset.mem_insert.mp hxM with rfl | hxM
        · exact Finset.mem_singleton_self _
        · exact absurd hxM (Finset.disjoint_left.mp hd hxe)
      exact (Finset.card_le_card hsub).trans (Finset.card_singleton v).le
    · have hsub : e ∩ Insert.insert v M ⊆ e ∩ M := by
        intro x hx
        obtain ⟨hxe, hxM⟩ := Finset.mem_inter.mp hx
        rcases Finset.mem_insert.mp hxM with rfl | hxM
        · exact absurd hxe hve
        · exact Finset.mem_inter.mpr ⟨hxe, hxM⟩
      exact (Finset.card_le_card hsub).trans (hM.2 e he)

/-- Each vertex of a matching covers two edges, and different vertices cover different edges. -/
theorem card_missed_add {H : Finset (Finset α)} {M : Finset α} (hM : IsMatching H M) :
    (missed H M).card + 2 * M.card = H.card := by
  classical
  have hcov : H.filter (fun e => ¬ Disjoint e M) = M.biUnion (fun v => H.filter (v ∈ ·)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.not_disjoint_iff]
    constructor
    · rintro ⟨he, v, hve, hvM⟩
      exact ⟨v, hvM, he, hve⟩
    · rintro ⟨v, hvM, he, hve⟩
      exact ⟨he, v, hve, hvM⟩
  have hdisj : ∀ v ∈ M, ∀ v' ∈ M, v ≠ v' →
      Disjoint (H.filter (v ∈ ·)) (H.filter (v' ∈ ·)) := by
    intro v hv v' hv' hne
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨heH, hve⟩ := Finset.mem_filter.mp he
    obtain ⟨-, hv'e⟩ := Finset.mem_filter.mp he'
    have h2 : ({v, v'} : Finset α) ⊆ e ∩ M := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hve, hv⟩
      · exact Finset.mem_inter.mpr ⟨hv'e, hv'⟩
    have h3 := Finset.card_le_card h2
    rw [Finset.card_pair hne] at h3
    have h4 := hM.2 e heH
    omega
  have hcard : (H.filter (fun e => ¬ Disjoint e M)).card = 2 * M.card := by
    rw [hcov, Finset.card_biUnion hdisj]
    have hsum : ∀ v ∈ M, (H.filter (v ∈ ·)).card = 2 := fun v hv => hM.1 v hv
    rw [Finset.sum_congr rfl hsum, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsplit : missed H M ∪ H.filter (fun e => ¬ Disjoint e M) = H := by
    ext e
    by_cases hd : Disjoint e M <;> simp [missed, hd]
  have hsep : Disjoint (missed H M) (H.filter (fun e => ¬ Disjoint e M)) := by
    rw [Finset.disjoint_left]
    intro e he he'
    exact (Finset.mem_filter.mp he').2 (Finset.mem_filter.mp he).2
  rw [← hcard, ← Finset.card_union_of_disjoint hsep, hsplit]

theorem exists_maxMatching (H : Finset (Finset α)) : ∃ M : Finset α, IsMaxMatching H M := by
  classical
  let S := (verts H).powerset.filter (IsMatching H)
  have h0 : IsMatching H ∅ := ⟨fun v hv => by simp at hv, fun e _ => by simp⟩
  have hS : S.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, h0⟩⟩
  obtain ⟨M, hMS, hmax⟩ := Finset.exists_max_image S Finset.card hS
  obtain ⟨-, hM⟩ := Finset.mem_filter.mp hMS
  exact ⟨M, hM, fun M' hM' => hmax M' (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (IsMatching.subset_verts hM'), hM'⟩)⟩

/-- Step 9.1, first half: a matching `M` and one more vertex for each missed edge cover `H`. -/
theorem tau_add_card_le {H : Finset (Finset α)} (hne : ∀ e ∈ H, e.Nonempty) {M : Finset α}
    (hM : IsMatching H M) : tau H + M.card ≤ H.card := by
  classical
  by_cases hH : H = ∅
  · have h := card_missed_add hM
    rw [hH, Finset.card_empty] at h ⊢
    rw [tau_empty]
    omega
  obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hH
  obtain ⟨x, -⟩ := hne e he
  let : Nonempty α := ⟨x⟩
  have hpick : ∀ e ∈ missed H M, ∃ v, v ∈ e := fun e he => hne e (Finset.mem_filter.mp he).1
  choose! pick hpick using hpick
  have hT : IsTransversal H (M ∪ (missed H M).image pick) := by
    intro e he
    by_cases hd : Disjoint e M
    · have hem : e ∈ missed H M := Finset.mem_filter.mpr ⟨he, hd⟩
      exact ⟨pick e, Finset.mem_inter.mpr ⟨hpick e hem,
        Finset.mem_union_right _ (Finset.mem_image_of_mem pick hem)⟩⟩
    · obtain ⟨v, hve, hvM⟩ := Finset.not_disjoint_iff.mp hd
      exact ⟨v, Finset.mem_inter.mpr ⟨hve, Finset.mem_union_left _ hvM⟩⟩
  have h1 := tau_le_card hT
  have h2 := Finset.card_union_le M ((missed H M).image pick)
  have h3 : ((missed H M).image pick).card ≤ (missed H M).card := Finset.card_image_le
  have h4 := card_missed_add hM
  omega

/-- Step 9.1, second half: when all degrees are at most 2, a transversal `T` gives a matching `M`
with `m ≤ |T| + |M|` (the vertices of `T` that are assigned two edges). -/
theorem exists_matching_of_transversal {H : Finset (Finset α)} (hdeg : ∀ v, deg H v ≤ 2)
    {T : Finset α} (hT : IsTransversal H T) :
    ∃ M : Finset α, IsMatching H M ∧ H.card ≤ T.card + M.card := by
  classical
  by_cases hH : H = ∅
  · refine ⟨∅, ⟨fun v hv => by simp at hv, ?_⟩, ?_⟩
    · intro e he
      simp [hH] at he
    · simp [hH]
  obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hH
  obtain ⟨x, -⟩ := hT e₀ he₀
  let : Nonempty α := ⟨x⟩
  have hpick : ∀ e ∈ H, ∃ v, v ∈ e ∩ T := fun e he => hT e he
  choose! s hs using hpick
  -- the fibre of `t`: the edges assigned to `t`
  have hfib_sub : ∀ t, H.filter (fun e => s e = t) ⊆ H.filter (t ∈ ·) := by
    intro t e he
    obtain ⟨heH, hst⟩ := Finset.mem_filter.mp he
    have hse := (Finset.mem_inter.mp (hs e heH)).1
    rw [hst] at hse
    exact Finset.mem_filter.mpr ⟨heH, hse⟩
  have hfib_le : ∀ t, (H.filter (fun e => s e = t)).card ≤ 2 := fun t =>
    (Finset.card_le_card (hfib_sub t)).trans (hdeg t)
  refine ⟨T.filter (fun t => 2 ≤ (H.filter (fun e => s e = t)).card), ⟨?_, ?_⟩, ?_⟩
  · intro t ht
    have h2 := (Finset.mem_filter.mp ht).2
    have h3 := Finset.card_le_card (hfib_sub t)
    have h4 := hdeg t
    unfold deg at h4 ⊢
    omega
  · intro e he
    by_contra hlt
    have hlt' : 1 < (e ∩ T.filter (fun t => 2 ≤ (H.filter (fun f => s f = t)).card)).card := by
      omega
    obtain ⟨t, ht, t', ht', htt'⟩ := Finset.one_lt_card.mp hlt'
    -- a vertex of `M` owns both of its edges, so `e` is assigned to `t` and to `t'`
    have own : ∀ x ∈ e ∩ T.filter (fun t => 2 ≤ (H.filter (fun f => s f = t)).card), s e = x := by
      intro x hx
      obtain ⟨hxe, hxM⟩ := Finset.mem_inter.mp hx
      have h2 := (Finset.mem_filter.mp hxM).2
      have heq : H.filter (fun e => s e = x) = H.filter (x ∈ ·) :=
        Finset.eq_of_subset_of_card_le (hfib_sub x) (by have := hdeg x; unfold deg at this; omega)
      have hmem : e ∈ H.filter (x ∈ ·) := Finset.mem_filter.mpr ⟨he, hxe⟩
      rw [← heq] at hmem
      exact (Finset.mem_filter.mp hmem).2
    exact htt' ((own t ht).symm.trans (own t' ht'))
  · have hsum : H.card = ∑ t ∈ T, (H.filter (fun e => s e = t)).card :=
      Finset.card_eq_sum_card_fiberwise (s := H) (t := T) (f := s)
        (fun e he => (Finset.mem_inter.mp (hs e he)).2)
    have hle : ∀ t ∈ T, (H.filter (fun e => s e = t)).card ≤
        1 + (if 2 ≤ (H.filter (fun e => s e = t)).card then 1 else 0) := by
      intro t _
      have := hfib_le t
      split_ifs with h <;> omega
    calc H.card = ∑ t ∈ T, (H.filter (fun e => s e = t)).card := hsum
      _ ≤ ∑ t ∈ T, (1 + (if 2 ≤ (H.filter (fun e => s e = t)).card then 1 else 0)) :=
          Finset.sum_le_sum hle
      _ = T.card + (T.filter (fun t => 2 ≤ (H.filter (fun e => s e = t)).card)).card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
          congr 1
          symm
          apply Finset.card_filter

/-- Step 9.1: `τ(H) = m − ν` when all degrees are at most 2. -/
theorem tau_add_card_maxMatching {H : Finset (Finset α)} (hne : ∀ e ∈ H, e.Nonempty)
    (hdeg : ∀ v, deg H v ≤ 2) {M : Finset α} (hM : IsMaxMatching H M) :
    tau H + M.card = H.card := by
  obtain ⟨T, hT, -⟩ := exists_tauSet hne
  obtain ⟨M', hM', hcard⟩ := exists_matching_of_transversal hdeg hT.1
  have h1 := tau_add_card_le hne hM.1
  have h2 := hM.2 M' hM'
  have h3 := hT.2
  omega

theorem IsMatching.of_erase {H : Finset (Finset α)} (hdeg : ∀ v, deg H v ≤ 2) {f : Finset α}
    (hf : f ∈ H) {M : Finset α} (hM : IsMatching (H.erase f) M) : IsMatching H M ∧ Disjoint f M := by
  have hfM : Disjoint f M := by
    rw [Finset.disjoint_left]
    intro v hvf hvM
    have h1 := deg_erase_add_one hf hvf
    have h2 := hM.1 v hvM
    have h3 := hdeg v
    omega
  refine ⟨⟨fun v hv => ?_, fun e he => ?_⟩, hfM⟩
  · have hvf : v ∉ f := fun h => Finset.disjoint_left.mp hfM h hv
    rw [← deg_erase_of_not_mem hvf]
    exact hM.1 v hv
  · by_cases hef : e = f
    · subst hef
      rw [Finset.disjoint_iff_inter_eq_empty.mp hfM]
      simp
    · exact hM.2 e (Finset.mem_erase.mpr ⟨hef, he⟩)

/-- Criticality (from Lemma 2, `τ(H − f) = τ(H) − 1`): every edge is missed by some maximum
matching. -/
theorem exists_maxMatching_missing {H : Finset (Finset α)} (hH : MinCounter H)
    (hdeg : ∀ v, deg H v ≤ 2) {f : Finset α} (hf : f ∈ H) :
    ∃ M : Finset α, IsMaxMatching H M ∧ Disjoint f M := by
  have hne := InA.edges_nonempty hH.1
  have hne' : ∀ e ∈ H.erase f, e.Nonempty := fun e he => hne e (Finset.mem_of_mem_erase he)
  have hdeg' : ∀ v, deg (H.erase f) v ≤ 2 := fun v =>
    (deg_mono (Finset.erase_subset f H) v).trans (hdeg v)
  obtain ⟨T, hT, -⟩ := exists_tauSet hne'
  obtain ⟨M', hM', hcard⟩ := exists_matching_of_transversal hdeg' hT.1
  obtain ⟨hM'H, hfM'⟩ := hM'.of_erase hdeg hf
  obtain ⟨M₀, hM₀⟩ := exists_maxMatching H
  have h1 := tau_add_card_maxMatching hne hdeg hM₀
  have h2 := MinCounter.tau_erase hH hf
  have h3 := Finset.card_erase_add_one hf
  have h4 := hT.2
  refine ⟨M', ⟨hM'H, fun M'' hM'' => ?_⟩, hfM'⟩
  have := hM₀.2 M'' hM''
  omega

theorem filter_eq_pair_of_deg_two {H : Finset (Finset α)} {v : α} (hv : deg H v = 2)
    {e f : Finset α} (he : e ∈ H) (hf : f ∈ H) (hve : v ∈ e) (hvf : v ∈ f) (hef : e ≠ f) :
    H.filter (v ∈ ·) = {e, f} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨he, hve⟩
    · exact Finset.mem_filter.mpr ⟨hf, hvf⟩
  · rw [Finset.card_pair hef]
    exact hv.le

theorem exists_other_edge {H : Finset (Finset α)} {v : α} (hv : deg H v = 2) {e : Finset α}
    (he : e ∈ H) (hve : v ∈ e) : ∃ f ∈ H, v ∈ f ∧ f ≠ e := by
  have he' : e ∈ H.filter (v ∈ ·) := Finset.mem_filter.mpr ⟨he, hve⟩
  have hcard := Finset.card_erase_add_one he'
  have hex : ((H.filter (v ∈ ·)).erase e).Nonempty := by
    rw [← Finset.card_pos]
    have h : (H.filter (v ∈ ·)).card = 2 := hv
    omega
  obtain ⟨f, hf⟩ := hex
  obtain ⟨hfe, hf⟩ := Finset.mem_erase.mp hf
  obtain ⟨hfH, hvf⟩ := Finset.mem_filter.mp hf
  exact ⟨f, hfH, hvf, hfe⟩

/-- A maximum matching does not miss two edges that meet. -/
theorem not_missed_adj {H : Finset (Finset α)} (hdeg : ∀ v, deg H v ≤ 2) {M : Finset α}
    (hM : IsMaxMatching H M) {a b : Finset α} (ha : a ∈ missed H M) (hb : b ∈ missed H M)
    (hab : (lineGraph H).Adj a b) : False := by
  obtain ⟨hne, haH, hbH, hmeet⟩ := lineGraph_adj.mp hab
  obtain ⟨v, hva, hvb⟩ := Finset.not_disjoint_iff.mp hmeet
  have hv2 : deg H v = 2 := by
    have h1 : ({a, b} : Finset (Finset α)) ⊆ H.filter (v ∈ ·) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨haH, hva⟩
      · exact Finset.mem_filter.mpr ⟨hbH, hvb⟩
    have h2 := Finset.card_le_card h1
    rw [Finset.card_pair hne] at h2
    have h3 := hdeg v
    unfold deg at h3 ⊢
    omega
  have hpair := filter_eq_pair_of_deg_two hv2 haH hbH hva hvb hne
  have hvM : v ∉ M := fun h => Finset.disjoint_left.mp (Finset.mem_filter.mp ha).2 hva h
  have hmat : IsMatching H (insert v M) := by
    apply hM.1.insert hv2
    intro e he hve
    have hmem : e ∈ H.filter (v ∈ ·) := Finset.mem_filter.mpr ⟨he, hve⟩
    rw [hpair] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact (Finset.mem_filter.mp ha).2
    · exact (Finset.mem_filter.mp hb).2
  have h := hM.2 _ hmat
  rw [Finset.card_insert_of_notMem hvM] at h
  omega

/-- Two maximum matchings miss equally many edges. If `M` misses `a, b` and `M'` covers them,
then `M'` misses at least two edges that `M` covers. -/
theorem exists_extra_missed {H : Finset (Finset α)} {M M' : Finset α} (hM : IsMaxMatching H M)
    (hM' : IsMaxMatching H M') {a b w : Finset α} (ha : a ∈ missed H M) (hb : b ∈ missed H M)
    (hab : a ≠ b) (haM' : a ∉ missed H M') (hbM' : b ∉ missed H M') (hw : w ∈ missed H M')
    (hwM : w ∉ missed H M) : ∃ y, y ∈ missed H M' ∧ y ∉ missed H M ∧ y ≠ w := by
  have hc : M.card = M'.card := le_antisymm (hM'.2 M hM.1) (hM.2 M' hM'.1)
  have h1 := card_missed_add hM.1
  have h2 := card_missed_add hM'.1
  have h3 := Finset.card_sdiff_add_card_inter (missed H M) (missed H M')
  have h4 := Finset.card_sdiff_add_card_inter (missed H M') (missed H M)
  rw [Finset.inter_comm] at h4
  have h5 : ({a, b} : Finset (Finset α)) ⊆ missed H M \ missed H M' := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_sdiff.mpr ⟨ha, haM'⟩
    · exact Finset.mem_sdiff.mpr ⟨hb, hbM'⟩
  have h6 := Finset.card_le_card h5
  rw [Finset.card_pair hab] at h6
  have hwmem : w ∈ missed H M' \ missed H M := Finset.mem_sdiff.mpr ⟨hw, hwM⟩
  have h7 := Finset.card_erase_add_one hwmem
  obtain ⟨y, hy⟩ : ((missed H M' \ missed H M).erase w).Nonempty := by
    rw [← Finset.card_pos]
    omega
  obtain ⟨hyw, hy'⟩ := Finset.mem_erase.mp hy
  obtain ⟨hy1, hy2⟩ := Finset.mem_sdiff.mp hy'
  exact ⟨y, hy1, hy2, hyw⟩

/-- The exchange step of Gallai's lemma: `y` is missed by `M'` and covered by `M` through a
vertex `v` whose other edge is `z`. `M'` covers `z` through `v'`, and `M' − v' + v` is a maximum
matching that still misses `w` and has one more vertex in common with `M`. -/
theorem exchange {H : Finset (Finset α)} {M M' : Finset α} (hM : IsMaxMatching H M)
    (hM' : IsMaxMatching H M') {y w : Finset α} (hy : y ∈ missed H M') (hyM : y ∉ missed H M)
    (hyw : y ≠ w) (hw : w ∈ missed H M') :
    ∃ M'' : Finset α, IsMaxMatching H M'' ∧ Disjoint w M'' ∧
      (M ∩ M'').card = (M ∩ M').card + 1 := by
  obtain ⟨hyH, hyM'⟩ := Finset.mem_filter.mp hy
  obtain ⟨hwH, hwM'⟩ := Finset.mem_filter.mp hw
  have hyM2 : ¬ Disjoint y M := fun h => hyM (Finset.mem_filter.mpr ⟨hyH, h⟩)
  obtain ⟨v, hvy, hvM⟩ := Finset.not_disjoint_iff.mp hyM2
  have hv2 : deg H v = 2 := hM.1.1 v hvM
  have hvM' : v ∉ M' := fun h => Finset.disjoint_left.mp hyM' hvy h
  obtain ⟨z, hzH, hvz, hzy⟩ := exists_other_edge hv2 hyH hvy
  have hpair := filter_eq_pair_of_deg_two hv2 hyH hzH hvy hvz (Ne.symm hzy)
  -- `M'` covers `z`, otherwise `M' + v` would be a larger matching
  have hzM' : ¬ Disjoint z M' := by
    intro hd
    have hmat : IsMatching H (insert v M') := by
      apply hM'.1.insert hv2
      intro e he hve
      have hmem : e ∈ H.filter (v ∈ ·) := Finset.mem_filter.mpr ⟨he, hve⟩
      rw [hpair] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact hyM'
      · exact hd
    have h := hM'.2 _ hmat
    rw [Finset.card_insert_of_notMem hvM'] at h
    omega
  obtain ⟨v', hv'z, hv'M'⟩ := Finset.not_disjoint_iff.mp hzM'
  have hvv' : v ≠ v' := fun h => hvM' (h ▸ hv'M')
  have hv'M : v' ∉ M := by
    intro h
    have hsub : ({v, v'} : Finset α) ⊆ z ∩ M := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hvz, hvM⟩
      · exact Finset.mem_inter.mpr ⟨hv'z, h⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_pair hvv'] at h1
    have h2 := hM.1.2 z hzH
    omega
  have hzM'1 : ∀ x ∈ z, x ∈ M' → x = v' := by
    intro x hxz hxM'
    by_contra hne
    have hsub : ({x, v'} : Finset α) ⊆ z ∩ M' := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hxz, hxM'⟩
      · exact Finset.mem_inter.mpr ⟨hv'z, hv'M'⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at h1
    have h2 := hM'.1.2 z hzH
    omega
  have hvM'' : v ∉ M'.erase v' := fun h => hvM' (Finset.mem_of_mem_erase h)
  have hcard : (insert v (M'.erase v')).card = M'.card := by
    rw [Finset.card_insert_of_notMem hvM'']
    exact Finset.card_erase_add_one hv'M'
  have hmat : IsMatching H (insert v (M'.erase v')) := by
    refine ⟨fun x hx => ?_, fun e he => ?_⟩
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hv2
      · exact hM'.1.1 x (Finset.mem_of_mem_erase hx)
    · by_cases hve : v ∈ e
      · have hemem : e ∈ H.filter (v ∈ ·) := Finset.mem_filter.mpr ⟨he, hve⟩
        rw [hpair] at hemem
        have hsub : e ∩ insert v (M'.erase v') ⊆ {v} := by
          intro x hx
          obtain ⟨hxe, hxM''⟩ := Finset.mem_inter.mp hx
          rcases Finset.mem_insert.mp hxM'' with rfl | hxe'
          · exact Finset.mem_singleton_self _
          · exfalso
            obtain ⟨hxv', hxM'⟩ := Finset.mem_erase.mp hxe'
            simp only [Finset.mem_insert, Finset.mem_singleton] at hemem
            rcases hemem with rfl | rfl
            · exact Finset.disjoint_left.mp hyM' hxe hxM'
            · exact hxv' (hzM'1 x hxe hxM')
        exact (Finset.card_le_card hsub).trans (Finset.card_singleton v).le
      · have hsub : e ∩ insert v (M'.erase v') ⊆ e ∩ M' := by
          intro x hx
          obtain ⟨hxe, hxM''⟩ := Finset.mem_inter.mp hx
          rcases Finset.mem_insert.mp hxM'' with rfl | hxe'
          · exact absurd hxe hve
          · exact Finset.mem_inter.mpr ⟨hxe, Finset.mem_of_mem_erase hxe'⟩
        exact (Finset.card_le_card hsub).trans (hM'.1.2 e he)
  refine ⟨insert v (M'.erase v'), ⟨hmat, fun N hN => hcard ▸ hM'.2 N hN⟩, ?_, ?_⟩
  · rw [Finset.disjoint_right]
    intro x hx hxw
    rcases Finset.mem_insert.mp hx with rfl | hxe'
    · have hwmem : w ∈ H.filter (x ∈ ·) := Finset.mem_filter.mpr ⟨hwH, hxw⟩
      rw [hpair] at hwmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwmem
      rcases hwmem with h | h
      · exact hyw h.symm
      · rw [h] at hwM'
        exact Finset.disjoint_left.mp hwM' hv'z hv'M'
    · exact Finset.disjoint_left.mp hwM' hxw (Finset.mem_of_mem_erase hxe')
  · have hint : M ∩ insert v (M'.erase v') = insert v (M ∩ M') := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨hxM, rfl | ⟨-, hxM'⟩⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hxM, hxM'⟩
      · rintro (rfl | ⟨hxM, hxM'⟩)
        · exact ⟨hvM, Or.inl rfl⟩
        · exact ⟨hxM, Or.inr ⟨fun h => hv'M (h ▸ hxM), hxM'⟩⟩
    rw [hint, Finset.card_insert_of_notMem (fun h => hvM' (Finset.mem_inter.mp h).2)]

theorem lineGraph_reachable_of_adjReach {H : Finset (Finset α)} {x y : α}
    (hxy : (adjGraph H).Reachable x y) {f g : Finset α} (hf : f ∈ H) (hxf : x ∈ f)
    (hg : g ∈ H) (hyg : y ∈ g) : (lineGraph H).Reachable f g := by
  obtain ⟨p⟩ := hxy
  induction p generalizing f with
  | nil =>
    by_cases hfg : f = g
    · subst hfg
      exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable
        (lineGraph_adj.mpr ⟨hfg, hf, hg, Finset.not_disjoint_iff.mpr ⟨_, hxf, hyg⟩⟩)
  | cons hadj p ih =>
    obtain ⟨-, e, he, hue, hve⟩ := adjGraph_adj_iff.mp hadj
    have h1 : (lineGraph H).Reachable f e := by
      by_cases hfe : f = e
      · subst hfe
        exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable
          (lineGraph_adj.mpr ⟨hfe, hf, he, Finset.not_disjoint_iff.mpr ⟨_, hxf, hue⟩⟩)
    exact h1.trans (ih he hve hyg)

theorem lineGraph_reachable {H : Finset (Finset α)} (hc : ncomp H = 1) {f g : Finset α}
    (hf : f ∈ H) (hg : g ∈ H) (hfne : f.Nonempty) (hgne : g.Nonempty) :
    (lineGraph H).Reachable f g := by
  obtain ⟨x, hx⟩ := hfne
  obtain ⟨y, hy⟩ := hgne
  exact lineGraph_reachable_of_adjReach
    (reachable_of_ncomp_one hc (mem_verts_of_mem hf hx) (mem_verts_of_mem hg hy)) hf hx hg hy

/-- An inner node of a shortest path between two nodes at distance at least 2. -/
theorem exists_mid {H : Finset (Finset α)} {a b : Finset α} (hr : (lineGraph H).Reachable a b)
    (h2 : 2 ≤ (lineGraph H).dist a b) :
    ∃ w, w ∈ H ∧ w ≠ a ∧ w ≠ b ∧ (lineGraph H).dist a w < (lineGraph H).dist a b ∧
      (lineGraph H).dist w b < (lineGraph H).dist a b := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  cases p with
  | nil => simp at h2
  | @cons _ w _ hadj q =>
    have hq : q.length + 1 = (lineGraph H).dist a b := by simpa using hp
    have hwb : (lineGraph H).dist w b ≤ q.length := SimpleGraph.dist_le q
    have haw : (lineGraph H).dist a w ≤ 1 := by
      have := SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
      simpa using this
    obtain ⟨hne, -, hwH, -⟩ := lineGraph_adj.mp hadj
    refine ⟨w, hwH, Ne.symm hne, ?_, by omega, by omega⟩
    rintro rfl
    omega

/-- Gallai's lemma, by induction on the distance: if every edge is missed by some maximum
matching, no maximum matching misses two different edges. -/
theorem gallai_aux {H : Finset (Finset α)} (hdeg : ∀ v, deg H v ≤ 2)
    (hcrit : ∀ f ∈ H, ∃ M, IsMaxMatching H M ∧ Disjoint f M)
    (hconn : ∀ f ∈ H, ∀ g ∈ H, (lineGraph H).Reachable f g) (d : ℕ) :
    ∀ (M : Finset α) (a b : Finset α), IsMaxMatching H M → a ∈ missed H M → b ∈ missed H M →
      a ≠ b → (lineGraph H).dist a b = d → False := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro M a b hM ha hb hab hd
  have haH := (Finset.mem_filter.mp ha).1
  have hbH := (Finset.mem_filter.mp hb).1
  have hr := hconn a haH b hbH
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hab (hr.dist_eq_zero_iff.mp hd)
  by_cases hd1 : d = 1
  · subst hd1
    exact not_missed_adj hdeg hM ha hb (SimpleGraph.dist_eq_one_iff_adj.mp hd)
  obtain ⟨w, hwH, hwa, hwb, hdaw, hdwb⟩ := exists_mid hr (by omega)
  rw [hd] at hdaw hdwb
  -- `M` covers `w`, by the choice of `d`
  have hwM : w ∉ missed H M := fun hw => ih _ hdaw M a w hM ha hw (Ne.symm hwa) rfl
  -- a maximum matching missing `w`, with as many vertices in common with `M` as possible
  classical
  let S := (verts H).powerset.filter (fun N => IsMaxMatching H N ∧ Disjoint w N)
  obtain ⟨M₁, hM₁, hwM₁⟩ := hcrit w hwH
  have hS : S.Nonempty := ⟨M₁, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (IsMatching.subset_verts hM₁.1), hM₁, hwM₁⟩⟩
  obtain ⟨M', hM'S, hmax⟩ := Finset.exists_max_image S (fun N => (M ∩ N).card) hS
  obtain ⟨-, hM', hwM'⟩ := Finset.mem_filter.mp hM'S
  have hw' : w ∈ missed H M' := Finset.mem_filter.mpr ⟨hwH, hwM'⟩
  have haM' : a ∉ missed H M' := fun h => ih _ hdaw M' a w hM' h hw' (Ne.symm hwa) rfl
  have hbM' : b ∉ missed H M' := fun h => ih _ hdwb M' w b hM' hw' h hwb rfl
  obtain ⟨y, hy, hyM, hyw⟩ := exists_extra_missed hM hM' ha hb hab haM' hbM' hw' hwM
  obtain ⟨M'', hM'', hwM'', hcard⟩ := exchange hM hM' hy hyM hyw hw'
  have := hmax M'' (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (IsMatching.subset_verts hM''.1), hM'', hwM''⟩)
  omega

theorem card_missed_le_one {H : Finset (Finset α)} (hdeg : ∀ v, deg H v ≤ 2)
    (hcrit : ∀ f ∈ H, ∃ M, IsMaxMatching H M ∧ Disjoint f M)
    (hconn : ∀ f ∈ H, ∀ g ∈ H, (lineGraph H).Reachable f g) {M : Finset α}
    (hM : IsMaxMatching H M) : (missed H M).card ≤ 1 := by
  by_contra h
  have h' : 1 < (missed H M).card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h'
  exact gallai_aux hdeg hcrit hconn _ M a b hM ha hb hab rfl

/-- Double counting: the degrees add up to `3m`. -/
theorem sum_deg_eq {H : Finset (Finset α)} (hL : IsL3 H) :
    ∑ v ∈ verts H, deg H v = 3 * H.card := by
  classical
  have h : ∑ v ∈ verts H, deg H v = ∑ e ∈ H, e.card := by
    unfold deg
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e he
    rw [← Finset.card_filter]
    congr 1
    ext v
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨mem_verts_of_mem he h, h⟩⟩
  rw [h, Finset.sum_congr rfl (fun e he => hL.card3 e he), Finset.sum_const, smul_eq_mul, mul_comm]

/-- With all degrees at most 2: `n + n₂ = 3m`, where `n₂` counts the vertices of degree 2. -/
theorem card_verts_add_deg2 {H : Finset (Finset α)} (hL : IsL3 H) (hdeg : ∀ v, deg H v ≤ 2) :
    (verts H).card + ((verts H).filter (fun v => deg H v = 2)).card = 3 * H.card := by
  classical
  rw [← sum_deg_eq hL, Finset.card_filter, Finset.card_eq_sum_ones (verts H), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  have h1 := one_le_deg hv
  have h2 := hdeg v
  split_ifs with h <;> omega

/-- In a linear hypergraph, a vertex of degree 2 is determined by its two edges. -/
theorem card_deg2_le_choose {H : Finset (Finset α)} (hL : IsL3 H) :
    ((verts H).filter (fun v => deg H v = 2)).card ≤ H.card.choose 2 := by
  classical
  have hmaps : ∀ v ∈ (verts H).filter (fun v => deg H v = 2),
      H.filter (v ∈ ·) ∈ H.powersetCard 2 := by
    intro v hv
    exact Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, (Finset.mem_filter.mp hv).2⟩
  have hinj : Set.InjOn (fun v => H.filter (v ∈ ·))
      ((verts H).filter (fun v => deg H v = 2) : Set α) := by
    intro v hv v' hv' heq
    by_contra hne
    simp only at heq
    rw [Finset.mem_coe] at hv
    have hv2 : (H.filter (v ∈ ·)).card = 2 := (Finset.mem_filter.mp hv).2
    obtain ⟨e, f, hef, hEq⟩ := Finset.card_eq_two.mp hv2
    have he : e ∈ H.filter (v ∈ ·) := by rw [hEq]; simp
    have hf : f ∈ H.filter (v ∈ ·) := by rw [hEq]; simp
    have he' : e ∈ H.filter (v' ∈ ·) := by rw [← heq]; exact he
    have hf' : f ∈ H.filter (v' ∈ ·) := by rw [← heq]; exact hf
    exact hef (eq_of_two_common hL (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp hf).1 hne
      (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp he').2 (Finset.mem_filter.mp hf).2
      (Finset.mem_filter.mp hf').2)
  have h := Finset.card_le_card_of_injOn _ hmaps hinj
  rwa [Finset.card_powersetCard] at h

/-- Lemma 9, main step: a smallest counterexample cannot have all degrees at most 2. -/
theorem lemma9_core [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H)
    (hdeg : ∀ v, deg H v ≤ 2) : False := by
  have hL := hH.1.1
  have hne := InA.edges_nonempty hH.1
  have hc := MinCounter.ncomp_eq_one hH
  have hcrit : ∀ f ∈ H, ∃ M, IsMaxMatching H M ∧ Disjoint f M :=
    fun f hf => exists_maxMatching_missing hH hdeg hf
  have hconn : ∀ f ∈ H, ∀ g ∈ H, (lineGraph H).Reachable f g :=
    fun f hf g hg => lineGraph_reachable hc hf hg (hne f hf) (hne g hg)
  obtain ⟨M, hM⟩ := exists_maxMatching H
  have h1 := card_missed_le_one hdeg hcrit hconn hM
  have h2 := card_missed_add hM.1
  have h3 := tau_add_card_maxMatching hne hdeg hM
  have h4 := card_verts_add_deg2 hL hdeg
  have h5 : ((verts H).filter (fun v => deg H v = 2)).card ≤ (verts H).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have h6 := card_deg2_le_choose hL
  have hpos : 0 < H.card := Finset.card_pos.mpr (MinCounter.nonempty hH)
  have hneg := hH.2.1
  unfold phi at hneg
  rw [hc] at hneg
  by_cases hm1 : H.card = 1
  · rw [hm1] at h6
    have h0 : Nat.choose 1 2 = 0 := by decide
    omega
  by_cases hm3 : H.card = 3
  · rw [hm3] at h6
    have h0 : Nat.choose 3 2 = 3 := by decide
    omega
  omega

/-- Lemma 9: a smallest counterexample has a vertex of degree 3. -/
theorem lemma9 [Infinite α] {H : Finset (Finset α)} (hH : MinCounter H) : ∃ u, deg H u = 3 := by
  by_contra h
  simp only [not_exists] at h
  exact lemma9_core hH (fun v => by have h1 := lemma5 hH v; have h2 := h v; omega)

/-- There is no smallest counterexample: Lemma 9 gives a vertex of degree 3, Lemma 6 gives it a
type, and Lemmas 7 and 8 exclude both types. -/
theorem no_minCounter [Infinite α] (H : Finset (Finset α)) : ¬ MinCounter H := by
  intro hH
  obtain ⟨u, hu3⟩ := lemma9 hH
  rcases lemma6 hH hu3 with ⟨a₁, b₁, a₂, b₂, a₃, b₃, z, K, h⟩ | ⟨a₁, b₁, a₂, b₂, a₃, b₃, K, h⟩
  · exact lemma7 hH h
  · exact lemma8 hH h

/-- Theorem 1: every linear, 3-uniform, `F₇`-free hypergraph has `15τ ≤ 3n + 4m + 2c`. -/
theorem main_theorem [Infinite α] (E : Finset (Finset α)) (hE : InA E) : 0 ≤ phi E := by
  exact nonneg_of_no_minCounter no_minCounter E hE

theorem main_ineq [Infinite α] (E : Finset (Finset α)) (hE : InA E) :
    15 * tau E ≤ 3 * (verts E).card + 4 * E.card + 2 * ncomp E := by
  have h := main_theorem E hE
  unfold phi at h
  omega

/-- For sparse hypergraphs in `𝒜` (such as progression hypergraphs of `(4,5)`-sets):
a transversal with at most `7n/15` vertices. -/
theorem small_transversal [Infinite α] {E : Finset (Finset α)} (hE : InA E) (hsp : Sparse E) :
    ∃ T : Finset α, IsTransversal E T ∧ T ⊆ verts E ∧ 15 * T.card ≤ 7 * (verts E).card := by
  exact exists_small_transversal (fun K hK => main_theorem K hK) hE hsp

end E757

namespace Erdos757EightFifteenths

open scoped Pointwise

/-- A Sidon set: all pairwise sums are distinct, apart from the coincidences forced by
commutativity of addition. Copied verbatim from `IsSidon` in google-deepmind/formal-conjectures,
`FormalConjecturesForMathlib/Combinatorics/Basic.lean` (Apache-2.0). -/
def IsSidon {α : Type*} [AddCommMonoid α] (A : Set α) : Prop := ∀ᵉ (i₁ ∈ A) (j₁ ∈ A) (i₂ ∈ A) (j₂ ∈ A),
  i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

/-- `c` is admissible if every finite set `A` of reals in which every four-element subset `B`
determines at least five distinct positive differences (equivalently `11 ≤ (B - B).ncard`)
contains a Sidon subset `S` with `c * |A| ≤ |S|`. Copied verbatim from `Erdos757.IsAdmissible`
in google-deepmind/formal-conjectures, `FormalConjectures/ErdosProblems/757.lean` (Apache-2.0).
Erdős problem #757 asks for `sSup {c | IsAdmissible c}`. -/
def IsAdmissible (c : ℝ) : Prop := ∀ {A : Set ℝ}, A.Finite → (∀ B ⊆ A,
  B.ncard = 4 → 11 ≤ (B - B).ncard) → ∃ S ⊆ A, IsSidon S ∧ c * A.ncard ≤ (S.ncard : ℝ)

/-! ## Progression hypergraphs of `(4,5)`-sets

From kyleglsn22-spec/Erdos757-palomar, commit `0e256b516bda5c2f4c2b18f5b81cbc39dfc8e7c8` (Apache-2.0, C. Gilson):
`OPL/Erdos757/LowerBound.lean` (from `Is45` to `apEdges_F7Free`, without `card_apEdges_le`
and the local copy of `F7Free`), `OPL/Erdos757/EightN.lean` (`mid` to `card_add_two_le`) and
`OPL/Erdos757/ConjectureA.lean` (`apEdges_sparse`). Changes: `verts`, `F7Free` and `Sparse` are
the ones of namespace `E757` (same definitions), and `mem_verts` is restated below. -/

open E757

lemma mem_verts {E : Finset (Finset ℝ)} {x : ℝ} : x ∈ verts E ↔ ∃ e ∈ E, x ∈ e := by
  simp [verts]

/-- The upstream `(4,5)` condition on a set of reals. -/
def Is45 (A : Set ℝ) : Prop := ∀ B ⊆ A, B.ncard = 4 → 11 ≤ (B - B).ncard

/-- Four distinct points of a `(4,5)`-set whose pairwise differences all lie in a list of at
most ten numbers give a contradiction. -/
lemma not45 {A : Set ℝ} (h : Is45 A) {a b c d : ℝ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hd : d ∈ A) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) (L : List ℝ) (hL : L.length ≤ 10)
    (hdiff : ∀ x ∈ [a, b, c, d], ∀ y ∈ [a, b, c, d], x - y ∈ L) : False := by
  have hB : ({a, b, c, d} : Set ℝ) ⊆ A := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c, d} : Set ℝ).ncard = 4 := by
    rw [Set.ncard_eq_toFinset_card']
    simp [Finset.card_insert_of_notMem, *]
  have h11 := h _ hB hcard
  have hsub : ({a, b, c, d} : Set ℝ) - {a, b, c, d} ⊆ ((L.toFinset : Finset ℝ) : Set ℝ) := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_sub.1 hz
    have hx' : x ∈ [a, b, c, d] := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp
    have hy' : y ∈ [a, b, c, d] := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> simp
    simpa using hdiff x hx' y hy'
  have := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at this
  have := L.toFinset_card_le
  omega

/-- Every `(4,5)`-set is weak Sidon (Ma–Tang, Prop. 2.2). -/
lemma weakSidon {A : Set ℝ} (h : Is45 A) {a b c d : ℝ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hd : d ∈ A) (hab : a ≠ b) (hcd : c ≠ d) (hs : a + b = c + d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  by_contra hne
  push Not at hne
  have hac : a ≠ c := fun e => hne.1 e (by linarith)
  have had : a ≠ d := fun e => hne.2 e (by linarith)
  have hbc : b ≠ c := fun e => hne.2 (by linarith) e
  have hbd : b ≠ d := fun e => hne.1 (by linarith) e
  exact not45 h ha hb hc hd hab hac had hbc hbd hcd
    [0, a - b, b - a, a - c, c - a, a - d, d - a, c - d, d - c] (by simp)
    (by intro x hx y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy ⊢
        rcases hx with rfl | rfl | rfl | rfl <;>
          rcases hy with rfl | rfl | rfl | rfl <;> ((repeat (first | (apply Or.inl; linarith) | apply Or.inr)) <;> linarith))


/- ## The A.P.-hypergraph of a finite set of reals -/

/-- Three-term arithmetic progressions `x < y < z`, `x + z = 2y`, inside `F`. -/
noncomputable def apTriples (F : Finset ℝ) : Finset (ℝ × ℝ × ℝ) :=
  (F ×ˢ F ×ˢ F).filter (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.1 + t.2.2 = 2 * t.2.1)

/-- Edges of the A.P.-hypergraph `H(F)`: the 3-element sets that are arithmetic progressions. -/
noncomputable def apEdges (F : Finset ℝ) : Finset (Finset ℝ) :=
  (apTriples F).image (fun t => {t.1, t.2.1, t.2.2})

lemma mem_apTriples {F : Finset ℝ} {t : ℝ × ℝ × ℝ} : t ∈ apTriples F ↔
    t.1 ∈ F ∧ t.2.1 ∈ F ∧ t.2.2 ∈ F ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.1 + t.2.2 = 2 * t.2.1 := by
  simp [apTriples, and_assoc]

lemma mem_apEdges {F : Finset ℝ} {e : Finset ℝ} : e ∈ apEdges F ↔
    ∃ x y z, x ∈ F ∧ y ∈ F ∧ z ∈ F ∧ x < y ∧ y < z ∧ x + z = 2 * y ∧ e = {x, y, z} := by
  constructor
  · intro he
    obtain ⟨⟨x, y, z⟩, ht, rfl⟩ := Finset.mem_image.1 he
    rw [mem_apTriples] at ht
    exact ⟨x, y, z, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2, rfl⟩
  · rintro ⟨x, y, z, hx, hy, hz, hxy, hyz, hs, rfl⟩
    exact Finset.mem_image.2 ⟨(x, y, z), mem_apTriples.2 ⟨hx, hy, hz, hxy, hyz, hs⟩, rfl⟩

lemma apEdges_spec {F : Finset ℝ} {e : Finset ℝ} (he : e ∈ apEdges F) : e ⊆ F ∧ e.card = 3 := by
  obtain ⟨x, y, z, hx, hy, hz, hxy, hyz, -, rfl⟩ := mem_apEdges.1 he
  refine ⟨?_, ?_⟩
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  · rw [Finset.card_insert_of_notMem, Finset.card_pair (by linarith)]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨by linarith, by linarith⟩

/-- A subset of a weak Sidon set that contains no three-term progression is Sidon
(Ma–Tang, Lemma 2.3). -/
lemma isSidon_of_free {F S : Finset ℝ} (h : Is45 (F : Set ℝ)) (hSF : S ⊆ F)
    (hfree : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x < y → y < z → x + z = 2 * y → False) :
    IsSidon (S : Set ℝ) := by
  intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hs
  simp only [Finset.mem_coe] at hi₁ hj₁ hi₂ hj₂
  have mid : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, b ≠ c → 2 * a = b + c → False := by
    intro a ha b hb c hc hbc habc
    rcases lt_or_gt_of_ne hbc with hlt | hlt
    · exact hfree b hb a ha c hc (by linarith) (by linarith) (by linarith)
    · exact hfree c hc a ha b hb (by linarith) (by linarith) (by linarith)
  by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂
  · subst hi; subst hj
    left; constructor <;> linarith
  · subst hi; exact (mid i₁ hi₁ j₁ hj₁ j₂ hj₂ hj (by linarith)).elim
  · subst hj; exact (mid j₁ hj₁ i₁ hi₁ i₂ hi₂ hi (by linarith)).elim
  · exact weakSidon h (hSF hi₁) (hSF hi₂) (hSF hj₁) (hSF hj₂) hi hj hs

/- ## Linearity (Ma–Tang, Lemma 2.5) -/

/-- An A.P. `x < y < z` containing `p < q` is one of three progressions. -/
lemma ap_through {x y z p q : ℝ} (hxy : x < y) (hyz : y < z) (hs : x + z = 2 * y) (hpq : p < q)
    (hp : p = x ∨ p = y ∨ p = z) (hq : q = x ∨ q = y ∨ q = z) :
    (x = p ∧ y = q ∧ z = 2 * q - p) ∨ (x = p ∧ y = (p + q) / 2 ∧ z = q) ∨
      (x = 2 * p - q ∧ y = p ∧ z = q) := by
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
  all_goals first
    | exact absurd hpq (by linarith)
    | (left; refine ⟨rfl, rfl, by linarith⟩)
    | (right; left; refine ⟨rfl, by linarith, rfl⟩)
    | (right; right; refine ⟨by linarith, rfl, rfl⟩)

/-- Two different progressions through the same two points `p < q` violate `(4,5)`. -/
lemma two_aps {A : Set ℝ} (h : Is45 A) {p q r s : ℝ} (hpq : p < q) (hp : p ∈ A) (hq : q ∈ A)
    (hr : r ∈ A) (hs : s ∈ A)
    (hrs : (r = 2 * q - p ∧ s = (p + q) / 2) ∨ (r = 2 * p - q ∧ s = (p + q) / 2) ∨
      (r = 2 * p - q ∧ s = 2 * q - p)) : False := by
  rcases hrs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine not45 h hp hq hr hs (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)
      [0, (q - p) / 2, -((q - p) / 2), q - p, p - q, 3 * (q - p) / 2, -(3 * (q - p) / 2),
        2 * (q - p), -(2 * (q - p))] (by simp) ?_
    intro x hx y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy ⊢
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> ((repeat (first | (apply Or.inl; linarith) | apply Or.inr)) <;> linarith)
  · refine not45 h hp hq hr hs (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)
      [0, (q - p) / 2, -((q - p) / 2), q - p, p - q, 3 * (q - p) / 2, -(3 * (q - p) / 2),
        2 * (q - p), -(2 * (q - p))] (by simp) ?_
    intro x hx y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy ⊢
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> ((repeat (first | (apply Or.inl; linarith) | apply Or.inr)) <;> linarith)
  · refine not45 h hp hq hr hs (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)
      [0, q - p, p - q, 2 * (q - p), -(2 * (q - p)), 3 * (q - p), -(3 * (q - p))] (by simp) ?_
    intro x hx y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy ⊢
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> ((repeat (first | (apply Or.inl; linarith) | apply Or.inr)) <;> linarith)

/-- Two progressions in `F` that share two points `p < q` are the same progression. -/
lemma triple_unique {F : Finset ℝ} (h : Is45 (F : Set ℝ)) {x y z x' y' z' p q : ℝ}
    (hx : x ∈ F) (hy : y ∈ F) (hz : z ∈ F) (hxy : x < y) (hyz : y < z) (hs : x + z = 2 * y)
    (hx' : x' ∈ F) (hy' : y' ∈ F) (hz' : z' ∈ F) (hxy' : x' < y') (hyz' : y' < z')
    (hs' : x' + z' = 2 * y') (hpq : p < q) (hpF : p ∈ F) (hqF : q ∈ F)
    (hp : p = x ∨ p = y ∨ p = z) (hq : q = x ∨ q = y ∨ q = z)
    (hp' : p = x' ∨ p = y' ∨ p = z') (hq' : q = x' ∨ q = y' ∨ q = z') :
    x = x' ∧ y = y' ∧ z = z' := by
  have h1 := ap_through hxy hyz hs hpq hp hq
  have h2 := ap_through hxy' hyz' hs' hpq hp' hq'
  have two := fun {r s : ℝ} (hr : r ∈ F) (hs : s ∈ F) => @two_aps _ h p q r s hpq hpF hqF hr hs
  rcases h1 with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ <;>
    rcases h2 with ⟨f1, f2, f3⟩ | ⟨f1, f2, f3⟩ | ⟨f1, f2, f3⟩
  all_goals first
    | exact ⟨by linarith, by linarith, by linarith⟩
    | exact (two hz hy' (Or.inl ⟨by linarith, by linarith⟩)).elim
    | exact (two hz' hy (Or.inl ⟨by linarith, by linarith⟩)).elim
    | exact (two hx' hz (Or.inr (Or.inr ⟨by linarith, by linarith⟩))).elim
    | exact (two hx hz' (Or.inr (Or.inr ⟨by linarith, by linarith⟩))).elim
    | exact (two hx' hy (Or.inr (Or.inl ⟨by linarith, by linarith⟩))).elim
    | exact (two hx hy' (Or.inr (Or.inl ⟨by linarith, by linarith⟩))).elim

lemma apEdges_linear_aux {F : Finset ℝ} (h : Is45 (F : Set ℝ)) {e f : Finset ℝ}
    (he : e ∈ apEdges F) (hf : f ∈ apEdges F) {p q : ℝ} (hpq : p < q) (hpe : p ∈ e)
    (hqe : q ∈ e) (hpf : p ∈ f) (hqf : q ∈ f) : e = f := by
  have hpF := (apEdges_spec he).1 hpe
  have hqF := (apEdges_spec he).1 hqe
  obtain ⟨x, y, z, hx, hy, hz, hxy, hyz, hs, rfl⟩ := mem_apEdges.1 he
  obtain ⟨x', y', z', hx', hy', hz', hxy', hyz', hs', rfl⟩ := mem_apEdges.1 hf
  simp only [Finset.mem_insert, Finset.mem_singleton] at hpe hqe hpf hqf
  obtain ⟨rfl, rfl, rfl⟩ := triple_unique h hx hy hz hxy hyz hs hx' hy' hz' hxy' hyz' hs' hpq
    hpF hqF hpe hqe hpf hqf
  rfl

/-- The A.P.-hypergraph of a `(4,5)`-set is linear (Ma–Tang, Lemma 2.5). -/
lemma apEdges_linear {F : Finset ℝ} (h : Is45 (F : Set ℝ)) :
    ∀ e ∈ apEdges F, ∀ f ∈ apEdges F, e ≠ f → (e ∩ f).card ≤ 1 := by
  intro e he f hf hef
  by_contra hc
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (not_le.1 hc)
  rw [Finset.mem_inter] at ha hb
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · exact hef (apEdges_linear_aux h he hf hlt ha.1 hb.1 ha.2 hb.2)
  · exact hef (apEdges_linear_aux h he hf hlt hb.1 ha.1 hb.2 ha.2)

/- ## The excluded configuration `F₇` (Ma–Tang, Lemma 5.2, cited there from Gyárfás–Lehel 1995) -/

/-- A 3-element edge `{a, b, c}` of `H(F)`: one of its points is the average of the others. -/
lemma ap3 {F : Finset ℝ} {a b c : ℝ} (he : ({a, b, c} : Finset ℝ) ∈ apEdges F) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    (2 * a = b + c ∨ 2 * b = a + c ∨ 2 * c = a + b) ∧ a ∈ F ∧ b ∈ F ∧ c ∈ F := by
  have hsub := (apEdges_spec he).1
  refine ⟨?_, hsub (by simp), hsub (by simp), hsub (by simp)⟩
  obtain ⟨x, y, z, -, -, -, hxy, hyz, hs, heq⟩ := mem_apEdges.1 he
  have hy : y ∈ ({a, b, c} : Finset ℝ) := by rw [heq]; simp
  have hsum := congrArg (fun s : Finset ℝ => s.sum id) heq
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc,
    Finset.sum_insert (by simp [hxy.ne, (hxy.trans hyz).ne]), Finset.sum_pair hyz.ne] at hsum
  simp only [id] at hsum
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl
  · left; linarith
  · right; left; linarith
  · right; right; linarith

/-- The A.P.-hypergraph of a `(4,5)`-set contains no copy of `F₇`. Every one of the
`3⁵ = 243` ways to place the middle terms forces two of the seven points to coincide or
four of them to violate the weak Sidon property. -/
lemma apEdges_F7Free {F : Finset ℝ} (h : Is45 (F : Set ℝ)) : F7Free (apEdges F) := by
  intro g hg ⟨e1, e2, e3, e4, e5⟩
  obtain ⟨h1, m0, m1, m2⟩ := ap3 e1 (hg.ne (by decide)) (hg.ne (by decide)) (hg.ne (by decide))
  obtain ⟨h2, -, m3, m4⟩ := ap3 e2 (hg.ne (by decide)) (hg.ne (by decide)) (hg.ne (by decide))
  obtain ⟨h3, -, m5, m6⟩ := ap3 e3 (hg.ne (by decide)) (hg.ne (by decide)) (hg.ne (by decide))
  obtain ⟨h4, -, -, -⟩ := ap3 e4 (hg.ne (by decide)) (hg.ne (by decide)) (hg.ne (by decide))
  obtain ⟨h5, -, -, -⟩ := ap3 e5 (hg.ne (by decide)) (hg.ne (by decide)) (hg.ne (by decide))
  have hmem : ∀ i, g i ∈ F := by intro i; fin_cases i <;> assumption
  have hws : ∀ a b c d : Fin 7, a ≠ b → c ≠ d → a ≠ c → a ≠ d → g a + g b = g c + g d →
      False := by
    intro a b c d hab hcd hac had hs
    rcases weakSidon h (hmem a) (hmem b) (hmem c) (hmem d) (hg.ne hab) (hg.ne hcd) hs with
      ⟨e, -⟩ | ⟨e, -⟩
    · exact hac (hg e)
    · exact had (hg e)
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
    rcases h3 with h3 | h3 | h3 <;> rcases h4 with h4 | h4 | h4 <;>
    rcases h5 with h5 | h5 | h5
  · exact hws 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h1 + (1) * h2)
  · exact absurd (by linear_combination (-1/3) * h1 + (2/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (2/3) * h4 + (-1/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-2/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact hws 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h1 + (1) * h2)
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (2/3) * h3 + (-2/3) * h4 + (1/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-4/3) * h1 + (2/3) * h2 + (2/3) * h3 + (1/3) * h4 + (-2/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-2/3) * h1 + (4/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (2/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact hws 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h1 + (1) * h2)
  · exact absurd (by linear_combination (2/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (2/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (1/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (-2/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 2 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (1/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (2/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (-2/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 4 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (2/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/6) * h1 + (1/6) * h2 + (-1/3) * h3 + (-1/6) * h4 + (-1/6) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (4/3) * h1 + (-2/3) * h2 + (1/3) * h3 + (2/3) * h4 + (2/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (-2/3) * h1 + (4/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (2/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (4/3) * h1 + (-2/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (2/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (-2/3) * h1 + (4/3) * h2 + (1/3) * h3 + (2/3) * h4 + (2/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-2/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 1 = g 6) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (-2/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 3 = g 6) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-2/3) * h1 + (-2/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 2 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (2/3) * h3 + (-2/3) * h4 + (1/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/6) * h1 + (-1/3) * h2 + (1/6) * h3 + (-1/6) * h4 + (-1/6) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (2/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (1/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (2/3) * h2 + (2/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 3 = g 6) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (2/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (-1/6) * h2 + (-1/6) * h3 + (-1/3) * h4 + (1/6) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (2/3) * h4 + (-1/3) * h5 : g 1 = g 4) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (2/3) * h4 + (-1/3) * h5 : g 1 = g 6) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (-1/6) * h2 + (-1/6) * h3 + (-1/3) * h4 + (1/6) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (-2/3) * h2 + (1/3) * h3 + (2/3) * h4 + (-1/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (-1/6) * h2 + (-1/6) * h3 + (-1/3) * h4 + (1/6) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (-2/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (2/3) * h4 + (-1/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact hws 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (-2/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (2/3) * h5)
  · exact absurd (by linear_combination (2/9) * h1 + (-4/9) * h2 + (-1/9) * h3 + (1/9) * h4 + (-2/9) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (2/3) * h5 : g 2 = g 4) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (-2/3) * h5 : g 2 = g 4) (hg.ne (by decide))
  · exact hws 0 4 1 5 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h2 + (1) * h4)
  · exact absurd (by linear_combination (4/9) * h1 + (-2/9) * h2 + (1/9) * h3 + (-4/9) * h4 + (2/9) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact hws 0 3 4 6 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (-1/3) * h5)
  · exact absurd (by linear_combination (-2/3) * h1 + (-2/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (2/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (4/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (2/3) * h4 + (2/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (-2/3) * h1 + (1/3) * h2 + (4/3) * h3 + (-1/3) * h4 + (2/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (-2/3) * h1 + (-2/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 1 = g 4) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (2/3) * h2 + (2/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 4 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (4/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (2/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (-2/3) * h1 + (1/3) * h2 + (4/3) * h3 + (2/3) * h4 + (2/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact hws 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (-2/3) * h2 + (1/3) * h3 + (2/3) * h4 + (-1/3) * h5)
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (2/3) * h4 + (-1/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/9) * h1 + (-1/9) * h2 + (-4/9) * h3 + (1/9) * h4 + (-2/9) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (4/9) * h1 + (1/9) * h2 + (-2/9) * h3 + (-4/9) * h4 + (2/9) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (1/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact hws 0 4 3 5 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (-1/3) * h5)
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 2 = g 4) (hg.ne (by decide))
  · exact hws 0 6 1 3 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h3 + (1) * h4)
  · exact absurd (by linear_combination (-2/3) * h1 + (-2/3) * h2 + (-2/3) * h3 + (2/3) * h4 + (-1/3) * h5 : g 2 = g 4) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (1/6) * h2 + (1/6) * h3 + (-1/6) * h4 + (1/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (2/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (-2/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (-1/3) * h2 + (2/3) * h3 + (1/3) * h4 + (-2/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (2/3) * h5 : g 2 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (2/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (-2/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (-1/3) * h2 + (2/3) * h3 + (-2/3) * h4 + (-2/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (2/3) * h5 : g 2 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (2/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (-2/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (-1/3) * h2 + (2/3) * h3 + (1/3) * h4 + (-2/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (1/6) * h2 + (1/6) * h3 + (-1/6) * h4 + (-1/6) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (2/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (2/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (2/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 1 = g 4) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (2/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (2/3) * h3 + (-2/3) * h4 + (1/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (-1/3) * h2 + (2/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 1 = g 6) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (2/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (1/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (2/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (-2/3) * h1 + (1/3) * h2 + (1/3) * h3 + (2/3) * h4 + (-1/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/6) * h1 + (1/3) * h2 + (-1/6) * h3 + (-1/3) * h4 + (1/6) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (1/3) * h5 : g 2 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/6) * h1 + (1/3) * h2 + (-1/6) * h3 + (-1/3) * h4 + (1/6) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (2/3) * h4 + (-1/3) * h5 : g 3 = g 6) (hg.ne (by decide))
  · exact absurd (by linear_combination (-2/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/6) * h1 + (1/3) * h2 + (-1/6) * h3 + (-1/3) * h4 + (1/6) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (2/3) * h4 + (-1/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (2/3) * h5 : g 2 = g 4) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (-2/3) * h5 : g 2 = g 4) (hg.ne (by decide))
  · exact hws 0 2 3 5 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h1 + (1) * h4)
  · exact absurd (by linear_combination (-4/9) * h1 + (2/9) * h2 + (-1/9) * h3 + (1/9) * h4 + (-2/9) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact hws 0 1 2 6 (by decide) (by decide) (by decide) (by decide) (by linear_combination (2/3) * h1 + (2/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5)
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact hws 0 1 2 6 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (-1/3) * h5)
  · exact absurd (by linear_combination (-2/9) * h1 + (4/9) * h2 + (1/9) * h3 + (-4/9) * h4 + (2/9) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (2/3) * h2 + (2/3) * h3 + (1/3) * h4 + (-2/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-2/3) * h1 + (1/3) * h2 + (1/3) * h3 + (2/3) * h4 + (-1/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (-2/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/6) * h1 + (-1/6) * h2 + (1/3) * h3 + (-1/3) * h4 + (1/6) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (-2/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (-2/3) * h2 + (1/3) * h3 + (2/3) * h4 + (-1/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/6) * h1 + (-1/6) * h2 + (1/3) * h3 + (-1/3) * h4 + (1/6) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (1/3) * h5 : g 2 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (1/3) * h5 : g 4 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/6) * h1 + (-1/6) * h2 + (1/3) * h3 + (-1/3) * h4 + (1/6) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact hws 0 2 3 5 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h1 + (1) * h4)
  · exact absurd (by linear_combination (1/6) * h1 + (-1/3) * h2 + (1/6) * h3 + (1/3) * h4 + (-1/6) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/6) * h1 + (-1/6) * h2 + (1/3) * h3 + (2/3) * h4 + (1/6) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (-1/6) * h2 + (-1/6) * h3 + (-1/3) * h4 + (1/6) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact hws 0 4 1 5 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h2 + (1) * h4)
  · exact absurd (by linear_combination (1/6) * h1 + (1/6) * h2 + (-1/3) * h3 + (-2/3) * h4 + (-1/6) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (-2/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact hws 0 6 1 3 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h3 + (1) * h4)
  · exact absurd (by linear_combination (-4/3) * h1 + (2/3) * h2 + (-1/3) * h3 + (4/3) * h4 + (-2/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (2/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 3 = g 6) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 1 = g 6) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (-4/3) * h2 + (-1/3) * h3 + (4/3) * h4 + (-2/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact hws 0 3 1 6 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-2/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (-1/3) * h5)
  · exact hws 0 1 3 6 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (-2/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (-1/3) * h5)
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (1/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 2 = g 4) (hg.ne (by decide))
  · exact hws 0 2 3 5 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h1 + (1) * h4)
  · exact absurd (by linear_combination (-2/3) * h1 + (-2/3) * h2 + (-2/3) * h3 + (2/3) * h4 + (-1/3) * h5 : g 2 = g 4) (hg.ne (by decide))
  · exact hws 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (-2/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5)
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-2/9) * h1 + (1/9) * h2 + (4/9) * h3 + (-4/9) * h4 + (2/9) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-4/9) * h1 + (-1/9) * h2 + (2/9) * h3 + (1/9) * h4 + (-2/9) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (2/3) * h2 + (2/3) * h3 + (1/3) * h4 + (-2/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact hws 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by linear_combination (2/3) * h1 + (-1/3) * h2 + (2/3) * h3 + (1/3) * h4 + (1/3) * h5)
  · exact absurd (by linear_combination (-4/3) * h1 + (-1/3) * h2 + (2/3) * h3 + (4/3) * h4 + (-2/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (-2/3) * h5 : g 3 = g 6) (hg.ne (by decide))
  · exact hws 0 5 1 4 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-2/3) * h1 + (-2/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5)
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (1/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact hws 0 1 4 5 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (-2/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (-1/3) * h5)
  · exact absurd (by linear_combination (2/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 1 = g 4) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (-1/3) * h2 + (-4/3) * h3 + (4/3) * h4 + (-2/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-2/3) * h1 + (-1/6) * h2 + (-1/6) * h3 + (1/6) * h4 + (-1/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (-2/3) * h1 + (-2/3) * h2 + (1/3) * h3 + (2/3) * h4 + (2/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (-2/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (2/3) * h4 + (2/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact hws 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (-2/3) * h5)
  · exact absurd (by linear_combination (-2/3) * h1 + (-2/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (2/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (-2/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 1 = g 4) (hg.ne (by decide))
  · exact hws 0 5 1 2 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (-2/3) * h5)
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 1 = g 6) (hg.ne (by decide))
  · exact absurd (by linear_combination (-2/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (2/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (2/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 2 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (-1/3) * h2 + (2/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 2 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (4/3) * h2 + (-2/3) * h3 + (2/3) * h4 + (2/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (-2/3) * h2 + (4/3) * h3 + (-1/3) * h4 + (2/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (4/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (2/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (-2/3) * h2 + (4/3) * h3 + (2/3) * h4 + (2/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (2/3) * h4 + (-1/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/9) * h1 + (4/9) * h2 + (-2/9) * h3 + (-4/9) * h4 + (2/9) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact hws 0 2 1 5 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (-1/3) * h5)
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (1/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact hws 0 2 1 5 (by decide) (by decide) (by decide) (by decide) (by linear_combination (2/3) * h1 + (2/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5)
  · exact absurd (by linear_combination (-1/9) * h1 + (2/9) * h2 + (-4/9) * h3 + (1/9) * h4 + (-2/9) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact hws 0 6 1 3 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h3 + (1) * h4)
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 2 = g 4) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (2/3) * h2 + (2/3) * h3 + (-2/3) * h4 + (1/3) * h5 : g 2 = g 4) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (2/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (-2/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (-2/3) * h5 : g 1 = g 4) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (2/3) * h2 + (2/3) * h3 + (-2/3) * h4 + (-2/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (2/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (-2/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/6) * h1 + (2/3) * h2 + (1/6) * h3 + (-1/6) * h4 + (1/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (2/3) * h2 + (2/3) * h3 + (1/3) * h4 + (-2/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (2/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (-2/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (2/3) * h5 : g 4 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (2/3) * h2 + (2/3) * h3 + (1/3) * h4 + (-2/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact hws 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by linear_combination (1/3) * h1 + (-2/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5)
  · exact absurd (by linear_combination (1/9) * h1 + (-2/9) * h2 + (4/9) * h3 + (-4/9) * h4 + (2/9) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact hws 0 4 1 5 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1) * h2 + (1) * h4)
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 2 = g 4) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (2/3) * h2 + (2/3) * h3 + (-2/3) * h4 + (1/3) * h5 : g 2 = g 4) (hg.ne (by decide))
  · exact absurd (by linear_combination (-2/3) * h1 + (-2/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (2/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/9) * h1 + (-4/9) * h2 + (2/9) * h3 + (1/9) * h4 + (-2/9) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact hws 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by linear_combination (2/3) * h1 + (-1/3) * h2 + (2/3) * h3 + (1/3) * h4 + (1/3) * h5)
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (1/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact hws 0 4 1 2 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (1/3) * h5)
  · exact hws 0 6 1 2 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (1/3) * h5)
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (-4/3) * h2 + (2/3) * h3 + (4/3) * h4 + (-2/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (2/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (-2/3) * h5 : g 1 = g 6) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (1/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (2/3) * h3 + (-2/3) * h4 + (-2/3) * h5 : g 1 = g 4) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (2/3) * h2 + (-4/3) * h3 + (4/3) * h4 + (-2/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (-2/3) * h1 + (-2/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (2/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact hws 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (-2/3) * h5)
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (2/3) * h4 + (2/3) * h5 : g 1 = g 4) (hg.ne (by decide))
  · exact absurd (by linear_combination (-2/3) * h1 + (-2/3) * h2 + (1/3) * h3 + (2/3) * h4 + (2/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/6) * h1 + (-2/3) * h2 + (-1/6) * h3 + (1/6) * h4 + (-1/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (-2/3) * h2 + (-2/3) * h3 + (2/3) * h4 + (2/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (-1/3) * h5 : g 3 = g 6) (hg.ne (by decide))
  · exact hws 0 1 4 5 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (-2/3) * h5)
  · exact absurd (by linear_combination (1/3) * h1 + (-2/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (2/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (-1/3) * h2 + (2/3) * h3 + (1/3) * h4 + (-2/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (2/3) * h2 + (2/3) * h3 + (-2/3) * h4 + (-2/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (-2/3) * h5 : g 1 = g 6) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (-1/3) * h2 + (2/3) * h3 + (-2/3) * h4 + (-2/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (2/3) * h2 + (2/3) * h3 + (1/3) * h4 + (-2/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (-2/3) * h5 : g 3 = g 6) (hg.ne (by decide))
  · exact absurd (by linear_combination (2/3) * h1 + (-1/3) * h2 + (2/3) * h3 + (1/3) * h4 + (-2/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/3) * h1 + (2/3) * h2 + (2/3) * h3 + (1/3) * h4 + (-2/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/6) * h1 + (1/6) * h2 + (2/3) * h3 + (-1/6) * h4 + (1/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (-2/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (2/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (-2/3) * h2 + (1/3) * h3 + (2/3) * h4 + (2/3) * h5 : g 1 = g 6) (hg.ne (by decide))
  · exact hws 0 3 1 6 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (-2/3) * h5)
  · exact absurd (by linear_combination (-2/3) * h1 + (1/3) * h2 + (1/3) * h3 + (2/3) * h4 + (2/3) * h5 : g 3 = g 6) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (-2/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (2/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact hws 0 1 3 6 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (-1/3) * h3 + (-2/3) * h4 + (-2/3) * h5)
  · exact absurd (by linear_combination (-2/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (2/3) * h4 + (2/3) * h5 : g 0 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (-2/3) * h2 + (-2/3) * h3 + (2/3) * h4 + (2/3) * h5 : g 0 = g 1) (hg.ne (by decide))
  · exact absurd (by linear_combination (-1/6) * h1 + (-1/6) * h2 + (-2/3) * h3 + (1/6) * h4 + (-1/3) * h5 : g 0 = g 5) (hg.ne (by decide))
  · exact hws 0 1 4 6 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1/2) * h2 + (-1/2) * h3 + (1/2) * h4)
  · exact absurd (by linear_combination (-1/3) * h1 + (2/3) * h2 + (-1/3) * h3 + (1/3) * h4 + (-2/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (1/3) * h1 + (1/3) * h2 + (-2/3) * h3 + (2/3) * h4 + (2/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-2/3) * h1 + (1/3) * h2 + (1/3) * h3 + (-1/3) * h4 + (2/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact hws 0 3 2 6 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1/2) * h1 + (-1/2) * h3 + (1/2) * h4)
  · exact absurd (by linear_combination (-1/3) * h1 + (-1/3) * h2 + (2/3) * h3 + (-2/3) * h4 + (-2/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-4/3) * h1 + (2/3) * h2 + (2/3) * h3 + (1/3) * h4 + (4/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact absurd (by linear_combination (-2/3) * h1 + (4/3) * h2 + (-2/3) * h3 + (-1/3) * h4 + (-4/3) * h5 : g 1 = g 3) (hg.ne (by decide))
  · exact hws 0 5 2 4 (by decide) (by decide) (by decide) (by decide) (by linear_combination (-1/2) * h1 + (-1/2) * h2 + (1/2) * h4)

/-- The middle point of a three-term progression `{x, y, z}` is `(x + y + z) / 3`. -/
noncomputable def mid (e : Finset ℝ) : ℝ := (∑ x ∈ e, x) / 3

lemma mid_eq {x y z : ℝ} (hxy : x < y) (hyz : y < z) (hs : x + z = 2 * y) :
    mid {x, y, z} = y := by
  unfold mid
  have hx : x ∉ ({y, z} : Finset ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨by linarith, by linarith⟩
  rw [Finset.sum_insert hx, Finset.sum_pair (by linarith)]
  linarith

lemma mid_mem {F e : Finset ℝ} (he : e ∈ apEdges F) : mid e ∈ e := by
  obtain ⟨x, y, z, -, -, -, hxy, hyz, hs, rfl⟩ := mem_apEdges.1 he
  rw [mid_eq hxy hyz hs]
  simp

/-- A nonempty family of progressions of a `(4,5)`-set misses at least two points of its
vertex set as middles, so `|E| + 2 ≤ |V(E)|`. -/
lemma card_add_two_le {F : Finset ℝ} (h : Is45 (F : Set ℝ)) {E : Finset (Finset ℝ)}
    (hE : E ⊆ apEdges F) (hne : E.Nonempty) : E.card + 2 ≤ (verts E).card := by
  obtain ⟨e₀, he₀⟩ := hne
  have hVne : (verts E).Nonempty := by
    obtain ⟨x, y, z, -, -, -, -, -, -, rfl⟩ := mem_apEdges.1 (hE he₀)
    exact ⟨x, mem_verts.2 ⟨_, he₀, by simp⟩⟩
  set V := verts E
  set lo := V.min' hVne
  set hi := V.max' hVne
  -- every edge has a point strictly below and strictly above its middle
  have key : ∀ e ∈ E, mid e ∈ V ∧ mid e ≠ lo ∧ mid e ≠ hi := by
    intro e he
    obtain ⟨x, y, z, -, -, -, hxy, hyz, hs, rfl⟩ := mem_apEdges.1 (hE he)
    rw [mid_eq hxy hyz hs]
    have hx : x ∈ V := mem_verts.2 ⟨_, he, by simp⟩
    have hy : y ∈ V := mem_verts.2 ⟨_, he, by simp⟩
    have hz : z ∈ V := mem_verts.2 ⟨_, he, by simp⟩
    refine ⟨hy, fun h' => ?_, fun h' => ?_⟩
    · have := V.min'_le x hx; linarith
    · have := V.le_max' z hz; linarith
  have hlohi : lo ≠ hi := by
    obtain ⟨x, y, z, -, -, -, hxy, hyz, -, rfl⟩ := mem_apEdges.1 (hE he₀)
    have hx : x ∈ V := mem_verts.2 ⟨_, he₀, by simp⟩
    have hz : z ∈ V := mem_verts.2 ⟨_, he₀, by simp⟩
    have := V.min'_le x hx
    have := V.le_max' z hz
    intro h'; linarith
  have hsub : E.card ≤ ((V.erase lo).erase hi).card := by
    refine Finset.card_le_card_of_injOn mid ?_ ?_
    · intro e he
      obtain ⟨h1, h2, h3⟩ := key e he
      exact Finset.mem_erase.2 ⟨h3, Finset.mem_erase.2 ⟨h2, h1⟩⟩
    · intro e he f hf hef
      obtain ⟨x, y, z, hx, hy, hz, hxy, hyz, hs, rfl⟩ := mem_apEdges.1 (hE he)
      obtain ⟨x', y', z', hx', hy', hz', hxy', hyz', hs', rfl⟩ := mem_apEdges.1 (hE hf)
      have hyy : y = y' := by
        have := hef; simp only [mid_eq hxy hyz hs, mid_eq hxy' hyz' hs'] at this; exact this
      subst hyy
      rcases weakSidon h hx hz hx' hz' (by linarith) (by linarith) (by linarith) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h1; subst h2; rfl
      · exact absurd h1 (by linarith)
  have hlo : lo ∈ V := V.min'_mem hVne
  have hhi : hi ∈ V.erase lo := Finset.mem_erase.2 ⟨hlohi.symm, V.max'_mem hVne⟩
  rw [Finset.card_erase_of_mem hhi, Finset.card_erase_of_mem hlo] at hsub
  have : 2 ≤ V.card := by
    have := Finset.card_le_card (Finset.insert_subset_iff.2 ⟨hlo, Finset.singleton_subset_iff.2 (V.max'_mem hVne)⟩)
    rwa [Finset.card_pair hlohi] at this
  omega

/-- The progression hypergraph of a `(4,5)`-set is sparse. -/
lemma apEdges_sparse {F : Finset ℝ} (h : Is45 (F : Set ℝ)) : Sparse (apEdges F) := by
  intro S hS
  set ES := (apEdges F).filter (· ⊆ S)
  rcases ES.eq_empty_or_nonempty with he | hne
  · rw [he]; simpa using hS
  · have h1 : ES.card + 2 ≤ (verts ES).card := card_add_two_le h (Finset.filter_subset _ _) hne
    have h2 : verts ES ⊆ S := by
      intro x hx
      obtain ⟨_, he, hxe⟩ := mem_verts.1 hx
      exact (Finset.mem_filter.1 he).2 hxe
    have := Finset.card_le_card h2
    omega

/-! ## The lower bound `8/15` -/

/-- The progression hypergraph of a `(4,5)`-set is linear, 3-uniform and `F₇`-free. -/
lemma apEdges_inA {F : Finset ℝ} (h : Is45 (F : Set ℝ)) : InA (apEdges F) :=
  ⟨⟨fun e he => (apEdges_spec he).2, apEdges_linear h⟩, apEdges_F7Free h⟩

/-- Every `(4,5)`-set has a Sidon subset of size at least `8|A|/15`: by `E757.small_transversal`
its progression hypergraph has a transversal `T` with `15|T| ≤ 7|A|`, and `A \ T` contains no
three-term progression. -/
theorem isAdmissible_eight_fifteenths : IsAdmissible (8 / 15) := by
  intro A hA h45
  obtain ⟨F, rfl⟩ : ∃ F : Finset ℝ, (F : Set ℝ) = A := ⟨hA.toFinset, hA.coe_toFinset⟩
  have h : Is45 (F : Set ℝ) := h45
  obtain ⟨T, hT, hTv, hbound⟩ := small_transversal (apEdges_inA h) (apEdges_sparse h)
  have hvF : verts (apEdges F) ⊆ F := by
    intro x hx
    obtain ⟨e, he, hxe⟩ := mem_verts.1 hx
    exact (apEdges_spec he).1 hxe
  have hTF : T ⊆ F := Finset.Subset.trans hTv hvF
  have hbound' : 15 * T.card ≤ 7 * F.card := by
    have := Finset.card_le_card hvF
    omega
  refine ⟨((F \ T : Finset ℝ) : Set ℝ), Finset.coe_subset.2 Finset.sdiff_subset, ?_, ?_⟩
  · apply isSidon_of_free h Finset.sdiff_subset
    intro x hx y hy z hz hxy hyz hs
    have hxF := Finset.sdiff_subset hx
    have hyF := Finset.sdiff_subset hy
    have hzF := Finset.sdiff_subset hz
    obtain ⟨w, hw⟩ := hT {x, y, z} (mem_apEdges.2 ⟨x, y, z, hxF, hyF, hzF, hxy, hyz, hs, rfl⟩)
    obtain ⟨hwe, hwT⟩ := Finset.mem_inter.1 hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwe
    rcases hwe with rfl | rfl | rfl
    · exact (Finset.mem_sdiff.1 hx).2 hwT
    · exact (Finset.mem_sdiff.1 hy).2 hwT
    · exact (Finset.mem_sdiff.1 hz).2 hwT
  · rw [Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_sdiff_of_subset hTF]
    have hT' : T.card ≤ F.card := Finset.card_le_card hTF
    rw [Nat.cast_sub hT']
    have h8 : ((15 * T.card : ℕ) : ℝ) ≤ ((7 * F.card : ℕ) : ℝ) := by exact_mod_cast hbound'
    push_cast at h8
    linarith

end Erdos757EightFifteenths

theorem Conjectures.Erdos.P757 : (
letI := Classical.propDecidable;
let IsSidon (S : Set ℝ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c);
let IsAdmissible (c : ℝ) : Prop :=
  ∀ A : Set ℝ, A.Finite → (∀ B ⊆ A, B.ncard = 4 → 11 ≤ (Set.image2 (· - ·) B B).ncard) →
    ∃ S ⊆ A, IsSidon S ∧ c * (A.ncard : ℝ) ≤ (S.ncard : ℝ);
∃ c : ℝ, 9 / 17 < c ∧ IsAdmissible c
) := by
  refine ⟨(8 / 15 : ℝ), by norm_num, ?_⟩
  intro A hA h45
  obtain ⟨S, hSA, hSid, hcard⟩ :=
    Erdos757EightFifteenths.isAdmissible_eight_fifteenths hA (fun B hBA hB4 => h45 B hBA hB4)
  refine ⟨S, hSA, ?_, hcard⟩
  intro a ha b hb c hc d hd hab
  exact hSid a ha c hc b hb d hd hab
