import Mathlib

/-
The upper bound follows Sean Eberhard, Følner sequences and sum-free sets (arXiv:1401.6390).
The lower bound follows Dongchun Han and Qinghai Zhong (arXiv:2611.38923).
The close-fraction estimate is deduced from Proposition 5.4 of Koukoulopoulos and Maynard.
Attribution for the adapted Szemerédi and Duffin–Schaeffer development appears below.
-/

section

section

/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Adapted from the Apache-2.0 projects DensityHalesJewett and ShelahHalesJewett.
Original source commits:
  https://github.com/gdahia/densityhalesjewett/tree/478533c44dbfbb286362cb37e19b0ba53fdc5120
  https://github.com/gdahia/ShelahHalesJewett/tree/8a91fc0e8a9617f8ade16ccb3b56e543990c9f45
License: https://www.apache.org/licenses/LICENSE-2.0
-/

/-! # DensityHalesJewett.Subspace -/

section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/

/-!
# Combinatorial subspaces

Ranges, containment, relative density, alphabet restriction, and lines inside Mathlib's
`Combinatorics.Subspace`.
-/


open Finset Function
open Combinatorics

namespace DensityHalesJewett
namespace Subspace

variable {η α ι : Type*}

/-- Evaluation by a fixed combinatorial subspace is injective. -/
lemma injective (V : Combinatorics.Subspace η α ι) :
    Function.Injective V := by
  intro x y hxy
  funext e
  obtain ⟨i, hi⟩ := V.proper e
  simpa [V.apply_inr hi] using congrFun hxy i

/-- The finite range of a combinatorial subspace. -/
def range [Fintype (η → α)] [DecidableEq (ι → α)]
    (V : Combinatorics.Subspace η α ι) : Finset (ι → α) :=
  univ.image V

@[simp]
lemma mem_range [Fintype (η → α)] [DecidableEq (ι → α)]
    {V : Combinatorics.Subspace η α ι} {w : ι → α} :
    w ∈ range V ↔ ∃ x, V x = w := by
  simp [range]

/-- A subspace is contained in a finite word family when all its evaluations belong to it. -/
def IsContained (V : Combinatorics.Subspace η α ι) (A : Finset (ι → α)) : Prop :=
  ∀ x, V x ∈ A

/-- Compose a parameter subspace with an ambient subspace. -/
def compose (V : Combinatorics.Subspace η α ι) (W : Combinatorics.Subspace θ α η) :
    Combinatorics.Subspace θ α ι where
  idxFun i := (V.idxFun i).elim Sum.inl W.idxFun
  proper e := by
    obtain ⟨j, hj⟩ := W.proper e
    obtain ⟨i, hi⟩ := V.proper j
    refine ⟨i, ?_⟩
    simp only [hi, Sum.elim_inr, hj]

@[simp]
lemma compose_apply (V : Combinatorics.Subspace η α ι) (W : Combinatorics.Subspace θ α η)
    (x : θ → α) : compose V W x = V (W x) := by
  funext i
  cases hi : V.idxFun i <;> simp [compose, Combinatorics.Subspace.coe_apply, hi]

/-- Repeat the first `m` parameter directions to fill a larger `M`-coordinate cube. -/
def repeatInitial {m M : ℕ} (α : Type*) (hm : 1 ≤ m) (hmM : m ≤ M) :
    Combinatorics.Subspace (Fin m) α (Fin M) where
  idxFun i := Sum.inr <|
    if hi : i.val < m then ⟨i.val, hi⟩ else ⟨0, Nat.zero_lt_of_lt hm⟩
  proper e := by
    refine ⟨Fin.castLE hmM e, ?_⟩
    simp only [Fin.castLE, e.isLt, ↓reduceDIte]

@[simp]
lemma repeatInitial_map {β : Type*} {m M : ℕ} {α : Type*} (hm : 1 ≤ m) (hmM : m ≤ M)
    (f : β → α) (x : Fin m → β) :
    repeatInitial α hm hmM (f ∘ x) = f ∘ repeatInitial β hm hmM x := by
  funext i
  simp only [Function.comp_apply, (repeatInitial α hm hmM).apply_inr rfl,
    (repeatInitial β hm hmM).apply_inr rfl]

/-- Concatenate subspaces on disjoint coordinate blocks. -/
def concat (V : Combinatorics.Subspace η α ι) (W : Combinatorics.Subspace θ α κ) :
    Combinatorics.Subspace (η ⊕ θ) α (ι ⊕ κ) where
  idxFun := Sum.elim
    (fun i ↦ (V.idxFun i).elim Sum.inl (fun e ↦ Sum.inr <| Sum.inl e))
    (fun i ↦ (W.idxFun i).elim Sum.inl (fun e ↦ Sum.inr <| Sum.inr e))
  proper e := by
    cases e with
    | inl e =>
      obtain ⟨i, hi⟩ := V.proper e
      refine ⟨Sum.inl i, ?_⟩
      simp only [hi, Sum.elim_inl, Sum.elim_inr]
    | inr e =>
      obtain ⟨i, hi⟩ := W.proper e
      refine ⟨Sum.inr i, ?_⟩
      simp only [hi, Sum.elim_inr]

@[simp]
lemma concat_apply (V : Combinatorics.Subspace η α ι) (W : Combinatorics.Subspace θ α κ)
    (x : η → α) (y : θ → α) : concat V W (Sum.elim x y) =
      Sum.elim (V x) (W y) := by
  funext i
  cases i with
  | inl i => cases hi : V.idxFun i <;> simp [concat, Combinatorics.Subspace.coe_apply, hi]
  | inr i => cases hi : W.idxFun i <;> simp [concat, Combinatorics.Subspace.coe_apply, hi]

/-- Regard a line as a one-dimensional subspace parameterized by `Fin 1`. -/
def lineToSubspaceFinOne (l : Combinatorics.Line α ι) :
    Combinatorics.Subspace (Fin 1) α ι :=
  l.toSubspaceUnit.reindex finOneEquiv.symm (Equiv.refl _) (Equiv.refl _)

@[simp]
lemma lineToSubspaceFinOne_apply (l : Combinatorics.Line α ι) (x : Fin 1 → α) :
    lineToSubspaceFinOne l x = l (x 0) := by
  funext i
  simp [lineToSubspaceFinOne, Fin.eq_zero]

/-- Relative density on a subspace, defined on its parameter cube. -/
def relativeDensity [Fintype (η → α)] [DecidableEq (ι → α)]
    (V : Combinatorics.Subspace η α ι) (A : Finset (ι → α)) : ℚ≥0 :=
  (univ.filter fun x ↦ V x ∈ A).dens

/-- Ambient line structures whose evaluations are contained in a subspace. -/
def Lines [Fintype (η → α)] [DecidableEq (ι → α)]
    (V : Combinatorics.Subspace η α ι) :=
  {l : Combinatorics.Line α ι // ∀ a, l a ∈ range V}

/-- Compose a parameter-cube line with a combinatorial subspace. -/
def composeLine (V : Combinatorics.Subspace η α ι) (l : Combinatorics.Line α η) :
    Combinatorics.Line α ι where
  idxFun i := (V.idxFun i).elim some l.idxFun
  proper := by
    obtain ⟨e, he⟩ := l.proper
    obtain ⟨i, hi⟩ := V.proper e
    refine ⟨i, ?_⟩
    simp only [hi, Sum.elim_inr, he]

@[simp]
lemma composeLine_apply (V : Combinatorics.Subspace η α ι) (l : Combinatorics.Line α η)
    (a : α) : composeLine V l a = V (l a) := by
  funext i
  cases hi : V.idxFun i <;>
    simp [composeLine, Combinatorics.Line.coe_apply, Combinatorics.Subspace.coe_apply, hi]

/-- Regard the composite of a parameter line with a subspace as a line in that subspace. -/
def composeLineToLines [Fintype (η → α)] [DecidableEq (ι → α)]
    (V : Combinatorics.Subspace η α ι) (l : Combinatorics.Line α η) : Lines V :=
  ⟨composeLine V l, fun a ↦ mem_range.mpr ⟨l a, (composeLine_apply V l a).symm⟩⟩

/-- The canonical parameter word representing a point of a line contained in a subspace. -/
noncomputable def parameterWord [Fintype (η → α)] [DecidableEq (ι → α)]
    (V : Combinatorics.Subspace η α ι) (q : Lines V) (a : α) : η → α :=
  Classical.choose <| mem_range.mp (q.2 a)

lemma parameterWord_apply [Fintype (η → α)] [DecidableEq (ι → α)]
    {V : Combinatorics.Subspace η α ι} (q : Lines V) (a : α) :
    V (parameterWord V q a) = q.1 a :=
  Classical.choose_spec <| mem_range.mp (q.2 a)

/-- A chosen coordinate on which a subspace realizes a given parameter direction. -/
noncomputable def properCoordinate (V : Combinatorics.Subspace η α ι) (e : η) : ι :=
  Classical.choose <| V.proper e

lemma properCoordinate_spec (V : Combinatorics.Subspace η α ι) (e : η) :
    V.idxFun (properCoordinate V e) = Sum.inr e :=
  Classical.choose_spec <| V.proper e

/-- Recover the parameter-cube line underlying an ambient line contained in a subspace. -/
noncomputable def uncomposeLine [Fintype (η → α)] [DecidableEq (ι → α)] [Nontrivial α]
    (V : Combinatorics.Subspace η α ι) (q : Lines V) : Combinatorics.Line α η where
  idxFun e := q.1.idxFun (properCoordinate V e)
  proper := by
    obtain ⟨j, hj⟩ := q.1.proper
    cases hVj : V.idxFun j with
    | inl b =>
      obtain ⟨a, hab⟩ := exists_ne b
      refine absurd ?_ hab
      rw [← q.1.apply_none a j hj, ← parameterWord_apply q a]
      exact V.apply_inl hVj
    | inr e =>
      cases hq : q.1.idxFun (properCoordinate V e) with
      | none => exact ⟨e, hq⟩
      | some c =>
        obtain ⟨a, hac⟩ := exists_ne c
        exact absurd (by rw [← q.1.apply_none a j hj, ← q.1.apply_some hq,
          ← parameterWord_apply q a, V.apply_inr (properCoordinate_spec V e),
          V.apply_inr hVj]) hac

lemma uncomposeLine_apply [Fintype (η → α)] [DecidableEq (ι → α)] [Nontrivial α]
    {V : Combinatorics.Subspace η α ι} (q : Lines V) (a : α) :
    V (uncomposeLine V q a) = q.1 a := by
  funext i
  cases hi : V.idxFun i with
  | inl b => rw [V.apply_inl hi, ← parameterWord_apply q a, V.apply_inl hi]
  | inr e =>
    rw [V.apply_inr hi]
    change q.1 a (properCoordinate V e) = q.1 a i
    rw [← parameterWord_apply q a, V.apply_inr (properCoordinate_spec V e), V.apply_inr hi]

/-- Composition with a subspace identifies parameter-cube lines with ambient lines contained in
the subspace. -/
noncomputable def linesEquiv [Fintype (η → α)] [DecidableEq (ι → α)]
    [Nontrivial α] (V : Combinatorics.Subspace η α ι) :
    Combinatorics.Line α η ≃ Lines V where
  toFun := composeLineToLines V
  invFun := uncomposeLine V
  left_inv := by
    intro l
    apply Combinatorics.Line.coe_injective
    funext a
    apply injective V
    rw [uncomposeLine_apply]
    exact composeLine_apply V l a
  right_inv := by
    intro q
    apply Subtype.ext
    change composeLine V (uncomposeLine V q) = q.1
    apply Combinatorics.Line.coe_injective
    funext a
    rw [composeLine_apply]
    exact uncomposeLine_apply q a

/-- Map a parameter-cube line to the corresponding ambient line in a subspace. -/
def mapLine (V : Combinatorics.Subspace η α ι) (l : Combinatorics.Line α η) :
    Combinatorics.Line α ι :=
  composeLine V l

lemma mapLine_eq_composeLine (V : Combinatorics.Subspace η α ι) (l : Combinatorics.Line α η) :
    mapLine V l = composeLine V l :=
  rfl

@[simp]
lemma mapLine_apply (V : Combinatorics.Subspace η α ι) (l : Combinatorics.Line α η)
    (a : α) : mapLine V l a = V (l a) :=
  composeLine_apply V l a

/-- Restrict the variable letters of a subspace along an alphabet embedding. -/
def restrictAlphabet {β : Type*} [Fintype (η → β)] [DecidableEq (ι → α)]
    (V : Combinatorics.Subspace η α ι) (e : β ↪ α) : Finset (ι → α) :=
  univ.image fun x ↦ V (e ∘ x)

/-- Apply a map to the fixed letters of a subspace. -/
def map {β : Type*} (f : α → β) (V : Combinatorics.Subspace η α ι) :
    Combinatorics.Subspace η β ι where
  idxFun i := (V.idxFun i).map f id
  proper e := by
    obtain ⟨i, hi⟩ := V.proper e
    exact ⟨i, by simp [hi]⟩

@[simp]
lemma map_apply {β : Type*} (f : α → β) (V : Combinatorics.Subspace η α ι) (x : η → α) :
    map f V (f ∘ x) = f ∘ V x := by
  funext i
  cases hi : V.idxFun i <;> simp [map, Combinatorics.Subspace.coe_apply, hi]

/-- Fix suffix coordinates of a subspace. -/
def fixSuffix {κ : Type*} (V : Combinatorics.Subspace η α ι) (y : κ → α) :
    Combinatorics.Subspace η α (ι ⊕ κ) where
  idxFun := Sum.elim V.idxFun (Sum.inl ∘ y)
  proper e := by
    obtain ⟨i, hi⟩ := V.proper e
    exact ⟨Sum.inl i, hi⟩

@[simp]
lemma fixSuffix_apply {κ : Type*} (V : Combinatorics.Subspace η α ι) (y : κ → α) (x : η → α) :
    fixSuffix V y x = Sum.elim (V x) y := by
  funext i
  cases i <;> simp [fixSuffix, Combinatorics.Subspace.coe_apply]

/-- Fix suffix coordinates and transport the ambient coordinates along an equivalence. -/
def fixSuffixReindex {κ ζ : Type*} (e : ι ⊕ κ ≃ ζ) (V : Combinatorics.Subspace η α ι)
    (y : κ → α) : Combinatorics.Subspace η α ζ :=
  (fixSuffix V y).reindex (Equiv.refl _) (Equiv.refl _) e

@[simp]
lemma fixSuffixReindex_apply {κ ζ : Type*} (e : ι ⊕ κ ≃ ζ) (V : Combinatorics.Subspace η α ι)
    (y : κ → α) (x : η → α) : fixSuffixReindex e V y x = Sum.elim (V x) y ∘ e.symm := by
  funext i
  simp [fixSuffixReindex, Combinatorics.Subspace.reindex_apply]

end Subspace

/-- Fix the coordinates outside a designated block, keeping a subspace on the block. -/
def transportSubspace {α η ι ω ν : Type*} (e : ι ≃ ω ⊕ ν) (z : ω → α)
    (V : Combinatorics.Subspace η α ν) : Combinatorics.Subspace η α ι where
  idxFun c := Sum.elim (fun a ↦ Sum.inl (z a)) V.idxFun (e c)
  proper x := by
    obtain ⟨c, hc⟩ := V.proper x
    exact ⟨e.symm (Sum.inr c), by simp only [Equiv.apply_symm_apply, Sum.elim_inr, hc]⟩

@[simp]
lemma transportSubspace_apply {α η ι ω ν : Type*} (e : ι ≃ ω ⊕ ν) (z : ω → α)
    (V : Combinatorics.Subspace η α ν) (x : η → α) :
    transportSubspace e z V x = Sum.elim z (V x) ∘ e := by
  funext c
  simp only [Combinatorics.Subspace.coe_apply, transportSubspace, Function.comp_apply]
  cases e c <;> simp only [Sum.elim_inl, Sum.elim_inr, id_eq, Combinatorics.Subspace.coe_apply]

/-- The preimage of a word family in a subspace parameter cube. -/
noncomputable def parameterPreimage {η α ι : Type*} [Fintype (η → α)]
    (V : Combinatorics.Subspace η α ι) (D : Finset (ι → α)) : Finset (η → α) := by
  classical
  apply univ.filter
  intro x
  exact V x ∈ D

end DensityHalesJewett
end

/-! # DensityHalesJewett.Word -/

section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/

/-!
# Finite word spaces

Uniform density, fibers, and elementary averaging results used in the density Hales--Jewett
argument. We use `Finset.dens` for uniform density, `Sum.elim` to concatenate words on disjoint
coordinate types, and `Equiv.sumArrowEquivProdArrow` for the underlying decomposition of a word on
a sum of coordinate types.
-/


open Finset
open scoped BigOperators

namespace DensityHalesJewett

/-- The fiber of a word family above a fixed initial segment. Words on a sum of coordinate types are
concatenations `Sum.elim x y` of their two parts. -/
def fiber {α ι κ : Type*} [Fintype (κ → α)] [DecidableEq (ι ⊕ κ → α)]
    (A : Finset (ι ⊕ κ → α)) (x : ι → α) : Finset (κ → α) :=
  univ.filter fun y ↦ Sum.elim x y ∈ A

@[simp]
lemma mem_fiber {α ι κ : Type*} [Fintype (κ → α)] [DecidableEq (ι ⊕ κ → α)]
    {A : Finset (ι ⊕ κ → α)} {x : ι → α} {y : κ → α} :
    y ∈ fiber A x ↔ Sum.elim x y ∈ A := by
  simp [fiber]

/-- Uniform density is the average of the uniform densities of the fibers. -/
lemma average_density_fiber {α ι κ : Type*} [Fintype (ι → α)] [Fintype (κ → α)]
    [Fintype (ι ⊕ κ → α)] [DecidableEq (ι ⊕ κ → α)]
    (A : Finset (ι ⊕ κ → α)) :
    (𝔼 x : ι → α, ((fiber A x).dens : ℝ)) = (A.dens : ℝ) := by
  classical
  simp_rw [← expect_indicator_one]
  rw [← expect_product']
  apply expect_equiv (Equiv.sumArrowEquivProdArrow ι κ α).symm
  · simp
  · rintro ⟨x, y⟩ -
    simp [Set.indicator_apply, Equiv.sumArrowEquivProdArrow]

/-- A function bounded above by one with average at least `a` is at least `b < a` on a set of
density at least `(a - b) / (1 - b)`. -/
lemma density_ge_threshold {X : Type*} [Fintype X] [Nonempty X]
    {f : X → ℝ} {a b : ℝ} (hf₁ : ∀ x, f x ≤ 1)
    (hba : b < a) (havg : a ≤ 𝔼 x : X, f x) :
    (a - b) / (1 - b) ≤
      ((univ.filter fun x ↦ b ≤ f x).dens : ℝ) := by
  classical
  let H := univ.filter fun x ↦ b ≤ f x
  change (a - b) / (1 - b) ≤ (H.dens : ℝ)
  have h1b : 0 < 1 - b := by
    rw [sub_pos]
    exact hba.trans_le <| havg.trans <|
      expect_le univ_nonempty fun x _ ↦ hf₁ x
  rw [div_le_iff₀ h1b, sub_le_iff_le_add]
  apply havg.trans
  convert expect_le_expect (s := univ) (f := f)
    (g := fun x ↦ b + (1 - b) * Set.indicator (H : Set X) 1 x) ?_ using 1
  · symm
    rw [expect_add_distrib]
    simp only [Fintype.expect_const, ← mul_expect, expect_indicator_one]
    ring
  · intro x _
    by_cases hx : b ≤ f x <;> simp [H, hx] <;> linarith [hf₁ x]

end DensityHalesJewett
end

/-! # DensityHalesJewett.UniformFibers -/

section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/

/-!
# Preliminary density lemmas

Multidimensional density Hales--Jewett, uniform fibers, and the restricted-alphabet subspace
lemma. All subspaces below are Mathlib's `Combinatorics.Subspace`.

Lemmas that use density Hales--Jewett over `k` letters take a bound `F` for it, `IsDHJBound k F`,
and their dimensions are explicit in `F`.
-/


open Finset
open Combinatorics
open scoped BigOperators

namespace DensityHalesJewett

/-- `n` is a dimension in which density Hales--Jewett holds for `k` letters and density `δ`: every
set of at least `δ * k ^ n` words of length `n` over `k` letters contains a combinatorial line. -/
def IsDHJDimension (k : ℕ) (δ : ℝ) (n : ℕ) : Prop :=
  ∀ A : Finset (Fin n → Fin k), δ * (k : ℝ) ^ n ≤ #A →
    ∃ l : Combinatorics.Line (Fin k) (Fin n), ∀ a, l a ∈ A

/-- A dimension in which density Hales--Jewett holds for a density also works for every larger
density. -/
lemma IsDHJDimension.mono {k n : ℕ} {δ ρ : ℝ} (h : IsDHJDimension k δ n) (hδρ : δ ≤ ρ) :
    IsDHJDimension k ρ n :=
  fun A hA ↦ h A ((mul_le_mul_of_nonneg_right hδρ (by positivity)).trans hA)

/-- `F` is a bound for density Hales--Jewett over `k` letters: for every density `δ > 0`, it holds
in every dimension `n ≥ F δ`. -/
def IsDHJBound (k : ℕ) (F : ℝ → ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ n, F δ ≤ n → IsDHJDimension k δ n

namespace Subspace

/-- The one-dimensional case of multidimensional density Hales--Jewett. -/
lemma exists_one_of_density {k n : ℕ} {δ : ℝ} (h : IsDHJDimension k δ n)
    {A : Finset (Fin n → Fin k)} (hA : δ * (k : ℝ) ^ n ≤ #A) :
    ∃ V : Combinatorics.Subspace (Fin 1) (Fin k) (Fin n), IsContained V A := by
  obtain ⟨l, hl⟩ := h A hA
  refine ⟨lineToSubspaceFinOne l, ?_⟩
  intro x
  simpa using hl (x 0)

/-- A line is equivalently an `Option`-valued index word with at least one variable
coordinate. -/
private noncomputable def lineIndexEquiv (α ι : Type*) :
    Combinatorics.Line α ι ≃
      {f : ι → Option α // ¬ ∀ i, f i ≠ none} where
  toFun l := ⟨l.idxFun, by simpa using l.proper⟩
  invFun f := ⟨f, by simpa using f.property⟩
  left_inv l := by cases l; rfl
  right_inv _ := Subtype.ext rfl

/-- An index word with no variable coordinate is equivalently an ordinary alphabet word. -/
private noncomputable def fixedIndexWordEquiv (α ι : Type*) [Nonempty α] :
    {f : ι → Option α // ∀ i, f i ≠ none} ≃ (ι → α) where
  toFun f i := (f.1 i).getD (Classical.arbitrary α)
  invFun x := ⟨some ∘ x, by simp⟩
  left_inv f := by
    refine Subtype.ext (funext ?_)
    intro i
    cases hi : f.1 i with
    | none => exact (f.2 i hi).elim
    | some b => simp [hi]
  right_inv x := by simp

/-- The exact number of combinatorial line structures in a nonempty finite-alphabet word cube. -/
lemma card_line {k : ℕ} (m : ℕ) (hk : 0 < k)
    [Fintype (Combinatorics.Line (Fin k) (Fin m))] :
    Fintype.card (Combinatorics.Line (Fin k) (Fin m)) = (k + 1) ^ m - k ^ m := by
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [Fintype.card_congr (lineIndexEquiv (Fin k) (Fin m)),
    Fintype.card_subtype_compl (fun f : Fin m → Option (Fin k) ↦ ∀ i, f i ≠ none),
    Fintype.card_pi_const, Fintype.card_option, Fintype.card_fin,
    Fintype.card_congr (fixedIndexWordEquiv (Fin k) (Fin m)),
    Fintype.card_pi_const, Fintype.card_fin]

/-- The finite enumeration of line structures induced by their index words. -/
noncomputable abbrev lineFintype (k m : ℕ) : Fintype (Combinatorics.Line (Fin k) (Fin m)) :=
  Fintype.ofInjective (fun l ↦ l.idxFun) fun l₁ l₂ h ↦ by
    cases l₁
    cases l₂
    cases h
    rfl

/-- A subspace over the empty alphabet, obtained by repeating parameter coordinates. -/
def emptyAlphabetSubspace {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    Combinatorics.Subspace (Fin m) (Fin 0) (Fin n) where
  idxFun i := Sum.inr ⟨i.val % m, Nat.mod_lt _ (Nat.zero_lt_of_lt hm)⟩
  proper e := ⟨Fin.castLE hmn e, by simp [Nat.mod_eq_of_lt e.isLt]⟩

/-- Convert the cardinal density hypothesis to the normalized finite-set density inequality. -/
lemma density_le_of_card_le {k n : ℕ} (hk : 0 < k) {δ : ℝ}
    {A : Finset (Fin n → Fin k)} (hA : δ * (k : ℝ) ^ n ≤ #A) :
    δ ≤ (A.dens : ℝ) := by
  rw [nnratCast_dens, le_div_iff₀ (by simp [hk])]
  simpa using hA

/-- Convert a normalized density lower bound back to the cardinal form used by the
density Hales--Jewett assertion. -/
lemma card_le_of_density_le {k n : ℕ} (hk : 0 < k) {δ : ℝ}
    {A : Finset (Fin n → Fin k)} (hA : δ ≤ (A.dens : ℝ)) :
    δ * (k : ℝ) ^ n ≤ #A := by
  rw [nnratCast_dens, le_div_iff₀ (by simp [hk])] at hA
  simpa using hA

/-- One fiber of a map to a finite nonempty type has at least the average relative density. -/
lemma exists_fiber_density {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (s : Finset X) (f : X → Y) :
    ∃ y, (s.filter fun x ↦ f x = y).dens ≥ (s.dens : ℝ) / Fintype.card Y := by
  obtain ⟨y, -, hy⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to (fun _ _ ↦ mem_univ _)
    univ_nonempty (s := s) (f := f) (b := (#s : ℝ) / Fintype.card Y) (by simp [mul_div_cancel₀])
  refine ⟨y, ?_⟩
  rw [ge_iff_le, nnratCast_dens, nnratCast_dens, div_right_comm]
  gcongr

/-- At least half the ambient density lies on prefixes with fiber density at least half as large. -/
lemma half_density_prefixes {k p q : ℕ} (hk : 0 < k) {δ : ℝ} (hδ : 0 < δ)
    {A : Finset (Fin p ⊕ Fin q → Fin k)} (hA : δ ≤ (A.dens : ℝ)) :
    δ / 2 ≤
      ((univ.filter fun x : Fin p → Fin k ↦ δ / 2 ≤ ((fiber A x).dens : ℝ)).dens : ℝ) := by
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hδ₁ : δ ≤ 1 := hA.trans (by exact_mod_cast dens_le_one)
  refine le_trans ?_ (density_ge_threshold (fun x ↦ by exact_mod_cast dens_le_one)
    (by linarith : δ / 2 < δ) (by rwa [average_density_fiber]))
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- A dense suffix fiber contains a line whose points remain in the ambient family. -/
lemma exists_line_of_fiber_density {k p q : ℕ} (hk : 0 < k) {δ : ℝ}
    (hq : IsDHJDimension k δ q)
    {A : Finset (Fin p ⊕ Fin q → Fin k)} {x : Fin p → Fin k}
    (hx : δ ≤ ((fiber A x).dens : ℝ)) :
    ∃ l : Combinatorics.Line (Fin k) (Fin q), ∀ a, Sum.elim x (l a) ∈ A := by
  obtain ⟨l, hl⟩ := hq (fiber A x) (card_le_of_density_le hk hx)
  exact ⟨l, fun a ↦ mem_fiber.mp (hl a)⟩

/-- Density Hales--Jewett in many slices, followed by pigeonhole on lines: if a set `B` of indices
of density at least `ρ > 0` has slices of density at least `δ`, in a dimension `q` where density
Hales--Jewett holds at density `δ`, then one line lies in the slices over a set of indices of
density at least `ρ` divided by the number of lines. -/
lemma exists_line_forall_mem_slices {P : Type*} [Fintype P] {k q : ℕ} (hk : 0 < k) {δ ρ : ℝ}
    (hq : IsDHJDimension k δ q) (S : P → Finset (Fin q → Fin k)) {B : Finset P} (hρ : 0 < ρ)
    (hB : ρ ≤ (B.dens : ℝ)) (hS : ∀ y ∈ B, δ ≤ ((S y).dens : ℝ)) :
    ∃ l : Combinatorics.Line (Fin k) (Fin q),
      ρ / ((k + 1) ^ q - k ^ q : ℕ) ≤ ((univ.filter fun y ↦ ∀ a, l a ∈ S y).dens : ℝ) := by
  classical
  let := lineFintype k q
  have hline (y : P) (hy : y ∈ B) : ∃ l : Combinatorics.Line (Fin k) (Fin q), ∀ a, l a ∈ S y :=
    hq (S y) (card_le_of_density_le hk (hS y hy))
  obtain ⟨y₀, hy₀⟩ := (dens_pos (s := B)).1 (by exact_mod_cast hρ.trans_le hB)
  have : Nonempty (Combinatorics.Line (Fin k) (Fin q)) := ⟨(hline y₀ hy₀).choose⟩
  choose! lineAt hlineAt using hline
  obtain ⟨l, hl⟩ := exists_fiber_density B lineAt
  refine ⟨l, le_trans ?_ (hl.trans ?_)⟩
  · rw [← card_line q hk]
    gcongr
  · refine mod_cast dens_le_dens ?_
    intro y hy
    obtain ⟨hyB, rfl⟩ := mem_filter.1 hy
    simpa using hlineAt y hyB

/-- One suffix line is complete above a positive-density family of prefixes. -/
lemma exists_common_dense_line {k p q : ℕ} (hk : 0 < k)
    {δ : ℝ} (hδ : 0 < δ) (hq : IsDHJDimension k (δ / 2) q)
    {A : Finset (Fin p ⊕ Fin q → Fin k)} (hA : δ ≤ (A.dens : ℝ)) :
    ∃ l : Combinatorics.Line (Fin k) (Fin q),
      δ / (2 * ((k + 1) ^ q - k ^ q : ℕ)) ≤
        ((univ.filter fun x : Fin p → Fin k ↦ ∀ a, Sum.elim x (l a) ∈ A).dens : ℝ) := by
  obtain ⟨l, hl⟩ := exists_line_forall_mem_slices hk hq (fiber A) (half_pos hδ)
    (half_density_prefixes hk hδ hA) fun x hx ↦ (mem_filter.1 hx).2
  exact ⟨l, by simpa [div_div] using hl⟩

/-- Split the coordinates of a word family into a initial segment and a suffix along a cut equivalence. -/
def splitWords {alphabet p q n : ℕ} (e : Fin p ⊕ Fin q ≃ Fin n)
    (A : Finset (Fin n → Fin alphabet)) : Finset (Fin p ⊕ Fin q → Fin alphabet) :=
  A.map (e.arrowCongr (Equiv.refl (Fin alphabet))).symm.toEmbedding

@[simp]
lemma mem_splitWords {alphabet p q n : ℕ} {e : Fin p ⊕ Fin q ≃ Fin n}
    {A : Finset (Fin n → Fin alphabet)} {w : Fin p ⊕ Fin q → Fin alphabet} :
    w ∈ splitWords e A ↔ w ∘ e.symm ∈ A := by
  rw [splitWords, mem_map_equiv, Equiv.symm_symm]
  rfl

@[simp]
lemma dens_splitWords {alphabet p q n : ℕ} (e : Fin p ⊕ Fin q ≃ Fin n)
    (A : Finset (Fin n → Fin alphabet)) : (splitWords e A).dens = A.dens := by
  rw [splitWords, dens_map_equiv]

/-- The canonical cut equivalence associated with a decomposition of the ambient dimension. -/
def cutEquiv {p q n : ℕ} (h : p + q = n) : Fin p ⊕ Fin q ≃ Fin n :=
  finSumFinEquiv.trans (finCongr h)

/-- A dimension for multidimensional density Hales--Jewett over `k` letters, by induction on the
dimension `m` of the subspace sought, given a bound `F` for density Hales--Jewett over `k`
letters. -/
noncomputable def densityBound (k : ℕ) (F : ℝ → ℕ) : ℕ → ℝ → ℕ
  | 0, _ => 0
  | 1, δ => F δ
  | m + 2, δ =>
    densityBound k F (m + 1)
        (δ / (2 * ((k + 1) ^ max 1 (F (δ / 2)) - k ^ max 1 (F (δ / 2)) : ℕ))) +
      max 1 (F (δ / 2))

lemma densityBound_succ (k : ℕ) (F : ℝ → ℕ) {m : ℕ} (hm : 1 ≤ m) (δ : ℝ) :
    densityBound k F (m + 1) δ =
      densityBound k F m
          (δ / (2 * ((k + 1) ^ max 1 (F (δ / 2)) - k ^ max 1 (F (δ / 2)) : ℕ))) +
        max 1 (F (δ / 2)) := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rfl

/-- An `m`-dimensional subspace of the initial segment coordinates and a line of the suffix coordinates
whose concatenations all lie in a family give an `(m + 1)`-dimensional subspace in it. -/
private lemma exists_isContained_of_concat_mem {k m p q n : ℕ} {e : Fin p ⊕ Fin q ≃ Fin n}
    {A : Finset (Fin n → Fin k)} {V : Combinatorics.Subspace (Fin m) (Fin k) (Fin p)}
    {l : Combinatorics.Line (Fin k) (Fin q)} (h : ∀ x a, Sum.elim (V x) (l a) ∈ splitWords e A) :
    ∃ W : Combinatorics.Subspace (Fin (m + 1)) (Fin k) (Fin n), IsContained W A := by
  refine ⟨(concat V (lineToSubspaceFinOne l)).reindex finSumFinEquiv (Equiv.refl _) e, ?_⟩
  intro z
  have hz : z ∘ finSumFinEquiv = Sum.elim (fun i ↦ z (Fin.castAdd 1 i)) fun _ ↦ z (Fin.last m) := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => rw [Fin.eq_zero i]; rfl
  convert mem_splitWords.1 (h (fun i ↦ z (Fin.castAdd 1 i)) (z (Fin.last m))) using 1
  funext i
  simp [Combinatorics.Subspace.reindex_apply, hz]

/-- Multidimensional density Hales--Jewett: in every dimension `n ≥ densityBound k F m δ`, a family
of density `δ` over `k` letters contains an `m`-dimensional subspace. -/
lemma exists_of_density {k : ℕ} (hk : 0 < k) {F : ℝ → ℕ} (hF : IsDHJBound k F)
    {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : densityBound k F m δ ≤ n)
    {A : Finset (Fin n → Fin k)} (hA : δ * (k : ℝ) ^ n ≤ #A) :
    ∃ V : Combinatorics.Subspace (Fin m) (Fin k) (Fin n), IsContained V A := by
  classical
  induction m, hm using Nat.le_induction generalizing δ n with
  | base => exact exists_one_of_density (hF δ hδ n hn) hA
  | succ m hm ih =>
    rw [densityBound_succ k F hm] at hn
    set q := max 1 (F (δ / 2))
    have hpq : n - q + q = n := Nat.sub_add_cancel (by omega)
    obtain ⟨l, hl⟩ := exists_common_dense_line (A := splitWords (cutEquiv hpq) A) hk hδ
      (hF _ (half_pos hδ) q (le_max_right _ _)) (by simpa using density_le_of_card_le hk hA)
    obtain ⟨V, hV⟩ := ih (div_pos hδ (mul_pos two_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt
      (Nat.pow_lt_pow_left (lt_add_one k) (by positivity)))))) (by omega)
      (card_le_of_density_le hk hl)
    exact exists_isContained_of_concat_mem fun x ↦ (mem_filter.1 (hV x)).2

/-- The subspace of a coordinate block whose parameter directions are all of its coordinates. -/
def blockSubspace (α : Type*) (m : ℕ) : Combinatorics.Subspace (Fin m) α (Fin m) where
  idxFun i := Sum.inr i
  proper e := ⟨e, rfl⟩

@[simp]
lemma blockSubspace_apply {α : Type*} {m : ℕ} (x : Fin m → α) : blockSubspace α m x = x := by
  funext i
  exact (blockSubspace α m).apply_inr rfl

/-- Prepend a fixed block of letters to the coordinates of a subspace. -/
def prependFixed {α η : Type*} {m p : ℕ} (u : Fin m → α)
    (V : Combinatorics.Subspace η α (Fin p)) : Combinatorics.Subspace η α (Fin (m + p)) :=
  transportSubspace finSumFinEquiv.symm u V

@[simp]
lemma prependFixed_apply {α η : Type*} {m p : ℕ} (u : Fin m → α)
    (V : Combinatorics.Subspace η α (Fin p)) (x : η → α) :
    prependFixed u V x = Sum.elim u (V x) ∘ finSumFinEquiv.symm :=
  transportSubspace_apply finSumFinEquiv.symm u V x

/-- Regroup a cut of the coordinates following a fixed block. -/
def prependCoords {m p q r : ℕ} (e : Fin p ⊕ Fin q ≃ Fin r) :
    Fin (m + p) ⊕ Fin q ≃ Fin m ⊕ Fin r :=
  ((finSumFinEquiv.symm.sumCongr (Equiv.refl (Fin q))).trans
      (Equiv.sumAssoc (Fin m) (Fin p) (Fin q))).trans ((Equiv.refl (Fin m)).sumCongr e)

/-- Prepend a fixed coordinate block to a cut of the remaining coordinates. -/
def prependCut {m p q r n : ℕ} (h : m + r = n) (e : Fin p ⊕ Fin q ≃ Fin r) :
    Fin (m + p) ⊕ Fin q ≃ Fin n :=
  (prependCoords e).trans (cutEquiv h)

/-- Regrouping the coordinates identifies a prepended word with the concatenation of the fixed
block and the cut word. -/
lemma concat_prependFixed {alphabet η m p q r : ℕ} (e : Fin p ⊕ Fin q ≃ Fin r)
    (u : Fin m → Fin alphabet) (V : Combinatorics.Subspace (Fin η) (Fin alphabet) (Fin p))
    (x : Fin η → Fin alphabet) (y : Fin q → Fin alphabet) :
    Sum.elim (prependFixed u V x) y ∘ (prependCoords e).symm =
      Sum.elim u (Sum.elim (V x) y ∘ e.symm) := by
  funext s
  cases s with
  | inl a => simp [prependCoords]
  | inr b =>
      cases hb : e.symm b <;> simp [prependCoords, hb]

/-- The same identification stated for the cut of the ambient coordinates. -/
lemma concat_prependFixed_cut {alphabet η m p q r n : ℕ} (h : m + r = n)
    (e : Fin p ⊕ Fin q ≃ Fin r) (u : Fin m → Fin alphabet)
    (V : Combinatorics.Subspace (Fin η) (Fin alphabet) (Fin p))
    (x : Fin η → Fin alphabet) (y : Fin q → Fin alphabet) :
    Sum.elim (prependFixed u V x) y ∘ (prependCut h e).symm =
      Sum.elim u (Sum.elim (V x) y ∘ e.symm) ∘
        (cutEquiv h).symm := by
  rw [← concat_prependFixed e u V x y]
  rfl

/-- The suffix fibers of a prepended cut are the suffix fibers of the family already restricted
to the fixed initial segment block. -/
lemma fiber_splitWords_prependCut {alphabet η m p q r n : ℕ} (h : m + r = n)
    (e : Fin p ⊕ Fin q ≃ Fin r) (A : Finset (Fin n → Fin alphabet)) (u : Fin m → Fin alphabet)
    (V : Combinatorics.Subspace (Fin η) (Fin alphabet) (Fin p)) (x : Fin η → Fin alphabet) :
    fiber (splitWords (prependCut h e) A) (prependFixed u V x) =
      fiber (splitWords e (fiber (splitWords (cutEquiv h) A) u)) (V x) := by
  ext y
  simp only [mem_fiber, mem_splitWords]
  rw [concat_prependFixed_cut]

/-- A initial segment fiber sparser than the ambient density by `ε` forces another initial segment fiber denser
than the ambient density by a fixed amount. -/
lemma exists_denser_fiber {alphabet m q : ℕ} (halphabet : 0 < alphabet) {ε : ℝ} (hε : 0 < ε)
    {A : Finset (Fin m ⊕ Fin q → Fin alphabet)} {u₀ : Fin m → Fin alphabet}
    (hu₀ : ((fiber A u₀).dens : ℝ) < (A.dens : ℝ) - ε) :
    ∃ u, (A.dens : ℝ) + ε / (alphabet : ℝ) ^ m ≤ ((fiber A u).dens : ℝ) := by
  by_contra! h
  have hpow : (0 : ℝ) < (alphabet : ℝ) ^ m := pow_pos (Nat.cast_pos.2 halphabet) m
  have hsum : ∑ u : Fin m → Fin alphabet,
      ((A.dens : ℝ) + ε / (alphabet : ℝ) ^ m - (fiber A u).dens) = ε := by
    rw [sum_sub_distrib, sum_const, ← card_mul_expect, average_density_fiber, card_univ,
      nsmul_eq_mul]
    simp only [Fintype.card_pi_const, Fintype.card_fin, Nat.cast_pow]
    rw [mul_add, mul_div_cancel₀ _ hpow.ne']
    ring
  linarith [(single_le_sum (fun u _ ↦ sub_nonneg.2 (h u).le) (mem_univ u₀)).trans_eq hsum,
    div_pos hε hpow]

/-- Every word family in dimension `n` has a cut into a initial segment and a nonempty suffix, and a subspace
of the initial segment above which all fibers are almost as dense as the whole family. -/
def VariableCutFibersSufficient (alphabet dimension : ℕ) (ε : ℝ) (n : ℕ) : Prop :=
  ∀ A : Finset (Fin n → Fin alphabet),
    ∃ p q : ℕ, ∃ e : Fin p ⊕ Fin q ≃ Fin n, 0 < q ∧
      ∃ V : Combinatorics.Subspace (Fin dimension) (Fin alphabet) (Fin p),
        ∀ x, (A.dens : ℝ) - ε ≤ ((fiber (splitWords e A) (V x)).dens : ℝ)

/-- Cutting off a first block of coordinates either leaves every suffix fiber almost as dense as the
family, or gives a suffix fiber denser than the family by `ε / alphabet ^ dimension`. -/
private lemma forall_or_exists_denser_fiber {alphabet dimension r n : ℕ} (halphabet : 0 < alphabet)
    {ε : ℝ} (hε : 0 < ε) (hd : dimension + r = n) (A : Finset (Fin n → Fin alphabet)) :
    (∀ u, (A.dens : ℝ) - ε ≤ ((fiber (splitWords (cutEquiv hd) A) u).dens : ℝ)) ∨
      ∃ u, (A.dens : ℝ) + ε / (alphabet : ℝ) ^ dimension ≤
        ((fiber (splitWords (cutEquiv hd) A) u).dens : ℝ) := by
  rw [or_iff_not_imp_left, not_forall]
  rintro ⟨u₀, hu₀⟩
  simpa using exists_denser_fiber halphabet hε (A := splitWords (cutEquiv hd) A) (u₀ := u₀)
    (by rw [dens_splitWords]; exact not_le.1 hu₀)

/-- The variable-cut lemma by density increments: as long as at most `t` increments of
`ε / alphabet ^ dimension` fit below density one, `t + 1` blocks of `dimension` coordinates
suffice. Each block either leaves all suffix fibers almost as dense as the family, or passes to a
denser suffix fiber. -/
private lemma exists_variableCut_of_one_le_add_mul {alphabet dimension : ℕ}
    (halphabet : 0 < alphabet) {ε : ℝ} (hε : 0 < ε) (t : ℕ) {n : ℕ}
    (hn : dimension * (t + 1) < n) (A : Finset (Fin n → Fin alphabet))
    (hA : 1 ≤ (A.dens : ℝ) + t * (ε / (alphabet : ℝ) ^ dimension)) :
    ∃ p q : ℕ, ∃ e : Fin p ⊕ Fin q ≃ Fin n, 0 < q ∧
      ∃ V : Combinatorics.Subspace (Fin dimension) (Fin alphabet) (Fin p),
        ∀ x, (A.dens : ℝ) - ε ≤ ((fiber (splitWords e A) (V x)).dens : ℝ) := by
  induction t using Nat.strong_induction_on generalizing n A with
  | _ t ih =>
    have hdn : dimension < n := (Nat.le_mul_of_pos_right _ t.succ_pos).trans_lt hn
    have hd : dimension + (n - dimension) = n := by omega
    obtain h | ⟨u, hu⟩ := forall_or_exists_denser_fiber halphabet hε hd A
    · exact ⟨dimension, n - dimension, cutEquiv hd, by omega, blockSubspace _ dimension,
        by simpa using h⟩
    have hε' := div_pos hε (pow_pos (Nat.cast_pos.2 halphabet) dimension)
    obtain _ | t := t
    · rw [Nat.cast_zero, zero_mul, add_zero] at hA
      linarith [hu.trans (by exact_mod_cast dens_le_one : _ ≤ (1 : ℝ))]
    obtain ⟨p, q, e, hq, V, hV⟩ := ih t (lt_add_one t)
      (Nat.lt_sub_of_add_lt (by rwa [mul_add_one] at hn)) (fiber (splitWords (cutEquiv hd) A) u)
      (by rw [Nat.cast_add_one] at hA; linarith)
    refine ⟨dimension + p, q, prependCut hd e, hq, prependFixed u V, ?_⟩
    intro x
    rw [fiber_splitWords_prependCut]
    linarith [hV x]

/-- An ambient dimension sufficient for the variable-cut uniform-fibers lemma: one coordinate block
for each possible density increment, and one more coordinate. -/
noncomputable def variableCutFibersBound (alphabet dimension : ℕ) (ε : ℝ) : ℕ :=
  dimension * (⌊(alphabet : ℝ) ^ dimension / ε⌋₊ + 1 + 1) + 1

/-- `VariableCutFibersSufficient alphabet dimension ε n` holds for every
`n ≥ variableCutFibersBound alphabet dimension ε`. -/
lemma variableCutFibersSufficient_of_le {alphabet dimension : ℕ}
    (hdimension : 1 ≤ dimension) {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hn : variableCutFibersBound alphabet dimension ε ≤ n) :
    VariableCutFibersSufficient alphabet dimension ε n := by
  rw [variableCutFibersBound] at hn
  intro A
  obtain rfl | halphabet := Nat.eq_zero_or_pos alphabet
  · have hdn : dimension < n := (Nat.le_mul_of_pos_right _ (by omega)).trans_lt hn
    exact ⟨dimension, n - dimension, cutEquiv (by omega), by omega,
      emptyAlphabetSubspace hdimension le_rfl, fun x ↦ (x ⟨0, hdimension⟩).elim0⟩
  refine exists_variableCut_of_one_le_add_mul halphabet hε _ hn A
    (le_add_of_nonneg_of_le (by positivity) ?_)
  rw [mul_div_assoc', ← div_div_eq_mul_div, one_le_div (by positivity)]
  exact_mod_cast (Nat.lt_floor_add_one _).le

/-- The variable-cut dimension is monotone in the dimension of the subspace and antitone in the
tolerance. -/
lemma variableCutFibersBound_mono {a d d' : ℕ} {ε ε' : ℝ} (ha : 1 ≤ a) (hd : d ≤ d')
    (hε' : 0 < ε') (hε : ε' ≤ ε) :
    variableCutFibersBound a d ε ≤ variableCutFibersBound a d' ε' := by
  unfold variableCutFibersBound
  gcongr
  exact_mod_cast ha

/-- Double counting: for a relation between two finite types, the average density of the sets
of related elements is the same from either side. -/
lemma expect_dens_filter_comm {X Y : Type*} [Fintype X] [Fintype Y] (P : X → Y → Prop)
    [∀ x y, Decidable (P x y)] :
    𝔼 x, ((univ.filter (P x)).dens : ℝ) = 𝔼 y, ((univ.filter fun x ↦ P x y).dens : ℝ) := by
  simp_rw [← expect_indicator_one]
  rw [expect_comm]
  simp [Set.indicator_apply]

/-- Averaging restricted-parameter slice densities over suffixes equals averaging their ambient
fiber densities over restricted parameter words. -/
lemma average_restrictedParameterSlice {k M : ℕ}
    {ι κ : Type*} [Fintype (κ → Fin (k + 1))]
    [DecidableEq (ι ⊕ κ → Fin (k + 1))]
    (A : Finset (ι ⊕ κ → Fin (k + 1)))
    (W : Combinatorics.Subspace (Fin M) (Fin (k + 1)) ι) :
    expect univ (fun y : κ → Fin (k + 1) ↦
      ((univ.filter fun x : Fin M → Fin k ↦
        Sum.elim (W (Fin.castSucc ∘ x)) y ∈ A).dens : ℝ)) =
      expect univ (fun x : Fin M → Fin k ↦
        ((fiber A (W (Fin.castSucc ∘ x))).dens : ℝ)) :=
  (expect_dens_filter_comm fun x y ↦ Sum.elim (W (Fin.castSucc ∘ x)) y ∈ A).symm

/-- Averaging a pointwise-dense family of suffix fibers produces one suffix above which the
restricted parameter family is dense. -/
lemma exists_dense_suffix_of_restricted_fibers {k M : ℕ} (hk : 0 < k) {δ : ℝ}
    {ι κ : Type*} [Fintype (κ → Fin (k + 1))]
    [DecidableEq (ι ⊕ κ → Fin (k + 1))]
    {A : Finset (ι ⊕ κ → Fin (k + 1))}
    {W : Combinatorics.Subspace (Fin M) (Fin (k + 1)) ι}
    (hW : ∀ x : Fin M → Fin k,
      δ / 2 ≤ ((fiber A (W (Fin.castSucc ∘ x))).dens : ℝ)) :
    ∃ y : κ → Fin (k + 1),
      δ / 2 ≤
        ((univ.filter fun x : Fin M → Fin k ↦
          Sum.elim (W (Fin.castSucc ∘ x)) y ∈ A).dens : ℝ) := by
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨y, -, hy⟩ := exists_le_of_le_expect univ_nonempty
    ((le_expect univ_nonempty fun x _ ↦ hW x).trans_eq (average_restrictedParameterSlice A W).symm)
  exact ⟨y, hy⟩

/-- Extend a restricted parameter subspace to the full alphabet, attach a fixed suffix, and
transport the resulting subspace along an equivalence of ambient coordinates. -/
lemma extend_restricted_subspace {k m M : ℕ} {ι κ ζ : Type*}
    [DecidableEq (ζ → Fin (k + 1))] {e : ι ⊕ κ ≃ ζ}
    {A : Finset (ζ → Fin (k + 1))}
    {W : Combinatorics.Subspace (Fin M) (Fin (k + 1)) ι} {y : κ → Fin (k + 1)}
    {S : Combinatorics.Subspace (Fin m) (Fin k) (Fin M)}
    (hS : ∀ x, (Sum.elim (W (Fin.castSucc ∘ S x)) y) ∘ e.symm ∈ A) :
    ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) ζ,
      restrictAlphabet V Fin.castSuccEmb ⊆ A := by
  use compose (fixSuffixReindex e W y) (map Fin.castSucc S)
  intro w hw
  obtain ⟨x, -, rfl⟩ := mem_image.1 hw
  simpa using hS x

/-- A dimension in which every family of density `δ` over `k + 1` letters contains the `Fin k`
restriction of an `m`-dimensional subspace, given a bound `F` for density Hales--Jewett over `k`
letters. -/
noncomputable def restrictAlphabetBound (k : ℕ) (F : ℝ → ℕ) (m : ℕ) (δ : ℝ) : ℕ :=
  variableCutFibersBound (k + 1) (max 1 (densityBound k F m (δ / 2))) (δ / 2)

/-- In every dimension `n ≥ restrictAlphabetBound k F m δ`, a family of density `δ` over `k + 1`
letters contains the `Fin k` restriction of an `m`-dimensional subspace. -/
lemma exists_restrictAlphabet_subset {k : ℕ} (hk : 0 < k) {F : ℝ → ℕ} (hF : IsDHJBound k F)
    {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ)
    {n : ℕ} (hn : restrictAlphabetBound k F m δ ≤ n)
    {A : Finset (Fin n → Fin (k + 1))} (hA : δ * (k + 1 : ℝ) ^ n ≤ #A) :
    ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n),
      restrictAlphabet V Fin.castSuccEmb ⊆ A := by
  classical
  have hA' := density_le_of_card_le k.succ_pos (A := A) (δ := δ) (by exact_mod_cast hA)
  obtain ⟨p, q, e, -, W, hW⟩ :=
    variableCutFibersSufficient_of_le (le_max_left _ _) (half_pos hδ) hn A
  obtain ⟨y, hy⟩ := exists_dense_suffix_of_restricted_fibers hk (δ := δ) (A := splitWords e A)
    (W := W) fun x ↦ by linarith [hW (Fin.castSucc ∘ x)]
  obtain ⟨S, hS⟩ := exists_of_density hk hF hm (half_pos hδ) (le_max_right 1 _)
    (card_le_of_density_le hk hy)
  refine extend_restricted_subspace (e := e) (W := W) (y := y) (S := S) ?_
  intro x
  simpa using hS x

end Subspace
end DensityHalesJewett
end

/-! # DensityHalesJewett.Szemeredi -/

section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/

/-!
# Arithmetic progressions from combinatorial lines

The digital transfer from density Hales--Jewett to Szemerédi's theorem on finite intervals, using
Mathlib's fixed-length base encoding `finFunctionFinEquiv`. It turns a dimension `m` in which
density Hales--Jewett holds for `k` letters into the threshold `2 * k ^ m / δ` for progressions of
length `k`.
-/


open Finset
open Combinatorics

namespace Combinatorics

/-- An arithmetic progression of length `k` with nonzero common difference in an additive monoid. -/
structure ArithmeticProgression (α : Type*) [AddMonoid α] (k : ℕ) where
  /-- The initial term of the arithmetic progression. -/
  start : α
  /-- The common difference of the arithmetic progression. -/
  diff : α
  diff_ne_zero : diff ≠ 0

namespace ArithmeticProgression

/-- The term of `P` indexed by `i`. -/
def term {α : Type*} [AddMonoid α] {k : ℕ} (P : ArithmeticProgression α k)
    (i : Fin k) : α :=
  P.start + (i : ℕ) • P.diff

/-- The proposition that every term of `P` belongs to `s`, for `s` of any type with a membership
relation, such as `Set α` or `Finset α`. -/
def IsSubset {α S : Type*} [AddMonoid α] [Membership α S] {k : ℕ} (P : ArithmeticProgression α k)
    (s : S) : Prop :=
  ∀ i, P.term i ∈ s

end ArithmeticProgression
end Combinatorics

namespace DensityHalesJewett

namespace Line

/-- A base-encoded combinatorial line gives an arithmetic progression with nonzero common
difference. The encoding is Mathlib's `finFunctionFinEquiv`, which reads a word as the base-`k`
digits of a natural number. -/
lemma baseEncode_isArithmeticProgression {k m : ℕ} (hk : 1 ≤ k)
    (l : Combinatorics.Line (Fin k) (Fin m)) :
    ∃ P : Combinatorics.ArithmeticProgression ℕ k,
      ∀ a, P.term a = (finFunctionFinEquiv (l a) : ℕ) := by
  let d := ∑ i : Fin m, if l.idxFun i = none then k ^ (i : ℕ) else 0
  refine ⟨
    { start := (finFunctionFinEquiv (l ⟨0, hk⟩) : ℕ)
      diff := d
      diff_ne_zero := ?_ }, ?_⟩
  · obtain ⟨i, hi⟩ := l.proper
    exact Nat.ne_of_gt (sum_pos' (fun _ _ ↦ Nat.zero_le _)
      ⟨i, mem_univ i, by simp [hi, Nat.zero_lt_of_lt hk]⟩)
  · intro a
    change (finFunctionFinEquiv (l ⟨0, hk⟩) : ℕ) + (a : ℕ) • d
      = (finFunctionFinEquiv (l a) : ℕ)
    simp only [finFunctionFinEquiv_apply]
    rw [nsmul_eq_mul, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    cases hli : l.idxFun i <;> simp [Combinatorics.Line.coe_apply, hli]

end Line

/-- Fewer than `K` elements of `A ⊆ range N` lie beyond the last complete block of length `K`. -/
lemma card_sdiff_range_div_mul_lt {K N : ℕ} (hK : 0 < K) {A : Finset ℕ} (hAN : A ⊆ range N) :
    #(A \ range (N / K * K)) < K := by
  have h : A \ range (N / K * K) ⊆ Ico (N / K * K) N := fun x hx ↦ by
    rw [mem_sdiff, mem_range] at hx
    exact mem_Ico.2 ⟨not_lt.1 hx.2, mem_range.1 (hAN hx.1)⟩
  refine (card_le_card h).trans_lt ?_
  rw [Nat.card_Ico]
  have := Nat.mod_add_div' N K
  have := Nat.mod_lt N hK
  omega

/-- The elements of `A` below `Q * K` with quotient `q < Q` by `K` form the block of `A` between
`q * K` and `q * K + K`. -/
lemma filter_inter_range_div_eq {K Q q : ℕ} (hK : 0 < K) (A : Finset ℕ) (hq : q < Q) :
    {x ∈ A ∩ range (Q * K) | x / K = q} = A ∩ Ico (q * K) (q * K + K) := by
  have := Nat.mul_le_mul_right K hq
  rw [Nat.succ_mul] at this
  ext x
  have hx : x / K = q ↔ q * K ≤ x ∧ x < q * K + K := by
    rw [Nat.div_eq_iff hK]
    omega
  simp only [mem_filter, mem_inter, mem_range, mem_Ico, hx]
  exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, by omega⟩, h.2⟩⟩

/-- A sufficiently dense initial interval has a block of `K` consecutive numbers with at least
half the ambient density. -/
lemma exists_dense_digitBlock {K : ℕ} (hK : 0 < K) {δ : ℝ} (hδ : 0 < δ)
    {N : ℕ} (hN : 2 * K / δ ≤ N) {A : Finset ℕ} (hAN : A ⊆ range N)
    (hA : δ * N ≤ #A) :
    ∃ q : ℕ, δ / 2 * K ≤ #(A ∩ Ico (q * K) (q * K + K)) := by
  have hS : δ / 2 * N ≤ #(A ∩ range (N / K * K)) := by
    rw [← card_inter_add_card_sdiff A (range (N / K * K))] at hA
    push_cast at hA
    nlinarith [(div_le_iff₀ hδ).1 hN, (Nat.cast_lt (α := ℝ)).2 (card_sdiff_range_div_mul_lt hK hAN)]
  have hmaps (x) (hx : x ∈ A ∩ range (N / K * K)) : x / K ∈ range (N / K) :=
    mem_range.2 ((Nat.div_lt_iff_lt_mul hK).2 (mem_range.1 (mem_inter.1 hx).2))
  obtain ⟨x, hx⟩ : (A ∩ range (N / K * K)).Nonempty := card_pos.1 <| mod_cast
    (mul_pos (half_pos hδ) ((div_pos (by positivity) hδ).trans_le hN)).trans_le hS
  obtain ⟨q, hq, hcard⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps ⟨_, hmaps x hx⟩
    (b := δ / 2 * K) (by
      rw [card_range, nsmul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_left
        (by exact_mod_cast Nat.div_mul_le_self N K : ((N / K : ℕ) : ℝ) * K ≤ N) (half_pos hδ).le])
  exact ⟨q, hcard.trans_eq (by rw [filter_inter_range_div_eq hK A (mem_range.1 hq)])⟩

end DensityHalesJewett

namespace Combinatorics.ArithmeticProgression

/-- The digital transfer from density Hales--Jewett to Szemerédi's theorem: if density
Hales--Jewett holds for `k` letters and density `δ / 2` in dimension `m`, then for
`n ≥ 2 * k ^ m / δ` every subset of `range n` with at least `δ * n` elements contains an
arithmetic progression of length `k`. -/
theorem exists_of_isDHJDimension {k m : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ)
    (hm : DensityHalesJewett.IsDHJDimension k (δ / 2) m) {n : ℕ} (hn : 2 * (k : ℝ) ^ m / δ ≤ n)
    (A : Finset ℕ) (hAn : A ⊆ range n) (hAδ : δ * n ≤ #A) :
    ∃ P : ArithmeticProgression ℕ k, P.IsSubset A := by
  classical
  obtain ⟨q, hq⟩ := DensityHalesJewett.exists_dense_digitBlock (pow_pos hk m) hδ
    (by simpa using hn) hAn hAδ
  let e : (Fin m → Fin k) ↪ ℕ :=
    finFunctionFinEquiv.toEmbedding.trans (Fin.valEmbedding.trans (addLeftEmbedding (q * k ^ m)))
  have he : univ.map e = Ico (q * k ^ m) (q * k ^ m + k ^ m) := by
    rw [← map_map, ← map_map, map_univ_equiv, Fin.map_valEmbedding_univ, Nat.Iio_eq_range,
      ← Nat.Ico_zero_eq_range, map_add_left_Ico, add_zero]
  obtain ⟨l, hl⟩ := hm (univ.filter ((· ∈ A) ∘ e)) <| by
    rwa [← card_map e, ← filter_map, he, filter_mem_eq_inter, inter_comm, ← Nat.cast_pow]
  obtain ⟨P, hP⟩ := DensityHalesJewett.Line.baseEncode_isArithmeticProgression hk l
  refine ⟨⟨q * k ^ m + P.start, P.diff, P.diff_ne_zero⟩, ?_⟩
  intro a
  have h := (mem_filter.1 (hl a)).2
  simp only [e, Function.comp_apply, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    Fin.valEmbedding_apply, addLeftEmbedding_apply, ← hP] at h
  simpa [term, add_assoc] using h

end Combinatorics.ArithmeticProgression
end

/-! # DensityHalesJewett.Insensitive -/

section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/

/-!
# Insensitive word families and tilings

Boolean closure of insensitive families and the subspace-tiling results used in the density
increment argument.
-/


open Finset
open Combinatorics
open scoped BigOperators

namespace DensityHalesJewett

/-- Two words are equivalent after freely interchanging the letters `i` and `j`. -/
def InsensitiveEquiv {α ι : Type*} (i j : α) (x y : ι → α) : Prop :=
  ∀ a, a ≠ i → a ≠ j → ∀ c, (x c = a ↔ y c = a)

/-- Membership in an `(i,j)`-insensitive family is constant on insensitive-equivalence classes. -/
def IsInsensitive {α ι : Type*} (i j : α) (D : Finset (ι → α)) : Prop :=
  ∀ ⦃x y⦄, InsensitiveEquiv i j x y → (x ∈ D ↔ y ∈ D)

/-- Transport a word family along an equivalence of coordinate types. -/
def transportWords {α ι ι' : Type*}
    (e : ι ≃ ι') (D : Finset (ι → α)) : Finset (ι' → α) :=
  D.map ((e.arrowCongr (Equiv.refl α)).toEmbedding)

@[simp]
lemma mem_transportWords {α ι ι' : Type*}
    {e : ι ≃ ι'} {D : Finset (ι → α)} {w : ι' → α} :
    w ∈ transportWords e D ↔ w ∘ e ∈ D := by
  rw [transportWords, mem_map_equiv]
  rfl

@[simp]
lemma dens_transportWords {α ι ι' : Type*} [Fintype (ι → α)] [Fintype (ι' → α)]
    (e : ι ≃ ι') (D : Finset (ι → α)) : (transportWords e D).dens = D.dens := by
  rw [transportWords, dens_map_equiv]

/-- Intersecting a family with a subspace range factors its ambient density into relative density
and range density. -/
lemma Subspace.dens_inter_range {η α ι : Type*} [Fintype (η → α)] [Fintype (ι → α)]
    [DecidableEq (ι → α)] (W : Combinatorics.Subspace η α ι) (A : Finset (ι → α)) :
    ((A ∩ range W).dens : ℝ) = (relativeDensity W A : ℝ) * ((range W).dens : ℝ) := by
  classical
  have hA : A ∩ range W = (univ.filter fun x ↦ W x ∈ A).image W := by
    ext w
    simp only [range, mem_inter, mem_image, mem_filter, mem_univ, true_and]
    grind
  rw [hA, relativeDensity, nnratCast_dens (range W), range,
    card_image_of_injective _ (Subspace.injective W), card_univ, ← mul_div_assoc,
    nnratCast_dens_mul_natCast_card, nnratCast_dens,
    card_image_of_injective _ (Subspace.injective W)]

namespace IsInsensitive

/-- Reindexing coordinates preserves insensitivity. -/
lemma reindex {α ι ι' : Type*}
    {i j : α} {D : Finset (ι → α)} (e : ι ≃ ι') (hD : IsInsensitive i j D) :
    IsInsensitive i j (DensityHalesJewett.transportWords e D) := by
  intro x y hxy
  simp only [mem_transportWords]
  apply hD
  intro a hai haj c
  exact hxy a hai haj (e c)

/-- Fixing a initial segment of coordinates preserves insensitivity of the remaining section. -/
lemma fiberSection {α ι κ : Type*} [Fintype (κ → α)] [DecidableEq (ι ⊕ κ → α)]
    {i j : α} {D : Finset (ι ⊕ κ → α)} (hD : IsInsensitive i j D) (v : ι → α) :
    IsInsensitive i j (DensityHalesJewett.fiber D v) := by
  intro x y hxy
  simp only [mem_fiber]
  apply hD
  intro a hai haj c
  cases c with
  | inl c => simp only [Sum.elim_inl]
  | inr c => exact hxy a hai haj c

/-- Complements preserve insensitivity. -/
lemma compl {α ι : Type*} [Fintype (ι → α)] [DecidableEq (ι → α)]
    {i j : α} {D : Finset (ι → α)} (hD : IsInsensitive i j D) :
    IsInsensitive i j Dᶜ := by
  intro x y hxy
  simp only [mem_compl, hD hxy]

/-- The part of `D` left uncovered by a set of subspaces. -/
noncomputable def uncovered {η α ι : Type*} [Fintype (η → α)]
    [DecidableEq (ι → α)] (D : Finset (ι → α))
    (𝒱 : Set (Combinatorics.Subspace η α ι)) : Finset (ι → α) := by
  classical
  exact D.filter fun w ↦ ∀ V ∈ 𝒱, w ∉ Subspace.range V

@[simp]
lemma mem_uncovered {η α ι : Type*} [Fintype (η → α)] [DecidableEq (ι → α)]
    {D : Finset (ι → α)} {𝒱 : Set (Combinatorics.Subspace η α ι)} {w : ι → α} :
    w ∈ uncovered D 𝒱 ↔ w ∈ D ∧ ∀ V ∈ 𝒱, w ∉ Subspace.range V := by
  simp [uncovered]

@[simp]
lemma uncovered_empty {η α ι : Type*} [Fintype (η → α)] [DecidableEq (ι → α)]
    (D : Finset (ι → α)) :
    uncovered D (∅ : Set (Combinatorics.Subspace η α ι)) = D := by
  ext w
  simp

/-- Placing two sets of subspaces one after the other leaves the same part uncovered as placing
both at once. -/
lemma uncovered_union {η α ι : Type*} [Fintype (η → α)] [DecidableEq (ι → α)]
    (D : Finset (ι → α)) (𝒱 𝒲 : Set (Combinatorics.Subspace η α ι)) :
    uncovered D (𝒱 ∪ 𝒲) = uncovered (uncovered D 𝒱) 𝒲 := by
  ext w
  simp [or_imp, forall_and, and_assoc]

/-- The intersection of a finite indexed family of finite sets. -/
noncomputable def intersection {r : ℕ} {X : Type*} [Fintype X]
    (D : Fin r → Finset X) : Finset X := by
  classical
  exact univ.inf D

@[simp]
lemma mem_intersection {r : ℕ} {X : Type*} [Fintype X]
    {D : Fin r → Finset X} {x : X} :
    x ∈ intersection D ↔ ∀ i, x ∈ D i := by
  simp [intersection, ← singleton_subset_iff, Finset.le_inf_iff]

/-- Splitting off the last family of an intersection. -/
lemma intersection_eq_inter_last {r : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (D : Fin (r + 1) → Finset X) :
    intersection D = intersection (fun i ↦ D i.castSucc) ∩ D (Fin.last r) := by
  ext x
  simp [Fin.forall_fin_succ']

/-- `𝒱` is a tiling of part of `D`: a finite family of pairwise disjoint subspaces, all contained
in `D`. -/
structure IsTiling {η α ι : Type*} [Fintype (η → α)] [DecidableEq (ι → α)]
    (𝒱 : Set (Combinatorics.Subspace η α ι)) (D : Finset (ι → α)) : Prop where
  finite : 𝒱.Finite
  isContained : ∀ V ∈ 𝒱, Subspace.IsContained V D
  pairwiseDisjoint : 𝒱.PairwiseDisjoint fun V ↦ (Subspace.range V : Set (ι → α))

namespace IsTiling

variable {η α ι : Type*} [Fintype (η → α)] [DecidableEq (ι → α)] {D : Finset (ι → α)}
  {𝒱 𝒲 : Set (Combinatorics.Subspace η α ι)}

lemma empty : IsTiling (∅ : Set (Combinatorics.Subspace η α ι)) D :=
  ⟨Set.finite_empty, by simp, Set.pairwiseDisjoint_empty⟩

/-- A tiling of part of `D`, together with a tiling of part of what it leaves uncovered, is a
tiling of part of `D`. -/
lemma union (h𝒱 : IsTiling 𝒱 D) (h𝒲 : IsTiling 𝒲 (uncovered D 𝒱)) :
    IsTiling (𝒱 ∪ 𝒲) D where
  finite := h𝒱.finite.union h𝒲.finite
  isContained := by
    rintro V (hV | hV) x
    · exact h𝒱.isContained V hV x
    · exact (mem_uncovered.1 (h𝒲.isContained V hV x)).1
  pairwiseDisjoint := by
    refine h𝒱.pairwiseDisjoint.union h𝒲.pairwiseDisjoint ?_
    intro V hV W hW _
    rw [Set.disjoint_left]
    intro w hwV hwW
    obtain ⟨x, rfl⟩ := Subspace.mem_range.1 hwW
    exact (mem_uncovered.1 (h𝒲.isContained W hW x)).2 V hV hwV

/-- The part of `D` covered by a tiling is the union of its subspaces. -/
lemma sdiff_uncovered_eq_biUnion (h : IsTiling 𝒱 D) :
    D \ uncovered D 𝒱 = h.finite.toFinset.biUnion Subspace.range := by
  ext x
  simp only [mem_sdiff, mem_uncovered, mem_biUnion, Set.Finite.mem_toFinset, Subspace.mem_range,
    not_and, not_forall, not_not, exists_prop]
  constructor
  · rintro ⟨hx, hcovered⟩
    exact hcovered hx
  · rintro ⟨V, hV, y, rfl⟩
    exact ⟨h.isContained V hV y, fun _ ↦ ⟨V, hV, y, rfl⟩⟩

/-- The subspaces of a tiling split every family along the part of `D` they cover. -/
lemma sum_dens_inter_range [Fintype (ι → α)] (h : IsTiling 𝒱 D) (B : Finset (ι → α)) :
    ∑ W ∈ h.finite.toFinset, ((B ∩ Subspace.range W).dens : ℝ) =
      ((B ∩ (D \ uncovered D 𝒱)).dens : ℝ) := by
  rw [h.sdiff_uncovered_eq_biUnion, inter_biUnion, dens_biUnion, NNRat.cast_sum]
  intro V hV W hW hVW
  exact (disjoint_coe.1 (h.pairwiseDisjoint (by simpa using hV) (by simpa using hW) hVW)).mono
    inter_subset_right inter_subset_right

/-- If `A` has density at least `ε` relative to the nonempty part of `D` covered by a tiling, then
it has relative density at least `ε` in one of its subspaces. -/
lemma exists_le_relativeDensity [Fintype (ι → α)] [Nonempty α] (h : IsTiling 𝒱 D)
    {A : Finset (ι → α)} {ε : ℝ}
    (hne : (D \ uncovered D 𝒱).Nonempty)
    (hA : ε * ((D \ uncovered D 𝒱).dens : ℝ) ≤ ((A ∩ (D \ uncovered D 𝒱)).dens : ℝ)) :
    ∃ W ∈ 𝒱, ε ≤ (Subspace.relativeDensity W A : ℝ) := by
  have hD := h.sum_dens_inter_range univ
  simp only [univ_inter] at hD
  rw [← hD, ← h.sum_dens_inter_range A, mul_sum] at hA
  obtain ⟨V, hV, -⟩ := biUnion_nonempty.1 (h.sdiff_uncovered_eq_biUnion ▸ hne)
  obtain ⟨W, hW, hle⟩ := exists_le_of_sum_le ⟨V, hV⟩ hA
  rw [Subspace.dens_inter_range] at hle
  exact ⟨W, by simpa using hW, le_of_mul_le_mul_right hle
    (mod_cast dens_pos.2 ⟨_, Subspace.mem_range.2 ⟨Classical.arbitrary _, rfl⟩⟩)⟩

end IsTiling

/-- An ambient dimension is sufficient for tiling one-pair insensitive families: each of them has a
tiling by `m`-dimensional subspaces leaving density less than `2 * β` uncovered. -/
def TilingSufficient (k m : ℕ) (β : ℝ) (n : ℕ) : Prop :=
  ∀ i : Fin k, ∀ D : Finset (Fin n → Fin (k + 1)), IsInsensitive i.castSucc (Fin.last k) D →
    ∃ 𝒱 : Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n)),
      IsTiling 𝒱 D ∧ ((uncovered D 𝒱).dens : ℝ) < 2 * β

/-- Differences preserve insensitivity. -/
lemma sdiff {α ι : Type*} [DecidableEq (ι → α)]
    {i j : α} {D E : Finset (ι → α)} (hD : IsInsensitive i j D)
    (hE : IsInsensitive i j E) : IsInsensitive i j (D \ E) := by
  intro x y hxy
  simp [hD hxy, hE hxy]

/-- Insensitive-equivalent prefixes have the same section. -/
lemma fiber_congr {α ι κ : Type*} [Fintype (κ → α)] [DecidableEq (ι ⊕ κ → α)]
    {i j : α} {D : Finset (ι ⊕ κ → α)} (hD : IsInsensitive i j D) {v w : ι → α}
    (hvw : InsensitiveEquiv i j v w) :
    DensityHalesJewett.fiber D v = DensityHalesJewett.fiber D w := by
  ext y
  simp only [mem_fiber]
  apply hD
  intro a hai haj c
  cases c with
  | inl c => exact hvw a hai haj c
  | inr c => simp only [Sum.elim_inr]

end IsInsensitive

/-- Regroup the coordinates `ω ⊕ ν` as `(ω ⊕ ν₁) ⊕ ν₂` along a splitting `s : ν ≃ ν₁ ⊕ ν₂`. -/
private def regroup {ι ω ν ν₁ ν₂ : Type*} (e : ι ≃ ω ⊕ ν) (s : ν ≃ ν₁ ⊕ ν₂) :
    ι ≃ (ω ⊕ ν₁) ⊕ ν₂ :=
  e.trans (((Equiv.refl ω).sumCongr s).trans (Equiv.sumAssoc ω ν₁ ν₂).symm)

private lemma concat_comp_regroup {α ι ω ν ν₁ ν₂ : Type*} (e : ι ≃ ω ⊕ ν) (s : ν ≃ ν₁ ⊕ ν₂)
    (u : ω → α) (r : ν₁ → α) (x : ν₂ → α) :
    Sum.elim (Sum.elim u r) x ∘ regroup e s = Sum.elim u (Sum.elim r x ∘ s) ∘ e := by
  funext c
  simp only [regroup, Function.comp_apply, Equiv.trans_apply]
  cases e c with
  | inl a => simp [Equiv.sumAssoc]
  | inr n => cases hn : s n <;> simp [Equiv.sumAssoc, hn]

/-- Sections over the outer coordinates and a first block are sections of sections. -/
private lemma fiber_transportWords_regroup {α ι ω ν ν₁ ν₂ : Type*}
    [Fintype α] [DecidableEq α] [Fintype ω]
    [Fintype ν] [DecidableEq ν] [Fintype ν₁] [Fintype ν₂] [DecidableEq ν₂]
    (e : ι ≃ ω ⊕ ν) (s : ν ≃ ν₁ ⊕ ν₂) (U : Finset (ι → α)) (u : ω → α) (r : ν₁ → α) :
    DensityHalesJewett.fiber (transportWords (regroup e s) U) (Sum.elim u r) =
      DensityHalesJewett.fiber
        (transportWords s (DensityHalesJewett.fiber (transportWords e U) u)) r := by
  ext x
  simp only [mem_fiber, mem_transportWords, concat_comp_regroup]

/-- Moving the last block into the outer coordinates exchanges the roles of the two blocks. -/
private lemma mem_fiber_regroup_sumComm {α ι ω ν ν₁ ν₂ : Type*}
    [Fintype α] [DecidableEq α] [Fintype ω] [Fintype ν₁] [DecidableEq ν₁] [Fintype ν₂]
    [DecidableEq ν₂]
    (e : ι ≃ ω ⊕ ν) (s : ν ≃ ν₁ ⊕ ν₂) (X : Finset (ι → α)) (u : ω → α) (y : ν₁ → α)
    (x : ν₂ → α) :
    y ∈ DensityHalesJewett.fiber
        (transportWords (regroup e (s.trans (Equiv.sumComm ν₁ ν₂))) X) (Sum.elim u x) ↔
      x ∈ DensityHalesJewett.fiber (transportWords (regroup e s) X) (Sum.elim u y) := by
  have hswap : Sum.elim x y ∘ s.trans (Equiv.sumComm ν₁ ν₂) = Sum.elim y x ∘ s := by
    funext c
    simp only [Function.comp_apply, Equiv.trans_apply]
    cases s c <;> rfl
  simp only [mem_fiber, mem_transportWords, concat_comp_regroup, hswap]

/-- Sections commute with set difference. -/
private lemma fiber_transportWords_sdiff {α ι ω ν : Type*}
    [Fintype α] [DecidableEq α] [Fintype ι] [Fintype ω]
    [Fintype ν] [DecidableEq ν]
    (e : ι ≃ ω ⊕ ν) (A B : Finset (ι → α)) (v : ω → α) :
    DensityHalesJewett.fiber (transportWords e (A \ B)) v =
      DensityHalesJewett.fiber (transportWords e A) v \
        DensityHalesJewett.fiber (transportWords e B) v := by
  ext y
  simp only [mem_sdiff, mem_fiber, mem_transportWords]

/-- Removing a subset from a family subtracts its density. -/
private lemma dens_sdiff_of_subset {X : Type*} [Fintype X] [DecidableEq X] {A B : Finset X}
    (h : B ⊆ A) : (((A \ B).dens : ℝ)) = (A.dens : ℝ) - (B.dens : ℝ) := by
  push_cast [← dens_sdiff_add_dens_eq_dens h]
  ring

/-- A nonempty family occupies at least one point of the ambient cube. -/
private lemma one_div_card_le_dens {X : Type*} [Fintype X] {A : Finset X} (h : A.Nonempty) :
    1 / (Fintype.card X : ℝ) ≤ (A.dens : ℝ) := by
  rw [nnratCast_dens]
  gcongr
  exact_mod_cast h.card_pos

/-- An insensitive family that is dense in a large enough block contains a full subspace: the
restricted-alphabet subspace lemma gives the `Fin k`-restricted range, and insensitivity
extends containment to the whole parameter cube. -/
lemma exists_isContained_of_insensitive {k m b : ℕ} {F : ℝ → ℕ} (hF : IsDHJBound k F)
    (hm : 1 ≤ m) {i : Fin k} {β : ℝ} (hβ : 0 < β)
    (hb : Subspace.restrictAlphabetBound k F m β ≤ b)
    {E : Finset (Fin b → Fin (k + 1))}
    (hE : IsInsensitive i.castSucc (Fin.last k) E) (hdens : β ≤ (E.dens : ℝ)) :
    ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin b), Subspace.IsContained V E := by
  obtain ⟨V, hV⟩ :=
    Subspace.exists_restrictAlphabet_subset i.pos hF hm hβ hb
      (by exact_mod_cast Subspace.card_le_of_density_le (Nat.succ_pos k) hdens)
  use V
  intro x
  refine (hE ?_).mpr
    (hV (mem_image.mpr ⟨fun e ↦ if h : x e = Fin.last k then i else (x e).castPred h,
      mem_univ _, rfl⟩))
  intro a hai hal c
  cases hc : V.idxFun c with
  | inl t => simp only [V.apply_inl hc]
  | inr e =>
      simp only [V.apply_inr hc, Function.comp_apply]
      by_cases hx : x e = Fin.last k
      · rw [dite_eq_left hx, hx, Fin.castSuccEmb_apply]
        apply iff_of_false
        · intro h
          exact hal h.symm
        · intro h
          exact hai h.symm
      · rw [dite_eq_right hx, Fin.castSuccEmb_apply, Fin.castSucc_castPred]

/-- A canonical subspace contained in a family, depending on nothing but the family. -/
noncomputable def pickSubspace {k m b : ℕ} (hm : 1 ≤ m) (hmb : m ≤ b)
    (E : Finset (Fin b → Fin (k + 1))) :
    Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin b) := by
  classical
  exact if h : ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin b),
      Subspace.IsContained V E then Classical.choose h
    else Subspace.repeatInitial (Fin (k + 1)) hm hmb

lemma pickSubspace_isContained {k m b : ℕ} (hm : 1 ≤ m) (hmb : m ≤ b)
    {E : Finset (Fin b → Fin (k + 1))}
    (h : ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin b),
      Subspace.IsContained V E) :
    Subspace.IsContained (pickSubspace hm hmb E) E := by
  classical
  rw [pickSubspace, dite_eq_left h]
  exact Classical.choose_spec h

namespace IsInsensitive

/-- Place, over each word `z` on the outer coordinates, the subspaces `tiles z` of the block
coordinates. -/
def placeTiles {α η ι ζ ν : Type*} (e : ι ≃ ζ ⊕ ν)
    (tiles : (ζ → α) → Set (Combinatorics.Subspace η α ν)) :
    Set (Combinatorics.Subspace η α ι) :=
  ⋃ z, transportSubspace e z '' tiles z

private lemma elim_comp_eq_elim_comp_iff {α ι ζ ν : Type*} {e : ι ≃ ζ ⊕ ν} {a a' : ζ → α}
    {b b' : ν → α} : Sum.elim a b ∘ e = Sum.elim a' b' ∘ e ↔ a = a' ∧ b = b' := by
  rw [e.surjective.injective_comp_right.eq_iff]
  constructor
  · intro h
    exact ⟨funext fun c ↦ congrFun h (.inl c), funext fun c ↦ congrFun h (.inr c)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

variable {k m : ℕ}

/-- Tilings of the sections over the outer coordinates, placed over their outer words, form a
tiling of the whole family. -/
lemma IsTiling.placeTiles {ι ζ ν : Type*} [Fintype ι] [Fintype ζ] [Fintype ν] [DecidableEq ν]
    {e : ι ≃ ζ ⊕ ν} {D : Finset (ι → Fin (k + 1))}
    {tiles : (ζ → Fin (k + 1)) → Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) ν)}
    (h : ∀ z, IsTiling (tiles z) (fiber (transportWords e D) z)) :
    IsTiling (placeTiles e tiles) D where
  finite := Set.finite_iUnion fun z ↦ (h z).finite.image _
  isContained := by
    simp only [IsInsensitive.placeTiles, Set.mem_iUnion, Set.mem_image]
    rintro _ ⟨z, W, hW, rfl⟩ x
    simpa using (h z).isContained W hW x
  pairwiseDisjoint := by
    rw [Set.pairwiseDisjoint_iff]
    simp only [IsInsensitive.placeTiles, Set.mem_iUnion, Set.mem_image]
    rintro _ ⟨z, W, hW, rfl⟩ _ ⟨z', W', hW', rfl⟩ ⟨w, hw, hw'⟩
    obtain ⟨x, rfl⟩ := Subspace.mem_range.1 hw
    obtain ⟨x', hx'⟩ := Subspace.mem_range.1 hw'
    rw [transportSubspace_apply, transportSubspace_apply, elim_comp_eq_elim_comp_iff] at hx'
    obtain ⟨rfl, hx'⟩ := hx'
    rw [Set.pairwiseDisjoint_iff.1 (h z').pairwiseDisjoint hW hW'
      ⟨W x, Subspace.mem_range.2 ⟨x, rfl⟩, Subspace.mem_range.2 ⟨x', hx'⟩⟩]

/-- The section of the uncovered part over an outer word is the part of the section that its own
tiles leave uncovered. -/
lemma fiber_uncovered_placeTiles {ι ζ ν : Type*} [Fintype ι] [Fintype ζ] [Fintype ν]
    [DecidableEq ν] (e : ι ≃ ζ ⊕ ν) (D : Finset (ι → Fin (k + 1)))
    (tiles : (ζ → Fin (k + 1)) → Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) ν))
    (z : ζ → Fin (k + 1)) :
    fiber (transportWords e (uncovered D (placeTiles e tiles))) z =
      uncovered (fiber (transportWords e D) z) (tiles z) := by
  ext y
  simp only [mem_fiber, mem_transportWords, mem_uncovered, IsInsensitive.placeTiles,
    Set.mem_iUnion, Set.mem_image, forall_exists_index, and_imp]
  rw [and_congr_right_iff]
  intro _
  constructor
  · intro h W hW hyW
    obtain ⟨x, rfl⟩ := Subspace.mem_range.1 hyW
    exact h _ z W hW rfl (Subspace.mem_range.2 ⟨x, by simp⟩)
  · rintro h _ z' W hW rfl hyW
    obtain ⟨x, hx⟩ := Subspace.mem_range.1 hyW
    rw [transportSubspace_apply, elim_comp_eq_elim_comp_iff] at hx
    obtain ⟨rfl, rfl⟩ := hx
    exact h W hW (Subspace.mem_range.2 ⟨x, rfl⟩)

/-- Tilings of the sections over the outer coordinates, each leaving density less than `c`
uncovered, give a tiling of the whole family leaving density less than `c` uncovered. -/
private lemma exists_tiling_of_sections {ι ζ ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype ζ]
    [Fintype ν] [DecidableEq ν] {e : ι ≃ ζ ⊕ ν} {D : Finset (ι → Fin (k + 1))} {c : ℝ}
    (h : ∀ z, ∃ 𝒱 : Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) ν),
      IsTiling 𝒱 (fiber (transportWords e D) z) ∧
        ((uncovered (fiber (transportWords e D) z) 𝒱).dens : ℝ) < c) :
    ∃ 𝒱 : Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) ι),
      IsTiling 𝒱 D ∧ ((uncovered D 𝒱).dens : ℝ) < c := by
  classical
  choose tiles htiles hc using h
  refine ⟨placeTiles e tiles, .placeTiles htiles, ?_⟩
  rw [← dens_transportWords e, ← average_density_fiber]
  simp_rw [fiber_uncovered_placeTiles]
  exact expect_lt (fun z _ ↦ (hc z).le) ⟨fun _ ↦ 0, mem_univ _, hc _⟩

/-- A positive-density set of nonempty fibers gives a proportional ambient density lower bound. -/
private lemma density_of_nonempty_fibers {k b : ℕ} {ι ζ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ζ]
    [Fintype (ζ → Fin (k + 1))]
    {e : ι ≃ ζ ⊕ Fin b} {R : Finset (ι → Fin (k + 1))}
    {good : Finset (ζ → Fin (k + 1))} {β : ℝ}
    (hgood : β ≤ (good.dens : ℝ))
    (hnonempty : ∀ z ∈ good, (fiber (transportWords e R) z).Nonempty) :
    β / ((k : ℝ) + 1) ^ b ≤ (R.dens : ℝ) := by
  classical
  have hcard : (Fintype.card (Fin b → Fin (k + 1)) : ℝ) = ((k : ℝ) + 1) ^ b := by
    simp only [Fintype.card_pi_const, Fintype.card_fin, Nat.cast_pow, Nat.cast_add,
      Nat.cast_one]
  have hfiber (z : ζ → Fin (k + 1)) (hz : z ∈ good) :
      1 / ((k : ℝ) + 1) ^ b ≤ ((fiber (transportWords e R) z).dens : ℝ) := by
    rw [← hcard]
    exact one_div_card_le_dens (hnonempty z hz)
  have haverage : (R.dens : ℝ) =
      𝔼 z : (ζ → Fin (k + 1)), ((fiber (transportWords e R) z).dens : ℝ) := by
    rw [average_density_fiber, dens_transportWords]
  rw [haverage, div_eq_mul_inv, mul_comm β (((k : ℝ) + 1) ^ b)⁻¹, ← one_div]
  apply le_trans (mul_le_mul_of_nonneg_left hgood (by positivity))
  rw [← expect_indicator_one (s := good), mul_expect]
  apply expect_le_expect
  intro z _
  by_cases hz : z ∈ good
  · rw [Set.indicator_of_mem (by simpa using hz)]
    simpa [Pi.one_apply, mul_one] using hfiber z hz
  · rw [Set.indicator_of_notMem (by simpa using hz), mul_zero]
    positivity

/-- The subspace chosen by `pickSubspace` in a family of density at least `β`, as a set of tiles
with at most one element. -/
noncomputable def pickTiles {b : ℕ} (hm : 1 ≤ m) (hmb : m ≤ b) (β : ℝ)
    (E : Finset (Fin b → Fin (k + 1))) :
    Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin b)) :=
  {V | β ≤ (E.dens : ℝ) ∧ V = pickSubspace hm hmb E}

private lemma isTiling_pickTiles {b : ℕ} (hm : 1 ≤ m) (hmb : m ≤ b) {β : ℝ}
    {E : Finset (Fin b → Fin (k + 1))}
    (hE : β ≤ (E.dens : ℝ) →
      ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin b), Subspace.IsContained V E) :
    IsTiling (pickTiles hm hmb β E) E where
  finite := (Set.finite_singleton (pickSubspace hm hmb E)).subset fun _ hV ↦ hV.2
  isContained := by
    rintro _ ⟨hβ, rfl⟩
    exact pickSubspace_isContained hm hmb (hE hβ)
  pairwiseDisjoint :=
    (Set.subsingleton_singleton.anti fun _ hV ↦ hV.2 :
      (pickTiles hm hmb β E).Subsingleton).pairwise _

/-- One stage of the tiling of a family of density at least `2 * β`: the tiles `pickTiles`
chooses in the sections over a block of `b` coordinates cover density at least
`β / (k + 1) ^ b`. -/
private lemma dens_uncovered_pickTiles_add_le {b : ℕ} (hm : 1 ≤ m) (hmb : m ≤ b) {β : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) {ι ζ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ζ]
    {e : ι ≃ ζ ⊕ Fin b} {U : Finset (ι → Fin (k + 1))}
    (hU : 2 * β ≤ (U.dens : ℝ))
    (htiles : ∀ z, IsTiling (pickTiles hm hmb β (fiber (transportWords e U) z))
      (fiber (transportWords e U) z)) :
    ((uncovered U (placeTiles e fun z ↦ pickTiles hm hmb β (fiber (transportWords e U) z))).dens
        : ℝ) + β / ((k : ℝ) + 1) ^ b ≤ (U.dens : ℝ) := by
  classical
  set 𝒱 := placeTiles e fun z ↦ pickTiles hm hmb β (fiber (transportWords e U) z)
  have hgood : β ≤ ((univ.filter fun z ↦
      β ≤ ((fiber (transportWords e U) z).dens : ℝ)).dens : ℝ) := by
    refine le_trans ?_ (density_ge_threshold (fun z ↦ by exact_mod_cast dens_le_one)
      (by linarith : β < 2 * β) (by rwa [average_density_fiber, dens_transportWords]))
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have hcovered := density_of_nonempty_fibers (e := e) (R := U \ uncovered U 𝒱) hgood
    fun z hz ↦ by
      rw [fiber_transportWords_sdiff, fiber_uncovered_placeTiles]
      have hpick : pickSubspace hm hmb (fiber (transportWords e U) z) ∈
          pickTiles hm hmb β (fiber (transportWords e U) z) := ⟨(mem_filter.1 hz).2, rfl⟩
      exact ⟨_, mem_sdiff.2 ⟨(htiles z).isContained _ hpick (fun _ ↦ 0),
        fun h ↦ (mem_uncovered.1 h).2 _ hpick (Subspace.mem_range.2 ⟨_, rfl⟩)⟩⟩
  rw [dens_sdiff_of_subset fun _ hw ↦ (mem_uncovered.1 hw).1] at hcovered
  linarith

/-- After one stage, the sections of the uncovered part over the remaining blocks are still
insensitive: whether a word is covered depends on its outer coordinates only through the section
of the family over them, which is the same for insensitive-equivalent words. -/
private lemma isInsensitive_fiber_uncovered_pickTiles {b : ℕ} (hm : 1 ≤ m) (hmb : m ≤ b)
    {β : ℝ} {i j : Fin (k + 1)} {ι ω ν ν₁ : Type*} [Fintype ι] [Fintype ω] [Fintype ν]
    [DecidableEq ν] [Fintype ν₁] [DecidableEq ν₁] {e : ι ≃ ω ⊕ ν} (s : ν ≃ ν₁ ⊕ Fin b)
    {U : Finset (ι → Fin (k + 1))}
    (hU : ∀ u, IsInsensitive i j (fiber (transportWords e U) u)) (v : ω ⊕ Fin b → Fin (k + 1)) :
    IsInsensitive i j (fiber (transportWords (regroup e (s.trans (Equiv.sumComm ν₁ (Fin b))))
      (uncovered U (placeTiles (regroup e s)
        fun z ↦ pickTiles hm hmb β (fiber (transportWords (regroup e s) U) z)))) v) := by
  rw [← Sum.elim_comp_inl_inr v]
  intro y y' hyy'
  rw [mem_fiber_regroup_sumComm, mem_fiber_regroup_sumComm, fiber_uncovered_placeTiles,
    fiber_uncovered_placeTiles, fiber_transportWords_regroup, fiber_transportWords_regroup,
    fiber_congr ((hU _).reindex s) hyy']

/-- The sections of a family over the outer coordinates and a first block are insensitive when
its sections over the outer coordinates are. -/
private lemma isInsensitive_fiber_regroup {i j : Fin (k + 1)} {ι ω ν ν₁ ν₂ : Type*} [Fintype ω]
    [Fintype ν] [DecidableEq ν] [Fintype ν₁] [Fintype ν₂] [DecidableEq ν₂] {e : ι ≃ ω ⊕ ν}
    (s : ν ≃ ν₁ ⊕ ν₂)
    {U : Finset (ι → Fin (k + 1))} (hU : ∀ u, IsInsensitive i j (fiber (transportWords e U) u))
    (z : ω ⊕ ν₁ → Fin (k + 1)) :
    IsInsensitive i j (fiber (transportWords (regroup e s) U) z) := by
  rw [← Sum.elim_comp_inl_inr z, fiber_transportWords_regroup]
  exact ((hU _).reindex s).fiberSection _

/-- The block density-increment tiling of paper Lemma 12.

The coordinates are split into an already consumed part `ω` and `T` fresh blocks of size `b`, and
the sections of the family over `ω` are insensitive. Each stage either finds that less than
`2 * β` of the density is left, or places the tiles of `pickTiles` in the sections over the first
fresh block, which cover density at least `β / (k + 1) ^ b`, and moves that block into `ω`.
Because those tiles are chosen from the sections alone, the sections of what is left over the new
`ω` are still insensitive. -/
private lemma exists_tiling_of_insensitive_sections {k : ℕ} (i : Fin k) {F : ℝ → ℕ}
    (hF : IsDHJBound k F) {m b : ℕ} (hm : 1 ≤ m) (hmb : m ≤ b) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (hb : Subspace.restrictAlphabetBound k F m β ≤ b) (T : ℕ) {ι ω : Type}
    [Fintype ι] [DecidableEq ι] [Fintype ω] (e : ι ≃ ω ⊕ Fin (T * b))
    (U : Finset (ι → Fin (k + 1)))
    (hU : ∀ v, IsInsensitive i.castSucc (Fin.last k) (fiber (transportWords e U) v)) :
    ∃ 𝒱 : Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) ι), IsTiling 𝒱 U ∧
      (((uncovered U 𝒱).dens : ℝ) < 2 * β ∨
        ((uncovered U 𝒱).dens : ℝ) + T * (β / ((k : ℝ) + 1) ^ b) ≤ (U.dens : ℝ)) := by
  induction T generalizing ω U with
  | zero => exact ⟨∅, .empty, .inr (by simp)⟩
  | succ S ih =>
    obtain hlt | hle := lt_or_ge (U.dens : ℝ) (2 * β)
    · exact ⟨∅, .empty, .inl (by simpa using hlt)⟩
    let s : Fin ((S + 1) * b) ≃ Fin (S * b) ⊕ Fin b :=
      (finSumFinEquiv.trans (finCongr (by ring))).symm
    have htiles (z : ω ⊕ Fin (S * b) → Fin (k + 1)) :=
      isTiling_pickTiles hm hmb (β := β) fun hz ↦
        exists_isContained_of_insensitive hF hm hβ₀ hb (isInsensitive_fiber_regroup s hU z) hz
    obtain ⟨𝒲, h𝒲, hsmall⟩ := ih _ _ (isInsensitive_fiber_uncovered_pickTiles hm hmb s hU)
    refine ⟨_ ∪ 𝒲, (IsTiling.placeTiles htiles).union h𝒲, ?_⟩
    have hstage := dens_uncovered_pickTiles_add_le hm hmb hβ₀ hβ₁ hle htiles
    rw [uncovered_union, Nat.cast_add_one]
    refine hsmall.imp_right ?_
    intro h
    linarith

/-- The tiling procedure tiles one insensitive family in `T` stages, over blocks of any size `b`
that supports the restricted-alphabet subspace lemma, once `T` exceeds the number of possible
density increments. -/
lemma tilingSufficient_mul {k m : ℕ} {F : ℝ → ℕ} (hF : IsDHJBound k F) (hm : 1 ≤ m)
    {β : ℝ} (hβ₀ : 0 < β) {b : ℕ} (hmb : m ≤ b)
    (hb : Subspace.restrictAlphabetBound k F m β ≤ b) {T : ℕ}
    (hT : 1 / (β / ((k : ℝ) + 1) ^ b) < T) :
    TilingSufficient k m β (T * b) := by
  intro i D hD
  have hD₁ : (D.dens : ℝ) ≤ 1 := by exact_mod_cast dens_le_one
  obtain hβ | hβ := lt_or_ge β 1
  · obtain ⟨𝒱, h𝒱, hsmall⟩ := exists_tiling_of_insensitive_sections i hF hm hmb hβ₀ hβ hb T
      (Equiv.emptySum (Fin 0) (Fin (T * b))).symm D fun v ↦ (hD.reindex _).fiberSection v
    refine ⟨𝒱, h𝒱, hsmall.resolve_right ?_⟩
    rw [div_lt_iff₀ (by positivity)] at hT
    intro h
    linarith [(by positivity : (0 : ℝ) ≤ (uncovered D 𝒱).dens)]
  · exact ⟨∅, .empty, by simp; linarith⟩

/-- A tiling of every section over some extra coordinates gives a tiling of the whole cube. -/
private lemma tilingSufficient_mono {k m N n : ℕ} {β : ℝ}
    (hN : TilingSufficient k m β N) (hNn : N ≤ n) :
    TilingSufficient k m β n := by
  intro i D hD
  exact exists_tiling_of_sections (e := (Subspace.cutEquiv (Nat.sub_add_cancel hNn)).symm)
    fun z ↦ hN i _ ((hD.reindex _).fiberSection z)

/-- A dimension sufficient for tiling one insensitive family by `m`-dimensional subspaces with
tolerance `β`: blocks whose size supports the restricted-alphabet subspace lemma, one more than the
number of possible density increments. -/
noncomputable def tilingBound (k : ℕ) (F : ℝ → ℕ) (m : ℕ) (β : ℝ) : ℕ :=
  (⌊((k : ℝ) + 1) ^ max m (Subspace.restrictAlphabetBound k F m β) / β⌋₊ + 1) *
    max m (Subspace.restrictAlphabetBound k F m β)

/-- `TilingSufficient k m β n` holds for every `n ≥ tilingBound k F m β`. -/
lemma tilingSufficient_of_le {k m n : ℕ} {F : ℝ → ℕ} (hF : IsDHJBound k F) (hm : 1 ≤ m)
    {β : ℝ} (hβ₀ : 0 < β) (hn : tilingBound k F m β ≤ n) : TilingSufficient k m β n := by
  refine tilingSufficient_mono
    (tilingSufficient_mul hF hm hβ₀ (le_max_left _ _) (le_max_right _ _) ?_) hn
  rw [one_div_div, Nat.cast_add, Nat.cast_one]
  exact Nat.lt_floor_add_one _

/-- Pulling an insensitive family back through a subspace preserves its sensitivity pair. -/
lemma parameterPreimage_isInsensitive {α η ι : Type*}
    [Fintype (η → α)] {a b : α} (V : Combinatorics.Subspace η α ι) {D : Finset (ι → α)}
    (hD : IsInsensitive a b D) : IsInsensitive a b (parameterPreimage V D) := by
  classical
  intro x y hxy
  simp only [parameterPreimage, mem_filter, mem_univ, true_and]
  apply hD
  intro c hca hcb i
  cases hi : V.idxFun i with
  | inl d => rw [V.apply_inl hi, V.apply_inl hi]
  | inr e =>
    rw [V.apply_inr hi, V.apply_inr hi]
    exact hxy c hca hcb e

/-- Inside each subspace `V ∈ 𝒱`, the subspaces `tiles V` of its parameter cube, composed with
`V`. -/
def composeTiles {α η θ ι : Type*} (𝒱 : Set (Combinatorics.Subspace θ α ι))
    (tiles : Combinatorics.Subspace θ α ι → Set (Combinatorics.Subspace η α θ)) :
    Set (Combinatorics.Subspace η α ι) :=
  ⋃ V ∈ 𝒱, Subspace.compose V '' tiles V

variable {M n : ℕ} {A E : Finset (Fin n → Fin (k + 1))}
  {𝒱 : Set (Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n))}
  {tiles : Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n) →
    Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin M))}

/-- Tilings of the parameter preimages of `E` inside the subspaces of a tiling of `A`, composed
with those subspaces, form a tiling of `A ∩ E`. -/
lemma IsTiling.composeTiles (h𝒱 : IsTiling 𝒱 A)
    (htiles : ∀ V ∈ 𝒱, IsTiling (tiles V) (parameterPreimage V E)) :
    IsTiling (composeTiles 𝒱 tiles) (A ∩ E) where
  finite := h𝒱.finite.biUnion fun V hV ↦ (htiles V hV).finite.image _
  isContained := by
    simp only [IsInsensitive.composeTiles, Set.mem_iUnion, Set.mem_image]
    rintro _ ⟨V, hV, W, hW, rfl⟩ x
    have hx := (htiles V hV).isContained W hW x
    simp only [parameterPreimage, mem_filter, mem_univ, true_and] at hx
    simpa using ⟨h𝒱.isContained V hV (W x), hx⟩
  pairwiseDisjoint := by
    rw [Set.pairwiseDisjoint_iff]
    simp only [IsInsensitive.composeTiles, Set.mem_iUnion, Set.mem_image]
    rintro _ ⟨V, hV, W, hW, rfl⟩ _ ⟨V', hV', W', hW', rfl⟩ ⟨w, hw, hw'⟩
    obtain ⟨x, rfl⟩ := Subspace.mem_range.1 hw
    obtain ⟨x', hx'⟩ := Subspace.mem_range.1 hw'
    simp only [Subspace.compose_apply] at hx'
    obtain rfl := Set.pairwiseDisjoint_iff.1 h𝒱.pairwiseDisjoint hV hV'
      ⟨V (W x), Subspace.mem_range.2 ⟨W x, rfl⟩, Subspace.mem_range.2 ⟨W' x', hx'⟩⟩
    rw [Set.pairwiseDisjoint_iff.1 (htiles V hV).pairwiseDisjoint hW hW'
      ⟨W x, Subspace.mem_range.2 ⟨x, rfl⟩, Subspace.mem_range.2 ⟨x', Subspace.injective V hx'⟩⟩]

/-- Mapping a parameter-cube family into a subspace scales its ambient density by the density of
the whole subspace range. -/
private lemma dens_map_subspace_eq_mul_range {α η ι : Type*}
    [Fintype (η → α)] [Fintype (ι → α)] [DecidableEq (ι → α)]
    (V : Combinatorics.Subspace η α ι) (A : Finset (η → α)) :
    ((A.map ⟨V, Subspace.injective V⟩).dens : ℝ) =
      (A.dens : ℝ) * ((Subspace.range V).dens : ℝ) := by
  simp only [nnratCast_dens, Subspace.range, card_map]
  rw [card_image_iff.mpr (Subspace.injective V).injOn]
  by_cases h : Fintype.card (η → α) = 0
  · let : IsEmpty (η → α) := Fintype.card_eq_zero_iff.mp h
    have hA : A = ∅ := Subsingleton.elim _ _
    rw [hA]
    simp
  · field_simp
    simp only [card_univ]

/-- Families of relative density at most `ε` inside the subspaces of a tiling have total density
at most `ε`. -/
private lemma dens_biUnion_map_le (h𝒱 : IsTiling 𝒱 A)
    {L : Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n) → Finset (Fin M → Fin (k + 1))}
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hL : ∀ V ∈ 𝒱, ((L V).dens : ℝ) ≤ ε) :
    ((h𝒱.finite.toFinset.biUnion fun V ↦ (L V).map ⟨V, Subspace.injective V⟩).dens : ℝ) ≤ ε := by
  have hdisjoint : (h𝒱.finite.toFinset : Set _).PairwiseDisjoint
      fun V : Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n) ↦ Subspace.range V := by
    simpa [← pairwiseDisjoint_coe] using h𝒱.pairwiseDisjoint
  calc ((h𝒱.finite.toFinset.biUnion fun V ↦ (L V).map ⟨V, Subspace.injective V⟩).dens : ℝ)
      ≤ ∑ V ∈ h𝒱.finite.toFinset, ((L V).dens : ℝ) * ((Subspace.range V).dens : ℝ) := by
        simp_rw [← dens_map_subspace_eq_mul_range, ← NNRat.cast_sum]
        exact_mod_cast dens_biUnion_le
    _ ≤ ∑ V ∈ h𝒱.finite.toFinset, ε * ((Subspace.range V).dens : ℝ) := by
        gcongr with V hV
        exact hL V (by simpa using hV)
    _ = ε * ((h𝒱.finite.toFinset.biUnion Subspace.range).dens : ℝ) := by
        rw [dens_biUnion hdisjoint, NNRat.cast_sum, mul_sum]
    _ ≤ ε := mul_le_of_le_one_right hε₀ (by exact_mod_cast dens_le_one)

/-- A word of `A ∩ E` missed by all composed tiles is missed by all subspaces of `𝒱`, or lies in
the image of the part of the preimage of `E` that the tiles inside its subspace leave uncovered. -/
private lemma uncovered_composeTiles_subset (h𝒱 : 𝒱.Finite) :
    uncovered (A ∩ E) (composeTiles 𝒱 tiles) ⊆ uncovered A 𝒱 ∪
      h𝒱.toFinset.biUnion fun V ↦
        (uncovered (parameterPreimage V E) (tiles V)).map ⟨V, Subspace.injective V⟩ := by
  intro w hw
  rw [mem_uncovered, mem_inter] at hw
  rw [mem_union, mem_uncovered]
  by_cases h : ∃ V ∈ 𝒱, w ∈ Subspace.range V
  · right
    obtain ⟨V, hV, hwV⟩ := h
    obtain ⟨x, rfl⟩ := Subspace.mem_range.1 hwV
    refine mem_biUnion.2 ⟨V, by simpa using hV, mem_map.2 ⟨x, ?_, rfl⟩⟩
    rw [mem_uncovered]
    refine ⟨by simpa [parameterPreimage] using hw.1.2, ?_⟩
    intro W hW hxW
    obtain ⟨y, rfl⟩ := Subspace.mem_range.1 hxW
    exact hw.2 _ (Set.mem_biUnion hV (Set.mem_image_of_mem _ hW))
      (Subspace.mem_range.2 ⟨y, by simp⟩)
  · exact .inl ⟨hw.1.1, fun V hV hwV ↦ h ⟨V, hV, hwV⟩⟩

/-- Composing tilings that leave relative density at most `ε` of the preimages of `E` uncovered
leaves at most `ε` more of `A ∩ E` uncovered than `𝒱` leaves of `A`. -/
private lemma dens_uncovered_composeTiles_le (h𝒱 : IsTiling 𝒱 A) {ε : ℝ} (hε₀ : 0 ≤ ε)
    (hε : ∀ V ∈ 𝒱, ((uncovered (parameterPreimage V E) (tiles V)).dens : ℝ) ≤ ε) :
    ((uncovered (A ∩ E) (composeTiles 𝒱 tiles)).dens : ℝ) ≤ (uncovered A 𝒱).dens + ε := by
  have h := (NNRat.cast_le (K := ℝ)).2 ((dens_mono (uncovered_composeTiles_subset
    (A := A) (E := E) (tiles := tiles) h𝒱.finite)).trans (dens_union_le _ _))
  rw [NNRat.cast_add] at h
  linarith [dens_biUnion_map_le h𝒱 hε₀ hε]

/-- An ambient dimension is sufficient for tiling intersections of `r` insensitive families: each
of them has a tiling by `m`-dimensional subspaces leaving density less than `2 * r * β`
uncovered. -/
def IntersectionTilingSufficient (k r m : ℕ) (β : ℝ) (n : ℕ) : Prop :=
  ∀ hrk : r ≤ k, ∀ D : Fin r → Finset (Fin n → Fin (k + 1)),
    (∀ i, IsInsensitive (Fin.castLE hrk i).castSucc (Fin.last k) (D i)) →
    ∃ 𝒱 : Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n)),
      IsTiling 𝒱 (intersection D) ∧ ((uncovered (intersection D) 𝒱).dens : ℝ) < 2 * r * β

/-- One indexed insensitive family is exactly the one-family tiling statement. -/
private lemma intersectionTilingSufficient_one {β : ℝ} (h : TilingSufficient k m β n) :
    IntersectionTilingSufficient k 1 m β n := by
  intro hrk D hD
  have hD₀ : intersection D = D 0 := by
    ext x
    simp [Fin.forall_fin_one]
  simpa [hD₀] using h _ (D 0) (hD 0)

/-- Tiling the intersection of the first `r` families by `M`-dimensional subspaces, and the
preimage of the last family inside each of them by `m`-dimensional subspaces, tiles the
intersection of all `r + 1`. -/
private lemma extend_intersection_tiling {r : ℕ} {β : ℝ} (hβ₀ : 0 < β)
    (houter : IntersectionTilingSufficient k r M β n) (hinner : TilingSufficient k m β M) :
    IntersectionTilingSufficient k (r + 1) m β n := by
  intro hrk D hD
  obtain ⟨𝒱, h𝒱, houter⟩ := houter (by omega) _ fun i ↦ hD i.castSucc
  choose tiles htiles hinner using fun V : Combinatorics.Subspace (Fin M) (Fin (k + 1)) (Fin n) ↦
    hinner _ _ (parameterPreimage_isInsensitive V (hD (Fin.last r)))
  refine ⟨composeTiles 𝒱 tiles, ?_, ?_⟩
  · rw [intersection_eq_inter_last]
    exact h𝒱.composeTiles fun V _ ↦ htiles V
  · rw [intersection_eq_inter_last]
    have h := dens_uncovered_composeTiles_le h𝒱 (by positivity) fun V _ ↦ (hinner V).le
    rw [Nat.cast_add_one]
    linarith

/-- Intersection-tiling sufficiency in one dimension gives it in every larger one. -/
private lemma intersectionTilingSufficient_mono {r N : ℕ} {β : ℝ}
    (hN : IntersectionTilingSufficient k r m β N) (hNn : N ≤ n) :
    IntersectionTilingSufficient k r m β n := by
  intro hrk D hD
  refine exists_tiling_of_sections (e := (Subspace.cutEquiv (Nat.sub_add_cancel hNn)).symm) ?_
  intro z
  have hz : fiber (transportWords (Subspace.cutEquiv (Nat.sub_add_cancel hNn)).symm
      (intersection D)) z = intersection fun i ↦
        fiber (transportWords (Subspace.cutEquiv (Nat.sub_add_cancel hNn)).symm (D i)) z := by
    ext y
    simp
  rw [hz]
  exact hN hrk _ fun i ↦ ((hD i).reindex _).fiberSection z

/-- A dimension sufficient for tiling an intersection of `r` insensitive families by
`m`-dimensional subspaces with tolerance `β`, by induction on `r`: tile the first `r - 1` families
by subspaces large enough to tile the last one. -/
noncomputable def intersectionTilingBound (k : ℕ) (F : ℝ → ℕ) : ℕ → ℕ → ℝ → ℕ
  | 0, _, _ => 0
  | 1, m, β => tilingBound k F m β
  | r + 2, m, β => intersectionTilingBound k F (r + 1) (max 1 (tilingBound k F m β)) β

/-- `IntersectionTilingSufficient k r m β n` holds for every
`n ≥ intersectionTilingBound k F r m β`. -/
lemma intersectionTilingSufficient_of_le {r : ℕ} {F : ℝ → ℕ} (hF : IsDHJBound k F)
    (hr₀ : 1 ≤ r) (hm : 1 ≤ m) {β : ℝ} (hβ₀ : 0 < β)
    (hn : intersectionTilingBound k F r m β ≤ n) :
    IntersectionTilingSufficient k r m β n := by
  refine intersectionTilingSufficient_mono ?_ hn
  clear hn
  induction r using Nat.strong_induction_on generalizing m with
  | ind r ih =>
    obtain _ | _ | r := r
    · omega
    · exact intersectionTilingSufficient_one (tilingSufficient_of_le hF hm hβ₀ le_rfl)
    · exact extend_intersection_tiling hβ₀ (ih (r + 1) (by omega) (by omega) (le_max_left _ _))
        (tilingSufficient_of_le hF hm hβ₀ (le_max_right _ _))

/-- An intersection of insensitive families can be tiled by disjoint subspaces. -/
lemma exists_disjoint_subspaces_iInter {r : ℕ} {F : ℝ → ℕ} (hF : IsDHJBound k F)
    (hr₀ : 1 ≤ r) (hrk : r ≤ k) (hm : 1 ≤ m) {β : ℝ} (hβ₀ : 0 < β)
    (hn : intersectionTilingBound k F r m β ≤ n) {D : Fin r → Finset (Fin n → Fin (k + 1))}
    (hD : ∀ i, IsInsensitive (Fin.castLE hrk i).castSucc (Fin.last k) (D i)) :
    ∃ 𝒱 : Set (Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n)),
      IsTiling 𝒱 (intersection D) ∧ ((uncovered (intersection D) 𝒱).dens : ℝ) < 2 * r * β :=
  intersectionTilingSufficient_of_le hF hr₀ hm hβ₀ hn hrk D hD

end IsInsensitive
end DensityHalesJewett
end

/-! # DensityHalesJewett.DensityIncrement.Parameters -/

section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/

/-!
# Numerical parameters of the density increment

The thresholds `θ`, `η` and `γ` for `k` letters and density `δ`, and their monotonicity and
positivity. They also depend on a number `N`: the proof applies density Hales--Jewett over `k`
letters at density `δ / 4` in dimension `N + 1`.
-/


namespace DensityHalesJewett

namespace Parameters

/-- The denominator of `θ`, the number of lines in dimension `N + 1` over `k` letters, is
positive. -/
lemma θ_denominator_pos (k N : ℕ) : 0 < (k + 1) ^ (N + 1) - k ^ (N + 1) :=
  Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (lt_add_one k) N.succ_ne_zero)

/-- The correlated-fibers threshold for `k` letters and density `δ`. -/
noncomputable def θ (k N : ℕ) (δ : ℝ) : ℝ :=
  δ / 4 / ((k + 1) ^ (N + 1) - k ^ (N + 1) : ℕ)

/-- The threshold is monotone in the density. -/
lemma θ_mono (k N : ℕ) {δ ρ : ℝ} (hδρ : δ ≤ ρ) : θ k N δ ≤ θ k N ρ := by
  unfold θ
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

lemma θ_pos (k N : ℕ) {δ : ℝ} (hδ : 0 < δ) : 0 < θ k N δ := by
  unfold θ
  exact div_pos (by positivity) (Nat.cast_pos.2 (θ_denominator_pos k N))

/-- The error tolerance for `k` letters and density `δ`. -/
noncomputable def η (k N : ℕ) (δ : ℝ) : ℝ :=
  min (δ * θ k N δ / 48) (min (θ k N δ / 4) (δ / 6))

/-- The error tolerance is monotone in the density. -/
lemma η_mono (k N : ℕ) {δ ρ : ℝ} (hδ : 0 < δ) (hδρ : δ ≤ ρ) : η k N δ ≤ η k N ρ := by
  unfold η
  refine min_le_min ?_ (min_le_min ?_ ?_)
  · apply div_le_div_of_nonneg_right
    · exact mul_le_mul hδρ (θ_mono k N hδρ) (θ_pos k N hδ).le (hδ.trans_le hδρ).le
    · norm_num
  · exact div_le_div_of_nonneg_right (θ_mono k N hδρ) (by norm_num)
  · exact div_le_div_of_nonneg_right hδρ (by norm_num)

lemma η_pos (k N : ℕ) {δ : ℝ} (hδ : 0 < δ) : 0 < η k N δ := by
  unfold η
  apply lt_min
  · positivity [θ_pos k N hδ]
  · apply lt_min
    · positivity [θ_pos k N hδ]
    · positivity

/-- The density increment for `k` letters and density `δ`. -/
noncomputable def γ (k N : ℕ) (δ : ℝ) : ℝ :=
  min (δ * η k N δ ^ 2 / k) (min (η k N δ ^ 2 / 2) (3 * η k N δ))

/-- The increment is monotone in the density. -/
lemma γ_mono (k N : ℕ) {δ ρ : ℝ} (hδ : 0 < δ) (hδρ : δ ≤ ρ) : γ k N δ ≤ γ k N ρ := by
  have hη := η_mono k N hδ hδρ
  have hηsq : η k N δ ^ 2 ≤ η k N ρ ^ 2 := pow_le_pow_left₀ (η_pos k N hδ).le hη 2
  unfold γ
  refine min_le_min ?_ (min_le_min ?_ ?_)
  · apply div_le_div_of_nonneg_right
    · exact mul_le_mul hδρ hηsq (by positivity) (hδ.trans_le hδρ).le
    · positivity
  · exact div_le_div_of_nonneg_right hηsq (by norm_num)
  · exact mul_le_mul_of_nonneg_left hη (by norm_num)

lemma γ_pos {k : ℕ} (hk : 2 ≤ k) (N : ℕ) {δ : ℝ} (hδ : 0 < δ) : 0 < γ k N δ := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  unfold γ
  positivity [η_pos k N hδ]

lemma η_lt_θ_div_two (k N : ℕ) {δ : ℝ} (hδ : 0 < δ) : η k N δ < θ k N δ / 2 := by
  unfold η
  apply lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _))
  linarith [θ_pos k N hδ]

lemma η_le_δ_div_six (k N : ℕ) (δ : ℝ) : η k N δ ≤ δ / 6 := by
  unfold η
  exact (min_le_right _ _).trans (min_le_right _ _)

lemma γ_le_η_sq_div_two (k N : ℕ) (δ : ℝ) : γ k N δ ≤ η k N δ ^ 2 / 2 := by
  unfold γ
  exact (min_le_right _ _).trans (min_le_left _ _)

lemma γ_le_three_mul_η (k N : ℕ) (δ : ℝ) : γ k N δ ≤ 3 * η k N δ := by
  unfold γ
  exact (min_le_right _ _).trans (min_le_right _ _)

/-- The correlated-fiber threshold is at most one in the admissible parameter range. -/
lemma θ_le_one (k N : ℕ) {δ : ℝ} (hδ₁ : δ ≤ 1) : θ k N δ ≤ 1 := by
  unfold θ
  rw [div_le_one (Nat.cast_pos.2 (θ_denominator_pos k N))]
  exact (by linarith : δ / 4 ≤ 1).trans (Nat.one_le_cast.2 (θ_denominator_pos k N))

/-- The numerical parameters turn the absolute density left outside a large intersection into
the required relative density gain. -/
lemma mul_one_sub_θ_div_four_le (k N : ℕ) {δ : ℝ} (hδ₀ : 0 < δ) :
    (δ + 6 * η k N δ) * (1 - θ k N δ / 4) ≤ δ - 3 * η k N δ := by
  have hη : η k N δ ≤ δ * θ k N δ / 48 :=
    min_le_left (δ * θ k N δ / 48) (min (θ k N δ / 4) (δ / 6))
  nlinarith [hη, θ_pos k N hδ₀, η_pos k N hδ₀,
    mul_nonneg hδ₀.le (θ_pos k N hδ₀).le,
    mul_nonneg (η_pos k N hδ₀).le (θ_pos k N hδ₀).le]

/-- On a set of density at least `δ / 2`, the gain `6 * η` absorbs `k` increments `γ`. -/
lemma add_γ_mul_add_mul_γ_le {k : ℕ} (hk : 0 < k) (N : ℕ) {δ c : ℝ} (hδ₀ : 0 < δ)
    (hδ₁ : δ ≤ 1) (hc : δ / 2 ≤ c) :
    (δ + γ k N δ) * c + k * γ k N δ ≤ (δ + 6 * η k N δ) * c := by
  have hγ : k * γ k N δ ≤ δ * η k N δ ^ 2 :=
    (le_div_iff₀' (by positivity)).1 (min_le_left _ _)
  have hη := η_le_δ_div_six k N δ
  nlinarith [mul_nonneg (sub_nonneg.2 (γ_le_three_mul_η k N δ)) (by linarith : 0 ≤ c),
    mul_le_mul_of_nonneg_left hc (η_pos k N hδ₀).le,
    mul_le_mul_of_nonneg_left (hη.trans (by linarith) : η k N δ ≤ 1 / 6)
      (mul_pos hδ₀ (η_pos k N hδ₀)).le]

end Parameters

end DensityHalesJewett
end

/-! # ShelahHalesJewett.Line -/

section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/

/-!
# Lines and subspaces

Constructions on Mathlib's `Combinatorics.Line` and `Combinatorics.Subspace` used in Shelah's proof
of the Hales--Jewett theorem.

## Main definitions

* `Combinatorics.Line.reindex`: change the index type of a line.
* `Combinatorics.Subspace.prodLine`: the subspace spanned by a subspace and a line on disjoint sets
  of coordinates.
* `Combinatorics.Subspace.compLine`: a line of the parameter cube of a subspace, as a line of the
  ambient cube.

## Main results

* `Combinatorics.Line.exists_map_eq_of_card_le`: in a cube of dimension `N` colored with at most
  `N` colors, some line has the same color at two given letters.
-/


namespace Combinatorics

variable {η α ι ι' κ : Type*}

namespace Line

/-- Change the index type of a line. -/
def reindex (l : Line α ι) (e : ι ≃ ι') : Line α ι' where
  idxFun := l.idxFun ∘ e.symm
  proper := let ⟨i, hi⟩ := l.proper; ⟨e i, by simp [hi]⟩

@[simp]
lemma reindex_apply (l : Line α ι) (e : ι ≃ ι') (x : α) : l.reindex e x = l x ∘ e.symm := rfl

/-- If a cube of dimension `N` is colored with at most `N` colors, then for any two letters `a` and
`b` some line has the same color at `a` and at `b`.

The `N + 1` words that are `a` on an initial segment of the coordinates and `b` afterwards cannot
have distinct colors. Two of them with the same color are the points at `a` and at `b` of the line
whose wildcards are the coordinates on which they differ. -/
theorem exists_map_eq_of_card_le [Finite κ] {N : ℕ} (hN : Nat.card κ ≤ N) (a b : α)
    (C : (Fin N → α) → κ) : ∃ l : Line α (Fin N), C (l a) = C (l b) := by
  cases nonempty_fintype κ
  let u (j : Fin (N + 1)) (p : Fin N) : α := if (p : ℕ) < j then a else b
  obtain ⟨j, j', hne, h⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun j ↦ C (u j))
    (by simpa [Nat.card_eq_fintype_card] using Nat.lt_succ_of_le hN)
  wlog hlt : (j : ℕ) < j' generalizing j j'
  · exact this j' j hne.symm h.symm (by grind)
  let l : Line α (Fin N) :=
    ⟨fun p ↦ if (p : ℕ) < j then some a else if (p : ℕ) < j' then none else some b,
      ⟨⟨j, by grind⟩, by simp [hlt]⟩⟩
  refine ⟨l, ?_⟩
  convert h.symm using 2 <;> ext p <;> grind [coe_apply]

end Line

namespace Subspace

/-- A subspace of `ι → α` and a line of `ι' → α` span a subspace of `ι ⊕ ι' → α` with one more
dimension, `none`, along the line. -/
def prodLine (V : Subspace η α ι) (l : Line α ι') : Subspace (Option η) α (ι ⊕ ι') where
  idxFun := Sum.elim (fun i ↦ (V.idxFun i).map id some) fun i ↦ (l.idxFun i).elim (.inr none) .inl
  proper
    | none => let ⟨i, hi⟩ := l.proper; ⟨.inr i, by simp [hi]⟩
    | some e => let ⟨i, hi⟩ := V.proper e; ⟨.inl i, by simp [hi]⟩

@[simp]
lemma prodLine_apply (V : Subspace η α ι) (l : Line α ι') (x : Option η → α) :
    V.prodLine l x = Sum.elim (V (x ∘ some)) (l (x none)) := by
  funext i
  cases i with
  | inl i => cases h : V.idxFun i <;> simp [prodLine, coe_apply, h]
  | inr i => cases h : l.idxFun i <;> simp [prodLine, coe_apply, h]

/-- A line of the parameter cube of a subspace, as a line of the ambient cube. -/
def compLine (V : Subspace η α ι) (l : Line α η) : Line α ι where
  idxFun i := (V.idxFun i).elim some l.idxFun
  proper := let ⟨e, he⟩ := l.proper; let ⟨i, hi⟩ := V.proper e; ⟨i, by simp [hi, he]⟩

@[simp]
lemma compLine_apply (V : Subspace η α ι) (l : Line α η) (x : α) : V.compLine l x = V (l x) := by
  funext i
  cases h : V.idxFun i <;> simp [compLine, coe_apply, h]

end Subspace

end Combinatorics
end

/-! # ShelahHalesJewett.HalesJewett -/

section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/

/-!
# Shelah's bound for the Hales--Jewett numbers

Shelah's proof of the Hales--Jewett theorem, by induction on the alphabet.

To pass from `α` to `Option α`, fix a letter `a₀` of `α`.
`Combinatorics.Subspace.exists_insensitive` gives a subspace on which the color of a word does not
change when a `none` is replaced by `some a₀`. On this subspace the coloring is determined by the
words over `α`, so a monochromatic line over `α` in its parameter cube is also monochromatic at
`none`.

The subspace is built dimension by dimension. Each dimension is a line in a block of new
coordinates, given by `Combinatorics.Line.exists_map_eq_of_card_le`, whose points at the two
letters have the same color for every choice of the other coordinates.

## Main definitions

* `Combinatorics.Subspace.insensitiveBound`: the dimension of the cube in
  `Combinatorics.Subspace.exists_insensitive`.
* `Combinatorics.Line.shelahBound`: Shelah's bound for the Hales--Jewett numbers.

## Main results

* `Combinatorics.Subspace.exists_insensitive`: in a cube of dimension `insensitiveBound`, every
  coloring is insensitive to two given letters on a subspace.
* `Combinatorics.Line.exists_mono_of_card_eq_shelahBound`: the Hales--Jewett theorem in dimension
  `shelahBound`.
* `Combinatorics.Line.exists_mono_of_shelahBound_le`: the Hales--Jewett theorem in every dimension
  at least `shelahBound`, over a nonempty alphabet.

## References

* S. Shelah, *Primitive recursive bounds for van der Waerden numbers*, J. Amer. Math. Soc. 1
  (1988), 683--697.
-/


namespace Combinatorics

namespace Subspace

/-- A dimension in which every coloring with `r` colors of the words over `k` letters is
insensitive to two given letters on an `n`-dimensional subspace. Each dimension of the subspace
takes a block of as many coordinates as there are colorings of the words on the earlier blocks. -/
def insensitiveBound (k : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, r => insensitiveBound k n (r ^ k) + r ^ k ^ insensitiveBound k n (r ^ k)

/-- In a cube of dimension `insensitiveBound`, every coloring is insensitive to the letters `a`
and `b` on some `η`-dimensional subspace: replacing `a` by `b` in any coordinates of a point of
the subspace does not change its color. -/
theorem exists_insensitive (α : Type) [Finite α] (a b : α) (η : Type) [Finite η]
    (κ : Type) [Finite κ] :
    ∃ (ι : Type) (_ : Fintype ι),
      Fintype.card ι = insensitiveBound (Nat.card α) (Nat.card η) (Nat.card κ) ∧
      ∀ C : (ι → α) → κ, ∃ V : Subspace η α ι,
        ∀ x y : η → α, (∀ e, x e = y e ∨ x e = a ∧ y e = b) → C (V x) = C (V y) := by
  induction η using Finite.induction_empty_option generalizing κ with
  | @of_equiv η η' e ih =>
    obtain ⟨ι, _, hι, h⟩ := ih κ
    refine ⟨ι, ‹_›, Nat.card_congr e ▸ hι, ?_⟩
    intro C
    obtain ⟨V, hV⟩ := h C
    refine ⟨V.reindex e (.refl α) (.refl ι), ?_⟩
    intro x y hxy
    have key (z : η' → α) : V.reindex e (.refl α) (.refl ι) z = V (z ∘ e) := by
      ext
      simp
    rw [key, key]
    apply hV
    intro e'
    exact hxy (e e')
  | h_empty =>
    refine ⟨Empty, inferInstance, by simp [insensitiveBound], ?_⟩
    intro C
    refine ⟨⟨fun i ↦ i.elim, fun e ↦ e.elim⟩, ?_⟩
    intro x y _
    rw [Subsingleton.elim x y]
  | h_option ih =>
    obtain ⟨ι, _, hι, h⟩ := ih (α → κ)
    refine ⟨ι ⊕ Fin (Nat.card ((ι → α) → κ)), inferInstance,
      by simp [insensitiveBound, Nat.card_fun, hι], ?_⟩
    intro C
    obtain ⟨l, hl⟩ := Line.exists_map_eq_of_card_le le_rfl a b
      fun (u : Fin (Nat.card ((ι → α) → κ)) → α) (w : ι → α) ↦ C (Sum.elim w u)
    obtain ⟨V, hV⟩ := h fun w x ↦ C (Sum.elim w (l x))
    refine ⟨V.prodLine l, ?_⟩
    intro x y hxy
    rw [prodLine_apply, prodLine_apply]
    apply (congrFun (hV (x ∘ some) (y ∘ some) fun e ↦ hxy (some e)) (x none)).trans
    grind [congrFun hl (V (y ∘ some))]

end Subspace

namespace Line

/-- Shelah's bound for the Hales--Jewett number of `k` letters and `r` colors: the dimension of a
cube in which every coloring is insensitive to two letters on a subspace whose dimension is the
bound for `k - 1` letters. -/
def shelahBound : ℕ → ℕ → ℕ
  | 0, r => min r 1
  | 1, _ => 1
  | k + 2, r => Subspace.insensitiveBound (k + 2) (shelahBound (k + 1) r) r

/-- The Hales--Jewett theorem with Shelah's bound, for some index type of cardinality
`shelahBound`. See `exists_mono_of_card_eq_shelahBound`. -/
private lemma exists_mono_shelahBound' (α : Type) [Finite α] (κ : Type) [Finite κ] :
    ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι = shelahBound (Nat.card α) (Nat.card κ) ∧
      ∀ C : (ι → α) → κ, ∃ l : Line α ι, l.IsMono C := by
  induction α using Finite.induction_empty_option generalizing κ with
  | @of_equiv α α' e ih =>
    obtain ⟨ι, _, hι, h⟩ := ih κ
    refine ⟨ι, ‹_›, Nat.card_congr e ▸ hι, ?_⟩
    intro C
    obtain ⟨l, c, hc⟩ := h fun v ↦ C (e ∘ v)
    refine ⟨l.map e, c, ?_⟩
    intro x
    rw [← e.apply_symm_apply x, map_apply]
    exact hc _
  | h_empty =>
    rcases isEmpty_or_nonempty κ with hκ | hκ
    · refine ⟨Empty, inferInstance, by simp [shelahBound], ?_⟩
      intro C
      exact isEmptyElim (C isEmptyElim)
    · refine ⟨Unit, inferInstance, by simp [shelahBound, Nat.succ_le_iff], ?_⟩
      intro C
      exact ⟨default, Classical.arbitrary κ, isEmptyElim⟩
  | @h_option α _ ih =>
    rcases isEmpty_or_nonempty α with hα | hα
    · refine ⟨Unit, inferInstance, by simp [shelahBound], ?_⟩
      intro C
      refine ⟨diagonal _ Unit, C (diagonal _ Unit none), ?_⟩
      intro x
      rw [Subsingleton.elim x none]
    obtain ⟨ι', _, hι', h'⟩ := ih κ
    obtain ⟨ι, _, hι, h⟩ :=
      Subspace.exists_insensitive (Option α) none (some (Classical.arbitrary α)) ι' κ
    refine ⟨ι, ‹_›, ?_, ?_⟩
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.card_pos (α := α)).ne'
      rw [hι, Finite.card_option, hk, shelahBound, Nat.card_eq_fintype_card (α := ι'), hι', hk]
    intro C
    obtain ⟨V, hV⟩ := h C
    obtain ⟨l, c, hc⟩ := h' fun w ↦ C (V (some ∘ w))
    refine ⟨V.compLine (l.map some), c, ?_⟩
    intro x
    rw [Subspace.compLine_apply]
    have hsome (x' : α) : C (V (l.map some (some x'))) = c := by simpa using hc x'
    rcases x with _ | x
    · rw [← hsome (Classical.arbitrary α)]
      apply hV
      intro e
      cases he : l.idxFun e <;> simp [map, he]
    · exact hsome x

variable {α κ ι : Type*} [Fintype α] [Fintype κ] [Fintype ι]

/-- The **Hales--Jewett theorem** with Shelah's bound: every coloring of the words over `α` indexed
by a type of cardinality `shelahBound (card α) (card κ)` has a monochromatic line. -/
theorem exists_mono_of_card_eq_shelahBound
    (h : Fintype.card ι = shelahBound (Fintype.card α) (Fintype.card κ)) (C : (ι → α) → κ) :
    ∃ l : Line α ι, l.IsMono C := by
  obtain ⟨ι₀, _, hι₀, h₀⟩ :=
    exists_mono_shelahBound' (Fin (Fintype.card α)) (Fin (Fintype.card κ))
  rw [Nat.card_fin, Nat.card_fin, ← h] at hι₀
  let eα := Fintype.equivFin α
  let eκ := Fintype.equivFin κ
  let eι := Fintype.equivOfCardEq hι₀
  obtain ⟨l, c, hc⟩ := h₀ fun v ↦ eκ (C (eα.symm ∘ v ∘ eι.symm))
  refine ⟨(l.map eα.symm).reindex eι, eκ.symm c, ?_⟩
  intro x
  rw [reindex_apply, ← eα.symm_apply_apply x, map_apply]
  exact eκ.eq_symm_apply.2 (hc (eα x))

/-- The **Hales--Jewett theorem** with Shelah's bound: over a nonempty alphabet `α`, every coloring
of the words indexed by a type of cardinality at least `shelahBound (card α) (card κ)` has a
monochromatic line. -/
theorem exists_mono_of_shelahBound_le [Nonempty α]
    (h : shelahBound (Fintype.card α) (Fintype.card κ) ≤ Fintype.card ι) (C : (ι → α) → κ) :
    ∃ l : Line α ι, l.IsMono C := by
  let e : Fin (shelahBound (Fintype.card α) (Fintype.card κ)) ⊕
      Fin (Fintype.card ι - shelahBound (Fintype.card α) (Fintype.card κ)) ≃ ι :=
    Fintype.equivOfCardEq (by simp [Nat.add_sub_cancel' h])
  let a : α := Classical.arbitrary α
  obtain ⟨l, c, hc⟩ := exists_mono_of_card_eq_shelahBound (by simp)
    fun v : Fin (shelahBound (Fintype.card α) (Fintype.card κ)) → α ↦
      C (Sum.elim v (fun _ ↦ a) ∘ e.symm)
  refine ⟨(l.horizontal fun _ ↦ a).reindex e, c, ?_⟩
  intro x
  rw [reindex_apply, horizontal_apply]
  exact hc x

end Line

end Combinatorics
end

/-! # DensityHalesJewett.Canonization -/

section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/

/-!
# Canonization of the constant letters

A word over the alphabet `Option α` is a word over `α` with variable positions marked by `none`;
its support is the set of variable positions. Substituting such a word into a combinatorial
subspace gives `Subspace.wordMap`, which turns a subspace of dimension `ℓ` into a map from words
of length `ℓ` to words of length the ambient dimension.

The main result `exists_canonical` is support canonization: after passing to a suitable
`ℓ`-dimensional subspace, the colour of a substituted word depends only on its support. It is
proved by induction on `ℓ`, one application of the ordinary Hales--Jewett theorem per variable,
each of them applied to the profile of colours obtained by letting the remaining positions vary.
The dimension it needs is `Canonization.bound`, an explicit expression in Shelah's bound
`Combinatorics.Line.shelahBound` for the Hales--Jewett numbers.
-/


open Finset
open Combinatorics

namespace DensityHalesJewett

/-- Two words over `Option α` have the same support when their variable positions agree. -/
def SameSupport {α ι : Type*} (x y : ι → Option α) : Prop := ∀ i, x i = none ↔ y i = none

namespace Line

variable {α ι : Type*}

/-- The word obtained from a line by substituting a letter, or the variable itself, at its
variable positions. -/
def fillOption (l : Combinatorics.Line α ι) (v : Option α) : ι → Option α :=
  fun i ↦ (l.idxFun i).elim v some

@[simp]
lemma fillOption_some (l : Combinatorics.Line α ι) (a : α) :
    fillOption l (some a) = some ∘ l a := by
  funext i
  cases h : l.idxFun i <;> simp [fillOption, Combinatorics.Line.coe_apply, h]

end Line

namespace Subspace

variable {α η θ ι : Type*}

/-- Substitute a word over `Option α` into a combinatorial subspace, marking variable positions
of the parameter word by `none`. -/
def wordMap (V : Combinatorics.Subspace η α ι) (x : η → Option α) : ι → Option α :=
  fun i ↦ Sum.elim some x (V.idxFun i)

lemma wordMap_compose (V : Combinatorics.Subspace η α ι) (W : Combinatorics.Subspace θ α η)
    (x : θ → Option α) : wordMap (compose V W) x = wordMap V (wordMap W x) := by
  funext i
  cases h : V.idxFun i <;> simp [wordMap, compose, h]

lemma composeLine_idxFun (V : Combinatorics.Subspace η α ι) (l : Combinatorics.Line α η) :
    (composeLine V l).idxFun = wordMap V l.idxFun :=
  rfl

/-- Prepend a new variable direction, realized by a line on a fresh block of coordinates, to the
directions of a subspace. -/
def consLine {ℓ : ℕ} {B B' : Type*} (V : Combinatorics.Subspace (Fin ℓ) α B)
    (l : Combinatorics.Line α B') : Combinatorics.Subspace (Fin (ℓ + 1)) α (B ⊕ B') where
  idxFun := Sum.elim (fun b ↦ (V.idxFun b).map id Fin.succ)
    fun i ↦ (l.idxFun i).elim (Sum.inr 0) Sum.inl
  proper e := by
    induction e using Fin.cases with
    | zero =>
      obtain ⟨i, hi⟩ := l.proper
      exact ⟨Sum.inr i, by simp [hi]⟩
    | succ j =>
      obtain ⟨b, hb⟩ := V.proper j
      exact ⟨Sum.inl b, by simp [hb]⟩

lemma wordMap_consLine {ℓ : ℕ} {B B' : Type*} (V : Combinatorics.Subspace (Fin ℓ) α B)
    (l : Combinatorics.Line α B') (x : Fin (ℓ + 1) → Option α) :
    wordMap (consLine V l) x
      = Sum.elim (wordMap V fun i ↦ x i.succ) (Line.fillOption l (x 0)) := by
  funext i
  cases i with
  | inl b => cases h : V.idxFun b <;> simp [wordMap, consLine, h]
  | inr i => cases h : l.idxFun i <;> simp [wordMap, consLine, Line.fillOption, h]

lemma wordMap_reindex {ι' : Type*} (V : Combinatorics.Subspace η α ι) (e : ι ≃ ι')
    (x : η → Option α) :
    wordMap (V.reindex (Equiv.refl _) (Equiv.refl _) e) x = wordMap V x ∘ e.symm := by
  funext i
  cases h : V.idxFun (e.symm i) <;> simp [wordMap, Combinatorics.Subspace.reindex, h]

/-- Embed the first `N` coordinates of a cube into a larger one, filling the remaining
coordinates with a fixed letter. -/
noncomputable def padInitial (α : Type*) [Nonempty α] {N n : ℕ} (h : N ≤ n) :
    Combinatorics.Subspace (Fin N) α (Fin n) where
  idxFun i := if hi : i.val < N then Sum.inr ⟨i.val, hi⟩ else Sum.inl (Classical.arbitrary α)
  proper e := ⟨Fin.castLE h e, by simp [Fin.castLE, e.isLt]⟩

end Subspace

namespace Canonization

open Subspace

/-- The number of positions used by support canonization of `ℓ` variables over `k` letters with
`c` colours, when `p` positions precede the block and `s` variable slots follow it. Each variable
adds the dimension of one application of the Hales--Jewett theorem, to the colouring by profiles
over the remaining positions. -/
def bound (k c : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | ℓ + 1, p, s =>
    bound k c ℓ p (s + 1) +
      Combinatorics.Line.shelahBound k (c ^ (k + 1) ^ (p + bound k c ℓ p (s + 1) + s))

/-- The inductive form of support canonization: for any block of positions preceding the
variables and any block of variable slots following them, there is a block of positions with
`ℓ` variables on which every colouring becomes a function of the support alone. -/
private lemma exists_canonical_aux (α : Type*) [Fintype α] (κ : Type*) [Fintype κ] (ℓ : ℕ) :
    ∀ (P S : Type) [Fintype P] [Fintype S], ∃ (B : Type) (_ : Fintype B),
      Fintype.card B = bound (Fintype.card α) (Fintype.card κ) ℓ (Fintype.card P)
        (Fintype.card S) ∧
      ∀ C : (P → Option α) → (B → Option α) → (S → Option α) → κ,
        ∃ V : Combinatorics.Subspace (Fin ℓ) α B,
          ∀ (p : P → Option α) (s : S → Option α) (x y : Fin ℓ → Option α),
            SameSupport x y → C p (wordMap V x) s = C p (wordMap V y) s := by
  classical
  induction ℓ with
  | zero =>
    intro P S _ _
    refine ⟨PEmpty, inferInstance, by simp [bound], ?_⟩
    intro C
    refine ⟨⟨PEmpty.elim, fun e ↦ e.elim0⟩, ?_⟩
    intro p s _ _ _
    exact congrArg (fun w ↦ C p w s) (funext fun i ↦ i.elim)
  | succ ℓ ih =>
    intro P S _ _
    obtain ⟨B, _, hcard, hB⟩ := ih P (Unit ⊕ S)
    rw [Fintype.card_sum, Fintype.card_unit, add_comm 1] at hcard
    have hprofiles : Fintype.card ((P → Option α) → (B → Option α) → (S → Option α) → κ) =
        Fintype.card κ ^ (Fintype.card α + 1) ^ (Fintype.card P + Fintype.card B +
          Fintype.card S) := by
      simp only [Fintype.card_fun, Fintype.card_option, ← pow_mul, ← pow_add]
      congr 2
      ring
    refine ⟨B ⊕ Fin (Combinatorics.Line.shelahBound (Fintype.card α)
      (Fintype.card ((P → Option α) → (B → Option α) → (S → Option α) → κ))),
      inferInstance, by rw [Fintype.card_sum, Fintype.card_fin, hprofiles, hcard, bound], ?_⟩
    intro C
    -- A line on the new block along which the colouring of the other positions is constant.
    obtain ⟨l, profile, hl⟩ := Combinatorics.Line.exists_mono_of_card_eq_shelahBound
      (Fintype.card_fin _) fun (u : _ → α) p b s ↦ C p (Sum.elim b (some ∘ u)) s
    have hprofile (a : α) (p : P → Option α) (b : B → Option α) (s : S → Option α) :
        C p (Sum.elim b (some ∘ l a)) s = profile p b s :=
      congrFun (congrFun (congrFun (hl a) p) b) s
    -- Canonize the earlier variables, with the new one among the slots that follow them.
    obtain ⟨V, hV⟩ := hB fun p b q ↦
      C p (Sum.elim b (Line.fillOption l (q (Sum.inl ())))) fun s ↦ q (Sum.inr s)
    refine ⟨consLine V l, ?_⟩
    intro p s x y hxy
    rw [wordMap_consLine, wordMap_consLine]
    refine (hV p (Sum.elim (fun _ ↦ x 0) s) (fun i ↦ x i.succ) (fun i ↦ y i.succ)
      fun i ↦ hxy i.succ).trans ?_
    simp only [Sum.elim_inl, Sum.elim_inr]
    cases hx : x 0 with
    | none => rw [(hxy 0).1 hx]
    | some a =>
      cases hy : y 0 with
      | none => simp [(hxy 0).2 hy] at hx
      | some b => rw [Line.fillOption_some, Line.fillOption_some, hprofile a, hprofile b]

variable {α κ : Type*} [Fintype α] [Fintype κ] {ℓ : ℕ}

/-- **Support canonization**: in a large enough cube every colouring of words over `Option α`
admits an `ℓ`-dimensional subspace on which the colour of a substituted word depends only on its
support. -/
lemma exists_canonical
    (C : (Fin (bound (Fintype.card α) (Fintype.card κ) ℓ 0 0) → Option α) → κ) :
    ∃ V : Combinatorics.Subspace (Fin ℓ) α
        (Fin (bound (Fintype.card α) (Fintype.card κ) ℓ 0 0)),
      ∀ x y : Fin ℓ → Option α, SameSupport x y → C (wordMap V x) = C (wordMap V y) := by
  obtain ⟨B, _, hcard, hB⟩ := exists_canonical_aux α κ ℓ PEmpty PEmpty
  rw [Fintype.card_pempty] at hcard
  let e := Fintype.equivFinOfCardEq hcard
  obtain ⟨V, hV⟩ := hB fun _ w _ ↦ C (w ∘ e.symm)
  refine ⟨V.reindex (Equiv.refl _) (Equiv.refl _) e, ?_⟩
  intro x y hxy
  rw [wordMap_reindex, wordMap_reindex]
  exact hV PEmpty.elim PEmpty.elim x y hxy

/-- Support canonization holds in every ambient dimension beyond the one it produces. -/
lemma exists_canonical_of_le [Nonempty α] {n : ℕ}
    (hn : bound (Fintype.card α) (Fintype.card κ) ℓ 0 0 ≤ n) (C : (Fin n → Option α) → κ) :
    ∃ V : Combinatorics.Subspace (Fin ℓ) α (Fin n),
      ∀ x y : Fin ℓ → Option α, SameSupport x y → C (wordMap V x) = C (wordMap V y) := by
  obtain ⟨V, hV⟩ := exists_canonical fun w ↦ C (wordMap (padInitial α hn) w)
  refine ⟨compose (padInitial α hn) V, ?_⟩
  intro x y hxy
  rw [wordMap_compose, wordMap_compose]
  exact hV x y hxy

end Canonization
end DensityHalesJewett
end

/-! # DensityHalesJewett.HalesJewett -/

section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/

/-!
# The multidimensional Hales--Jewett theorem with Shelah's bound

`Combinatorics.Line.exists_mono_of_card_eq_shelahBound`, from the `ShelahHalesJewett` project, is
the Hales--Jewett theorem in a dimension of cardinality `Combinatorics.Line.shelahBound`. Here it
is applied to the alphabet `η → α` to find a monochromatic subspace of dimension `η` over `α`.
-/


namespace Combinatorics.Subspace

/-- The multidimensional Hales--Jewett theorem with an explicit dimension: a subspace of dimension
`η` over `α` is a line over the alphabet `η → α`. -/
theorem exists_mono_of_card_eq {α κ η ι : Type*} [Fintype α] [Fintype κ] [Fintype η] [Fintype ι]
    (h : Fintype.card ι =
      Line.shelahBound (Fintype.card α ^ Fintype.card η) (Fintype.card κ) * Fintype.card η)
    (C : (ι → α) → κ) : ∃ V : Subspace η α ι, V.IsMono C := by
  classical
  set N := Line.shelahBound (Fintype.card α ^ Fintype.card η) (Fintype.card κ) with hN
  let e : Fin N × η ≃ ι := Fintype.equivOfCardEq (by simp [h])
  obtain ⟨l, hl⟩ := Line.exists_mono_of_card_eq_shelahBound (α := η → α) (ι := Fin N)
    (by simp [hN]) fun x ↦ C fun i ↦ x (e.symm i).1 (e.symm i).2
  refine ⟨l.toSubspace.reindex (Equiv.refl _) (Equiv.refl _) e, ?_⟩
  rw [reindex_isMono, Line.toSubspace_isMono]
  exact hl

end Combinatorics.Subspace
end

/-! # DensityHalesJewett.FiniteUnions -/

section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/

/-!
# Finite unions of disjoint sets from the multidimensional Hales--Jewett theorem

For a colouring of the subsets of a large finite index set we produce pairwise disjoint nonempty
blocks all of whose nonempty unions receive the same colour. The multidimensional Hales--Jewett
theorem over the alphabet `Bool` gives a translated combinatorial cube of sets, iterating it
canonizes the colour of a union in terms of its least block, and the pigeonhole principle
extracts a monochromatic family.

Every step is carried out in an explicit dimension, written in terms of Shelah's bound
`Combinatorics.Line.shelahBound` for the Hales--Jewett numbers.
-/


open Finset Function
open Combinatorics

namespace DensityHalesJewett
namespace FiniteUnions

variable {κ : Type*} [Fintype κ]

/-- The multidimensional Hales--Jewett theorem over the alphabet `Bool`, read as a statement about
sets of coordinates: a base set `S` and pairwise disjoint nonempty blocks `X` such that every
union of `S` with a subfamily of the `X` has the same colour. -/
private lemma exists_mono_blocks {ι η : Type*} [Fintype ι] [DecidableEq ι] [Fintype η]
    (h : Fintype.card ι = Line.shelahBound (2 ^ Fintype.card η) (Fintype.card κ) * Fintype.card η)
    (C : Finset ι → κ) :
    ∃ (S : Finset ι) (X : η → Finset ι), (∀ j, (X j).Nonempty) ∧ (∀ j, Disjoint S (X j)) ∧
      Pairwise (Disjoint on X) ∧ ∃ c, ∀ J : Finset η, C (S ∪ J.biUnion X) = c := by
  classical
  obtain ⟨W, c, hc⟩ :=
    Subspace.exists_mono_of_card_eq (α := Bool) (by simpa using h) fun x ↦ C {i | x i}
  refine ⟨univ.filter fun i ↦ W.idxFun i = .inl true,
    fun j ↦ univ.filter fun i ↦ W.idxFun i = .inr j, ?_, ?_, ?_, c, ?_⟩
  · intro j
    obtain ⟨i, hi⟩ := W.proper j
    exact ⟨i, by simp [hi]⟩
  · intro j
    simp only [disjoint_left, mem_filter, mem_univ, true_and]
    grind
  · intro j j' hjj'
    simp only [onFun, disjoint_left, mem_filter, mem_univ, true_and]
    grind
  · intro J
    rw [← hc fun j ↦ decide (j ∈ J)]
    congr 1
    ext i
    simp only [mem_union, mem_biUnion, mem_filter, mem_univ, true_and]
    rw [Subspace.coe_apply]
    cases h : W.idxFun i with
    | inl b => cases b <;> simp
    | inr j => simp

/-- A dimension in which every colouring with `c` colours has a translated combinatorial cube of
`n` wildcard blocks. -/
def translatedCubeBound (c n : ℕ) : ℕ :=
  Line.shelahBound (2 ^ (n + 1)) c * (n + 1)

/-- A translated combinatorial cube of sets: a base block `E` and wildcard blocks `G` such that
every union of `E` with a subfamily of the `G` has the same colour. -/
lemma exists_translatedCube {n : ℕ}
    (C : Finset (Fin (translatedCubeBound (Fintype.card κ) n)) → κ) :
    ∃ (E : Finset (Fin (translatedCubeBound (Fintype.card κ) n)))
      (G : Fin n → Finset (Fin (translatedCubeBound (Fintype.card κ) n))),
      E.Nonempty ∧ (∀ i, (G i).Nonempty) ∧ (∀ i, Disjoint E (G i)) ∧ Pairwise (Disjoint on G) ∧
        ∃ c, ∀ I : Finset (Fin n), C (E ∪ I.biUnion G) = c := by
  classical
  obtain ⟨S, X, hX, hSX, hXX, c, hc⟩ :=
    exists_mono_blocks (η := Fin (n + 1))
      (by rw [Fintype.card_fin, Fintype.card_fin, translatedCubeBound]) C
  refine ⟨S ∪ X 0, fun i ↦ X i.succ, (hX 0).mono subset_union_right, fun i ↦ hX _,
    fun i ↦ disjoint_union_left.2 ⟨hSX _, hXX (Fin.succ_ne_zero i).symm⟩,
    fun i j hij ↦ hXX fun h ↦ hij (Fin.succ_injective _ h), c, ?_⟩
  intro I
  convert hc (insert 0 (I.image Fin.succ)) using 2
  simp [union_assoc, image_biUnion]

/-- A dimension in which the colour of a union of `t` blocks is canonized by its least block:
the translated cube iterated `t` times. -/
def minCanonicalBound (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => translatedCubeBound c (minCanonicalBound c t)

/-- A block disjoint from pairwise disjoint blocks can be prepended to them. -/
private lemma pairwise_disjoint_cons {ι : Type*} {t : ℕ} {E₀ : Finset ι} {F : Fin t → Finset ι}
    (h₀ : ∀ j, Disjoint E₀ (F j)) (hF : Pairwise (Disjoint on F)) :
    Pairwise (Disjoint on (Fin.cons E₀ F : Fin (t + 1) → Finset ι)) := by
  intro i j hij
  induction i using Fin.cases <;> induction j using Fin.cases
  · exact absurd rfl hij
  · simpa [onFun] using h₀ _
  · simpa [onFun] using (h₀ _).symm
  · simpa [onFun] using hF fun h ↦ hij (congrArg Fin.succ h)

/-- Unions of pairwise disjoint blocks over pairwise disjoint index sets are pairwise disjoint. -/
private lemma pairwise_disjoint_biUnion {ι : Type*} [DecidableEq ι] {t n : ℕ}
    {I : Fin t → Finset (Fin n)} {G : Fin n → Finset ι} (hI : Pairwise (Disjoint on I))
    (hG : Pairwise (Disjoint on G)) : Pairwise (Disjoint on fun j ↦ (I j).biUnion G) := by
  intro i j hij
  simp only [onFun, disjoint_biUnion_left, disjoint_biUnion_right]
  intro b hb a ha
  exact hG fun h ↦ disjoint_left.1 (hI hij) ha (by rwa [h])

/-- A set of indices in `Fin (t + 1)` is the image of a set of indices in `Fin t`, with or without
`0`. -/
private lemma eq_image_succ_or_insert_zero {t : ℕ} (J : Finset (Fin (t + 1))) :
    ∃ K : Finset (Fin t), J = K.image Fin.succ ∨ J = insert 0 (K.image Fin.succ) := by
  refine ⟨univ.filter fun j ↦ j.succ ∈ J, ?_⟩
  by_cases h0 : 0 ∈ J
  · right
    ext i
    induction i using Fin.cases <;> simp [h0, Fin.succ_ne_zero]
  · left
    ext i
    induction i using Fin.cases <;> simp [h0, Fin.succ_ne_zero]

private lemma min'_image_succ {t : ℕ} {K : Finset (Fin t)} (hK : K.Nonempty) :
    (K.image Fin.succ).min' (hK.image _) = (K.min' hK).succ :=
  min'_image (fun _ _ h ↦ Fin.succ_le_succ_iff.2 h) K _

private lemma min'_insert_zero {t : ℕ} (s : Finset (Fin (t + 1))) :
    (insert 0 s).min' (insert_nonempty 0 s) = 0 :=
  le_antisymm (min'_le _ _ (mem_insert_self 0 s)) (Fin.zero_le _)

/-- Iterating the translated cube canonizes the colour of a union of blocks in terms of the least
block that it contains. -/
lemma exists_minCanonical {t : ℕ} :
    ∀ C : Finset (Fin (minCanonicalBound (Fintype.card κ) t)) → κ,
      ∃ E : Fin t → Finset (Fin (minCanonicalBound (Fintype.card κ) t)),
        (∀ i, (E i).Nonempty) ∧ Pairwise (Disjoint on E) ∧
          ∃ f : Fin t → κ, ∀ (J : Finset (Fin t)) (hJ : J.Nonempty),
            C (J.biUnion E) = f (J.min' hJ) := by
  classical
  induction t with
  | zero =>
    intro C
    refine ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, Fin.elim0, ?_⟩
    intro J hJ
    simp [eq_empty_of_isEmpty J] at hJ
  | succ t ih =>
    rw [minCanonicalBound]
    intro C
    obtain ⟨E₀, G, hE₀, hG, hE₀G, hGG, c, hc⟩ := exists_translatedCube C
    obtain ⟨I, hI, hII, f, hf⟩ := ih fun K ↦ C (K.biUnion G)
    refine ⟨Fin.cons E₀ fun j ↦ (I j).biUnion G, ?_,
      pairwise_disjoint_cons ?_ (pairwise_disjoint_biUnion hII hGG), Fin.cons c f, ?_⟩
    · intro i
      induction i using Fin.cases with
      | zero => simpa using hE₀
      | succ j => simpa using (hI j).biUnion fun g _ ↦ hG g
    · intro j
      exact (disjoint_biUnion_right _ _ _).2 fun g _ ↦ hE₀G g
    · intro J hJ
      obtain ⟨K, rfl | rfl⟩ := eq_image_succ_or_insert_zero J
      · obtain hK := image_nonempty.1 hJ
        rw [min'_image_succ hK, Fin.cons_succ, image_biUnion]
        simpa [biUnion_biUnion] using hf K hK
      · rw [min'_insert_zero, Fin.cons_zero, biUnion_insert, image_biUnion]
        simpa [biUnion_biUnion] using hc (K.biUnion I)

/-- A dimension for the finite disjoint unions theorem with `c` colours and `m` blocks: by the
pigeonhole principle, `m * c + 1` canonized blocks contain `m + 1` whose colours agree. -/
def monochromaticUnionsBound (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => minCanonicalBound c (m * c + 1)

/-- The finite disjoint unions theorem: for every colouring of the subsets of a large enough
finite index set there are `m` pairwise disjoint nonempty blocks all of whose nonempty unions
receive the same colour. -/
lemma exists_monochromaticUnions {m : ℕ} :
    ∀ C : Finset (Fin (monochromaticUnionsBound (Fintype.card κ) m)) → κ,
      ∃ E : Fin m → Finset (Fin (monochromaticUnionsBound (Fintype.card κ) m)),
        (∀ i, (E i).Nonempty) ∧ Pairwise (Disjoint on E) ∧
          ∃ c, ∀ J : Finset (Fin m), J.Nonempty → C (J.biUnion E) = c := by
  classical
  obtain _ | m := m
  · intro C
    refine ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, C ∅, ?_⟩
    intro J hJ
    simp [eq_empty_of_isEmpty J] at hJ
  rw [monochromaticUnionsBound]
  intro C
  obtain ⟨E, hE, hEE, f, hf⟩ := exists_minCanonical C
  obtain ⟨c, -, hc⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := univ)
    (t := (univ : Finset κ)) (f := f) (n := m) (fun _ _ ↦ mem_univ _) (by simp [mul_comm])
  obtain ⟨T, hT, hTcard⟩ := exists_subset_card_eq (s := {i | f i = c}) (n := m + 1) hc
  refine ⟨fun j ↦ E (T.orderEmbOfFin hTcard j), fun j ↦ hE _,
    fun i j hij ↦ hEE fun h ↦ hij ((T.orderEmbOfFin hTcard).injective h), c, ?_⟩
  intro J hJ
  rw [← image_biUnion, hf _ (hJ.image _)]
  obtain ⟨j, -, hj⟩ := mem_image.1 (min'_mem _ (hJ.image (T.orderEmbOfFin hTcard)))
  rw [← hj]
  simpa using hT (T.orderEmbOfFin_mem hTcard j)

end FiniteUnions
end DensityHalesJewett
end

/-! # DensityHalesJewett.GrahamRothschild -/

section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/

/-!
# The Graham--Rothschild theorem for combinatorial lines

The finite-unions focusing argument, block canonization, and the line-colouring form of the
Graham--Rothschild theorem needed by the density proof.

The support canonization lemma `Canonization.exists_canonical_of_le` reduces the colour of a line of
a large subspace to the support of its parameter word, and `FiniteUnions.exists_monochromaticUnions`
produces pairwise disjoint blocks of parameters all of whose nonempty unions are equally coloured.
Reading those blocks as the variable directions of a subspace proves the theorem, in the dimension
`GrahamRothschild.bound`, an explicit expression in the bound for the Hales--Jewett numbers.

Mathlib's `Combinatorics.Subspace` indexes variable directions by an arbitrary function on
coordinates rather than by consecutive blocks of coordinates. Pairwise disjoint blocks therefore
already describe a subspace, and the finite Ramsey theorem that would arrange them in increasing
order is not needed.
-/


open Finset Function
open Combinatorics

namespace DensityHalesJewett

namespace GrahamRothschild

open Subspace

/-- A coordinate lies in at most one of pairwise disjoint blocks. -/
private lemma choose_eq {ι : Type*} {m : ℕ} {E : Fin m → Finset ι}
    (hEE : Pairwise (Disjoint on E)) {i : ι} {j : Fin m} (hij : i ∈ E j) (h : ∃ j, i ∈ E j) :
    h.choose = j :=
  by_contra fun hne ↦ disjoint_left.1 (hEE hne) h.choose_spec hij

variable {α ι κ : Type*} [DecidableEq ι] {m n : ℕ}

/-- The subspace whose variable directions are pairwise disjoint nonempty blocks of coordinates,
with a fixed letter on all remaining coordinates. -/
noncomputable def ofBlocks (a₀ : α) (E : Fin m → Finset ι) (hE : ∀ j, (E j).Nonempty)
    (hEE : Pairwise (Disjoint on E)) : Combinatorics.Subspace (Fin m) α ι where
  idxFun i := if h : ∃ j, i ∈ E j then Sum.inr h.choose else Sum.inl a₀
  proper e := by
    obtain ⟨i, hi⟩ := hE e
    exact ⟨i, by rw [dite_eq_left ⟨e, hi⟩, choose_eq hEE hi]⟩

variable {a₀ : α} {E : Fin m → Finset ι} {hE : ∀ j, (E j).Nonempty}
  {hEE : Pairwise (Disjoint on E)}

lemma ofBlocks_idxFun_of_mem {i : ι} {j : Fin m} (hij : i ∈ E j) :
    (ofBlocks a₀ E hE hEE).idxFun i = Sum.inr j := by
  simp only [ofBlocks]
  rw [dite_eq_left ⟨j, hij⟩, choose_eq hEE hij]

lemma ofBlocks_idxFun_of_notMem {i : ι} (hi : ∀ j, i ∉ E j) :
    (ofBlocks a₀ E hE hEE).idxFun i = Sum.inl a₀ :=
  dite_eq_right (by simpa using hi)

/-- The support of a word substituted into `ofBlocks` is the union of the blocks indexed by the
support of that word. -/
lemma sameSupport_wordMap_ofBlocks {x : Fin m → Option α} {J : Finset (Fin m)}
    (hJ : ∀ j, j ∈ J ↔ x j = none) :
    SameSupport (wordMap (ofBlocks a₀ E hE hEE) x)
      fun i ↦ if i ∈ J.biUnion E then none else some a₀ := by
  intro i
  have hite : (if i ∈ J.biUnion E then none else some a₀ : Option α) = none ↔
      i ∈ J.biUnion E := by
    split <;> simp [*]
  rw [wordMap, hite, mem_biUnion]
  by_cases h : ∃ j, i ∈ E j
  · obtain ⟨j, hj⟩ := h
    rw [ofBlocks_idxFun_of_mem hj, Sum.elim_inr, ← hJ j]
    refine ⟨fun hjJ ↦ ⟨j, hjJ, hj⟩, ?_⟩
    rintro ⟨j', hj'J, hij'⟩
    by_contra hjJ
    exact disjoint_left.1 (hEE fun h : j = j' ↦ hjJ (h ▸ hj'J)) hj hij'
  · rw [not_exists] at h
    rw [ofBlocks_idxFun_of_notMem h]
    simp [h]

/-- Extend a colouring of the lines of a cube to a colouring of all words over `Option α`. -/
private noncomputable def extend [Nonempty κ] (C : Combinatorics.Line α (Fin n) → κ)
    (w : Fin n → Option α) : κ :=
  if h : ∃ i, w i = none then C ⟨w, h⟩ else Classical.arbitrary κ

private lemma extend_idxFun [Nonempty κ] (C : Combinatorics.Line α (Fin n) → κ)
    (l : Combinatorics.Line α (Fin n)) : extend C l.idxFun = C l :=
  dite_eq_left l.proper

/-- A sufficient dimension for Graham--Rothschild for lines with `k` letters, `r` colours and
subspace dimension `m`, as an explicit expression in Shelah's bound
`Combinatorics.Line.shelahBound` for the Hales--Jewett numbers. -/
def bound (k r m : ℕ) : ℕ :=
  Canonization.bound k r (FiniteUnions.monochromaticUnionsBound r m) 0 0

/-- **Graham--Rothschild for lines**: beyond a dimension depending only on the alphabet, the
number of colours and `m`, every colouring of the lines of a cube is constant on the lines of some
`m`-dimensional combinatorial subspace. -/
theorem exists_mapLine_eq {α κ : Type*} [Fintype α] [Nonempty α] [Fintype κ] [Nonempty κ]
    {m n : ℕ} (hn : bound (Fintype.card α) (Fintype.card κ) m ≤ n)
    (C : Combinatorics.Line α (Fin n) → κ) :
    ∃ V : Combinatorics.Subspace (Fin m) α (Fin n),
      ∃ c, ∀ l : Combinatorics.Line α (Fin m), C (mapLine V l) = c := by
  classical
  obtain ⟨V, hV⟩ := Canonization.exists_canonical_of_le hn (extend C)
  obtain ⟨E, hE, hEE, c, hc⟩ := FiniteUnions.exists_monochromaticUnions fun I ↦
    extend C (wordMap V fun i ↦ if i ∈ I then none else some (Classical.arbitrary α))
  refine ⟨compose V (ofBlocks (Classical.arbitrary α) E hE hEE), c, ?_⟩
  intro l
  rw [mapLine_eq_composeLine, ← extend_idxFun C, composeLine_idxFun, wordMap_compose,
    hV _ _ (sameSupport_wordMap_ofBlocks (J := {j | l.idxFun j = none}) fun j ↦ by simp)]
  obtain ⟨j, hj⟩ := l.proper
  exact hc _ ⟨j, by simpa using hj⟩

/-- The two-colour form of Graham--Rothschild used by the density argument: some `m`-dimensional
subspace has all of its lines in a given set of lines, or none of them. -/
lemma exists_mapLine_mem_or_notMem {α : Type*} [Fintype α] [Nonempty α] {m n : ℕ}
    (hn : bound (Fintype.card α) 2 m ≤ n) (L : Finset (Combinatorics.Line α (Fin n))) :
    ∃ V : Combinatorics.Subspace (Fin m) α (Fin n),
      (∀ l : Combinatorics.Line α (Fin m), mapLine V l ∈ L) ∨
        (∀ l : Combinatorics.Line α (Fin m), mapLine V l ∉ L) := by
  classical
  obtain ⟨V, c, hc⟩ := exists_mapLine_eq (κ := Bool) hn fun l ↦ decide (l ∈ L)
  use V
  cases c
  · exact .inr fun l ↦ by simpa using hc l
  · exact .inl fun l ↦ by simpa using hc l

end GrahamRothschild
end DensityHalesJewett
end

/-! # DensityHalesJewett.DensityIncrement.CorrelatedFibers -/

section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/

/-!
# Correlated fibers and many parameter lines

Uniformization and line canonization produce a subspace whose parameter-cube lines all have dense
common fibers; averaging over fixed suffixes then yields either an immediate density increment or a
suffix with many complete restricted-alphabet lines.
-/


open Finset
open Combinatorics
open scoped BigOperators

namespace DensityHalesJewett

/-- A finite word family contains no complete combinatorial line. -/
def IsLineFree {α ι : Type*} (A : Finset (ι → α)) : Prop :=
  ∀ l : Combinatorics.Line α ι, ∃ a, l a ∉ A

/-- Pull a word family back to the parameter cube of a subspace. -/
def pullback {η α ι : Type*} [Fintype (η → α)] [DecidableEq (ι → α)]
    (V : Combinatorics.Subspace η α ι)
    (A : Finset (ι → α)) : Finset (η → α) :=
  univ.filter fun x ↦ V x ∈ A

variable {N : ℕ}

/-- Graham--Rothschild applied to a subspace with uniformly dense fibers: a subspace of it on which
either every restricted-alphabet line has common-suffix density at least `θ`, or every one has
common-suffix density below `θ`. -/
lemma exists_uniform_fibers_and_homogeneous_lines {k M L : ℕ} {δ : ℝ} {ι κ : Type*}
    [Fintype (κ → Fin (k + 1))] [DecidableEq (ι ⊕ κ → Fin (k + 1))]
    (hGR : GrahamRothschild.bound (k + 1) 2 M ≤ L) {A : Finset (ι ⊕ κ → Fin (k + 1))}
    {U : Combinatorics.Subspace (Fin L) (Fin (k + 1)) ι}
    (hU : ∀ x, δ - Parameters.η k N δ ^ 2 / 2 ≤ ((fiber A (U x)).dens : ℝ)) :
    ∃ W : Combinatorics.Subspace (Fin M) (Fin (k + 1)) ι,
      (∀ x, δ - Parameters.η k N δ ^ 2 / 2 ≤ ((fiber A (W x)).dens : ℝ)) ∧
      ((∀ l : Combinatorics.Line (Fin k) (Fin M),
          Parameters.θ k N δ ≤
            ((univ.filter fun y ↦
              ∀ a, Sum.elim (W (Fin.castSucc ∘ l a)) y ∈ A).dens : ℝ)) ∨
        (∀ l : Combinatorics.Line (Fin k) (Fin M),
          ((univ.filter fun y ↦
            ∀ a, Sum.elim (W (Fin.castSucc ∘ l a)) y ∈ A).dens : ℝ) <
              Parameters.θ k N δ)) := by
  classical
  let := Subspace.lineFintype (k + 1) L
  obtain ⟨R, hR⟩ := GrahamRothschild.exists_mapLine_mem_or_notMem (by simpa using hGR)
    (univ.filter fun l : Combinatorics.Line (Fin (k + 1)) (Fin L) ↦ Parameters.θ k N δ ≤
      ((univ.filter fun y ↦ ∀ a : Fin k, Sum.elim (U (l a.castSucc)) y ∈ A).dens : ℝ))
  refine ⟨Subspace.compose U R, ?_, ?_⟩
  · intro x
    simpa using hU (R x)
  · refine hR.imp ?_ ?_
    · intro h l
      simpa [Combinatorics.Line.map_apply] using h (l.map Fin.castSucc)
    · intro h l
      simpa [Combinatorics.Line.map_apply] using h (l.map Fin.castSucc)

/-- Restricting the parameter directions of a good correlated-fibers subspace preserves its
uniform fiber and common-line-fiber estimates. -/
lemma restrict_correlated_fibers_subspace {k m M : ℕ} (hm : 1 ≤ m) (hmM : m ≤ M)
    {δ : ℝ} {ι κ : Type*} [Fintype (κ → Fin (k + 1))]
    [DecidableEq (ι ⊕ κ → Fin (k + 1))]
    {A : Finset (ι ⊕ κ → Fin (k + 1))}
    {W : Combinatorics.Subspace (Fin M) (Fin (k + 1)) ι}
    (hfibers : ∀ x,
      δ - Parameters.η k N δ ^ 2 / 2 ≤ ((fiber A (W x)).dens : ℝ))
    (hlines : ∀ l : Combinatorics.Line (Fin k) (Fin M),
      Parameters.θ k N δ ≤
        ((univ.filter fun y ↦
          ∀ a, Sum.elim (W (Fin.castSucc ∘ l a)) y ∈ A).dens : ℝ)) :
    ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) ι,
      (∀ x, δ - Parameters.η k N δ ^ 2 / 2 ≤ ((fiber A (V x)).dens : ℝ)) ∧
      ∀ l : Combinatorics.Line (Fin k) (Fin m),
        Parameters.θ k N δ ≤
          ((univ.filter fun y ↦
            ∀ a, Sum.elim (V (Fin.castSucc ∘ l a)) y ∈ A).dens : ℝ) := by
  let R := Subspace.repeatInitial (Fin (k + 1)) hm hmM
  let V := Subspace.compose W R
  refine ⟨V, ?_, ?_⟩
  · intro x
    simpa [V, Subspace.compose_apply] using hfibers (R x)
  · intro l
    let Rk := Subspace.repeatInitial (Fin k) hm hmM
    simpa [V, R, Rk, Subspace.compose_apply, Subspace.composeLine_apply,
      Subspace.repeatInitial_map] using
        hlines (Subspace.composeLine Rk l)

/-- Uniformly dense fibers force a positive-density set of suffixes whose restricted parameter
slice has density at least `δ / 4`. -/
lemma dense_suffixes_of_uniform_fibers {k M : ℕ} (hk : 2 ≤ k)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    {ι κ : Type*} [Fintype (κ → Fin (k + 1))]
    [DecidableEq (ι ⊕ κ → Fin (k + 1))]
    {A : Finset (ι ⊕ κ → Fin (k + 1))}
    {W : Combinatorics.Subspace (Fin M) (Fin (k + 1)) ι}
    (hfibers : ∀ x,
      δ - Parameters.η k N δ ^ 2 / 2 ≤ ((fiber A (W x)).dens : ℝ)) :
    δ / 4 ≤
      ((univ.filter fun y : κ → Fin (k + 1) ↦
        δ / 4 ≤
          ((univ.filter fun x : Fin M → Fin k ↦
            Sum.elim (W (Fin.castSucc ∘ x)) y ∈ A).dens : ℝ)).dens : ℝ) := by
  let : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hη₀ := Parameters.η_pos k N hδ₀
  have hηδ := Parameters.η_le_δ_div_six k N δ
  refine le_trans ?_ (density_ge_threshold (fun y ↦ by exact_mod_cast dens_le_one)
    (by nlinarith : δ / 4 < δ - Parameters.η k N δ ^ 2 / 2)
    ((le_expect univ_nonempty fun x _ ↦ hfibers (Fin.castSucc ∘ x)).trans_eq
      (Subspace.average_restrictedParameterSlice A W).symm))
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- Density Hales--Jewett in every dense suffix slice, followed by pigeonhole on lines, produces
one parameter line shared by a set of suffixes of density at least `θ`. -/
lemma exists_popular_line_of_dense_suffixes {k M : ℕ} (hk : 2 ≤ k)
    {δ : ℝ} (hN : IsDHJDimension k (δ / 4) (N + 1)) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hM : N + 1 ≤ M)
    {ι κ : Type*} [Fintype (κ → Fin (k + 1))]
    [DecidableEq (ι ⊕ κ → Fin (k + 1))]
    {A : Finset (ι ⊕ κ → Fin (k + 1))}
    {W : Combinatorics.Subspace (Fin M) (Fin (k + 1)) ι}
    (hfibers : ∀ x,
      δ - Parameters.η k N δ ^ 2 / 2 ≤ ((fiber A (W x)).dens : ℝ)) :
    ∃ l : Combinatorics.Line (Fin k) (Fin M),
      Parameters.θ k N δ ≤
        ((univ.filter fun y ↦
          ∀ a, Sum.elim (W (Fin.castSucc ∘ l a)) y ∈ A).dens : ℝ) := by
  let R := Subspace.repeatInitial (Fin (k + 1)) (Nat.le_add_left 1 N) hM
  let Rk := Subspace.repeatInitial (Fin k) (Nat.le_add_left 1 N) hM
  obtain ⟨l, hl⟩ := Subspace.exists_line_forall_mem_slices (by omega) hN
    (fun y ↦ univ.filter fun x ↦ Sum.elim (Subspace.compose W R (Fin.castSucc ∘ x)) y ∈ A)
    (by positivity) (dense_suffixes_of_uniform_fibers hk hδ₀ hδ₁ (W := Subspace.compose W R)
      fun x ↦ by simpa using hfibers (R x))
    fun y hy ↦ (mem_filter.1 hy).2
  refine ⟨Subspace.composeLine Rk l, hl.trans (mod_cast dens_le_dens ?_)⟩
  intro y
  simp [Subspace.compose_apply, Subspace.composeLine_apply, Subspace.repeatInitial_map, R, Rk]

/-- Every parameter-cube line in a suitable subspace has a dense common fiber.

Graham--Rothschild makes the lines of a subspace of dimension `M` all dense or all sparse, and
`exists_popular_line_of_dense_suffixes` rules out the second case. The subspace is then restricted
to `m` parameters. -/
lemma exists_subspace_correlated_fibers {k M L : ℕ} (hk : 2 ≤ k)
    {m : ℕ} (hm : 1 ≤ m)
    {δ : ℝ} (hN : IsDHJDimension k (δ / 4) (N + 1)) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    {ι κ : Type*} [Fintype (κ → Fin (k + 1))] [DecidableEq (ι ⊕ κ → Fin (k + 1))]
    (hmM : m ≤ M) (hNM : N + 1 ≤ M)
    (hGR : GrahamRothschild.bound (k + 1) 2 M ≤ L)
    {A : Finset (ι ⊕ κ → Fin (k + 1))} {U : Combinatorics.Subspace (Fin L) (Fin (k + 1)) ι}
    (hU : ∀ x, δ - Parameters.η k N δ ^ 2 / 2 ≤ ((fiber A (U x)).dens : ℝ)) :
    ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) ι,
      (∀ x, δ - Parameters.η k N δ ^ 2 / 2 ≤ ((fiber A (V x)).dens : ℝ)) ∧
      ∀ l : Combinatorics.Line (Fin k) (Fin m),
        Parameters.θ k N δ ≤
          ((univ.filter fun y ↦ ∀ a, Sum.elim (V (Fin.castSucc ∘ l a)) y ∈ A).dens : ℝ) := by
  obtain ⟨W, hW, hgood | hsparse⟩ := exists_uniform_fibers_and_homogeneous_lines hGR hU
  · exact restrict_correlated_fibers_subspace hm hmM hW hgood
  · obtain ⟨l, hl⟩ := exists_popular_line_of_dense_suffixes hk hN hδ₀ hδ₁ hNM hW
    exact absurd hl (hsparse l).not_ge

/-- The pullback of a word family to a subspace after fixing the suffix coordinates. -/
def suffixPullback {α η ι κ : Type*} [Fintype (η → α)]
    [DecidableEq (ι ⊕ κ → α)] (V : Combinatorics.Subspace η α ι)
    (A : Finset (ι ⊕ κ → α)) (y : κ → α) : Finset (η → α) :=
  univ.filter fun x ↦ Sum.elim (V x) y ∈ A

/-- The parameter lines whose first-`k` points belong to a word family at a fixed suffix. -/
def suffixLines {k m : ℕ} {ι κ : Type*}
    [Fintype (Combinatorics.Line (Fin k) (Fin m))]
    [DecidableEq (ι ⊕ κ → Fin (k + 1))]
    (V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) ι)
    (A : Finset (ι ⊕ κ → Fin (k + 1))) (y : κ → Fin (k + 1)) :
    Finset (Combinatorics.Line (Fin k) (Fin m)) :=
  univ.filter fun l ↦ ∀ a, Sum.elim (V (Fin.castSucc ∘ l a)) y ∈ A

/-- Pointwise fiber lower bounds imply the corresponding average lower bound for fixed-suffix
pullbacks, by double counting. -/
lemma average_suffixPullback_lower {α η ι κ : Type*} [Nonempty α] [Fintype (η → α)]
    [Fintype (κ → α)] [DecidableEq (ι ⊕ κ → α)]
    {V : Combinatorics.Subspace η α ι} {A : Finset (ι ⊕ κ → α)} {r : ℝ}
    (hV : ∀ x, r ≤ ((fiber A (V x)).dens : ℝ)) :
    r ≤ 𝔼 y : κ → α, ((suffixPullback V A y).dens : ℝ) :=
  (le_expect univ_nonempty fun x _ ↦ hV x).trans_eq
    (Subspace.expect_dens_filter_comm fun x y ↦ Sum.elim (V x) y ∈ A)

/-- If a function has average at least `δ - η²/2` but never reaches `δ + η²/2`, then it is at
least `δ - 2η` on all but an `η`-fraction of its domain. -/
lemma density_near_average {X : Type*} [Fintype X] [Nonempty X]
    {f : X → ℝ} {δ η : ℝ} (hη₀ : 0 < η)
    (havg : δ - η ^ 2 / 2 ≤ 𝔼 x : X, f x)
    (hupper : ∀ x, f x < δ + η ^ 2 / 2) :
    1 - η ≤ ((univ.filter fun x ↦ δ - 2 * η ≤ f x).dens : ℝ) := by
  set H := univ.filter fun x ↦ δ - 2 * η ≤ f x
  have hf (x : X) : f x ≤ (δ - 2 * η) + (η ^ 2 / 2 + 2 * η) * Set.indicator H 1 x := by
    by_cases hx : x ∈ H
    · rw [Set.indicator_of_mem (by simpa using hx), Pi.one_apply, mul_one]
      linarith [hupper x]
    · rw [Set.indicator_of_notMem (by simpa using hx), mul_zero, add_zero]
      exact (not_le.1 (by simpa [H] using hx)).le
  have hexpect : 𝔼 x : X, f x ≤ (δ - 2 * η) + (η ^ 2 / 2 + 2 * η) * (H.dens : ℝ) := by
    refine (expect_le_expect fun x _ ↦ hf x).trans_eq ?_
    rw [expect_add_distrib, expect_const univ_nonempty, ← mul_expect, expect_indicator_one]
  by_contra! hH
  nlinarith [mul_le_mul_of_nonneg_left hH.le (by positivity : (0 : ℝ) ≤ η ^ 2 / 2 + 2 * η)]

/-- Dense common suffix fibers for every line give the same lower bound for the average
fixed-suffix line density, by double counting. -/
lemma average_suffixLines_lower {k m : ℕ} {ι κ : Type*}
    [Fintype (κ → Fin (k + 1))]
    [Fintype (Combinatorics.Line (Fin k) (Fin m))]
    [Nonempty (Combinatorics.Line (Fin k) (Fin m))]
    [DecidableEq (ι ⊕ κ → Fin (k + 1))]
    {V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) ι}
    {A : Finset (ι ⊕ κ → Fin (k + 1))} {θ : ℝ}
    (hV : ∀ l : Combinatorics.Line (Fin k) (Fin m),
      θ ≤ ((univ.filter fun y ↦
        ∀ a, Sum.elim (V (Fin.castSucc ∘ l a)) y ∈ A).dens : ℝ)) :
    θ ≤ 𝔼 y : κ → Fin (k + 1), ((suffixLines V A y).dens : ℝ) := by
  refine (le_expect univ_nonempty fun l _ ↦ hV l).trans_eq ?_
  unfold suffixLines
  exact Subspace.expect_dens_filter_comm _

/-- A function bounded above by one with average at least `θ` exceeds `θ/2` on a set of
density at least `θ/2`. -/
lemma density_half_threshold {X : Type*} [Fintype X] [Nonempty X]
    {f : X → ℝ} {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hf₁ : ∀ x, f x ≤ 1) (havg : θ ≤ 𝔼 x : X, f x) :
    θ / 2 ≤ ((univ.filter fun x ↦ θ / 2 ≤ f x).dens : ℝ) := by
  refine le_trans ?_
    (density_ge_threshold hf₁ (by linarith) havg)
  rw [le_div_iff₀ (by linarith : (0 : ℝ) < 1 - θ / 2)]
  nlinarith [sq_nonneg (θ / 2)]

/-- Two subsets of densities at least `1-η` and `θ/2` intersect when `η < θ/2`. -/
lemma exists_mem_inter_of_large_density {X : Type*} [Fintype X]
    {S T : Finset X} {η θ : ℝ}
    (hS : 1 - η ≤ (S.dens : ℝ)) (hT : θ / 2 ≤ (T.dens : ℝ))
    (hηθ : η < θ / 2) : ∃ x, x ∈ S ∧ x ∈ T := by
  classical
  by_contra! h
  have hunion : ((S ∪ T).dens : ℝ) = (S.dens : ℝ) + (T.dens : ℝ) := by
    exact_mod_cast dens_union_of_disjoint (disjoint_left.mpr h)
  linarith [(by exact_mod_cast dens_le_one : ((S ∪ T).dens : ℝ) ≤ 1)]

/-- Correlated fibers yield either a dense fixed suffix or a fixed suffix supporting many
complete parameter lines.

If no suffix pullback reaches density `δ + η²/2`, then all but an `η`-fraction of the suffixes
have pullback density at least `δ - 2η`, a `θ/2`-fraction support a `θ/2`-fraction of the lines,
and `η < θ/2` makes the two sets meet. -/
lemma exists_suffix_many_lines {k m : ℕ}
    [Fintype (Combinatorics.Line (Fin k) (Fin m))]
    [Nonempty (Combinatorics.Line (Fin k) (Fin m))]
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    {ι κ : Type*} [Fintype (Fin m → Fin (k + 1))]
    [Fintype (κ → Fin (k + 1))]
    [DecidableEq (ι ⊕ κ → Fin (k + 1))]
    {A : Finset (ι ⊕ κ → Fin (k + 1))}
    {V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) ι}
    (hfiber : ∀ x, δ - Parameters.η k N δ ^ 2 / 2 ≤ ((fiber A (V x)).dens : ℝ))
    (hlines : ∀ l : Combinatorics.Line (Fin k) (Fin m),
      Parameters.θ k N δ ≤
        ((univ.filter fun y ↦
          ∀ a, Sum.elim (V (Fin.castSucc ∘ l a)) y ∈ A).dens : ℝ)) :
    (∃ y, δ + Parameters.η k N δ ^ 2 / 2 ≤
      ((suffixPullback V A y).dens : ℝ)) ∨
    ∃ y, δ - 2 * Parameters.η k N δ ≤ ((suffixPullback V A y).dens : ℝ) ∧
      Parameters.θ k N δ / 2 ≤ ((suffixLines V A y).dens : ℝ) := by
  rw [or_iff_not_imp_left]
  intro hinc
  push Not at hinc
  obtain ⟨y, hy, hylines⟩ := exists_mem_inter_of_large_density
    (density_near_average (Parameters.η_pos k N hδ₀) (average_suffixPullback_lower hfiber) hinc)
    (density_half_threshold (Parameters.θ_pos k N hδ₀) (Parameters.θ_le_one k N hδ₁)
      (fun y ↦ by exact_mod_cast dens_le_one) (average_suffixLines_lower hlines))
    (Parameters.η_lt_θ_div_two k N hδ₀)
  exact ⟨y, (mem_filter.1 hy).2, (mem_filter.1 hylines).2⟩

/-- Fixing a suffix and transporting the coordinates turns the relative density into the density
of the suffix pullback. -/
lemma Subspace.relativeDensity_fixSuffixReindex {k m p q n : ℕ} (e : Fin p ⊕ Fin q ≃ Fin n)
    (A : Finset (Fin n → Fin (k + 1))) (V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin p))
    (y : Fin q → Fin (k + 1)) :
    Subspace.relativeDensity (Subspace.fixSuffixReindex e V y) A =
      (suffixPullback V (Subspace.splitWords e A) y).dens := by
  rw [Subspace.relativeDensity, suffixPullback]
  congr 1
  ext x
  simp

/-- Fixing a suffix and transporting the coordinates turns the complete lines into the suffix
lines. -/
lemma Subspace.filter_fixSuffixReindex_eq_suffixLines {k m p q n : ℕ}
    [Fintype (Combinatorics.Line (Fin k) (Fin m))] (e : Fin p ⊕ Fin q ≃ Fin n)
    (A : Finset (Fin n → Fin (k + 1))) (V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin p))
    (y : Fin q → Fin (k + 1)) :
    (univ.filter fun l : Combinatorics.Line (Fin k) (Fin m) ↦
      ∀ a, Subspace.fixSuffixReindex e V y (Fin.castSucc ∘ l a) ∈ A) =
      suffixLines V (Subspace.splitWords e A) y := by
  ext l
  simp [suffixLines]

/-- The ambient dimension required by the many-lines lemma `exists_subspace_many_lines`: large
enough to make the fibers uniform above a subspace on which Graham--Rothschild canonizes the lines
of a parameter cube of dimension `max m (N + 1)`. -/
noncomputable def manyLinesBound (k N m : ℕ) (δ : ℝ) : ℕ :=
  Subspace.variableCutFibersBound (k + 1)
    (max 1 (GrahamRothschild.bound (k + 1) 2 (max m (N + 1)))) (Parameters.η k N δ ^ 2 / 2)

/-- Either density has already increased on an `m`-subspace, or a dense slice contains a positive
proportion of all parameter-cube lines. -/
lemma exists_subspace_many_lines {k : ℕ} (hk : 2 ≤ k)
    {m : ℕ} [Fintype (Combinatorics.Line (Fin k) (Fin m))]
    [Nonempty (Combinatorics.Line (Fin k) (Fin m))]
    (hm : 1 ≤ m) {δ : ℝ} (hN : IsDHJDimension k (δ / 4) (N + 1)) (hδ₀ : 0 < δ)
    (hδ₁ : δ ≤ 1)
    {n : ℕ} (hn : manyLinesBound k N m δ ≤ n)
    {A : Finset (Fin n → Fin (k + 1))} (hA : δ ≤ (A.dens : ℝ)) :
    (∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n),
      δ + Parameters.η k N δ ^ 2 / 2 ≤ (Subspace.relativeDensity V A : ℝ)) ∨
    ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n),
      δ - 2 * Parameters.η k N δ ≤ (Subspace.relativeDensity V A : ℝ) ∧
      Parameters.θ k N δ / 2 ≤
        ((univ.filter fun l : Combinatorics.Line (Fin k) (Fin m) ↦
          ∀ a, V (Fin.castSucc ∘ l a) ∈ A).dens : ℝ) := by
  classical
  obtain ⟨p, q, e, -, U, hU⟩ := Subspace.variableCutFibersSufficient_of_le (le_max_left _ _)
    (by positivity [Parameters.η_pos k N hδ₀]) hn A
  obtain ⟨W, hWfiber, hWlines⟩ := exists_subspace_correlated_fibers hk hm hN hδ₀ hδ₁
    (M := max m (N + 1)) (le_max_left _ _) (le_max_right _ _) (le_max_right _ _)
    (A := Subspace.splitWords e A) (U := U) fun x ↦ by linarith [hU x]
  obtain ⟨y, hy⟩ | ⟨y, hy, hylines⟩ := exists_suffix_many_lines hδ₀ hδ₁ hWfiber hWlines
  · exact .inl ⟨Subspace.fixSuffixReindex e W y, by
      rwa [Subspace.relativeDensity_fixSuffixReindex]⟩
  · exact .inr ⟨Subspace.fixSuffixReindex e W y, by
      rwa [Subspace.relativeDensity_fixSuffixReindex], by
      rwa [Subspace.filter_fixSuffixReindex_eq_suffixLines]⟩

end DensityHalesJewett
end

/-! # DensityHalesJewett.DensityIncrement.StructuredCorrelation -/

section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/

/-!
# Structured correlation with insensitive intersections

Endpoint families turn many complete restricted-alphabet lines into a large intersection of
insensitive families. Its complement is partitioned into the pieces
`P_i = (C_i)ᶜ ∩ C_1 ∩ ⋯ ∩ C_(i-1)`, and one of them is an intersection of insensitive families
correlated with the ambient word family.
-/


open Finset
open Combinatorics
open scoped BigOperators

namespace DensityHalesJewett

variable {N : ℕ}

/-- `(k / (k + 1)) ^ m ≤ η` for every `m ≥ ⌈k / η⌉₊`, by Bernoulli's inequality
`(k / (k + 1)) ^ m ≤ k / (k + m)`. -/
lemma div_add_one_pow_le {k m : ℕ} (hk : 0 < k) {η : ℝ} (hη : 0 < η)
    (hm : ⌈(k : ℝ) / η⌉₊ ≤ m) : ((k : ℝ) / (k + 1)) ^ m ≤ η := by
  have hk : (0 : ℝ) < k := mod_cast hk
  rw [Nat.ceil_le, div_le_iff₀ hη] at hm
  rw [(by field_simp : (k : ℝ) / (k + 1) = (1 + 1 / (k : ℝ))⁻¹), inv_pow,
    inv_le_comm₀ (by positivity) hη]
  refine le_trans ?_ (one_add_mul_le_pow (by linarith [one_div_pos.2 hk]) m)
  rw [inv_le_iff_one_le_mul₀ hη]
  field_simp
  linarith [mul_pos hk hη]

/-- Replace every occurrence of the final alphabet letter by a fixed restricted-alphabet
letter. -/
def replaceLastLetter {k m : ℕ} (i : Fin k) (x : Fin m → Fin (k + 1)) :
    Fin m → Fin (k + 1) :=
  fun c ↦ if x c = Fin.last k then i.castSucc else x c

/-- The endpoint family associated with one restricted-alphabet letter. -/
def endpointFamily {k m n : ℕ}
    (A : Finset (Fin n → Fin (k + 1)))
    (V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n))
    (i : Fin k) : Finset (Fin m → Fin (k + 1)) :=
  univ.filter fun x ↦ V (replaceLastLetter i x) ∈ A

/-- Parameter words which avoid the final alphabet letter. -/
def restrictedParameterWords (k m : ℕ) : Finset (Fin m → Fin (k + 1)) :=
  Fintype.piFinset fun _ ↦ {Fin.last k}ᶜ

lemma card_restrictedParameterWords (k m : ℕ) :
    (restrictedParameterWords k m).card = k ^ m := by
  simp [restrictedParameterWords, card_compl]

lemma dens_restrictedParameterWords (k m : ℕ) :
    ((restrictedParameterWords k m).dens : ℝ) = ((k : ℝ) / (k + 1)) ^ m := by
  simp [nnratCast_dens, card_restrictedParameterWords, div_pow]

/-- Each endpoint family is insensitive to interchanging its selected letter with the final
letter. -/
lemma endpointFamily_isInsensitive {k m n : ℕ}
    (A : Finset (Fin n → Fin (k + 1)))
    (V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n)) (i : Fin k) :
    IsInsensitive i.castSucc (Fin.last k) (endpointFamily A V i) := by
  intro x y hxy
  have hreplace : replaceLastLetter i x = replaceLastLetter i y := by
    funext c
    by_cases hxi : x c = i.castSucc <;> by_cases hyi : y c = i.castSucc <;>
      grind [replaceLastLetter, hxy (x c), hxy (y c)]
  simp only [endpointFamily, mem_filter, mem_univ, true_and]
  rw [hreplace]

/-- Encode a restricted-alphabet line by the word using the final letter on its wildcard
coordinates. -/
private def lineEndpoint {k m : ℕ} (l : Combinatorics.Line (Fin k) (Fin m)) :
    Fin m → Fin (k + 1) :=
  fun c ↦
    match l.idxFun c with
    | none => Fin.last k
    | some a => a.castSucc

/-- The endpoint word remembers every fixed letter and every wildcard coordinate of a line. -/
private lemma lineEndpoint_injective {k m : ℕ} :
    Function.Injective (lineEndpoint : Combinatorics.Line (Fin k) (Fin m) →
      (Fin m → Fin (k + 1))) := by
  rintro ⟨f, hf⟩ ⟨g, hg⟩ hll
  congr
  funext c
  have hc := congrFun hll c
  cases hfc : f c <;> cases hgc : g c <;>
    simp_all [lineEndpoint, Fin.castSucc_ne_last, eq_comm (a := Fin.last k)]

private lemma replaceLastLetter_lineEndpoint {k m : ℕ} (i : Fin k)
    (l : Combinatorics.Line (Fin k) (Fin m)) :
    replaceLastLetter i (lineEndpoint l) = Fin.castSucc ∘ l i := by
  funext c
  cases hc : l.idxFun c <;>
    simp [lineEndpoint, replaceLastLetter, Combinatorics.Line.coe_apply, hc, Fin.castSucc_ne_last]

/-- Encoding lines by their endpoint words scales densities by the proportion of words using the
final letter. -/
private lemma dens_map_lineEndpoint {k m : ℕ} (hk : 0 < k)
    [Fintype (Combinatorics.Line (Fin k) (Fin m))]
    (s : Finset (Combinatorics.Line (Fin k) (Fin m))) :
    ((s.map ⟨lineEndpoint, lineEndpoint_injective⟩).dens : ℝ) =
      s.dens * (1 - (restrictedParameterWords k m).dens) := by
  rw [nnratCast_dens, card_map, ← nnratCast_dens_mul_natCast_card s, Subspace.card_line m hk,
    Nat.cast_sub (Nat.pow_le_pow_left k.le_succ m), dens_restrictedParameterWords, div_pow]
  simp only [Fintype.card_pi_const, Fintype.card_fin, Nat.cast_pow, Nat.cast_succ]
  field_simp

/-- The endpoint words of the restricted-alphabet lines whose points `V` maps into `A` lie in
every endpoint family, so many such lines give a dense intersection of endpoint families. -/
lemma endpointFamily_intersection_dense {k m n : ℕ} (hk : 0 < k)
    [Fintype (Combinatorics.Line (Fin k) (Fin m))] {θ : ℝ}
    {A : Finset (Fin n → Fin (k + 1))}
    {V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n)}
    (hrestricted : ((restrictedParameterWords k m).dens : ℝ) ≤ 1 / 2)
    (hlines : θ / 2 ≤
      ((univ.filter fun l : Combinatorics.Line (Fin k) (Fin m) ↦
        ∀ a, V (Fin.castSucc ∘ l a) ∈ A).dens : ℝ)) :
    θ / 4 ≤ ((IsInsensitive.intersection (endpointFamily A V)).dens : ℝ) := by
  classical
  set s := univ.filter fun l : Combinatorics.Line (Fin k) (Fin m) ↦
    ∀ a, V (Fin.castSucc ∘ l a) ∈ A
  calc θ / 4 ≤ (s.dens : ℝ) * (1 - (restrictedParameterWords k m).dens) := by
        nlinarith [(by positivity : (0 : ℝ) ≤ s.dens)]
    _ = ((s.map ⟨lineEndpoint, lineEndpoint_injective⟩).dens : ℝ) :=
        (dens_map_lineEndpoint hk s).symm
    _ ≤ _ := mod_cast dens_le_dens <| map_subset_iff_subset_preimage.2 fun l hl ↦ by
        simpa [s, endpointFamily, replaceLastLetter_lineEndpoint] using hl

/-- In a line-free ambient family, a word lying both in its pullback and in every endpoint family
cannot use the final alphabet letter. -/
lemma pullback_inter_endpointFamily_subset_restricted {k m n : ℕ}
    {A : Finset (Fin n → Fin (k + 1))}
    (V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n))
    (hfree : IsLineFree A) :
    pullback V A ∩ IsInsensitive.intersection (endpointFamily A V) ⊆
      restrictedParameterWords k m := by
  intro x hx
  obtain ⟨hxpull, hxinter⟩ := mem_inter.mp hx
  simp only [restrictedParameterWords, Fintype.mem_piFinset, mem_compl, mem_singleton]
  intro c hc
  let p : Combinatorics.Line (Fin (k + 1)) (Fin m) := {
    idxFun := fun i ↦ if x i = Fin.last k then none else some (x i)
    proper := ⟨c, ite_eq_left hc⟩
  }
  have hp_last : p (Fin.last k) = x := by
    funext i
    by_cases hi : x i = Fin.last k <;> simp [p, Combinatorics.Line.coe_apply, hi]
  have hp_cast (i : Fin k) : p i.castSucc = replaceLastLetter i x := by
    funext j
    by_cases hj : x j = Fin.last k <;> simp [p, replaceLastLetter, Combinatorics.Line.coe_apply, hj]
  obtain ⟨a, ha⟩ := hfree (Subspace.composeLine V p)
  apply ha
  rw [Subspace.composeLine_apply]
  obtain ⟨i, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last a
  · rw [hp_cast]
    simpa [endpointFamily] using IsInsensitive.mem_intersection.mp hxinter i
  · rw [hp_last]
    simpa [pullback] using hxpull

/-- Many complete restricted-alphabet lines yield a large insensitive intersection whose part
inside a line-free family is small. -/
lemma exists_endpoint_insensitive_intersection {k m n : ℕ} (hk : 2 ≤ k)
    [Fintype (Combinatorics.Line (Fin k) (Fin m))] {δ : ℝ} (hδ₁ : δ ≤ 1)
    (hm_large : ((k : ℝ) / (k + 1)) ^ m ≤ Parameters.η k N δ)
    {A : Finset (Fin n → Fin (k + 1))}
    {V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n)}
    (hfree : IsLineFree A)
    (hlines : Parameters.θ k N δ / 2 ≤
      ((univ.filter fun l : Combinatorics.Line (Fin k) (Fin m) ↦
        ∀ a, V (Fin.castSucc ∘ l a) ∈ A).dens : ℝ)) :
    ∃ C : Fin k → Finset (Fin m → Fin (k + 1)),
      (∀ i, IsInsensitive i.castSucc (Fin.last k) (C i)) ∧
      Parameters.θ k N δ / 4 ≤ ((IsInsensitive.intersection C).dens : ℝ) ∧
      ((pullback V A ∩ IsInsensitive.intersection C).dens : ℝ) ≤
        Parameters.η k N δ := by
  rw [← dens_restrictedParameterWords] at hm_large
  refine ⟨endpointFamily A V, endpointFamily_isInsensitive A V, ?_, ?_⟩
  · refine endpointFamily_intersection_dense (by omega) ?_ hlines
    linarith [Parameters.η_le_δ_div_six k N δ]
  · exact le_trans (mod_cast dens_mono <|
      pullback_inter_endpointFamily_subset_restricted V hfree) hm_large

/-- Removing an intersection of density at least `θ / 4`, while losing at most `η` of a family
of density `δ - 2η`, gives the two complement estimates used below. -/
lemma density_complement_bounds {X : Type*} [Fintype X] [Nonempty X]
    [DecidableEq X] {A C : Finset X} {δ η θ : ℝ}
    (hδ₀ : 0 ≤ δ) (hη₀ : 0 ≤ η) (hA : δ - 2 * η ≤ (A.dens : ℝ))
    (hC : θ / 4 ≤ (C.dens : ℝ))
    (hAC : ((A ∩ C).dens : ℝ) ≤ η)
    (hgain : (δ + 6 * η) * (1 - θ / 4) ≤ δ - 3 * η) :
    (δ + 6 * η) * ((Cᶜ).dens : ℝ) ≤ ((A ∩ Cᶜ).dens : ℝ) ∧
      δ - 3 * η ≤ ((A ∩ Cᶜ).dens : ℝ) := by
  have hsplitA : ((A ∩ C).dens : ℝ) + ((A ∩ Cᶜ).dens : ℝ) = (A.dens : ℝ) := by
    norm_cast
    simpa [sdiff_eq_inter_compl] using dens_inter_add_dens_sdiff A C
  have hsplitC : ((Cᶜ).dens : ℝ) + (C.dens : ℝ) = 1 := by
    norm_cast
    simpa [← compl_eq_univ_sdiff] using dens_sdiff_add_dens_eq_dens C.subset_univ
  exact ⟨(mul_le_mul_of_nonneg_left (by linarith) (by linarith)).trans
    (hgain.trans (by linarith)), by linarith⟩

/-- The piece `P_i = (C_i)ᶜ ∩ C_1 ∩ ⋯ ∩ C_(i-1)` of the partition of the complement of
`C_1 ∩ ⋯ ∩ C_k`. -/
def complPiece {k : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (C : Fin k → Finset X) (i : Fin k) : Finset X :=
  univ.filter fun x ↦ x ∉ C i ∧ ∀ j < i, x ∈ C j

@[simp]
lemma mem_complPiece {k : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    {C : Fin k → Finset X} {i : Fin k} {x : X} :
    x ∈ complPiece C i ↔ x ∉ C i ∧ ∀ j < i, x ∈ C j := by
  simp [complPiece]

/-- The family `D` with `D_j = C_j` for `j < i`, `D_i = (C_i)ᶜ` and `D_j = univ` for `j > i`, whose
intersection is the piece `P_i`. -/
def complPieceFamily {k : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (C : Fin k → Finset X) (i : Fin k) : Fin k → Finset X :=
  fun j ↦ if j < i then C j else if j = i then (C j)ᶜ else univ

/-- Every member of the family has the required sensitivity pair. -/
lemma complPieceFamily_isInsensitive {k : ℕ} {ι : Type*}
    [Fintype (ι → Fin (k + 1))] [DecidableEq (ι → Fin (k + 1))]
    {C : Fin k → Finset (ι → Fin (k + 1))}
    (hC : ∀ i, IsInsensitive i.castSucc (Fin.last k) (C i)) (i j : Fin k) :
    IsInsensitive j.castSucc (Fin.last k) (complPieceFamily C i j) := by
  unfold complPieceFamily
  split_ifs
  · exact hC j
  · exact (hC j).compl
  · simp [IsInsensitive]

/-- The intersection of the family is the piece `P_i`. -/
lemma complPieceFamily_intersection {k : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (C : Fin k → Finset X) (i : Fin k) :
    IsInsensitive.intersection (complPieceFamily C i) = complPiece C i := by
  ext x
  simp only [IsInsensitive.mem_intersection, mem_complPiece, complPieceFamily]
  refine ⟨fun h ↦ ⟨by simpa using h i, fun j hj ↦ by simpa [hj] using h j⟩, ?_⟩
  rintro ⟨hi, hlt⟩ j
  obtain hj | rfl | hj := lt_trichotomy j i
  · simpa [hj] using hlt j hj
  · simpa
  · simp [hj.not_gt, hj.ne']

/-- The pieces cover the complement of the intersection. -/
lemma complPiece_biUnion {k : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (C : Fin k → Finset X) :
    univ.biUnion (complPiece C) = (IsInsensitive.intersection C)ᶜ := by
  ext x
  simp only [mem_biUnion, mem_univ, true_and, mem_complPiece, mem_compl,
    IsInsensitive.mem_intersection, not_forall]
  refine ⟨fun ⟨i, hi, _⟩ ↦ ⟨i, hi⟩, ?_⟩
  rintro ⟨j, hj⟩
  obtain ⟨i, hi, hmin⟩ := wellFounded_lt.has_min {i | x ∉ C i} ⟨j, hj⟩
  exact ⟨i, hi, fun j hji ↦ not_not.1 fun hj ↦ hmin j hj hji⟩

/-- Distinct pieces are disjoint. -/
lemma complPiece_pairwiseDisjoint {k : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (C : Fin k → Finset X) :
    ((univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint (complPiece C) := by
  intro i _ j _ hij
  rw [Function.onFun, disjoint_left]
  intro x hxi hxj
  rw [mem_complPiece] at hxi hxj
  obtain hij | hji := hij.lt_or_gt
  · exact hxi.1 (hxj.2 i hij)
  · exact hxj.1 (hxi.2 j hji)

/-- The pieces split the part of `A` outside the intersection. -/
lemma sum_dens_inter_complPiece {k : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (A : Finset X) (C : Fin k → Finset X) :
    ∑ i, ((A ∩ complPiece C i).dens : ℝ) =
      ((A ∩ (IsInsensitive.intersection C)ᶜ).dens : ℝ) := by
  rw [← complPiece_biUnion, inter_biUnion,
    dens_biUnion ((complPiece_pairwiseDisjoint C).mono fun _ ↦ inter_subset_right),
    NNRat.cast_sum]

/-- The pieces partition the complement of the intersection. -/
lemma sum_dens_complPiece {k : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (C : Fin k → Finset X) :
    ∑ i, ((complPiece C i).dens : ℝ) = ((IsInsensitive.intersection C)ᶜ.dens : ℝ) := by
  simpa using sum_dens_inter_complPiece univ C

/-- If `a ≤ c` pointwise and `ε * ∑ i, c i + card ι * γ ≤ ∑ i, a i`, then some `i` has
`γ ≤ c i` and `ε * c i ≤ a i`. -/
lemma exists_le_and_mul_le_of_sum_le {ι : Type*} [Fintype ι] [Nonempty ι] {a c : ι → ℝ}
    {ε γ : ℝ} (hε : 0 ≤ ε) (hγ : 0 ≤ γ) (hc : ∀ i, 0 ≤ c i) (hac : ∀ i, a i ≤ c i)
    (h : ε * ∑ i, c i + Fintype.card ι * γ ≤ ∑ i, a i) :
    ∃ i, γ ≤ c i ∧ ε * c i ≤ a i := by
  by_contra! hlt
  have hlt' (i : ι) : a i < ε * c i + γ := by
    by_cases hi : γ ≤ c i
    · linarith [hlt i hi]
    · nlinarith [hac i, mul_nonneg hε (hc i)]
  have hsum := sum_lt_sum_of_nonempty univ_nonempty fun i _ ↦ hlt' i
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at hsum
  linarith

/-- Two global density estimates on the complement of `intersection C` make one piece
both large and relatively dense in `A`. -/
lemma exists_dense_complPiece {k : ℕ} (hk : 2 ≤ k)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    {X : Type*} [Fintype X] [DecidableEq X]
    {A : Finset X} {C : Fin k → Finset X}
    (hweighted : (δ + 6 * Parameters.η k N δ) *
        ((IsInsensitive.intersection C)ᶜ.dens : ℝ) ≤
      ((A ∩ (IsInsensitive.intersection C)ᶜ).dens : ℝ))
    (hlarge : δ - 3 * Parameters.η k N δ ≤
      ((A ∩ (IsInsensitive.intersection C)ᶜ).dens : ℝ)) :
    ∃ i : Fin k,
      Parameters.γ k N δ ≤ ((complPiece C i).dens : ℝ) ∧
      (δ + Parameters.γ k N δ) * ((complPiece C i).dens : ℝ) ≤
        ((A ∩ complPiece C i).dens : ℝ) := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hc : ((A ∩ (IsInsensitive.intersection C)ᶜ).dens : ℝ) ≤
      ((IsInsensitive.intersection C)ᶜ.dens : ℝ) := mod_cast dens_le_dens inter_subset_right
  have hγ := Parameters.γ_pos hk N hδ₀
  refine exists_le_and_mul_le_of_sum_le (by positivity) hγ.le (fun _ ↦ by positivity)
    (fun _ ↦ mod_cast dens_le_dens inter_subset_right) ?_
  rw [sum_dens_inter_complPiece, sum_dens_complPiece, Fintype.card_fin]
  linarith [Parameters.add_γ_mul_add_mul_γ_le (by omega : 0 < k) N hδ₀ hδ₁
    (c := ((IsInsensitive.intersection C)ᶜ.dens : ℝ))
    (by linarith [Parameters.η_le_δ_div_six k N δ])]

/-- Correlation with a positive-density intersection of insensitive families. -/
lemma exists_structured_correlation {k : ℕ} (hk : 2 ≤ k)
    {m n : ℕ} (hm : 1 ≤ m)
    [Nonempty (Combinatorics.Line (Fin k) (Fin m))]
    {δ : ℝ} (hN : IsDHJDimension k (δ / 4) (N + 1)) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hm_large : ((k : ℝ) / (k + 1)) ^ m ≤ Parameters.η k N δ)
    (hn : manyLinesBound k N m δ ≤ n)
    {A : Finset (Fin n → Fin (k + 1))} (hA : δ ≤ (A.dens : ℝ))
    (hfree : IsLineFree A) :
    ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n),
      ∃ D : Fin k → Finset (Fin m → Fin (k + 1)),
        (∀ i, IsInsensitive i.castSucc (Fin.last k) (D i)) ∧
        Parameters.γ k N δ ≤ ((IsInsensitive.intersection D).dens : ℝ) ∧
        (δ + Parameters.γ k N δ) * ((IsInsensitive.intersection D).dens : ℝ) ≤
          ((pullback V A ∩ IsInsensitive.intersection D).dens : ℝ) := by
  classical
  let : Fintype (Combinatorics.Line (Fin k) (Fin m)) :=
    Fintype.ofInjective (fun l ↦ l.idxFun) fun _ _ h ↦ Combinatorics.Line.ext h
  obtain ⟨V, hV⟩ | ⟨V, hV, hlines⟩ := exists_subspace_many_lines hk hm hN hδ₀ hδ₁ hn hA
  · refine ⟨V, fun _ ↦ univ, fun _ ↦ by simp [IsInsensitive], ?_⟩
    have hη := Parameters.η_le_δ_div_six k N δ
    have hγ := Parameters.γ_le_η_sq_div_two k N δ
    rw [(by ext; simp : IsInsensitive.intersection
      (fun _ : Fin k ↦ (univ : Finset (Fin m → Fin (k + 1)))) = univ), dens_univ, inter_univ,
      NNRat.cast_one, mul_one]
    change _ ≤ ((pullback V A).dens : ℝ) at hV
    exact ⟨by nlinarith [Parameters.η_pos k N hδ₀], by linarith⟩
  obtain ⟨C, hC, hCdense, hAC⟩ :=
    exists_endpoint_insensitive_intersection hk hδ₁ hm_large hfree hlines
  obtain ⟨hweighted, hlarge⟩ := density_complement_bounds (A := pullback V A) hδ₀.le
    (Parameters.η_pos k N hδ₀).le hV hCdense hAC (Parameters.mul_one_sub_θ_div_four_le k N hδ₀)
  obtain ⟨i, hi⟩ := exists_dense_complPiece hk hδ₀ hδ₁ hweighted hlarge
  refine ⟨V, complPieceFamily C i, complPieceFamily_isInsensitive hC i, ?_⟩
  rwa [complPieceFamily_intersection]

end DensityHalesJewett
end

/-! # DensityHalesJewett.DensityIncrement -/

section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/

/-!
# The density-increment dichotomy

Tiling a structured insensitive intersection by subspaces and averaging over the tiles turns
structured correlation into a density increment on a subspace.
-/


open Finset
open Combinatorics
open scoped BigOperators

namespace DensityHalesJewett

variable {N : ℕ}

/-- Relative density in a composite subspace is relative density in the inner subspace of the
outer pullback. -/
lemma Subspace.relativeDensity_compose {α η ζ ι : Type*}
    [Fintype (η → α)] [Fintype (ζ → α)] [DecidableEq (η → α)]
    [DecidableEq (ι → α)]
    (V : Combinatorics.Subspace η α ι) (W : Combinatorics.Subspace ζ α η)
    (A : Finset (ι → α)) :
    (relativeDensity (compose V W) A : ℝ) =
      (relativeDensity W (pullback V A) : ℝ) := by
  simp only [relativeDensity, pullback, mem_filter, mem_univ, true_and,
    compose_apply]

/-- If `P` has density at least `δ + γ` relative to `C`, of density at least `γ`, then it has
density at least `δ + γ / 2` relative to `C` minus a set of density at most `γ ^ 2 / 2`. -/
lemma add_div_two_mul_dens_sdiff_le {X : Type*} [Fintype X] [DecidableEq X] {P C U : Finset X}
    {δ γ : ℝ} (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hC : γ ≤ (C.dens : ℝ))
    (hPC : (δ + γ) * (C.dens : ℝ) ≤ ((P ∩ C).dens : ℝ)) (hU : (U.dens : ℝ) ≤ γ ^ 2 / 2) :
    (δ + γ / 2) * ((C \ U).dens : ℝ) ≤ ((P ∩ (C \ U)).dens : ℝ) := by
  have hP : ((P ∩ C).dens : ℝ) ≤ ((P ∩ (C \ U)).dens : ℝ) + (U.dens : ℝ) :=
    mod_cast (dens_le_dens (t := P ∩ (C \ U) ∪ U) fun x ↦ by simp; tauto).trans
      (dens_union_le _ _)
  have hCU : ((C \ U).dens : ℝ) ≤ (C.dens : ℝ) := mod_cast dens_le_dens sdiff_subset
  nlinarith [mul_le_mul_of_nonneg_left hCU (by positivity : 0 ≤ δ + γ / 2),
    mul_le_mul_of_nonneg_left hC hγ]

/-- A structured correlation inside `V` gives a `d`-dimensional subspace on which `A` has relative
density at least `δ + γ / 2`: tile the insensitive intersection by `d`-subspaces with tolerance
`β ≤ γ ^ 2 / (4 * k)`, keep half of the correlation gain on the covered part, average over the
tiles and compose the chosen tile with `V`. -/
lemma exists_density_increment_subspace_of_structured_correlation {k d m n : ℕ} {F : ℝ → ℕ}
    (hk : 2 ≤ k) (hF : IsDHJBound k F) (hd : 1 ≤ d) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    {β : ℝ} (hβ₀ : 0 < β) (hβ : β ≤ Parameters.γ k N δ ^ 2 / (4 * (k : ℝ)))
    (hm_tiling : IsInsensitive.intersectionTilingBound k F k d β ≤ m)
    {A : Finset (Fin n → Fin (k + 1))}
    {V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n)}
    {D : Fin k → Finset (Fin m → Fin (k + 1))}
    (hD : ∀ i, IsInsensitive i.castSucc (Fin.last k) (D i))
    (hDdense : Parameters.γ k N δ ≤ ((IsInsensitive.intersection D).dens : ℝ))
    (hcorrelation : (δ + Parameters.γ k N δ) *
        ((IsInsensitive.intersection D).dens : ℝ) ≤
      ((pullback V A ∩ IsInsensitive.intersection D).dens : ℝ)) :
    ∃ W : Combinatorics.Subspace (Fin d) (Fin (k + 1)) (Fin n),
      δ + Parameters.γ k N δ / 2 ≤ (Subspace.relativeDensity W A : ℝ) := by
  classical
  obtain ⟨𝒱, h𝒱, hU⟩ := IsInsensitive.exists_disjoint_subspaces_iInter hF (by omega) le_rfl hd
    hβ₀ hm_tiling (by simpa using hD)
  have hγ₀ := Parameters.γ_pos hk N hδ₀
  replace hU : ((IsInsensitive.uncovered (IsInsensitive.intersection D) 𝒱).dens : ℝ) ≤
      Parameters.γ k N δ ^ 2 / 2 := by
    linarith [(le_div_iff₀ (by exact_mod_cast (by omega : 0 < 4 * k))).1 hβ]
  have hne : (IsInsensitive.intersection D \
      IsInsensitive.uncovered (IsInsensitive.intersection D) 𝒱).Nonempty :=
    sdiff_nonempty.2 fun hsub ↦ (dens_le_dens hsub).not_gt <| mod_cast hU.trans_lt <|
      (by nlinarith [Parameters.γ_le_three_mul_η k N δ, Parameters.η_le_δ_div_six k N δ] :
        Parameters.γ k N δ ^ 2 / 2 < Parameters.γ k N δ).trans_le hDdense
  obtain ⟨W, -, hW⟩ := h𝒱.exists_le_relativeDensity (A := pullback V A) hne
    (add_div_two_mul_dens_sdiff_le hδ₀.le hγ₀.le hDdense hcorrelation hU)
  exact ⟨Subspace.compose V W, by rwa [Subspace.relativeDensity_compose]⟩

/-- The dimension of the parameter cube on which one density increment towards a `d`-dimensional
subspace is carried out: large enough for the insensitive-intersection construction and for
tiling that intersection by `d`-subspaces. -/
noncomputable def workingDimension (k : ℕ) (F : ℝ → ℕ) (d : ℕ) (δ : ℝ) : ℕ :=
  max (max 1 ⌈(k : ℝ) / Parameters.η k (F (δ / 4)) δ⌉₊)
    (IsInsensitive.intersectionTilingBound k F k d
      (Parameters.γ k (F (δ / 4)) δ ^ 2 / (4 * (k : ℝ))))

/-- An ambient dimension in which a line-free family of density at least `δ` over `k + 1` letters
has a density increment on a `d`-dimensional subspace, given a bound `F` for density Hales--Jewett
over `k` letters. -/
noncomputable def incrementBound (k : ℕ) (F : ℝ → ℕ) (d : ℕ) (δ : ℝ) : ℕ :=
  manyLinesBound k (F (δ / 4)) (workingDimension k F d δ) δ

/-- The density increment in a working dimension `m` and with density Hales--Jewett over `k`
letters applied in dimension `N + 1`. The family may have any density `ρ ≥ δ`, while the
dimensions and the increment are those of the density `δ`. -/
lemma density_increment_of_le {k d m n : ℕ} (hk : 2 ≤ k) {F : ℝ → ℕ} (hF : IsDHJBound k F)
    (hd : 1 ≤ d) {δ ρ : ℝ} (hδ₀ : 0 < δ) (hδρ : δ ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hN : IsDHJDimension k (δ / 4) (N + 1)) (hm : 1 ≤ m)
    (hm_large : ⌈(k : ℝ) / Parameters.η k N δ⌉₊ ≤ m)
    (hm_tiling : IsInsensitive.intersectionTilingBound k F k d
      (Parameters.γ k N δ ^ 2 / (4 * (k : ℝ))) ≤ m)
    (hn : manyLinesBound k N m δ ≤ n)
    {A : Finset (Fin n → Fin (k + 1))} (hA : ρ ≤ (A.dens : ℝ)) (hfree : IsLineFree A) :
    ∃ V : Combinatorics.Subspace (Fin d) (Fin (k + 1)) (Fin n),
      ρ + Parameters.γ k N δ / 2 ≤ (Subspace.relativeDensity V A : ℝ) := by
  have hρ₀ : 0 < ρ := hδ₀.trans_le hδρ
  have hη := Parameters.η_mono k N hδ₀ hδρ
  have hγ := Parameters.γ_mono k N hδ₀ hδρ
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Combinatorics.Line (Fin k) (Fin m)) :=
    ⟨Combinatorics.Line.diagonal (Fin k) (Fin m)⟩
  obtain ⟨V, D, hD, hDdense, hcorrelation⟩ :=
    exists_structured_correlation hk hm (hN.mono (by linarith)) hρ₀ hρ₁
      ((div_add_one_pow_le (by omega) (Parameters.η_pos k N hδ₀) hm_large).trans hη)
      ((Subspace.variableCutFibersBound_mono (by omega) le_rfl
        (by positivity [Parameters.η_pos k N hδ₀])
        (by gcongr; positivity [Parameters.η_pos k N hδ₀])).trans hn) hA hfree
  obtain ⟨W, hW⟩ :=
    exists_density_increment_subspace_of_structured_correlation hk hF hd hρ₀ hρ₁
      (by positivity [Parameters.γ_pos hk N hδ₀, (by omega : 0 < k)])
      (by gcongr; positivity [Parameters.γ_pos hk N hδ₀]) hm_tiling hD hDdense hcorrelation
  exact ⟨W, by linarith⟩

/-- A word family of density at least `ρ ≥ δ` contains a line or has density at least `ρ + γ / 2`
on a `d`-dimensional subspace, in every dimension `n ≥ incrementBound k F d δ`. -/
lemma density_increment {k : ℕ} (hk : 2 ≤ k) {F : ℝ → ℕ} (hF : IsDHJBound k F)
    {d : ℕ} (hd : 1 ≤ d) {δ ρ : ℝ} (hδ₀ : 0 < δ) (hδρ : δ ≤ ρ) (hρ₁ : ρ ≤ 1)
    {n : ℕ} (hn : incrementBound k F d δ ≤ n)
    {A : Finset (Fin n → Fin (k + 1))} (hA : ρ ≤ (A.dens : ℝ)) :
    (∃ l : Combinatorics.Line (Fin (k + 1)) (Fin n), ∀ a, l a ∈ A) ∨
      ∃ V : Combinatorics.Subspace (Fin d) (Fin (k + 1)) (Fin n),
        ρ + Parameters.γ k (F (δ / 4)) δ / 2 ≤ (Subspace.relativeDensity V A : ℝ) := by
  by_cases hfree : IsLineFree A
  · exact Or.inr <|
      density_increment_of_le hk hF hd hδ₀ hδρ hρ₁
        (hF (δ / 4) (by linarith) _ (Nat.le_succ _))
        ((le_max_left _ _).trans (le_max_left _ _))
        ((le_max_right _ _).trans (le_max_left _ _)) (le_max_right _ _) hn hA hfree
  · exact Or.inl (by simpa [IsLineFree] using hfree)

end DensityHalesJewett
end

/-! # DensityHalesJewett.Induction -/

section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/

/-!
# Density Hales--Jewett: the base case and the inductive step

The binary base case, by Sperner's theorem, and the step from `k` to `k + 1` letters, by iterating
the density increment.

Both carry an explicit bound. For two letters it is `2 * ⌈1 / δ ^ 2⌉₊`. Passing from `k` to
`k + 1` letters with a bound `F` for `k` letters, `stepBound k F` iterates the dimension
`incrementBound k F` of one density increment once for each increment that fits below density
one. Shelah's bound `Combinatorics.Line.shelahBound` for the Hales--Jewett numbers enters it
through the Graham--Rothschild bound.

The induction is run in `DensityHalesJewett.isDHJBound_ack`, which bounds its result by the
Ackermann function.
-/


open Finset
open Combinatorics

namespace DensityHalesJewett

/-- Identify a binary word with the coordinates on which it equals `1`. -/
def binarySupport {ι : Type*} [Fintype ι] (w : ι → Fin 2) : Finset ι :=
  univ.filter fun i ↦ w i = 1

@[simp]
lemma mem_binarySupport {ι : Type*} [Fintype ι] {w : ι → Fin 2} {i : ι} :
    i ∈ binarySupport w ↔ w i = 1 := by
  simp [binarySupport]

/-- Two binary words are the ordered points of a combinatorial line exactly when their supports
are strictly comparable. -/
lemma binary_line_iff_ssubset {ι : Type*} [Fintype ι] (x y : ι → Fin 2) :
    (∃ l : Combinatorics.Line (Fin 2) ι, l 0 = x ∧ l 1 = y) ↔
      binarySupport x ⊂ binarySupport y := by
  constructor
  · rintro ⟨l, rfl, rfl⟩
    obtain ⟨i, hi⟩ := l.proper
    refine (ssubset_iff_of_subset ?_).2 ⟨i, by simp [hi], by simp [hi]⟩
    intro j hj
    cases hj' : l.idxFun j <;> simp_all
  · intro h
    obtain ⟨i, hiy, hix⟩ := exists_of_ssubset h
    rw [mem_binarySupport] at hiy hix
    have hsub (j : ι) (hj : x j = 1) : y j = 1 := by simpa using h.1 (mem_binarySupport.2 hj)
    clear h
    refine ⟨⟨fun j ↦ if x j = y j then some (x j) else none, i, by grind⟩, ?_, ?_⟩ <;>
      funext j <;> grind [Combinatorics.Line.coe_apply]

/-- A binary word is determined by its support. -/
lemma binarySupport_injective {ι : Type*} [Fintype ι] :
    Function.Injective (binarySupport : (ι → Fin 2) → Finset ι) := by
  intro x y hxy
  funext i
  have hi : x i = 1 ↔ y i = 1 := by simpa using Finset.ext_iff.mp hxy i
  grind

/-- A squared elementary upper bound for the normalized central binomial coefficient. -/
lemma centralBinom_ratio_sq_mul_le (m : ℕ) :
    ((Nat.centralBinom m : ℝ) / 4 ^ m) ^ 2 * (3 * m + 1) ≤ 1 := by
  induction m with
  | zero => norm_num [Nat.centralBinom]
  | succ m ih =>
      have hrec : ((m + 1 : ℕ) : ℝ) * Nat.centralBinom (m + 1) =
          2 * (2 * m + 1) * Nat.centralBinom m := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ m
      have hratio : (Nat.centralBinom (m + 1) : ℝ) / 4 ^ (m + 1) =
          ((Nat.centralBinom m : ℝ) / 4 ^ m) *
            ((2 * m + 1 : ℝ) / (2 * (m + 1))) := by
        rw [pow_succ]
        field_simp
        push_cast at hrec ⊢
        linear_combination 2 * hrec
      rw [hratio, mul_pow, mul_assoc]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) ih
      rw [div_pow, div_mul_eq_mul_div]
      apply (div_le_iff₀ (sq_pos_of_pos (by positivity))).mpr
      push_cast
      ring_nf
      nlinarith

/-- The middle binomial coefficient is at most the reciprocal square-root proportion of the
Boolean cube. -/
lemma centralBinom_ratio_le_inv_sqrt (m : ℕ) :
    (Nat.centralBinom m : ℝ) / 4 ^ m ≤ (√(3 * m + 1))⁻¹ := by
  rw [inv_eq_one_div, le_div_iff₀ (Real.sqrt_pos.2 (by positivity)),
    ← sq_le_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  simpa [one_pow] using centralBinom_ratio_sq_mul_le m

/-- The two normalizations of the binomial denominator, one per half-dimension and one per
dimension, agree. -/
private lemma two_pow_two_mul (m : ℕ) : (2 : ℝ) ^ (2 * m) = 4 ^ m := by
  rw [pow_mul]
  norm_num

/-- Reduce the normalized middle binomial coefficient in any dimension to the central coefficient
in half that dimension. -/
lemma middleBinomial_ratio_le_central (n : ℕ) :
    (n.choose (n / 2) : ℝ) / 2 ^ n ≤
      (Nat.centralBinom (n / 2) : ℝ) / 4 ^ (n / 2) := by
  obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' n
  · subst n
    rw [Nat.mul_div_cancel_left m two_pos, Nat.centralBinom, two_pow_two_mul]
  · subst n
    rw [(by omega : (2 * m + 1) / 2 = m), Nat.centralBinom]
    cases m with
    | zero => norm_num
    | succ m =>
      have hchoose : (2 * (m + 1) + 1).choose (m + 1) ≤
          2 * Nat.centralBinom (m + 1) := by
        rw [Nat.choose_succ_left (2 * (m + 1)) (m + 1) (by grind)]
        simpa [Nat.add_sub_cancel, two_mul] using
          (add_le_add (Nat.choose_le_centralBinom m (m + 1))
            (Nat.choose_le_centralBinom (m + 1) (m + 1)))
      rw [pow_succ, two_pow_two_mul, mul_comm (4 ^ (m + 1) : ℝ) 2]
      apply le_trans (b := (2 * Nat.centralBinom (m + 1) : ℝ) /
        (2 * 4 ^ (m + 1)))
      · exact (div_le_div_iff_of_pos_right
          (by positivity : (0 : ℝ) < 2 * 4 ^ (m + 1))).mpr <| by
            exact_mod_cast hchoose
      · field_simp
        rfl

/-- Beyond an explicit dimension the middle layer occupies less than any prescribed positive
proportion of the Boolean cube. -/
lemma middleBinomial_lt {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 2 * ⌈1 / δ ^ 2⌉₊ ≤ n) :
    (n.choose (n / 2) : ℝ) < δ * 2 ^ n := by
  have hMn : ⌈1 / δ ^ 2⌉₊ ≤ n / 2 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by grind)
  have hsq : 1 / δ ^ 2 < 3 * ((n / 2 : ℕ) : ℝ) + 1 := by
    have hceil : 1 / δ ^ 2 ≤ ((n / 2 : ℕ) : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hMn)
    linarith [(Nat.cast_nonneg (n / 2) : (0 : ℝ) ≤ ((n / 2 : ℕ) : ℝ))]
  apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)).mp
  apply (middleBinomial_ratio_le_central n).trans_lt
  apply (centralBinom_ratio_le_inv_sqrt (n / 2)).trans_lt
  rw [inv_lt_comm₀ (Real.sqrt_pos.2 (by positivity)) hδ]
  apply Real.lt_sqrt_of_sq_lt
  rwa [inv_pow, ← one_div]

/-- Density Hales--Jewett for the binary alphabet, beyond an explicit dimension. -/
lemma exists_line_of_binary_density {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 2 * ⌈1 / δ ^ 2⌉₊ ≤ n)
    {A : Finset (Fin n → Fin 2)} (hA : δ * (2 : ℝ) ^ n ≤ #A) :
    ∃ l : Combinatorics.Line (Fin 2) (Fin n), ∀ a, l a ∈ A := by
  by_contra hline
  have hB : IsAntichain (· ⊆ ·) (A.image binarySupport : Set (Finset (Fin n))) := by
    intro s hs t ht hst hsub
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hs
    obtain ⟨y, hy, rfl⟩ := mem_image.mp ht
    obtain ⟨l, rfl, rfl⟩ :=
      (binary_line_iff_ssubset x y).2 (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hst⟩)
    exact hline ⟨l, Fin.forall_fin_two.2 ⟨hx, hy⟩⟩
  have hcard : #A ≤ n.choose (n / 2) := by
    rw [← card_image_of_injective A binarySupport_injective]
    simpa using hB.sperner
  exact (not_lt_of_ge (hA.trans <| by exact_mod_cast hcard)) (middleBinomial_lt hδ hn)

/-- The explicit bound for the binary alphabet. -/
lemma isDHJBound_two : IsDHJBound 2 fun δ ↦ 2 * ⌈1 / δ ^ 2⌉₊ :=
  fun δ hδ n hn A hA ↦ exists_line_of_binary_density hδ hn (by exact_mod_cast hA)

/-- The coordinate subspace obtained by fixing every coordinate after the first `m`. -/
def prefixCoordinateSubspace {α : Type*} {m n : ℕ} (hmn : m ≤ n)
    (y : Fin (n - m) → α) : Combinatorics.Subspace (Fin m) α (Fin n) where
  idxFun i := ((Subspace.cutEquiv (Nat.add_sub_of_le hmn)).symm i).elim Sum.inr (Sum.inl ∘ y)
  proper e := ⟨Subspace.cutEquiv (Nat.add_sub_of_le hmn) (Sum.inl e), by simp⟩

@[simp]
lemma prefixCoordinateSubspace_apply {α : Type*} {m n : ℕ} (hmn : m ≤ n)
    (y : Fin (n - m) → α) (x : Fin m → α) :
    prefixCoordinateSubspace hmn y x =
      Sum.elim x y ∘ (Subspace.cutEquiv (Nat.add_sub_of_le hmn)).symm := by
  funext i
  cases h : (Subspace.cutEquiv (Nat.add_sub_of_le hmn)).symm i <;>
    simp [prefixCoordinateSubspace, Combinatorics.Subspace.coe_apply, h]

/-- A coordinate subspace of any prescribed smaller dimension has relative density at least the
ambient density. -/
lemma exists_density_preserving_subspace_of_le {k m n : ℕ} (hmn : m ≤ n)
    (A : Finset (Fin n → Fin (k + 1))) :
    ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n),
      (A.dens : ℝ) ≤ (Subspace.relativeDensity V A : ℝ) := by
  let e := (Equiv.sumComm _ _).trans (Subspace.cutEquiv (Nat.add_sub_of_le hmn))
  obtain ⟨y, -, hy⟩ := exists_le_of_le_expect
    (f := fun y ↦ ((fiber (Subspace.splitWords e A) y).dens : ℝ)) univ_nonempty
    (by rw [average_density_fiber, Subspace.dens_splitWords])
  refine ⟨prefixCoordinateSubspace hmn y, hy.trans_eq ?_⟩
  congr 2
  ext x
  simp [e, ← Function.comp_assoc, Sum.elim_swap]

/-- One stage of the schedule: a subspace of dimension `d j` and relative density at least
`δ + j * (γ / 2)` gives a line or a subspace of dimension `d (j + 1)` and relative density at
least `δ + (j + 1) * (γ / 2)`, where `γ` is the increment at density `δ`. -/
lemma density_increment_chain_step {k R n j : ℕ} (hk : 2 ≤ k) {F : ℝ → ℕ}
    (hF : IsDHJBound k F) {δ : ℝ} (hδ : 0 < δ)
    {d : ℕ → ℕ} (hd : ∀ t, t ≤ R → 1 ≤ d t)
    (hstep : ∀ t, t < R → incrementBound k F (d (t + 1)) δ ≤ d t)
    (hj : j < R) {A : Finset (Fin n → Fin (k + 1))}
    {V : Combinatorics.Subspace (Fin (d j)) (Fin (k + 1)) (Fin n)}
    (hV : δ + (j : ℝ) * (Parameters.γ k (F (δ / 4)) δ / 2) ≤
      (Subspace.relativeDensity V A : ℝ)) :
    (∃ l : Combinatorics.Line (Fin (k + 1)) (Fin n), ∀ a, l a ∈ A) ∨
      ∃ W : Combinatorics.Subspace (Fin (d (j + 1))) (Fin (k + 1)) (Fin n),
        δ + ((j + 1 : ℕ) : ℝ) * (Parameters.γ k (F (δ / 4)) δ / 2) ≤
          (Subspace.relativeDensity W A : ℝ) := by
  have hγ := Parameters.γ_pos hk (F (δ / 4)) hδ
  have hδρ : δ ≤ δ + (j : ℝ) * (Parameters.γ k (F (δ / 4)) δ / 2) :=
    le_add_of_nonneg_right (by positivity)
  obtain ⟨l, hl⟩ | ⟨U, hU⟩ := density_increment hk hF
    (hd (j + 1) (Nat.succ_le_of_lt hj)) hδ hδρ
    (hV.trans (by exact_mod_cast dens_le_one (s := pullback V A))) (hstep j hj)
    (A := pullback V A) (by simpa [Subspace.relativeDensity, pullback] using hV)
  · left
    use Subspace.mapLine V l
    intro a
    simpa [Subspace.mapLine_apply, pullback] using hl a
  · right
    use Subspace.compose V U
    rw [Subspace.relativeDensity_compose]
    push_cast
    linarith

/-- Iterating the one-step lemma along the schedule either finds a line or reaches the last
scheduled subspace with the accumulated density lower bound. -/
lemma line_or_density_increment_chain {k R n : ℕ} (hk : 2 ≤ k) {F : ℝ → ℕ}
    (hF : IsDHJBound k F) {δ : ℝ} (hδ : 0 < δ)
    {d : ℕ → ℕ} (hd : ∀ j, j ≤ R → 1 ≤ d j)
    (hstep : ∀ j, j < R → incrementBound k F (d (j + 1)) δ ≤ d j)
    {A : Finset (Fin n → Fin (k + 1))}
    {V₀ : Combinatorics.Subspace (Fin (d 0)) (Fin (k + 1)) (Fin n)}
    (hV₀ : δ ≤ (Subspace.relativeDensity V₀ A : ℝ)) :
    (∃ l : Combinatorics.Line (Fin (k + 1)) (Fin n), ∀ a, l a ∈ A) ∨
      ∃ V : Combinatorics.Subspace (Fin (d R)) (Fin (k + 1)) (Fin n),
        δ + (R : ℝ) * (Parameters.γ k (F (δ / 4)) δ / 2) ≤
          (Subspace.relativeDensity V A : ℝ) := by
  suffices ∀ j, j ≤ R →
      (∃ l : Combinatorics.Line (Fin (k + 1)) (Fin n), ∀ a, l a ∈ A) ∨
        ∃ V : Combinatorics.Subspace (Fin (d j)) (Fin (k + 1)) (Fin n),
          δ + (j : ℝ) * (Parameters.γ k (F (δ / 4)) δ / 2) ≤
            (Subspace.relativeDensity V A : ℝ) by
    exact this R le_rfl
  intro j hj
  induction j with
  | zero =>
      right
      exact ⟨V₀, by simpa using hV₀⟩
  | succ j ih =>
      obtain hline | ⟨V, hV⟩ := ih (Nat.le_of_succ_le hj)
      · left
        exact hline
      · exact density_increment_chain_step hk hF hδ hd hstep (Nat.lt_of_succ_le hj) hV

/-- Along a schedule of dimensions, a family of density at least `δ` contains a line or
`δ + R * (γ / 2) ≤ 1`, where `γ` is the increment at density `δ`.

Each increment is applied to the pullback of the family to the current subspace, and the subspaces
are composed. A line in a parameter cube gives a line of the family. Otherwise the relative
density rises by at least `γ / 2` per stage, and it is at most one. -/
lemma line_or_iterated_density_le_one {k R n : ℕ} (hk : 2 ≤ k) {F : ℝ → ℕ}
    (hF : IsDHJBound k F) {δ : ℝ} (hδ : 0 < δ) {d : ℕ → ℕ}
    (hd : ∀ j, j ≤ R → 1 ≤ d j)
    (hstep : ∀ j, j < R → incrementBound k F (d (j + 1)) δ ≤ d j)
    (hn : d 0 ≤ n) {A : Finset (Fin n → Fin (k + 1))} (hA : δ ≤ (A.dens : ℝ)) :
    (∃ l : Combinatorics.Line (Fin (k + 1)) (Fin n), ∀ a, l a ∈ A) ∨
      δ + (R : ℝ) * (Parameters.γ k (F (δ / 4)) δ / 2) ≤ 1 := by
  obtain ⟨V₀, hV₀⟩ := exists_density_preserving_subspace_of_le hn A
  obtain hline | ⟨V, hV⟩ := line_or_density_increment_chain hk hF hδ hd hstep (hA.trans hV₀)
  · left
    exact hline
  · right
    exact hV.trans (mod_cast dens_le_one (s := pullback V A))

/-- Every iterate of `max 1 ∘ f` from `1` is at least one. -/
lemma one_le_iterate_max_one (f : ℕ → ℕ) (t : ℕ) : 1 ≤ (fun d ↦ max 1 (f d))^[t] 1 := by
  cases t with
  | zero => rfl
  | succ t =>
    rw [Function.iterate_succ_apply']
    exact le_max_left _ _

/-- Along the backward schedule `j ↦ (max 1 ∘ f)^[R - j] 1`, each dimension bounds `f` of the
next. -/
lemma le_iterate_max_one_sub (f : ℕ → ℕ) {R j : ℕ} (hj : j < R) :
    f ((fun d ↦ max 1 (f d))^[R - (j + 1)] 1) ≤ (fun d ↦ max 1 (f d))^[R - j] 1 := by
  rw [(by omega : R - j = R - (j + 1) + 1), Function.iterate_succ_apply']
  exact le_max_right _ _

/-- The density Hales--Jewett bound for `k + 1` letters obtained from a bound `F` for `k` letters:
one density increment for each of the `⌈2 / γ⌉ + 1` stages, with the dimensions chosen backwards
from dimension one. -/
noncomputable def stepBound (k : ℕ) (F : ℝ → ℕ) (δ : ℝ) : ℕ :=
  (fun d ↦ max 1 (incrementBound k F d δ))^[⌈2 / Parameters.γ k (F (δ / 4)) δ⌉₊ + 1] 1

/-- A bound for `k` letters gives the bound `stepBound k F` for `k + 1` letters: run the density
increment along the backward schedule of dimensions until the density would exceed one. -/
lemma IsDHJBound.step {k : ℕ} (hk : 2 ≤ k) {F : ℝ → ℕ} (hF : IsDHJBound k F) :
    IsDHJBound (k + 1) (stepBound k F) := by
  intro δ hδ n hn A hA
  let R := ⌈2 / Parameters.γ k (F (δ / 4)) δ⌉₊ + 1
  refine (line_or_iterated_density_le_one hk hF hδ (R := R)
    (d := fun j ↦ (fun d ↦ max 1 (incrementBound k F d δ))^[R - j] 1)
    (fun _ _ ↦ one_le_iterate_max_one _ _)
    (fun _ ↦ le_iterate_max_one_sub (fun d ↦ incrementBound k F d δ)) hn
    (Subspace.density_le_of_card_le (Nat.zero_lt_succ k) (mod_cast hA))).resolve_right ?_
  intro h
  have hγ := Parameters.γ_pos hk (F (δ / 4)) hδ
  have hceil := (div_le_iff₀ hγ).1 (Nat.le_ceil (2 / Parameters.γ k (F (δ / 4)) δ))
  simp only [R, Nat.cast_add_one] at h
  nlinarith

end DensityHalesJewett
end

/-! # ShelahHalesJewett.Ackermann -/

section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/

/-!
# Shelah's bound is below the fifth level of the Ackermann function

The recursion `Combinatorics.Subspace.insensitiveBound` replaces `r` colors by `r ^ k` colors, so
after `j` steps the number of colors is `r ^ k ^ j`. Each step adds a term that is doubly
exponential in the earlier ones, so `insensitiveBound k n r` is at most `ack 4` at a linear
function of `n`. Shelah's bound applies `insensitiveBound` once for each letter, so it is below
`ack 5` at a linear function of the number of letters and of colors.

## Main results

* `Combinatorics.Subspace.insensitiveBound_le_ack`:
  `insensitiveBound k n r ≤ ack 4 (5 * n + k + r + 2)`.
* `Combinatorics.Line.shelahBound_lt_ack`: `shelahBound k r < ack 5 (2 * k + r)`.
* `Combinatorics.Line.exists_mono_of_ack_le`: the Hales--Jewett theorem in every dimension at
  least `ack 5 (2 * k + r)`, for `k` letters and `r` colors.
-/


namespace Combinatorics

private lemma pow_le_two_pow_ack_three {b x : ℕ} (hx : b ≤ x) : b ^ x ≤ 2 ^ ack 3 x := by
  apply (Nat.pow_le_pow_left (hx.trans Nat.lt_two_pow_self.le) x).trans
  rw [← pow_mul, ← sq]
  apply Nat.pow_le_pow_right two_pos
  exact (Nat.pow_le_pow_left (by grind [ack_zero]) 2).trans (ack_add_one_sq_lt_ack_add_three 0 x)

private lemma add_pow_le_ack_three {b x : ℕ} (hx : b ≤ x) : x + b ^ x ≤ ack 3 (ack 3 x) := by
  grind [pow_le_two_pow_ack_three hx, ack_three (ack 3 x), Nat.lt_two_pow_self (n := ack 3 x),
    lt_ack_right 3 x]

private lemma add_pow_pow_le_ack_four {b m : ℕ} (hb : 2 ≤ b) (hm : b ≤ ack 4 m) :
    ack 4 m + b ^ b ^ ack 4 m ≤ ack 4 (m + 4) := by
  rw [ack_succ_succ, ack_succ_succ, ack_succ_succ, ack_succ_succ]
  apply (ack_mono_right 3 (ack_mono_right 3 (add_pow_le_ack_three hm))).trans'
  apply (add_pow_le_ack_three (b := b) (x := ack 4 m + b ^ ack 4 m) (by grind)).trans'
  gcongr ?_ + b ^ ?_ <;> grind

namespace Subspace

private lemma insensitiveBound_pow_add_le_ack (k r i j : ℕ) :
    insensitiveBound k i (r ^ k ^ j) + j + i ≤ ack 4 (5 * i + j + k + r + 2) := by
  induction i generalizing j with
  | zero => grind [insensitiveBound, lt_ack_right 4 (5 * 0 + j + k + r + 2)]
  | succ i ih =>
    rw [insensitiveBound, ← pow_mul r, ← pow_succ, ← pow_mul, ← pow_add,
      (by grind : 5 * (i + 1) + j + k + r + 2 = 5 * i + (j + 1) + k + r + 2 + 4)]
    have h : r ^ k ^ (j + insensitiveBound k i (r ^ k ^ (j + 1))) ≤
        (k + r + 2) ^ (k + r + 2) ^ ack 4 (5 * i + (j + 1) + k + r + 2) := by
      gcongr <;> grind
    grind [add_pow_pow_le_ack_four (b := k + r + 2) (m := 5 * i + (j + 1) + k + r + 2) (by grind)
      (by grind [lt_ack_right 4 (5 * i + (j + 1) + k + r + 2)])]

/-- The dimension `insensitiveBound k n r` is at most the fourth level of the Ackermann function
at a linear function of `n`. -/
theorem insensitiveBound_le_ack (k n r : ℕ) :
    insensitiveBound k n r ≤ ack 4 (5 * n + k + r + 2) := by
  grind [insensitiveBound_pow_add_le_ack k r n 0]

end Subspace

namespace Line

private lemma shelahBound_succ_le_ack (j r : ℕ) : shelahBound (j + 1) r ≤ ack 5 (2 * j + r) := by
  induction j with
  | zero => grind [shelahBound, ack_pos 5 r]
  | succ j ih =>
    rw [shelahBound, (by grind : 2 * (j + 1) + r = 2 * j + r + 1 + 1), ack_succ_succ,
      ack_succ_succ]
    apply (Subspace.insensitiveBound_le_ack _ _ _).trans
    apply ack_mono_right 4
    grind [add_lt_ack 5 (2 * j + r), ack_three (ack 5 (2 * j + r)),
      Nat.lt_two_pow_self (n := ack 5 (2 * j + r)),
      ack_le_ack (by grind : 3 ≤ 4) (le_refl (ack 5 (2 * j + r)))]

/-- Shelah's bound is below the fifth level of the Ackermann function. -/
theorem shelahBound_lt_ack (k r : ℕ) : shelahBound k r < ack 5 (2 * k + r) := by
  rcases k with _ | j
  · grind [shelahBound, one_lt_ack_succ_left 4 r]
  · exact (shelahBound_succ_le_ack j r).trans_lt (ack_strictMono_right 5 (by grind))

variable {α κ ι : Type*} [Fintype α] [Fintype κ] [Fintype ι]

/-- The **Hales--Jewett theorem** with the Ackermann function as the bound: over a nonempty
alphabet `α`, every coloring of the words indexed by `ι` has a monochromatic line if `card ι` is
at least `ack 5 (2 * card α + card κ)`. -/
theorem exists_mono_of_ack_le [Nonempty α]
    (h : ack 5 (2 * Fintype.card α + Fintype.card κ) ≤ Fintype.card ι) (C : (ι → α) → κ) :
    ∃ l : Line α ι, l.IsMono C :=
  exists_mono_of_shelahBound_le ((shelahBound_lt_ack _ _).le.trans h) C

end Line

end Combinatorics
end

/-! # DensityHalesJewett.Ackermann -/

section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/

/-!
# Density Hales--Jewett with the Ackermann function as the bound

Density Hales--Jewett holds for `k ≥ 2` letters in every dimension at least
`ack (4 * k) (k + ⌈1 / δ⌉₊)`: this is `DensityHalesJewett.isDHJBound_ack`. The proof is the
induction on `k`, with `isDHJBound_two` as the base case and `IsDHJBound.step` as the step,
together with a bound for the dimensions that the step produces.

Shelah's bound for the Hales--Jewett numbers is below `ack 5`, by
`Combinatorics.Line.shelahBound_lt_ack`. Sums, products and powers are also below `ack 5`, so for
`M ≥ 5` an expression built from them is a fixed number of applications of `ack M` above its
arguments: `AckBounded M s c x` says that `x ≤ (ack M)^[c] s`. Iterating such an expression `t`
times is below `ack (M + 1)` at a multiple of `t`, by `iterate_le_ack`.

The Graham--Rothschild bound iterates Shelah's bound, so it is a fixed number of applications of
`ack 6` above its parameters. Passing from `k` to `k + 1` letters iterates the bound `F` for `k`
letters three times, one inside the other: in `Subspace.densityBound`, in
`IsInsensitive.intersectionTilingBound` and in `stepBound`. A fourth level turns the result into a
single application of `ack`, so the bound for `k + 2` letters is below `ack (4 * k + 5)`. The
levels are not optimized.

## Main results

* `DensityHalesJewett.isDHJBound_ack`: density Hales--Jewett for `k ≥ 2` letters in every
  dimension at least `ack (4 * k) (k + ⌈1 / δ⌉₊)`.
* `DensityHalesJewett.exists_isDHJDimension_ackBounded`: for `k + 2` letters, a dimension one
  application of `ack (4 * k + 5)` above a bound for `1 / δ`. The thresholds of Szemerédi's and
  Varnavides' theorems are bounded from this form.
-/


open Combinatorics Finset

namespace DensityHalesJewett

/-! ### Elementary functions and the Ackermann function -/

private lemma add_le_ack (a b : ℕ) : a + b ≤ ack 2 (max a b) := by
  rw [ack_two]
  omega

private lemma sq_add_three_le (m : ℕ) : m * m + 3 ≤ 2 ^ (m + 3) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [pow_succ]
    nlinarith

private lemma mul_le_ack (a b : ℕ) : a * b ≤ ack 3 (max a b) := by
  rw [ack_three]
  have h := sq_add_three_le (max a b)
  have h' : a * b ≤ max a b * max a b := Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)
  omega

private lemma two_pow_le_ack (x : ℕ) : 2 ^ x ≤ ack 3 x := by
  rw [ack_three, pow_add]
  have : 1 ≤ 2 ^ x := Nat.one_le_two_pow
  omega

private lemma pow_le_ack (a b : ℕ) : a ^ b ≤ ack 5 (max a b) :=
  calc a ^ b ≤ (2 ^ a) ^ b := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le b
    _ = 2 ^ (a * b) := (pow_mul 2 a b).symm
    _ ≤ ack 3 (a * b) := two_pow_le_ack _
    _ ≤ ack 3 (ack 3 (max a b)) := ack_mono_right _ (mul_le_ack a b)
    _ ≤ ack 5 (max a b) := (ack_ack_lt_ack_max_add_two 3 3 _).le

private lemma ack_four_one : ack 4 1 = 65533 := by
  have h1 : ack 4 1 = ack 3 (ack 4 0) := ack_succ_succ 3 0
  have h2 : ack 4 0 = ack 3 1 := ack_succ_zero 3
  rw [h1, h2, ack_three, ack_three]
  norm_num

private lemma add_le_ack_four {c s : ℕ} (hc : c ≤ 65532) (hs : 1 ≤ s) : c + s ≤ ack 4 s := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hs
  have h := (ack_strictMono_right 4).add_le_nat t 1
  rw [ack_four_one] at h
  omega

private lemma ack_add_le {M c s : ℕ} (hM : 2 ≤ M) (hc : c ≤ 65532) (hs : 1 ≤ s) :
    ack (M + 1) (c + s) ≤ ack (M + 3) s :=
  calc ack (M + 1) (c + s) ≤ ack (M + 1) (ack (M + 2) s) :=
        ack_mono_right _ ((add_le_ack_four hc hs).trans (ack_mono_left s (by omega)))
    _ = ack (M + 2) (s + 1) := (ack_succ_succ (M + 1) s).symm
    _ ≤ ack (M + 3) s := ack_succ_right_le_ack_succ_left (M + 2) s

private lemma ack_ack_add_le {M c s : ℕ} (hM : 2 ≤ M) (hc : c ≤ 65532) (hs : 1 ≤ s) :
    ack (M + 3) (ack (M + 1) (c + s)) ≤ ack (M + 4) s := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hs
  calc ack (M + 3) (ack (M + 1) (c + (t + 1))) ≤ ack (M + 3) (ack (M + 3) (t + 1)) :=
        ack_mono_right _ (ack_add_le hM hc hs)
    _ ≤ ack (M + 3) (ack (M + 4) t) :=
        ack_mono_right _ (ack_succ_right_le_ack_succ_left (M + 3) t)
    _ = ack (M + 4) (t + 1) := (ack_succ_succ (M + 3) t).symm

private lemma le_iterate_ack (M c s : ℕ) : s ≤ (ack M)^[c] s := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (lt_ack_right _ _).le

private lemma iterate_ack_le (M t x : ℕ) : (ack M)^[t] x ≤ ack (M + 1) (t + x) := by
  induction t with
  | zero => simpa using (lt_ack_right _ _).le
  | succ t ih =>
    rw [Function.iterate_succ_apply', (by omega : t + 1 + x = t + x + 1), ack_succ_succ]
    exact ack_mono_right _ ih

private lemma iterate_add_le {f : ℕ → ℕ} (hf : StrictMono f) (t y q : ℕ) :
    f^[t] y + q ≤ f^[t] (y + q) := by
  induction t generalizing y with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    refine (ih (f y)).trans ((hf.iterate t).monotone ?_)
    simpa [add_comm] using hf.add_le_nat q y

/-- `x` is at most `c` applications of `ack M` above `s`. -/
def AckBounded (M s c x : ℕ) : Prop := x ≤ (ack M)^[c] s

namespace AckBounded

variable {M M' s s' c c' x y g : ℕ}

lemma of_le (h : x ≤ s) : AckBounded M s 0 x := h

lemma num (hM : 5 ≤ M) (x : ℕ) (h : x ≤ 65533 := by norm_num) : AckBounded M s 1 x := by
  change x ≤ ack M s
  exact (h.trans_eq ack_four_one.symm).trans
    ((ack_succ_zero 4).symm.le.trans (ack_le_ack hM (Nat.zero_le s)))

lemma mono (h : AckBounded M s c x) (hc : c ≤ c') : AckBounded M s c' x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hc
  rw [AckBounded, add_comm, Function.iterate_add_apply]
  exact h.trans (le_iterate_ack M d _)

lemma le (h : AckBounded M s c y) (hxy : x ≤ y) : AckBounded M s c x := hxy.trans h

lemma size (h : AckBounded M s c x) (hs : s ≤ s') : AckBounded M s' c x :=
  h.trans ((ack_mono_right M).iterate c hs)

lemma lift (h : AckBounded M s c x) (hM : M ≤ M') : AckBounded M' s c x :=
  h.trans (Monotone.iterate_le_of_le (ack_mono_right M) (fun y ↦ ack_mono_left y hM) c s)

lemma join (hx : AckBounded M s c x) (hy : AckBounded M s c' y) :
    AckBounded M s (max c c') (max x y) :=
  max_le (hx.mono (le_max_left _ _)) (hy.mono (le_max_right _ _))

lemma comp (hx : AckBounded M s c x) (hg : g ≤ M) (hy : y ≤ ack g x) :
    AckBounded M s (c + 1) y := by
  rw [AckBounded, Function.iterate_succ_apply']
  exact hy.trans (ack_le_ack hg hx)

lemma trans (hx : AckBounded M s c x) (hy : AckBounded M x c' y) :
    AckBounded M s (c' + c) y := by
  rw [AckBounded, Function.iterate_add_apply]
  exact le_trans hy ((ack_mono_right M).iterate c' hx)

lemma add (hx : AckBounded M s c x) (hM : 5 ≤ M) (hy : AckBounded M s c' y) :
    AckBounded M s (max c c' + 1) (x + y) :=
  (hx.join hy).comp (by omega) (add_le_ack x y)

lemma mul (hx : AckBounded M s c x) (hM : 5 ≤ M) (hy : AckBounded M s c' y) :
    AckBounded M s (max c c' + 1) (x * y) :=
  (hx.join hy).comp (by omega) (mul_le_ack x y)

lemma pow (hx : AckBounded M s c x) (hM : 5 ≤ M) (hy : AckBounded M s c' y) :
    AckBounded M s (max c c' + 1) (x ^ y) :=
  (hx.join hy).comp hM (pow_le_ack x y)

/-- A bounded number of applications of `ack M` is below `ack (M + 3)`. -/
lemma le_ack (h : AckBounded M s c x) (hM : 2 ≤ M) (hc : c ≤ 65532) (hs : 1 ≤ s) :
    x ≤ ack (M + 3) s :=
  (le_trans h (iterate_ack_le M c s)).trans (ack_add_le hM hc hs)

end AckBounded

open AckBounded

/-- Iterating a function that is `c` applications of `ack M` above its argument. -/
private lemma iterate_le_ack {f : ℕ → ℕ} {M σ c : ℕ} (hf : ∀ x, AckBounded M (max σ x) c (f x))
    (t x₀ : ℕ) : f^[t] x₀ ≤ ack (M + 1) (c * t + max σ x₀) := by
  refine le_trans ?_ (iterate_ack_le M _ _)
  induction t with
  | zero => exact le_max_right σ x₀
  | succ t ih =>
    rw [Function.iterate_succ_apply', Nat.mul_succ, add_comm (c * t) c,
      Function.iterate_add_apply]
    exact le_trans (hf _) ((ack_mono_right M).iterate c
      (max_le ((le_max_left σ x₀).trans (le_iterate_ack M _ _)) ih))

/-! ### The Graham--Rothschild bound -/

private lemma ackBounded_translatedCubeBound {s c n : ℕ} (hc : c ≤ s) (hn : n ≤ s) :
    AckBounded 5 s 7 (FiniteUnions.translatedCubeBound c n) := by
  have h1 : AckBounded 5 s _ (n + 1) := (of_le hn).add le_rfl (num le_rfl 1)
  have h2 : AckBounded 5 s _ (2 * 2 ^ (n + 1) + c) :=
    ((num le_rfl 2).mul le_rfl ((num le_rfl 2).pow le_rfl h1)).add le_rfl (of_le hc)
  exact ((h2.comp le_rfl (Line.shelahBound_lt_ack _ _).le).mul le_rfl h1).mono (by grind)

private lemma minCanonicalBound_eq (c t : ℕ) :
    FiniteUnions.minCanonicalBound c t = (FiniteUnions.translatedCubeBound c)^[t] 0 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [FiniteUnions.minCanonicalBound, ih, Function.iterate_succ_apply']

private lemma minCanonicalBound_le {s c : ℕ} (hc : c ≤ s) (t : ℕ) :
    FiniteUnions.minCanonicalBound c t ≤ ack 6 (7 * t + s) := by
  rw [minCanonicalBound_eq]
  simpa using iterate_le_ack (f := FiniteUnions.translatedCubeBound c) (σ := s)
    (fun x ↦ ackBounded_translatedCubeBound (hc.trans (le_max_left _ _)) (le_max_right _ _)) t 0

private lemma ackBounded_monochromaticUnionsBound {s c m : ℕ} (hc : c ≤ s) (hm : m ≤ s) :
    AckBounded 6 s 5 (FiniteUnions.monochromaticUnionsBound c m) := by
  obtain _ | m := m
  · exact of_le (Nat.zero_le s) |>.mono (Nat.zero_le 5)
  have h6 : 5 ≤ 6 := by norm_num
  have ht : AckBounded 6 s _ (7 * (m * c + 1) + s) :=
    ((num h6 7).mul h6 (((of_le ((Nat.le_succ m).trans hm)).mul h6 (of_le hc)).add h6
      (num h6 1))).add h6 (of_le le_rfl)
  exact (ht.comp le_rfl (minCanonicalBound_le hc _)).mono (by grind)

/-- One step of the recursion `Canonization.bound`. -/
private lemma ackBounded_canonizationStep {σ k c p : ℕ} (hk : k + 1 ≤ σ) (hc : c ≤ σ)
    (hp : p ≤ σ) (B s : ℕ) :
    AckBounded 5 (max σ (max B s)) 7 (B + Line.shelahBound k (c ^ (k + 1) ^ (p + B + s))) := by
  have hσ : σ ≤ max σ (max B s) := le_max_left _ _
  have hB : AckBounded 5 (max σ (max B s)) 0 B := of_le ((le_max_left _ _).trans (le_max_right _ _))
  have harg : AckBounded 5 (max σ (max B s)) _ (2 * k + c ^ (k + 1) ^ (p + B + s)) :=
    ((num le_rfl 2).mul le_rfl (of_le ((Nat.le_succ k).trans (hk.trans hσ)))).add le_rfl
      ((of_le (hc.trans hσ)).pow le_rfl ((of_le (hk.trans hσ)).pow le_rfl
        (((of_le (hp.trans hσ)).add le_rfl hB).add le_rfl
          (of_le ((le_max_right _ _).trans (le_max_right _ _))))))
  exact (hB.add le_rfl (harg.comp le_rfl (Line.shelahBound_lt_ack _ _).le)).mono (by grind)

private lemma canonizationBound_le_iterate {σ k c p : ℕ} (hk : k + 1 ≤ σ) (hc : c ≤ σ)
    (hp : p ≤ σ) (ℓ s : ℕ) : Canonization.bound k c ℓ p s ≤ (ack 5)^[7 * ℓ] (σ + s + ℓ) := by
  induction ℓ generalizing s with
  | zero => simp [Canonization.bound]
  | succ ℓ ih =>
    rw [Canonization.bound, Nat.mul_succ, add_comm (7 * ℓ) 7, Function.iterate_add_apply,
      (by omega : σ + s + (ℓ + 1) = σ + (s + 1) + ℓ)]
    refine le_trans (ackBounded_canonizationStep hk hc hp _ s)
      ((ack_mono_right 5).iterate 7 (max_le ?_ (max_le (ih _) ?_)))
    · exact (by omega : σ ≤ σ + (s + 1) + ℓ).trans (le_iterate_ack _ _ _)
    · exact (by omega : s ≤ σ + (s + 1) + ℓ).trans (le_iterate_ack _ _ _)

private lemma canonizationBound_le {σ k c p : ℕ} (hk : k + 1 ≤ σ) (hc : c ≤ σ) (hp : p ≤ σ)
    (ℓ s : ℕ) : Canonization.bound k c ℓ p s ≤ ack 6 (8 * ℓ + σ + s) :=
  (canonizationBound_le_iterate hk hc hp ℓ s).trans
    ((iterate_ack_le 5 _ _).trans (ack_mono_right 6 (by omega)))

/-- The Graham--Rothschild bound is eight applications of `ack 6` above its parameters. -/
private lemma ackBounded_grahamRothschildBound {s k r m : ℕ} (hk : k + 1 ≤ s) (hr : r ≤ s)
    (hm : m ≤ s) : AckBounded 6 s 8 (GrahamRothschild.bound k r m) := by
  have h6 : 5 ≤ 6 := by norm_num
  have harg : AckBounded 6 s _ (8 * FiniteUnions.monochromaticUnionsBound r m + s) :=
    ((num h6 8).mul h6 (ackBounded_monochromaticUnionsBound hr hm)).add h6 (of_le le_rfl)
  exact (harg.comp le_rfl (canonizationBound_le hk hr (Nat.zero_le _) _ 0)).mono (by grind)

/-! ### Natural bounds for the reciprocals of the real parameters -/

section Reciprocals

variable {k N n : ℕ} {δ : ℝ}

private lemma one_div_mul_le {a b A B : ℝ} (ha : 0 < a) (hb : 0 < b) (hA : 1 / a ≤ A)
    (hB : 1 / b ≤ B) : 1 / (a * b) ≤ A * B := by
  rw [← one_div_mul_one_div]
  exact mul_le_mul hA hB (by positivity) ((by positivity : (0 : ℝ) ≤ 1 / a).trans hA)

private lemma one_div_div_le {a c A : ℝ} (hc : 0 ≤ c) (hA : 1 / a ≤ A) :
    1 / (a / c) ≤ c * A := by
  rw [one_div_div, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left hA hc

private lemma one_div_sq_le {a A : ℝ} (ha : 0 < a) (hA : 1 / a ≤ A) : 1 / a ^ 2 ≤ A ^ 2 := by
  rw [← one_div_pow]
  exact pow_le_pow_left₀ (by positivity) hA 2

private lemma one_div_min_le {a b E : ℝ} (ha : 1 / a ≤ E) (hb : 1 / b ≤ E) : 1 / min a b ≤ E := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

private lemma floor_div_le {a E : ℕ} {ε : ℝ} (hE : 1 / ε ≤ E) : ⌊(a : ℝ) / ε⌋₊ ≤ a * E := by
  refine Nat.floor_le_of_le ?_
  rw [div_eq_mul_one_div, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg _)

lemma one_div_half_le (hn : 1 / δ ≤ n) : 1 / (δ / 2) ≤ ((2 * n : ℕ) : ℝ) := by
  exact_mod_cast one_div_div_le zero_le_two hn

private lemma one_div_quarter_le (hn : 1 / δ ≤ n) : 1 / (δ / 4) ≤ ((4 * n : ℕ) : ℝ) := by
  exact_mod_cast one_div_div_le zero_le_four hn

/-- `variableCutFibersBound` in terms of a natural bound for `1 / ε`. -/
private lemma variableCutFibersBound_le {a d E : ℕ} {ε : ℝ} (hE : 1 / ε ≤ E) :
    Subspace.variableCutFibersBound a d ε ≤ d * (a ^ d * E + 1 + 1) + 1 := by
  have h : ⌊(a : ℝ) ^ d / ε⌋₊ ≤ a ^ d * E := by exact_mod_cast floor_div_le (a := a ^ d) hE
  unfold Subspace.variableCutFibersBound
  gcongr

/-- A natural bound for `1 / θ`. -/
private def invθBound (k N n : ℕ) : ℕ := 4 * n * (k + 1) ^ (N + 1)

/-- A natural bound for `1 / η`. -/
private def invηBound (k N n : ℕ) : ℕ := 48 * n * invθBound k N n + 4 * invθBound k N n + 6 * n

/-- A natural bound for `1 / γ`. -/
private def invγBound (k N n : ℕ) : ℕ :=
  k * n * invηBound k N n ^ 2 + 2 * invηBound k N n ^ 2 + invηBound k N n

private lemma one_div_θ_le (hδ : 0 < δ) (hn : 1 / δ ≤ n) :
    1 / Parameters.θ k N δ ≤ invθBound k N n := by
  have hden : (((k + 1) ^ (N + 1) - k ^ (N + 1) : ℕ) : ℝ) ≤ (k + 1) ^ (N + 1) := by
    exact_mod_cast Nat.sub_le _ _
  have hnδ : 1 ≤ n * δ := by rwa [div_le_iff₀ hδ] at hn
  rw [Parameters.θ, one_div_div, invθBound, div_div_eq_mul_div, div_le_iff₀ hδ]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hnδ (by positivity : (0 : ℝ) ≤ 4 * (k + 1) ^ (N + 1))]

private lemma max_max_le_add_add {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    max x (max y z) ≤ x + y + z := by
  refine max_le ?_ (max_le ?_ ?_) <;> linarith

private lemma one_div_η_le (hδ : 0 < δ) (hn : 1 / δ ≤ n) :
    1 / Parameters.η k N δ ≤ invηBound k N n := by
  have hθ := one_div_θ_le (k := k) (N := N) hδ hn
  calc 1 / Parameters.η k N δ
      ≤ max (48 * ((n : ℝ) * invθBound k N n)) (max (4 * (invθBound k N n : ℝ)) (6 * n)) :=
        one_div_min_le (le_max_of_le_left (one_div_div_le (by norm_num)
          (one_div_mul_le hδ (Parameters.θ_pos k N hδ) hn hθ)))
          (one_div_min_le (le_max_of_le_right (le_max_of_le_left (one_div_div_le (by norm_num) hθ)))
            (le_max_of_le_right (le_max_of_le_right (one_div_div_le (by norm_num) hn))))
    _ ≤ 48 * ((n : ℝ) * invθBound k N n) + 4 * (invθBound k N n : ℝ) + 6 * n :=
        max_max_le_add_add (by positivity) (by positivity) (by positivity)
    _ = invηBound k N n := by
        unfold invηBound
        push_cast
        ring

private lemma one_div_γ_le (hδ : 0 < δ) (hn : 1 / δ ≤ n) :
    1 / Parameters.γ k N δ ≤ invγBound k N n := by
  have hη := one_div_η_le (k := k) (N := N) hδ hn
  have hη₀ := Parameters.η_pos k N hδ
  calc 1 / Parameters.γ k N δ
      ≤ max ((k : ℝ) * (n * (invηBound k N n : ℝ) ^ 2))
          (max (2 * (invηBound k N n : ℝ) ^ 2) (1 / 3 * invηBound k N n)) :=
        one_div_min_le (le_max_of_le_left (one_div_div_le k.cast_nonneg
          (one_div_mul_le hδ (by positivity) hn (one_div_sq_le hη₀ hη))))
          (one_div_min_le (le_max_of_le_right (le_max_of_le_left
            (one_div_div_le zero_le_two (one_div_sq_le hη₀ hη))))
            (le_max_of_le_right (le_max_of_le_right
              (one_div_mul_le (by norm_num) hη₀ (le_refl (1 / 3 : ℝ)) hη))))
    _ ≤ (k : ℝ) * (n * (invηBound k N n : ℝ) ^ 2) + 2 * (invηBound k N n : ℝ) ^ 2 +
          1 / 3 * invηBound k N n :=
        max_max_le_add_add (by positivity) (by positivity) (by positivity)
    _ ≤ invγBound k N n := by
        unfold invγBound
        push_cast
        linarith [(by positivity : (0 : ℝ) ≤ invηBound k N n)]

/-- The nested density of the recursion `Subspace.densityBound`. -/
private lemma one_div_nested_le {q : ℕ} (hδ : 0 < δ) (hn : 1 / δ ≤ n) (hq : 1 ≤ q) :
    0 < δ / (2 * (((k + 1) ^ q - k ^ q : ℕ) : ℝ)) ∧
      1 / (δ / (2 * (((k + 1) ^ q - k ^ q : ℕ) : ℝ))) ≤ ((2 * (k + 1) ^ q * n : ℕ) : ℝ) := by
  have hD : 0 < (k + 1) ^ q - k ^ q :=
    Nat.sub_pos_of_lt (Nat.pow_lt_pow_left k.lt_succ_self (by omega))
  refine ⟨div_pos hδ (mul_pos two_pos (Nat.cast_pos.2 hD)),
    (one_div_div_le (by positivity) hn).trans ?_⟩
  push_cast
  gcongr
  exact_mod_cast Nat.sub_le _ _

end Reciprocals

/-! ### The density increment -/

/-- `F` is below level `L` of the Ackermann function at `max (k + 2) n`, for every natural `n`
that bounds the reciprocal of the density. -/
private def AtLevel (k L : ℕ) (F : ℝ → ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ n : ℕ, 1 / δ ≤ n → F δ ≤ ack L (max (k + 2) n)

section Density

variable {k L M s σ n : ℕ} {F : ℝ → ℕ} {δ : ℝ}

private lemma AtLevel.ackBounded_half (hF : AtLevel k L F) (hM : 5 ≤ M) (hLM : L ≤ M)
    (hk : k + 2 ≤ s) (hn : n ≤ s) (hδ : 0 < δ) (hnδ : 1 / δ ≤ n) :
    AckBounded M s 3 (F (δ / 2)) :=
  (((of_le hk).join ((num hM 2).mul hM (of_le hn))).comp hLM
    (hF _ (by positivity) _ (one_div_half_le hnδ))).mono (by grind)

private lemma AtLevel.ackBounded_quarter (hF : AtLevel k L F) (hM : 5 ≤ M) (hLM : L ≤ M)
    (hk : k + 2 ≤ s) (hn : n ≤ s) (hδ : 0 < δ) (hnδ : 1 / δ ≤ n) :
    AckBounded M s 3 (F (δ / 4)) :=
  (((of_le hk).join ((num hM 4).mul hM (of_le hn))).comp hLM
    (hF _ (by positivity) _ (one_div_quarter_le hnδ))).mono (by grind)

/-- One step of the recursion `Subspace.densityBound`. -/
private lemma ackBounded_densityBound_step (hF : AtLevel k L F) (hL : 5 ≤ L) (hk : k + 2 ≤ σ)
    (hδ : 0 < δ) (hnδ : 1 / δ ≤ n) : AckBounded L (max σ n) 7
      (max σ (2 * (k + 1) ^ max 1 (F (δ / 2)) * n) + max 1 (F (δ / 2))) := by
  have hσ : σ ≤ max σ n := le_max_left _ _
  have hq : AckBounded L (max σ n) _ (max 1 (F (δ / 2))) :=
    (num hL 1).join (hF.ackBounded_half hL le_rfl (hk.trans hσ) (le_max_right _ _) hδ hnδ)
  exact (((of_le hσ).join (((num hL 2).mul hL
    ((of_le ((by omega : k + 1 ≤ σ).trans hσ)).pow hL hq)).mul hL
      (of_le (le_max_right _ _)))).add hL hq).mono (by grind)

private lemma densityBound_succ_le (hF : AtLevel k L F) (hL : 5 ≤ L) (hk : k + 2 ≤ σ) (m : ℕ)
    (hδ : 0 < δ) (hnδ : 1 / δ ≤ n) :
    Subspace.densityBound k F (m + 1) δ ≤ (ack L)^[7 * m + 1] (max σ n) := by
  induction m generalizing δ n with
  | zero => exact (hF δ hδ n hnδ).trans (ack_mono_right L (max_le_max_right n hk))
  | succ m ih =>
    rw [Subspace.densityBound_succ k F (by omega : 1 ≤ m + 1)]
    obtain ⟨hδ', hnδ'⟩ := one_div_nested_le (k := k) hδ hnδ (le_max_left 1 (F (δ / 2)))
    calc _ ≤ (ack L)^[7 * m + 1] (max σ (2 * (k + 1) ^ max 1 (F (δ / 2)) * n)) +
            max 1 (F (δ / 2)) :=
          Nat.add_le_add_right (ih hδ' hnδ') _
      _ ≤ (ack L)^[7 * m + 1]
            (max σ (2 * (k + 1) ^ max 1 (F (δ / 2)) * n) + max 1 (F (δ / 2))) :=
          iterate_add_le (ack_strictMono_right L) _ _ _
      _ ≤ (ack L)^[7 * m + 1] ((ack L)^[7] (max σ n)) :=
          (ack_mono_right L).iterate _ (ackBounded_densityBound_step hF hL hk hδ hnδ)
      _ = (ack L)^[7 * (m + 1) + 1] (max σ n) := by
          rw [← Function.iterate_add_apply]
          congr 1

private lemma densityBound_le (hF : AtLevel k L F) (hL : 5 ≤ L) (hk : k + 2 ≤ σ) (m : ℕ)
    (hδ : 0 < δ) (hnδ : 1 / δ ≤ n) :
    Subspace.densityBound k F m δ ≤ ack (L + 1) (7 * m + max σ n) := by
  cases m with
  | zero => exact Nat.zero_le _
  | succ m =>
    exact (densityBound_succ_le hF hL hk m hδ hnδ).trans
      ((iterate_ack_le L _ _).trans (ack_mono_right _ (by omega)))

private lemma ackBounded_restrictAlphabetBound (hF : AtLevel k L F) (hL : 5 ≤ L) (hk : k + 2 ≤ σ)
    (m : ℕ) (hδ : 0 < δ) (hnδ : 1 / δ ≤ n) :
    AckBounded (L + 1) (max σ (max m n)) 10 (Subspace.restrictAlphabetBound k F m δ) := by
  have hL' : 5 ≤ L + 1 := by omega
  have hσ : σ ≤ max σ (max m n) := le_max_left _ _
  have h2n : AckBounded (L + 1) (max σ (max m n)) _ (2 * n) :=
    (num hL' 2).mul hL' (of_le ((le_max_right _ _).trans (le_max_right _ _)))
  have hd : AckBounded (L + 1) (max σ (max m n)) _
      (max 1 (Subspace.densityBound k F m (δ / 2))) :=
    (num hL' 1).join ((((num hL' 7).mul hL'
      (of_le ((le_max_left _ _).trans (le_max_right _ _)))).add hL' ((of_le hσ).join h2n)).comp
        le_rfl
        (densityBound_le hF hL hk m (by positivity) (one_div_half_le hnδ)))
  exact ((((hd.mul hL' (((((of_le ((by omega : k + 1 ≤ σ).trans hσ)).pow hL' hd).mul hL'
    h2n).add hL' (num hL' 1)).add hL' (num hL' 1))).add hL' (num hL' 1))).le
      (variableCutFibersBound_le (one_div_half_le hnδ))).mono (by grind)

private lemma ackBounded_tilingBound (hF : AtLevel k L F) (hL : 5 ≤ L) (hk : k + 2 ≤ σ) (m : ℕ)
    {β : ℝ} {E : ℕ} (hβ : 0 < β) (hE : 1 / β ≤ E) :
    AckBounded (L + 1) (max σ (max m E)) 14 (IsInsensitive.tilingBound k F m β) := by
  have hL' : 5 ≤ L + 1 := by omega
  have hσ : σ ≤ max σ (max m E) := le_max_left _ _
  have hb : AckBounded (L + 1) (max σ (max m E)) _
      (max m (Subspace.restrictAlphabetBound k F m β)) :=
    (of_le ((le_max_left _ _).trans (le_max_right _ _))).join
      (ackBounded_restrictAlphabetBound hF hL hk m hβ hE)
  have hfloor : ⌊((k : ℝ) + 1) ^ max m (Subspace.restrictAlphabetBound k F m β) / β⌋₊ ≤
      (k + 1) ^ max m (Subspace.restrictAlphabetBound k F m β) * E := by
    exact_mod_cast floor_div_le (a := (k + 1) ^ max m (Subspace.restrictAlphabetBound k F m β)) hE
  exact ((((((of_le ((by omega : k + 1 ≤ σ).trans hσ)).pow hL' hb).mul hL'
    (of_le ((le_max_right _ _).trans (le_max_right _ _)))).add hL' (num hL' 1)).mul hL' hb).le
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right hfloor 1))).mono (by grind)

private lemma intersectionTilingBound_succ_le (r m : ℕ) (β : ℝ) :
    IsInsensitive.intersectionTilingBound k F (r + 1) m β ≤
      (fun x ↦ max 1 (IsInsensitive.tilingBound k F x β))^[r + 1] m := by
  induction r generalizing m with
  | zero => exact le_max_right _ _
  | succ r ih =>
    rw [IsInsensitive.intersectionTilingBound, Function.iterate_succ_apply]
    exact ih _

private lemma intersectionTilingBound_le (hF : AtLevel k L F) (hL : 5 ≤ L) (hk : k + 2 ≤ σ)
    (r m : ℕ) {β : ℝ} {E : ℕ} (hβ : 0 < β) (hE : 1 / β ≤ E) :
    IsInsensitive.intersectionTilingBound k F r m β ≤
      ack (L + 2) (14 * r + max (max σ E) m) := by
  cases r with
  | zero => exact Nat.zero_le _
  | succ r =>
    exact (intersectionTilingBound_succ_le r m β).trans (iterate_le_ack (fun x ↦
      (((num (by omega) 1).join (ackBounded_tilingBound hF hL hk x hβ hE)).mono
        (by grind)).size (by omega)) (r + 1) m)

private lemma ackBounded_invηBound (hF : AtLevel k L F) (hM : 5 ≤ M) (hLM : L ≤ M) (hk : k + 2 ≤ s)
    (hn : n ≤ s) (hδ : 0 < δ) (hnδ : 1 / δ ≤ n) :
    AckBounded M s 9 (invηBound k (F (δ / 4)) n) := by
  have hθ : AckBounded M s _ (invθBound k (F (δ / 4)) n) :=
    ((num hM 4).mul hM (of_le hn)).mul hM ((of_le (by omega : k + 1 ≤ s)).pow hM
      ((hF.ackBounded_quarter hM hLM hk hn hδ hnδ).add hM (num hM 1)))
  exact (((((num hM 48).mul hM (of_le hn)).mul hM hθ).add hM ((num hM 4).mul hM hθ)).add hM
    ((num hM 6).mul hM (of_le hn))).mono (by grind)

private lemma ackBounded_invγBound (hF : AtLevel k L F) (hM : 5 ≤ M) (hLM : L ≤ M) (hk : k + 2 ≤ s)
    (hn : n ≤ s) (hδ : 0 < δ) (hnδ : 1 / δ ≤ n) :
    AckBounded M s 13 (invγBound k (F (δ / 4)) n) := by
  have hη := ackBounded_invηBound hF hM hLM hk hn hδ hnδ
  have hsq : AckBounded M s _ (invηBound k (F (δ / 4)) n ^ 2) := hη.pow hM (num hM 2)
  exact (((((of_le (by omega : k ≤ s)).mul hM (of_le hn)).mul hM hsq).add hM
    ((num hM 2).mul hM hsq)).add hM hη).mono (by grind)

private lemma ackBounded_workingDimension (hF : AtLevel k L F) (hL : 5 ≤ L) (hk2 : 2 ≤ k)
    (hk : k + 2 ≤ s) (d : ℕ) (hn : n ≤ s) (hδ : 0 < δ) (hnδ : 1 / δ ≤ n) :
    AckBounded (L + 2) (max s d) 17 (workingDimension k F d δ) := by
  have hM : 5 ≤ L + 2 := by omega
  have hs : s ≤ max s d := le_max_left _ _
  have hkS : AckBounded (L + 2) (max s d) 0 k := of_le (by omega)
  have hγ := Parameters.γ_pos hk2 (F (δ / 4)) hδ
  have hceil : ⌈(k : ℝ) / Parameters.η k (F (δ / 4)) δ⌉₊ ≤ k * invηBound k (F (δ / 4)) n := by
    rw [Nat.ceil_le, ← one_div_div]
    exact_mod_cast one_div_div_le k.cast_nonneg (one_div_η_le hδ hnδ)
  have hβ : 1 / (Parameters.γ k (F (δ / 4)) δ ^ 2 / (4 * (k : ℝ))) ≤
      ((4 * k * invγBound k (F (δ / 4)) n ^ 2 : ℕ) : ℝ) := by
    push_cast
    exact one_div_div_le (by positivity) (one_div_sq_le hγ (one_div_γ_le hδ hnδ))
  have harg : AckBounded (L + 2) (max s d) _
      (14 * k + max (max (max s d) (4 * k * invγBound k (F (δ / 4)) n ^ 2)) d) :=
    ((num hM 14).mul hM hkS).add hM (((of_le le_rfl).join (((num hM 4).mul hM hkS).mul hM
      ((ackBounded_invγBound hF hM (by omega) (hk.trans hs) (hn.trans hs) hδ hnδ).pow hM
        (num hM 2)))).join (of_le (le_max_right s d)))
  exact (((num hM 1).join ((hkS.mul hM (ackBounded_invηBound hF hM (by omega) (hk.trans hs)
    (hn.trans hs) hδ hnδ)).le hceil)).join (harg.comp le_rfl
      (intersectionTilingBound_le hF hL (hk.trans hs) k d (by positivity) hβ))).mono (by grind)

private lemma ackBounded_incrementBound (hF : AtLevel k L F) (hL : 5 ≤ L) (hk2 : 2 ≤ k)
    (hk : k + 2 ≤ s) (d : ℕ) (hn : n ≤ s) (hδ : 0 < δ) (hnδ : 1 / δ ≤ n) :
    AckBounded (L + 2) (max s d) 31 (incrementBound k F d δ) := by
  have hM : 5 ≤ L + 2 := by omega
  have hs : s ≤ max s d := le_max_left _ _
  have harg : AckBounded (L + 2) (max s d) _
      (max (k + 2) (max (workingDimension k F d δ) (F (δ / 4) + 1))) :=
    (of_le (hk.trans hs)).join ((ackBounded_workingDimension hF hL hk2 hk d hn hδ hnδ).join
      ((hF.ackBounded_quarter hM (by omega) (hk.trans hs) (hn.trans hs) hδ hnδ).add hM
        (num hM 1)))
  have hgr : AckBounded (L + 2) (max s d) _ (max 1 (GrahamRothschild.bound (k + 1) 2
      (max (workingDimension k F d δ) (F (δ / 4) + 1)))) :=
    (num hM 1).join (harg.trans ((ackBounded_grahamRothschildBound (le_max_left _ _)
      ((by omega : 2 ≤ k + 2).trans (le_max_left _ _)) (le_max_right _ _)).lift (by omega)))
  have hε : 1 / (Parameters.η k (F (δ / 4)) δ ^ 2 / 2) ≤
      ((2 * invηBound k (F (δ / 4)) n ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast one_div_div_le zero_le_two
      (one_div_sq_le (Parameters.η_pos k (F (δ / 4)) hδ) (one_div_η_le hδ hnδ))
  have hE : AckBounded (L + 2) (max s d) _ (2 * invηBound k (F (δ / 4)) n ^ 2) :=
    (num hM 2).mul hM ((ackBounded_invηBound hF hM (by omega) (hk.trans hs) (hn.trans hs) hδ
      hnδ).pow hM (num hM 2))
  exact ((((hgr.mul hM (((((of_le (by omega : k + 1 ≤ max s d)).pow hM hgr).mul hM hE).add hM
    (num hM 1)).add hM (num hM 1))).add hM (num hM 1))).le
      (variableCutFibersBound_le hε)).mono (by grind)

/-- If the bound for `k` letters is at level `L`, the bound for `k + 1` letters is at level
`L + 4`. -/
private lemma AtLevel.step (hF : AtLevel k L F) (hL : 5 ≤ L) (hk2 : 2 ≤ k) :
    AtLevel (k + 1) (L + 4) (stepBound k F) := by
  intro δ hδ n hnδ
  have hk : k + 2 ≤ max (k + 1 + 2) n := by omega
  have hn : n ≤ max (k + 1 + 2) n := le_max_right _ _
  have ht : ⌈2 / Parameters.γ k (F (δ / 4)) δ⌉₊ ≤ 2 * invγBound k (F (δ / 4)) n := by
    rw [Nat.ceil_le, ← one_div_div]
    exact_mod_cast one_div_div_le zero_le_two (one_div_γ_le hδ hnδ)
  have hX : AckBounded L (max (k + 1 + 2) n) 17
      (31 * (⌈2 / Parameters.γ k (F (δ / 4)) δ⌉₊ + 1) + max (max (k + 1 + 2) n) 1) :=
    (((num hL 31).mul hL ((((num hL 2).mul hL (ackBounded_invγBound hF hL le_rfl hk hn hδ hnδ)).le
      ht).add hL (num hL 1))).add hL ((of_le le_rfl).join (num hL 1))).mono (by grind)
  calc stepBound k F δ
      ≤ ack (L + 3) (31 * (⌈2 / Parameters.γ k (F (δ / 4)) δ⌉₊ + 1) + max (max (k + 1 + 2) n) 1) :=
        iterate_le_ack (fun x ↦ ((num (by omega) 1).join
          (ackBounded_incrementBound hF hL hk2 hk x hn hδ hnδ)).mono (by grind)) _ 1
    _ ≤ ack (L + 3) (ack (L + 1) (17 + max (k + 1 + 2) n)) :=
        ack_mono_right _ (le_trans hX (iterate_ack_le L 17 _))
    _ ≤ ack (L + 4) (max (k + 1 + 2) n) := ack_ack_add_le (by omega) (by norm_num) (by omega)

end Density

private lemma atLevel_two : AtLevel 2 5 fun δ ↦ 2 * ⌈1 / δ ^ 2⌉₊ := by
  intro δ hδ n hnδ
  have hceil : ⌈1 / δ ^ 2⌉₊ ≤ n * n := by
    rw [Nat.ceil_le]
    exact_mod_cast (one_div_sq_le hδ hnδ).trans_eq (sq _)
  calc 2 * ⌈1 / δ ^ 2⌉₊ ≤ ack 2 (n * n) := by
        rw [ack_two]
        omega
    _ ≤ ack 2 (ack 3 n) := ack_mono_right 2 (by simpa using mul_le_ack n n)
    _ ≤ ack 5 n := (ack_ack_lt_ack_max_add_two 2 3 n).le
    _ ≤ ack 5 (max (2 + 2) n) := ack_mono_right 5 (le_max_right _ _)

/-- The induction on the alphabet: density Hales--Jewett for `k + 2` letters has a bound at level
`4 * k + 5`. -/
private lemma exists_isDHJBound_atLevel (k : ℕ) :
    ∃ F, IsDHJBound (k + 2) F ∧ AtLevel (k + 2) (4 * k + 5) F := by
  induction k with
  | zero => exact ⟨_, isDHJBound_two, atLevel_two⟩
  | succ k ih =>
    obtain ⟨F, hF, hL⟩ := ih
    refine ⟨stepBound (k + 2) F, hF.step (by omega), ?_⟩
    rw [(by omega : 4 * (k + 1) + 5 = 4 * k + 5 + 4)]
    exact hL.step (by omega) (by omega)

lemma ack_max_le {M k n : ℕ} (hn : 0 < n) : ack M (max (k + 4) n) ≤ ack (M + 1) (k + 2 + n) :=
  (ack_mono_right M (by omega : max (k + 4) n ≤ k + 2 + n + 1)).trans
    (ack_succ_right_le_ack_succ_left M _)

/-- A dimension in which density Hales--Jewett holds for `k + 2` letters and density `δ`, one
application of `ack M` above a bound `N` for `1 / δ`. -/
lemma exists_isDHJDimension_ackBounded (k : ℕ) {δ : ℝ} (hδ : 0 < δ) {M s c N : ℕ}
    (hM : 4 * k + 5 ≤ M) (hs : k + 4 ≤ s) (hN : AckBounded M s c N) (hδN : 1 / δ ≤ N) :
    ∃ d, IsDHJDimension (k + 2) δ d ∧ AckBounded M s (c + 1) d := by
  obtain ⟨F, hF, hL⟩ := exists_isDHJBound_atLevel k
  exact ⟨F δ, hF δ hδ _ le_rfl,
    (((of_le hs).join hN).comp hM (hL δ hδ N hδN)).mono (by omega)⟩

/-- **Density Hales--Jewett** for `k ≥ 2` letters holds in every dimension
`n ≥ ack (4 * k) (k + ⌈1 / δ⌉₊)`. -/
theorem isDHJBound_ack {k : ℕ} (hk : 2 ≤ k) :
    IsDHJBound k fun δ ↦ ack (4 * k) (k + ⌈1 / δ⌉₊) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨F, hF, hL⟩ := exists_isDHJBound_atLevel k
  intro δ hδ n hn
  refine hF δ hδ n (le_trans ?_ hn)
  calc F δ ≤ ack (4 * k + 5) (max (k + 4) ⌈1 / δ⌉₊) := hL δ hδ _ (Nat.le_ceil _)
    _ ≤ ack (4 * k + 5 + 1) (k + 2 + ⌈1 / δ⌉₊) := ack_max_le (Nat.ceil_pos.2 (by positivity))
    _ ≤ ack (4 * (k + 2)) (k + 2 + ⌈1 / δ⌉₊) := ack_mono_left _ (by omega)

end DensityHalesJewett
end

/-! # DensityHalesJewett.Main -/

section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/

/-!
# The density theorems

The density Hales--Jewett theorem, Szemerédi's theorem and Varnavides' theorem, each with the
Ackermann function as the bound.

* `Combinatorics.Line.exists_of_density`: over `k` letters, in every dimension
  `n ≥ ack (4 * k) (k + ⌈1 / δ⌉₊)`, every set of words of density `δ` contains a combinatorial
  line.
* `Combinatorics.ArithmeticProgression.exists_of_density_nat`: for
  `n ≥ ack (4 * k + 1) (k + ⌈1 / δ⌉₊)`, every subset of `range n` of density `δ` contains an
  arithmetic progression of length `k`.
* `Combinatorics.ArithmeticProgression.exists_many_of_density_nat`: for the same `n`, it contains
  at least `n ^ 2 / ack (4 * k + 1) (k + ⌈1 / δ⌉₊)` of them.

The least threshold for the first theorem is the density Hales--Jewett number
`Combinatorics.Line.dhjNumber k δ`, so it is at most `ack (4 * k) (k + ⌈1 / δ⌉₊)`.
-/


open Finset
open Combinatorics

namespace Combinatorics.Line

/-- The density theorem for alphabets with at most one letter. -/
lemma exists_of_density_card_le_one {α : Type*} [Fintype α]
    (hα : Fintype.card α ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    {n : ℕ} (hn : 1 ≤ n) {A : Finset (Fin n → α)}
    (hAδ : δ * (Fintype.card α : ℝ) ^ n ≤ #A) :
    ∃ l : Line α (Fin n), ∀ x : α, l x ∈ A := by
  classical
  let : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp hα
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  use Line.diagonal α (Fin n)
  intro x
  have hcard : Fintype.card α = 1 :=
    Fintype.card_eq_one_of_forall_eq fun y ↦ Subsingleton.elim y x
  rw [hcard] at hAδ
  norm_num at hAδ
  obtain ⟨w, hw⟩ : A.Nonempty := card_pos.mp <| by
    exact_mod_cast hδ.trans_le hAδ
  simpa [Subsingleton.elim (Line.diagonal α (Fin n) x) w] using hw

/-- Transport the finite-alphabet density theorem across the canonical alphabet equivalence. -/
lemma exists_of_density_card_ge_two {α : Type*} [Fintype α]
    (hα : 2 ≤ Fintype.card α) {δ : ℝ} (hδ : 0 < δ)
    {n : ℕ} (hn : ack (4 * Fintype.card α) (Fintype.card α + ⌈1 / δ⌉₊) ≤ n)
    {A : Finset (Fin n → α)} (hAδ : δ * (Fintype.card α : ℝ) ^ n ≤ #A) :
    ∃ l : Line α (Fin n), ∀ x : α, l x ∈ A := by
  classical
  let e := Fintype.equivFin α
  let wordEquiv : (Fin n → α) ≃ (Fin n → Fin (Fintype.card α)) :=
    (Equiv.refl (Fin n)).arrowCongr e
  let B := A.map wordEquiv.toEmbedding
  obtain ⟨l, hl⟩ := DensityHalesJewett.isDHJBound_ack hα δ hδ n hn B (by grind)
  use l.map e.symm
  intro x
  specialize hl (e x)
  rw [mem_map_equiv] at hl
  change (e.symm ∘ l (e x)) ∈ A at hl
  rwa [← e.symm_apply_apply x, Combinatorics.Line.map_apply]

/-- The **density Hales--Jewett theorem**: over a finite alphabet `α` of `k` letters, in every
dimension `n ≥ ack (4 * k) (k + ⌈1 / δ⌉₊)`, every set of at least a `δ` fraction of the words
contains a combinatorial line. -/
theorem exists_of_density {α : Type*} [Fintype α] {δ : ℝ} (hδ : 0 < δ)
    {n : ℕ} (hn : ack (4 * Fintype.card α) (Fintype.card α + ⌈1 / δ⌉₊) ≤ n)
    (A : Finset (Fin n → α)) (hAδ : δ * (Fintype.card α : ℝ) ^ n ≤ #A) :
    ∃ l : Line α (Fin n), ∀ x : α, l x ∈ A := by
  by_cases hα : 2 ≤ Fintype.card α
  · exact exists_of_density_card_ge_two hα hδ hn hAδ
  · exact exists_of_density_card_le_one (by grind) hδ ((ack_pos _ _).trans_le hn) hAδ

/-- The **density Hales--Jewett number** of `k` letters and density `δ`: the least `N` such that
density Hales--Jewett holds for `k` letters and density `δ` in every dimension `n ≥ N`. If there is
no such `N`, it is `0`, the value of `sInf ∅`; by `dhjNumber_le_ack` this can only happen for
`δ ≤ 0`. -/
noncomputable def dhjNumber (k : ℕ) (δ : ℝ) : ℕ :=
  sInf {N | ∀ n, N ≤ n → DensityHalesJewett.IsDHJDimension k δ n}

private lemma ack_mem (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ack (4 * k) (k + ⌈1 / δ⌉₊) ∈ {N | ∀ n, N ≤ n → DensityHalesJewett.IsDHJDimension k δ n} :=
  fun n hn A hA ↦ exists_of_density hδ (by simpa using hn) A (by simpa using hA)

/-- The density Hales--Jewett number is below the Ackermann function at level `4 * k`. -/
theorem dhjNumber_le_ack (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    dhjNumber k δ ≤ ack (4 * k) (k + ⌈1 / δ⌉₊) :=
  Nat.sInf_le (ack_mem k hδ)

/-- In every dimension `n ≥ dhjNumber k δ`, every set of at least `δ * k ^ n` words of length `n`
over `k` letters contains a combinatorial line. -/
theorem exists_of_dhjNumber_le {k : ℕ} {δ : ℝ} (hδ : 0 < δ) {n : ℕ}
    (hn : dhjNumber k δ ≤ n) (A : Finset (Fin n → Fin k)) (hA : δ * (k : ℝ) ^ n ≤ #A) :
    ∃ l : Line (Fin k) (Fin n), ∀ x, l x ∈ A :=
  Nat.sInf_mem ⟨_, ack_mem k hδ⟩ n hn A hA

end Combinatorics.Line

namespace Combinatorics.ArithmeticProgression

open DensityHalesJewett AckBounded

/-- A threshold for Szemerédi's theorem for progressions of length `k + 2`, a fixed number of
applications of `ack (4 * k + 5)` above a bound `N` for `1 / δ`. -/
private lemma exists_threshold (k : ℕ) {δ : ℝ} (hδ : 0 < δ) {s c N : ℕ} (hs : k + 4 ≤ s)
    (hN : AckBounded (4 * k + 5) s c N) (hδN : 1 / δ ≤ N) :
    ∃ m, AckBounded (4 * k + 5) s (max 1 c + 5) m ∧
      ∀ n, m ≤ n → ∀ A : Finset ℕ, A ⊆ range n → δ * n ≤ #A →
        ∃ P : ArithmeticProgression ℕ (k + 2), P.IsSubset A := by
  have hM : 5 ≤ 4 * k + 5 := by omega
  obtain ⟨d, hd, hdb⟩ := exists_isDHJDimension_ackBounded k (half_pos hδ) le_rfl hs
    ((num hM 2).mul hM hN) (one_div_half_le hδN)
  refine ⟨2 * (k + 2) ^ d * N, ?_, ?_⟩
  · exact (((num hM 2).mul hM ((of_le (by omega : k + 2 ≤ s)).pow hM hdb)).mul hM hN).mono
      (by omega)
  · intro n hn A hAn hA
    refine exists_of_isDHJDimension (by omega) hδ hd ?_ A hAn hA
    calc 2 * ((k + 2 : ℕ) : ℝ) ^ d / δ = 2 * ((k + 2 : ℕ) : ℝ) ^ d * (1 / δ) := by ring
      _ ≤ 2 * ((k + 2 : ℕ) : ℝ) ^ d * N := by gcongr
      _ ≤ n := by exact_mod_cast hn

/-- **Szemerédi's theorem**: for `k ≥ 3` and `n ≥ ack (4 * k + 1) (k + ⌈1 / δ⌉₊)`, every subset of
`range n` with at least `δ * n` elements contains an arithmetic progression of length `k`. -/
theorem exists_of_density_nat {k : ℕ} (hk : 3 ≤ k) {δ : ℝ} (hδ : 0 < δ) {n : ℕ}
    (hn : ack (4 * k + 1) (k + ⌈1 / δ⌉₊) ≤ n) (A : Finset ℕ) (hAn : A ⊆ range n)
    (hAδ : δ * n ≤ #A) : ∃ P : ArithmeticProgression ℕ k, P.IsSubset A := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ k)
  obtain ⟨m, hm, h⟩ := exists_threshold k hδ (le_max_left _ ⌈1 / δ⌉₊) (of_le (le_max_right _ _))
    (Nat.le_ceil _)
  refine h n (le_trans ?_ hn) A hAn hAδ
  exact (hm.le_ack (by omega) (by norm_num) (by omega)).trans
    (ack_max_le (Nat.ceil_pos.2 (by positivity)))

end Combinatorics.ArithmeticProgression
end

namespace Erdos792Support

/-- A dense subset of a sufficiently long interval beginning at one contains a nonconstant
arithmetic progression of the prescribed length. -/
theorem denseAP {k : ℕ} (hk : 3 ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ A : Finset ℕ,
      A ⊆ Finset.Icc 1 n → δ * (n : ℝ) ≤ A.card →
        ∃ x d : ℕ, 0 < d ∧ ∀ j : ℕ, j < k → x + j * d ∈ A := by
  let N := max 1 (ack (4 * k + 1) (k + ⌈1 / (δ / 2)⌉₊))
  refine ⟨N, le_max_left _ _, ?_⟩
  intro n hn A hA hsize
  have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
  have hthreshold : ack (4 * k + 1) (k + ⌈1 / (δ / 2)⌉₊) ≤ n + 1 :=
    (le_max_right 1 _).trans (hn.trans (Nat.le_succ n))
  have hArange : A ⊆ Finset.range (n + 1) := by
    intro a ha
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp (hA ha)).2)
  have hhalf : (δ / 2) * ((n + 1 : ℕ) : ℝ) ≤ A.card := by
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    push_cast
    exact (show (δ / 2) * ((n : ℝ) + 1) ≤ δ * n by nlinarith).trans hsize
  obtain ⟨P, hP⟩ := Combinatorics.ArithmeticProgression.exists_of_density_nat hk
    (half_pos hδ) hthreshold A hArange hhalf
  refine ⟨P.start, P.diff, Nat.pos_of_ne_zero P.diff_ne_zero, ?_⟩
  intro j hj
  have hterm : P.term (⟨j, hj⟩ : Fin k) = P.start + j * P.diff := by
    simp [Combinatorics.ArithmeticProgression.term]
  rw [← hterm]
  exact hP ⟨j, hj⟩

end Erdos792Support

end

section

open scoped BigOperators

namespace Erdos792Packing

def PackingSumFree (A : Set ℤ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a + b ∉ A

private def shift (F : Finset ℤ) (a : ℤ) : Finset ℤ :=
  F.map ⟨fun x => x + a, by
    intro x y he
    exact add_right_cancel (show x + a = y + a from he)⟩

private theorem mem_shift {F : Finset ℤ} {a z : ℤ} :
    z ∈ shift F a ↔ ∃ x ∈ F, x + a = z := Finset.mem_map

private theorem card_shift (F : Finset ℤ) (a : ℤ) : (shift F a).card = F.card :=
  Finset.card_map _

private theorem disjoint_shift {A : Set ℤ} (hs : PackingSumFree A)
    {F G : Finset ℤ} (hF : ↑F ⊆ A) (hG : ↑G ⊆ A) {a : ℤ} (ha : a ∈ A) :
    Disjoint F (shift G a) := by
  refine Finset.disjoint_left.mpr fun z hz hz' => ?_
  obtain ⟨x, hx, rfl⟩ := mem_shift.mp hz'
  exact hs x (hG hx) a ha (hF hz)

/-- The two translate packings in Eberhard's argument, in the sum-free case. -/
theorem forward_packings {A : Set ℤ} (hs : PackingSumFree A) (n i : ℕ) (hi : 1 ≤ i)
    {p d u v : ℤ} (hd : 0 < d) (hu : 0 < u) (hv : 0 < v)
    (huA : u ∈ A) (hvA : v ∈ A) (hp : 0 < p)
    (hAP : ∀ j : ℕ, j < i → p + (j : ℤ) * d ∈ A)
    (hgap : ∀ j : ℕ, 1 ≤ j → j ≤ i → ∀ a ∈ A, ∀ b ∈ A,
        a - b ≠ u - v + (j : ℤ) * d) :
    letI := Classical.propDecidable;
    let F := (Finset.Icc 1 (n : ℤ)).filter (· ∈ A)
    ((3 * (i : ℝ) - 1) * F.card : ℝ) ≤
      (i : ℝ) * (n + max (p + (i : ℤ) * d) (max u v)) := by
  classical
  intro F
  let B := F.filter fun a => ∃ j : ℕ, 1 ≤ j ∧ j ≤ i ∧ a + (j : ℤ) * d ∈ A
  let E := F \ B
  let J := Finset.Icc 1 (i - 1)
  let T := J.biUnion fun j => shift E (p + (j : ℤ) * d)
  let K := max (p + (i : ℤ) * d) (max u v)
  have hBsub : B ⊆ F := Finset.filter_subset _ _
  have hEsub : E ⊆ F := Finset.sdiff_subset
  have hF {a : ℤ} (ha : a ∈ F) : a ∈ A := (Finset.mem_filter.mp ha).2
  have hinRange {a : ℤ} (ha : a ∈ F) : 1 ≤ a ∧ a ≤ (n : ℤ) :=
    Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
  have hbounds {j : ℕ} (hj : j ∈ J) : 1 ≤ j ∧ j < i := by
    have := Finset.mem_Icc.mp hj
    omega
  have hpA : p ∈ A := by simpa using hAP 0 (by omega)
  have havoid {a b : ℤ} (ha : a ∈ F) (hb : b ∈ E) {j : ℕ} (hj : 1 ≤ j) (hji : j ≤ i) :
      b + (j : ℤ) * d ≠ a := by
    intro hab
    exact (Finset.mem_sdiff.mp hb).2
      (Finset.mem_filter.mpr ⟨hEsub hb, j, hj, hji, hab ▸ hF ha⟩)
  have hseparated {j k : ℕ} (hj : j < k) (hk : k < i) :
      Disjoint (shift F (p + (j : ℤ) * d)) (shift E (p + (k : ℤ) * d)) := by
    refine Finset.disjoint_left.mpr fun z hz hz' => ?_
    obtain ⟨a, ha, he⟩ := mem_shift.mp hz
    obtain ⟨b, hb, he'⟩ := mem_shift.mp hz'
    have heq : b + ((k - j : ℕ) : ℤ) * d = a := by
      rw [Nat.cast_sub hj.le, sub_mul]
      linarith
    exact havoid ha hb (show 1 ≤ k - j by omega) (show k - j ≤ i by omega) heq
  have hTcard : T.card = (i - 1) * E.card := by
    have hpair : (J : Set ℕ).PairwiseDisjoint fun j => shift E (p + (j : ℤ) * d) := by
      intro j hj k hk hjk
      rcases lt_or_gt_of_ne hjk with h | h
      · exact (hseparated h (hbounds hk).2).mono
          (Finset.map_subset_map.mpr hEsub) (fun _ hx => hx)
      · exact ((hseparated h (hbounds hj).2).mono
          (Finset.map_subset_map.mpr hEsub) (fun _ hx => hx)).symm
    change (J.biUnion _).card = _
    rw [Finset.card_biUnion hpair]
    simp [J, card_shift, Nat.card_Icc]
  have hdis0 : Disjoint F (shift F p) := disjoint_shift hs (fun _ hz => hF hz) (fun _ hz => hF hz) hpA
  have hdis1 : Disjoint F T := by
    refine Finset.disjoint_left.mpr fun z hz hzT => ?_
    obtain ⟨j, hj, hjz⟩ := Finset.mem_biUnion.mp hzT
    exact Finset.disjoint_left.mp (disjoint_shift hs (fun _ hz => hF hz) (fun _ hx => hF (hEsub hx))
      (hAP j (hbounds hj).2)) hz hjz
  have hdis2 : Disjoint (shift F p) T := by
    refine Finset.disjoint_left.mpr fun z hz hzT => ?_
    obtain ⟨j, hj, hjz⟩ := Finset.mem_biUnion.mp hzT
    have hh := hseparated (j := 0) (k := j) (by have := (hbounds hj).1; omega)
      (hbounds hj).2
    exact Finset.disjoint_left.mp (by simpa using hh) hz hjz
  have rangeShift {G : Finset ℤ} (hG : G ⊆ F) {a : ℤ} (ha : 0 ≤ a) (haK : a ≤ K) :
      shift G a ⊆ Finset.Icc 1 ((n : ℤ) + K) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_shift.mp hz
    obtain ⟨h1, h2⟩ := hinRange (hG hx)
    exact Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩
  have hK : 0 ≤ K := by
    have h := ((le_max_left u v).trans (le_max_right (p + (i : ℤ) * d) (max u v)))
    exact hu.le.trans h
  have hlim0 : F ⊆ Finset.Icc 1 ((n : ℤ) + K) := by
    intro a ha
    obtain ⟨h1, h2⟩ := hinRange ha
    exact Finset.mem_Icc.mpr ⟨h1, by linarith⟩
  have hlimP : shift F p ⊆ Finset.Icc 1 ((n : ℤ) + K) := by
    apply rangeShift (fun _ hx => hx) hp.le
    have hadd : p ≤ p + (i : ℤ) * d := le_add_of_nonneg_right (by positivity)
    exact hadd.trans (le_max_left _ _)
  have hlimT : T ⊆ Finset.Icc 1 ((n : ℤ) + K) := by
    intro a ha
    obtain ⟨j, hj, hja⟩ := Finset.mem_biUnion.mp ha
    have hj_le : (j : ℤ) ≤ i := by exact_mod_cast (hbounds hj).2.le
    apply rangeShift hEsub _ _ hja
    · positivity
    · exact (add_le_add (le_refl p) (mul_le_mul_of_nonneg_right hj_le hd.le)).trans (le_max_left _ _)
  have hpack1 : F.card + F.card + (i - 1) * E.card ≤ (Finset.Icc 1 ((n : ℤ) + K)).card := by
    have h := Finset.card_le_card (Finset.union_subset (Finset.union_subset hlim0 hlimP) hlimT)
    rwa [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdis1, hdis2⟩),
      Finset.card_union_of_disjoint hdis0, card_shift, hTcard] at h
  have hdis3 : Disjoint F (shift B v) :=
    disjoint_shift hs (fun _ hz => hF hz) (fun _ hz => hF (hBsub hz)) hvA
  have hdis4 : Disjoint F (shift F u) := disjoint_shift hs (fun _ hz => hF hz) (fun _ hz => hF hz) huA
  have hdis5 : Disjoint (shift B v) (shift F u) := by
    refine Finset.disjoint_left.mpr fun z hz hz' => ?_
    obtain ⟨b, hb, he⟩ := mem_shift.mp hz
    obtain ⟨a, ha, he'⟩ := mem_shift.mp hz'
    obtain ⟨j, hj, hji, hbjd⟩ := (Finset.mem_filter.mp hb).2
    exact hgap j hj hji _ hbjd a (hF ha) (by linarith)
  have hlimV := rangeShift hBsub hv.le (((le_max_right u v).trans (le_max_right (p + (i : ℤ) * d) (max u v))))
  have hlimU := rangeShift (G := F) (fun _ hx => hx) hu.le
    (((le_max_left u v).trans (le_max_right (p + (i : ℤ) * d) (max u v))))
  have hpack2 : F.card + B.card + F.card ≤ (Finset.Icc 1 ((n : ℤ) + K)).card := by
    have h := Finset.card_le_card (Finset.union_subset (Finset.union_subset hlim0 hlimV) hlimU)
    rwa [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdis4, hdis5⟩),
      Finset.card_union_of_disjoint hdis3, card_shift, card_shift] at h
  have hinterval : ((Finset.Icc 1 ((n : ℤ) + K)).card : ℤ) = (n : ℤ) + K := by
    have hle : (1 : ℤ) ≤ (n : ℤ) + K + 1 := by omega
    simpa using Int.card_Icc_of_le 1 ((n : ℤ) + K) hle
  have hintervalR : ((Finset.Icc 1 ((n : ℤ) + K)).card : ℝ) = (n : ℝ) + (K : ℝ) := by
    exact_mod_cast hinterval
  have hdiff : (E.card : ℝ) + B.card = F.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hBsub
  have h1 : (F.card : ℝ) + F.card + ((i : ℝ) - 1) * E.card ≤ (n : ℝ) + K := by
    have hcast : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
      simpa only [Nat.cast_one] using (Nat.cast_sub (R := ℝ) hi)
    rw [← hintervalR, ← hcast]
    exact_mod_cast hpack1
  have h2 : (F.card : ℝ) + B.card + F.card ≤ (n : ℝ) + K := by
    rw [← hintervalR]
    exact_mod_cast hpack2
  have hiReal : (0 : ℝ) ≤ (i : ℝ) - 1 := by
    have : (1 : ℝ) ≤ i := by exact_mod_cast hi
    linarith
  have hmul := mul_le_mul_of_nonneg_left h2 hiReal
  have heq := congrArg (fun x : ℝ => ((i : ℝ) - 1) * x) hdiff
  change (3 * (i : ℝ) - 1) * (F.card : ℝ) ≤ (i : ℝ) * ((n : ℝ) + K)
  linarith


/-- The last difference before the progression isolates a block of forbidden differences. -/
theorem exists_forward_gap {A : Set ℤ} (hs : PackingSumFree A) {i : ℕ} (hi : 1 ≤ i)
    {p d q : ℤ} (hd : 0 < d) (hq : 0 < q) (hqA : q ∈ A) (hdiv : d ∣ q)
    (hAP : ∀ j : ℕ, j < i → p + (j : ℤ) * d ∈ A) :
    ∃ u ∈ A, ∃ v ∈ A, ∀ j : ℕ, 1 ≤ j → j ≤ i → ∀ a ∈ A, ∀ b ∈ A,
      a - b ≠ u - v + (j : ℤ) * d := by
  classical
  obtain ⟨r, hr⟩ := hdiv
  have hrpos : 0 < r := (mul_pos_iff_of_pos_left hd).mp (hr ▸ hq)
  let s := r.toNat
  have hscast : (s : ℤ) = r := Int.toNat_of_nonneg hrpos.le
  have hspos : 0 < s := by exact_mod_cast hscast.symm ▸ hrpos
  have hQ : q = (s : ℤ) * d := by rw [hr, hscast, mul_comm]
  let good := (Finset.range s).filter fun k : ℕ =>
    ∃ a ∈ A, ∃ b ∈ A, a - b = p - q + (k : ℤ) * d
  have hpA : p ∈ A := by simpa using hAP 0 (by omega)
  have h0 : 0 ∈ good := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hspos, p, hpA, q, hqA, by simp⟩
  obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup good ⟨0, h0⟩ id
  obtain ⟨hkRange, u, hu, v, hv, huv⟩ := Finset.mem_filter.mp hk
  have hklt := Finset.mem_range.mp hkRange
  refine ⟨u, hu, v, hv, ?_⟩
  intro j hj hji a ha b hb he
  have hval : a - b = p - q + ((k + j : ℕ) : ℤ) * d := by
    rw [he, huv, Nat.cast_add, add_mul]
    ring
  by_cases hkjs : k + j < s
  · have hkg : k + j ∈ good := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hkjs, a, ha, b, hb, hval⟩
    have hle := Finset.le_sup (f := id) hkg
    rw [hmax] at hle
    exact (by omega : ¬ k + j ≤ k) hle
  · let t := k + j - s
    have ht : t < i := by dsimp [t]; omega
    have heq : ((k + j : ℕ) : ℤ) = (s : ℤ) + (t : ℤ) := by
      exact_mod_cast (show k + j = s + t by dsimp [t]; omega)
    have hdiff : a - b = p + (t : ℤ) * d := by rw [hval, hQ, heq]; ring
    have hsum : b + (p + (t : ℤ) * d) = a := by omega
    exact hs b hb _ (hAP t ht) (hsum ▸ ha)



end Erdos792Packing

open Filter

namespace Erdos792Packing

noncomputable def initial (A : Set ℤ) (n : ℕ) : Finset ℤ := by
  classical
  exact (Finset.Icc 1 (n : ℤ)).filter (· ∈ A)

private noncomputable def initialNat (A : Set ℤ) (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 n).filter (fun a => (a : ℤ) ∈ A)

private theorem initialNat_card (A : Set ℤ) (n : ℕ) :
    (initialNat A n).card = (initial A n).card := by
  classical
  let e : ℕ ↪ ℤ := ⟨Int.ofNat, Int.ofNat_injective⟩
  have heq : (initialNat A n).map e = initial A n := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨haI, haA⟩ := Finset.mem_filter.mp ha
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp haI
      change (a : ℤ) ∈ initial A n
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by exact_mod_cast h1,
        by exact_mod_cast h2⟩, haA⟩
    · intro hx
      obtain ⟨hxI, hxA⟩ := Finset.mem_filter.mp hx
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hxI
      have hxcast : (x.toNat : ℤ) = x := Int.toNat_of_nonneg (by omega)
      have haI : x.toNat ∈ Finset.Icc 1 n := by
        apply Finset.mem_Icc.mpr
        omega
      exact Finset.mem_map.mpr ⟨x.toNat, Finset.mem_filter.mpr ⟨haI, hxcast.symm ▸ hxA⟩, hxcast⟩
  rw [← heq, Finset.card_map]

/-- A sum-free set containing a positive multiple of every step has upper density at most one third. -/
theorem eventual_upper_of_all_steps
    (denseAP : ∀ (i : ℕ) (δ : ℝ), 3 ≤ i → 0 < δ →
      ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ A : Finset ℕ,
        A ⊆ Finset.Icc 1 n → δ * (n : ℝ) ≤ A.card →
        ∃ x d : ℕ, 0 < d ∧ ∀ j : ℕ, j < i → x + j * d ∈ A)
    {A : Set ℤ} (hs : PackingSumFree A) (hpos : ∀ a ∈ A, 0 < a)
    (hmultiples : ∀ d : ℤ, 0 < d → ∃ q ∈ A, d ∣ q)
    {r : ℝ} (hr : 1 / 3 < r) :
    ∀ᶠ n : ℕ in atTop, ((initial A n).card : ℝ) / n < r := by
  classical
  have hη : 0 < 3 * r - 1 := by linarith
  have hrpos : 0 < r := by linarith
  obtain ⟨i, hi⟩ := exists_nat_gt (max 2 (r / (3 * r - 1)))
  have hiR : (2 : ℝ) < i := (le_max_left _ _).trans_lt hi
  have hi3 : 3 ≤ i := by
    have hiN : (2 : ℕ) < i := by exact_mod_cast hiR
    omega
  have hsurplus : 0 < r * (3 * (i : ℝ) - 1) - (i : ℝ) := by
    have hh := (div_lt_iff₀ hη).mp ((le_max_right _ _).trans_lt hi)
    linarith
  obtain ⟨N, hN, hpAP⟩ := denseAP i r hi3 hrpos
  by_cases hlarge : ∃ n : ℕ, N ≤ n ∧ r * (n : ℝ) ≤ (initial A n).card
  · obtain ⟨n, hn, hcard⟩ := hlarge
    obtain ⟨p, d, hd, hAP⟩ := hpAP n hn (initialNat A n) (Finset.filter_subset _ _)
      (by rw [initialNat_card]; exact hcard)
    have hp_pos : 0 < (p : ℤ) := by
      have hp := hAP 0 (by omega)
      simp only [zero_mul, add_zero] at hp
      exact hpos _ (Finset.mem_filter.mp hp).2
    have hd_pos : (0 : ℤ) < d := by exact_mod_cast hd
    have hAPint (j : ℕ) (hj : j < i) : (p : ℤ) + (j : ℤ) * (d : ℤ) ∈ A := by
      have hh := (Finset.mem_filter.mp (hAP j hj)).2
      simpa only [Nat.cast_add, Nat.cast_mul] using hh
    obtain ⟨q, hq, hqdiv⟩ := hmultiples (d : ℤ) hd_pos
    obtain ⟨u, hu, v, hv, hGap⟩ := exists_forward_gap hs (by omega : 1 ≤ i)
      hd_pos (hpos q hq) hq hqdiv hAPint
    let K : ℤ := max ((p : ℤ) + (i : ℤ) * (d : ℤ)) (max u v)
    let t : ℝ := r * (3 * (i : ℝ) - 1) - (i : ℝ)
    have hT : 0 < t := hsurplus
    have hdiverges := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop ((i : ℝ) * (K : ℝ) / t)
    filter_upwards [hdiverges, eventually_ge_atTop (1 : ℕ)] with m hM hm
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hpack : (3 * (i : ℝ) - 1) * ((initial A m).card : ℝ) ≤ (i : ℝ) * ((m : ℝ) + (K : ℝ)) :=
      forward_packings hs m i (by omega) hd_pos (hpos u hu) (hpos v hv) hu hv hp_pos hAPint hGap
    have hless := (div_lt_iff₀ hT).mp hM
    have hray : (i : ℝ) * ((m : ℝ) + (K : ℝ)) < (3 * (i : ℝ) - 1) * (r * (m : ℝ)) := by
      dsimp [t] at hless
      linarith
    exact (div_lt_iff₀ hmpos).mpr
      (lt_of_mul_lt_mul_left (hpack.trans_lt hray) (by linarith : 0 ≤ 3 * (i : ℝ) - 1))
  · filter_upwards [eventually_ge_atTop N] with n hn
    have hsmall : ((initial A n).card : ℝ) < r * (n : ℝ) :=
      lt_of_not_ge (fun h => hlarge ⟨n, hn, h⟩)
    exact (div_lt_iff₀ (by exact_mod_cast (show 0 < n by omega))).mpr hsmall


end Erdos792Packing
end

section

open Filter
open scoped Topology BigOperators

namespace Erdos792Folner

private noncomputable def box {ι : Type*} [Fintype ι] (v : ι → ℕ) (n : ℕ) : Finset ℕ := by
  classical
  exact Finset.univ.image (fun e : ι → Fin (n + 1) => ∏ i, v i ^ (e i).val)

private theorem one_mem_box {ι : Type*} [Fintype ι] (v : ι → ℕ) (n : ℕ) :
    1 ∈ box v n := by
  classical
  exact Finset.mem_image.mpr ⟨fun _ => 0, Finset.mem_univ _, by simp⟩

private theorem card_box_le {ι : Type*} [Fintype ι] (v : ι → ℕ) (n : ℕ) :
    (box v n).card ≤ (n + 1) ^ Fintype.card ι := by
  classical
  unfold box
  calc
    _ ≤ (Finset.univ : Finset (ι → Fin (n + 1))).card := Finset.card_image_le
    _ = _ := by simp

private theorem pos_of_mem_box {ι : Type*} [Fintype ι] {v : ι → ℕ}
    (hv : ∀ i, 0 < v i) {n x : ℕ} (hx : x ∈ box v n) : 0 < x := by
  classical
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hx
  exact Finset.prod_pos fun i _ => pow_pos (hv i) _

private theorem box_subset_succ {ι : Type*} [Fintype ι] (v : ι → ℕ) (n : ℕ) :
    box v n ⊆ box v (n + 1) := by
  classical
  intro x hx
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image.mpr ⟨fun i => ⟨(e i).val, by have := (e i).isLt; omega⟩,
    Finset.mem_univ _, rfl⟩

private theorem mul_box_subset_succ {ι : Type*} [Fintype ι] (v : ι → ℕ) (n : ℕ)
    (j : ι) : (box v n).image (v j * ·) ⊆ box v (n + 1) := by
  classical
  intro x hx
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp ha
  let e' (i : ι) : Fin (n + 1 + 1) :=
    ⟨(e i).val + if i = j then 1 else 0, by
      have := (e i).isLt
      split_ifs <;> omega⟩
  refine Finset.mem_image.mpr ⟨e', Finset.mem_univ _, ?_⟩
  change (∏ i, v i ^ ((e i).val + if i = j then 1 else 0)) = _
  rw [show (∏ i, v i ^ ((e i).val + if i = j then 1 else 0)) =
    ∏ i, v i ^ (e i).val * (if i = j then v i else 1) from by
      apply Finset.prod_congr rfl
      intro i _
      split_ifs <;> simp [*, pow_succ]]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
  simpa only [Finset.mem_univ, ite_true] using
    Nat.mul_comm (∏ i, v i ^ (e i).val) (v j)

private theorem exists_small_growth {ι : Type*} [Fintype ι] (v : ι → ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n, ((box v (n + 1)).card : ℝ) ≤ (1 + ε) * (box v n).card := by
  by_contra! h
  let r : ℝ := 1 + ε
  have hr : 1 < r := by dsimp [r]; linarith
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hlower : ∀ n : ℕ, r ^ n ≤ ((box v n).card : ℝ) := by
    intro n
    induction n with
    | zero =>
        have hb := Finset.card_pos.mpr (⟨1, one_mem_box v 0⟩ : (box v 0).Nonempty)
        rw [pow_zero]
        exact_mod_cast hb
    | succ n ih =>
        rw [pow_succ, mul_comm]
        exact (mul_le_mul_of_nonneg_left ih hr0.le).trans (h n).le
  have hlim := (tendsto_pow_const_div_const_pow_of_one_lt (Fintype.card ι) hr).comp
    (tendsto_add_atTop_nat 1)
  have hevent : ∀ᶠ n : ℕ in atTop,
      ((n + 1 : ℕ) : ℝ) ^ Fintype.card ι / r ^ (n + 1) < r⁻¹ :=
    hlim.eventually (gt_mem_nhds (inv_pos.mpr hr0))
  obtain ⟨n, hn⟩ := hevent.exists
  have hsmall := (div_lt_iff₀ (pow_pos hr0 _)).mp hn
  rw [pow_succ, ← mul_assoc, mul_comm r⁻¹ (r ^ n), mul_assoc,
    inv_mul_cancel₀ hr0.ne', mul_one] at hsmall
  have hcard : ((box v n).card : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ Fintype.card ι := by
    exact_mod_cast card_box_le v n
  exact (not_lt_of_ge ((hlower n).trans hcard)) hsmall

set_option maxHeartbeats 1000000 in
theorem finite_folner (S : Finset ℕ) (hS : ∀ a ∈ S, 0 < a) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Finset ℕ, B.Nonempty ∧ (∀ t ∈ B, 0 < t) ∧
      ∀ a ∈ S, ((B \ B.image (a * ·)).card : ℝ) ≤ ε * B.card := by
  let v : S → ℕ := Subtype.val
  obtain ⟨n, hn⟩ := exists_small_growth v hε
  let B := box v n
  refine ⟨B, ⟨1, one_mem_box v n⟩, fun t ht => pos_of_mem_box (v := v) (fun i : S => hS i i.2) ht, ?_⟩
  intro a ha
  let D := B.image (a * ·)
  have hb : B ⊆ box v (n + 1) := box_subset_succ v n
  have hd : D ⊆ box v (n + 1) := mul_box_subset_succ v n ⟨a, ha⟩
  have he : D.card = B.card :=
    Finset.card_image_of_injective B (mul_right_injective₀ (hS a ha).ne')
  have hs : (B \ D).card = (D \ B).card := by
    have h₁ := Finset.card_sdiff_add_card_inter B D
    have h₂ := Finset.card_sdiff_add_card_inter D B
    rw [Finset.inter_comm D B] at h₂
    omega
  have hsubset : D \ B ⊆ box v (n + 1) \ B := by
    intro t ht
    obtain ⟨htD, htB⟩ := Finset.mem_sdiff.mp ht
    exact Finset.mem_sdiff.mpr ⟨hd htD, htB⟩
  have hcard : (D \ B).card + B.card ≤ (box v (n + 1)).card := by
    calc
      _ ≤ (box v (n + 1) \ B).card + B.card := Nat.add_le_add_right
        (Finset.card_le_card hsubset) _
      _ = _ := Finset.card_sdiff_add_card_eq_card hb
  have hreal : ((B \ D).card : ℝ) + B.card ≤ (box v (n + 1)).card := by
    rw [hs]
    exact_mod_cast hcard
  change ((B \ D).card : ℝ) ≤ ε * B.card
  change ((box v (n + 1)).card : ℝ) ≤ (1 + ε) * B.card at hn
  linarith only [hreal, hn]

theorem finite_marginals {δ ε : ℝ}
    (hosts : ∀ B : Finset ℕ, B.Nonempty → (∀ t ∈ B, 0 < t) →
      ∃ A ⊆ B, (∀ a ∈ A, ∀ b ∈ A, a + b ∉ A) ∧ δ * B.card ≤ A.card)
    (S : Finset ℕ) (hS : ∀ a ∈ S, 0 < a) (hε : 0 < ε) :
    ∃ (B A : Finset ℕ), B.Nonempty ∧ (∀ t ∈ B, 0 < t) ∧ A ⊆ B ∧
      (∀ a ∈ A, ∀ b ∈ A, a + b ∉ A) ∧
      ∀ a ∈ S, (δ - ε) * B.card ≤ ((B.filter fun t => a * t ∈ A).card : ℝ) := by
  obtain ⟨B, hn, hp, hf⟩ := finite_folner S hS hε
  obtain ⟨A, hAB, hsf, hsize⟩ := hosts B hn hp
  refine ⟨B, A, hn, hp, hAB, hsf, ?_⟩
  intro a ha
  let D := B.image (a * ·)
  let C := B.filter (fun t => a * t ∈ A)
  have hi : C.image (a * ·) = A ∩ D := by
    ext x
    constructor
    · intro hx
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨htB, htA⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_inter.mpr ⟨htA, Finset.mem_image.mpr ⟨t, htB, rfl⟩⟩
    · intro hx
      obtain ⟨hxA, hxD⟩ := Finset.mem_inter.mp hx
      obtain ⟨t, htB, rfl⟩ := Finset.mem_image.mp hxD
      exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨htB, hxA⟩, rfl⟩
  have he : (A ∩ D).card = C.card := by
    rw [← hi, Finset.card_image_of_injective _ (mul_right_injective₀ (hS a ha).ne')]
  have hsub : A \ D ⊆ B \ D := by
    intro t ht
    obtain ⟨htA, htD⟩ := Finset.mem_sdiff.mp ht
    exact Finset.mem_sdiff.mpr ⟨hAB htA, htD⟩
  have hd : ((A \ D).card : ℝ) ≤ ((B \ D).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hs : ((A \ D).card : ℝ) + C.card = A.card := by
    rw [← he]
    exact_mod_cast Finset.card_sdiff_add_card_inter A D
  have hf' : ((B \ D).card : ℝ) ≤ ε * B.card := hf a ha
  change (δ - ε) * B.card ≤ (C.card : ℝ)
  linarith only [hd, hs, hf', hsize]

end Erdos792Folner
open Filter MeasureTheory
open scoped Topology ENNReal

namespace Erdos792Folner

abbrev SumFreeSeq := {x : ℕ → Bool //
  ∀ a b, x a = true → x b = true → x (a + b) ≠ true}

instance : MeasurableSpace SumFreeSeq := borel SumFreeSeq
instance : BorelSpace SumFreeSeq := ⟨rfl⟩

private theorem boolCoord_clopen (a : ℕ) :
    IsClopen {x : ℕ → Bool | x a = true} :=
  (isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply a)

private theorem sumFreeSeq_closed :
    IsClosed {x : ℕ → Bool | ∀ a b, x a = true → x b = true → x (a + b) ≠ true} := by
  let c (a : ℕ) : Set (ℕ → Bool) := {x | x a = true}
  rw [show {x : ℕ → Bool | ∀ a b, x a = true → x b = true → x (a + b) ≠ true} =
    ⋂ a, ⋂ b, (c a ∩ c b ∩ c (a + b))ᶜ by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff, Set.mem_inter_iff, c]
      constructor
      · intro h a b hab
        exact h a b hab.1.1 hab.1.2 hab.2
      · intro h a b ha hb hab
        exact h a b ⟨⟨ha, hb⟩, hab⟩]
  exact isClosed_iInter fun a => isClosed_iInter fun b =>
    (((boolCoord_clopen a).inter (boolCoord_clopen b)).inter
      (boolCoord_clopen (a + b))).compl.isClosed

instance : CompactSpace SumFreeSeq :=
  isCompact_iff_compactSpace.mp sumFreeSeq_closed.isCompact

def coord (a : ℕ) : Set SumFreeSeq := {x | x.val a = true}

theorem coord_clopen (a : ℕ) : IsClopen (coord a) :=
  (boolCoord_clopen a).preimage continuous_subtype_val

theorem coord_measurable (a : ℕ) : MeasurableSet (coord a) :=
  (coord_clopen a).isOpen.measurableSet

private theorem continuous_marginal (a : ℕ) :
    Continuous (fun μ : ProbabilityMeasure SumFreeSeq => (μ : Measure SumFreeSeq).real (coord a)) := by
  let c := LocallyConstant.charFn ℝ (coord_clopen a)
  let d := BoundedContinuousFunction.mkOfCompact c.toContinuousMap
  have hd : (d : SumFreeSeq → ℝ) = (coord a).indicator 1 :=
    LocallyConstant.coe_charFn ℝ (coord_clopen a)
  have hc := ProbabilityMeasure.continuous_integral_boundedContinuousFunction d
  simp_rw [hd, integral_indicator_one (coord_measurable a)] at hc
  exact hc

private noncomputable def sample (A : Finset ℕ)
    (hs : ∀ a ∈ A, ∀ b ∈ A, a + b ∉ A) (t : ℕ) : SumFreeSeq :=
  ⟨fun a => decide (a * t ∈ A), by
    intro a b ha hb hab
    rw [decide_eq_true_eq] at ha hb hab
    exact hs _ ha _ hb (by simpa only [add_mul] using hab)⟩

theorem approximate_probability {δ ε : ℝ}
    (hosts : ∀ B : Finset ℕ, B.Nonempty → (∀ t ∈ B, 0 < t) →
      ∃ A ⊆ B, (∀ a ∈ A, ∀ b ∈ A, a + b ∉ A) ∧ δ * B.card ≤ A.card)
    (S : Finset ℕ) (hS : ∀ a ∈ S, 0 < a) (hε : 0 < ε) :
    ∃ μ : ProbabilityMeasure SumFreeSeq,
      ∀ a ∈ S, δ - ε ≤ (μ : Measure SumFreeSeq).real (coord a) := by
  classical
  obtain ⟨B, A, hB, _, _, hA, hf⟩ := finite_marginals hosts S hS hε
  let μ₀ : Measure ℕ := Measure.uniformOfFinset B
  have hBcard : 0 < B.card := Finset.card_pos.mpr hB
  have : IsProbabilityMeasure μ₀ := ⟨by
    simp only [μ₀, Measure.uniformOfFinset_apply, Set.mem_univ, Finset.filter_true]
    exact ENNReal.div_self (by exact_mod_cast hBcard.ne') (by simp)⟩
  let f := sample A hA
  have hfmeas : Measurable f := Measurable.of_discrete
  refine ⟨⟨μ₀.map f, inferInstance⟩, ?_⟩
  intro a ha
  change δ - ε ≤ (μ₀.map f).real (coord a)
  have hpre : f ⁻¹' coord a = {t : ℕ | a * t ∈ A} := by
    ext t
    change decide (a * t ∈ A) = true ↔ a * t ∈ A
    simp only [decide_eq_true_eq]
  rw [measureReal_def, Measure.map_apply hfmeas (coord_measurable a), hpre]
  simp only [μ₀, Measure.uniformOfFinset_apply, Set.mem_ofPred_eq, ENNReal.toReal_div,
    ENNReal.toReal_natCast]
  exact (le_div_iff₀ (by exact_mod_cast hBcard)).mpr (hf a ha)

theorem exact_probability {δ : ℝ}
    (hosts : ∀ B : Finset ℕ, B.Nonempty → (∀ t ∈ B, 0 < t) →
      ∃ A ⊆ B, (∀ a ∈ A, ∀ b ∈ A, a + b ∉ A) ∧ δ * B.card ≤ A.card) :
    ∃ μ : ProbabilityMeasure SumFreeSeq,
      ∀ a, 0 < a → ENNReal.ofReal δ ≤ (μ : Measure SumFreeSeq) (coord a) := by
  classical
  let I := {a : ℕ // 0 < a} × {ε : ℝ // 0 < ε}
  let C (i : I) := {μ : ProbabilityMeasure SumFreeSeq |
    δ - i.2.val ≤ (μ : Measure SumFreeSeq).real (coord i.1.val)}
  have hclosed (i : I) : IsClosed (C i) :=
    isClosed_le continuous_const (continuous_marginal i.1.val)
  have hfinite (T : Finset I) : (⋂ i ∈ T, C i).Nonempty := by
    have hex : ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ T, ε ≤ i.2.val := by
      induction T using Finset.induction_on with
      | empty => exact ⟨1, zero_lt_one, by simp⟩
      | @insert i T hi ih =>
          obtain ⟨ε, hε, hT⟩ := ih
          refine ⟨min ε i.2.val, lt_min hε i.2.property, ?_⟩
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact min_le_right _ _
          · exact (min_le_left _ _).trans (hT j hj)
    obtain ⟨ε, hε, hT⟩ := hex
    let S := T.image fun i => i.1.val
    have hS (a : ℕ) (ha : a ∈ S) : 0 < a := by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      exact i.1.property
    obtain ⟨μ, hμ⟩ := approximate_probability hosts S hS hε
    refine ⟨μ, Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun hi => ?_⟩
    change δ - i.2.val ≤ (μ : Measure SumFreeSeq).real (coord i.1.val)
    exact (sub_le_sub_left (hT i hi) δ).trans (hμ i.1.val (Finset.mem_image_of_mem _ hi))
  obtain ⟨μ, hμ⟩ := CompactSpace.iInter_nonempty hclosed hfinite
  refine ⟨μ, fun a ha => (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr ?_⟩
  change δ ≤ (μ : Measure SumFreeSeq).real (coord a)
  by_contra! h
  let ε := (δ - (μ : Measure SumFreeSeq).real (coord a)) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hle : δ - ε ≤ (μ : Measure SumFreeSeq).real (coord a) :=
    Set.mem_iInter.mp hμ (⟨a, ha⟩, ⟨ε, hε⟩)
  dsimp [ε] at hle
  linarith

end Erdos792Folner
end

section

open Filter MeasureTheory
open scoped BigOperators ENNReal

namespace Erdos792Measure

/-- Sum-freeness on the nonnegative integers. In particular, a sum-free set cannot contain zero. -/
def SumFree (A : Set ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a + b ∉ A

/-- The density of the multiples of `N!` lying in `A`, among its first `n` positive multiples. -/
noncomputable def factorialDensity (A : Set ℕ) (N n : ℕ) : ℝ≥0∞ := by
  classical
  exact (n : ℝ≥0∞)⁻¹ * ∑ a ∈ Finset.Icc 1 n, if N.factorial * a ∈ A then 1 else 0

open scoped Classical in
theorem factorialDensity_eq_card_div (A : Set ℕ) (N n : ℕ) :
    factorialDensity A N n =
      (((Finset.Icc 1 n).filter (fun a => N.factorial * a ∈ A)).card : ℝ≥0∞) / n := by
  simp [factorialDensity, ENNReal.div_eq_inv_mul]

/-- First take upper density with the modulus held fixed, then let its factorial index grow. -/
noncomputable def factorialUpperDensity (A : Set ℕ) : ℝ≥0∞ :=
  limsup (fun N => limsup (factorialDensity A N) atTop) atTop

theorem factorialDensity_le_one (A : Set ℕ) (N n : ℕ) :
    factorialDensity A N n ≤ 1 := by
  classical
  rw [factorialDensity_eq_card_div]
  apply (ENNReal.div_le_iff_le_mul (Or.inr (by simp)) (Or.inr one_ne_zero)).2
  rw [one_mul, Nat.cast_le]
  simpa [Nat.card_Icc] using
    Finset.card_filter_le (s := Finset.Icc 1 n) (p := fun a => N.factorial * a ∈ A)

variable {Ω : Type*} [MeasurableSpace Ω]

private noncomputable def membershipIndicator (A : Ω → Set ℕ) (a : ℕ) : Ω → ℝ≥0∞ :=
  {ω | a ∈ A ω}.indicator 1

private theorem membershipIndicator_measurable {A : Ω → Set ℕ}
    (hA : ∀ a : ℕ, MeasurableSet {ω | a ∈ A ω}) (a : ℕ) :
    Measurable (membershipIndicator A a) :=
  measurable_one.indicator (hA a)

omit [MeasurableSpace Ω] in
private theorem factorialDensity_eq_average (A : Ω → Set ℕ) (N n : ℕ) (ω : Ω) :
    factorialDensity (A ω) N n =
      (n : ℝ≥0∞)⁻¹ * ∑ a ∈ Finset.Icc 1 n, membershipIndicator A (N.factorial * a) ω := by
  classical
  simp only [factorialDensity, membershipIndicator, Set.indicator_apply, Set.mem_ofPred_eq,
    Pi.one_apply]

private theorem measurable_factorialDensity {A : Ω → Set ℕ}
    (hA : ∀ a : ℕ, MeasurableSet {ω | a ∈ A ω}) (N n : ℕ) :
    Measurable (fun ω => factorialDensity (A ω) N n) := by
  simp_rw [factorialDensity_eq_average]
  exact measurable_const.mul (Finset.measurable_fun_sum _ fun a _ =>
    membershipIndicator_measurable hA (N.factorial * a))

private theorem measurable_limsup {f : ℕ → Ω → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) :
    Measurable (fun ω => limsup (fun n => f n ω) atTop) := by
  simp only [limsup_eq_iInf_iSup_of_nat']
  exact Measurable.iInf (fun N => Measurable.iSup (fun k => hf (k + N)))

private theorem limsup_le_one {f : ℕ → ℝ≥0∞} (hf : ∀ n, f n ≤ 1) : limsup f atTop ≤ 1 := by
  rw [limsup_eq_iInf_iSup_of_nat']
  exact (iInf_le _ 0).trans (iSup_le fun n => hf (n + 0))

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private theorem marginal_le_average {A : Ω → Set ℕ} {δ : ℝ≥0∞}
    (hA : ∀ a : ℕ, MeasurableSet {ω | a ∈ A ω})
    (hm : ∀ a : ℕ, 0 < a → δ ≤ μ {ω | a ∈ A ω}) (N n : ℕ) (hn : 0 < n) :
    δ ≤ ∫⁻ ω, factorialDensity (A ω) N n ∂μ := by
  simp_rw [factorialDensity_eq_average]
  rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun a _ =>
      membershipIndicator_measurable hA (N.factorial * a)),
    lintegral_finsetSum _ (fun a _ => membershipIndicator_measurable hA (N.factorial * a))]
  simp only [membershipIndicator, lintegral_indicator_one (hA _)]
  rw [← ENNReal.div_eq_inv_mul,
    ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr hn.ne'))
      (Or.inl (ENNReal.natCast_ne_top n))]
  calc
    δ * (n : ℝ≥0∞) = ∑ a ∈ Finset.Icc 1 n, δ := by
      simp [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, mul_comm]
    _ ≤ ∑ a ∈ Finset.Icc 1 n, μ {ω | N.factorial * a ∈ A ω} := by
      exact Finset.sum_le_sum fun a ha => hm _
        (Nat.mul_pos (Nat.factorial_pos N) ((Finset.mem_Icc.mp ha).1))

private theorem le_lintegral_limsup {f : ℕ → Ω → ℝ≥0∞} {δ : ℝ≥0∞}
    (hf : ∀ n, Measurable (f n)) (hf_le : ∀ n ω, f n ω ≤ 1)
    (hδ : ∀ᶠ n in atTop, δ ≤ ∫⁻ ω, f n ω ∂μ) :
    δ ≤ ∫⁻ ω, limsup (fun n => f n ω) atTop ∂μ :=
  (le_limsup_of_frequently_le' hδ.frequently).trans
    (limsup_lintegral_le (fun _ => 1) hf (fun n => ae_of_all μ (hf_le n)) (by simp))

/-- Two applications of reverse Fatou preserve a common lower bound for all positive marginals. -/
theorem le_lintegral_factorialUpperDensity {A : Ω → Set ℕ} {δ : ℝ≥0∞}
    (hA : ∀ a : ℕ, MeasurableSet {ω | a ∈ A ω})
    (hm : ∀ a : ℕ, 0 < a → δ ≤ μ {ω | a ∈ A ω}) :
    δ ≤ ∫⁻ ω, factorialUpperDensity (A ω) ∂μ := by
  apply le_lintegral_limsup μ
  · intro N
    exact measurable_limsup (measurable_factorialDensity hA N)
  · intro N ω
    exact limsup_le_one (factorialDensity_le_one (A ω) N)
  · apply Eventually.of_forall
    intro N
    apply le_lintegral_limsup μ (measurable_factorialDensity hA N)
      (fun n ω => factorialDensity_le_one (A ω) N n)
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact marginal_le_average μ hA hm N n hn

/-- A deterministic upper bound for sum-free sets is also a bound for uniformly large marginals
of any probability on such sets. -/
theorem marginal_le_factorial_density_bound {A : Ω → Set ℕ} {δ c : ℝ≥0∞}
    (hA : ∀ a : ℕ, MeasurableSet {ω | a ∈ A ω})
    (hSumFree : ∀ᵐ ω ∂μ, SumFree (A ω))
    (hm : ∀ a : ℕ, 0 < a → δ ≤ μ {ω | a ∈ A ω})
    (hbound : ∀ B : Set ℕ, SumFree B → factorialUpperDensity B ≤ c) : δ ≤ c := by
  refine (le_lintegral_factorialUpperDensity μ hA hm).trans ?_
  simpa [lintegral_const] using
    (lintegral_mono_ae (g := fun _ => c) (hSumFree.mono fun ω hω => hbound (A ω) hω))

/-- Marginals strictly above `c` give a sum-free set whose iterated upper density exceeds `c`. -/
theorem exists_sumFree_with_factorialUpperDensity_gt {A : Ω → Set ℕ} {δ c : ℝ≥0∞}
    (hA : ∀ a : ℕ, MeasurableSet {ω | a ∈ A ω})
    (hSumFree : ∀ᵐ ω ∂μ, SumFree (A ω))
    (hm : ∀ a : ℕ, 0 < a → δ ≤ μ {ω | a ∈ A ω}) (hc : c < δ) :
    ∃ B : Set ℕ, SumFree B ∧ c < factorialUpperDensity B := by
  by_contra! h
  exact hc.not_ge (marginal_le_factorial_density_bound μ hA hSumFree hm h)


end Erdos792Measure
end

section

open Filter
open scoped ENNReal

namespace Erdos792Measure

/-- The positive integers whose `N!`-multiples lie in `A`. -/
def positiveFactorialQuotient (A : Set ℕ) (N : ℕ) : Set ℤ :=
  {z | 0 < z ∧ N.factorial * z.toNat ∈ A}

open scoped Classical in
theorem factorialDensity_toReal_eq_int_card_div (A : Set ℕ) (N n : ℕ) :
    (factorialDensity A N n).toReal =
      (((Finset.Icc 1 (n : ℤ)).filter (· ∈ positiveFactorialQuotient A N)).card : ℝ) / n := by
  let e : ℕ ↪ ℤ := ⟨Int.ofNat, Int.ofNat_injective⟩
  have heq : (((Finset.Icc 1 n).filter (fun a => N.factorial * a ∈ A)).map e) =
      (Finset.Icc 1 (n : ℤ)).filter (· ∈ positiveFactorialQuotient A N) := by
    ext z
    constructor
    · intro hz
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hz
      obtain ⟨haI, haA⟩ := Finset.mem_filter.mp ha
      obtain ⟨ha₁, han⟩ := Finset.mem_Icc.mp haI
      change (a : ℤ) ∈ (Finset.Icc 1 (n : ℤ)).filter (· ∈ positiveFactorialQuotient A N)
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by exact_mod_cast ha₁,
        by exact_mod_cast han⟩, ?_⟩
      change 0 < (a : ℤ) ∧ N.factorial * (a : ℤ).toNat ∈ A
      exact ⟨by omega, by simpa using haA⟩
    · intro hz
      obtain ⟨hzI, hzA⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz₁, hzn⟩ := Finset.mem_Icc.mp hzI
      have hcast : (z.toNat : ℤ) = z := Int.toNat_of_nonneg (by omega)
      exact Finset.mem_map.mpr ⟨z.toNat, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hzA.2⟩, hcast⟩
  have hcard := congrArg Finset.card heq
  rw [Finset.card_map] at hcard
  simp [factorialDensity_eq_card_div, hcard]

private theorem positiveFactorialQuotient_sumFree {A : Set ℕ} (hA : SumFree A) (N : ℕ) :
    ∀ a ∈ positiveFactorialQuotient A N, ∀ b ∈ positiveFactorialQuotient A N,
      a + b ∉ positiveFactorialQuotient A N := by
  intro a ha b hb hab
  exact hA (N.factorial * a.toNat) ha.2 (N.factorial * b.toNat) hb.2 (by
    simpa only [Int.toNat_add ha.1.le hb.1.le, Nat.mul_add] using hab.2)

private theorem frequently_lt_limsup {f : ℕ → ℝ≥0∞} {r : ℝ≥0∞}
    (h : r < limsup f atTop) : ∃ᶠ n in atTop, r < f n := by
  by_contra hn
  have he : ∀ᶠ n in atTop, f n ≤ r := by
    simpa only [Filter.Frequently, not_not, not_lt] using hn
  exact h.not_ge (limsup_le_of_le (by isBoundedDefault) he)

private theorem exists_positive_factorial_mem {A : Set ℕ} {M : ℕ}
    (h : 0 < limsup (factorialDensity A M) atTop) :
    ∃ a : ℕ, 0 < a ∧ M.factorial * a ∈ A := by
  classical
  by_contra! hno
  have hzero (n : ℕ) : factorialDensity A M n = 0 := by
    unfold factorialDensity
    rw [Finset.sum_eq_zero (fun a ha => ite_eq_right (hno a (Finset.mem_Icc.mp ha).1)), mul_zero]
  have hfun : factorialDensity A M = fun _ => 0 := funext hzero
  simp [hfun] at h

private theorem positiveFactorialQuotient_contains_multiples {A : Set ℕ} {r : ℝ≥0∞}
    (h : ∃ᶠ M in atTop, r < limsup (factorialDensity A M) atTop) (N : ℕ) :
    ∀ d : ℤ, 0 < d → ∃ z ∈ positiveFactorialQuotient A N, d ∣ z := by
  intro d hd
  have hdn : 0 < d.toNat := by omega
  obtain ⟨M, hM, hMlarge⟩ := (h.and_eventually (eventually_ge_atTop (d.toNat * N.factorial))).exists
  obtain ⟨a, ha, haA⟩ := exists_positive_factorial_mem (lt_of_le_of_lt bot_le hM)
  obtain ⟨k, hk⟩ := Nat.dvd_factorial (Nat.mul_pos hdn (Nat.factorial_pos N)) hMlarge
  let q := d.toNat * (k * a)
  have hqmul : N.factorial * q = M.factorial * a := by
    rw [hk]
    dsimp [q]
    ac_rfl
  have hq : 0 < q := by
    by_contra! hq
    have hq0 : q = 0 := Nat.eq_zero_of_le_zero hq
    rw [hq0, mul_zero] at hqmul
    exact (Nat.mul_pos (Nat.factorial_pos M) ha).ne' hqmul.symm
  refine ⟨(q : ℤ), ⟨by exact_mod_cast hq, ?_⟩, ?_⟩
  · simpa only [Int.toNat_natCast, hqmul] using haA
  · refine ⟨(↑(k * a) : ℤ), ?_⟩
    simp only [q, Nat.cast_mul, Int.toNat_of_nonneg hd.le]

open scoped Classical in
/-- Apply an ordinary upper-density bound for sets meeting every positive modulus to the
positive factorial quotients of a sum-free set. -/
theorem factorialUpperDensity_le_one_third_of_int_bound
    (hbound : ∀ B : Set ℤ, (∀ a ∈ B, ∀ b ∈ B, a + b ∉ B) → (∀ a ∈ B, 0 < a) →
      (∀ d : ℤ, 0 < d → ∃ z ∈ B, d ∣ z) →
      ∀ r : ℝ, (1 : ℝ) / 3 < r → ∀ᶠ n : ℕ in atTop,
        (((Finset.Icc 1 (n : ℤ)).filter (· ∈ B)).card : ℝ) / n < r)
    {A : Set ℕ} (hA : SumFree A) : factorialUpperDensity A ≤ (1 : ℝ≥0∞) / 3 := by
  by_contra! h
  have hfreq := frequently_lt_limsup h
  obtain ⟨N, hN⟩ := hfreq.exists
  let u := limsup (factorialDensity A N) atTop
  have hu : u ≤ 1 := limsup_le_of_le (by isBoundedDefault)
    (Eventually.of_forall (factorialDensity_le_one A N))
  have hufin : u ≠ ∞ := ne_top_of_le_ne_top (by simp) hu
  have huR : (1 : ℝ) / 3 < u.toReal := by
    simpa using (ENNReal.toReal_lt_toReal (by norm_num) hufin).2 hN
  obtain ⟨r, hr, hru⟩ := exists_between huR
  have h₀r : 0 ≤ r := by linarith
  have hr' : ENNReal.ofReal r < u := (ENNReal.ofReal_lt_iff_lt_toReal h₀r hufin).2 hru
  have hquot := hbound (positiveFactorialQuotient A N)
    (positiveFactorialQuotient_sumFree hA N) (fun _ hz => hz.1)
    (positiveFactorialQuotient_contains_multiples hfreq N) r hr
  refine hr'.not_ge (limsup_le_of_le (by isBoundedDefault) ?_)
  filter_upwards [hquot] with n hn
  rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top (by simp) (factorialDensity_le_one A N n))]
  exact ENNReal.ofReal_le_ofReal (by simpa only [factorialDensity_toReal_eq_int_card_div] using hn.le)


end Erdos792Measure
end

section

open MeasureTheory
open scoped ENNReal

namespace Erdos792HostMeasure

/-- The factorial-density bound and the compact marginal construction give a finite host. -/
theorem finite_nat_host
    (hbound : ∀ A : Set ℕ, Erdos792Measure.SumFree A →
      Erdos792Measure.factorialUpperDensity A ≤ ENNReal.ofReal (1 / 3))
    {δ : ℝ} (hδ : 1 / 3 < δ) :
    ∃ H : Finset ℕ, H.Nonempty ∧ (∀ a ∈ H, 0 < a) ∧
      ∀ B ⊆ H, (∀ a ∈ B, ∀ b ∈ B, a + b ∉ B) → (B.card : ℝ) ≤ δ * H.card := by
  by_contra! h
  have hosts (B : Finset ℕ) (hB : B.Nonempty) (hpos : ∀ a ∈ B, 0 < a) :
      ∃ A ⊆ B, (∀ a ∈ A, ∀ b ∈ A, a + b ∉ A) ∧ δ * B.card ≤ A.card := by
    obtain ⟨A, hsub, hsf, hsize⟩ := h B hB hpos
    exact ⟨A, hsub, hsf, hsize.le⟩
  obtain ⟨μp, hm⟩ := Erdos792Folner.exact_probability hosts
  let μ : Measure Erdos792Folner.SumFreeSeq := μp
  let decode (x : Erdos792Folner.SumFreeSeq) : Set ℕ := {a | x.val a = true}
  have hmeas (a : ℕ) : MeasurableSet {ω | a ∈ decode ω} := Erdos792Folner.coord_measurable a
  have hs : ∀ᵐ ω ∂μ, Erdos792Measure.SumFree (decode ω) :=
    Filter.Eventually.of_forall fun x a ha b hb => x.property a b ha hb
  have hle := Erdos792Measure.marginal_le_factorial_density_bound μ hmeas hs hm hbound
  have hr := ENNReal.toReal_mono (by simp : ENNReal.ofReal (1 / 3) ≠ ⊤) hle
  rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ δ), ENNReal.toReal_ofReal (by norm_num)] at hr
  exact hδ.not_ge hr

/-- Dilation and order on positive integers allow the finite host to be viewed in `ℤ`. -/
theorem finite_int_host
    (hbound : ∀ A : Set ℕ, Erdos792Measure.SumFree A →
      Erdos792Measure.factorialUpperDensity A ≤ ENNReal.ofReal (1 / 3))
    {δ : ℝ} (hδ : 1 / 3 < δ) :
    ∃ H : Finset ℤ, H.Nonempty ∧ (∀ a ∈ H, 0 < a) ∧
      ∀ B ⊆ H, (∀ a ∈ B, ∀ b ∈ B, a + b ∉ B) → (B.card : ℝ) ≤ δ * H.card := by
  obtain ⟨H, hH, hp, hhost⟩ := finite_nat_host hbound hδ
  let e : ℕ ↪ ℤ := ⟨Int.ofNat, Int.ofNat_injective⟩
  refine ⟨H.map e, hH.map, ?_, ?_⟩
  · intro a ha
    obtain ⟨n, hn, rfl⟩ := Finset.mem_map.mp ha
    change (0 : ℤ) < (n : ℤ)
    exact_mod_cast hp n hn
  · intro B hB hs
    let C := H.filter (fun x => e x ∈ B)
    have hCsub : C ⊆ H := Finset.filter_subset _ _
    have hCsf : ∀ a ∈ C, ∀ b ∈ C, a + b ∉ C := by
      intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      have hab' := (Finset.mem_filter.mp hab).2
      exact hs (e a) ha' (e b) hb' (by
        change ((a : ℤ) + (b : ℤ)) ∈ B
        change ((a + b : ℕ) : ℤ) ∈ B at hab'
        rwa [Nat.cast_add] at hab')
    have heq : C.map e = B := by
      ext x
      constructor
      · intro hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
        exact (Finset.mem_filter.mp ha).2
      · intro hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp (hB hx)
        exact Finset.mem_map.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hx⟩, rfl⟩
    rw [← heq, Finset.card_map, Finset.card_map]
    exact hhost C hCsub hCsf


end Erdos792HostMeasure
end

section

open Filter
open scoped BigOperators

namespace Erdos792Host

private def SumFree (B : Finset ℤ) : Prop :=
  ∀ a ∈ B, ∀ b ∈ B, a + b ∉ B

private def Controls (A : Finset ℤ) (bound : ℝ) : Prop :=
  ∀ B ⊆ A, SumFree B → (B.card : ℝ) ≤ bound

private theorem sumFree_of_subset {A B : Finset ℤ} (h : B ⊆ A) (hs : SumFree A) :
    SumFree B := by
  intro a ha b hb hab
  exact hs a (h ha) b (h hb) (h hab)

private theorem controls_union {A H : Finset ℤ} {u v : ℝ}
    (hd : Disjoint A H) (hu : Controls A u) (hv : Controls H v) : Controls (A ∪ H) (u + v) := by
  intro B hB hs
  have left : B ∩ A ⊆ B := Finset.inter_subset_left
  have right : B ∩ H ⊆ B := Finset.inter_subset_left
  have hleft := hu (B ∩ A) Finset.inter_subset_right (sumFree_of_subset left hs)
  have hright := hv (B ∩ H) Finset.inter_subset_right (sumFree_of_subset right hs)
  have hdis : Disjoint (B ∩ A) (B ∩ H) :=
    hd.mono Finset.inter_subset_right Finset.inter_subset_right
  have hsplit : (B ∩ A) ∪ (B ∩ H) = B := by
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hB]
  calc
    (B.card : ℝ) = ((B ∩ A).card : ℝ) + (B ∩ H).card := by
      exact_mod_cast (congrArg Finset.card hsplit).symm.trans (Finset.card_union_of_disjoint hdis)
    _ ≤ u + v := add_le_add hleft hright

private def dilation (d : ℤ) (hd : 0 < d) : ℤ ↪ ℤ :=
  ⟨fun x => d * x, mul_right_injective₀ hd.ne'⟩

private theorem controls_dilation {H : Finset ℤ} {bound : ℝ} (hc : Controls H bound)
    {d : ℤ} (hd : 0 < d) : Controls (H.map (dilation d hd)) bound := by
  intro B hB hs
  let e := dilation d hd
  let C := H.filter (fun x => e x ∈ B)
  have hsub : C ⊆ H := Finset.filter_subset _ _
  have hsC : SumFree C := by
    intro a ha b hb hab
    have hma := (Finset.mem_filter.mp ha).2
    have hmb := (Finset.mem_filter.mp hb).2
    have hmab := (Finset.mem_filter.mp hab).2
    exact hs (e a) hma (e b) hmb (by simpa only [e, dilation, Function.Embedding.coeFn_mk, mul_add] using hmab)
  have himage : C.map e = B := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      exact (Finset.mem_filter.mp ha).2
    · intro hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp (hB hx)
      exact Finset.mem_map.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hx⟩, rfl⟩
  rw [← himage, Finset.card_map]
  exact hc C hsub hsC

private theorem exists_multiplied_host {H : Finset ℤ} {bound : ℝ}
    (hpos : ∀ a ∈ H, 0 < a) (hc : Controls H bound) (t : ℕ) :
    ∃ A : Finset ℤ, A.card = t * H.card ∧ (∀ a ∈ A, 0 < a) ∧ Controls A (t * bound) := by
  induction t with
  | zero =>
    refine ⟨∅, by simp, by simp, ?_⟩
    intro B hB _
    rw [Finset.subset_empty.mp hB]
    simp
  | succ t ih =>
    obtain ⟨A, hcard, hApos, hActrl⟩ := ih
    let d : ℤ := 1 + ∑ a ∈ A, a
    have hd : 0 < d := by
      have hs : 0 ≤ ∑ a ∈ A, a := Finset.sum_nonneg fun a ha => (hApos a ha).le
      dsimp [d]
      omega
    let e := dilation d hd
    have hdis : Disjoint A (H.map e) := by
      apply Finset.disjoint_left.mpr
      intro x hxA hxH
      obtain ⟨b, hbH, rfl⟩ := Finset.mem_map.mp hxH
      have hsum : e b ≤ ∑ a ∈ A, a :=
        Finset.single_le_sum (fun a ha => (hApos a ha).le) hxA
      have hprod : d ≤ d * b := by
        have hb : (1 : ℤ) ≤ b := by have := hpos b hbH; omega
        simpa using mul_le_mul_of_nonneg_left hb hd.le
      change d * b ≤ ∑ a ∈ A, a at hsum
      have heq : d = 1 + ∑ a ∈ A, a := rfl
      omega
    refine ⟨A ∪ H.map e, ?_, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hdis, hcard, Finset.card_map, Nat.succ_mul]
    · intro a ha
      rcases Finset.mem_union.mp ha with ha | ha
      · exact hApos a ha
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
        exact mul_pos hd (hpos b hb)
    · simpa only [Nat.cast_succ, add_mul, one_mul] using controls_union hdis hActrl (controls_dilation hc hd)

/-- A single finite positive host at each accuracy suffices for the eventual upper bound. -/
theorem eventual_upper_of_finite_hosts
    (hosts : ∀ ε : ℝ, 0 < ε → ∃ H : Finset ℤ, H.Nonempty ∧ (∀ a ∈ H, 0 < a) ∧
      Controls H ((1 / 3 + ε) * H.card)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∃ A : Finset ℤ, A.card = n ∧ Controls A ((1 / 3 + ε) * n) := by
  intro ε hε
  let r : ℝ := 1 / 3 + ε / 2
  have hr : 0 ≤ r := by dsimp [r]; linarith
  obtain ⟨H, hH, hpos, hc⟩ := hosts (ε / 2) (by linarith)
  have hlarge : ∀ᶠ n : ℕ in atTop, r * H.card ≤ (ε / 2) * n := by
    have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (r * H.card / (ε / 2))
    exact ht.mono fun n hn => (div_le_iff₀ (by linarith : 0 < ε / 2)).mp hn |>.trans_eq (mul_comm _ _)
  filter_upwards [hlarge] with n hn
  let t := n / H.card + 1
  have hm : 0 < H.card := Finset.card_pos.mpr hH
  have hn_le : n ≤ t * H.card := by
    dsimp [t]
    rw [Nat.add_mul, one_mul]
    have he := Nat.mod_add_div n H.card
    have hmod := Nat.mod_lt n hm
    rw [Nat.mul_comm H.card (n / H.card)] at he
    omega
  have htm : t * H.card ≤ n + H.card := by
    dsimp [t]
    rw [Nat.add_mul, one_mul]
    have he := Nat.mod_add_div n H.card
    rw [Nat.mul_comm H.card (n / H.card)] at he
    omega
  obtain ⟨A, hcard, _, hctrl⟩ := exists_multiplied_host hpos hc t
  obtain ⟨A', hsub, hcard'⟩ := Finset.exists_subset_card_eq (hcard ▸ hn_le)
  refine ⟨A', hcard', ?_⟩
  intro B hB hsf
  have htreal : (t : ℝ) * H.card ≤ (n : ℝ) + H.card := by exact_mod_cast htm
  calc
    (B.card : ℝ) ≤ (t : ℝ) * (r * H.card) := hctrl B (hB.trans hsub) hsf
    _ = r * ((t : ℝ) * H.card) := by ring
    _ ≤ r * ((n : ℝ) + H.card) := mul_le_mul_of_nonneg_left htreal hr
    _ ≤ (1 / 3 + ε) * n := by dsimp [r] at *; linarith


end Erdos792Host


open Filter
open scoped Topology

namespace Erdos792Bridge

private def SumFree (B : Finset ℤ) : Prop :=
  ∀ a ∈ B, ∀ b ∈ B, a + b ∉ B

private noncomputable def maxSumFreeSize (A : Finset ℤ) : ℕ := by
  classical
  exact (A.powerset.filter SumFree).sup Finset.card

private noncomputable def minMaxSumFreeSize (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ A : Finset ℤ, A.card = n ∧ maxSumFreeSize A = k}

private theorem maxSumFreeSize_ge {A B : Finset ℤ}
    (hB : B ⊆ A) (hs : SumFree B) : B.card ≤ maxSumFreeSize A := by
  classical
  apply Finset.le_sup (f := Finset.card)
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB, hs⟩

private theorem maxSumFreeSize_le {A : Finset ℤ} {k : ℕ}
    (h : ∀ B ⊆ A, SumFree B → B.card ≤ k) : maxSumFreeSize A ≤ k := by
  classical
  apply Finset.sup_le
  intro B hB
  obtain ⟨hsub, hsf⟩ := Finset.mem_filter.mp hB
  exact h B (Finset.mem_powerset.mp hsub) hsf

private theorem exists_minimizer (n : ℕ) :
    ∃ A : Finset ℤ, A.card = n ∧ maxSumFreeSize A = minMaxSumFreeSize n := by
  let embed : ℕ ↪ ℤ := ⟨Int.ofNat, Int.ofNat_injective⟩
  let A := (Finset.range n).map embed
  have ha : A.card = n := by simp [A]
  let sizes := {k : ℕ | ∃ A : Finset ℤ, A.card = n ∧ maxSumFreeSize A = k}
  change sInf sizes ∈ sizes
  exact Nat.sInf_mem ⟨maxSumFreeSize A, A, ha, rfl⟩

private theorem le_maxSumFreeSize {n : ℕ} {A : Finset ℤ}
    (h : A.card = n) : minMaxSumFreeSize n ≤ maxSumFreeSize A :=
  Nat.sInf_le ⟨A, h, rfl⟩

/-- The two concrete combinatorial estimates imply the exact frozen inequalities. -/
theorem frozen_from_estimates
    (lower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ A : Finset ℤ, A.card = n →
        ∃ B ⊆ A, SumFree B ∧ (n : ℝ) / 3 + c * Real.log (Real.log n) ≤ B.card)
    (upper : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∃ A : Finset ℤ, A.card = n ∧ ∀ B ⊆ A, SumFree B →
        (B.card : ℝ) ≤ (1 / 3 + ε) * n) :
    (
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
open scoped Topology in
let f (n : ℕ) := sInf {k : ℕ | ∃ A : Finset ℤ, A.card = n ∧
  (A.powerset.filter (fun B => ∀ a ∈ B, ∀ b ∈ B, a+b ∉ B)).sup Finset.card = k};
(∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (n : ℝ)/3 + c*Real.log (Real.log n) ≤ (f n : ℝ)) ∧
  Tendsto (fun n : ℕ => (f n : ℝ)/n) atTop (𝓝 ((1 : ℝ)/3))
) := by
  classical
  change (∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    (n : ℝ) / 3 + c * Real.log (Real.log n) ≤ (minMaxSumFreeSize n : ℝ)) ∧
    Tendsto (fun n : ℕ => (minMaxSumFreeSize n : ℝ) / n) atTop (𝓝 (1 / 3))
  obtain ⟨c, hc, hlow⟩ := lower
  have hmin : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) / 3 + c * Real.log (Real.log n) ≤ minMaxSumFreeSize n := by
    filter_upwards [hlow] with n hn
    obtain ⟨A, hA, hminA⟩ := exists_minimizer n
    obtain ⟨B, hBA, hsf, hsize⟩ := hn A hA
    exact hsize.trans (by exact_mod_cast hminA ▸ maxSumFreeSize_ge hBA hsf)
  refine ⟨⟨c, hc, hmin⟩, ?_⟩
  apply tendsto_order.mpr
  constructor
  · intro l hl
    have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
    filter_upwards [hlog, hmin, eventually_ge_atTop (1 : ℕ)] with n hn hN hnpos
    have hnonneg : 0 ≤ c * Real.log (Real.log n) :=
      mul_nonneg hc.le (Real.log_nonneg hn)
    have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    exact hl.trans_le ((le_div_iff₀ hp).mpr (by linarith))
  · intro u hu
    let ε : ℝ := (u - 1 / 3) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    filter_upwards [upper ε hε, eventually_ge_atTop (1 : ℕ)] with n hn hnpos
    obtain ⟨A, hA, hupper⟩ := hn
    have hbound : (maxSumFreeSize A : ℝ) ≤ (1 / 3 + ε) * n := by
      classical
      unfold maxSumFreeSize
      have hne : (A.powerset.filter SumFree).Nonempty :=
        ⟨∅, by simp [SumFree]⟩
      obtain ⟨B, hB, hEq⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
      have ⟨hsub, hsf⟩ := Finset.mem_filter.mp hB
      rw [hEq]
      exact hupper B (Finset.mem_powerset.mp hsub) hsf
    have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hN : (minMaxSumFreeSize n : ℝ) ≤ maxSumFreeSize A := by
      exact_mod_cast le_maxSumFreeSize hA
    refine ((div_le_iff₀ hp).mpr (hN.trans hbound)).trans_lt ?_
    dsimp [ε]
    linarith



end Erdos792Bridge

namespace Erdos792Bridge

/-- The frozen theorem follows from the uniform lower bound and one finite upper witness at each accuracy. -/
theorem frozen_from_finite_hosts
    (lower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ A : Finset ℤ, A.card = n →
        ∃ B ⊆ A, SumFree B ∧ (n : ℝ) / 3 + c * Real.log (Real.log n) ≤ B.card)
    (hosts : ∀ ε : ℝ, 0 < ε → ∃ H : Finset ℤ, H.Nonempty ∧ (∀ a ∈ H, 0 < a) ∧
      ∀ B ⊆ H, SumFree B → (B.card : ℝ) ≤ (1 / 3 + ε) * H.card) :
    (
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
open scoped Topology in
let f (n : ℕ) := sInf {k : ℕ | ∃ A : Finset ℤ, A.card = n ∧
  (A.powerset.filter (fun B => ∀ a ∈ B, ∀ b ∈ B, a+b ∉ B)).sup Finset.card = k};
(∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (n : ℝ)/3 + c*Real.log (Real.log n) ≤ (f n : ℝ)) ∧
  Tendsto (fun n : ℕ => (f n : ℝ)/n) atTop (𝓝 ((1 : ℝ)/3))
) :=
  frozen_from_estimates lower (Erdos792Host.eventual_upper_of_finite_hosts hosts)


end Erdos792Bridge

namespace Erdos792Bridge

/-- Deleting zero changes the finite cardinality by at most one, absorbed by the logarithmic surplus. -/
theorem lower_of_nonzero_hosts
    (lower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ A : Finset ℤ, A.card = n → 0 ∉ A →
        ∃ B ⊆ A, SumFree B ∧ (n : ℝ) / 3 + c * Real.log (Real.log n) ≤ B.card) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ A : Finset ℤ, A.card = n →
        ∃ B ⊆ A, SumFree B ∧ (n : ℝ) / 3 + c * Real.log (Real.log n) ≤ B.card := by
  obtain ⟨c, hc, hlow⟩ := lower
  refine ⟨c / 2, by positivity, ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hlow
  have hdiverges : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop (max 2 N + 1),
    hdiverges.eventually_ge_atTop (2 * (1 / (3 : ℝ) / c + Real.log 2))] with n hn hlarge
  intro A hcard
  let A' := A.erase 0
  let m := A'.card
  have hnm : n ≤ m + 1 := by
    by_cases hz : 0 ∈ A
    · have h := Finset.card_erase_add_one hz
      exact (hcard ▸ h).symm.le
    · simp [m, A', Finset.erase_eq_of_notMem hz, hcard]
  have hm : 2 ≤ m := by omega
  have hmN : N ≤ m := by omega
  obtain ⟨B, hBA, hf, hsize⟩ := hN m hmN A' rfl (by simp [A'])
  refine ⟨B, hBA.trans (Finset.erase_subset _ _), hf, ?_⟩
  have hmReal : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hnPos : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hnmReal : (n : ℝ) ≤ m + 1 := by exact_mod_cast hnm
  have hsquare : (n : ℝ) ≤ (m : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ (m : ℝ) - 2) (by linarith : 0 ≤ (m : ℝ) + 1)]
  have hlog : Real.log (n : ℝ) ≤ 2 * Real.log (m : ℝ) := by
    have hl := Real.log_le_log (show (0 : ℝ) < n by linarith) hsquare
    simpa [Real.log_pow] using hl
  have hloglog : Real.log (Real.log (n : ℝ)) ≤ Real.log 2 + Real.log (Real.log (m : ℝ)) := by
    have hl := Real.log_le_log (Real.log_pos hnPos) hlog
    rwa [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.log_pos (by linarith : 1 < (m : ℝ))).ne'] at hl
  have hsurplus : (1 / 3 : ℝ) + c * Real.log 2 ≤ (c / 2) * Real.log (Real.log (n : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hlarge (by positivity : 0 ≤ c / 2)
    have heq : c * (1 / (3 : ℝ) / c) = 1 / 3 := by field_simp
    linarith
  have hlmul := mul_le_mul_of_nonneg_left hloglog hc.le
  linarith


end Erdos792Bridge

namespace Erdos792Bridge

/-- The nonzero surplus estimate and one positive finite host at each accuracy imply the frozen target. -/
theorem frozen_from_nonzero_estimates
    (lower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ A : Finset ℤ, A.card = n → 0 ∉ A →
        ∃ B ⊆ A, SumFree B ∧ (n : ℝ) / 3 + c * Real.log (Real.log n) ≤ B.card)
    (hosts : ∀ ε : ℝ, 0 < ε → ∃ H : Finset ℤ, H.Nonempty ∧ (∀ a ∈ H, 0 < a) ∧
      ∀ B ⊆ H, SumFree B → (B.card : ℝ) ≤ (1 / 3 + ε) * H.card) :
    (
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
open scoped Topology in
let f (n : ℕ) := sInf {k : ℕ | ∃ A : Finset ℤ, A.card = n ∧
  (A.powerset.filter (fun B => ∀ a ∈ B, ∀ b ∈ B, a+b ∉ B)).sup Finset.card = k};
(∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (n : ℝ)/3 + c*Real.log (Real.log n) ≤ (f n : ℝ)) ∧
  Tendsto (fun n : ℕ => (f n : ℝ)/n) atTop (𝓝 ((1 : ℝ)/3))
) :=
  frozen_from_finite_hosts (lower_of_nonzero_hosts lower) hosts


end Erdos792Bridge
end


open Filter
open scoped ENNReal

namespace Erdos792Bridge

private theorem factorialUpperBound {A : Set ℕ} (hA : Erdos792Measure.SumFree A) :
    Erdos792Measure.factorialUpperDensity A ≤ ENNReal.ofReal (1 / 3) := by
  have h := Erdos792Measure.factorialUpperDensity_le_one_third_of_int_bound
    (fun B hB hp hM r hr => Erdos792Packing.eventual_upper_of_all_steps
      (fun _ _ hι hδ => Erdos792Support.denseAP hι hδ) hB hp hM hr) hA
  have heq : ENNReal.ofReal (1 / 3) = (1 : ℝ≥0∞) / 3 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3)]
    norm_num
  rwa [heq]

/-- The frozen conclusion follows from the lower estimate. The upper estimate is proved above. -/
theorem frozen_from_lower
    (lower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ A : Finset ℤ, A.card = n → 0 ∉ A →
        ∃ B ⊆ A, SumFree B ∧ (n : ℝ) / 3 + c * Real.log (Real.log n) ≤ B.card) :
    (
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
open scoped Topology in
let f (n : ℕ) := sInf {k : ℕ | ∃ A : Finset ℤ, A.card = n ∧
  (A.powerset.filter (fun B => ∀ a ∈ B, ∀ b ∈ B, a+b ∉ B)).sup Finset.card = k};
(∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (n : ℝ)/3 + c*Real.log (Real.log n) ≤ (f n : ℝ)) ∧
  Tendsto (fun n : ℕ => (f n : ℝ)/n) atTop (𝓝 ((1 : ℝ)/3))
) := by
  apply frozen_from_nonzero_estimates lower
  intro ε hε
  exact Erdos792HostMeasure.finite_int_host (fun _ ha => factorialUpperBound ha) (by linarith)


end Erdos792Bridge
end

section

/-
Copyright 2026 HongJin HE
Adapted from erdos-lean at efede9693a3192e324bc092e5510f16a2aff1804 for the pinned toolchain and single-file assembly.
https://github.com/hongjin-he/erdos-lean
Licensed under the Apache License, Version 2.0.
Duffin–Schaeffer mathematics due to Dimitris Koukoulopoulos and James Maynard.
-/

-- ErdosLean.DuffinSchaeffer.Statement
section

open MeasureTheory

namespace DuffinSchaeffer

def solutions (ψ : ℕ → ℝ) (α : ℝ) : Set (ℤ × ℕ) :=
  {s | 0 < s.2 ∧ Int.gcd s.1 s.2 = 1 ∧ |α - s.1 / s.2| < ψ s.2 / s.2}

def solutionsLe (ψ : ℕ → ℝ) (α : ℝ) : Set (ℤ × ℕ) :=
  {s | 0 < s.2 ∧ Int.gcd s.1 s.2 = 1 ∧ |α - s.1 / s.2| ≤ ψ s.2 / s.2}

def DSSeriesDiverges (ψ : ℕ → ℝ) : Prop :=
  ¬ Summable (fun q : ℕ => (Nat.totient q : ℝ) * ψ q / q)

def DuffinSchaefferStatement : Prop :=
  ∀ ψ : ℕ → ℝ, (∀ q, 0 ≤ ψ q) →
    ((∀ᵐ α : ℝ, (solutions ψ α).Infinite) ↔ DSSeriesDiverges ψ) ∧
    ((∀ᵐ α : ℝ, (solutionsLe ψ α).Infinite) ↔ DSSeriesDiverges ψ) ∧
    ((∀ᵐ α ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), (solutions ψ α).Infinite) ↔
      DSSeriesDiverges ψ) ∧
    (¬ DSSeriesDiverges ψ → ∀ᵐ α : ℝ, (solutionsLe ψ α).Finite)

def Erdos999Statement : Prop :=
  ∀ f : ℕ → ℕ,
    (∀ᵐ α : ℝ, (solutions (fun q => (f q : ℝ)) α).Infinite) ↔
      DSSeriesDiverges (fun q => (f q : ℝ))

end DuffinSchaeffer

end

-- ErdosLean.DuffinSchaeffer.Defs
section

open MeasureTheory Filter Finset

namespace DuffinSchaeffer

noncomputable def weight (ψ : ℕ → ℝ) (q : ℕ) : ℝ := (Nat.totient q : ℝ) * ψ q / q

theorem dsSeriesDiverges_iff (ψ : ℕ → ℝ) : DSSeriesDiverges ψ ↔ ¬ Summable (weight ψ) :=
  Iff.rfl

noncomputable def capψ (ψ : ℕ → ℝ) (q : ℕ) : ℝ := min (ψ q) ((q : ℝ) / (2 * Nat.totient q))

noncomputable def Aq (ψ : ℕ → ℝ) (q : ℕ) : Set UnitAddCircle :=
  approxAddOrderOf UnitAddCircle q (ψ q / q)

noncomputable def Mqr (ψ : ℕ → ℝ) (q r : ℕ) : ℝ := max (r * ψ q) (q * ψ r)

def coprimePart (a b : ℕ) : ℕ := (a / Nat.gcd a b) * (b / Nat.gcd a b)

noncomputable def Lsum (t : ℝ) (a b : ℕ) : ℝ :=
  ∑ p ∈ (coprimePart a b).primeFactors.filter (fun p : ℕ => t ≤ (p : ℝ)), (1 : ℝ) / p

noncomputable def Pfac (ψ : ℕ → ℝ) (q r : ℕ) : ℝ :=
  ∏ p ∈ (coprimePart q r).primeFactors.filter (fun p : ℕ => Mqr ψ q r / Nat.gcd q r < (p : ℝ)),
    (1 + 1 / (p : ℝ))

noncomputable def Et (ψ : ℕ → ℝ) (X Y : ℕ) (t : ℝ) : Finset (ℕ × ℕ) :=
  (Icc X Y ×ˢ Icc X Y).filter
    (fun e => Mqr ψ e.1 e.2 ≤ t * Nat.gcd e.1 e.2 ∧ 10 ≤ Lsum t e.1 e.2)

noncomputable def T0 : ℝ := (10 : ℝ) ^ (2000 : ℕ)

noncomputable def K40 : ℝ := (10 : ℝ) ^ (40 : ℕ)

def wsum (μ : ℕ → ℝ) (S : Finset ℕ) : ℝ := ∑ v ∈ S, μ v

def esum (μ : ℕ → ℝ) (E : Finset (ℕ × ℕ)) : ℝ := ∑ e ∈ E, μ e.1 * μ e.2

def vslice (S : Finset ℕ) (p k : ℕ) : Finset ℕ := S.filter (fun v => v.factorization p = k)

structure GCDGraph where
  μ : ℕ → ℝ
  V : Finset ℕ
  W : Finset ℕ
  E : Finset (ℕ × ℕ)
  P : Finset ℕ
  f : ℕ → ℕ
  g : ℕ → ℕ
  μ_nonneg : ∀ n, 0 ≤ μ n
  V_pos : ∀ v ∈ V, 0 < v
  W_pos : ∀ w ∈ W, 0 < w
  E_sub : E ⊆ V ×ˢ W
  P_prime : ∀ p ∈ P, p.Prime

  dvd_V : ∀ p ∈ P, ∀ v ∈ V, p ^ f p ∣ v
  dvd_W : ∀ p ∈ P, ∀ w ∈ W, p ^ g p ∣ w

  gcd_E : ∀ p ∈ P, ∀ e ∈ E, (Nat.gcd e.1 e.2).factorization p = min (f p) (g p)

  exact_V : ∀ p ∈ P, f p ≠ g p → ∀ v ∈ V, v.factorization p = f p
  exact_W : ∀ p ∈ P, f p ≠ g p → ∀ w ∈ W, w.factorization p = g p

namespace GCDGraph

variable (G : GCDGraph)

def Nontrivial : Prop := 0 < esum G.μ G.E

noncomputable def density : ℝ := esum G.μ G.E / (wsum G.μ G.V * wsum G.μ G.W)

def nbhdV (v : ℕ) : Finset ℕ := G.W.filter (fun w => (v, w) ∈ G.E)

def nbhdW (w : ℕ) : Finset ℕ := G.V.filter (fun v => (v, w) ∈ G.E)

def fgDist (p : ℕ) : ℕ := (G.f p - G.g p) + (G.g p - G.f p)

noncomputable def qualityFactor (p : ℕ) : ℝ :=
  (p : ℝ) ^ G.fgDist p /
    ((1 - (if G.f p = G.g p ∧ 1 ≤ G.f p then 1 / (p : ℝ) else 0)) ^ 2 *
      (1 - 1 / (p : ℝ) ^ ((31 : ℝ) / 30)) ^ 10)

noncomputable def quality : ℝ :=
  G.density ^ 10 * wsum G.μ G.V * wsum G.μ G.W * ∏ p ∈ G.P, G.qualityFactor p

def R : Finset ℕ := (G.E.biUnion (fun e => (Nat.gcd e.1 e.2).primeFactors)) \ G.P

def IsSharp (p : ℕ) : Prop :=
  ∃ k : ℕ, (1 - K40 / p) * wsum G.μ G.V ≤ wsum G.μ (vslice G.V p k) ∧
    (1 - K40 / p) * wsum G.μ G.W ≤ wsum G.μ (vslice G.W p k)

open scoped Classical in

noncomputable def Rsharp : Finset ℕ := G.R.filter G.IsSharp

open scoped Classical in

noncomputable def Rflat : Finset ℕ := G.R.filter (fun p => ¬ G.IsSharp p)

def aProd : ℕ := ∏ p ∈ G.P, p ^ G.f p

def bProd : ℕ := ∏ p ∈ G.P, p ^ G.g p

def IsSubgraph (G' G : GCDGraph) : Prop :=
  G'.μ = G.μ ∧ G'.V ⊆ G.V ∧ G'.W ⊆ G.W ∧ G'.E ⊆ G.E ∧ G.P ⊆ G'.P ∧
    ∀ p ∈ G.P, G'.f p = G.f p ∧ G'.g p = G.g p

def induce (V' W' : Finset ℕ) (E' : Finset (ℕ × ℕ)) (hV : V' ⊆ G.V) (hW : W' ⊆ G.W)
    (hE : E' ⊆ G.E) (hE' : E' ⊆ V' ×ˢ W') : GCDGraph where
  μ := G.μ
  V := V'
  W := W'
  E := E'
  P := G.P
  f := G.f
  g := G.g
  μ_nonneg := G.μ_nonneg
  V_pos := fun v hv => G.V_pos v (hV hv)
  W_pos := fun w hw => G.W_pos w (hW hw)
  E_sub := hE'
  P_prime := G.P_prime
  dvd_V := fun p hp v hv => G.dvd_V p hp v (hV hv)
  dvd_W := fun p hp w hw => G.dvd_W p hp w (hW hw)
  gcd_E := fun p hp e he => G.gcd_E p hp e (hE he)
  exact_V := fun p hp hfg v hv => G.exact_V p hp hfg v (hV hv)
  exact_W := fun p hp hfg w hw => G.exact_W p hp hfg w (hW hw)

def restrictPrime (p k l : ℕ) (hp : p.Prime) (hpP : p ∉ G.P) : GCDGraph where
  μ := G.μ
  V := vslice G.V p k
  W := vslice G.W p l
  E := G.E.filter (fun e => e.1.factorization p = k ∧ e.2.factorization p = l)
  P := insert p G.P
  f := Function.update G.f p k
  g := Function.update G.g p l
  μ_nonneg := G.μ_nonneg
  V_pos := fun v hv => G.V_pos v (Finset.mem_filter.1 hv).1
  W_pos := fun w hw => G.W_pos w (Finset.mem_filter.1 hw).1
  E_sub := by
    intro e he
    obtain ⟨he, h1, h2⟩ := Finset.mem_filter.1 he
    obtain ⟨hv, hw⟩ := Finset.mem_product.1 (G.E_sub he)
    exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hv, h1⟩, Finset.mem_filter.2 ⟨hw, h2⟩⟩
  P_prime := by
    intro q hq
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact hp
    · exact G.P_prime q hq
  dvd_V := by
    intro q hq v hv
    obtain ⟨hv, hvk⟩ := Finset.mem_filter.1 hv
    rcases Finset.mem_insert.1 hq with rfl | hq'
    · rw [Function.update_self, ← hvk]
      exact Nat.ordProj_dvd v q
    · have hne : q ≠ p := fun h => hpP (h ▸ hq')
      rw [Function.update_of_ne hne]
      exact G.dvd_V q hq' v hv
  dvd_W := by
    intro q hq w hw
    obtain ⟨hw, hwl⟩ := Finset.mem_filter.1 hw
    rcases Finset.mem_insert.1 hq with rfl | hq'
    · rw [Function.update_self, ← hwl]
      exact Nat.ordProj_dvd w q
    · have hne : q ≠ p := fun h => hpP (h ▸ hq')
      rw [Function.update_of_ne hne]
      exact G.dvd_W q hq' w hw
  gcd_E := by
    intro q hq e he0
    obtain ⟨he, h1, h2⟩ := Finset.mem_filter.1 he0
    rcases Finset.mem_insert.1 hq with hqp | hq'
    · subst hqp
      obtain ⟨hv, hw⟩ := Finset.mem_product.1 (G.E_sub he)
      have hv0 : e.1 ≠ 0 := (G.V_pos _ hv).ne'
      have hw0 : e.2 ≠ 0 := (G.W_pos _ hw).ne'
      rw [Function.update_self, Function.update_self, Nat.factorization_gcd hv0 hw0,
        Finsupp.inf_apply, h1, h2]
    · have hne : q ≠ p := fun h => hpP (h ▸ hq')
      rw [Function.update_of_ne hne, Function.update_of_ne hne]
      exact G.gcd_E q hq' e he
  exact_V := by
    intro q hq hfg v hv
    obtain ⟨hv, hvk⟩ := Finset.mem_filter.1 hv
    rcases Finset.mem_insert.1 hq with rfl | hq'
    · rw [Function.update_self]
      exact hvk
    · have hne : q ≠ p := fun h => hpP (h ▸ hq')
      rw [Function.update_of_ne hne, Function.update_of_ne hne] at hfg
      rw [Function.update_of_ne hne]
      exact G.exact_V q hq' hfg v hv
  exact_W := by
    intro q hq hfg w hw
    obtain ⟨hw, hwl⟩ := Finset.mem_filter.1 hw
    rcases Finset.mem_insert.1 hq with rfl | hq'
    · rw [Function.update_self]
      exact hwl
    · have hne : q ≠ p := fun h => hpP (h ▸ hq')
      rw [Function.update_of_ne hne, Function.update_of_ne hne] at hfg
      rw [Function.update_of_ne hne]
      exact G.exact_W q hq' hfg w hw

theorem prime_of_mem_R {p : ℕ} (h : p ∈ G.R) : p.Prime := by
  obtain ⟨h1, -⟩ := Finset.mem_sdiff.1 h
  obtain ⟨e, -, he⟩ := Finset.mem_biUnion.1 h1
  exact Nat.prime_of_mem_primeFactors he

theorem not_mem_P_of_mem_R {p : ℕ} (h : p ∈ G.R) : p ∉ G.P := (Finset.mem_sdiff.1 h).2

def HighDegree : Prop :=
  (∀ v ∈ G.V, 9 * G.density / 10 * wsum G.μ G.W ≤ wsum G.μ (G.nbhdV v)) ∧
    (∀ w ∈ G.W, 9 * G.density / 10 * wsum G.μ G.V ≤ wsum G.μ (G.nbhdW w))

def newUnequal (G' G : GCDGraph) : ℕ := ((G'.P \ G.P).filter (fun p => G'.f p ≠ G'.g p)).card

end GCDGraph

end DuffinSchaeffer

end

-- ErdosLean.DuffinSchaeffer.Parts.GraphBasics
section

open Finset

namespace DuffinSchaeffer

namespace GCDGraph

theorem alt_wsum_nonneg {μ : ℕ → ℝ} (hμ : ∀ n, 0 ≤ μ n) (S : Finset ℕ) : 0 ≤ wsum μ S :=
  Finset.sum_nonneg (fun i _ => hμ i)

theorem alt_esum_nonneg {μ : ℕ → ℝ} (hμ : ∀ n, 0 ≤ μ n) (E : Finset (ℕ × ℕ)) :
    0 ≤ esum μ E :=
  Finset.sum_nonneg (fun _ _ => mul_nonneg (hμ _) (hμ _))

theorem alt_wsum_mono {μ : ℕ → ℝ} (hμ : ∀ n, 0 ≤ μ n) {S T : Finset ℕ} (h : S ⊆ T) :
    wsum μ S ≤ wsum μ T :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _ => hμ i)

theorem alt_esum_le {μ : ℕ → ℝ} (hμ : ∀ n, 0 ≤ μ n) {E : Finset (ℕ × ℕ)} {V W : Finset ℕ}
    (h : E ⊆ V ×ˢ W) : esum μ E ≤ wsum μ V * wsum μ W := by
  have h1 : esum μ E ≤ esum μ (V ×ˢ W) :=
    Finset.sum_le_sum_of_subset_of_nonneg h (fun e _ _ => mul_nonneg (hμ _) (hμ _))
  refine h1.trans (le_of_eq ?_)
  unfold esum wsum
  rw [Finset.sum_product, Finset.sum_mul_sum]

theorem alt_c_pos {p : ℕ} (hp : p.Prime) : 0 < 1 - 1 / (p : ℝ) ^ ((31 : ℝ) / 30) := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have h2 : (1 : ℝ) < (p : ℝ) ^ ((31 : ℝ) / 30) := Real.one_lt_rpow h1 (by norm_num)
  have h3 : 1 / (p : ℝ) ^ ((31 : ℝ) / 30) < 1 := by
    rw [div_lt_one (by linarith)]; exact h2
  linarith

theorem alt_c_le_one (p : ℕ) : 1 - 1 / (p : ℝ) ^ ((31 : ℝ) / 30) ≤ 1 := by
  have : 0 ≤ 1 / (p : ℝ) ^ ((31 : ℝ) / 30) := by positivity
  linarith

theorem alt_qf_pos (G : GCDGraph) {p : ℕ} (hp : p.Prime) : 0 < G.qualityFactor p := by
  unfold qualityFactor
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hc := alt_c_pos hp
  have hd : 0 < 1 - (if G.f p = G.g p ∧ 1 ≤ G.f p then 1 / (p : ℝ) else 0) := by
    split_ifs
    · have : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; exact h1
      linarith
    · norm_num
  positivity

theorem alt_prodqf_pos (G : GCDGraph) : 0 < ∏ p ∈ G.P, G.qualityFactor p :=
  Finset.prod_pos (fun p hp => G.alt_qf_pos (G.P_prime p hp))

theorem IsSubgraph.refl (G : GCDGraph) : G.IsSubgraph G := by
  exact ⟨rfl, subset_rfl, subset_rfl, subset_rfl, subset_rfl, fun p _ => ⟨rfl, rfl⟩⟩

theorem IsSubgraph.trans {G₁ G₂ G₃ : GCDGraph} (h₁ : G₁.IsSubgraph G₂) (h₂ : G₂.IsSubgraph G₃) :
    G₁.IsSubgraph G₃ := by
  obtain ⟨a1, b1, c1, d1, e1, f1⟩ := h₁
  obtain ⟨a2, b2, c2, d2, e2, f2⟩ := h₂
  exact ⟨a1.trans a2, b1.trans b2, c1.trans c2, d1.trans d2, e2.trans e1, fun p hp =>
    ⟨(f1 p (e2 hp)).1.trans (f2 p hp).1, (f1 p (e2 hp)).2.trans (f2 p hp).2⟩⟩

theorem R_mono {G' G : GCDGraph} (h : G'.IsSubgraph G) : G'.R ⊆ G.R := by
  intro p hp
  simp only [R, mem_sdiff, mem_biUnion] at hp ⊢
  obtain ⟨⟨e, he, hpe⟩, hnP⟩ := hp
  exact ⟨⟨e, h.2.2.2.1 he, hpe⟩, fun h' => hnP (h.2.2.2.2.1 h')⟩

theorem density_nonneg (G : GCDGraph) : 0 ≤ G.density :=
  div_nonneg (alt_esum_nonneg G.μ_nonneg _)
    (mul_nonneg (alt_wsum_nonneg G.μ_nonneg _) (alt_wsum_nonneg G.μ_nonneg _))

theorem density_le_one (G : GCDGraph) : G.density ≤ 1 :=
  div_le_one_of_le₀ (alt_esum_le G.μ_nonneg G.E_sub)
    (mul_nonneg (alt_wsum_nonneg G.μ_nonneg _) (alt_wsum_nonneg G.μ_nonneg _))

theorem density_pos_iff (G : GCDGraph) : 0 < G.density ↔ G.Nontrivial := by
  constructor
  · intro h
    rcases (alt_esum_nonneg G.μ_nonneg G.E).lt_or_eq with h' | h'
    · exact h'
    · simp [density, ← h'] at h
  · intro h
    exact div_pos h (lt_of_lt_of_le h (alt_esum_le G.μ_nonneg G.E_sub))

theorem wsum_V_pos_of_density_pos (G : GCDGraph) (h : 0 < G.density) : 0 < wsum G.μ G.V := by
  have he : 0 < esum G.μ G.E := (density_pos_iff G).1 h
  have hle := alt_esum_le G.μ_nonneg G.E_sub
  rcases (alt_wsum_nonneg G.μ_nonneg G.V).lt_or_eq with h' | h'
  · exact h'
  · rw [← h'] at hle; simp at hle; linarith

theorem wsum_W_pos_of_density_pos (G : GCDGraph) (h : 0 < G.density) : 0 < wsum G.μ G.W := by
  have he : 0 < esum G.μ G.E := (density_pos_iff G).1 h
  have hle := alt_esum_le G.μ_nonneg G.E_sub
  rcases (alt_wsum_nonneg G.μ_nonneg G.W).lt_or_eq with h' | h'
  · exact h'
  · rw [← h'] at hle; simp at hle; linarith

theorem quality_pos_iff (G : GCDGraph) : 0 < G.quality ↔ 0 < G.density := by
  constructor
  · intro h
    rcases G.density_nonneg.lt_or_eq with h' | h'
    · exact h'
    · exfalso
      unfold quality at h
      rw [← h'] at h
      simp at h
  · intro h
    unfold quality
    have := G.wsum_V_pos_of_density_pos h
    have := G.wsum_W_pos_of_density_pos h
    have := G.alt_prodqf_pos
    positivity

theorem quality_nonneg (G : GCDGraph) : 0 ≤ G.quality := by
  unfold quality
  have := G.density_nonneg
  have := alt_wsum_nonneg G.μ_nonneg G.V
  have := alt_wsum_nonneg G.μ_nonneg G.W
  have := G.alt_prodqf_pos
  positivity

theorem quality_eq (G : GCDGraph) :
    G.quality = esum G.μ G.E ^ 10 / (wsum G.μ G.V ^ 9 * wsum G.μ G.W ^ 9) *
      ∏ p ∈ G.P, G.qualityFactor p := by
  unfold quality density
  rcases eq_or_ne (wsum G.μ G.V) 0 with hS | hS
  · simp [hS]
  rcases eq_or_ne (wsum G.μ G.W) 0 with hT | hT
  · simp [hT]
  rw [div_pow]
  field_simp

theorem restrictPrime_isSubgraph (G : GCDGraph) (p k l : ℕ) (hp : p.Prime) (hpP : p ∉ G.P) :
    (G.restrictPrime p k l hp hpP).IsSubgraph G := by
  refine ⟨rfl, filter_subset _ _, filter_subset _ _, filter_subset _ _, subset_insert _ _,
    fun q hq => ?_⟩
  have hne : q ≠ p := fun h => hpP (h ▸ hq)
  exact ⟨Function.update_of_ne hne _ _, Function.update_of_ne hne _ _⟩

theorem R_restrictPrime_subset (G : GCDGraph) (p k l : ℕ) (hp : p.Prime) (hpP : p ∉ G.P) :
    (G.restrictPrime p k l hp hpP).R ⊆ G.R.erase p := by
  intro q hq
  refine mem_erase.2 ⟨?_, R_mono (G.restrictPrime_isSubgraph p k l hp hpP) hq⟩
  intro h
  rw [h] at hq
  exact (G.restrictPrime p k l hp hpP).not_mem_P_of_mem_R hq (mem_insert_self _ _)

theorem quality_restrictPrime (G : GCDGraph) (p k l : ℕ) (hp : p.Prime) (hpP : p ∉ G.P)
    (hE : 0 < esum G.μ G.E) (hV : 0 < wsum G.μ (vslice G.V p k))
    (hW : 0 < wsum G.μ (vslice G.W p l)) :
    (G.restrictPrime p k l hp hpP).quality =
      G.quality * (esum G.μ (G.restrictPrime p k l hp hpP).E / esum G.μ G.E) ^ 10 *
        (wsum G.μ G.V / wsum G.μ (vslice G.V p k)) ^ 9 *
        (wsum G.μ G.W / wsum G.μ (vslice G.W p l)) ^ 9 *
        ((p : ℝ) ^ ((k - l) + (l - k)) /
          ((1 - (if k = l ∧ 1 ≤ k then 1 / (p : ℝ) else 0)) ^ 2 *
            (1 - 1 / (p : ℝ) ^ ((31 : ℝ) / 30)) ^ 10)) := by
  have hprod : ∏ q ∈ (G.restrictPrime p k l hp hpP).P,
      (G.restrictPrime p k l hp hpP).qualityFactor q =
      ((p : ℝ) ^ ((k - l) + (l - k)) /
          ((1 - (if k = l ∧ 1 ≤ k then 1 / (p : ℝ) else 0)) ^ 2 *
            (1 - 1 / (p : ℝ) ^ ((31 : ℝ) / 30)) ^ 10)) * ∏ q ∈ G.P, G.qualityFactor q := by
    show ∏ q ∈ insert p G.P, _ = _
    rw [prod_insert hpP]
    congr 1
    · simp only [qualityFactor, fgDist, restrictPrime, Function.update_self]
    · apply prod_congr rfl
      intro q hq
      have hne : q ≠ p := fun h => hpP (h ▸ hq)
      simp only [qualityFactor, fgDist, restrictPrime, Function.update_of_ne hne]
  have hS' := hV
  have hT' := hW
  have hS : 0 < wsum G.μ G.V := lt_of_lt_of_le hV (alt_wsum_mono G.μ_nonneg (filter_subset _ _))
  have hT : 0 < wsum G.μ G.W := lt_of_lt_of_le hW (alt_wsum_mono G.μ_nonneg (filter_subset _ _))
  rw [quality_eq, quality_eq G, hprod]
  change esum G.μ (G.restrictPrime p k l hp hpP).E ^ 10 /
    (wsum G.μ (vslice G.V p k) ^ 9 * wsum G.μ (vslice G.W p l) ^ 9) * _ = _
  field_simp

theorem exists_addPrime_zero (G : GCDGraph) (p : ℕ) (hp : p.Prime) (hpP : p ∉ G.P)
    (hpR : p ∉ G.R) :
    ∃ G' : GCDGraph, G'.IsSubgraph G ∧ G'.V = G.V ∧ G'.W = G.W ∧ G'.E = G.E ∧
      G'.P = insert p G.P ∧ G'.f p = 0 ∧ G'.g p = 0 ∧ G'.R ⊆ G.R.erase p ∧
      G.quality ≤ G'.quality ∧ G'.density = G.density := by
  let G' : GCDGraph :=
  { μ := G.μ
    V := G.V
    W := G.W
    E := G.E
    P := insert p G.P
    f := Function.update G.f p 0
    g := Function.update G.g p 0
    μ_nonneg := G.μ_nonneg
    V_pos := G.V_pos
    W_pos := G.W_pos
    E_sub := G.E_sub
    P_prime := by
      intro q hq
      rcases mem_insert.1 hq with rfl | hq
      · exact hp
      · exact G.P_prime q hq
    dvd_V := by
      intro q hq v hv
      rcases mem_insert.1 hq with rfl | hq'
      · simp
      · have hne : q ≠ p := fun h => hpP (h ▸ hq')
        rw [Function.update_of_ne hne]
        exact G.dvd_V q hq' v hv
    dvd_W := by
      intro q hq w hw
      rcases mem_insert.1 hq with rfl | hq'
      · simp
      · have hne : q ≠ p := fun h => hpP (h ▸ hq')
        rw [Function.update_of_ne hne]
        exact G.dvd_W q hq' w hw
    gcd_E := by
      intro q hq e he
      rcases mem_insert.1 hq with rfl | hq'
      · simp only [Function.update_self, min_self]
        apply Finsupp.notMem_support_iff.1
        rw [Nat.support_factorization]
        intro hmem
        exact hpR (mem_sdiff.2 ⟨mem_biUnion.2 ⟨e, he, hmem⟩, hpP⟩)
      · have hne : q ≠ p := fun h => hpP (h ▸ hq')
        rw [Function.update_of_ne hne, Function.update_of_ne hne]
        exact G.gcd_E q hq' e he
    exact_V := by
      intro q hq hfg v hv
      rcases mem_insert.1 hq with rfl | hq'
      · simp at hfg
      · have hne : q ≠ p := fun h => hpP (h ▸ hq')
        rw [Function.update_of_ne hne, Function.update_of_ne hne] at hfg
        rw [Function.update_of_ne hne]
        exact G.exact_V q hq' hfg v hv
    exact_W := by
      intro q hq hfg w hw
      rcases mem_insert.1 hq with rfl | hq'
      · simp at hfg
      · have hne : q ≠ p := fun h => hpP (h ▸ hq')
        rw [Function.update_of_ne hne, Function.update_of_ne hne] at hfg
        rw [Function.update_of_ne hne]
        exact G.exact_W q hq' hfg w hw }
  have hsub : G'.IsSubgraph G := by
    refine ⟨rfl, subset_rfl, subset_rfl, subset_rfl, subset_insert _ _, fun q hq => ?_⟩
    have hne : q ≠ p := fun h => hpP (h ▸ hq)
    exact ⟨Function.update_of_ne hne _ _, Function.update_of_ne hne _ _⟩
  have hqf : G'.qualityFactor p = 1 / (1 - 1 / (p : ℝ) ^ ((31 : ℝ) / 30)) ^ 10 := by
    simp [G', qualityFactor, fgDist]
  have hq : G'.quality = G.quality * G'.qualityFactor p := by
    unfold quality
    rw [show G'.P = insert p G.P from rfl, prod_insert hpP]
    have : ∏ q ∈ G.P, G'.qualityFactor q = ∏ q ∈ G.P, G.qualityFactor q := by
      apply prod_congr rfl
      intro q hq
      have hne : q ≠ p := fun h => hpP (h ▸ hq)
      simp only [G', qualityFactor, fgDist, Function.update_of_ne hne]
    rw [this]
    change G.density ^ 10 * wsum G.μ G.V * wsum G.μ G.W * _ = _
    ring
  have hge : 1 ≤ G'.qualityFactor p := by
    rw [hqf, one_le_div (by have := alt_c_pos hp; positivity)]
    exact pow_le_one₀ (alt_c_pos hp).le (alt_c_le_one p)
  refine ⟨G', hsub, rfl, rfl, rfl, rfl, by simp [G'], by simp [G'], ?_, ?_, rfl⟩
  · intro q hq
    refine mem_erase.2 ⟨?_, R_mono hsub hq⟩
    intro h
    rw [h] at hq
    exact G'.not_mem_P_of_mem_R hq (mem_insert_self _ _)
  · rw [hq]
    exact le_mul_of_one_le_right G.quality_nonneg hge

theorem alt_induce_quality (G : GCDGraph) (V' W' : Finset ℕ) (E' : Finset (ℕ × ℕ))
    (hV : V' ⊆ G.V) (hW : W' ⊆ G.W) (hE : E' ⊆ G.E) (hE' : E' ⊆ V' ×ˢ W') :
    (G.induce V' W' E' hV hW hE hE').quality =
      esum G.μ E' ^ 10 / (wsum G.μ V' ^ 9 * wsum G.μ W' ^ 9) * ∏ p ∈ G.P, G.qualityFactor p :=
  quality_eq _

theorem alt_induce_isSubgraph (G : GCDGraph) (V' W' : Finset ℕ) (E' : Finset (ℕ × ℕ))
    (hV : V' ⊆ G.V) (hW : W' ⊆ G.W) (hE : E' ⊆ G.E) (hE' : E' ⊆ V' ×ˢ W') :
    (G.induce V' W' E' hV hW hE hE').IsSubgraph G :=
  ⟨rfl, hV, hW, hE, subset_rfl, fun _ _ => ⟨rfl, rfl⟩⟩

theorem exists_block_subgraph (G : GCDGraph) (hδ : 0 < G.density) (I J : Finset ℕ)
    (iV jW : ℕ → ℕ) (hI : ∀ v ∈ G.V, iV v ∈ I) (hJ : ∀ w ∈ G.W, jW w ∈ J) :
    ∃ i ∈ I, ∃ j ∈ J, ∃ G' : GCDGraph, G'.IsSubgraph G ∧
      G'.V = G.V.filter (fun v => iV v = i) ∧ G'.W = G.W.filter (fun w => jW w = j) ∧
      G'.E = G.E.filter (fun e => iV e.1 = i ∧ jW e.2 = j) ∧
      G'.P = G.P ∧ G'.f = G.f ∧ G'.g = G.g ∧ 0 < G'.density ∧
      G.density / ((I.card : ℝ) * J.card) ≤ G'.density ∧
      G.quality / ((I.card : ℝ) * J.card) ^ 10 ≤ G'.quality := by
  classical
  have he : 0 < esum G.μ G.E := (density_pos_iff G).1 hδ
  have hS := wsum_V_pos_of_density_pos G hδ
  have hT := wsum_W_pos_of_density_pos G hδ
  have hprod := G.alt_prodqf_pos
  have hVne : G.V.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    simp [wsum, h] at hS
  have hWne : G.W.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    simp [wsum, h] at hT
  obtain ⟨v0, hv0⟩ := hVne
  obtain ⟨w0, hw0⟩ := hWne
  have hIne : I.Nonempty := ⟨iV v0, hI v0 hv0⟩
  have hJne : J.Nonempty := ⟨jW w0, hJ w0 hw0⟩
  set c : ℝ := (I.card : ℝ) * J.card with hc_def
  have hc : 0 < c := by
    have h1 : (0 : ℝ) < I.card := by exact_mod_cast card_pos.2 hIne
    have h2 : (0 : ℝ) < J.card := by exact_mod_cast card_pos.2 hJne
    positivity
  let F : ℕ × ℕ → ℝ := fun ij => esum G.μ (G.E.filter (fun e => iV e.1 = ij.1 ∧ jW e.2 = ij.2))
  have hsum : ∑ ij ∈ I ×ˢ J, F ij = esum G.μ G.E := by
    have hmap : ∀ e ∈ G.E, (fun e : ℕ × ℕ => (iV e.1, jW e.2)) e ∈ I ×ˢ J := by
      intro e he'
      have := mem_product.1 (G.E_sub he')
      exact mem_product.2 ⟨hI _ this.1, hJ _ this.2⟩
    have := Finset.sum_fiberwise_of_maps_to hmap (fun e => G.μ e.1 * G.μ e.2)
    unfold esum at this ⊢
    rw [← this]
    apply sum_congr rfl
    intro ij _
    unfold F esum
    apply sum_congr _ (fun _ _ => rfl)
    apply filter_congr
    intro e _
    simp [Prod.ext_iff]
  obtain ⟨ij, hij, hle⟩ := Finset.exists_le_of_sum_le (hIne.product hJne)
    (show ∑ _ij ∈ I ×ˢ J, esum G.μ G.E / c ≤ ∑ ij ∈ I ×ˢ J, F ij by
      rw [hsum, sum_const, card_product, nsmul_eq_mul]
      push_cast
      rw [← hc_def]
      field_simp
      rfl)
  obtain ⟨hi, hj⟩ := mem_product.1 hij
  set E' := G.E.filter (fun e => iV e.1 = ij.1 ∧ jW e.2 = ij.2) with hE'_def
  set V' := G.V.filter (fun v => iV v = ij.1) with hV'_def
  set W' := G.W.filter (fun w => jW w = ij.2) with hW'_def
  have hE'sub : E' ⊆ V' ×ˢ W' := by
    intro e he'
    obtain ⟨he1, h1, h2⟩ := mem_filter.1 he'
    have := mem_product.1 (G.E_sub he1)
    exact mem_product.2 ⟨mem_filter.2 ⟨this.1, h1⟩, mem_filter.2 ⟨this.2, h2⟩⟩
  have hEij : esum G.μ G.E / c ≤ esum G.μ E' := hle
  have hEpos : 0 < esum G.μ E' := lt_of_lt_of_le (div_pos he hc) hEij
  have hEle : esum G.μ E' ≤ wsum G.μ V' * wsum G.μ W' := alt_esum_le G.μ_nonneg hE'sub
  have hVle : wsum G.μ V' ≤ wsum G.μ G.V := alt_wsum_mono G.μ_nonneg (filter_subset _ _)
  have hWle : wsum G.μ W' ≤ wsum G.μ G.W := alt_wsum_mono G.μ_nonneg (filter_subset _ _)
  have hV0 := alt_wsum_nonneg G.μ_nonneg V'
  have hW0 := alt_wsum_nonneg G.μ_nonneg W'
  have hVW : 0 < wsum G.μ V' * wsum G.μ W' := lt_of_lt_of_le hEpos hEle
  have hVp : 0 < wsum G.μ V' := by
    rcases hV0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hVW; simp at hVW
  have hWp : 0 < wsum G.μ W' := by
    rcases hW0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hVW; simp at hVW
  refine ⟨ij.1, hi, ij.2, hj, G.induce V' W' E' (filter_subset _ _) (filter_subset _ _)
    (filter_subset _ _) hE'sub, alt_induce_isSubgraph _ _ _ _ _ _ _ _, rfl, rfl, rfl, rfl, rfl,
    rfl, (density_pos_iff _).2 hEpos, ?_, ?_⟩
  · show esum G.μ G.E / (wsum G.μ G.V * wsum G.μ G.W) / c ≤
      esum G.μ E' / (wsum G.μ V' * wsum G.μ W')
    calc esum G.μ G.E / (wsum G.μ G.V * wsum G.μ G.W) / c
        = (esum G.μ G.E / c) / (wsum G.μ G.V * wsum G.μ G.W) := by ring
      _ ≤ esum G.μ E' / (wsum G.μ G.V * wsum G.μ G.W) :=
          div_le_div_of_nonneg_right hEij (by positivity)
      _ ≤ esum G.μ E' / (wsum G.μ V' * wsum G.μ W') :=
          div_le_div_of_nonneg_left hEpos.le hVW (mul_le_mul hVle hWle hW0 hS.le)
  · rw [alt_induce_quality, quality_eq]
    calc (esum G.μ G.E ^ 10 / (wsum G.μ G.V ^ 9 * wsum G.μ G.W ^ 9) *
          ∏ p ∈ G.P, G.qualityFactor p) / c ^ 10
        = (esum G.μ G.E / c) ^ 10 / (wsum G.μ G.V ^ 9 * wsum G.μ G.W ^ 9) *
          ∏ p ∈ G.P, G.qualityFactor p := by rw [div_pow]; ring
      _ ≤ esum G.μ E' ^ 10 / (wsum G.μ G.V ^ 9 * wsum G.μ G.W ^ 9) *
          ∏ p ∈ G.P, G.qualityFactor p := by
          gcongr
      _ ≤ esum G.μ E' ^ 10 / (wsum G.μ V' ^ 9 * wsum G.μ W' ^ 9) *
          ∏ p ∈ G.P, G.qualityFactor p := by
          gcongr

theorem alt_real_remove (X Y e a n : ℝ) (hY : 0 < Y) (ha : 0 ≤ a) (haX : a ≤ X) (he : 0 < e)
    (heXY : e ≤ X * Y) (hlt : n < 9 * (e / (X * Y)) / 10 * Y) (he' : e - a * n ≤ (X - a) * Y) :
    e / (X * Y) ≤ (e - a * n) / ((X - a) * Y) ∧
    (e / (X * Y)) ^ 10 * X * Y ≤ ((e - a * n) / ((X - a) * Y)) ^ 10 * (X - a) * Y := by
  have hXY : 0 < X * Y := lt_of_lt_of_le he heXY
  set δ := e / (X * Y) with hδdef
  have hδ : 0 ≤ δ := div_nonneg he.le hXY.le
  have hX : 0 < X := (pos_iff_pos_of_mul_pos hXY).2 hY
  have heq : e = δ * X * Y := by rw [hδdef]; field_simp
  have h1 : a * n ≤ a * (9 * δ / 10 * Y) := mul_le_mul_of_nonneg_left hlt.le ha
  have h2 : a * (9 * δ / 10 * Y) ≤ X * (9 * δ / 10 * Y) :=
    mul_le_mul_of_nonneg_right haX (by positivity)
  have hpos' : 0 < e - a * n := by nlinarith
  have hXa : 0 < X - a := by
    by_contra h
    push Not at h
    have : (X - a) * Y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hY.le
    linarith
  set x := a / (10 * (X - a)) with hx
  have hx0 : 0 ≤ x := by positivity
  have hkey : δ * (1 + x) ≤ (e - a * n) / ((X - a) * Y) := by
    rw [le_div_iff₀ (by positivity)]
    have : δ * (1 + x) * ((X - a) * Y) = δ * X * Y - 9 * δ / 10 * Y * a := by
      rw [hx]; field_simp; ring
    rw [this]; nlinarith
  have hδle : δ ≤ δ * (1 + x) := by nlinarith
  refine ⟨hδle.trans hkey, ?_⟩
  have hb : 1 + ((10 : ℕ) : ℝ) * x ≤ (1 + x) ^ 10 := one_add_mul_le_pow (by linarith) 10
  have h3 : (δ * (1 + x)) ^ 10 ≤ ((e - a * n) / ((X - a) * Y)) ^ 10 :=
    pow_le_pow_left₀ (by positivity) hkey 10
  have h4 : (1 + ((10 : ℕ) : ℝ) * x) * (X - a) = X := by
    rw [hx]; push_cast; field_simp; ring
  calc δ ^ 10 * X * Y = δ ^ 10 * ((1 + ((10 : ℕ) : ℝ) * x) * (X - a)) * Y := by rw [h4]
    _ ≤ δ ^ 10 * ((1 + x) ^ 10 * (X - a)) * Y := by gcongr
    _ = (δ * (1 + x)) ^ 10 * (X - a) * Y := by ring
    _ ≤ _ := by gcongr

theorem alt_esum_split_fst (G : GCDGraph) (v : ℕ) :
    esum G.μ G.E = esum G.μ (G.E.filter (fun e => e.1 ≠ v)) + G.μ v * wsum G.μ (G.nbhdV v) := by
  unfold esum
  rw [← sum_filter_add_sum_filter_not G.E (fun e => e.1 ≠ v)]
  congr 1
  unfold wsum nbhdV
  rw [mul_sum]
  refine Finset.sum_nbij' (fun e => e.2) (fun w => (v, w)) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [mem_filter, not_not] at he ⊢
    obtain ⟨he, rfl⟩ := he
    exact ⟨(mem_product.1 (G.E_sub he)).2, he⟩
  · intro w hw
    simp only [mem_filter, not_not] at hw ⊢
    exact ⟨hw.2, trivial⟩
  · intro e he
    simp only [mem_filter, not_not] at he
    obtain ⟨_, rfl⟩ := he
    rfl
  · intro w _
    rfl
  · intro e he
    simp only [mem_filter, not_not] at he
    obtain ⟨_, rfl⟩ := he
    rfl

theorem alt_esum_split_snd (G : GCDGraph) (w : ℕ) :
    esum G.μ G.E = esum G.μ (G.E.filter (fun e => e.2 ≠ w)) + G.μ w * wsum G.μ (G.nbhdW w) := by
  unfold esum
  rw [← sum_filter_add_sum_filter_not G.E (fun e => e.2 ≠ w)]
  congr 1
  unfold wsum nbhdW
  rw [mul_sum]
  refine Finset.sum_nbij' (fun e => e.1) (fun v => (v, w)) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [mem_filter, not_not] at he ⊢
    obtain ⟨he, rfl⟩ := he
    exact ⟨(mem_product.1 (G.E_sub he)).1, he⟩
  · intro v hv
    simp only [mem_filter, not_not] at hv ⊢
    exact ⟨hv.2, trivial⟩
  · intro e he
    simp only [mem_filter, not_not] at he
    obtain ⟨_, rfl⟩ := he
    rfl
  · intro v _
    rfl
  · intro e he
    simp only [mem_filter, not_not] at he
    obtain ⟨_, rfl⟩ := he
    ring

theorem alt_step10 (G : GCDGraph) (hδ : 0 < G.density) (hH : ¬ G.HighDegree) :
    ∃ G1 : GCDGraph, G1.IsSubgraph G ∧ G1.P = G.P ∧ G1.f = G.f ∧ G1.g = G.g ∧
      G1.V.card + G1.W.card < G.V.card + G.W.card ∧ G.density ≤ G1.density ∧
      G.quality ≤ G1.quality := by
  have he : 0 < esum G.μ G.E := (density_pos_iff G).1 hδ
  have heST := alt_esum_le G.μ_nonneg G.E_sub
  have hS := wsum_V_pos_of_density_pos G hδ
  have hT := wsum_W_pos_of_density_pos G hδ
  have hprod := G.alt_prodqf_pos
  rw [HighDegree, not_and_or] at hH
  rcases hH with hH | hH
  · push Not at hH
    obtain ⟨v, hv, hlt⟩ := hH
    have hE' : G.E.filter (fun e => e.1 ≠ v) ⊆ (G.V.erase v) ×ˢ G.W := by
      intro e he
      rw [mem_filter] at he
      have := mem_product.1 (G.E_sub he.1)
      exact mem_product.2 ⟨mem_erase.2 ⟨he.2, this.1⟩, this.2⟩
    have hsplit := G.alt_esum_split_fst v
    have hVe : wsum G.μ (G.V.erase v) = wsum G.μ G.V - G.μ v := by
      unfold wsum; rw [sum_erase_eq_sub hv]
    have hle' := alt_esum_le G.μ_nonneg hE'
    have hEf : esum G.μ (G.E.filter (fun e => e.1 ≠ v)) =
        esum G.μ G.E - G.μ v * wsum G.μ (G.nbhdV v) := by linarith
    obtain ⟨h1, h2⟩ := alt_real_remove (wsum G.μ G.V) (wsum G.μ G.W) (esum G.μ G.E) (G.μ v)
      (wsum G.μ (G.nbhdV v)) hT (G.μ_nonneg v)
      (single_le_sum (fun i _ => G.μ_nonneg i) hv) he heST hlt
      (by rw [← hEf, ← hVe]; exact hle')
    refine ⟨G.induce (G.V.erase v) G.W _ (erase_subset _ _) subset_rfl (filter_subset _ _) hE',
      alt_induce_isSubgraph _ _ _ _ _ _ _ _, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · show (G.V.erase v).card + G.W.card < _
      rw [card_erase_of_mem hv]
      have := card_pos.2 ⟨v, hv⟩
      omega
    · show G.density ≤ esum G.μ (G.E.filter (fun e => e.1 ≠ v)) /
        (wsum G.μ (G.V.erase v) * wsum G.μ G.W)
      rw [hEf, hVe]; exact h1
    · show G.density ^ 10 * wsum G.μ G.V * wsum G.μ G.W * ∏ p ∈ G.P, G.qualityFactor p ≤
        (esum G.μ (G.E.filter (fun e => e.1 ≠ v)) / (wsum G.μ (G.V.erase v) * wsum G.μ G.W)) ^ 10 *
          wsum G.μ (G.V.erase v) * wsum G.μ G.W * ∏ p ∈ G.P, G.qualityFactor p
      rw [hEf, hVe]
      exact mul_le_mul_of_nonneg_right h2 hprod.le
  · push Not at hH
    obtain ⟨w, hw, hlt⟩ := hH
    have hE' : G.E.filter (fun e => e.2 ≠ w) ⊆ G.V ×ˢ (G.W.erase w) := by
      intro e he
      rw [mem_filter] at he
      have := mem_product.1 (G.E_sub he.1)
      exact mem_product.2 ⟨this.1, mem_erase.2 ⟨he.2, this.2⟩⟩
    have hsplit := G.alt_esum_split_snd w
    have hWe : wsum G.μ (G.W.erase w) = wsum G.μ G.W - G.μ w := by
      unfold wsum; rw [sum_erase_eq_sub hw]
    have hle' := alt_esum_le G.μ_nonneg hE'
    have hEf : esum G.μ (G.E.filter (fun e => e.2 ≠ w)) =
        esum G.μ G.E - G.μ w * wsum G.μ (G.nbhdW w) := by linarith
    have hden : G.density = esum G.μ G.E / (wsum G.μ G.W * wsum G.μ G.V) := by
      rw [density, mul_comm]
    rw [hden] at hlt
    obtain ⟨h1, h2⟩ := alt_real_remove (wsum G.μ G.W) (wsum G.μ G.V) (esum G.μ G.E) (G.μ w)
      (wsum G.μ (G.nbhdW w)) hS (G.μ_nonneg w)
      (single_le_sum (fun i _ => G.μ_nonneg i) hw) he (by rw [mul_comm]; exact heST) hlt
      (by rw [← hEf, ← hWe, mul_comm]; exact hle')
    refine ⟨G.induce G.V (G.W.erase w) _ subset_rfl (erase_subset _ _) (filter_subset _ _) hE',
      alt_induce_isSubgraph _ _ _ _ _ _ _ _, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · show G.V.card + (G.W.erase w).card < _
      rw [card_erase_of_mem hw]
      have := card_pos.2 ⟨w, hw⟩
      omega
    · show G.density ≤ esum G.μ (G.E.filter (fun e => e.2 ≠ w)) /
        (wsum G.μ G.V * wsum G.μ (G.W.erase w))
      rw [hEf, hWe, hden, mul_comm (wsum G.μ G.V)]; exact h1
    · show G.density ^ 10 * wsum G.μ G.V * wsum G.μ G.W * ∏ p ∈ G.P, G.qualityFactor p ≤
        (esum G.μ (G.E.filter (fun e => e.2 ≠ w)) / (wsum G.μ G.V * wsum G.μ (G.W.erase w))) ^ 10 *
          wsum G.μ G.V * wsum G.μ (G.W.erase w) * ∏ p ∈ G.P, G.qualityFactor p
      rw [hEf, hWe, hden, mul_comm (wsum G.μ G.V) (wsum G.μ G.W - G.μ w)]
      have h2' : (esum G.μ G.E / (wsum G.μ G.W * wsum G.μ G.V)) ^ 10 * wsum G.μ G.V *
          wsum G.μ G.W ≤ ((esum G.μ G.E - G.μ w * wsum G.μ (G.nbhdW w)) /
            ((wsum G.μ G.W - G.μ w) * wsum G.μ G.V)) ^ 10 * wsum G.μ G.V *
              (wsum G.μ G.W - G.μ w) := by
        linarith
      exact mul_le_mul_of_nonneg_right h2' hprod.le

theorem exists_highDegree_subgraph (G : GCDGraph) (hδ : 0 < G.density) :
    ∃ G' : GCDGraph, G'.IsSubgraph G ∧ G'.P = G.P ∧ G'.f = G.f ∧ G'.g = G.g ∧
      0 < G'.density ∧ G.density ≤ G'.density ∧ G.quality ≤ G'.quality ∧ G'.HighDegree := by
  suffices H : ∀ n, ∀ G : GCDGraph, G.V.card + G.W.card = n → 0 < G.density →
      ∃ G' : GCDGraph, G'.IsSubgraph G ∧ G'.P = G.P ∧ G'.f = G.f ∧ G'.g = G.g ∧
        0 < G'.density ∧ G.density ≤ G'.density ∧ G.quality ≤ G'.quality ∧ G'.HighDegree from
    H _ G rfl hδ
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G hn hδ
  by_cases hH : G.HighDegree
  · exact ⟨G, IsSubgraph.refl G, rfl, rfl, rfl, hδ, le_rfl, le_rfl, hH⟩
  obtain ⟨G1, hsub, hP, hf, hg, hlt, hδ1, hq1⟩ := alt_step10 G hδ hH
  obtain ⟨G', h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih _ (hn ▸ hlt) G1 rfl (hδ.trans_le hδ1)
  exact ⟨G', h1.trans hsub, h2.trans hP, h3.trans hf, h4.trans hg, h5, hδ1.trans h6,
    hq1.trans h7, h8⟩

theorem alt_real_sparse (S T e e1 A B η : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hAS : A ≤ η * S) (hBT : B ≤ η * T) (he : 0 ≤ e) (hη : 0 < η)
    (he1 : η ^ ((9 : ℝ) / 5) * e < e1) :
    e ^ 10 / (S ^ 9 * T ^ 9) ≤ e1 ^ 10 / (A ^ 9 * B ^ 9) := by
  have hr : (η ^ ((9 : ℝ) / 5)) ^ 10 = η ^ 18 := by
    rw [← Real.rpow_natCast (η ^ ((9 : ℝ) / 5)) 10, ← Real.rpow_mul hη.le,
      show (9 : ℝ) / 5 * ((10 : ℕ) : ℝ) = ((18 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hηr : 0 < η ^ ((9 : ℝ) / 5) := Real.rpow_pos_of_pos hη _
  rcases eq_or_ne (S ^ 9 * T ^ 9) 0 with h0 | h0
  · rw [h0, div_zero]; positivity
  have hST : 0 ≤ S ^ 9 * T ^ 9 := by
    have h1 : 0 ≤ A ^ 9 := by positivity
    have h2 : A ^ 9 ≤ (η * S) ^ 9 := pow_le_pow_left₀ hA.le hAS 9
    have h3 : 0 ≤ B ^ 9 := by positivity
    have h4 : B ^ 9 ≤ (η * T) ^ 9 := pow_le_pow_left₀ hB.le hBT 9
    have h5 : 0 ≤ (η * S) ^ 9 * (η * T) ^ 9 := by
      have := mul_le_mul h2 h4 h3 (h1.trans h2)
      have : 0 ≤ A ^ 9 * B ^ 9 := by positivity
      linarith
    have : (η * S) ^ 9 * (η * T) ^ 9 = η ^ 18 * (S ^ 9 * T ^ 9) := by ring
    rw [this] at h5
    exact nonneg_of_mul_nonneg_right (by linarith) (by positivity : (0:ℝ) < η ^ 18)
  have hSTp : 0 < S ^ 9 * T ^ 9 := lt_of_le_of_ne hST (Ne.symm h0)
  rw [div_le_div_iff₀ hSTp (by positivity)]
  have h2 : A ^ 9 ≤ (η * S) ^ 9 := pow_le_pow_left₀ hA.le hAS 9
  have h4 : B ^ 9 ≤ (η * T) ^ 9 := pow_le_pow_left₀ hB.le hBT 9
  calc e ^ 10 * (A ^ 9 * B ^ 9) ≤ e ^ 10 * ((η * S) ^ 9 * (η * T) ^ 9) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul h2 h4 (by positivity) ((by positivity : (0:ℝ) ≤ A ^ 9).trans h2)
    _ = (η ^ ((9 : ℝ) / 5) * e) ^ 10 * (S ^ 9 * T ^ 9) := by
        rw [show (η ^ ((9 : ℝ) / 5) * e) ^ 10 = η ^ 18 * e ^ 10 by rw [mul_pow, hr]]; ring
    _ ≤ e1 ^ 10 * (S ^ 9 * T ^ 9) := by
        apply mul_le_mul_of_nonneg_right _ hSTp.le
        exact pow_le_pow_left₀ (by positivity) he1.le 10

theorem alt_step115 (G : GCDGraph) (hδ : 0 < G.density) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (hA : ¬ ∀ A ⊆ G.V, ∀ B ⊆ G.W, wsum G.μ A ≤ η * wsum G.μ G.V → wsum G.μ B ≤ η * wsum G.μ G.W →
        esum G.μ (G.E.filter (fun e => e.1 ∈ A ∧ e.2 ∈ B)) ≤ η ^ ((9 : ℝ) / 5) * esum G.μ G.E) :
    ∃ G1 : GCDGraph, G1.IsSubgraph G ∧ G1.P = G.P ∧ G1.f = G.f ∧ G1.g = G.g ∧
      G1.V.card + G1.W.card < G.V.card + G.W.card ∧ 0 < G1.density ∧
      G.quality ≤ G1.quality := by
  have he : 0 < esum G.μ G.E := (density_pos_iff G).1 hδ
  have hS := wsum_V_pos_of_density_pos G hδ
  have hT := wsum_W_pos_of_density_pos G hδ
  have hprod := G.alt_prodqf_pos
  push Not at hA
  obtain ⟨A, hAV, B, hBW, hAS, hBT, hlt⟩ := hA
  set E1 := G.E.filter (fun e => e.1 ∈ A ∧ e.2 ∈ B) with hE1
  have hE1sub : E1 ⊆ A ×ˢ B := by
    intro e he'
    obtain ⟨_, h1, h2⟩ := mem_filter.1 he'
    exact mem_product.2 ⟨h1, h2⟩
  have hηr : 0 < η ^ ((9 : ℝ) / 5) := Real.rpow_pos_of_pos hη0 _
  have he1 : 0 < esum G.μ E1 := lt_of_le_of_lt (by positivity) hlt
  have hle := alt_esum_le G.μ_nonneg hE1sub
  have hA0 := alt_wsum_nonneg G.μ_nonneg A
  have hB0 := alt_wsum_nonneg G.μ_nonneg B
  have hAB : 0 < wsum G.μ A * wsum G.μ B := lt_of_lt_of_le he1 hle
  have hAp : 0 < wsum G.μ A := by
    rcases hA0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hAB; simp at hAB
  have hBp : 0 < wsum G.μ B := by
    rcases hB0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hAB; simp at hAB
  have hAne : A ≠ G.V := by
    rintro rfl
    nlinarith
  have hBne : B ≠ G.W := by
    rintro rfl
    nlinarith
  have hAc : A.card < G.V.card := card_lt_card (hAV.ssubset_of_ne hAne)
  have hBc : B.card < G.W.card := card_lt_card (hBW.ssubset_of_ne hBne)
  refine ⟨G.induce A B E1 hAV hBW (filter_subset _ _) hE1sub,
    alt_induce_isSubgraph _ _ _ _ _ _ _ _, rfl, rfl, rfl, by show A.card + B.card < _; omega,
    (density_pos_iff _).2 he1, ?_⟩
  rw [alt_induce_quality, quality_eq]
  exact mul_le_mul_of_nonneg_right (alt_real_sparse _ _ _ _ _ _ η hAp hBp hAS hBT he.le hη0 hlt)
    hprod.le

theorem exists_sparse_small_sets_subgraph (G : GCDGraph) (hδ : 0 < G.density) (η : ℝ)
    (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ G' : GCDGraph, G'.IsSubgraph G ∧ G'.P = G.P ∧ G'.f = G.f ∧ G'.g = G.g ∧
      0 < G'.density ∧ G.quality ≤ G'.quality ∧
      ∀ A ⊆ G'.V, ∀ B ⊆ G'.W, wsum G.μ A ≤ η * wsum G.μ G'.V → wsum G.μ B ≤ η * wsum G.μ G'.W →
        esum G.μ (G'.E.filter (fun e => e.1 ∈ A ∧ e.2 ∈ B)) ≤ η ^ ((9 : ℝ) / 5) * esum G.μ G'.E := by
  suffices H : ∀ n, ∀ G : GCDGraph, G.V.card + G.W.card = n → 0 < G.density →
      ∃ G' : GCDGraph, G'.IsSubgraph G ∧ G'.P = G.P ∧ G'.f = G.f ∧ G'.g = G.g ∧
        0 < G'.density ∧ G.quality ≤ G'.quality ∧
        ∀ A ⊆ G'.V, ∀ B ⊆ G'.W, wsum G.μ A ≤ η * wsum G.μ G'.V →
          wsum G.μ B ≤ η * wsum G.μ G'.W →
          esum G.μ (G'.E.filter (fun e => e.1 ∈ A ∧ e.2 ∈ B)) ≤
            η ^ ((9 : ℝ) / 5) * esum G.μ G'.E from
    H _ G rfl hδ
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G hn hδ
  by_cases hA : ∀ A ⊆ G.V, ∀ B ⊆ G.W, wsum G.μ A ≤ η * wsum G.μ G.V →
      wsum G.μ B ≤ η * wsum G.μ G.W →
      esum G.μ (G.E.filter (fun e => e.1 ∈ A ∧ e.2 ∈ B)) ≤ η ^ ((9 : ℝ) / 5) * esum G.μ G.E
  · exact ⟨G, IsSubgraph.refl G, rfl, rfl, rfl, hδ, le_rfl, hA⟩
  obtain ⟨G1, hsub, hP, hf, hg, hlt, hδ1, hq1⟩ := alt_step115 G hδ η hη0 hη1 hA
  obtain ⟨G', h1, h2, h3, h4, h5, h7, h8⟩ := ih _ (hn ▸ hlt) G1 rfl hδ1
  have hμ : G1.μ = G.μ := hsub.1
  rw [hμ] at h8
  exact ⟨G', h1.trans hsub, h2.trans hP, h3.trans hf, h4.trans hg, h5, hq1.trans h7, h8⟩

end GCDGraph

end DuffinSchaeffer

end

-- ErdosLean.DuffinSchaeffer.Parts.Unbalanced
section

open Finset

namespace DuffinSchaeffer

namespace GCDGraph

namespace Unbalanced

lemma sum_pow_le_tsum {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) (T : Finset ℕ) :
    ∑ i ∈ T, y ^ i ≤ (1 - y)⁻¹ := by
  rw [← tsum_geometric_of_lt_one hy0 hy1]
  exact (summable_geometric_of_lt_one hy0 hy1).sum_le_tsum T (fun i _ => pow_nonneg hy0 i)

lemma sum_pow_dist_le {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) (S : Finset ℕ) (k : ℕ) :
    ∑ l ∈ S, y ^ ((k - l) + (l - k)) ≤ 2 * (1 - y)⁻¹ := by
  rw [← Finset.sum_filter_add_sum_filter_not S (fun l => k ≤ l)]
  have h1 : ∑ l ∈ S.filter (fun l => k ≤ l), y ^ ((k - l) + (l - k)) ≤ (1 - y)⁻¹ := by
    have : ∑ l ∈ S.filter (fun l => k ≤ l), y ^ ((k - l) + (l - k)) =
        ∑ i ∈ (S.filter (fun l => k ≤ l)).image (fun l => l - k), y ^ i := by
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro l hl
        have : k ≤ l := (Finset.mem_filter.1 hl).2
        rw [Nat.sub_eq_zero_of_le this, zero_add]
      · intro a ha b hb hab
        have ha' := (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).2
        have hb' := (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).2
        simp only at hab
        omega
    rw [this]
    exact sum_pow_le_tsum hy0 hy1 _
  have h2 : ∑ l ∈ S.filter (fun l => ¬ k ≤ l), y ^ ((k - l) + (l - k)) ≤ (1 - y)⁻¹ := by
    have : ∑ l ∈ S.filter (fun l => ¬ k ≤ l), y ^ ((k - l) + (l - k)) =
        ∑ i ∈ (S.filter (fun l => ¬ k ≤ l)).image (fun l => k - l), y ^ i := by
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro l hl
        have : ¬ k ≤ l := (Finset.mem_filter.1 hl).2
        rw [Nat.sub_eq_zero_of_le (show l ≤ k by omega), add_zero]
      · intro a ha b hb hab
        have ha' := (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).2
        have hb' := (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).2
        simp only at hab
        omega
    rw [this]
    exact sum_pow_le_tsum hy0 hy1 _
  linarith

lemma wsum_pos_of_esum_pos {μ : ℕ → ℝ} (hμ : ∀ n, 0 ≤ μ n) {V W : Finset ℕ}
    {E : Finset (ℕ × ℕ)} (hE : E ⊆ V ×ˢ W) (h : 0 < esum μ E) :
    0 < wsum μ V ∧ 0 < wsum μ W := by
  have hV0 : 0 ≤ wsum μ V := Finset.sum_nonneg (fun v _ => hμ v)
  have hW0 : 0 ≤ wsum μ W := Finset.sum_nonneg (fun v _ => hμ v)
  refine ⟨lt_of_le_of_ne hV0 ?_, lt_of_le_of_ne hW0 ?_⟩
  · intro h0
    unfold wsum at h0
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => hμ v)).1 h0.symm
    have : esum μ E = 0 := Finset.sum_eq_zero (fun e he => by
      rw [hz e.1 (Finset.mem_product.1 (hE he)).1, zero_mul])
    linarith
  · intro h0
    unfold wsum at h0
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => hμ v)).1 h0.symm
    have : esum μ E = 0 := Finset.sum_eq_zero (fun e he => by
      rw [hz e.2 (Finset.mem_product.1 (hE he)).2, mul_zero])
    linarith

lemma wsum_slice_add_le {μ : ℕ → ℝ} (hμ : ∀ n, 0 ≤ μ n) (W : Finset ℕ) (p k l : ℕ)
    (hkl : k ≠ l) : wsum μ (vslice W p k) + wsum μ (vslice W p l) ≤ wsum μ W := by
  unfold wsum vslice
  rw [← Finset.sum_union]
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro v hv
      rcases Finset.mem_union.1 hv with h | h <;> exact (Finset.mem_filter.1 h).1
    · intro i _ _
      exact hμ i
  · rw [Finset.disjoint_left]
    intro v h1 h2
    exact hkl ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)

lemma small_other_slice {μ : ℕ → ℝ} (hμ : ∀ n, 0 ≤ μ n) (W : Finset ℕ) (p k l : ℕ)
    (hp : 0 < (p : ℝ)) (hkl : k ≠ l)
    (hW : (1 - K40 / p) * wsum μ W ≤ wsum μ (vslice W p k)) :
    (p : ℝ) * wsum μ (vslice W p l) ≤ K40 * wsum μ W := by
  have hsum := wsum_slice_add_le hμ W p k l hkl
  have h1 := mul_le_mul_of_nonneg_left hW hp.le
  have h2 := mul_le_mul_of_nonneg_left hsum hp.le
  have h3 : (p : ℝ) * ((1 - K40 / p) * wsum μ W) = p * wsum μ W - K40 * wsum μ W := by
    field_simp
  linarith

lemma log_ten_ge : Real.log 2 ≤ Real.log 10 :=
  Real.log_le_log (by norm_num) (by norm_num)

set_option maxRecDepth 100000 in
lemma core_ineq (p : ℝ) (hp : 2 ≤ p) (r d : ℕ) (hr : 1 ≤ r) (hd : r + 1 ≤ d)
    (hpr : T0 < p ^ r) (X M den : ℝ)
    (hX : 1 / 100 * ((2 : ℝ) ^ (-(1 : ℝ) / 20)) ^ d / (4 * p ^ ((31 : ℝ) / 30)) < X)
    (hM : p / K40 ≤ M) (hden0 : 0 < den) (hden1 : den ≤ 1) :
    2 < X ^ 10 * M ^ 9 * (p ^ d / den) ∧ 2 < X ^ 11 * M ^ 10 * (p ^ d / den) := by
  have hp0 : 0 < p := by linarith
  have hK : (0 : ℝ) < K40 := by unfold K40; positivity
  have hy : (0 : ℝ) < (2 : ℝ) ^ (-(1 : ℝ) / 20) := by positivity
  have hP : (0 : ℝ) < p ^ ((31 : ℝ) / 30) := by positivity
  have hc : 0 < 1 / 100 * ((2 : ℝ) ^ (-(1 : ℝ) / 20)) ^ d / (4 * p ^ ((31 : ℝ) / 30)) := by
    positivity
  have hX0 : 0 < X := lt_trans hc hX
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  set L := Real.log p with hL
  set l2 := Real.log 2 with hl2
  set l10 := Real.log 10 with hl10
  have hl2pos : 0 < l2 := Real.log_pos (by norm_num)
  have hl210 : l2 ≤ l10 := log_ten_ge
  have hLl2 : l2 ≤ L := Real.log_le_log (by norm_num) hp

  have hlogc : Real.log (1 / 100 * ((2 : ℝ) ^ (-(1 : ℝ) / 20)) ^ d / (4 * p ^ ((31 : ℝ) / 30)))
      = -(2 * l10) + d * (-(1 : ℝ) / 20 * l2) - (2 * l2 + (31 : ℝ) / 30 * L) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_rpow (by norm_num), Real.log_mul (by norm_num) (by positivity),
      Real.log_rpow hp0]
    have e1 : Real.log (1 / 100 : ℝ) = -(2 * l10) := by
      rw [one_div, Real.log_inv, show (100 : ℝ) = 10 ^ 2 by norm_num, Real.log_pow]
      push_cast; ring
    have e2 : Real.log (4 : ℝ) = 2 * l2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast; ring
    rw [e1, e2]
  have hlogX : -(2 * l10) + d * (-(1 : ℝ) / 20 * l2) - (2 * l2 + (31 : ℝ) / 30 * L) <
      Real.log X := by
    rw [← hlogc]; exact Real.log_lt_log hc hX

  have hlogM : L - 40 * l10 ≤ Real.log M := by
    have := Real.log_le_log (by positivity) hM
    rw [Real.log_div hp0.ne' hK.ne'] at this
    have e : Real.log K40 = 40 * l10 := by
      unfold K40; rw [Real.log_pow]; push_cast; ring
    linarith

  have hrL : 2000 * l10 < r * L := by
    have := Real.log_lt_log (by unfold T0; positivity) hpr
    rw [Real.log_pow] at this
    have e : Real.log T0 = 2000 * l10 := by
      unfold T0; rw [Real.log_pow]; push_cast; ring
    linarith
  have hlogden : Real.log den ≤ 0 := Real.log_nonpos hden0.le hden1
  have hdR : (r : ℝ) + 1 ≤ d := by exact_mod_cast hd
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hZ1 : 0 < X ^ 10 * M ^ 9 * (p ^ d / den) := by positivity
  have hZ2 : 0 < X ^ 11 * M ^ 10 * (p ^ d / den) := by positivity
  have hlogZ : ∀ a b : ℕ, Real.log (X ^ a * M ^ b * (p ^ d / den)) =
      a * Real.log X + b * Real.log M + (d * L - Real.log den) := by
    intro a b
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) hden0.ne', Real.log_pow, Real.log_pow, Real.log_pow]
  have hm1 : 0 ≤ ((d : ℝ) - (2 * r / 3 + 4 / 3)) * (L - l2 / 2) :=
    mul_nonneg (by linarith) (by linarith)
  have hm2 : 0 ≤ (r : ℝ) * (L - l2) := mul_nonneg (by linarith) (by linarith)
  have hm3 : 0 ≤ ((d : ℝ) - (19 * r / 30 + 41 / 30)) * (L - 11 * l2 / 20) :=
    mul_nonneg (by linarith) (by linarith)
  constructor
  · rw [← Real.log_lt_log_iff two_pos hZ1, hlogZ]
    push_cast
    nlinarith
  · rw [← Real.log_lt_log_iff two_pos hZ2, hlogZ]
    push_cast
    nlinarith

lemma y_le : ((2 : ℝ) ^ (-(1 : ℝ) / 20)) ≤ 49 / 50 := by
  have hy0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(1 : ℝ) / 20) := by positivity
  have h20 : ((2 : ℝ) ^ (-(1 : ℝ) / 20)) ^ (20 : ℕ) = 1 / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  by_contra h
  push Not at h
  have := pow_lt_pow_left₀ h (by norm_num) (by norm_num : (20 : ℕ) ≠ 0)
  rw [h20] at this
  norm_num at this

lemma pigeonhole (μ : ℕ → ℝ) (hμ : ∀ n, 0 ≤ μ n) (F : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℕ)
    (c : ℕ) (Efib : ℕ → Finset (ℕ × ℕ)) (hfib : ∀ l, F.filter (fun e => g e = l) ⊆ Efib l)
    (B : ℝ) (hB0 : 0 ≤ B) (hB : B < esum μ F) :
    ∃ l ∈ F.image g, 1 / 100 * ((2 : ℝ) ^ (-(1 : ℝ) / 20)) ^ ((c - l) + (l - c)) * B <
      esum μ (Efib l) := by
  by_contra hcon
  push Not at hcon
  set y : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 20)
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 49 / 50 := y_le
  set S := F.image g
  have hsum : esum μ F ≤ ∑ l ∈ S, esum μ (Efib l) := by
    unfold esum
    rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := S)
      (fun e he => Finset.mem_image_of_mem _ he)]
    apply Finset.sum_le_sum
    intro l _
    apply Finset.sum_le_sum_of_subset_of_nonneg (hfib l)
    intro e _ _
    exact mul_nonneg (hμ _) (hμ _)
  have hs : ∑ l ∈ S, 1 / 100 * y ^ ((c - l) + (l - c)) ≤ 1 := by
    rw [← Finset.mul_sum]
    have h := sum_pow_dist_le hy0 (by linarith) S c
    have h1y : (1 - y)⁻¹ ≤ 50 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    have hnn : 0 ≤ ∑ l ∈ S, y ^ ((c - l) + (l - c)) :=
      Finset.sum_nonneg (fun l _ => pow_nonneg hy0 _)
    linarith
  have hw : ∑ l ∈ S, 1 / 100 * y ^ ((c - l) + (l - c)) * B ≤ B := by
    rw [← Finset.sum_mul]
    calc (∑ l ∈ S, 1 / 100 * y ^ ((c - l) + (l - c))) * B ≤ 1 * B :=
          mul_le_mul_of_nonneg_right hs hB0
      _ = B := one_mul B
  have := Finset.sum_le_sum hcon
  linarith

set_option maxRecDepth 100000 in
lemma conclude (G : GCDGraph) (hδ : 0 < G.density) (p : ℕ) (hp : p.Prime) (hpP : p ∉ G.P)
    (r k l : ℕ) (hr : 1 ≤ r) (hpr : T0 < (p : ℝ) ^ r) (hdist : r + 1 ≤ (k - l) + (l - k))
    (hX : 1 / 100 * ((2 : ℝ) ^ (-(1 : ℝ) / 20)) ^ ((k - l) + (l - k)) *
        (esum G.μ G.E / (4 * (p : ℝ) ^ ((31 : ℝ) / 30))) <
      esum G.μ (G.restrictPrime p k l hp hpP).E)
    (hsmall : (p : ℝ) * wsum G.μ (vslice G.V p k) ≤ K40 * wsum G.μ G.V ∨
      (p : ℝ) * wsum G.μ (vslice G.W p l) ≤ K40 * wsum G.μ G.W) :
    2 * G.quality < (G.restrictPrime p k l hp hpP).quality ∧
      2 * G.density * G.quality <
        (G.restrictPrime p k l hp hpP).density * (G.restrictPrime p k l hp hpP).quality := by
  set H := G.restrictPrime p k l hp hpP with hH
  have hkl : k ≠ l := by omega
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hK : (0 : ℝ) < K40 := by unfold K40; positivity
  have hEpos : 0 < esum G.μ G.E := (G.density_pos_iff).1 hδ
  have hq : 0 < G.quality := (G.quality_pos_iff).2 hδ
  have hP1 : (1 : ℝ) < (p : ℝ) ^ ((31 : ℝ) / 30) := Real.one_lt_rpow (by linarith) (by norm_num)
  have hPpos : (0 : ℝ) < (p : ℝ) ^ ((31 : ℝ) / 30) := by linarith
  have hy : (0 : ℝ) < (2 : ℝ) ^ (-(1 : ℝ) / 20) := by positivity
  have hHE : 0 < esum G.μ H.E := by
    refine lt_of_le_of_lt ?_ hX
    positivity
  have hHV := wsum_pos_of_esum_pos G.μ_nonneg H.E_sub hHE
  have hVk : 0 < wsum G.μ (vslice G.V p k) := hHV.1
  have hWl : 0 < wsum G.μ (vslice G.W p l) := hHV.2
  have hVpos := wsum_V_pos_of_density_pos G hδ
  have hWpos := wsum_W_pos_of_density_pos G hδ
  have hquality := G.quality_restrictPrime p k l hp hpP hEpos hVk hWl
  rw [show (if k = l ∧ 1 ≤ k then 1 / (p : ℝ) else 0) = 0 by simp [hkl]] at hquality
  set X := esum G.μ H.E / esum G.μ G.E with hXdef
  set A := wsum G.μ G.V / wsum G.μ (vslice G.V p k) with hA
  set Bw := wsum G.μ G.W / wsum G.μ (vslice G.W p l) with hBw
  set den := (1 - (0 : ℝ)) ^ 2 * (1 - 1 / (p : ℝ) ^ ((31 : ℝ) / 30)) ^ 10 with hden
  set d := (k - l) + (l - k) with hd
  have hden0 : 0 < den := by
    have : 0 < 1 - 1 / (p : ℝ) ^ ((31 : ℝ) / 30) := by
      rw [sub_pos, div_lt_one hPpos]; exact hP1
    positivity
  have hden1 : den ≤ 1 := by
    have h1 : 0 ≤ 1 - 1 / (p : ℝ) ^ ((31 : ℝ) / 30) := by
      rw [sub_nonneg, div_le_one hPpos]; exact hP1.le
    have h2 : 1 - 1 / (p : ℝ) ^ ((31 : ℝ) / 30) ≤ 1 := by
      have : 0 ≤ 1 / (p : ℝ) ^ ((31 : ℝ) / 30) := by positivity
      linarith
    rw [hden]
    simp only [sub_zero, one_pow, one_mul]
    exact pow_le_one₀ h1 h2
  have hA1 : 1 ≤ A := by
    rw [hA, le_div_iff₀ hVk, one_mul]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro i _ _; exact G.μ_nonneg i
  have hB1 : 1 ≤ Bw := by
    rw [hBw, le_div_iff₀ hWl, one_mul]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro i _ _; exact G.μ_nonneg i
  have hM : (p : ℝ) / K40 ≤ A * Bw := by
    rcases hsmall with h | h
    · have hA' : (p : ℝ) / K40 ≤ A := by
        rw [hA, le_div_iff₀ hVk, div_mul_eq_mul_div, div_le_iff₀ hK]; linarith
      nlinarith
    · have hB' : (p : ℝ) / K40 ≤ Bw := by
        rw [hBw, le_div_iff₀ hWl, div_mul_eq_mul_div, div_le_iff₀ hK]; linarith
      nlinarith
  have hXc : 1 / 100 * ((2 : ℝ) ^ (-(1 : ℝ) / 20)) ^ d / (4 * (p : ℝ) ^ ((31 : ℝ) / 30)) < X := by
    rw [hXdef, lt_div_iff₀ hEpos]
    calc 1 / 100 * ((2 : ℝ) ^ (-(1 : ℝ) / 20)) ^ d / (4 * (p : ℝ) ^ ((31 : ℝ) / 30)) *
          esum G.μ G.E
        = 1 / 100 * ((2 : ℝ) ^ (-(1 : ℝ) / 20)) ^ d *
          (esum G.μ G.E / (4 * (p : ℝ) ^ ((31 : ℝ) / 30))) := by ring
      _ < esum G.μ H.E := hX
  obtain ⟨c1, c2⟩ := core_ineq (p : ℝ) hp2 r d hr hdist hpr X (A * Bw) den hXc hM hden0 hden1
  have hqH : H.quality = G.quality * (X ^ 10 * (A * Bw) ^ 9 * ((p : ℝ) ^ d / den)) := by
    rw [hquality]; ring
  have hδH : H.density = G.density * (X * (A * Bw)) := by
    have e1 : H.density = esum G.μ H.E /
        (wsum G.μ (vslice G.V p k) * wsum G.μ (vslice G.W p l)) := rfl
    have e2 : G.density = esum G.μ G.E / (wsum G.μ G.V * wsum G.μ G.W) := rfl
    rw [e1, e2, hXdef, hA, hBw]
    field_simp
  constructor
  · rw [hqH]
    nlinarith
  · have : H.density * H.quality =
        (G.density * G.quality) * (X ^ 11 * (A * Bw) ^ 10 * ((p : ℝ) ^ d / den)) := by
      rw [hqH, hδH]; ring
    rw [this]
    have hδq : 0 < G.density * G.quality := mul_pos hδ hq
    calc
      2 * G.density * G.quality = (G.density * G.quality) * 2 := by ring
      _ < _ := mul_lt_mul_of_pos_left c2 hδq

end Unbalanced

open Unbalanced

set_option maxRecDepth 100000 in
theorem lemma113 (G : GCDGraph) (hδ : 0 < G.density) (p : ℕ) (hp : p.Prime) (hpP : p ∉ G.P)
    (r k : ℕ) (hr : 1 ≤ r) (hpr : T0 < (p : ℝ) ^ r)
    (hW : (1 - K40 / p) * wsum G.μ G.W ≤ wsum G.μ (vslice G.W p k)) :
    (∃ l : ℕ, r + 1 ≤ (k - l) + (l - k) ∧
        2 * G.quality < (G.restrictPrime p k l hp hpP).quality ∧
        2 * G.density * G.quality <
          (G.restrictPrime p k l hp hpP).density * (G.restrictPrime p k l hp hpP).quality) ∨
      esum G.μ (G.E.filter (fun e => e.1.factorization p = k ∧
          r + 1 ≤ (k - e.2.factorization p) + (e.2.factorization p - k))) ≤
        esum G.μ G.E / (4 * (p : ℝ) ^ ((31 : ℝ) / 30)) := by
  by_cases hb : esum G.μ (G.E.filter (fun e => e.1.factorization p = k ∧
          r + 1 ≤ (k - e.2.factorization p) + (e.2.factorization p - k))) ≤
        esum G.μ G.E / (4 * (p : ℝ) ^ ((31 : ℝ) / 30))
  · exact Or.inr hb
  left
  push Not at hb
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hEpos : 0 < esum G.μ G.E := (G.density_pos_iff).1 hδ
  have hB0 : 0 ≤ esum G.μ G.E / (4 * (p : ℝ) ^ ((31 : ℝ) / 30)) := by positivity
  obtain ⟨l, hlS, hl⟩ := pigeonhole G.μ G.μ_nonneg _ (fun e => e.2.factorization p) k
    (fun l => G.E.filter (fun e => e.1.factorization p = k ∧ e.2.factorization p = l))
    (by
      intro l e he
      simp only [Finset.mem_filter] at he ⊢
      exact ⟨he.1.1, he.1.2.1, he.2⟩)
    _ hB0 hb
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hlS
  have hdist := (Finset.mem_filter.1 he).2.2
  refine ⟨e.2.factorization p, hdist, ?_⟩
  refine conclude G hδ p hp hpP r k _ hr hpr hdist hl (Or.inr ?_)
  exact small_other_slice G.μ_nonneg G.W p k _ hp0 (by omega) hW

set_option maxRecDepth 100000 in
theorem lemma114 (G : GCDGraph) (hδ : 0 < G.density) (p : ℕ) (hp : p.Prime) (hpP : p ∉ G.P)
    (r l : ℕ) (hr : 1 ≤ r) (hpr : T0 < (p : ℝ) ^ r)
    (hV : (1 - K40 / p) * wsum G.μ G.V ≤ wsum G.μ (vslice G.V p l)) :
    (∃ k : ℕ, r + 1 ≤ (k - l) + (l - k) ∧
        2 * G.quality < (G.restrictPrime p k l hp hpP).quality ∧
        2 * G.density * G.quality <
          (G.restrictPrime p k l hp hpP).density * (G.restrictPrime p k l hp hpP).quality) ∨
      esum G.μ (G.E.filter (fun e => e.2.factorization p = l ∧
          r + 1 ≤ (e.1.factorization p - l) + (l - e.1.factorization p))) ≤
        esum G.μ G.E / (4 * (p : ℝ) ^ ((31 : ℝ) / 30)) := by
  by_cases hb : esum G.μ (G.E.filter (fun e => e.2.factorization p = l ∧
          r + 1 ≤ (e.1.factorization p - l) + (l - e.1.factorization p))) ≤
        esum G.μ G.E / (4 * (p : ℝ) ^ ((31 : ℝ) / 30))
  · exact Or.inr hb
  left
  push Not at hb
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hEpos : 0 < esum G.μ G.E := (G.density_pos_iff).1 hδ
  have hB0 : 0 ≤ esum G.μ G.E / (4 * (p : ℝ) ^ ((31 : ℝ) / 30)) := by positivity
  obtain ⟨k, hkS, hk⟩ := pigeonhole G.μ G.μ_nonneg _ (fun e => e.1.factorization p) l
    (fun k => G.E.filter (fun e => e.1.factorization p = k ∧ e.2.factorization p = l))
    (by
      intro k e he
      simp only [Finset.mem_filter] at he ⊢
      exact ⟨he.1.1, he.2, he.1.2.1⟩)
    _ hB0 hb
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hkS
  have hdist := (Finset.mem_filter.1 he).2.2
  refine ⟨e.1.factorization p, hdist, ?_⟩
  have hk' : 1 / 100 * ((2 : ℝ) ^ (-(1 : ℝ) / 20)) ^
      ((e.1.factorization p - l) + (l - e.1.factorization p)) *
      (esum G.μ G.E / (4 * (p : ℝ) ^ ((31 : ℝ) / 30))) <
      esum G.μ (G.restrictPrime p (e.1.factorization p) l hp hpP).E := by
    rw [Nat.add_comm (e.1.factorization p - l)]
    exact hk
  refine conclude G hδ p hp hpP r _ l hr hpr hdist hk' (Or.inl ?_)
  exact small_other_slice G.μ_nonneg G.V p l _ hp0 (by omega) hV

end GCDGraph

end DuffinSchaeffer

end

-- ErdosLean.DuffinSchaeffer.Parts.GenericPrimes
section

open Finset

namespace DuffinSchaeffer

namespace GCDGraph

noncomputable def alt_gp_B (α β : ℕ → ℝ) (k l : ℕ) : ℝ :=
  if k = l then (α k * β k) ^ ((9 : ℝ) / 10) else
    (α k * (1 - β k) + β k * (1 - α k) + (α l * (1 - β l) + β l * (1 - α l))) *
      (20 / 21 : ℝ) ^ ((k - l) + (l - k)) / 1000

theorem alt_gp_geom_eq (m : ℕ) :
    ∑ i ∈ range m, (20 / 21 : ℝ) ^ (i + 1) = 20 * (1 - (20 / 21 : ℝ) ^ m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; ring

theorem alt_gp_geom_le (m : ℕ) : ∑ i ∈ range m, (20 / 21 : ℝ) ^ (i + 1) ≤ 20 := by
  rw [alt_gp_geom_eq]
  have : (0 : ℝ) ≤ (20 / 21 : ℝ) ^ m := by positivity
  linarith

theorem alt_gp_offdiag (n k : ℕ) :
    ∑ l ∈ range n, (if k = l then (0 : ℝ) else (20 / 21 : ℝ) ^ ((k - l) + (l - k))) ≤ 40 := by
  have hpt : ∀ l ∈ range n, (if k = l then (0 : ℝ) else (20 / 21 : ℝ) ^ ((k - l) + (l - k))) ≤
      (if l < k then (20 / 21 : ℝ) ^ (k - l) else 0) +
        (if k < l then (20 / 21 : ℝ) ^ (l - k) else 0) := by
    intro l _
    rcases lt_trichotomy l k with h | h | h
    · rw [if_neg (by omega), if_pos h, if_neg (by omega), add_zero]
      have : l - k = 0 := by omega
      rw [this, add_zero]
    · subst h; simp
    · rw [if_neg (by omega), if_neg (by omega), if_pos h, zero_add]
      have : k - l = 0 := by omega
      rw [this, zero_add]
  refine (sum_le_sum hpt).trans ?_
  rw [sum_add_distrib, ← sum_filter, ← sum_filter]
  have h1 : ∑ l ∈ (range n).filter (fun l => l < k), (20 / 21 : ℝ) ^ (k - l) ≤ 20 := by
    have hsub : (range n).filter (fun l => l < k) ⊆ range k := by
      intro l hl; simp only [mem_filter, mem_range] at hl ⊢; exact hl.2
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
    rw [← sum_range_reflect]
    refine le_of_eq_of_le (sum_congr rfl ?_) (alt_gp_geom_le k)
    intro j hj
    simp only [mem_range] at hj
    congr 1
    omega
  have h2 : ∑ l ∈ (range n).filter (fun l => k < l), (20 / 21 : ℝ) ^ (l - k) ≤ 20 := by
    have hset : (range n).filter (fun l => k < l) = Ico (k + 1) n := by
      ext l; simp only [mem_filter, mem_range, mem_Ico]; omega
    rw [hset, sum_Ico_eq_sum_range]
    refine le_of_eq_of_le (sum_congr rfl ?_) (alt_gp_geom_le (n - (k + 1)))
    intro j _
    congr 1
    omega
  linarith

theorem alt_gp_sqrt_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a * b) ^ ((1 : ℝ) / 2) ≤ (a + b) / 2 := by
  rw [Real.mul_rpow ha hb]
  have := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 / 2) (w₂ := 1 / 2) (p₁ := a) (p₂ := b)
    (by norm_num) (by norm_num) ha hb (by norm_num)
  linarith

theorem alt_gp_sum_bound (n : ℕ) (α β : ℕ → ℝ) (hα0 : ∀ k, 0 ≤ α k) (hβ0 : ∀ k, 0 ≤ β k)
    (hα : ∑ k ∈ range n, α k = 1) (hβ : ∑ k ∈ range n, β k = 1) :
    ∑ k ∈ range n, ∑ l ∈ range n, alt_gp_B α β k l ≤ 1 := by
  have hα1 : ∀ k ∈ range n, α k ≤ 1 := fun k hk => by
    rw [← hα]; exact single_le_sum (fun i _ => hα0 i) hk
  have hβ1 : ∀ k ∈ range n, β k ≤ 1 := fun k hk => by
    rw [← hβ]; exact single_le_sum (fun i _ => hβ0 i) hk
  have hn : (range n).Nonempty := by
    rw [nonempty_iff_ne_empty]; intro h; rw [h, sum_empty] at hα; norm_num at hα
  set A : ℕ → ℝ := fun k => α k * (1 - β k) + β k * (1 - α k) with hA
  set e : ℕ → ℕ → ℝ := fun k l =>
    if k = l then (0 : ℝ) else (20 / 21 : ℝ) ^ ((k - l) + (l - k)) with he
  have hA0 : ∀ k ∈ range n, 0 ≤ A k := fun k hk => by
    have := hα1 k hk; have := hβ1 k hk; have := hα0 k; have := hβ0 k
    simp only [hA]; nlinarith
  have he0 : ∀ k l, 0 ≤ e k l := fun k l => by simp only [he]; split_ifs <;> positivity
  have hesymm : ∀ k l, e k l = e l k := fun k l => by
    simp only [he]
    by_cases h : k = l
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h), add_comm]
  have hB : ∀ k l, alt_gp_B α β k l =
      (if k = l then (α k * β k) ^ ((9 : ℝ) / 10) else 0) +
        (A k * e k l / 1000 + A l * e k l / 1000) := fun k l => by
    simp only [alt_gp_B, hA, he]
    split_ifs <;> ring
  simp_rw [hB, sum_add_distrib]
  rw [sum_comm (f := fun k l => A l * e k l / 1000)]

  have hdiag : ∀ k ∈ range n, ∑ l ∈ range n, (if k = l then (α k * β k) ^ ((9 : ℝ) / 10) else 0)
      = (α k * β k) ^ ((9 : ℝ) / 10) := fun k hk => by rw [sum_ite_eq, if_pos hk]
  rw [sum_congr rfl hdiag]

  have hoff1 : ∀ k ∈ range n, ∑ l ∈ range n, A k * e k l / 1000 ≤ A k * 40 / 1000 := by
    intro k hk
    rw [← sum_div, ← mul_sum]
    gcongr
    · exact hA0 k hk
    · exact alt_gp_offdiag n k
  have hoff2 : ∀ l ∈ range n, ∑ k ∈ range n, A l * e k l / 1000 ≤ A l * 40 / 1000 := by
    intro l hl
    simp_rw [hesymm _ l]
    exact hoff1 l hl
  have hS2 := add_le_add (sum_le_sum hoff1) (sum_le_sum hoff2)

  set D := ∑ k ∈ range n, α k * β k with hD
  have hsumA : ∑ k ∈ range n, A k * 40 / 1000 = (2 - 2 * D) * 40 / 1000 := by
    rw [← sum_div, ← sum_mul]
    congr 2
    simp only [hA, hD, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib, hα, hβ]
    rw [show ∑ i ∈ range n, β i * α i = ∑ i ∈ range n, α i * β i from
      sum_congr rfl fun i _ => mul_comm _ _]
    ring

  obtain ⟨k0, hk0, hmax⟩ := exists_max_image (range n) (fun k => α k * β k) hn
  set γ := α k0 * β k0 with hγ
  have hγ0 : 0 ≤ γ := mul_nonneg (hα0 k0) (hβ0 k0)
  have hγ1 : γ ≤ 1 := by
    have := hα1 k0 hk0; have := hβ1 k0 hk0
    calc γ = α k0 * β k0 := rfl
      _ ≤ 1 * 1 := mul_le_mul (hα1 k0 hk0) (hβ1 k0 hk0) (hβ0 k0) zero_le_one
      _ = 1 := by norm_num
  have hDγ : γ ≤ D := single_le_sum (f := fun k => α k * β k)
    (fun i _ => mul_nonneg (hα0 i) (hβ0 i)) hk0
  have hS1 : ∑ k ∈ range n, (α k * β k) ^ ((9 : ℝ) / 10) ≤ γ ^ ((2 : ℝ) / 5) := by
    have hpt : ∀ k ∈ range n, (α k * β k) ^ ((9 : ℝ) / 10) ≤
        γ ^ ((2 : ℝ) / 5) * ((α k + β k) / 2) := by
      intro k hk
      have hx0 : 0 ≤ α k * β k := mul_nonneg (hα0 k) (hβ0 k)
      rw [show (9 : ℝ) / 10 = 2 / 5 + 1 / 2 by norm_num, Real.rpow_add' hx0 (by norm_num)]
      exact mul_le_mul (Real.rpow_le_rpow hx0 (hmax k hk) (by norm_num))
        (alt_gp_sqrt_le _ _ (hα0 k) (hβ0 k)) (by positivity) (by positivity)
    refine (sum_le_sum hpt).trans (le_of_eq ?_)
    rw [← mul_sum, ← sum_div, sum_add_distrib, hα, hβ]
    norm_num
  have hbern : γ ^ ((2 : ℝ) / 5) ≤ 1 + 2 / 5 * (γ - 1) := by
    have := rpow_one_add_le_one_add_mul_self (s := γ - 1) (by linarith)
      (p := (2 : ℝ) / 5) (by norm_num) (by norm_num)
    simpa using this
  linarith

theorem alt_gp_pos (G : GCDGraph) (hδ : 0 < G.density) :
    0 < esum G.μ G.E ∧ 0 < wsum G.μ G.V ∧ 0 < wsum G.μ G.W := by
  have hV0 : 0 ≤ wsum G.μ G.V := sum_nonneg fun i _ => G.μ_nonneg i
  have hW0 : 0 ≤ wsum G.μ G.W := sum_nonneg fun i _ => G.μ_nonneg i
  unfold density at hδ
  have hVW : wsum G.μ G.V * wsum G.μ G.W ≠ 0 := by
    intro h; rw [h, div_zero] at hδ; exact lt_irrefl _ hδ
  have hVW' : 0 < wsum G.μ G.V * wsum G.μ G.W :=
    lt_of_le_of_ne (mul_nonneg hV0 hW0) (Ne.symm hVW)
  refine ⟨(div_pos_iff_of_pos_right hVW').1 hδ,
    lt_of_le_of_ne hV0 (fun h => hVW (by rw [← h, zero_mul])),
    lt_of_le_of_ne hW0 (fun h => hVW (by rw [← h, mul_zero]))⟩

theorem alt_gp_wsum_nonneg (G : GCDGraph) (S : Finset ℕ) : 0 ≤ wsum G.μ S :=
  sum_nonneg fun i _ => G.μ_nonneg i

theorem alt_gp_esum_nonneg (G : GCDGraph) (S : Finset (ℕ × ℕ)) : 0 ≤ esum G.μ S :=
  sum_nonneg fun i _ => mul_nonneg (G.μ_nonneg _) (G.μ_nonneg _)

theorem alt_gp_vslice_le (G : GCDGraph) (S : Finset ℕ) (p k : ℕ) :
    wsum G.μ (vslice S p k) ≤ wsum G.μ S :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => G.μ_nonneg i)

theorem alt_gp_two_slices (G : GCDGraph) (S : Finset ℕ) (p k l : ℕ) (hkl : k ≠ l) :
    wsum G.μ (vslice S p k) + wsum G.μ (vslice S p l) ≤ wsum G.μ S := by
  unfold wsum vslice
  rw [← sum_union (disjoint_filter.2 (fun v _ h1 h2 => hkl (h1.symm.trans h2)))]
  exact sum_le_sum_of_subset_of_nonneg (union_subset (filter_subset _ _) (filter_subset _ _))
    (fun i _ _ => G.μ_nonneg i)

theorem alt_gp_wsum_partition (G : GCDGraph) (S : Finset ℕ) (p N : ℕ)
    (hN : ∀ v ∈ S, v.factorization p ≤ N) :
    ∑ k ∈ range (N + 1), wsum G.μ (vslice S p k) = wsum G.μ S := by
  unfold wsum vslice
  exact sum_fiberwise_of_maps_to (fun v hv => mem_range.2 (Nat.lt_succ_of_le (hN v hv))) G.μ

theorem alt_gp_esum_partition (G : GCDGraph) (p N : ℕ)
    (hN : ∀ e ∈ G.E, e.1.factorization p ≤ N ∧ e.2.factorization p ≤ N) :
    ∑ k ∈ range (N + 1), ∑ l ∈ range (N + 1),
      esum G.μ (G.E.filter (fun e => e.1.factorization p = k ∧ e.2.factorization p = l)) =
      esum G.μ G.E := by
  rw [← sum_product' (f := fun k l =>
    esum G.μ (G.E.filter (fun e => e.1.factorization p = k ∧ e.2.factorization p = l)))]
  have h := sum_fiberwise_of_maps_to (s := G.E) (t := range (N + 1) ×ˢ range (N + 1))
    (g := fun e : ℕ × ℕ => (e.1.factorization p, e.2.factorization p))
    (fun e he => mem_product.2 ⟨mem_range.2 (Nat.lt_succ_of_le (hN e he).1),
      mem_range.2 (Nat.lt_succ_of_le (hN e he).2)⟩) (fun e => G.μ e.1 * G.μ e.2)
  unfold esum
  rw [← h]
  refine sum_congr rfl fun x _ => sum_congr ?_ fun _ _ => rfl
  ext e
  simp [Prod.ext_iff]

theorem alt_gp_esum_slice_le (G : GCDGraph) (p k l : ℕ) :
    esum G.μ (G.E.filter (fun e => e.1.factorization p = k ∧ e.2.factorization p = l)) ≤
      wsum G.μ (vslice G.V p k) * wsum G.μ (vslice G.W p l) := by
  have hsub : G.E.filter (fun e => e.1.factorization p = k ∧ e.2.factorization p = l) ⊆
      vslice G.V p k ×ˢ vslice G.W p l := by
    intro e he
    obtain ⟨he, h1, h2⟩ := mem_filter.1 he
    obtain ⟨hv, hw⟩ := mem_product.1 (G.E_sub he)
    exact mem_product.2 ⟨mem_filter.2 ⟨hv, h1⟩, mem_filter.2 ⟨hw, h2⟩⟩
  unfold esum wsum
  rw [sum_mul_sum, ← sum_product']
  exact sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ => mul_nonneg (G.μ_nonneg _) (G.μ_nonneg _))

theorem alt_gp_B_nonneg (α β : ℕ → ℝ) (hα0 : ∀ k, 0 ≤ α k) (hβ0 : ∀ k, 0 ≤ β k)
    (hα1 : ∀ k, α k ≤ 1) (hβ1 : ∀ k, β k ≤ 1) (k l : ℕ) : 0 ≤ alt_gp_B α β k l := by
  unfold alt_gp_B
  split_ifs
  · exact Real.rpow_nonneg (mul_nonneg (hα0 k) (hβ0 k)) _
  · have := hα0 k; have := hβ0 k; have := hα1 k; have := hβ1 k
    have := hα0 l; have := hβ0 l; have := hα1 l; have := hβ1 l
    have h1 : 0 ≤ α k * (1 - β k) + β k * (1 - α k) + (α l * (1 - β l) + β l * (1 - α l)) := by
      nlinarith
    positivity

theorem alt_gp_lemma121 (G : GCDGraph) (hδ : 0 < G.density) (p : ℕ) :
    ∃ k l : ℕ, 0 < wsum G.μ (vslice G.V p k) ∧ 0 < wsum G.μ (vslice G.W p l) ∧
      alt_gp_B (fun k => wsum G.μ (vslice G.V p k) / wsum G.μ G.V)
          (fun l => wsum G.μ (vslice G.W p l) / wsum G.μ G.W) k l * esum G.μ G.E ≤
        esum G.μ (G.E.filter (fun e => e.1.factorization p = k ∧ e.2.factorization p = l)) := by
  obtain ⟨hE, hV, hW⟩ := alt_gp_pos G hδ
  set N := (G.V ∪ G.W).sup (fun v => v.factorization p) with hNdef
  have hNV : ∀ v ∈ G.V, v.factorization p ≤ N := fun v hv =>
    le_sup (f := fun v => v.factorization p) (mem_union_left _ hv)
  have hNW : ∀ v ∈ G.W, v.factorization p ≤ N := fun v hv =>
    le_sup (f := fun v => v.factorization p) (mem_union_right _ hv)
  have hNE : ∀ e ∈ G.E, e.1.factorization p ≤ N ∧ e.2.factorization p ≤ N := fun e he => by
    obtain ⟨hv, hw⟩ := mem_product.1 (G.E_sub he)
    exact ⟨hNV _ hv, hNW _ hw⟩
  set α : ℕ → ℝ := fun k => wsum G.μ (vslice G.V p k) / wsum G.μ G.V with hα
  set β : ℕ → ℝ := fun l => wsum G.μ (vslice G.W p l) / wsum G.μ G.W with hβ
  have hα0 : ∀ k, 0 ≤ α k := fun k => div_nonneg (alt_gp_wsum_nonneg G _) hV.le
  have hβ0 : ∀ k, 0 ≤ β k := fun k => div_nonneg (alt_gp_wsum_nonneg G _) hW.le
  have hα1 : ∀ k, α k ≤ 1 := fun k => (div_le_one hV).2 (alt_gp_vslice_le G _ _ _)
  have hβ1 : ∀ k, β k ≤ 1 := fun k => (div_le_one hW).2 (alt_gp_vslice_le G _ _ _)
  have hαs : ∑ k ∈ range (N + 1), α k = 1 := by
    simp only [hα]; rw [← sum_div, alt_gp_wsum_partition G _ p N hNV, div_self hV.ne']
  have hβs : ∑ k ∈ range (N + 1), β k = 1 := by
    simp only [hβ]; rw [← sum_div, alt_gp_wsum_partition G _ p N hNW, div_self hW.ne']
  have hsum := alt_gp_sum_bound (N + 1) α β hα0 hβ0 hαs hβs
  by_contra hcon
  push_neg at hcon
  set Ekl : ℕ → ℕ → ℝ := fun k l =>
    esum G.μ (G.E.filter (fun e => e.1.factorization p = k ∧ e.2.factorization p = l)) with hEkl
  have hle : ∀ x ∈ range (N + 1) ×ˢ range (N + 1),
      Ekl x.1 x.2 ≤ alt_gp_B α β x.1 x.2 * esum G.μ G.E := by
    intro x _
    by_cases h : 0 < wsum G.μ (vslice G.V p x.1) ∧ 0 < wsum G.μ (vslice G.W p x.2)
    · exact (hcon x.1 x.2 h.1 h.2).le
    · have h0 : wsum G.μ (vslice G.V p x.1) * wsum G.μ (vslice G.W p x.2) = 0 := by
        rcases not_and_or.1 h with h | h
        · rw [le_antisymm (not_lt.1 h) (alt_gp_wsum_nonneg G _), zero_mul]
        · rw [le_antisymm (not_lt.1 h) (alt_gp_wsum_nonneg G _), mul_zero]
      calc Ekl x.1 x.2 ≤ _ := alt_gp_esum_slice_le G p x.1 x.2
        _ = 0 := h0
        _ ≤ _ := mul_nonneg (alt_gp_B_nonneg α β hα0 hβ0 hα1 hβ1 _ _) hE.le
  have hpart : ∑ x ∈ range (N + 1) ×ˢ range (N + 1), Ekl x.1 x.2 = esum G.μ G.E := by
    rw [sum_product' (f := Ekl)]; exact alt_gp_esum_partition G p N hNE
  have hex : ∃ x ∈ range (N + 1) ×ˢ range (N + 1), (0 : ℝ) < Ekl x.1 x.2 := by
    apply exists_lt_of_sum_lt
    rw [hpart, sum_const_zero]; exact hE
  obtain ⟨x, hx, hxpos⟩ := hex
  have hlt : ∃ x ∈ range (N + 1) ×ˢ range (N + 1),
      Ekl x.1 x.2 < alt_gp_B α β x.1 x.2 * esum G.μ G.E := by
    refine ⟨x, hx, hcon x.1 x.2 ?_ ?_⟩
    · by_contra h0
      have h0' := le_antisymm (not_lt.1 h0) (alt_gp_wsum_nonneg G _)
      have := alt_gp_esum_slice_le G p x.1 x.2
      rw [h0', zero_mul] at this
      exact absurd hxpos (not_lt.2 this)
    · by_contra h0
      have h0' := le_antisymm (not_lt.1 h0) (alt_gp_wsum_nonneg G _)
      have := alt_gp_esum_slice_le G p x.1 x.2
      rw [h0', mul_zero] at this
      exact absurd hxpos (not_lt.2 this)
  have := sum_lt_sum hle hlt
  rw [hpart, ← sum_mul, sum_product' (f := fun k l => alt_gp_B α β k l)] at this
  have h2 := mul_le_mul_of_nonneg_right hsum hE.le
  linarith

theorem alt_gp_F_ge (p : ℕ) (hp : p.Prime) (j : ℕ) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 2) :
    (p : ℝ) ^ j ≤ (p : ℝ) ^ j / ((1 - c) ^ 2 * (1 - 1 / (p : ℝ) ^ ((31 : ℝ) / 30)) ^ 10) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpr : (p : ℝ) ≤ (p : ℝ) ^ ((31 : ℝ) / 30) := by
    conv_lhs => rw [← Real.rpow_one (p : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hq0 : 0 < 1 / (p : ℝ) ^ ((31 : ℝ) / 30) := by positivity
  have hq1 : 1 / (p : ℝ) ^ ((31 : ℝ) / 30) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  apply le_div_self (by positivity)
  · apply mul_pos
    · apply pow_pos; linarith
    · apply pow_pos; linarith
  · calc (1 - c) ^ 2 * (1 - 1 / (p : ℝ) ^ ((31 : ℝ) / 30)) ^ 10 ≤ 1 * 1 := by
          apply mul_le_mul _ _ (by apply pow_nonneg; linarith) zero_le_one
          · apply pow_le_one₀ <;> linarith
          · apply pow_le_one₀ <;> linarith
      _ = 1 := by norm_num

theorem alt_gp_key (a b x S F P : ℝ) (j : ℕ) (ha : 0 < a) (hb : 0 < b) (hSy : a * b ≤ S)
    (hx : S * (20 / 21 : ℝ) ^ j / 1000 ≤ x) (hj : 1 ≤ j) (hP : 2 ≤ P) (hF : P ^ j ≤ F) :
    S ^ 2 / (a * b) * P / (2 * 10 ^ 33) ≤
      min 1 (x / (a * b)) * (x ^ 10 * (1 / a) ^ 9 * (1 / b) ^ 9 * F) := by
  set y := a * b with hy
  have hy0 : 0 < y := mul_pos ha hb
  have hS0 : 0 < S := lt_of_lt_of_le hy0 hSy
  set t : ℝ := (20 / 21 : ℝ) ^ j / 1000 with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by
    have : (20 / 21 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [ht]; linarith
  have hxS : S * t ≤ x := by rw [ht, ← mul_div_assoc]; exact hx
  have hx0 : 0 < x := lt_of_lt_of_le (mul_pos hS0 ht0) hxS
  have hmin : t ≤ min 1 (x / y) := by
    apply le_min ht1
    rw [le_div_iff₀ hy0]
    calc t * y ≤ t * S := mul_le_mul_of_nonneg_left hSy ht0.le
      _ = S * t := mul_comm _ _
      _ ≤ x := hxS
  have hab : (1 / a) ^ 9 * (1 / b) ^ 9 = 1 / y ^ 9 := by
    rw [hy, mul_pow, one_div_pow, one_div_pow, one_div_mul_one_div]
  have hF0 : 0 < F := lt_of_lt_of_le (by positivity) hF
  have h10 : (S * t) ^ 10 ≤ x ^ 10 := pow_le_pow_left₀ (by positivity) hxS 10
  have hS8 : y ^ 8 ≤ S ^ 8 := pow_le_pow_left₀ hy0.le hSy 8

  have htP : P / (2 * 10 ^ 33) ≤ t ^ 11 * P ^ j := by
    have hr : (1 : ℝ) / 2 ≤ (20 / 21 : ℝ) ^ 11 := by norm_num
    have hbase : 1 ≤ (20 / 21 : ℝ) ^ 11 * P := by nlinarith
    have hpow : (20 / 21 : ℝ) ^ 11 * P ≤ ((20 / 21 : ℝ) ^ 11 * P) ^ j := by
      conv_lhs => rw [← pow_one ((20 / 21 : ℝ) ^ 11 * P)]
      exact pow_le_pow_right₀ hbase hj
    have : t ^ 11 * P ^ j = ((20 / 21 : ℝ) ^ 11 * P) ^ j / 10 ^ 33 := by
      rw [ht, div_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm j 11]; ring
    rw [this, le_div_iff₀ (by norm_num)]
    have : P / (2 * 10 ^ 33) * 10 ^ 33 = (1 / 2) * P := by ring
    rw [this]
    nlinarith

  have hmain : t * (x ^ 10 * (1 / y ^ 9) * F) ≥ t ^ 11 * P ^ j * (S ^ 2 / y) := by
    have h1 : x ^ 10 * (1 / y ^ 9) * F ≥ (S * t) ^ 10 * (1 / y ^ 9) * P ^ j := by
      apply mul_le_mul (mul_le_mul_of_nonneg_right h10 (by positivity)) hF (by positivity)
        (by positivity)
    have h2 : (S * t) ^ 10 * (1 / y ^ 9) * P ^ j ≥ t ^ 10 * P ^ j * (S ^ 2 / y) := by
      have : S ^ 2 / y ≤ S ^ 10 * (1 / y ^ 9) := by
        rw [div_le_iff₀ hy0]
        have e : S ^ 10 * (1 / y ^ 9) * y = S ^ 2 * (S ^ 8 / y ^ 8) := by
          field_simp
        rw [e]
        have : 1 ≤ S ^ 8 / y ^ 8 := by rw [le_div_iff₀ (by positivity)]; linarith
        nlinarith [sq_nonneg S]
      calc t ^ 10 * P ^ j * (S ^ 2 / y) ≤ t ^ 10 * P ^ j * (S ^ 10 * (1 / y ^ 9)) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = (S * t) ^ 10 * (1 / y ^ 9) * P ^ j := by ring
    calc t ^ 11 * P ^ j * (S ^ 2 / y) = t * (t ^ 10 * P ^ j * (S ^ 2 / y)) := by ring
      _ ≤ t * ((S * t) ^ 10 * (1 / y ^ 9) * P ^ j) := mul_le_mul_of_nonneg_left h2 ht0.le
      _ ≤ t * (x ^ 10 * (1 / y ^ 9) * F) := mul_le_mul_of_nonneg_left h1 ht0.le
  have hval : min 1 (x / y) * (x ^ 10 * (1 / a) ^ 9 * (1 / b) ^ 9 * F) =
      min 1 (x / y) * (x ^ 10 * (1 / y ^ 9) * F) := by
    rw [mul_assoc (x ^ 10), hab]
  rw [hval]
  have hnn : 0 ≤ x ^ 10 * (1 / y ^ 9) * F := by positivity
  calc S ^ 2 / y * P / (2 * 10 ^ 33) = P / (2 * 10 ^ 33) * (S ^ 2 / y) := by ring
    _ ≤ t ^ 11 * P ^ j * (S ^ 2 / y) :=
        mul_le_mul_of_nonneg_right htP (by positivity)
    _ ≤ t * (x ^ 10 * (1 / y ^ 9) * F) := hmain
    _ ≤ min 1 (x / y) * (x ^ 10 * (1 / y ^ 9) * F) := mul_le_mul_of_nonneg_right hmin hnn

theorem alt_gp_diag (a b x F : ℝ) (ha : 0 < a) (hb : 0 < b) (ha1 : a ≤ 1) (hb1 : b ≤ 1)
    (hx : (a * b) ^ ((9 : ℝ) / 10) ≤ x) (hF : 1 ≤ F) :
    1 ≤ min 1 (x / (a * b)) * (x ^ 10 * (1 / a) ^ 9 * (1 / b) ^ 9 * F) := by
  set y := a * b with hy
  have hy0 : 0 < y := mul_pos ha hb
  have hy1 : y ≤ 1 := by
    calc y = a * b := rfl
      _ ≤ 1 * 1 := mul_le_mul ha1 hb1 hb.le zero_le_one
      _ = 1 := by norm_num
  have hyx : y ≤ x := by
    refine le_trans ?_ hx
    conv_lhs => rw [← Real.rpow_one y]
    exact Real.rpow_le_rpow_of_exponent_ge hy0 hy1 (by norm_num)
  have hmin : min 1 (x / y) = 1 := by
    rw [min_eq_left]; rw [le_div_iff₀ hy0]; linarith
  have hab : (1 / a) ^ 9 * (1 / b) ^ 9 = 1 / y ^ 9 := by
    rw [hy, mul_pow, one_div_pow, one_div_pow, one_div_mul_one_div]
  rw [hmin, one_mul, mul_assoc (x ^ 10), hab]
  have hx10 : y ^ 9 ≤ x ^ 10 := by
    have h1 : ((y ^ ((9 : ℝ) / 10)) ^ (10 : ℕ)) = y ^ 9 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; norm_num
    rw [← h1]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hy0.le _) hx 10
  have : 1 ≤ x ^ 10 * (1 / y ^ 9) := by
    rw [mul_one_div, le_div_iff₀ (by positivity)]; linarith
  nlinarith

theorem alt_gp_sharp_real (ak bk al bl η : ℝ) (hak0 : 0 ≤ ak) (hbk0 : 0 ≤ bk) (hal0 : 0 ≤ al)
    (hbl0 : 0 ≤ bl) (hak1 : ak ≤ 1) (hbk1 : bk ≤ 1) (hal1 : al ≤ 1) (hbl1 : bl ≤ 1)
    (hy : 0 < ak * bl)
    (hQ : (ak * (1 - bk) + bk * (1 - ak) + (al * (1 - bl) + bl * (1 - al))) ^ 2 / (ak * bl) ≤ 1 / 5)
    (hS : ak * (1 - bk) + bk * (1 - ak) + (al * (1 - bl) + bl * (1 - al)) ≤ η)
    (hη : 2 * η ≤ 1 / 2) :
    (1 - ak ≤ 2 * η ∧ 1 - bk ≤ 2 * η) ∨ (1 - al ≤ 2 * η ∧ 1 - bl ≤ 2 * η) := by
  set S := ak * (1 - bk) + bk * (1 - ak) + (al * (1 - bl) + bl * (1 - al)) with hSdef
  have t1 : 0 ≤ ak * (1 - bk) := mul_nonneg hak0 (by linarith)
  have t2 : 0 ≤ bk * (1 - ak) := mul_nonneg hbk0 (by linarith)
  have t3 : 0 ≤ al * (1 - bl) := mul_nonneg hal0 (by linarith)
  have t4 : 0 ≤ bl * (1 - al) := mul_nonneg hbl0 (by linarith)
  by_cases hbk : 1 / 2 ≤ bk
  · left
    have h1 : 1 - ak ≤ 2 * η := by nlinarith
    refine ⟨h1, ?_⟩
    have : 1 / 2 ≤ ak := by linarith
    nlinarith
  by_cases hal : 1 / 2 ≤ al
  · right
    have h1 : 1 - bl ≤ 2 * η := by nlinarith
    refine ⟨?_, h1⟩
    have : 1 / 2 ≤ bl := by linarith
    nlinarith
  exfalso
  push_neg at hbk hal
  have hS1 : (ak + bl) / 2 ≤ S := by nlinarith
  have hS2 : ak * bl ≤ S ^ 2 := by nlinarith [sq_nonneg (ak - bl)]
  rw [div_le_iff₀ hy] at hQ
  nlinarith

theorem lemma122 (G : GCDGraph) (hδ : 0 < G.density) (p : ℕ) (hp : p.Prime) (hpP : p ∉ G.P)
    (hpK : K40 < p) :
    (∃ k l : ℕ, 0 < (G.restrictPrime p k l hp hpP).density ∧
        (2 : ℝ) ^ (if k ≠ l then 1 else 0) ≤
          min 1 ((G.restrictPrime p k l hp hpP).density / G.density) *
            ((G.restrictPrime p k l hp hpP).quality / G.quality)) ∨
      G.IsSharp p := by
  obtain ⟨hE, hV, hW⟩ := alt_gp_pos G hδ
  obtain ⟨k, l, hVk, hWl, hB⟩ := alt_gp_lemma121 G hδ p
  set G' := G.restrictPrime p k l hp hpP with hG'
  set E' := esum G.μ (G.E.filter (fun e => e.1.factorization p = k ∧ e.2.factorization p = l))
    with hE'
  set Vk := wsum G.μ (vslice G.V p k) with hVkdef
  set Wl := wsum G.μ (vslice G.W p l) with hWldef
  set V := wsum G.μ G.V with hVdef
  set W := wsum G.μ G.W with hWdef
  set E := esum G.μ G.E with hEdef
  have hq : 0 < G.quality := (quality_pos_iff G).2 hδ
  have hq' := quality_restrictPrime G p k l hp hpP hE hVk hWl
  set F := (p : ℝ) ^ ((k - l) + (l - k)) /
          ((1 - (if k = l ∧ 1 ≤ k then 1 / (p : ℝ) else 0)) ^ 2 *
            (1 - 1 / (p : ℝ) ^ ((31 : ℝ) / 30)) ^ 10) with hFdef
  have hF : (p : ℝ) ^ ((k - l) + (l - k)) ≤ F := by
    apply alt_gp_F_ge p hp
    · split_ifs <;> positivity
    · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      split_ifs
      · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      · norm_num
  have hq'' : G'.quality = G.quality * (E' / E) ^ 10 * (V / Vk) ^ 9 * (W / Wl) ^ 9 * F := hq'
  have hdens : G'.density / G.density = (E' / E) / ((Vk / V) * (Wl / W)) := by
    show (E' / (Vk * Wl)) / (E / (V * W)) = _
    field_simp
  have hqual : G'.quality / G.quality =
      (E' / E) ^ 10 * (1 / (Vk / V)) ^ 9 * (1 / (Wl / W)) ^ 9 * F := by
    rw [hq'', one_div_div, one_div_div, mul_assoc, mul_assoc, mul_assoc,
      mul_div_cancel_left₀ _ hq.ne']
    ring
  have hE'E : E' ≤ E := by
    unfold E' E esum
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun i _ _ => mul_nonneg (G.μ_nonneg _) (G.μ_nonneg _))
  have hα0 : 0 < Vk / V := div_pos hVk hV
  have hβ0 : 0 < Wl / W := div_pos hWl hW
  have hα1 : Vk / V ≤ 1 := (div_le_one hV).2 (alt_gp_vslice_le G _ _ _)
  have hβ1 : Wl / W ≤ 1 := (div_le_one hW).2 (alt_gp_vslice_le G _ _ _)
  by_cases hkl : k = l
  ·
    subst hkl
    left
    refine ⟨k, k, ?_, ?_⟩
    · have hx : (Vk / V * (Wl / W)) ^ ((9 : ℝ) / 10) ≤ E' / E := by
        rw [le_div_iff₀ hE]; simpa [alt_gp_B] using hB
      have : 0 < E' := by
        have := mul_pos (Real.rpow_pos_of_pos (mul_pos hα0 hβ0) ((9 : ℝ) / 10)) hE
        have h2 := (le_div_iff₀ hE).1 hx
        linarith
      show 0 < E' / (Vk * Wl)
      positivity
    · rw [if_neg (by simp), pow_zero, hdens, hqual]
      apply alt_gp_diag _ _ _ _ hα0 hβ0 hα1 hβ1
      · rw [le_div_iff₀ hE]; simpa [alt_gp_B] using hB
      · simpa using hF
  ·
    set ak := Vk / V
    set bl := Wl / W
    set bk := wsum G.μ (vslice G.W p k) / W with hbk
    set al := wsum G.μ (vslice G.V p l) / V with hal
    have hbk0 : 0 ≤ bk := div_nonneg (alt_gp_wsum_nonneg G _) hW.le
    have hal0 : 0 ≤ al := div_nonneg (alt_gp_wsum_nonneg G _) hV.le
    have hbk1 : bk ≤ 1 := (div_le_one hW).2 (alt_gp_vslice_le G _ _ _)
    have hal1 : al ≤ 1 := (div_le_one hV).2 (alt_gp_vslice_le G _ _ _)
    have hbsum : bk + bl ≤ 1 := by
      rw [hbk, ← add_div, div_le_one hW]; exact alt_gp_two_slices G _ p k l hkl
    set S := ak * (1 - bk) + bk * (1 - ak) + (al * (1 - bl) + bl * (1 - al)) with hS
    have hSy : ak * bl ≤ S := by
      have t2 : 0 ≤ bk * (1 - ak) := mul_nonneg hbk0 (by linarith)
      have t3 : 0 ≤ al * (1 - bl) := mul_nonneg hal0 (by linarith)
      have t4 : 0 ≤ bl * (1 - al) := mul_nonneg hβ0.le (by linarith)
      have : ak * bl ≤ ak * (1 - bk) := mul_le_mul_of_nonneg_left (by linarith) hα0.le
      linarith
    have hj : 1 ≤ (k - l) + (l - k) := by omega
    have hx : S * (20 / 21 : ℝ) ^ ((k - l) + (l - k)) / 1000 ≤ E' / E := by
      rw [le_div_iff₀ hE]; simpa [alt_gp_B, hkl] using hB
    have hP : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hkey := alt_gp_key ak bl (E' / E) S F p ((k - l) + (l - k)) hα0 hβ0 hSy hx hj hP hF
    have hE'pos : 0 < E' := by
      have h1 : 0 < S * (20 / 21 : ℝ) ^ ((k - l) + (l - k)) / 1000 := by
        have := lt_of_lt_of_le (mul_pos hα0 hβ0) hSy; positivity
      have := lt_of_lt_of_le h1 hx
      exact (div_pos_iff_of_pos_right hE).1 this
    have hdpos : 0 < G'.density := by
      show 0 < E' / (Vk * Wl)
      positivity
    by_cases hbig : (2 : ℝ) ≤ min 1 (G'.density / G.density) * (G'.quality / G.quality)
    · left
      refine ⟨k, l, hdpos, ?_⟩
      rw [if_pos hkl, pow_one]; exact hbig
    · right
      push_neg at hbig
      rw [hdens, hqual] at hbig
      have hy0 : 0 < ak * bl := mul_pos hα0 hβ0
      have hpK' : (10 : ℝ) ^ 40 < p := by simpa [K40] using hpK
      have hQ : S ^ 2 / (ak * bl) < 4 * 10 ^ 33 / p := by
        have h1 := lt_of_le_of_lt hkey hbig
        have h2 := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2 * 10 ^ 33)).1 h1
        rw [lt_div_iff₀ (by positivity)]
        linarith
      have hSQ : S ≤ S ^ 2 / (ak * bl) := by
        rw [le_div_iff₀ hy0]
        have : 0 < S := lt_of_lt_of_le hy0 hSy
        calc S * (ak * bl) ≤ S * S := mul_le_mul_of_nonneg_left hSy this.le
          _ = S ^ 2 := (sq S).symm
      have hsmall : 4 * 10 ^ 33 / (p : ℝ) ≤ 1 / 10 ^ 6 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      have hres := alt_gp_sharp_real ak bk al bl (4 * 10 ^ 33 / p) hα0.le hbk0 hal0 hβ0.le
        hα1 hbk1 hal1 hβ1 hy0 (by linarith) (by linarith) (by linarith)
      have hKp : 2 * (4 * 10 ^ 33 / (p : ℝ)) ≤ K40 / p := by
        rw [← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity)]
        simp only [K40]; norm_num
      rcases hres with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨k, ?_, ?_⟩
        · have : 1 - K40 / p ≤ ak := by linarith
          calc (1 - K40 / p) * V ≤ ak * V := mul_le_mul_of_nonneg_right this hV.le
            _ = Vk := div_mul_cancel₀ _ hV.ne'
        · have : 1 - K40 / p ≤ bk := by linarith
          calc (1 - K40 / p) * W ≤ bk * W := mul_le_mul_of_nonneg_right this hW.le
            _ = wsum G.μ (vslice G.W p k) := div_mul_cancel₀ _ hW.ne'
      · refine ⟨l, ?_, ?_⟩
        · have : 1 - K40 / p ≤ al := by linarith
          calc (1 - K40 / p) * V ≤ al * V := mul_le_mul_of_nonneg_right this hV.le
            _ = wsum G.μ (vslice G.V p l) := div_mul_cancel₀ _ hV.ne'
        · have : 1 - K40 / p ≤ bl := by linarith
          calc (1 - K40 / p) * W ≤ bl * W := mul_le_mul_of_nonneg_right this hW.le
            _ = Wl := div_mul_cancel₀ _ hW.ne'

set_option maxRecDepth 100000 in
theorem prop81 (G : GCDGraph) (hδ : 0 < G.density) (hR : ∀ p ∈ G.R, T0 < (p : ℝ))
    (hflat : G.Rflat.Nonempty) :
    ∃ G' : GCDGraph, G'.IsSubgraph G ∧ 0 < G'.density ∧ G.P ⊂ G'.P ∧ G'.P ⊆ G.P ∪ G.R ∧
      G'.R ⊂ G.R ∧
      (2 : ℝ) ^ (newUnequal G' G) ≤ min 1 (G'.density / G.density) * (G'.quality / G.quality) := by
  classical
  obtain ⟨p, hp⟩ := hflat
  have hpR : p ∈ G.R := (mem_filter.1 hp).1
  have hns : ¬ G.IsSharp p := by
    have := (mem_filter.1 hp).2
    convert this
  have hpp : p.Prime := G.prime_of_mem_R hpR
  have hpP : p ∉ G.P := G.not_mem_P_of_mem_R hpR
  have hpK : K40 < p := by
    have h1 := hR p hpR
    have h2 : K40 < T0 := by
      simp only [K40, T0]; exact pow_lt_pow_right₀ (by norm_num) (by norm_num)
    linarith
  rcases lemma122 G hδ p hpp hpP hpK with ⟨k, l, hd, hq⟩ | hsh
  · refine ⟨G.restrictPrime p k l hpp hpP, restrictPrime_isSubgraph G p k l hpp hpP, hd, ?_, ?_,
      ?_, ?_⟩
    · exact ssubset_insert hpP
    · intro q hq
      rcases mem_insert.1 hq with rfl | hq
      · exact mem_union_right _ hpR
      · exact mem_union_left _ hq
    · refine lt_of_le_of_lt (R_restrictPrime_subset G p k l hpp hpP) ?_
      exact erase_ssubset hpR
    · have hN : newUnequal (G.restrictPrime p k l hpp hpP) G = if k ≠ l then 1 else 0 := by
        unfold newUnequal
        have hset : (insert p G.P \ G.P) = {p} := by
          ext q; simp only [mem_sdiff, mem_insert, mem_singleton]
          constructor
          · rintro ⟨h1 | h1, h2⟩
            · exact h1
            · exact absurd h1 h2
          · rintro rfl; exact ⟨Or.inl rfl, hpP⟩
        show ((insert p G.P \ G.P).filter
          (fun q => Function.update G.f p k q ≠ Function.update G.g p l q)).card = _
        rw [hset, filter_singleton, Function.update_self, Function.update_self]
        split_ifs <;> simp
      rw [hN]; exact hq
  · exact absurd hsh hns

end GCDGraph

end DuffinSchaeffer

end

-- ErdosLean.DuffinSchaeffer.Parts.SmallPrimes
section

open Finset

namespace DuffinSchaeffer

namespace GCDGraph

noncomputable def alt_sp_B (α β : ℕ → ℝ) (k l : ℕ) : ℝ :=
  if k = l then (α k * β k) ^ ((9 : ℝ) / 10) else
    (α k * (1 - β k) + β k * (1 - α k) + (α l * (1 - β l) + β l * (1 - α l))) *
      (20 / 21 : ℝ) ^ ((k - l) + (l - k)) / 1000

theorem alt_sp_geom_eq (m : ℕ) :
    ∑ i ∈ range m, (20 / 21 : ℝ) ^ (i + 1) = 20 * (1 - (20 / 21 : ℝ) ^ m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; ring

theorem alt_sp_geom_le (m : ℕ) : ∑ i ∈ range m, (20 / 21 : ℝ) ^ (i + 1) ≤ 20 := by
  rw [alt_sp_geom_eq]
  have : (0 : ℝ) ≤ (20 / 21 : ℝ) ^ m := by positivity
  linarith

theorem alt_sp_offdiag (n k : ℕ) :
    ∑ l ∈ range n, (if k = l then (0 : ℝ) else (20 / 21 : ℝ) ^ ((k - l) + (l - k))) ≤ 40 := by
  have hpt : ∀ l ∈ range n, (if k = l then (0 : ℝ) else (20 / 21 : ℝ) ^ ((k - l) + (l - k))) ≤
      (if l < k then (20 / 21 : ℝ) ^ (k - l) else 0) +
        (if k < l then (20 / 21 : ℝ) ^ (l - k) else 0) := by
    intro l _
    rcases lt_trichotomy l k with h | h | h
    · rw [if_neg (by omega), if_pos h, if_neg (by omega), add_zero]
      have : l - k = 0 := by omega
      rw [this, add_zero]
    · subst h; simp
    · rw [if_neg (by omega), if_neg (by omega), if_pos h, zero_add]
      have : k - l = 0 := by omega
      rw [this, zero_add]
  refine (sum_le_sum hpt).trans ?_
  rw [sum_add_distrib, ← sum_filter, ← sum_filter]
  have h1 : ∑ l ∈ (range n).filter (fun l => l < k), (20 / 21 : ℝ) ^ (k - l) ≤ 20 := by
    have hsub : (range n).filter (fun l => l < k) ⊆ range k := by
      intro l hl; simp only [mem_filter, mem_range] at hl ⊢; exact hl.2
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
    rw [← sum_range_reflect]
    refine le_of_eq_of_le (sum_congr rfl ?_) (alt_sp_geom_le k)
    intro j hj
    simp only [mem_range] at hj
    congr 1
    omega
  have h2 : ∑ l ∈ (range n).filter (fun l => k < l), (20 / 21 : ℝ) ^ (l - k) ≤ 20 := by
    have hset : (range n).filter (fun l => k < l) = Ico (k + 1) n := by
      ext l; simp only [mem_filter, mem_range, mem_Ico]; omega
    rw [hset, sum_Ico_eq_sum_range]
    refine le_of_eq_of_le (sum_congr rfl ?_) (alt_sp_geom_le (n - (k + 1)))
    intro j _
    congr 1
    omega
  linarith

theorem alt_sp_sqrt_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a * b) ^ ((1 : ℝ) / 2) ≤ (a + b) / 2 := by
  rw [Real.mul_rpow ha hb]
  have := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 / 2) (w₂ := 1 / 2) (p₁ := a) (p₂ := b)
    (by norm_num) (by norm_num) ha hb (by norm_num)
  linarith

theorem alt_sp_sum_bound (n : ℕ) (α β : ℕ → ℝ) (hα0 : ∀ k, 0 ≤ α k) (hβ0 : ∀ k, 0 ≤ β k)
    (hα : ∑ k ∈ range n, α k = 1) (hβ : ∑ k ∈ range n, β k = 1) :
    ∑ k ∈ range n, ∑ l ∈ range n, alt_sp_B α β k l ≤ 1 := by
  have hα1 : ∀ k ∈ range n, α k ≤ 1 := fun k hk => by
    rw [← hα]; exact single_le_sum (fun i _ => hα0 i) hk
  have hβ1 : ∀ k ∈ range n, β k ≤ 1 := fun k hk => by
    rw [← hβ]; exact single_le_sum (fun i _ => hβ0 i) hk
  have hn : (range n).Nonempty := by
    rw [nonempty_iff_ne_empty]; intro h; rw [h, sum_empty] at hα; norm_num at hα
  set A : ℕ → ℝ := fun k => α k * (1 - β k) + β k * (1 - α k) with hA
  set e : ℕ → ℕ → ℝ := fun k l =>
    if k = l then (0 : ℝ) else (20 / 21 : ℝ) ^ ((k - l) + (l - k)) with he
  have hA0 : ∀ k ∈ range n, 0 ≤ A k := fun k hk => by
    have := hα1 k hk; have := hβ1 k hk; have := hα0 k; have := hβ0 k
    simp only [hA]; nlinarith
  have he0 : ∀ k l, 0 ≤ e k l := fun k l => by simp only [he]; split_ifs <;> positivity
  have hesymm : ∀ k l, e k l = e l k := fun k l => by
    simp only [he]
    by_cases h : k = l
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h), add_comm]
  have hB : ∀ k l, alt_sp_B α β k l =
      (if k = l then (α k * β k) ^ ((9 : ℝ) / 10) else 0) +
        (A k * e k l / 1000 + A l * e k l / 1000) := fun k l => by
    simp only [alt_sp_B, hA, he]
    split_ifs <;> ring
  simp_rw [hB, sum_add_distrib]
  rw [sum_comm (f := fun k l => A l * e k l / 1000)]

  have hdiag : ∀ k ∈ range n, ∑ l ∈ range n, (if k = l then (α k * β k) ^ ((9 : ℝ) / 10) else 0)
      = (α k * β k) ^ ((9 : ℝ) / 10) := fun k hk => by rw [sum_ite_eq, if_pos hk]
  rw [sum_congr rfl hdiag]

  have hoff1 : ∀ k ∈ range n, ∑ l ∈ range n, A k * e k l / 1000 ≤ A k * 40 / 1000 := by
    intro k hk
    rw [← sum_div, ← mul_sum]
    gcongr
    · exact hA0 k hk
    · exact alt_sp_offdiag n k
  have hoff2 : ∀ l ∈ range n, ∑ k ∈ range n, A l * e k l / 1000 ≤ A l * 40 / 1000 := by
    intro l hl
    simp_rw [hesymm _ l]
    exact hoff1 l hl
  have hS2 := add_le_add (sum_le_sum hoff1) (sum_le_sum hoff2)

  set D := ∑ k ∈ range n, α k * β k with hD
  have hsumA : ∑ k ∈ range n, A k * 40 / 1000 = (2 - 2 * D) * 40 / 1000 := by
    rw [← sum_div, ← sum_mul]
    congr 2
    simp only [hA, hD, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib, hα, hβ]
    rw [show ∑ i ∈ range n, β i * α i = ∑ i ∈ range n, α i * β i from
      sum_congr rfl fun i _ => mul_comm _ _]
    ring

  obtain ⟨k0, hk0, hmax⟩ := exists_max_image (range n) (fun k => α k * β k) hn
  set γ := α k0 * β k0 with hγ
  have hγ0 : 0 ≤ γ := mul_nonneg (hα0 k0) (hβ0 k0)
  have hγ1 : γ ≤ 1 := by
    have := hα1 k0 hk0; have := hβ1 k0 hk0
    calc γ = α k0 * β k0 := rfl
      _ ≤ 1 * 1 := mul_le_mul (hα1 k0 hk0) (hβ1 k0 hk0) (hβ0 k0) zero_le_one
      _ = 1 := by norm_num
  have hDγ : γ ≤ D := single_le_sum (f := fun k => α k * β k)
    (fun i _ => mul_nonneg (hα0 i) (hβ0 i)) hk0
  have hS1 : ∑ k ∈ range n, (α k * β k) ^ ((9 : ℝ) / 10) ≤ γ ^ ((2 : ℝ) / 5) := by
    have hpt : ∀ k ∈ range n, (α k * β k) ^ ((9 : ℝ) / 10) ≤
        γ ^ ((2 : ℝ) / 5) * ((α k + β k) / 2) := by
      intro k hk
      have hx0 : 0 ≤ α k * β k := mul_nonneg (hα0 k) (hβ0 k)
      rw [show (9 : ℝ) / 10 = 2 / 5 + 1 / 2 by norm_num, Real.rpow_add' hx0 (by norm_num)]
      exact mul_le_mul (Real.rpow_le_rpow hx0 (hmax k hk) (by norm_num))
        (alt_sp_sqrt_le _ _ (hα0 k) (hβ0 k)) (by positivity) (by positivity)
    refine (sum_le_sum hpt).trans (le_of_eq ?_)
    rw [← mul_sum, ← sum_div, sum_add_distrib, hα, hβ]
    norm_num
  have hbern : γ ^ ((2 : ℝ) / 5) ≤ 1 + 2 / 5 * (γ - 1) := by
    have := rpow_one_add_le_one_add_mul_self (s := γ - 1) (by linarith)
      (p := (2 : ℝ) / 5) (by norm_num) (by norm_num)
    simpa using this
  linarith

theorem alt_sp_pos (G : GCDGraph) (hδ : 0 < G.density) :
    0 < esum G.μ G.E ∧ 0 < wsum G.μ G.V ∧ 0 < wsum G.μ G.W := by
  have hV0 : 0 ≤ wsum G.μ G.V := sum_nonneg fun i _ => G.μ_nonneg i
  have hW0 : 0 ≤ wsum G.μ G.W := sum_nonneg fun i _ => G.μ_nonneg i
  unfold density at hδ
  have hVW : wsum G.μ G.V * wsum G.μ G.W ≠ 0 := by
    intro h; rw [h, div_zero] at hδ; exact lt_irrefl _ hδ
  have hVW' : 0 < wsum G.μ G.V * wsum G.μ G.W :=
    lt_of_le_of_ne (mul_nonneg hV0 hW0) (Ne.symm hVW)
  refine ⟨(div_pos_iff_of_pos_right hVW').1 hδ,
    lt_of_le_of_ne hV0 (fun h => hVW (by rw [← h, zero_mul])),
    lt_of_le_of_ne hW0 (fun h => hVW (by rw [← h, mul_zero]))⟩

theorem alt_sp_wsum_nonneg (G : GCDGraph) (S : Finset ℕ) : 0 ≤ wsum G.μ S :=
  sum_nonneg fun i _ => G.μ_nonneg i

theorem alt_sp_esum_nonneg (G : GCDGraph) (S : Finset (ℕ × ℕ)) : 0 ≤ esum G.μ S :=
  sum_nonneg fun i _ => mul_nonneg (G.μ_nonneg _) (G.μ_nonneg _)

theorem alt_sp_vslice_le (G : GCDGraph) (S : Finset ℕ) (p k : ℕ) :
    wsum G.μ (vslice S p k) ≤ wsum G.μ S :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => G.μ_nonneg i)

theorem alt_sp_two_slices (G : GCDGraph) (S : Finset ℕ) (p k l : ℕ) (hkl : k ≠ l) :
    wsum G.μ (vslice S p k) + wsum G.μ (vslice S p l) ≤ wsum G.μ S := by
  unfold wsum vslice
  rw [← sum_union (disjoint_filter.2 (fun v _ h1 h2 => hkl (h1.symm.trans h2)))]
  exact sum_le_sum_of_subset_of_nonneg (union_subset (filter_subset _ _) (filter_subset _ _))
    (fun i _ _ => G.μ_nonneg i)

theorem alt_sp_wsum_partition (G : GCDGraph) (S : Finset ℕ) (p N : ℕ)
    (hN : ∀ v ∈ S, v.factorization p ≤ N) :
    ∑ k ∈ range (N + 1), wsum G.μ (vslice S p k) = wsum G.μ S := by
  unfold wsum vslice
  exact sum_fiberwise_of_maps_to (fun v hv => mem_range.2 (Nat.lt_succ_of_le (hN v hv))) G.μ

theorem alt_sp_esum_partition (G : GCDGraph) (p N : ℕ)
    (hN : ∀ e ∈ G.E, e.1.factorization p ≤ N ∧ e.2.factorization p ≤ N) :
    ∑ k ∈ range (N + 1), ∑ l ∈ range (N + 1),
      esum G.μ (G.E.filter (fun e => e.1.factorization p = k ∧ e.2.factorization p = l)) =
      esum G.μ G.E := by
  rw [← sum_product' (f := fun k l =>
    esum G.μ (G.E.filter (fun e => e.1.factorization p = k ∧ e.2.factorization p = l)))]
  have h := sum_fiberwise_of_maps_to (s := G.E) (t := range (N + 1) ×ˢ range (N + 1))
    (g := fun e : ℕ × ℕ => (e.1.factorization p, e.2.factorization p))
    (fun e he => mem_product.2 ⟨mem_range.2 (Nat.lt_succ_of_le (hN e he).1),
      mem_range.2 (Nat.lt_succ_of_le (hN e he).2)⟩) (fun e => G.μ e.1 * G.μ e.2)
  unfold esum
  rw [← h]
  refine sum_congr rfl fun x _ => sum_congr ?_ fun _ _ => rfl
  ext e
  simp [Prod.ext_iff]

theorem alt_sp_esum_slice_le (G : GCDGraph) (p k l : ℕ) :
    esum G.μ (G.E.filter (fun e => e.1.factorization p = k ∧ e.2.factorization p = l)) ≤
      wsum G.μ (vslice G.V p k) * wsum G.μ (vslice G.W p l) := by
  have hsub : G.E.filter (fun e => e.1.factorization p = k ∧ e.2.factorization p = l) ⊆
      vslice G.V p k ×ˢ vslice G.W p l := by
    intro e he
    obtain ⟨he, h1, h2⟩ := mem_filter.1 he
    obtain ⟨hv, hw⟩ := mem_product.1 (G.E_sub he)
    exact mem_product.2 ⟨mem_filter.2 ⟨hv, h1⟩, mem_filter.2 ⟨hw, h2⟩⟩
  unfold esum wsum
  rw [sum_mul_sum, ← sum_product']
  exact sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ => mul_nonneg (G.μ_nonneg _) (G.μ_nonneg _))

theorem alt_sp_B_nonneg (α β : ℕ → ℝ) (hα0 : ∀ k, 0 ≤ α k) (hβ0 : ∀ k, 0 ≤ β k)
    (hα1 : ∀ k, α k ≤ 1) (hβ1 : ∀ k, β k ≤ 1) (k l : ℕ) : 0 ≤ alt_sp_B α β k l := by
  unfold alt_sp_B
  split_ifs
  · exact Real.rpow_nonneg (mul_nonneg (hα0 k) (hβ0 k)) _
  · have := hα0 k; have := hβ0 k; have := hα1 k; have := hβ1 k
    have := hα0 l; have := hβ0 l; have := hα1 l; have := hβ1 l
    have h1 : 0 ≤ α k * (1 - β k) + β k * (1 - α k) + (α l * (1 - β l) + β l * (1 - α l)) := by
      nlinarith
    positivity

theorem alt_sp_lemma121 (G : GCDGraph) (hδ : 0 < G.density) (p : ℕ) :
    ∃ k l : ℕ, 0 < wsum G.μ (vslice G.V p k) ∧ 0 < wsum G.μ (vslice G.W p l) ∧
      alt_sp_B (fun k => wsum G.μ (vslice G.V p k) / wsum G.μ G.V)
          (fun l => wsum G.μ (vslice G.W p l) / wsum G.μ G.W) k l * esum G.μ G.E ≤
        esum G.μ (G.E.filter (fun e => e.1.factorization p = k ∧ e.2.factorization p = l)) := by
  obtain ⟨hE, hV, hW⟩ := alt_sp_pos G hδ
  set N := (G.V ∪ G.W).sup (fun v => v.factorization p) with hNdef
  have hNV : ∀ v ∈ G.V, v.factorization p ≤ N := fun v hv =>
    le_sup (f := fun v => v.factorization p) (mem_union_left _ hv)
  have hNW : ∀ v ∈ G.W, v.factorization p ≤ N := fun v hv =>
    le_sup (f := fun v => v.factorization p) (mem_union_right _ hv)
  have hNE : ∀ e ∈ G.E, e.1.factorization p ≤ N ∧ e.2.factorization p ≤ N := fun e he => by
    obtain ⟨hv, hw⟩ := mem_product.1 (G.E_sub he)
    exact ⟨hNV _ hv, hNW _ hw⟩
  set α : ℕ → ℝ := fun k => wsum G.μ (vslice G.V p k) / wsum G.μ G.V with hα
  set β : ℕ → ℝ := fun l => wsum G.μ (vslice G.W p l) / wsum G.μ G.W with hβ
  have hα0 : ∀ k, 0 ≤ α k := fun k => div_nonneg (alt_sp_wsum_nonneg G _) hV.le
  have hβ0 : ∀ k, 0 ≤ β k := fun k => div_nonneg (alt_sp_wsum_nonneg G _) hW.le
  have hα1 : ∀ k, α k ≤ 1 := fun k => (div_le_one hV).2 (alt_sp_vslice_le G _ _ _)
  have hβ1 : ∀ k, β k ≤ 1 := fun k => (div_le_one hW).2 (alt_sp_vslice_le G _ _ _)
  have hαs : ∑ k ∈ range (N + 1), α k = 1 := by
    simp only [hα]; rw [← sum_div, alt_sp_wsum_partition G _ p N hNV, div_self hV.ne']
  have hβs : ∑ k ∈ range (N + 1), β k = 1 := by
    simp only [hβ]; rw [← sum_div, alt_sp_wsum_partition G _ p N hNW, div_self hW.ne']
  have hsum := alt_sp_sum_bound (N + 1) α β hα0 hβ0 hαs hβs
  by_contra hcon
  push_neg at hcon
  set Ekl : ℕ → ℕ → ℝ := fun k l =>
    esum G.μ (G.E.filter (fun e => e.1.factorization p = k ∧ e.2.factorization p = l)) with hEkl
  have hle : ∀ x ∈ range (N + 1) ×ˢ range (N + 1),
      Ekl x.1 x.2 ≤ alt_sp_B α β x.1 x.2 * esum G.μ G.E := by
    intro x _
    by_cases h : 0 < wsum G.μ (vslice G.V p x.1) ∧ 0 < wsum G.μ (vslice G.W p x.2)
    · exact (hcon x.1 x.2 h.1 h.2).le
    · have h0 : wsum G.μ (vslice G.V p x.1) * wsum G.μ (vslice G.W p x.2) = 0 := by
        rcases not_and_or.1 h with h | h
        · rw [le_antisymm (not_lt.1 h) (alt_sp_wsum_nonneg G _), zero_mul]
        · rw [le_antisymm (not_lt.1 h) (alt_sp_wsum_nonneg G _), mul_zero]
      calc Ekl x.1 x.2 ≤ _ := alt_sp_esum_slice_le G p x.1 x.2
        _ = 0 := h0
        _ ≤ _ := mul_nonneg (alt_sp_B_nonneg α β hα0 hβ0 hα1 hβ1 _ _) hE.le
  have hpart : ∑ x ∈ range (N + 1) ×ˢ range (N + 1), Ekl x.1 x.2 = esum G.μ G.E := by
    rw [sum_product' (f := Ekl)]; exact alt_sp_esum_partition G p N hNE
  have hex : ∃ x ∈ range (N + 1) ×ˢ range (N + 1), (0 : ℝ) < Ekl x.1 x.2 := by
    apply exists_lt_of_sum_lt
    rw [hpart, sum_const_zero]; exact hE
  obtain ⟨x, hx, hxpos⟩ := hex
  have hlt : ∃ x ∈ range (N + 1) ×ˢ range (N + 1),
      Ekl x.1 x.2 < alt_sp_B α β x.1 x.2 * esum G.μ G.E := by
    refine ⟨x, hx, hcon x.1 x.2 ?_ ?_⟩
    · by_contra h0
      have h0' := le_antisymm (not_lt.1 h0) (alt_sp_wsum_nonneg G _)
      have := alt_sp_esum_slice_le G p x.1 x.2
      rw [h0', zero_mul] at this
      exact absurd hxpos (not_lt.2 this)
    · by_contra h0
      have h0' := le_antisymm (not_lt.1 h0) (alt_sp_wsum_nonneg G _)
      have := alt_sp_esum_slice_le G p x.1 x.2
      rw [h0', mul_zero] at this
      exact absurd hxpos (not_lt.2 this)
  have := sum_lt_sum hle hlt
  rw [hpart, ← sum_mul, sum_product' (f := fun k l => alt_sp_B α β k l)] at this
  have h2 := mul_le_mul_of_nonneg_right hsum hE.le
  linarith

theorem alt_sp_F_ge (p : ℕ) (hp : p.Prime) (j : ℕ) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 2) :
    (p : ℝ) ^ j ≤ (p : ℝ) ^ j / ((1 - c) ^ 2 * (1 - 1 / (p : ℝ) ^ ((31 : ℝ) / 30)) ^ 10) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpr : (p : ℝ) ≤ (p : ℝ) ^ ((31 : ℝ) / 30) := by
    conv_lhs => rw [← Real.rpow_one (p : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hq0 : 0 < 1 / (p : ℝ) ^ ((31 : ℝ) / 30) := by positivity
  have hq1 : 1 / (p : ℝ) ^ ((31 : ℝ) / 30) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  apply le_div_self (by positivity)
  · apply mul_pos
    · apply pow_pos; linarith
    · apply pow_pos; linarith
  · calc (1 - c) ^ 2 * (1 - 1 / (p : ℝ) ^ ((31 : ℝ) / 30)) ^ 10 ≤ 1 * 1 := by
          apply mul_le_mul _ _ (by apply pow_nonneg; linarith) zero_le_one
          · apply pow_le_one₀ <;> linarith
          · apply pow_le_one₀ <;> linarith
      _ = 1 := by norm_num

theorem alt_sp_key (a b x S F P : ℝ) (j : ℕ) (ha : 0 < a) (hb : 0 < b) (hSy : a * b ≤ S)
    (hx : S * (20 / 21 : ℝ) ^ j / 1000 ≤ x) (hj : 1 ≤ j) (hP : 2 ≤ P) (hF : P ^ j ≤ F) :
    S ^ 2 / (a * b) * P / (2 * 10 ^ 33) ≤
      min 1 (x / (a * b)) * (x ^ 10 * (1 / a) ^ 9 * (1 / b) ^ 9 * F) := by
  set y := a * b with hy
  have hy0 : 0 < y := mul_pos ha hb
  have hS0 : 0 < S := lt_of_lt_of_le hy0 hSy
  set t : ℝ := (20 / 21 : ℝ) ^ j / 1000 with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by
    have : (20 / 21 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [ht]; linarith
  have hxS : S * t ≤ x := by rw [ht, ← mul_div_assoc]; exact hx
  have hx0 : 0 < x := lt_of_lt_of_le (mul_pos hS0 ht0) hxS
  have hmin : t ≤ min 1 (x / y) := by
    apply le_min ht1
    rw [le_div_iff₀ hy0]
    calc t * y ≤ t * S := mul_le_mul_of_nonneg_left hSy ht0.le
      _ = S * t := mul_comm _ _
      _ ≤ x := hxS
  have hab : (1 / a) ^ 9 * (1 / b) ^ 9 = 1 / y ^ 9 := by
    rw [hy, mul_pow, one_div_pow, one_div_pow, one_div_mul_one_div]
  have hF0 : 0 < F := lt_of_lt_of_le (by positivity) hF
  have h10 : (S * t) ^ 10 ≤ x ^ 10 := pow_le_pow_left₀ (by positivity) hxS 10
  have hS8 : y ^ 8 ≤ S ^ 8 := pow_le_pow_left₀ hy0.le hSy 8

  have htP : P / (2 * 10 ^ 33) ≤ t ^ 11 * P ^ j := by
    have hr : (1 : ℝ) / 2 ≤ (20 / 21 : ℝ) ^ 11 := by norm_num
    have hbase : 1 ≤ (20 / 21 : ℝ) ^ 11 * P := by nlinarith
    have hpow : (20 / 21 : ℝ) ^ 11 * P ≤ ((20 / 21 : ℝ) ^ 11 * P) ^ j := by
      conv_lhs => rw [← pow_one ((20 / 21 : ℝ) ^ 11 * P)]
      exact pow_le_pow_right₀ hbase hj
    have : t ^ 11 * P ^ j = ((20 / 21 : ℝ) ^ 11 * P) ^ j / 10 ^ 33 := by
      rw [ht, div_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm j 11]; ring
    rw [this, le_div_iff₀ (by norm_num)]
    have : P / (2 * 10 ^ 33) * 10 ^ 33 = (1 / 2) * P := by ring
    rw [this]
    nlinarith

  have hmain : t * (x ^ 10 * (1 / y ^ 9) * F) ≥ t ^ 11 * P ^ j * (S ^ 2 / y) := by
    have h1 : x ^ 10 * (1 / y ^ 9) * F ≥ (S * t) ^ 10 * (1 / y ^ 9) * P ^ j := by
      apply mul_le_mul (mul_le_mul_of_nonneg_right h10 (by positivity)) hF (by positivity)
        (by positivity)
    have h2 : (S * t) ^ 10 * (1 / y ^ 9) * P ^ j ≥ t ^ 10 * P ^ j * (S ^ 2 / y) := by
      have : S ^ 2 / y ≤ S ^ 10 * (1 / y ^ 9) := by
        rw [div_le_iff₀ hy0]
        have e : S ^ 10 * (1 / y ^ 9) * y = S ^ 2 * (S ^ 8 / y ^ 8) := by
          field_simp
        rw [e]
        have : 1 ≤ S ^ 8 / y ^ 8 := by rw [le_div_iff₀ (by positivity)]; linarith
        nlinarith [sq_nonneg S]
      calc t ^ 10 * P ^ j * (S ^ 2 / y) ≤ t ^ 10 * P ^ j * (S ^ 10 * (1 / y ^ 9)) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = (S * t) ^ 10 * (1 / y ^ 9) * P ^ j := by ring
    calc t ^ 11 * P ^ j * (S ^ 2 / y) = t * (t ^ 10 * P ^ j * (S ^ 2 / y)) := by ring
      _ ≤ t * ((S * t) ^ 10 * (1 / y ^ 9) * P ^ j) := mul_le_mul_of_nonneg_left h2 ht0.le
      _ ≤ t * (x ^ 10 * (1 / y ^ 9) * F) := mul_le_mul_of_nonneg_left h1 ht0.le
  have hval : min 1 (x / y) * (x ^ 10 * (1 / a) ^ 9 * (1 / b) ^ 9 * F) =
      min 1 (x / y) * (x ^ 10 * (1 / y ^ 9) * F) := by
    rw [mul_assoc (x ^ 10), hab]
  rw [hval]
  have hnn : 0 ≤ x ^ 10 * (1 / y ^ 9) * F := by positivity
  calc S ^ 2 / y * P / (2 * 10 ^ 33) = P / (2 * 10 ^ 33) * (S ^ 2 / y) := by ring
    _ ≤ t ^ 11 * P ^ j * (S ^ 2 / y) :=
        mul_le_mul_of_nonneg_right htP (by positivity)
    _ ≤ t * (x ^ 10 * (1 / y ^ 9) * F) := hmain
    _ ≤ min 1 (x / y) * (x ^ 10 * (1 / y ^ 9) * F) := mul_le_mul_of_nonneg_right hmin hnn

theorem alt_sp_diag (a b x F : ℝ) (ha : 0 < a) (hb : 0 < b) (ha1 : a ≤ 1) (hb1 : b ≤ 1)
    (hx : (a * b) ^ ((9 : ℝ) / 10) ≤ x) (hF : 1 ≤ F) :
    1 ≤ min 1 (x / (a * b)) * (x ^ 10 * (1 / a) ^ 9 * (1 / b) ^ 9 * F) := by
  set y := a * b with hy
  have hy0 : 0 < y := mul_pos ha hb
  have hy1 : y ≤ 1 := by
    calc y = a * b := rfl
      _ ≤ 1 * 1 := mul_le_mul ha1 hb1 hb.le zero_le_one
      _ = 1 := by norm_num
  have hyx : y ≤ x := by
    refine le_trans ?_ hx
    conv_lhs => rw [← Real.rpow_one y]
    exact Real.rpow_le_rpow_of_exponent_ge hy0 hy1 (by norm_num)
  have hmin : min 1 (x / y) = 1 := by
    rw [min_eq_left]; rw [le_div_iff₀ hy0]; linarith
  have hab : (1 / a) ^ 9 * (1 / b) ^ 9 = 1 / y ^ 9 := by
    rw [hy, mul_pow, one_div_pow, one_div_pow, one_div_mul_one_div]
  rw [hmin, one_mul, mul_assoc (x ^ 10), hab]
  have hx10 : y ^ 9 ≤ x ^ 10 := by
    have h1 : ((y ^ ((9 : ℝ) / 10)) ^ (10 : ℕ)) = y ^ 9 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; norm_num
    rw [← h1]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hy0.le _) hx 10
  have : 1 ≤ x ^ 10 * (1 / y ^ 9) := by
    rw [mul_one_div, le_div_iff₀ (by positivity)]; linarith
  nlinarith

theorem alt_sp_sharp_real (ak bk al bl η : ℝ) (hak0 : 0 ≤ ak) (hbk0 : 0 ≤ bk) (hal0 : 0 ≤ al)
    (hbl0 : 0 ≤ bl) (hak1 : ak ≤ 1) (hbk1 : bk ≤ 1) (hal1 : al ≤ 1) (hbl1 : bl ≤ 1)
    (hy : 0 < ak * bl)
    (hQ : (ak * (1 - bk) + bk * (1 - ak) + (al * (1 - bl) + bl * (1 - al))) ^ 2 / (ak * bl) ≤ 1 / 5)
    (hS : ak * (1 - bk) + bk * (1 - ak) + (al * (1 - bl) + bl * (1 - al)) ≤ η)
    (hη : 2 * η ≤ 1 / 2) :
    (1 - ak ≤ 2 * η ∧ 1 - bk ≤ 2 * η) ∨ (1 - al ≤ 2 * η ∧ 1 - bl ≤ 2 * η) := by
  set S := ak * (1 - bk) + bk * (1 - ak) + (al * (1 - bl) + bl * (1 - al)) with hSdef
  have t1 : 0 ≤ ak * (1 - bk) := mul_nonneg hak0 (by linarith)
  have t2 : 0 ≤ bk * (1 - ak) := mul_nonneg hbk0 (by linarith)
  have t3 : 0 ≤ al * (1 - bl) := mul_nonneg hal0 (by linarith)
  have t4 : 0 ≤ bl * (1 - al) := mul_nonneg hbl0 (by linarith)
  by_cases hbk : 1 / 2 ≤ bk
  · left
    have h1 : 1 - ak ≤ 2 * η := by nlinarith
    refine ⟨h1, ?_⟩
    have : 1 / 2 ≤ ak := by linarith
    nlinarith
  by_cases hal : 1 / 2 ≤ al
  · right
    have h1 : 1 - bl ≤ 2 * η := by nlinarith
    refine ⟨?_, h1⟩
    have : 1 / 2 ≤ bl := by linarith
    nlinarith
  exfalso
  push_neg at hbk hal
  have hS1 : (ak + bl) / 2 ≤ S := by nlinarith
  have hS2 : ak * bl ≤ S ^ 2 := by nlinarith [sq_nonneg (ak - bl)]
  rw [div_le_iff₀ hy] at hQ
  nlinarith

theorem alt_sp_density_nonneg (G : GCDGraph) : 0 ≤ G.density :=
  div_nonneg (alt_sp_esum_nonneg G _) (mul_nonneg (alt_sp_wsum_nonneg G _) (alt_sp_wsum_nonneg G _))

theorem alt_sp_ratio_ge (d d' q q' c : ℝ) (h1 : c ≤ q' / q) (h2 : c ≤ d' / d * (q' / q)) :
    c ≤ min 1 (d' / d) * (q' / q) := by
  rcases le_total 1 (d' / d) with h | h
  · rw [min_eq_left h, one_mul]; exact h1
  · rw [min_eq_right h]; exact h2

theorem alt_sp_ratio_mono (d d1 d' q q1 q' : ℝ) (hd : 0 < d) (hq : 0 < q) (hdd1 : d ≤ d1)
    (hqq1 : q ≤ q1) (hd' : 0 ≤ d') (hq' : 0 ≤ q') :
    min 1 (d' / d1) * (q' / q1) ≤ min 1 (d' / d) * (q' / q) := by
  have h1 : d' / d1 ≤ d' / d := div_le_div_of_nonneg_left hd' hd hdd1
  have h2 : q' / q1 ≤ q' / q := div_le_div_of_nonneg_left hq' hq hqq1
  exact mul_le_mul (min_le_min_left _ h1) h2 (div_nonneg hq' (hq.trans_le hqq1).le)
    (le_min zero_le_one (div_nonneg hd' hd.le))

theorem alt_sp_ratio_chain (d0 d1 d2 q0 q1 q2 : ℝ) (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 ≤ d2)
    (hq0 : 0 < q0) (hq1 : 0 < q1) (hq2 : 0 ≤ q2) :
    (min 1 (d2 / d1) * (q2 / q1)) * (min 1 (d1 / d0) * (q1 / q0)) ≤
      min 1 (d2 / d0) * (q2 / q0) := by
  have ha : 0 ≤ d2 / d1 := div_nonneg hd2 hd1.le
  have hb : 0 ≤ d1 / d0 := div_nonneg hd1.le hd0.le
  have hmin : min 1 (d2 / d1) * min 1 (d1 / d0) ≤ min 1 (d2 / d0) := by
    have e : d2 / d0 = (d2 / d1) * (d1 / d0) := by field_simp
    rw [e]
    apply le_min
    · calc min 1 (d2 / d1) * min 1 (d1 / d0) ≤ 1 * 1 :=
            mul_le_mul (min_le_left _ _) (min_le_left _ _) (le_min zero_le_one hb) zero_le_one
        _ = 1 := one_mul 1
    · exact mul_le_mul (min_le_right _ _) (min_le_right _ _) (le_min zero_le_one hb) ha
  have e2 : q2 / q0 = (q2 / q1) * (q1 / q0) := by field_simp
  rw [e2]
  calc (min 1 (d2 / d1) * (q2 / q1)) * (min 1 (d1 / d0) * (q1 / q0)) =
      (min 1 (d2 / d1) * min 1 (d1 / d0)) * ((q2 / q1) * (q1 / q0)) := by ring
    _ ≤ min 1 (d2 / d0) * ((q2 / q1) * (q1 / q0)) :=
        mul_le_mul_of_nonneg_right hmin (by positivity)

theorem alt_sp_esum_le_prod (G : GCDGraph) (V' W' : Finset ℕ) (E' : Finset (ℕ × ℕ))
    (h : E' ⊆ V' ×ˢ W') : esum G.μ E' ≤ wsum G.μ V' * wsum G.μ W' := by
  unfold esum wsum
  rw [sum_mul_sum, ← sum_product']
  exact sum_le_sum_of_subset_of_nonneg h (fun i _ _ => mul_nonneg (G.μ_nonneg _) (G.μ_nonneg _))

theorem alt_sp_esum_nbhd (G : GCDGraph) (S : Finset ℕ) (hS : S ⊆ G.V) :
    esum G.μ (G.E.filter (fun e => e.1 ∈ S)) = ∑ v ∈ S, G.μ v * wsum G.μ (G.nbhdV v) := by
  unfold esum wsum nbhdV
  have h1 : ∀ v ∈ S, G.μ v * ∑ w ∈ G.W.filter (fun w => (v, w) ∈ G.E), G.μ w =
      ∑ w ∈ G.W, if (v, w) ∈ G.E then G.μ v * G.μ w else 0 := by
    intro v _
    rw [mul_sum, sum_filter]
  rw [sum_congr rfl h1, ← sum_product' (f := fun v w => if (v, w) ∈ G.E then G.μ v * G.μ w else 0)]
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext e
  simp only [mem_filter, mem_product]
  constructor
  · rintro ⟨he, hs⟩
    exact ⟨⟨hs, (mem_product.1 (G.E_sub he)).2⟩, he⟩
  · rintro ⟨⟨hs, _⟩, he⟩
    exact ⟨he, hs⟩

theorem lemma131 (G : GCDGraph) (hδ : 0 < G.density) (p : ℕ) (hp : p.Prime) (hpP : p ∉ G.P) :
    (∃ k l : ℕ, 0 < (G.restrictPrime p k l hp hpP).density ∧
        1 / (10 : ℝ) ^ (40 : ℕ) ≤
          min 1 ((G.restrictPrime p k l hp hpP).density / G.density) *
            ((G.restrictPrime p k l hp hpP).quality / G.quality)) ∨
      ∃ k : ℕ, 9 / 10 * wsum G.μ G.V ≤ wsum G.μ (vslice G.V p k) ∧
        9 / 10 * wsum G.μ G.W ≤ wsum G.μ (vslice G.W p k) := by
  obtain ⟨hE, hV, hW⟩ := alt_sp_pos G hδ
  obtain ⟨k, l, hVk, hWl, hB⟩ := alt_sp_lemma121 G hδ p
  have hq : 0 < G.quality := (quality_pos_iff G).2 hδ
  have hq' := quality_restrictPrime G p k l hp hpP hE hVk hWl
  set G' := G.restrictPrime p k l hp hpP with hG'
  set E' := esum G.μ (G.E.filter (fun e => e.1.factorization p = k ∧ e.2.factorization p = l))
    with hE'
  set Vk := wsum G.μ (vslice G.V p k) with hVkdef
  set Wl := wsum G.μ (vslice G.W p l) with hWldef
  set V := wsum G.μ G.V with hVdef
  set W := wsum G.μ G.W with hWdef
  set E := esum G.μ G.E with hEdef
  set F := (p : ℝ) ^ ((k - l) + (l - k)) /
          ((1 - (if k = l ∧ 1 ≤ k then 1 / (p : ℝ) else 0)) ^ 2 *
            (1 - 1 / (p : ℝ) ^ ((31 : ℝ) / 30)) ^ 10) with hFdef
  have hF : (p : ℝ) ^ ((k - l) + (l - k)) ≤ F := by
    apply alt_sp_F_ge p hp
    · split_ifs <;> positivity
    · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      split_ifs
      · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      · norm_num
  have hq'' : G'.quality = G.quality * (E' / E) ^ 10 * (V / Vk) ^ 9 * (W / Wl) ^ 9 * F := hq'
  have hdens : G'.density / G.density = (E' / E) / ((Vk / V) * (Wl / W)) := by
    show (E' / (Vk * Wl)) / (E / (V * W)) = _
    field_simp
  have hqual : G'.quality / G.quality =
      (E' / E) ^ 10 * (1 / (Vk / V)) ^ 9 * (1 / (Wl / W)) ^ 9 * F := by
    rw [hq'', one_div_div, one_div_div, mul_assoc, mul_assoc, mul_assoc,
      mul_div_cancel_left₀ _ hq.ne']
    ring
  have hα0 : 0 < Vk / V := div_pos hVk hV
  have hβ0 : 0 < Wl / W := div_pos hWl hW
  have hα1 : Vk / V ≤ 1 := (div_le_one hV).2 (alt_sp_vslice_le G _ _ _)
  have hβ1 : Wl / W ≤ 1 := (div_le_one hW).2 (alt_sp_vslice_le G _ _ _)
  by_cases hkl : k = l
  ·
    subst hkl
    left
    refine ⟨k, k, ?_, ?_⟩
    · have hx : (Vk / V * (Wl / W)) ^ ((9 : ℝ) / 10) ≤ E' / E := by
        rw [le_div_iff₀ hE]; simpa [alt_sp_B] using hB
      have : 0 < E' := by
        have := mul_pos (Real.rpow_pos_of_pos (mul_pos hα0 hβ0) ((9 : ℝ) / 10)) hE
        have h2 := (le_div_iff₀ hE).1 hx
        linarith
      show 0 < E' / (Vk * Wl)
      positivity
    · rw [hdens, hqual]
      refine le_trans (by norm_num) (alt_sp_diag _ _ _ _ hα0 hβ0 hα1 hβ1 ?_ ?_)
      · rw [le_div_iff₀ hE]; simpa [alt_sp_B] using hB
      · simpa using hF
  ·
    set ak := Vk / V
    set bl := Wl / W
    set bk := wsum G.μ (vslice G.W p k) / W with hbk
    set al := wsum G.μ (vslice G.V p l) / V with hal
    have hbk0 : 0 ≤ bk := div_nonneg (alt_sp_wsum_nonneg G _) hW.le
    have hal0 : 0 ≤ al := div_nonneg (alt_sp_wsum_nonneg G _) hV.le
    have hbk1 : bk ≤ 1 := (div_le_one hW).2 (alt_sp_vslice_le G _ _ _)
    have hal1 : al ≤ 1 := (div_le_one hV).2 (alt_sp_vslice_le G _ _ _)
    have hbsum : bk + bl ≤ 1 := by
      rw [hbk, ← add_div, div_le_one hW]; exact alt_sp_two_slices G _ p k l hkl
    set S := ak * (1 - bk) + bk * (1 - ak) + (al * (1 - bl) + bl * (1 - al)) with hS
    have hSy : ak * bl ≤ S := by
      have t2 : 0 ≤ bk * (1 - ak) := mul_nonneg hbk0 (by linarith)
      have t3 : 0 ≤ al * (1 - bl) := mul_nonneg hal0 (by linarith)
      have t4 : 0 ≤ bl * (1 - al) := mul_nonneg hβ0.le (by linarith)
      have : ak * bl ≤ ak * (1 - bk) := mul_le_mul_of_nonneg_left (by linarith) hα0.le
      linarith
    have hj : 1 ≤ (k - l) + (l - k) := by omega
    have hx : S * (20 / 21 : ℝ) ^ ((k - l) + (l - k)) / 1000 ≤ E' / E := by
      rw [le_div_iff₀ hE]; simpa [alt_sp_B, hkl] using hB
    have hP : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hkey := alt_sp_key ak bl (E' / E) S F p ((k - l) + (l - k)) hα0 hβ0 hSy hx hj hP hF
    have hE'pos : 0 < E' := by
      have h1 : 0 < S * (20 / 21 : ℝ) ^ ((k - l) + (l - k)) / 1000 := by
        have := lt_of_lt_of_le (mul_pos hα0 hβ0) hSy; positivity
      have := lt_of_lt_of_le h1 hx
      exact (div_pos_iff_of_pos_right hE).1 this
    have hdpos : 0 < G'.density := by
      show 0 < E' / (Vk * Wl)
      positivity
    by_cases hbig : 1 / (10 : ℝ) ^ (40 : ℕ) ≤
        min 1 (G'.density / G.density) * (G'.quality / G.quality)
    · left
      exact ⟨k, l, hdpos, hbig⟩
    · right
      push_neg at hbig
      rw [hdens, hqual] at hbig
      have hy0 : 0 < ak * bl := mul_pos hα0 hβ0
      have hQ : S ^ 2 / (ak * bl) ≤ 1 / 10 ^ 7 := by
        have h1 := lt_of_le_of_lt hkey hbig
        have h2 := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2 * 10 ^ 33)).1 h1
        have h3 : S ^ 2 / (ak * bl) * 2 ≤ S ^ 2 / (ak * bl) * p :=
          mul_le_mul_of_nonneg_left hP (by positivity)
        norm_num at h2 ⊢
        linarith
      have hSQ : S ≤ S ^ 2 / (ak * bl) := by
        rw [le_div_iff₀ hy0]
        have : 0 < S := lt_of_lt_of_le hy0 hSy
        calc S * (ak * bl) ≤ S * S := mul_le_mul_of_nonneg_left hSy this.le
          _ = S ^ 2 := (sq S).symm
      have hres := alt_sp_sharp_real ak bk al bl (1 / 10 ^ 7) hα0.le hbk0 hal0 hβ0.le
        hα1 hbk1 hal1 hβ1 hy0 (by linarith) (by linarith) (by norm_num)
      rcases hres with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨k, ?_, ?_⟩
        · have : 9 / 10 ≤ ak := by linarith
          calc 9 / 10 * V ≤ ak * V := mul_le_mul_of_nonneg_right this hV.le
            _ = Vk := div_mul_cancel₀ _ hV.ne'
        · have : 9 / 10 ≤ bk := by linarith
          calc 9 / 10 * W ≤ bk * W := mul_le_mul_of_nonneg_right this hW.le
            _ = wsum G.μ (vslice G.W p k) := div_mul_cancel₀ _ hW.ne'
      · refine ⟨l, ?_, ?_⟩
        · have : 9 / 10 ≤ al := by linarith
          calc 9 / 10 * V ≤ al * V := mul_le_mul_of_nonneg_right this hV.le
            _ = wsum G.μ (vslice G.V p l) := div_mul_cancel₀ _ hV.ne'
        · have : 9 / 10 ≤ bl := by linarith
          calc 9 / 10 * W ≤ bl * W := mul_le_mul_of_nonneg_right this hW.le
            _ = Wl := div_mul_cancel₀ _ hW.ne'

set_option maxRecDepth 100000 in
theorem alt_sp_T0_lt (p : ℕ) (hp : p.Prime) : T0 < (p : ℝ) ^ (7000 : ℕ) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  unfold T0
  calc (10 : ℝ) ^ (2000 : ℕ) < 10 ^ (3 * 700) := pow_lt_pow_right₀ (by norm_num) (by norm_num)
    _ = (10 ^ 3) ^ 700 := pow_mul 10 3 700
    _ ≤ (2 ^ 10) ^ 700 := pow_le_pow_left₀ (by norm_num) (by norm_num) 700
    _ = 2 ^ (10 * 700) := (pow_mul 2 10 700).symm
    _ ≤ (p : ℝ) ^ (10 * 700) := pow_le_pow_left₀ (by norm_num) hp2 _

set_option maxRecDepth 100000 in
theorem lemma132 (G : GCDGraph) (hδ : 0 < G.density) (p : ℕ) (hp : p.Prime) (hpP : p ∉ G.P)
    (hpT : (p : ℝ) ≤ T0) :
    ∃ G' : GCDGraph, G'.IsSubgraph G ∧ 0 < G'.density ∧ G'.P = insert p G.P ∧
      G'.R ⊆ G.R.erase p ∧
      1 / (10 : ℝ) ^ (50 : ℕ) ≤ min 1 (G'.density / G.density) * (G'.quality / G.quality) := by
  obtain ⟨G1, hG1, hP1, hf1, hg1, hδ1, hδδ1, hqq1, hHD⟩ := exists_highDegree_subgraph G hδ
  have hq : 0 < G.quality := (quality_pos_iff G).2 hδ
  have hq1 : 0 < G1.quality := (quality_pos_iff G1).2 hδ1
  have hpP1 : p ∉ G1.P := hP1 ▸ hpP
  have hμ1 : G1.μ = G.μ := hG1.1
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le

  have finish : ∀ k l, 0 < (G1.restrictPrime p k l hp hpP1).density →
      1 / (10 : ℝ) ^ (50 : ℕ) ≤
        min 1 ((G1.restrictPrime p k l hp hpP1).density / G1.density) *
          ((G1.restrictPrime p k l hp hpP1).quality / G1.quality) →
      ∃ G' : GCDGraph, G'.IsSubgraph G ∧ 0 < G'.density ∧ G'.P = insert p G.P ∧
        G'.R ⊆ G.R.erase p ∧
        1 / (10 : ℝ) ^ (50 : ℕ) ≤ min 1 (G'.density / G.density) * (G'.quality / G.quality) := by
    intro k l hd hr
    refine ⟨G1.restrictPrime p k l hp hpP1, (restrictPrime_isSubgraph G1 p k l hp hpP1).trans hG1,
      hd, ?_, ?_, ?_⟩
    · show insert p G1.P = _
      rw [hP1]
    · exact (R_restrictPrime_subset G1 p k l hp hpP1).trans (erase_subset_erase p (R_mono hG1))
    · exact hr.trans (alt_sp_ratio_mono _ _ _ _ _ _ hδ hq hδδ1 hqq1 (alt_sp_density_nonneg _)
        ((quality_nonneg _)))
  rcases lemma131 G1 hδ1 p hp hpP1 with ⟨k, l, hd, hr⟩ | ⟨k, hVk9, hWk9⟩
  · refine finish k l hd (le_trans ?_ hr)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    simp only [one_mul]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨hE1, hV1, hW1⟩ := alt_sp_pos G1 hδ1

  have hsharp : (∃ G' : GCDGraph, G'.IsSubgraph G ∧ 0 < G'.density ∧ G'.P = insert p G.P ∧
        G'.R ⊆ G.R.erase p ∧
        1 / (10 : ℝ) ^ (50 : ℕ) ≤ min 1 (G'.density / G.density) * (G'.quality / G.quality)) ∨
      (1 - K40 / p) * wsum G1.μ G1.W ≤ wsum G1.μ (vslice G1.W p k) := by
    by_cases hbig : (10 : ℝ) ^ (41 : ℕ) < p
    · have hK : K40 < p := by
        have : K40 < (10 : ℝ) ^ (41 : ℕ) := by
          simp only [K40]; exact pow_lt_pow_right₀ (by norm_num) (by norm_num)
        linarith
      rcases lemma122 G1 hδ1 p hp hpP1 hK with ⟨k', l', hd, hr⟩ | ⟨k', hV', hW'⟩
      · left
        refine finish k' l' hd (le_trans ?_ hr)
        have : (1 : ℝ) ≤ 2 ^ (if k' ≠ l' then 1 else 0) := one_le_pow₀ (by norm_num)
        have h2 : 1 / (10 : ℝ) ^ (50 : ℕ) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
        linarith
      · right
        have h9 : 9 / 10 ≤ 1 - K40 / p := by
          have : K40 / p ≤ 1 / 10 := by
            rw [div_le_iff₀ (by positivity)]
            simp only [K40] at hbig ⊢
            have : (10 : ℝ) ^ (41 : ℕ) = 10 * 10 ^ (40 : ℕ) := by ring
            linarith
          linarith
        have hkk : k' = k := by
          by_contra hne
          have h2 := alt_sp_two_slices G1 G1.V p k k' (Ne.symm hne)
          have h3 : 9 / 10 * wsum G1.μ G1.V ≤ wsum G1.μ (vslice G1.V p k') :=
            le_trans (mul_le_mul_of_nonneg_right h9 hV1.le) hV'
          linarith
        subst hkk
        exact hW'
    · right
      push_neg at hbig
      have h9 : 1 - K40 / p ≤ 9 / 10 := by
        have : 1 / 10 ≤ K40 / p := by
          rw [le_div_iff₀ (by positivity)]
          simp only [K40] at hbig ⊢
          have : (10 : ℝ) ^ (41 : ℕ) = 10 * 10 ^ (40 : ℕ) := by ring
          linarith
        linarith
      exact le_trans (mul_le_mul_of_nonneg_right h9 hW1.le) hWk9
  rcases hsharp with hdone | hWk
  · exact hdone

  rcases lemma113 G1 hδ1 p hp hpP1 7000 k (by norm_num) (alt_sp_T0_lt p hp) hWk with
    ⟨l, _, h2q, h2dq⟩ | hsmall
  · apply finish k l
    · by_contra hd
      have hd0 : (G1.restrictPrime p k l hp hpP1).density = 0 :=
        le_antisymm (not_lt.1 hd) (alt_sp_density_nonneg _)
      rw [hd0, zero_mul] at h2dq
      have : 0 < 2 * G1.density * G1.quality := by positivity
      linarith
    · refine le_trans ?_ (alt_sp_ratio_ge _ _ _ _ 2 ?_ ?_)
      · rw [div_le_iff₀ (by positivity)]
        have : (1 : ℝ) ≤ 10 ^ (50 : ℕ) := one_le_pow₀ (by norm_num)
        linarith
      · rw [le_div_iff₀ hq1]; linarith
      · rw [div_mul_div_comm, le_div_iff₀ (by positivity)]; linarith

  set r : ℕ := 7000 with hr
  set V2 := vslice G1.V p k with hV2
  set W2 := G1.W.filter (fun w => (k - w.factorization p) + (w.factorization p - k) ≤ r) with hW2
  set E2 := G1.E.filter (fun e => e.1.factorization p = k ∧
    (k - e.2.factorization p) + (e.2.factorization p - k) ≤ r) with hE2
  have hE2sub : E2 ⊆ V2 ×ˢ W2 := by
    intro e he
    obtain ⟨he, h1, h2⟩ := mem_filter.1 he
    obtain ⟨hv, hw⟩ := mem_product.1 (G1.E_sub he)
    exact mem_product.2 ⟨mem_filter.2 ⟨hv, h1⟩, mem_filter.2 ⟨hw, h2⟩⟩
  set G2 := G1.induce V2 W2 E2 (filter_subset _ _) (filter_subset _ _) (filter_subset _ _) hE2sub
    with hG2

  set E1 := esum G1.μ G1.E with hE1def
  set V1 := wsum G1.μ G1.V with hV1def
  set W1 := wsum G1.μ G1.W with hW1def
  have hδ1eq : G1.density = E1 / (V1 * W1) := rfl
  have hEk : 81 / 100 * E1 ≤ esum G1.μ (G1.E.filter (fun e => e.1.factorization p = k)) := by
    have hset : G1.E.filter (fun e => e.1.factorization p = k) =
        G1.E.filter (fun e => e.1 ∈ V2) := by
      apply filter_congr
      intro e he
      have hv := (mem_product.1 (G1.E_sub he)).1
      simp only [hV2, vslice, mem_filter]
      exact ⟨fun h => ⟨hv, h⟩, fun h => h.2⟩
    rw [hset, alt_sp_esum_nbhd G1 V2 (filter_subset _ _)]
    have hpt : ∀ v ∈ V2, G1.μ v * (9 * G1.density / 10 * W1) ≤ G1.μ v * wsum G1.μ (G1.nbhdV v) :=
      fun v hv => mul_le_mul_of_nonneg_left (hHD.1 v (mem_filter.1 hv).1) (G1.μ_nonneg v)
    refine le_trans ?_ (sum_le_sum hpt)
    rw [← sum_mul]
    have hsum : ∑ v ∈ V2, G1.μ v = wsum G1.μ V2 := rfl
    rw [hsum, hδ1eq]
    have hE1eq : E1 = E1 / (V1 * W1) * V1 * W1 := by field_simp
    have hVW : 0 ≤ E1 / (V1 * W1) * W1 := by positivity
    calc 81 / 100 * E1 = 9 / 10 * (9 * (E1 / (V1 * W1)) / 10 * W1) * V1 := by
          conv_lhs => rw [hE1eq]
          ring
      _ ≤ 9 / 10 * (9 * (E1 / (V1 * W1)) / 10 * W1) * (10 / 9 * wsum G1.μ V2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
      _ = wsum G1.μ V2 * (9 * (E1 / (V1 * W1)) / 10 * W1) := by ring
  have hbad : esum G1.μ (G1.E.filter (fun e => e.1.factorization p = k ∧
      r + 1 ≤ (k - e.2.factorization p) + (e.2.factorization p - k))) ≤ E1 / 4 := by
    refine le_trans hsmall ?_
    apply div_le_div_of_nonneg_left (alt_sp_esum_nonneg G1 _) (by norm_num)
    have : (1 : ℝ) ≤ (p : ℝ) ^ ((31 : ℝ) / 30) := Real.one_le_rpow (by linarith) (by norm_num)
    linarith
  have hsplit : esum G1.μ (G1.E.filter (fun e => e.1.factorization p = k)) =
      esum G1.μ E2 + esum G1.μ (G1.E.filter (fun e => e.1.factorization p = k ∧
        r + 1 ≤ (k - e.2.factorization p) + (e.2.factorization p - k))) := by
    unfold esum
    rw [← sum_filter_add_sum_filter_not (G1.E.filter (fun e => e.1.factorization p = k))
      (fun e => (k - e.2.factorization p) + (e.2.factorization p - k) ≤ r)]
    congr 1
    · rw [filter_filter]
    · rw [filter_filter]
      apply sum_congr _ (fun _ _ => rfl)
      apply filter_congr
      intro e _
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
  have hE2 : E1 / 2 ≤ esum G1.μ E2 := by linarith
  have hE2pos : 0 < esum G1.μ E2 := by linarith
  have hVW2 := alt_sp_esum_le_prod G1 V2 W2 E2 hE2sub
  have hV2pos : 0 < wsum G1.μ V2 := by
    have : 0 < 9 / 10 * V1 := by positivity
    linarith
  have hW2pos : 0 < wsum G1.μ W2 := by
    by_contra h
    have h0 := le_antisymm (not_lt.1 h) (alt_sp_wsum_nonneg G1 W2)
    rw [h0, mul_zero] at hVW2
    linarith
  have hV2le : wsum G1.μ V2 ≤ V1 := alt_sp_vslice_le G1 _ _ _
  have hW2le : wsum G1.μ W2 ≤ W1 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => G1.μ_nonneg i)
  have hδ2eq : G2.density = esum G1.μ E2 / (wsum G1.μ V2 * wsum G1.μ W2) := rfl
  have hδ2pos : 0 < G2.density := by rw [hδ2eq]; positivity
  have hδ2 : G1.density / 2 ≤ G2.density := by
    rw [hδ2eq, hδ1eq, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : wsum G1.μ V2 * wsum G1.μ W2 ≤ V1 * W1 :=
      mul_le_mul hV2le hW2le (alt_sp_wsum_nonneg G1 _) hV1.le
    calc E1 * (wsum G1.μ V2 * wsum G1.μ W2) ≤ (2 * esum G1.μ E2) * (V1 * W1) :=
          mul_le_mul (by linarith) h1 (by positivity) (by positivity)
      _ = esum G1.μ E2 * (V1 * W1 * 2) := by ring

  set Pi1 := ∏ q ∈ G1.P, G1.qualityFactor q with hPi1
  have hq1eq : G1.quality = E1 ^ 10 / (V1 ^ 9 * W1 ^ 9) * Pi1 := quality_eq G1
  have hPi1pos : 0 < Pi1 := by
    have h := hq1
    rw [hq1eq] at h
    exact pos_of_mul_pos_right h (by positivity)
  have hq2eq : G2.quality =
      esum G1.μ E2 ^ 10 / (wsum G1.μ V2 ^ 9 * wsum G1.μ W2 ^ 9) * Pi1 := quality_eq G2
  have hq2 : G1.quality / 2 ^ 10 ≤ G2.quality := by
    rw [hq1eq, hq2eq]
    have h1 : (E1 / 2) ^ 10 ≤ esum G1.μ E2 ^ 10 := pow_le_pow_left₀ (by positivity) hE2 10
    have h2 : wsum G1.μ V2 ^ 9 * wsum G1.μ W2 ^ 9 ≤ V1 ^ 9 * W1 ^ 9 :=
      mul_le_mul (pow_le_pow_left₀ hV2pos.le hV2le 9) (pow_le_pow_left₀ hW2pos.le hW2le 9)
        (by positivity) (by positivity)
    have h3 : E1 ^ 10 / (V1 ^ 9 * W1 ^ 9) * Pi1 / 2 ^ 10 = (E1 / 2) ^ 10 / (V1 ^ 9 * W1 ^ 9) * Pi1 := by
      ring
    rw [h3]
    apply mul_le_mul_of_nonneg_right _ hPi1pos.le
    exact div_le_div₀ (by positivity) h1 (by positivity) h2

  obtain ⟨i, hi, j, hj, G3, hG3, hV3, hW3, hE3, hP3, hf3, hg3, hδ3, hδ3b, hq3b⟩ :=
    exists_block_subgraph G2 hδ2pos {0} (Icc (k - r) (k + r)) (fun _ => 0)
      (fun w => w.factorization p) (fun _ _ => mem_singleton_self 0)
      (by
        intro w hw
        have := (mem_filter.1 hw).2
        rw [mem_Icc]; omega)
  have hi0 : i = 0 := mem_singleton.1 hi
  subst hi0
  have hjk : (k - j) + (j - k) ≤ r := by rw [mem_Icc] at hj; omega
  have hcardJ : ((Icc (k - r) (k + r)).card : ℝ) ≤ 14001 := by
    rw [Nat.card_Icc]
    have : k + r + 1 - (k - r) ≤ 14001 := by omega
    exact_mod_cast this
  have hcard1 : (({0} : Finset ℕ).card : ℝ) = 1 := by simp
  rw [hcard1, one_mul] at hδ3b hq3b
  set J := ((Icc (k - r) (k + r)).card : ℝ) with hJ
  have hJpos : 0 < J := by
    rw [hJ]; exact_mod_cast card_pos.2 ⟨k, by rw [mem_Icc]; omega⟩
  clear_value J

  set G' := G1.restrictPrime p k j hp hpP1 with hG'
  have hμ3 : G3.μ = G1.μ := hG3.1
  have hV3' : G3.V = vslice G1.V p k := by
    rw [hV3]; ext v
    rw [mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
  have hW3' : G3.W = vslice G1.W p j := by
    rw [hW3]; ext w
    constructor
    · intro hw
      obtain ⟨hw2, h3⟩ := mem_filter.1 hw
      obtain ⟨hw1, -⟩ := mem_filter.1 (show w ∈ W2 from hw2)
      exact mem_filter.2 ⟨hw1, h3⟩
    · intro hw
      obtain ⟨hw1, h3⟩ := mem_filter.1 hw
      refine mem_filter.2 ⟨show w ∈ W2 from mem_filter.2 ⟨hw1, ?_⟩, h3⟩
      rw [h3]; exact hjk
  have hE3' : G3.E = G1.E.filter (fun e => e.1.factorization p = k ∧ e.2.factorization p = j) := by
    rw [hE3]; ext e
    constructor
    · intro he
      obtain ⟨he2, -, h4⟩ := mem_filter.1 he
      obtain ⟨he1, h1, -⟩ := mem_filter.1 (show e ∈ E2 from he2)
      exact mem_filter.2 ⟨he1, h1, h4⟩
    · intro he
      obtain ⟨he1, h1, h4⟩ := mem_filter.1 he
      refine mem_filter.2 ⟨show e ∈ E2 from mem_filter.2 ⟨he1, h1, ?_⟩, rfl, h4⟩
      rw [h4]; exact hjk
  have hδ'eq : G'.density = G3.density := by
    show esum G1.μ (G1.E.filter (fun e => e.1.factorization p = k ∧ e.2.factorization p = j)) /
      (wsum G1.μ (vslice G1.V p k) * wsum G1.μ (vslice G1.W p j)) = _
    unfold density
    rw [hμ3, hV3', hW3', hE3']
  obtain ⟨hE3pos, hV3pos, hW3pos⟩ := alt_sp_pos G3 hδ3
  rw [hμ3, hV3'] at hV3pos
  rw [hμ3, hW3'] at hW3pos
  rw [hμ3, hE3'] at hE3pos
  have hqG' := quality_restrictPrime G1 p k j hp hpP1 hE1 hV3pos hW3pos
  have hq3eq := quality_eq G3
  have hPi3 : ∏ q ∈ G3.P, G3.qualityFactor q = Pi1 := by
    rw [hP3]
    apply prod_congr rfl
    intro q _
    unfold qualityFactor fgDist
    rw [hf3, hg3]
    rfl
  rw [hPi3, hμ3, hV3', hW3', hE3'] at hq3eq
  set F := (p : ℝ) ^ ((k - j) + (j - k)) /
          ((1 - (if k = j ∧ 1 ≤ k then 1 / (p : ℝ) else 0)) ^ 2 *
            (1 - 1 / (p : ℝ) ^ ((31 : ℝ) / 30)) ^ 10) with hFdef
  have hF : 1 ≤ F := by
    have := alt_sp_F_ge p hp ((k - j) + (j - k))
      (if k = j ∧ 1 ≤ k then 1 / (p : ℝ) else 0) (by split_ifs <;> positivity)
      (by
        split_ifs
        · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        · norm_num)
    exact le_trans (one_le_pow₀ (by linarith)) this
  have hq'eq : G'.quality = G3.quality * F := by
    rw [hqG', hq3eq, hq1eq]
    show E1 ^ 10 / (V1 ^ 9 * W1 ^ 9) * Pi1 *
        (esum G1.μ (G1.E.filter (fun e => e.1.factorization p = k ∧ e.2.factorization p = j)) /
          E1) ^ 10 * (V1 / wsum G1.μ (vslice G1.V p k)) ^ 9 *
        (W1 / wsum G1.μ (vslice G1.W p j)) ^ 9 * F = _
    field_simp
  have hq3pos : 0 < G3.quality := (quality_pos_iff G3).2 hδ3
  have hq' : G3.quality ≤ G'.quality := by
    rw [hq'eq]; exact le_mul_of_one_le_right hq3pos.le hF
  have hδ'pos : 0 < G'.density := by rw [hδ'eq]; exact hδ3
  apply finish k j hδ'pos

  have hq'1 : G1.quality / (2 ^ 10 * J ^ 10) ≤ G'.quality := by
    calc G1.quality / (2 ^ 10 * J ^ 10) = G1.quality / 2 ^ 10 / J ^ 10 := by rw [div_div]
      _ ≤ G2.quality / J ^ 10 := div_le_div_of_nonneg_right hq2 (by positivity)
      _ ≤ G3.quality := hq3b
      _ ≤ G'.quality := hq'
  have hδ'1 : G1.density / (2 * J) ≤ G'.density := by
    rw [hδ'eq]
    calc G1.density / (2 * J) = G1.density / 2 / J := by rw [div_div]
      _ ≤ G2.density / J := div_le_div_of_nonneg_right hδ2 hJpos.le
      _ ≤ G3.density := hδ3b
  have hJ10 : 2 ^ 10 * J ^ 10 ≤ (10 : ℝ) ^ (50 : ℕ) := by
    have : J ^ 10 ≤ 14001 ^ 10 := pow_le_pow_left₀ hJpos.le hcardJ 10
    calc 2 ^ 10 * J ^ 10 ≤ 2 ^ 10 * 14001 ^ 10 := by gcongr
      _ ≤ (10 : ℝ) ^ (50 : ℕ) := by norm_num
  have hJ11 : 2 * J * (2 ^ 10 * J ^ 10) ≤ (10 : ℝ) ^ (50 : ℕ) := by
    have : J ^ 11 ≤ 14001 ^ 11 := pow_le_pow_left₀ hJpos.le hcardJ 11
    calc 2 * J * (2 ^ 10 * J ^ 10) = 2 ^ 11 * J ^ 11 := by ring
      _ ≤ 2 ^ 11 * 14001 ^ 11 := by gcongr
      _ ≤ (10 : ℝ) ^ (50 : ℕ) := by norm_num
  apply alt_sp_ratio_ge
  · rw [le_div_iff₀ hq1]
    calc 1 / (10 : ℝ) ^ (50 : ℕ) * G1.quality ≤ G1.quality / (2 ^ 10 * J ^ 10) := by
          rw [one_div_mul_eq_div]
          exact div_le_div_of_nonneg_left hq1.le (by positivity) hJ10
      _ ≤ G'.quality := hq'1
  · rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
    calc 1 / (10 : ℝ) ^ (50 : ℕ) * (G1.density * G1.quality) ≤
        G1.density * G1.quality / (2 * J * (2 ^ 10 * J ^ 10)) := by
          rw [one_div_mul_eq_div]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hJ11
      _ = G1.density / (2 * J) * (G1.quality / (2 ^ 10 * J ^ 10)) := by
          rw [div_mul_div_comm]
      _ ≤ G'.density * G'.quality :=
          mul_le_mul hδ'1 hq'1 (by positivity) (le_of_lt hδ'pos)

set_option maxRecDepth 100000 in
theorem alt_sp_iter (G : GCDGraph) (n : ℕ) :
    ∀ H : GCDGraph, H.IsSubgraph G → 0 < H.density → (∀ p ∈ H.P, (p : ℝ) ≤ T0) →
      (H.R.filter (fun p : ℕ => (p : ℝ) ≤ T0)).card ≤ n →
      ∃ G' : GCDGraph, G'.IsSubgraph H ∧ 0 < G'.density ∧ (∀ p ∈ G'.P, (p : ℝ) ≤ T0) ∧
        (∀ p ∈ G'.R, T0 < (p : ℝ)) ∧
        (1 / (10 : ℝ) ^ (50 : ℕ)) ^ n ≤
          min 1 (G'.density / H.density) * (G'.quality / H.quality) := by
  induction n with
  | zero =>
    intro H _ hδ hP hc
    have hq : 0 < H.quality := (quality_pos_iff H).2 hδ
    refine ⟨H, IsSubgraph.refl H, hδ, hP, ?_, ?_⟩
    · intro p hp
      by_contra h
      push_neg at h
      have : p ∈ H.R.filter (fun p : ℕ => (p : ℝ) ≤ T0) := mem_filter.2 ⟨hp, h⟩
      rw [card_eq_zero.1 (Nat.le_zero.1 hc)] at this
      exact absurd this (notMem_empty p)
    · rw [div_self hδ.ne', div_self hq.ne']; simp
  | succ n ih =>
    intro H hHG hδ hP hc
    have hq : 0 < H.quality := (quality_pos_iff H).2 hδ
    by_cases hex : ∃ p ∈ H.R, (p : ℝ) ≤ T0
    · obtain ⟨p, hpR, hpT⟩ := hex
      obtain ⟨H', hH', hδ', hP', hR', hrat⟩ :=
        lemma132 H hδ p (H.prime_of_mem_R hpR) (H.not_mem_P_of_mem_R hpR) hpT
      have hc' : (H'.R.filter (fun p : ℕ => (p : ℝ) ≤ T0)).card ≤ n := by
        have hsub : H'.R.filter (fun p : ℕ => (p : ℝ) ≤ T0) ⊆
            (H.R.filter (fun p : ℕ => (p : ℝ) ≤ T0)).erase p := by
          intro q hq
          obtain ⟨hq1, hq2⟩ := mem_filter.1 hq
          have := hR' hq1
          rw [mem_erase] at this ⊢
          exact ⟨this.1, mem_filter.2 ⟨this.2, hq2⟩⟩
        have := card_le_card hsub
        rw [card_erase_of_mem (mem_filter.2 ⟨hpR, hpT⟩)] at this
        omega
      have hP'' : ∀ q ∈ H'.P, (q : ℝ) ≤ T0 := by
        intro q hq
        rw [hP'] at hq
        rcases mem_insert.1 hq with rfl | hq
        · exact hpT
        · exact hP q hq
      obtain ⟨G', hG', hδG', hPG', hRG', hratG'⟩ := ih H' (hH'.trans hHG) hδ' hP'' hc'
      have hq' : 0 < H'.quality := (quality_pos_iff H').2 hδ'
      refine ⟨G', hG'.trans hH', hδG', hPG', hRG', ?_⟩
      refine le_trans ?_ (alt_sp_ratio_chain _ _ _ _ _ _ hδ hδ' (alt_sp_density_nonneg _) hq hq'
        (quality_nonneg _))
      rw [pow_succ]
      exact mul_le_mul hratG' hrat (by positivity)
        (le_trans (by positivity) hratG')
    · push_neg at hex
      refine ⟨H, IsSubgraph.refl H, hδ, hP, hex, ?_⟩
      rw [div_self hδ.ne', div_self hq.ne']
      simp only [min_self, mul_one]
      apply pow_le_one₀ (by positivity)
      rw [div_le_one (by positivity)]
      exact one_le_pow₀ (by norm_num)

set_option maxRecDepth 100000 in
theorem prop83 (G : GCDGraph) (hP : G.P = ∅) (hδ : 0 < G.density) :
    ∃ G' : GCDGraph, G'.IsSubgraph G ∧ 0 < G'.density ∧ (∀ p ∈ G'.P, (p : ℝ) ≤ T0) ∧
      (∀ p ∈ G'.R, T0 < (p : ℝ)) ∧
      1 / (10 : ℝ) ^ ((10 : ℕ) ^ 3000) ≤
        min 1 (G'.density / G.density) * (G'.quality / G.quality) := by
  set N := (G.R.filter (fun p : ℕ => (p : ℝ) ≤ T0)).card with hN
  obtain ⟨G', hG', hδ', hP', hR', hrat⟩ :=
    alt_sp_iter G N G (IsSubgraph.refl G) hδ (by rw [hP]; simp) le_rfl
  refine ⟨G', hG', hδ', hP', hR', le_trans ?_ hrat⟩

  have hNle : N ≤ 10 ^ 2000 + 1 := by
    have hsub : G.R.filter (fun p : ℕ => (p : ℝ) ≤ T0) ⊆ range (10 ^ 2000 + 1) := by
      intro q hq
      have h := (mem_filter.1 hq).2
      rw [mem_range, Nat.lt_succ_iff]
      have : (q : ℝ) ≤ ((10 ^ 2000 : ℕ) : ℝ) := by
        rw [Nat.cast_pow]; exact h
      exact_mod_cast this
    have := card_le_card hsub
    rwa [card_range] at this
  have hexp : 50 * N ≤ 10 ^ 3000 := by
    have h1 : (10 : ℕ) ^ 3000 = 10 ^ 1000 * 10 ^ 2000 := by rw [← pow_add]
    have h2 : 100 ≤ (10 : ℕ) ^ 1000 := by
      calc 100 = (10 : ℕ) ^ 2 := by norm_num
        _ ≤ 10 ^ 1000 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    have h3 : 1 ≤ (10 : ℕ) ^ 2000 := Nat.one_le_pow _ _ (by norm_num)
    rw [h1]
    have hN' := hNle
    generalize (10 : ℕ) ^ 1000 = Y at h2 ⊢
    generalize (10 : ℕ) ^ 2000 = X at h3 hN' ⊢
    calc 50 * N ≤ 50 * (X + 1) := Nat.mul_le_mul_left 50 hN'
      _ ≤ 100 * X := by omega
      _ ≤ Y * X := Nat.mul_le_mul_right X h2
  rw [one_div_pow, ← pow_mul]
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
  exact pow_le_pow_right₀ (by norm_num) hexp

end GCDGraph

end DuffinSchaeffer

end

-- ErdosLean.DuffinSchaeffer.Parts.SharpPrimes
section

open Finset

namespace DuffinSchaeffer

namespace GCDGraph

theorem alt_sh_wsum_nonneg (G : GCDGraph) (S : Finset ℕ) : 0 ≤ wsum G.μ S :=
  sum_nonneg fun i _ => G.μ_nonneg i

theorem alt_sh_esum_nonneg (G : GCDGraph) (S : Finset (ℕ × ℕ)) : 0 ≤ esum G.μ S :=
  sum_nonneg fun i _ => mul_nonneg (G.μ_nonneg _) (G.μ_nonneg _)

theorem alt_sh_pos (G : GCDGraph) (hδ : 0 < G.density) :
    0 < esum G.μ G.E ∧ 0 < wsum G.μ G.V ∧ 0 < wsum G.μ G.W := by
  have hV0 : 0 ≤ wsum G.μ G.V := sum_nonneg fun i _ => G.μ_nonneg i
  have hW0 : 0 ≤ wsum G.μ G.W := sum_nonneg fun i _ => G.μ_nonneg i
  unfold density at hδ
  have hVW : wsum G.μ G.V * wsum G.μ G.W ≠ 0 := by
    intro h; rw [h, div_zero] at hδ; exact lt_irrefl _ hδ
  have hVW' : 0 < wsum G.μ G.V * wsum G.μ G.W :=
    lt_of_le_of_ne (mul_nonneg hV0 hW0) (Ne.symm hVW)
  refine ⟨(div_pos_iff_of_pos_right hVW').1 hδ,
    lt_of_le_of_ne hV0 (fun h => hVW (by rw [← h, zero_mul])),
    lt_of_le_of_ne hW0 (fun h => hVW (by rw [← h, mul_zero]))⟩

theorem alt_sh_esum_le_prod (G : GCDGraph) (V' W' : Finset ℕ) (E' : Finset (ℕ × ℕ))
    (h : E' ⊆ V' ×ˢ W') : esum G.μ E' ≤ wsum G.μ V' * wsum G.μ W' := by
  unfold esum wsum
  rw [sum_mul_sum, ← sum_product']
  exact sum_le_sum_of_subset_of_nonneg h (fun i _ _ => mul_nonneg (G.μ_nonneg _) (G.μ_nonneg _))

theorem alt_sh_esum_union_le (G : GCDGraph) (s t : Finset (ℕ × ℕ)) :
    esum G.μ (s ∪ t) ≤ esum G.μ s + esum G.μ t := by
  unfold esum
  rw [← sum_union_inter]
  have : 0 ≤ ∑ e ∈ s ∩ t, G.μ e.1 * G.μ e.2 :=
    sum_nonneg fun i _ => mul_nonneg (G.μ_nonneg _) (G.μ_nonneg _)
  linarith

theorem alt_sh_disj_le (G : GCDGraph) (S : Finset ℕ) (P Q : ℕ → Prop) [DecidablePred P]
    [DecidablePred Q] (h : ∀ v, P v → ¬ Q v) :
    wsum G.μ (S.filter P) + wsum G.μ (S.filter Q) ≤ wsum G.μ S := by
  unfold wsum
  rw [← sum_union (disjoint_filter.2 (fun v _ h1 h2 => h v h1 h2))]
  exact sum_le_sum_of_subset_of_nonneg (union_subset (filter_subset _ _) (filter_subset _ _))
    (fun i _ _ => G.μ_nonneg i)

def alt_sh_plus (G : GCDGraph) (p k : ℕ) (hp : p.Prime) (hpP : p ∉ G.P) : GCDGraph where
  μ := G.μ
  V := G.V.filter (fun v => v.factorization p = k ∨ v.factorization p = k + 1)
  W := G.W.filter (fun w => w.factorization p = k ∨ w.factorization p = k + 1)
  E := G.E.filter (fun e => (e.1.factorization p = k ∧ e.2.factorization p = k) ∨
    (e.1.factorization p = k ∧ e.2.factorization p = k + 1) ∨
    (e.1.factorization p = k + 1 ∧ e.2.factorization p = k))
  P := insert p G.P
  f := Function.update G.f p k
  g := Function.update G.g p k
  μ_nonneg := G.μ_nonneg
  V_pos := fun v hv => G.V_pos v (Finset.mem_filter.1 hv).1
  W_pos := fun w hw => G.W_pos w (Finset.mem_filter.1 hw).1
  E_sub := by
    intro e he
    obtain ⟨he, h⟩ := Finset.mem_filter.1 he
    obtain ⟨hv, hw⟩ := Finset.mem_product.1 (G.E_sub he)
    refine Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hv, ?_⟩, Finset.mem_filter.2 ⟨hw, ?_⟩⟩
    · omega
    · omega
  P_prime := by
    intro q hq
    rcases Finset.mem_insert.1 hq with hqp | hq
    · rw [hqp]; exact hp
    · exact G.P_prime q hq
  dvd_V := by
    intro q hq v hv
    obtain ⟨hv, hvk⟩ := Finset.mem_filter.1 hv
    rcases Finset.mem_insert.1 hq with hqp | hq'
    · rw [hqp, Function.update_self]
      exact (pow_dvd_pow p (by omega : k ≤ v.factorization p)).trans (Nat.ordProj_dvd v p)
    · have hne : q ≠ p := fun h => hpP (h ▸ hq')
      rw [Function.update_of_ne hne]
      exact G.dvd_V q hq' v hv
  dvd_W := by
    intro q hq w hw
    obtain ⟨hw, hwk⟩ := Finset.mem_filter.1 hw
    rcases Finset.mem_insert.1 hq with hqp | hq'
    · rw [hqp, Function.update_self]
      exact (pow_dvd_pow p (by omega : k ≤ w.factorization p)).trans (Nat.ordProj_dvd w p)
    · have hne : q ≠ p := fun h => hpP (h ▸ hq')
      rw [Function.update_of_ne hne]
      exact G.dvd_W q hq' w hw
  gcd_E := by
    intro q hq e he0
    obtain ⟨he, h⟩ := Finset.mem_filter.1 he0
    rcases Finset.mem_insert.1 hq with hqp | hq'
    · obtain ⟨hv, hw⟩ := Finset.mem_product.1 (G.E_sub he)
      have hv0 : e.1 ≠ 0 := (G.V_pos _ hv).ne'
      have hw0 : e.2 ≠ 0 := (G.W_pos _ hw).ne'
      rw [hqp, Function.update_self, Function.update_self, Nat.factorization_gcd hv0 hw0,
        Finsupp.inf_apply]
      show min (e.1.factorization p) (e.2.factorization p) = min k k
      omega
    · have hne : q ≠ p := fun h => hpP (h ▸ hq')
      rw [Function.update_of_ne hne, Function.update_of_ne hne]
      exact G.gcd_E q hq' e he
  exact_V := by
    intro q hq hfg v hv
    obtain ⟨hv, _⟩ := Finset.mem_filter.1 hv
    rcases Finset.mem_insert.1 hq with hqp | hq'
    · rw [hqp, Function.update_self, Function.update_self] at hfg
      exact absurd rfl hfg
    · have hne : q ≠ p := fun h => hpP (h ▸ hq')
      rw [Function.update_of_ne hne, Function.update_of_ne hne] at hfg
      rw [Function.update_of_ne hne]
      exact G.exact_V q hq' hfg v hv
  exact_W := by
    intro q hq hfg w hw
    obtain ⟨hw, _⟩ := Finset.mem_filter.1 hw
    rcases Finset.mem_insert.1 hq with hqp | hq'
    · rw [hqp, Function.update_self, Function.update_self] at hfg
      exact absurd rfl hfg
    · have hne : q ≠ p := fun h => hpP (h ▸ hq')
      rw [Function.update_of_ne hne, Function.update_of_ne hne] at hfg
      rw [Function.update_of_ne hne]
      exact G.exact_W q hq' hfg w hw

theorem alt_sh_plus_isSubgraph (G : GCDGraph) (p k : ℕ) (hp : p.Prime) (hpP : p ∉ G.P) :
    (alt_sh_plus G p k hp hpP).IsSubgraph G := by
  refine ⟨rfl, filter_subset _ _, filter_subset _ _, filter_subset _ _, subset_insert _ _, ?_⟩
  intro q hq
  have hne : q ≠ p := fun h => hpP (h ▸ hq)
  exact ⟨Function.update_of_ne hne _ _, Function.update_of_ne hne _ _⟩

theorem alt_sh_plus_R (G : GCDGraph) (p k : ℕ) (hp : p.Prime) (hpP : p ∉ G.P) :
    (alt_sh_plus G p k hp hpP).R ⊆ G.R.erase p := by
  intro q hq
  obtain ⟨h1, h2⟩ := mem_sdiff.1 hq
  obtain ⟨e, he, hqe⟩ := mem_biUnion.1 h1
  have hq1 : q ∉ G.P := fun h => h2 (mem_insert_of_mem h)
  have hqp : q ≠ p := fun h => h2 (by rw [h]; exact mem_insert_self p G.P)
  exact mem_erase.2 ⟨hqp, mem_sdiff.2 ⟨mem_biUnion.2 ⟨e, (mem_filter.1 he).1, hqe⟩, hq1⟩⟩

theorem alt_sh_plus_quality (G : GCDGraph) (p k : ℕ) (hp : p.Prime) (hpP : p ∉ G.P)
    (hE : 0 < esum G.μ G.E) (hV : 0 < wsum G.μ G.V) (hW : 0 < wsum G.μ G.W)
    (hV' : 0 < wsum G.μ (alt_sh_plus G p k hp hpP).V)
    (hW' : 0 < wsum G.μ (alt_sh_plus G p k hp hpP).W) :
    (alt_sh_plus G p k hp hpP).quality = G.quality *
      (esum G.μ (alt_sh_plus G p k hp hpP).E / esum G.μ G.E) ^ 10 *
      (wsum G.μ G.V / wsum G.μ (alt_sh_plus G p k hp hpP).V) ^ 9 *
      (wsum G.μ G.W / wsum G.μ (alt_sh_plus G p k hp hpP).W) ^ 9 *
      (1 / ((1 - (if 1 ≤ k then 1 / (p : ℝ) else 0)) ^ 2 *
        (1 - 1 / (p : ℝ) ^ ((31 : ℝ) / 30)) ^ 10)) := by
  set G' := alt_sh_plus G p k hp hpP with hG'
  have hq' : G'.quality = esum G.μ G'.E ^ 10 / (wsum G.μ G'.V ^ 9 * wsum G.μ G'.W ^ 9) *
      ∏ q ∈ G'.P, G'.qualityFactor q := quality_eq G'
  have hq := quality_eq G
  have hprod : ∏ q ∈ G'.P, G'.qualityFactor q =
      (1 / ((1 - (if 1 ≤ k then 1 / (p : ℝ) else 0)) ^ 2 *
        (1 - 1 / (p : ℝ) ^ ((31 : ℝ) / 30)) ^ 10)) * ∏ q ∈ G.P, G.qualityFactor q := by
    show ∏ q ∈ insert p G.P, G'.qualityFactor q = _
    rw [prod_insert hpP]
    congr 1
    · show (p : ℝ) ^ ((Function.update G.f p k p - Function.update G.g p k p) +
          (Function.update G.g p k p - Function.update G.f p k p)) /
        ((1 - (if Function.update G.f p k p = Function.update G.g p k p ∧
          1 ≤ Function.update G.f p k p then 1 / (p : ℝ) else 0)) ^ 2 *
          (1 - 1 / (p : ℝ) ^ ((31 : ℝ) / 30)) ^ 10) = _
      simp only [Function.update_self, Nat.sub_self, add_zero, pow_zero, true_and]
    · apply prod_congr rfl
      intro q hq
      have hne : q ≠ p := fun h => hpP (h ▸ hq)
      show (q : ℝ) ^ ((Function.update G.f p k q - Function.update G.g p k q) +
          (Function.update G.g p k q - Function.update G.f p k q)) /
        ((1 - (if Function.update G.f p k q = Function.update G.g p k q ∧
          1 ≤ Function.update G.f p k q then 1 / (q : ℝ) else 0)) ^ 2 *
          (1 - 1 / (q : ℝ) ^ ((31 : ℝ) / 30)) ^ 10) = G.qualityFactor q
      rw [Function.update_of_ne hne, Function.update_of_ne hne]
      rfl
  rw [hq', hprod, hq]
  field_simp

theorem alt_sh_amgm (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (h : x ^ 10 < y ^ 9 * z) :
    x < (9 * y + z) / 10 := by
  by_contra hge
  push_neg at hge
  have hw := Real.geom_mean_le_arith_mean2_weighted (w₁ := 9 / 10) (w₂ := 1 / 10) (p₁ := y)
    (p₂ := z) (by norm_num) (by norm_num) hy hz (by norm_num)
  have h1 : (y ^ ((9 : ℝ) / 10) * z ^ ((1 : ℝ) / 10)) ^ (10 : ℕ) = y ^ 9 * z := by
    rw [mul_pow, ← Real.rpow_natCast (y ^ ((9 : ℝ) / 10)), ← Real.rpow_mul hy,
      ← Real.rpow_natCast (z ^ ((1 : ℝ) / 10)), ← Real.rpow_mul hz]
    norm_num
  have h2 : (y ^ ((9 : ℝ) / 10) * z ^ ((1 : ℝ) / 10)) ^ (10 : ℕ) ≤ ((9 * y + z) / 10) ^ 10 := by
    apply pow_le_pow_left₀ (by positivity)
    linarith
  have h3 : ((9 * y + z) / 10) ^ 10 ≤ x ^ 10 := pow_le_pow_left₀ (by positivity) hge 10
  linarith

theorem alt_sh_bound1 (x V V' W W' a b F : ℝ) (hV : 0 < V) (hW : 0 < W) (hV' : 0 < V')
    (hW' : 0 < W') (hVa : V' ≤ (1 - a) * V) (hWb : W' ≤ (1 - b) * W) (hF : 0 < F)
    (h : x ^ 10 * (V / V') ^ 9 * (W / W') ^ 9 * F < 1) :
    x ^ 10 < (1 - a) ^ 9 * (1 - b) ^ 9 / F := by
  have hu : V' / V ≤ 1 - a := by rw [div_le_iff₀ hV]; linarith
  have hv : W' / W ≤ 1 - b := by rw [div_le_iff₀ hW]; linarith
  have e : x ^ 10 * (V / V') ^ 9 * (W / W') ^ 9 * F =
      x ^ 10 * F / ((V' / V) ^ 9 * (W' / W) ^ 9) := by
    field_simp
  rw [e, div_lt_one (by positivity)] at h
  have h2 : x ^ 10 < (V' / V) ^ 9 * (W' / W) ^ 9 / F := by
    rw [lt_div_iff₀ hF]; linarith
  refine lt_of_lt_of_le h2 ?_
  apply div_le_div_of_nonneg_right _ hF.le
  apply mul_le_mul (pow_le_pow_left₀ (by positivity) hu 9)
    (pow_le_pow_left₀ (by positivity) hv 9) (by positivity)
  exact le_trans (by positivity) (pow_le_pow_left₀ (by positivity) hu 9)

theorem alt_sh_final (xp xa xb a b c θ e η : ℝ) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (haη : a ≤ η)
    (hbη : b ≤ η) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hθ0 : 0 ≤ θ)
    (hxp : xp < (9 * ((1 - a) * (1 - b) * (1 - c)) + (1 - θ) ^ 2 * (1 - c)) / 10)
    (hxa : xa ≤ (1 - c) * (9 * b + θ) / 10) (hxb : xb ≤ (1 - c) * (9 * a + θ) / 10)
    (hcov : 1 ≤ xp + xa + xb + c / 2 + e) (hsmall : η ^ 2 + θ ^ 2 + e ≤ c / 2) : False := by
  have key : (9 * ((1 - a) * (1 - b) * (1 - c)) + (1 - θ) ^ 2 * (1 - c)) / 10 +
      (1 - c) * (9 * b + θ) / 10 + (1 - c) * (9 * a + θ) / 10 =
      (1 - c) + (1 - c) * (9 * (a * b) + θ ^ 2) / 10 := by ring
  have hab : a * b ≤ η ^ 2 := by
    rw [sq]; exact mul_le_mul haη hbη hb0 (le_trans ha0 haη)
  have hnn : 0 ≤ 9 * (a * b) + θ ^ 2 := by positivity
  have h2 : (1 - c) * (9 * (a * b) + θ ^ 2) ≤ 9 * (a * b) + θ ^ 2 := by
    have : 0 ≤ c * (9 * (a * b) + θ ^ 2) := mul_nonneg hc0 hnn
    linarith
  have hab0 : 0 ≤ a * b := mul_nonneg ha0 hb0
  nlinarith

theorem alt_sh_numeric (P : ℝ) (hP : T0 ≤ P) :
    (K40 / P) ^ 2 + (1 / P) ^ 2 + (K40 / P) ^ ((9 : ℝ) / 5) ≤ 1 / P ^ ((31 : ℝ) / 30) / 2 := by
  unfold T0 at hP
  unfold K40
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity) hP
  have h30 : (P ^ ((1 : ℝ) / 30)) ^ (30 : ℕ) = P := by
    rw [← Real.rpow_natCast (P ^ ((1 : ℝ) / 30)) 30, ← Real.rpow_mul hP0.le]; norm_num
  have h31 : (P ^ ((1 : ℝ) / 30)) ^ (31 : ℕ) = P ^ ((31 : ℝ) / 30) := by
    rw [← Real.rpow_natCast (P ^ ((1 : ℝ) / 30)) 31, ← Real.rpow_mul hP0.le]; norm_num
  have hs0 : 0 < P ^ ((1 : ℝ) / 30) := Real.rpow_pos_of_pos hP0 _
  generalize P ^ ((1 : ℝ) / 30) = s at h30 h31 hs0
  have hs : (10 : ℝ) ^ (10 : ℕ) ≤ s := by
    have : ((10 : ℝ) ^ (10 : ℕ)) ^ (30 : ℕ) ≤ s ^ (30 : ℕ) := by
      rw [h30, ← pow_mul]
      exact le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hP
    exact le_of_pow_le_pow_left₀ (by norm_num) hs0.le this
  have hs1 : 1 ≤ s := le_trans (one_le_pow₀ (by norm_num)) hs
  have hbig : ∀ n : ℕ, 9 ≤ n → (10 : ℝ) ^ (90 : ℕ) ≤ s ^ n := by
    intro n hn
    calc (10 : ℝ) ^ (90 : ℕ) = ((10 : ℝ) ^ (10 : ℕ)) ^ (9 : ℕ) := by rw [← pow_mul]
      _ ≤ s ^ (9 : ℕ) := pow_le_pow_left₀ (by positivity) hs 9
      _ ≤ s ^ n := pow_le_pow_right₀ hs1 hn
  have e1 : (10 : ℝ) ^ (40 : ℕ) / P = (10 ^ (8 : ℕ) / s ^ (6 : ℕ)) ^ (5 : ℕ) := by
    rw [← h30]; ring
  have hq0 : 0 ≤ (10 : ℝ) ^ (8 : ℕ) / s ^ (6 : ℕ) := by positivity
  have e2 : ((10 ^ (8 : ℕ) / s ^ (6 : ℕ)) ^ (5 : ℕ)) ^ ((9 : ℝ) / 5) =
      (10 ^ (8 : ℕ) / s ^ (6 : ℕ)) ^ (9 : ℕ) := by
    rw [← Real.rpow_natCast ((10 : ℝ) ^ (8 : ℕ) / s ^ (6 : ℕ)) 5, ← Real.rpow_mul hq0]
    norm_num
  rw [e1, e2, ← h31, ← h30]
  have t1 : ((10 ^ (8 : ℕ) / s ^ (6 : ℕ)) ^ (5 : ℕ)) ^ 2 ≤ 1 / (6 * s ^ (31 : ℕ)) := by
    rw [show ((10 ^ (8 : ℕ) / s ^ (6 : ℕ)) ^ (5 : ℕ)) ^ 2 = (10 : ℝ) ^ (80 : ℕ) / s ^ (60 : ℕ) by
      ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h29 := hbig 29 (by norm_num)
    calc (10 : ℝ) ^ (80 : ℕ) * (6 * s ^ (31 : ℕ)) = (6 * 10 ^ (80 : ℕ)) * s ^ (31 : ℕ) := by ring
      _ ≤ s ^ (29 : ℕ) * s ^ (31 : ℕ) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 1 * s ^ (60 : ℕ) := by ring
  have t2 : (1 / s ^ (30 : ℕ)) ^ 2 ≤ 1 / (6 * s ^ (31 : ℕ)) := by
    rw [show (1 / s ^ (30 : ℕ)) ^ 2 = 1 / s ^ (60 : ℕ) by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h29 := hbig 29 (by norm_num)
    calc 1 * (6 * s ^ (31 : ℕ)) = 6 * s ^ (31 : ℕ) := by ring
      _ ≤ s ^ (29 : ℕ) * s ^ (31 : ℕ) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 1 * s ^ (60 : ℕ) := by ring
  have t3 : (10 ^ (8 : ℕ) / s ^ (6 : ℕ)) ^ (9 : ℕ) ≤ 1 / (6 * s ^ (31 : ℕ)) := by
    rw [show ((10 : ℝ) ^ (8 : ℕ) / s ^ (6 : ℕ)) ^ (9 : ℕ) = (10 : ℝ) ^ (72 : ℕ) / s ^ (54 : ℕ) by
      ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h23 := hbig 23 (by norm_num)
    calc (10 : ℝ) ^ (72 : ℕ) * (6 * s ^ (31 : ℕ)) = (6 * 10 ^ (72 : ℕ)) * s ^ (31 : ℕ) := by ring
      _ ≤ s ^ (23 : ℕ) * s ^ (31 : ℕ) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 1 * s ^ (54 : ℕ) := by ring
  have t4 : 1 / (6 * s ^ (31 : ℕ)) * 3 = 1 / s ^ (31 : ℕ) / 2 := by
    field_simp; ring
  linarith

theorem alt_sh_cover (G G1 : GCDGraph) (p k : ℕ) (hp : p.Prime) (hpP1 : p ∉ G1.P)
    (hμ1 : G1.μ = G.μ) (hE1 : 0 < esum G1.μ G1.E) (η : ℝ)
    (hVk : (1 - η) * wsum G1.μ G1.V ≤ wsum G1.μ (vslice G1.V p k))
    (hWk : (1 - η) * wsum G1.μ G1.W ≤ wsum G1.μ (vslice G1.W p k))
    (hsp : ∀ A ⊆ G1.V, ∀ B ⊆ G1.W, wsum G.μ A ≤ η * wsum G.μ G1.V →
      wsum G.μ B ≤ η * wsum G.μ G1.W →
      esum G.μ (G1.E.filter (fun e => e.1 ∈ A ∧ e.2 ∈ B)) ≤ η ^ ((9 : ℝ) / 5) * esum G.μ G1.E)
    (c : ℝ) (hc : c = 1 / (p : ℝ) ^ ((31 : ℝ) / 30))
    (hbad1 : esum G1.μ (G1.E.filter (fun e => e.1.factorization p = k ∧
      1 + 1 ≤ (k - e.2.factorization p) + (e.2.factorization p - k))) ≤
        esum G1.μ G1.E / (4 * (p : ℝ) ^ ((31 : ℝ) / 30)))
    (hbad2 : esum G1.μ (G1.E.filter (fun e => e.2.factorization p = k ∧
      1 + 1 ≤ (e.1.factorization p - k) + (k - e.1.factorization p))) ≤
        esum G1.μ G1.E / (4 * (p : ℝ) ^ ((31 : ℝ) / 30))) :
    1 ≤ esum G1.μ (alt_sh_plus G1 p k hp hpP1).E / esum G1.μ G1.E +
      esum G1.μ (G1.E.filter (fun e => e.1.factorization p = k ∧ e.2.factorization p + 1 = k)) /
        esum G1.μ G1.E +
      esum G1.μ (G1.E.filter (fun e => e.1.factorization p + 1 = k ∧ e.2.factorization p = k)) /
        esum G1.μ G1.E + c / 2 + η ^ ((9 : ℝ) / 5) := by
  set E1 := esum G1.μ G1.E with hE1d
  set V1 := wsum G1.μ G1.V with hV1d
  set W1 := wsum G1.μ G1.W with hW1d
  set Gp := alt_sh_plus G1 p k hp hpP1 with hGp
  set Ea := G1.E.filter (fun e => e.1.factorization p = k ∧ e.2.factorization p + 1 = k)
    with hEa
  set Eb := G1.E.filter (fun e => e.1.factorization p + 1 = k ∧ e.2.factorization p = k)
    with hEb
  set B1 := G1.E.filter (fun e => e.1.factorization p = k ∧
    1 + 1 ≤ (k - e.2.factorization p) + (e.2.factorization p - k)) with hB1
  set B2 := G1.E.filter (fun e => e.2.factorization p = k ∧
    1 + 1 ≤ (e.1.factorization p - k) + (k - e.1.factorization p)) with hB2
  set B3 := G1.E.filter (fun e => ¬ e.1.factorization p = k ∧ ¬ e.2.factorization p = k)
    with hB3
  have hsub : G1.E ⊆ B1 ∪ B2 ∪ B3 ∪ Gp.E ∪ Ea ∪ Eb := by
    intro e he
    have hd : (e.1.factorization p = k ∧ e.2.factorization p = k) ∨
        (e.1.factorization p = k ∧ e.2.factorization p = k + 1) ∨
        (e.1.factorization p = k + 1 ∧ e.2.factorization p = k) ∨
        (e.1.factorization p = k ∧ e.2.factorization p + 1 = k) ∨
        (e.1.factorization p + 1 = k ∧ e.2.factorization p = k) ∨
        (e.1.factorization p = k ∧
          1 + 1 ≤ (k - e.2.factorization p) + (e.2.factorization p - k)) ∨
        (e.2.factorization p = k ∧
          1 + 1 ≤ (e.1.factorization p - k) + (k - e.1.factorization p)) ∨
        (¬ e.1.factorization p = k ∧ ¬ e.2.factorization p = k) := by omega
    rw [mem_union, mem_union, mem_union, mem_union, mem_union]
    rcases hd with h | h | h | h | h | h | h | h
    · left; left; right; exact mem_filter.2 ⟨he, Or.inl h⟩
    · left; left; right; exact mem_filter.2 ⟨he, Or.inr (Or.inl h)⟩
    · left; left; right; exact mem_filter.2 ⟨he, Or.inr (Or.inr h)⟩
    · left; right; exact mem_filter.2 ⟨he, h⟩
    · right; exact mem_filter.2 ⟨he, h⟩
    · left; left; left; left; left; exact mem_filter.2 ⟨he, h⟩
    · left; left; left; left; right; exact mem_filter.2 ⟨he, h⟩
    · left; left; left; right; exact mem_filter.2 ⟨he, h⟩
  have hcov : E1 ≤ esum G1.μ B1 + esum G1.μ B2 + esum G1.μ B3 + esum G1.μ Gp.E +
      esum G1.μ Ea + esum G1.μ Eb := by
    have h0 : E1 ≤ esum G1.μ (B1 ∪ B2 ∪ B3 ∪ Gp.E ∪ Ea ∪ Eb) := by
      unfold esum
      exact sum_le_sum_of_subset_of_nonneg hsub
        (fun i _ _ => mul_nonneg (G1.μ_nonneg _) (G1.μ_nonneg _))
    have u1 := alt_sh_esum_union_le G1 (B1 ∪ B2 ∪ B3 ∪ Gp.E ∪ Ea) Eb
    have u2 := alt_sh_esum_union_le G1 (B1 ∪ B2 ∪ B3 ∪ Gp.E) Ea
    have u3 := alt_sh_esum_union_le G1 (B1 ∪ B2 ∪ B3) Gp.E
    have u4 := alt_sh_esum_union_le G1 (B1 ∪ B2) B3
    have u5 := alt_sh_esum_union_le G1 B1 B2
    linarith

  have hVksplit : wsum G1.μ (vslice G1.V p k) +
      wsum G1.μ (G1.V.filter (fun v => ¬ v.factorization p = k)) = V1 := by
    unfold wsum vslice; exact sum_filter_add_sum_filter_not _ _ _
  have hWksplit : wsum G1.μ (vslice G1.W p k) +
      wsum G1.μ (G1.W.filter (fun w => ¬ w.factorization p = k)) = W1 := by
    unfold wsum vslice; exact sum_filter_add_sum_filter_not _ _ _
  have hB3le : esum G1.μ B3 ≤ η ^ ((9 : ℝ) / 5) * E1 := by
    have h := hsp (G1.V.filter (fun v => ¬ v.factorization p = k)) (filter_subset _ _)
      (G1.W.filter (fun w => ¬ w.factorization p = k)) (filter_subset _ _)
      (by rw [← hμ1]; linarith) (by rw [← hμ1]; linarith)
    rw [← hμ1] at h
    have hset : G1.E.filter (fun e => e.1 ∈ G1.V.filter (fun v => ¬ v.factorization p = k) ∧
        e.2 ∈ G1.W.filter (fun w => ¬ w.factorization p = k)) = B3 := by
      apply filter_congr
      intro e he
      obtain ⟨hv, hw⟩ := mem_product.1 (G1.E_sub he)
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1.2, h.2.2⟩, fun h => ⟨⟨hv, h.1⟩, ⟨hw, h.2⟩⟩⟩
    rw [hset] at h
    exact h
  have e1 : esum G1.μ B1 ≤ E1 * c / 4 := by
    refine le_trans hbad1 (le_of_eq ?_); rw [hc]; field_simp
  have e2 : esum G1.μ B2 ≤ E1 * c / 4 := by
    refine le_trans hbad2 (le_of_eq ?_); rw [hc]; field_simp
  have : E1 * 1 ≤ E1 * (esum G1.μ Gp.E / E1 + esum G1.μ Ea / E1 + esum G1.μ Eb / E1 + c / 2 +
      η ^ ((9 : ℝ) / 5)) := by
    have ex : E1 * (esum G1.μ Gp.E / E1 + esum G1.μ Ea / E1 + esum G1.μ Eb / E1 + c / 2 +
        η ^ ((9 : ℝ) / 5)) =
        esum G1.μ Gp.E + esum G1.μ Ea + esum G1.μ Eb + E1 * c / 2 +
          η ^ ((9 : ℝ) / 5) * E1 := by
      field_simp
    rw [ex]; linarith
  exact le_of_mul_le_mul_left this hE1

theorem alt_sh_xp (G1 : GCDGraph) (p k : ℕ) (hp : p.Prime) (hpP1 : p ∉ G1.P)
    (hq1 : 0 < G1.quality) (hE1 : 0 < esum G1.μ G1.E) (hV1 : 0 < wsum G1.μ G1.V)
    (hW1 : 0 < wsum G1.μ G1.W) (hVkpos : 0 < wsum G1.μ (vslice G1.V p k))
    (hWkpos : 0 < wsum G1.μ (vslice G1.W p k))
    (c : ℝ) (hc : c = 1 / (p : ℝ) ^ ((31 : ℝ) / 30)) (hc0 : 0 < c) (hc2 : c ≤ 1 / 2)
    (θ : ℝ) (hθ : θ = if 1 ≤ k then 1 / (p : ℝ) else 0) (hθ2 : θ ≤ 1 / 2)
    (hGp_good : (alt_sh_plus G1 p k hp hpP1).quality < G1.quality) :
    esum G1.μ (alt_sh_plus G1 p k hp hpP1).E / esum G1.μ G1.E <
      (9 * ((1 - wsum G1.μ (G1.V.filter (fun v => v.factorization p + 1 = k)) /
          wsum G1.μ G1.V) *
        (1 - wsum G1.μ (G1.W.filter (fun w => w.factorization p + 1 = k)) / wsum G1.μ G1.W) *
          (1 - c)) + (1 - θ) ^ 2 * (1 - c)) / 10 := by
  set E1 := esum G1.μ G1.E with hE1d
  set V1 := wsum G1.μ G1.V with hV1d
  set W1 := wsum G1.μ G1.W with hW1d
  set Gp := alt_sh_plus G1 p k hp hpP1 with hGp
  set Vm := G1.V.filter (fun v => v.factorization p + 1 = k) with hVm
  set Wm := G1.W.filter (fun w => w.factorization p + 1 = k) with hWm
  set a := wsum G1.μ Vm / V1 with ha
  set b := wsum G1.μ Wm / W1 with hb
  set xp := esum G1.μ Gp.E / E1 with hxp
  have hVmk := alt_sh_disj_le G1 G1.V (fun v => v.factorization p + 1 = k)
    (fun v => v.factorization p = k) (fun v h1 h2 => by omega)
  have hWmk := alt_sh_disj_le G1 G1.W (fun w => w.factorization p + 1 = k)
    (fun w => w.factorization p = k) (fun w h1 h2 => by omega)
  have hVpk : wsum G1.μ (vslice G1.V p k) ≤ wsum G1.μ Gp.V :=
    sum_le_sum_of_subset_of_nonneg
      (fun v hv => mem_filter.2 ⟨(mem_filter.1 hv).1, Or.inl (mem_filter.1 hv).2⟩)
      (fun i _ _ => G1.μ_nonneg i)
  have hWpk : wsum G1.μ (vslice G1.W p k) ≤ wsum G1.μ Gp.W :=
    sum_le_sum_of_subset_of_nonneg
      (fun v hv => mem_filter.2 ⟨(mem_filter.1 hv).1, Or.inl (mem_filter.1 hv).2⟩)
      (fun i _ _ => G1.μ_nonneg i)
  have hVp : 0 < wsum G1.μ Gp.V := lt_of_lt_of_le hVkpos hVpk
  have hWp : 0 < wsum G1.μ Gp.W := lt_of_lt_of_le hWkpos hWpk
  have ha1 : a ≤ 1 := by
    rw [ha, div_le_one hV1]
    have := alt_sh_wsum_nonneg G1 (vslice G1.V p k)
    have h' : wsum G1.μ Vm + wsum G1.μ (vslice G1.V p k) ≤ V1 := hVmk
    linarith
  have hb1 : b ≤ 1 := by
    rw [hb, div_le_one hW1]
    have := alt_sh_wsum_nonneg G1 (vslice G1.W p k)
    have h' : wsum G1.μ Wm + wsum G1.μ (vslice G1.W p k) ≤ W1 := hWmk
    linarith
  have hVpa : wsum G1.μ Gp.V ≤ (1 - a) * V1 := by
    have h := alt_sh_disj_le G1 G1.V
      (fun v => v.factorization p = k ∨ v.factorization p = k + 1)
      (fun v => v.factorization p + 1 = k) (fun v h1 h2 => by omega)
    have e : (1 - a) * V1 = V1 - wsum G1.μ Vm := by rw [ha]; field_simp
    rw [e]
    have : wsum G1.μ Gp.V + wsum G1.μ Vm ≤ V1 := h
    linarith
  have hWpb : wsum G1.μ Gp.W ≤ (1 - b) * W1 := by
    have h := alt_sh_disj_le G1 G1.W
      (fun v => v.factorization p = k ∨ v.factorization p = k + 1)
      (fun v => v.factorization p + 1 = k) (fun v h1 h2 => by omega)
    have e : (1 - b) * W1 = W1 - wsum G1.μ Wm := by rw [hb]; field_simp
    rw [e]
    have : wsum G1.μ Gp.W + wsum G1.μ Wm ≤ W1 := h
    linarith
  have hqp := alt_sh_plus_quality G1 p k hp hpP1 hE1 hV1 hW1 hVp hWp
  set Fp : ℝ := 1 / ((1 - θ) ^ 2 * (1 - c) ^ 10) with hFp
  have hFp0 : 0 < Fp := by
    rw [hFp]; apply div_pos one_pos; apply mul_pos
    · apply pow_pos; linarith
    · apply pow_pos; linarith
  have hXp : xp ^ 10 * (V1 / wsum G1.μ Gp.V) ^ 9 * (W1 / wsum G1.μ Gp.W) ^ 9 * Fp < 1 := by
    have h := hGp_good
    have hqp' : Gp.quality = G1.quality *
        (xp ^ 10 * (V1 / wsum G1.μ Gp.V) ^ 9 * (W1 / wsum G1.μ Gp.W) ^ 9 * Fp) := by
      rw [hqp, hxp, hFp, hθ, hc]; ring
    rw [hqp'] at h
    exact (mul_lt_iff_lt_one_right hq1).1 h
  have hxp0 : 0 ≤ xp := div_nonneg (alt_sh_esum_nonneg G1 _) hE1.le
  have hxp10 := alt_sh_bound1 xp V1 (wsum G1.μ Gp.V) W1 (wsum G1.μ Gp.W) a b Fp hV1 hW1 hVp hWp
    hVpa hWpb hFp0 hXp
  apply alt_sh_amgm xp _ _ hxp0
  · have : 0 ≤ 1 - a := by linarith
    have : 0 ≤ 1 - b := by linarith
    have : 0 ≤ 1 - c := by linarith
    positivity
  · have : 0 ≤ 1 - c := by linarith
    positivity
  · refine lt_of_lt_of_le hxp10 (le_of_eq ?_)
    rw [hFp]
    have h1 : (1 - θ) ≠ 0 := by linarith
    have h2 : (1 - c) ≠ 0 := by linarith
    field_simp

theorem alt_sh_xa (G1 : GCDGraph) (p k : ℕ) (hp : p.Prime) (hpP1 : p ∉ G1.P)
    (hp0 : (0 : ℝ) < p) (hq1 : 0 < G1.quality) (hE1 : 0 < esum G1.μ G1.E)
    (hV1 : 0 < wsum G1.μ G1.V) (hW1 : 0 < wsum G1.μ G1.W)
    (hVkpos : 0 < wsum G1.μ (vslice G1.V p k))
    (c : ℝ) (hc : c = 1 / (p : ℝ) ^ ((31 : ℝ) / 30)) (hc2 : c ≤ 1 / 2)
    (θ : ℝ) (hθ : θ = if 1 ≤ k then 1 / (p : ℝ) else 0) (hθ0 : 0 ≤ θ)
    (hA : ¬ (1 ≤ k ∧ 0 < wsum G1.μ (G1.W.filter (fun w => w.factorization p + 1 = k)) ∧
      G1.quality ≤ (G1.restrictPrime p k (k - 1) hp hpP1).quality)) :
    esum G1.μ (G1.E.filter (fun e => e.1.factorization p = k ∧ e.2.factorization p + 1 = k)) /
        esum G1.μ G1.E ≤
      (1 - c) * (9 * (wsum G1.μ (G1.W.filter (fun w => w.factorization p + 1 = k)) /
        wsum G1.μ G1.W) + θ) / 10 := by
  set E1 := esum G1.μ G1.E with hE1d
  set V1 := wsum G1.μ G1.V with hV1d
  set W1 := wsum G1.μ G1.W with hW1d
  set Wm := G1.W.filter (fun w => w.factorization p + 1 = k) with hWm
  set Ea := G1.E.filter (fun e => e.1.factorization p = k ∧ e.2.factorization p + 1 = k)
    with hEa
  set b := wsum G1.μ Wm / W1 with hb
  set xa := esum G1.μ Ea / E1 with hxa
  have hb0 : 0 ≤ b := div_nonneg (alt_sh_wsum_nonneg G1 _) hW1.le
  have hxa0 : 0 ≤ xa := div_nonneg (alt_sh_esum_nonneg G1 _) hE1.le
  have hEa_le : esum G1.μ Ea ≤ wsum G1.μ (vslice G1.V p k) * wsum G1.μ Wm := by
    apply alt_sh_esum_le_prod
    intro e he
    obtain ⟨he, h1, h2⟩ := mem_filter.1 he
    obtain ⟨hv, hw⟩ := mem_product.1 (G1.E_sub he)
    exact mem_product.2 ⟨mem_filter.2 ⟨hv, h1⟩, mem_filter.2 ⟨hw, h2⟩⟩
  by_cases hk : 1 ≤ k ∧ 0 < wsum G1.μ Wm
  · have hqa : (G1.restrictPrime p k (k - 1) hp hpP1).quality < G1.quality := by
      by_contra h; push_neg at h; exact hA ⟨hk.1, hk.2, h⟩
    have hWeq : vslice G1.W p (k - 1) = Wm := by
      apply filter_congr; intro w _; omega
    have hWk1 : 0 < wsum G1.μ (vslice G1.W p (k - 1)) := by rw [hWeq]; exact hk.2
    have hqr := quality_restrictPrime G1 p k (k - 1) hp hpP1 hE1 hVkpos hWk1
    have hEeq : esum G1.μ (G1.restrictPrime p k (k - 1) hp hpP1).E = esum G1.μ Ea := by
      show esum G1.μ (G1.E.filter
        (fun e => e.1.factorization p = k ∧ e.2.factorization p = k - 1)) = _
      congr 1
      apply filter_congr; intro e _; omega
    have hd1 : (k - (k - 1)) + ((k - 1) - k) = 1 := by omega
    have hne : ¬ (k = k - 1 ∧ 1 ≤ k) := by omega
    rw [hEeq, hWeq, hd1, if_neg hne] at hqr
    have hX : xa ^ 10 * (V1 / wsum G1.μ (vslice G1.V p k)) ^ 9 * (W1 / wsum G1.μ Wm) ^ 9 *
        ((p : ℝ) / (1 - c) ^ 10) < 1 := by
      have hqr' : (G1.restrictPrime p k (k - 1) hp hpP1).quality = G1.quality *
          (xa ^ 10 * (V1 / wsum G1.μ (vslice G1.V p k)) ^ 9 * (W1 / wsum G1.μ Wm) ^ 9 *
            ((p : ℝ) / (1 - c) ^ 10)) := by
        rw [hqr, hxa, hc]; ring
      rw [hqr'] at hqa
      exact (mul_lt_iff_lt_one_right hq1).1 hqa
    have hWmb : wsum G1.μ Wm ≤ (1 - (1 - b)) * W1 := by
      rw [hb, sub_sub_cancel, div_mul_cancel₀ _ hW1.ne']
    have hVsub : wsum G1.μ (vslice G1.V p k) ≤ (1 - 0) * V1 := by
      rw [sub_zero, one_mul]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => G1.μ_nonneg i)
    have hpc10 : 0 < (p : ℝ) / (1 - c) ^ 10 := by
      have : 0 < 1 - c := by linarith
      positivity
    have hx10 := alt_sh_bound1 xa V1 (wsum G1.μ (vslice G1.V p k)) W1 (wsum G1.μ Wm) 0 (1 - b)
      ((p : ℝ) / (1 - c) ^ 10) hV1 hW1 hVkpos hk.2 hVsub hWmb hpc10 hX
    have hlt := alt_sh_amgm xa (b * (1 - c)) ((1 - c) / p) hxa0
      (mul_nonneg hb0 (by linarith)) (div_nonneg (by linarith) hp0.le)
      (by
        refine lt_of_lt_of_le hx10 (le_of_eq ?_)
        have h2 : (1 - c) ≠ 0 := by linarith
        field_simp
        ring)
    have : θ = 1 / p := by rw [hθ, if_pos hk.1]
    rw [this]
    have e : (9 * (b * (1 - c)) + (1 - c) / p) / 10 = (1 - c) * (9 * b + 1 / p) / 10 := by ring
    linarith
  · have hWm0 : wsum G1.μ Wm = 0 := by
      by_contra h
      obtain ⟨w, hw, _⟩ := exists_ne_zero_of_sum_ne_zero h
      have hk1 : 1 ≤ k := by have := (mem_filter.1 hw).2; omega
      exact hk ⟨hk1, lt_of_le_of_ne (alt_sh_wsum_nonneg G1 _) (Ne.symm h)⟩
    have : esum G1.μ Ea ≤ 0 := by rw [hWm0, mul_zero] at hEa_le; exact hEa_le
    have hxa' : xa ≤ 0 := by rw [hxa]; exact div_nonpos_of_nonpos_of_nonneg this hE1.le
    have : 0 ≤ (1 - c) * (9 * b + θ) / 10 := by
      have : 0 ≤ 1 - c := by linarith
      positivity
    linarith

theorem alt_sh_xb (G1 : GCDGraph) (p k : ℕ) (hp : p.Prime) (hpP1 : p ∉ G1.P)
    (hp0 : (0 : ℝ) < p) (hq1 : 0 < G1.quality) (hE1 : 0 < esum G1.μ G1.E)
    (hV1 : 0 < wsum G1.μ G1.V) (hW1 : 0 < wsum G1.μ G1.W)
    (hWkpos : 0 < wsum G1.μ (vslice G1.W p k))
    (c : ℝ) (hc : c = 1 / (p : ℝ) ^ ((31 : ℝ) / 30)) (hc2 : c ≤ 1 / 2)
    (θ : ℝ) (hθ : θ = if 1 ≤ k then 1 / (p : ℝ) else 0) (hθ0 : 0 ≤ θ)
    (hB : ¬ (1 ≤ k ∧ 0 < wsum G1.μ (G1.V.filter (fun v => v.factorization p + 1 = k)) ∧
      G1.quality ≤ (G1.restrictPrime p (k - 1) k hp hpP1).quality)) :
    esum G1.μ (G1.E.filter (fun e => e.1.factorization p + 1 = k ∧ e.2.factorization p = k)) /
        esum G1.μ G1.E ≤
      (1 - c) * (9 * (wsum G1.μ (G1.V.filter (fun v => v.factorization p + 1 = k)) /
        wsum G1.μ G1.V) + θ) / 10 := by
  set E1 := esum G1.μ G1.E with hE1d
  set V1 := wsum G1.μ G1.V with hV1d
  set W1 := wsum G1.μ G1.W with hW1d
  set Vm := G1.V.filter (fun v => v.factorization p + 1 = k) with hVm
  set Eb := G1.E.filter (fun e => e.1.factorization p + 1 = k ∧ e.2.factorization p = k)
    with hEb
  set a := wsum G1.μ Vm / V1 with ha
  set xb := esum G1.μ Eb / E1 with hxb
  have ha0 : 0 ≤ a := div_nonneg (alt_sh_wsum_nonneg G1 _) hV1.le
  have hxb0 : 0 ≤ xb := div_nonneg (alt_sh_esum_nonneg G1 _) hE1.le
  have hEb_le : esum G1.μ Eb ≤ wsum G1.μ Vm * wsum G1.μ (vslice G1.W p k) := by
    apply alt_sh_esum_le_prod
    intro e he
    obtain ⟨he, h1, h2⟩ := mem_filter.1 he
    obtain ⟨hv, hw⟩ := mem_product.1 (G1.E_sub he)
    exact mem_product.2 ⟨mem_filter.2 ⟨hv, h1⟩, mem_filter.2 ⟨hw, h2⟩⟩
  by_cases hk : 1 ≤ k ∧ 0 < wsum G1.μ Vm
  · have hqb : (G1.restrictPrime p (k - 1) k hp hpP1).quality < G1.quality := by
      by_contra h; push_neg at h; exact hB ⟨hk.1, hk.2, h⟩
    have hVeq : vslice G1.V p (k - 1) = Vm := by
      apply filter_congr; intro w _; omega
    have hVk1 : 0 < wsum G1.μ (vslice G1.V p (k - 1)) := by rw [hVeq]; exact hk.2
    have hqr := quality_restrictPrime G1 p (k - 1) k hp hpP1 hE1 hVk1 hWkpos
    have hEeq : esum G1.μ (G1.restrictPrime p (k - 1) k hp hpP1).E = esum G1.μ Eb := by
      show esum G1.μ (G1.E.filter
        (fun e => e.1.factorization p = k - 1 ∧ e.2.factorization p = k)) = _
      congr 1
      apply filter_congr; intro e _; omega
    have hd1 : ((k - 1) - k) + (k - (k - 1)) = 1 := by omega
    have hne : ¬ (k - 1 = k ∧ 1 ≤ k - 1) := by omega
    rw [hEeq, hVeq, hd1, if_neg hne] at hqr
    have hX : xb ^ 10 * (W1 / wsum G1.μ (vslice G1.W p k)) ^ 9 * (V1 / wsum G1.μ Vm) ^ 9 *
        ((p : ℝ) / (1 - c) ^ 10) < 1 := by
      have hqr' : (G1.restrictPrime p (k - 1) k hp hpP1).quality = G1.quality *
          (xb ^ 10 * (W1 / wsum G1.μ (vslice G1.W p k)) ^ 9 * (V1 / wsum G1.μ Vm) ^ 9 *
            ((p : ℝ) / (1 - c) ^ 10)) := by
        rw [hqr, hxb, hc]; ring
      rw [hqr'] at hqb
      exact (mul_lt_iff_lt_one_right hq1).1 hqb
    have hVma : wsum G1.μ Vm ≤ (1 - (1 - a)) * V1 := by
      rw [ha, sub_sub_cancel, div_mul_cancel₀ _ hV1.ne']
    have hWsub : wsum G1.μ (vslice G1.W p k) ≤ (1 - 0) * W1 := by
      rw [sub_zero, one_mul]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => G1.μ_nonneg i)
    have hpc10 : 0 < (p : ℝ) / (1 - c) ^ 10 := by
      have : 0 < 1 - c := by linarith
      positivity
    have hx10 := alt_sh_bound1 xb W1 (wsum G1.μ (vslice G1.W p k)) V1 (wsum G1.μ Vm) 0 (1 - a)
      ((p : ℝ) / (1 - c) ^ 10) hW1 hV1 hWkpos hk.2 hWsub hVma hpc10 hX
    have hlt := alt_sh_amgm xb (a * (1 - c)) ((1 - c) / p) hxb0
      (mul_nonneg ha0 (by linarith)) (div_nonneg (by linarith) hp0.le)
      (by
        refine lt_of_lt_of_le hx10 (le_of_eq ?_)
        have h2 : (1 - c) ≠ 0 := by linarith
        field_simp
        ring)
    have : θ = 1 / p := by rw [hθ, if_pos hk.1]
    rw [this]
    have e : (9 * (a * (1 - c)) + (1 - c) / p) / 10 = (1 - c) * (9 * a + 1 / p) / 10 := by ring
    linarith
  · have hVm0 : wsum G1.μ Vm = 0 := by
      by_contra h
      obtain ⟨w, hw, _⟩ := exists_ne_zero_of_sum_ne_zero h
      have hk1 : 1 ≤ k := by have := (mem_filter.1 hw).2; omega
      exact hk ⟨hk1, lt_of_le_of_ne (alt_sh_wsum_nonneg G1 _) (Ne.symm h)⟩
    have : esum G1.μ Eb ≤ 0 := by rw [hVm0, zero_mul] at hEb_le; exact hEb_le
    have hxb' : xb ≤ 0 := by rw [hxb]; exact div_nonpos_of_nonpos_of_nonneg this hE1.le
    have : 0 ≤ (1 - c) * (9 * a + θ) / 10 := by
      have : 0 ≤ 1 - c := by linarith
      positivity
    linarith

theorem alt_sh_contra (G1 : GCDGraph) (p k : ℕ) (hp : p.Prime) (hpP1 : p ∉ G1.P)
    (hpT : T0 ≤ (p : ℝ)) (hp0 : (0 : ℝ) < p) (hp2 : (2 : ℝ) ≤ p) (hq1 : 0 < G1.quality)
    (hE1 : 0 < esum G1.μ G1.E) (hV1 : 0 < wsum G1.μ G1.V) (hW1 : 0 < wsum G1.μ G1.W)
    (η : ℝ) (hη : η = K40 / p) (hη1 : η < 1)
    (hVk : (1 - η) * wsum G1.μ G1.V ≤ wsum G1.μ (vslice G1.V p k))
    (hWk : (1 - η) * wsum G1.μ G1.W ≤ wsum G1.μ (vslice G1.W p k))
    (c : ℝ) (hc : c = 1 / (p : ℝ) ^ ((31 : ℝ) / 30)) (hc0 : 0 < c) (hc2 : c ≤ 1 / 2)
    (hcov' : 1 ≤ esum G1.μ (alt_sh_plus G1 p k hp hpP1).E / esum G1.μ G1.E +
      esum G1.μ (G1.E.filter (fun e => e.1.factorization p = k ∧ e.2.factorization p + 1 = k)) /
        esum G1.μ G1.E +
      esum G1.μ (G1.E.filter (fun e => e.1.factorization p + 1 = k ∧ e.2.factorization p = k)) /
        esum G1.μ G1.E + c / 2 + η ^ ((9 : ℝ) / 5))
    (hGp_good : (alt_sh_plus G1 p k hp hpP1).quality < G1.quality)
    (hA : ¬ (1 ≤ k ∧ 0 < wsum G1.μ (G1.W.filter (fun w => w.factorization p + 1 = k)) ∧
      G1.quality ≤ (G1.restrictPrime p k (k - 1) hp hpP1).quality))
    (hB : ¬ (1 ≤ k ∧ 0 < wsum G1.μ (G1.V.filter (fun v => v.factorization p + 1 = k)) ∧
      G1.quality ≤ (G1.restrictPrime p (k - 1) k hp hpP1).quality)) : False := by
  have hVkpos : 0 < wsum G1.μ (vslice G1.V p k) :=
    lt_of_lt_of_le (mul_pos (by linarith) hV1) hVk
  have hWkpos : 0 < wsum G1.μ (vslice G1.W p k) :=
    lt_of_lt_of_le (mul_pos (by linarith) hW1) hWk

  set θ : ℝ := if 1 ≤ k then 1 / (p : ℝ) else 0 with hθ
  have hθ0 : 0 ≤ θ := by rw [hθ]; split_ifs <;> positivity
  have hθ1 : θ ≤ 1 / p := by rw [hθ]; split_ifs <;> [exact le_rfl; positivity]
  have hθ2 : θ ≤ 1 / 2 := le_trans hθ1 (by rw [div_le_div_iff₀ hp0 (by norm_num)]; linarith)
  have hxpb := alt_sh_xp G1 p k hp hpP1 hq1 hE1 hV1 hW1 hVkpos hWkpos c hc hc0 hc2 θ hθ hθ2
    hGp_good
  have hxab := alt_sh_xa G1 p k hp hpP1 hp0 hq1 hE1 hV1 hW1 hVkpos c hc hc2 θ hθ hθ0 hA
  have hxbb := alt_sh_xb G1 p k hp hpP1 hp0 hq1 hE1 hV1 hW1 hWkpos c hc hc2 θ hθ hθ0 hB

  set V1 := wsum G1.μ G1.V with hV1d
  set W1 := wsum G1.μ G1.W with hW1d
  set Vm := G1.V.filter (fun v => v.factorization p + 1 = k) with hVm
  set Wm := G1.W.filter (fun w => w.factorization p + 1 = k) with hWm
  set a := wsum G1.μ Vm / V1 with ha
  set b := wsum G1.μ Wm / W1 with hb
  have ha0 : 0 ≤ a := div_nonneg (alt_sh_wsum_nonneg G1 _) hV1.le
  have hb0 : 0 ≤ b := div_nonneg (alt_sh_wsum_nonneg G1 _) hW1.le
  have hVmk := alt_sh_disj_le G1 G1.V (fun v => v.factorization p + 1 = k)
    (fun v => v.factorization p = k) (fun v h1 h2 => by omega)
  have hWmk := alt_sh_disj_le G1 G1.W (fun w => w.factorization p + 1 = k)
    (fun w => w.factorization p = k) (fun w h1 h2 => by omega)
  have haη : a ≤ η := by
    rw [ha, div_le_iff₀ hV1]
    have h' : wsum G1.μ Vm + wsum G1.μ (vslice G1.V p k) ≤ V1 := hVmk
    nlinarith
  have hbη : b ≤ η := by
    rw [hb, div_le_iff₀ hW1]
    have h' : wsum G1.μ Wm + wsum G1.μ (vslice G1.W p k) ≤ W1 := hWmk
    nlinarith

  have hnum := alt_sh_numeric p hpT
  have hsmall : η ^ 2 + θ ^ 2 + η ^ ((9 : ℝ) / 5) ≤ c / 2 := by
    have : θ ^ 2 ≤ (1 / (p : ℝ)) ^ 2 := pow_le_pow_left₀ hθ0 hθ1 2
    rw [hη, hc]
    linarith
  exact alt_sh_final _ _ _ a b c θ (η ^ ((9 : ℝ) / 5)) η ha0 hb0 haη hbη hc0.le (by linarith)
    hθ0 hxpb hxab hxbb hcov' hsmall

set_option maxRecDepth 100000 in
theorem lemma141 (G : GCDGraph) (hδ : 0 < G.density) (p : ℕ) (hp : p.Prime) (hpP : p ∉ G.P)
    (hpT : T0 ≤ (p : ℝ)) :
    ∃ G' : GCDGraph, G'.IsSubgraph G ∧ G'.P = insert p G.P ∧ G'.R ⊆ G.R.erase p ∧
      0 < G'.quality ∧ G.quality ≤ G'.quality := by
  have hq : 0 < G.quality := (quality_pos_iff G).2 hδ
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hK40 : (0 : ℝ) < K40 := by unfold K40; positivity
  have hK : K40 < p := by
    have : K40 < T0 := by simp only [K40, T0]; exact pow_lt_pow_right₀ (by norm_num) (by norm_num)
    linarith
  have hpT' : T0 < (p : ℝ) := by
    rcases lt_or_eq_of_le hpT with h | h
    · exact h
    · exfalso
      have hpe : p = 10 ^ 2000 := by
        have : (p : ℝ) = ((10 ^ 2000 : ℕ) : ℝ) := by
          rw [← h]; unfold T0; push_cast; ring
        exact_mod_cast this
      have h2 : 2 ∣ p := by
        rw [hpe]; exact dvd_pow (by norm_num : (2 : ℕ) ∣ 10) (by norm_num)
      have h2p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h2
      have h10 : 10 ≤ 10 ^ 2000 := Nat.le_self_pow (by norm_num) 10
      rw [← h2p] at hpe
      generalize (10 : ℕ) ^ 2000 = X at hpe h10
      omega
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le

  set c : ℝ := 1 / (p : ℝ) ^ ((31 : ℝ) / 30) with hc
  have hpc : (p : ℝ) ≤ (p : ℝ) ^ ((31 : ℝ) / 30) := by
    conv_lhs => rw [← Real.rpow_one (p : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hc0 : 0 < c := by rw [hc]; positivity
  have hc2 : c ≤ 1 / 2 := by
    rw [hc, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

  set η : ℝ := K40 / p with hη
  have hη0 : 0 < η := div_pos hK40 hp0
  have hη1 : η < 1 := (div_lt_one hp0).2 hK
  obtain ⟨G1, hG1, hP1, hf1, hg1, hδ1, hqq1, hsp⟩ :=
    exists_sparse_small_sets_subgraph G hδ η hη0 hη1
  have hμ1 : G1.μ = G.μ := hG1.1
  have hq1 : 0 < G1.quality := (quality_pos_iff G1).2 hδ1
  have hpP1 : p ∉ G1.P := hP1 ▸ hpP
  have finish : ∀ G' : GCDGraph, G'.IsSubgraph G1 → G'.P = insert p G1.P →
      G'.R ⊆ G1.R.erase p → G1.quality ≤ G'.quality →
      ∃ G' : GCDGraph, G'.IsSubgraph G ∧ G'.P = insert p G.P ∧ G'.R ⊆ G.R.erase p ∧
        0 < G'.quality ∧ G.quality ≤ G'.quality := by
    intro G' h1 h2 h3 h4
    exact ⟨G', h1.trans hG1, by rw [h2, hP1], h3.trans (erase_subset_erase p (R_mono hG1)),
      lt_of_lt_of_le hq (hqq1.trans h4), hqq1.trans h4⟩
  have finishR : ∀ k l, G1.quality ≤ (G1.restrictPrime p k l hp hpP1).quality →
      ∃ G' : GCDGraph, G'.IsSubgraph G ∧ G'.P = insert p G.P ∧ G'.R ⊆ G.R.erase p ∧
        0 < G'.quality ∧ G.quality ≤ G'.quality :=
    fun k l h => finish _ (restrictPrime_isSubgraph G1 p k l hp hpP1) rfl
      (R_restrictPrime_subset G1 p k l hp hpP1) h

  rcases lemma122 G1 hδ1 p hp hpP1 hK with ⟨k, l, _, hr⟩ | ⟨k, hVk, hWk⟩
  · apply finishR k l
    have h1 : (1 : ℝ) ≤ 2 ^ (if k ≠ l then 1 else 0) := one_le_pow₀ (by norm_num)
    have h2 : min 1 ((G1.restrictPrime p k l hp hpP1).density / G1.density) *
        ((G1.restrictPrime p k l hp hpP1).quality / G1.quality) ≤
        (G1.restrictPrime p k l hp hpP1).quality / G1.quality :=
      mul_le_of_le_one_left (div_nonneg (quality_nonneg _) hq1.le) (min_le_left _ _)
    exact (one_le_div hq1).1 (by linarith)

  have hpr1 : T0 < (p : ℝ) ^ (1 : ℕ) := by rw [pow_one]; exact hpT'
  rcases lemma113 G1 hδ1 p hp hpP1 1 k le_rfl hpr1 hWk with ⟨l, _, h2q, _⟩ | hbad1
  · exact finishR k l (by linarith)
  rcases lemma114 G1 hδ1 p hp hpP1 1 k le_rfl hpr1 hVk with ⟨l, _, h2q, _⟩ | hbad2
  · exact finishR l k (by linarith)
  obtain ⟨hE1, hV1, hW1⟩ := alt_sh_pos G1 hδ1
  have hcov' := alt_sh_cover G G1 p k hp hpP1 hμ1 hE1 η hVk hWk hsp c hc hbad1 hbad2

  by_cases hGp_good : G1.quality ≤ (alt_sh_plus G1 p k hp hpP1).quality
  · exact finish _ (alt_sh_plus_isSubgraph G1 p k hp hpP1) rfl (alt_sh_plus_R G1 p k hp hpP1)
      hGp_good

  by_cases hA_good : 1 ≤ k ∧ 0 < wsum G1.μ (G1.W.filter (fun w => w.factorization p + 1 = k)) ∧
      G1.quality ≤ (G1.restrictPrime p k (k - 1) hp hpP1).quality
  · exact finishR k (k - 1) hA_good.2.2

  by_cases hB_good : 1 ≤ k ∧ 0 < wsum G1.μ (G1.V.filter (fun v => v.factorization p + 1 = k)) ∧
      G1.quality ≤ (G1.restrictPrime p (k - 1) k hp hpP1).quality
  · exact finishR (k - 1) k hB_good.2.2
  exact alt_sh_contra G1 p k hp hpP1 hpT hp0 hp2 hq1 hE1 hV1 hW1 η hη hη1 hVk hWk c hc hc0 hc2
    hcov' (lt_of_not_ge hGp_good) hA_good hB_good |>.elim

set_option maxRecDepth 100000 in
theorem prop82 (G : GCDGraph) (hδ : 0 < G.density) (hR : ∀ p ∈ G.R, T0 < (p : ℝ))
    (hflat : G.Rflat = ∅) (hsharp : G.Rsharp.Nonempty) :
    ∃ G' : GCDGraph, G'.IsSubgraph G ∧ 0 < G'.density ∧ G.P ⊂ G'.P ∧ G'.P ⊆ G.P ∪ G.R ∧
      G'.R ⊂ G.R ∧ G.quality ≤ G'.quality := by
  classical
  obtain ⟨p, hp⟩ := hsharp
  have hpR : p ∈ G.R := (mem_filter.1 hp).1
  have hpp : p.Prime := G.prime_of_mem_R hpR
  have hpP : p ∉ G.P := G.not_mem_P_of_mem_R hpR
  obtain ⟨G', hG', hP', hR', hq'pos, hqq'⟩ := lemma141 G hδ p hpp hpP (hR p hpR).le
  refine ⟨G', hG', (quality_pos_iff G').1 hq'pos, ?_, ?_, ?_, hqq'⟩
  · rw [hP']; exact ssubset_insert hpP
  · rw [hP']
    intro q hq
    rcases mem_insert.1 hq with rfl | hq
    · exact mem_union_right _ hpR
    · exact mem_union_left _ hq
  · exact lt_of_le_of_lt hR' (erase_ssubset hpR)

end GCDGraph

end DuffinSchaeffer

end

-- ErdosLean.DuffinSchaeffer.Parts.Mertens
section

open Real Finset

namespace DuffinSchaeffer

namespace MertensAux

lemma Iic_eq_range' (n : ℕ) : Iic n = range (n + 1) := by
  ext m; simp

lemma sum_primes_succ (f : ℕ → ℝ) (n : ℕ) :
    ∑ p ∈ (Iic (n + 1)).filter Nat.Prime, f p =
      ∑ p ∈ (Iic n).filter Nat.Prime, f p + if (n + 1).Prime then f (n + 1) else 0 := by
  rw [Iic_eq_range', Iic_eq_range', sum_filter, sum_filter, sum_range_succ]

lemma sum_primes_Ioc_succ (f : ℕ → ℝ) {M n : ℕ} (h : M ≤ n) :
    ∑ p ∈ (Ioc M (n + 1)).filter Nat.Prime, f p =
      ∑ p ∈ (Ioc M n).filter Nat.Prime, f p + if (n + 1).Prime then f (n + 1) else 0 := by
  rw [sum_filter, sum_filter, sum_Ioc_succ_top h]

lemma theta_le (n : ℕ) : ∑ p ∈ (Iic n).filter Nat.Prime, Real.log p ≤ Real.log 4 * n := by
  have h1 : (Iic n).filter Nat.Prime = Nat.primesLE n := by
    rw [Nat.primesLE_eq_filter_range, Iic_eq_range']
  rw [h1, ← Chebyshev.theta_eq_sum_primesLE_log]
  exact Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)

lemma log_factorial_eq (n : ℕ) :
    Real.log (n.factorial : ℝ) = ∑ p ∈ (Iic n).filter Nat.Prime,
      ((n.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    exact mem_filter.2 ⟨mem_Iic.2 ((hp.1.dvd_factorial).1 hp.2.1), hp.1⟩
  · intro p _; simp

lemma div_le_factorization (n p : ℕ) (hp : p.Prime) :
    n / p ≤ n.factorial.factorization p := by
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p n))]
  rcases Nat.lt_or_ge n p with h | h
  · simp [Nat.div_eq_of_lt h]
  · have h1 : 1 ∈ Ico 1 (Nat.log p n + 1) := by
      have := Nat.log_pos hp.one_lt h
      simp only [mem_Ico, le_refl, true_and]
      omega
    have := Finset.single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) h1
    simpa using this

lemma factorization_le_div (n p : ℕ) (hp : p.Prime) :
    ((n.factorial.factorization p : ℕ) : ℝ) ≤ n / ((p : ℝ) - 1) := by
  have h := Nat.sub_one_mul_factorization_factorial hp (n := n)
  have h' : (p - 1) * n.factorial.factorization p ≤ n := by rw [h]; exact Nat.sub_le _ _
  have hc : (((p - 1) * n.factorial.factorization p : ℕ) : ℝ) ≤ n := by exact_mod_cast h'
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  rw [Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one] at hc
  rw [le_div_iff₀ (by linarith)]
  linarith

lemma log_succ_sub_log_le (n : ℕ) (hn : 1 ≤ n) :
    Real.log ((n : ℝ) + 1) - Real.log n ≤ 1 / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have := Real.log_le_sub_one_of_pos (x := ((n : ℝ) + 1) / n) (by positivity)
  rw [Real.log_div (by positivity) hn'.ne'] at this
  have e : ((n : ℝ) + 1) / n - 1 = 1 / n := by field_simp; ring
  linarith

lemma sum_log_div_Icc (n : ℕ) (hn : 1 ≤ n) :
    ∑ m ∈ Icc 2 n, Real.log m / ((m : ℝ) * ((m : ℝ) - 1)) ≤
      1 + Real.log 2 - (Real.log ((n : ℝ) + 1) + 1) / n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num; linarith
  | succ n hn ih =>
    rw [sum_Icc_succ_top (by omega)]
    push_cast
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have e0 : ((n : ℝ) + 1 - 1) = n := by ring
    rw [e0]
    set a := Real.log ((n : ℝ) + 1)
    set b := Real.log ((n : ℝ) + 1 + 1)
    have hk : b - a ≤ 1 / ((n : ℝ) + 1) := by
      have := log_succ_sub_log_le (n + 1) (by omega)
      push_cast at this
      exact this
    have hk2 : (n : ℝ) * (b - a) ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left hk hn'.le
      have h2 : (n : ℝ) * (1 / ((n : ℝ) + 1)) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]; linarith
      linarith
    have e : (a + 1) / n - (b + 1) / ((n : ℝ) + 1) - a / (((n : ℝ) + 1) * n) =
        (1 - n * (b - a)) / (((n : ℝ) + 1) * n) := by
      field_simp; ring
    have hnn : 0 ≤ (1 - n * (b - a)) / (((n : ℝ) + 1) * n) :=
      div_nonneg (by linarith) (by positivity)
    linarith

lemma sum_inv_Icc (n : ℕ) (hn : 1 ≤ n) :
    ∑ m ∈ Icc 2 n, 1 / ((m : ℝ) * ((m : ℝ) - 1)) ≤ 1 - 1 / n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [sum_Icc_succ_top (by omega)]
    push_cast
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have e0 : ((n : ℝ) + 1 - 1) = n := by ring
    rw [e0]
    have e : 1 - 1 / (n : ℝ) + 1 / (((n : ℝ) + 1) * n) = 1 - 1 / ((n : ℝ) + 1) := by
      field_simp; ring
    linarith

lemma log_four_lt_two : Real.log 4 < 2 := by
  have : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_lt_d9
  linarith

end MertensAux

open MertensAux

theorem sum_log_prime_div_le (x : ℝ) (hx : 1 ≤ x) :
    ∑ p ∈ (Iic ⌊x⌋₊).filter Nat.Prime, Real.log p / p ≤ Real.log x + 2 := by
  set n := ⌊x⌋₊ with hn
  have hn1 : 1 ≤ n := Nat.le_floor (by exact_mod_cast hx)
  have hnx : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have key : (n : ℝ) * ∑ p ∈ (Iic n).filter Nat.Prime, Real.log p / p ≤
      Real.log (n.factorial : ℝ) + ∑ p ∈ (Iic n).filter Nat.Prime, Real.log p := by
    rw [log_factorial_eq, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro p hp
    have hpp := (mem_filter.1 hp).2
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have h1 : (n : ℝ) < p * (((n / p : ℕ) : ℝ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ n hpp.pos
    have h2 : ((n / p : ℕ) : ℝ) ≤ ((n.factorial.factorization p : ℕ) : ℝ) := by
      exact_mod_cast div_le_factorization n p hpp
    have h3 : (n : ℝ) / p ≤ ((n.factorial.factorization p : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ hp0]; nlinarith
    calc (n : ℝ) * (Real.log p / p) = ((n : ℝ) / p) * Real.log p := by ring
      _ ≤ (((n.factorial.factorization p : ℕ) : ℝ) + 1) * Real.log p :=
          mul_le_mul_of_nonneg_right h3 hlog
      _ = _ := by ring
  have hfac : Real.log (n.factorial : ℝ) ≤ n * Real.log n := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos n)
    exact_mod_cast Nat.factorial_le_pow n
  have hθ := theta_le n
  have hlogn : Real.log n ≤ Real.log x := Real.log_le_log hnpos hnx
  have h4 := log_four_lt_two
  by_contra hcon
  replace hcon := not_le.mp hcon
  have : (n : ℝ) * (Real.log n + 2) < n * ∑ p ∈ (Iic n).filter Nat.Prime, Real.log p / p :=
    mul_lt_mul_of_pos_left (by linarith) hnpos
  nlinarith

theorem sum_log_prime_div_ge (x : ℝ) (hx : 1 ≤ x) :
    Real.log x - 3 ≤ ∑ p ∈ (Iic ⌊x⌋₊).filter Nat.Prime, Real.log p / p := by
  set n := ⌊x⌋₊ with hn
  have hn1 : 1 ≤ n := Nat.le_floor (by exact_mod_cast hx)
  have hxn : x < n + 1 := Nat.lt_floor_add_one x
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  set S := ∑ p ∈ (Iic n).filter Nat.Prime, Real.log p / p with hS
  set B := ∑ p ∈ (Iic n).filter Nat.Prime, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) with hB
  have key : Real.log (n.factorial : ℝ) ≤ n * (S + B) := by
    rw [log_factorial_eq, hS, hB, ← sum_add_distrib, mul_sum]
    apply sum_le_sum
    intro p hp
    have hpp := (mem_filter.1 hp).2
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
    have hlog : 0 ≤ Real.log p := Real.log_nonneg hp1.le
    have hv := factorization_le_div n p hpp
    have e : (n : ℝ) * (Real.log p / p + Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) =
        (n / ((p : ℝ) - 1)) * Real.log p := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hv hlog
  have hBle : B ≤ 2 - 1 / n := by
    have hsub : (Iic n).filter Nat.Prime ⊆ Icc 2 n := by
      intro p hp
      simp only [mem_filter, mem_Iic] at hp
      simp only [mem_Icc]
      exact ⟨hp.2.two_le, hp.1⟩
    have h1 : B ≤ ∑ m ∈ Icc 2 n, Real.log m / ((m : ℝ) * ((m : ℝ) - 1)) := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro m hm _
      simp only [mem_Icc] at hm
      have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm.1
      apply div_nonneg (Real.log_nonneg (by linarith))
      apply mul_nonneg <;> linarith
    have h2 := sum_log_div_Icc n hn1
    have h3 : 1 / (n : ℝ) ≤ (Real.log ((n : ℝ) + 1) + 1) / n := by
      apply div_le_div_of_nonneg_right _ hnpos.le
      have : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
      linarith
    have h4 := Real.log_two_lt_d9
    linarith
  have hlow : (n : ℝ) * Real.log n - n ≤ Real.log (n.factorial : ℝ) := by
    have h := Real.pow_div_factorial_le_exp (x := (n : ℝ)) hnpos.le n
    have hpos : (0 : ℝ) < (n : ℝ) ^ n / (n.factorial : ℝ) := by
      have : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
      positivity
    have := Real.log_le_log hpos h
    rw [Real.log_exp, Real.log_div (by positivity) (by exact_mod_cast (Nat.factorial_ne_zero n)),
      Real.log_pow] at this
    linarith
  have hSn : Real.log n - 3 + 1 / n ≤ S := by
    have h5 : (n : ℝ) * Real.log n - 3 * n + 1 ≤ n * S := by
      have : (n : ℝ) * (S + B) ≤ n * (S + (2 - 1 / n)) :=
        mul_le_mul_of_nonneg_left (by linarith) hnpos.le
      have e : (n : ℝ) * (S + (2 - 1 / n)) = n * S + 2 * n - 1 := by field_simp; ring
      linarith
    have e : Real.log n - 3 + 1 / n = ((n : ℝ) * Real.log n - 3 * n + 1) / n := by
      field_simp
    rw [e, div_le_iff₀ hnpos]
    linarith
  have hlx : Real.log x ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_le_log (by linarith) hxn.le
  have := log_succ_sub_log_le n hn1
  linarith

theorem sum_inv_prime_Ioc_le (y x : ℝ) (hy : 2 ≤ y) (hyx : y ≤ x) :
    ∑ p ∈ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / p ≤
      Real.log (Real.log x / Real.log y) + 100 / Real.log y := by
  set M := ⌊y⌋₊ with hM
  set N := ⌊x⌋₊ with hN
  have hM2 : 2 ≤ M := Nat.le_floor (by exact_mod_cast hy)
  have hMN : M ≤ N := Nat.floor_le_floor hyx
  have hAup : ∀ n : ℕ, 1 ≤ n →
      ∑ p ∈ (Iic n).filter Nat.Prime, Real.log p / p ≤ Real.log n + 2 := fun n hn => by
    have := sum_log_prime_div_le (n : ℝ) (by exact_mod_cast hn)
    simpa using this
  have hAlo : ∀ n : ℕ, 1 ≤ n →
      Real.log n - 3 ≤ ∑ p ∈ (Iic n).filter Nat.Prime, Real.log p / p := fun n hn => by
    have := sum_log_prime_div_ge (n : ℝ) (by exact_mod_cast hn)
    simpa using this
  have hlogM : 0 < Real.log M := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  set AM := ∑ p ∈ (Iic M).filter Nat.Prime, Real.log p / p with hAM
  have inv : ∀ n : ℕ, M ≤ n →
      ∑ p ∈ (Ioc M n).filter Nat.Prime, (1 : ℝ) / p -
          (∑ p ∈ (Iic n).filter Nat.Prime, Real.log p / p - AM) / Real.log n ≤
        Real.log (Real.log n) - Real.log (Real.log M) +
          (5 - Real.log M) * (1 / Real.log M - 1 / Real.log n) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp [hAM]
    | succ n hn ih =>
      set S := ∑ p ∈ (Ioc M n).filter Nat.Prime, (1 : ℝ) / p with hS
      set A := ∑ p ∈ (Iic n).filter Nat.Prime, Real.log p / p with hA
      have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hn1 : (1 : ℝ) < (n : ℝ) + 1 := by
        have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        linarith
      have hlogn1 : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos hn1
      have hS' := sum_primes_Ioc_succ (fun p : ℕ => (1 : ℝ) / p) hn
      have hA' := sum_primes_succ (fun p : ℕ => Real.log p / p) n
      rw [hS', hA']
      push_cast
      have hrel : S + (if (n + 1).Prime then 1 / ((n : ℝ) + 1) else 0) -
          (A + (if (n + 1).Prime then Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) else 0) - AM) /
            Real.log ((n : ℝ) + 1) = S - (A - AM) / Real.log ((n : ℝ) + 1) := by
        split_ifs
        · field_simp; ring
        · ring
      rw [hrel]
      have hD : A - AM ≤ Real.log n + 5 - Real.log M := by
        have h1 := hAup n (by omega)
        have h2 := hAlo M (by omega)
        linarith
      set d := 1 / Real.log n - 1 / Real.log ((n : ℝ) + 1) with hd
      have hd0 : 0 ≤ d := by
        rw [hd, sub_nonneg]
        apply one_div_le_one_div_of_le hlogn
        exact Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by linarith)
      have hll : Real.log n * d ≤
          Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log n) := by
        have h := Real.one_sub_inv_le_log_of_pos
          (x := Real.log ((n : ℝ) + 1) / Real.log n) (by positivity)
        rw [Real.log_div hlogn1.ne' hlogn.ne', inv_div] at h
        have e : Real.log n * d = 1 - Real.log n / Real.log ((n : ℝ) + 1) := by
          rw [hd]; field_simp
        linarith
      have hDd : (A - AM) * d ≤ (Real.log n + 5 - Real.log M) * d :=
        mul_le_mul_of_nonneg_right hD hd0
      have e1 : S - (A - AM) / Real.log ((n : ℝ) + 1) =
          (S - (A - AM) / Real.log n) + (A - AM) * d := by
        rw [hd]; ring
      have e2 : (Real.log n + 5 - Real.log M) * d = Real.log n * d +
          ((5 - Real.log M) * (1 / Real.log M - 1 / Real.log ((n : ℝ) + 1)) -
            (5 - Real.log M) * (1 / Real.log M - 1 / Real.log n)) := by
        rw [hd]; ring
      rw [e1]
      linarith
  have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hmain := inv N hMN
  have hD : ∑ p ∈ (Iic N).filter Nat.Prime, Real.log p / p - AM ≤
      Real.log N + 5 - Real.log M := by
    have h1 := hAup N (by omega)
    have h2 := hAlo M (by omega)
    linarith
  have hD' : (∑ p ∈ (Iic N).filter Nat.Prime, Real.log p / p - AM) / Real.log N ≤
      1 + (5 - Real.log M) * (1 / Real.log N) := by
    have := div_le_div_of_nonneg_right hD hlogN.le
    have e : (Real.log N + 5 - Real.log M) / Real.log N =
        1 + (5 - Real.log M) * (1 / Real.log N) := by
      field_simp; ring
    linarith
  have eM : Real.log M * (1 / Real.log M) = 1 := by field_simp
  have hSN : ∑ p ∈ (Ioc M N).filter Nat.Prime, (1 : ℝ) / p ≤
      Real.log (Real.log N) - Real.log (Real.log M) + 5 / Real.log M := by
    have e5 : 5 / Real.log M = 5 * (1 / Real.log M) := by ring
    rw [e5]
    nlinarith

  have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hMy : (M : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hyM : y < M + 1 := Nat.lt_floor_add_one y
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hM2r : (2 : ℝ) ≤ M := by exact_mod_cast hM2
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have h1 : Real.log (Real.log N) ≤ Real.log (Real.log x) :=
    Real.log_le_log hlogN (Real.log_le_log hNpos hNx)
  rw [Real.log_div hlogx.ne' hlogy.ne']
  have hmL : Real.log M ≤ Real.log y := Real.log_le_log hMpos hMy
  have hLm : Real.log y - Real.log M ≤ 1 / 2 := by
    have h := Real.log_le_sub_one_of_pos (x := y / M) (by positivity)
    rw [Real.log_div (by linarith) hMpos.ne'] at h
    have h2 : y / M - 1 ≤ 1 / 2 := by
      rw [div_sub_one hMpos.ne', div_le_iff₀ hMpos]; linarith
    linarith
  have hll : Real.log (Real.log y) - Real.log (Real.log M) ≤
      (Real.log y - Real.log M) / Real.log M := by
    have h := Real.log_le_sub_one_of_pos (x := Real.log y / Real.log M) (by positivity)
    rw [Real.log_div hlogy.ne' hlogM.ne', div_sub_one hlogM.ne'] at h
    exact h
  have h3 : (Real.log y - Real.log M) / Real.log M ≤ (1 / 2) / Real.log M :=
    div_le_div_of_nonneg_right hLm hlogM.le
  have h4 : (11 / 2) / Real.log M ≤ 100 / Real.log y := by
    rw [div_le_div_iff₀ hlogM hlogy]
    have hl2 : Real.log 2 ≤ Real.log M := Real.log_le_log (by norm_num) hM2r
    have := Real.log_two_gt_d9
    nlinarith
  have e : (1 / 2) / Real.log M + 5 / Real.log M = (11 / 2) / Real.log M := by ring
  linarith

theorem prod_one_add_inv_prime_le (y x : ℝ) (hy : 2 ≤ y) (hyx : y ≤ x) :
    ∏ p ∈ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, (1 + (1 : ℝ) / p) ≤
      Real.exp (100 / Real.log y) * (Real.log x / Real.log y) := by
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  calc ∏ p ∈ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, (1 + (1 : ℝ) / p)
      ≤ ∏ p ∈ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, Real.exp ((1 : ℝ) / p) := by
        apply prod_le_prod₀
        · intro p _; positivity
        · intro p _
          have := Real.add_one_le_exp ((1 : ℝ) / p)
          linarith
    _ = Real.exp (∑ p ∈ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / p) := by
        rw [Real.exp_sum]
    _ ≤ Real.exp (Real.log (Real.log x / Real.log y) + 100 / Real.log y) :=
        Real.exp_le_exp.mpr (sum_inv_prime_Ioc_le y x hy hyx)
    _ = Real.exp (100 / Real.log y) * (Real.log x / Real.log y) := by
        rw [Real.exp_add, Real.exp_log (by positivity), mul_comm]

theorem prod_inv_one_sub_inv_prime_le : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
    ∏ p ∈ (Iic ⌊x⌋₊).filter Nat.Prime, (1 - (1 : ℝ) / p)⁻¹ ≤ C * Real.log x := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Real.exp (3 / 2 + 100 / Real.log 2) / Real.log 2, by positivity, fun x hx => ?_⟩
  set n := ⌊x⌋₊ with hn
  have hn2 : 2 ≤ n := Nat.le_floor (by exact_mod_cast hx)
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hprod : ∏ p ∈ (Iic n).filter Nat.Prime, (1 - (1 : ℝ) / p)⁻¹ ≤
      Real.exp (∑ p ∈ (Iic n).filter Nat.Prime,
        ((1 : ℝ) / p + 1 / ((p : ℝ) * ((p : ℝ) - 1)))) := by
    rw [Real.exp_sum]
    apply prod_le_prod₀
    · intro p hp
      have hpp := (mem_filter.1 hp).2
      have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
      have : 0 < 1 - (1 : ℝ) / p := by
        rw [sub_pos, div_lt_one (by linarith)]; exact hp1
      positivity
    · intro p hp
      have hpp := (mem_filter.1 hp).2
      have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
      have e : (1 - (1 : ℝ) / p)⁻¹ = ((1 : ℝ) / p + 1 / ((p : ℝ) * ((p : ℝ) - 1))) + 1 := by
        have : (p : ℝ) - 1 ≠ 0 := by linarith
        have : (p : ℝ) ≠ 0 := by linarith
        field_simp; ring
      rw [e]
      exact Real.add_one_le_exp _
  rw [sum_add_distrib] at hprod
  have hsub : (Iic n).filter Nat.Prime ⊆ Icc 2 n := by
    intro p hp
    simp only [mem_filter, mem_Iic] at hp
    simp only [mem_Icc]
    exact ⟨hp.2.two_le, hp.1⟩
  have hB : ∑ p ∈ (Iic n).filter Nat.Prime, 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 := by
    have h1 : ∑ p ∈ (Iic n).filter Nat.Prime, 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤
        ∑ m ∈ Icc 2 n, 1 / ((m : ℝ) * ((m : ℝ) - 1)) := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro m hm _
      simp only [mem_Icc] at hm
      have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm.1
      apply div_nonneg zero_le_one
      apply mul_nonneg <;> linarith
    have h2 := sum_inv_Icc n (by omega)
    have h3 : (0 : ℝ) ≤ 1 / n := by positivity
    linarith
  have hsplit : (Iic n).filter Nat.Prime ⊆ insert 2 ((Ioc 2 n).filter Nat.Prime) := by
    intro p hp
    simp only [mem_filter, mem_Iic] at hp
    simp only [mem_insert, mem_filter, mem_Ioc]
    rcases eq_or_ne p 2 with h | h
    · left; exact h
    · right; exact ⟨⟨lt_of_le_of_ne hp.2.two_le (Ne.symm h), hp.1⟩, hp.2⟩
  have hA : ∑ p ∈ (Iic n).filter Nat.Prime, (1 : ℝ) / p ≤
      1 / 2 + ∑ p ∈ (Ioc 2 n).filter Nat.Prime, (1 : ℝ) / p := by
    have h1 := sum_le_sum_of_subset_of_nonneg hsplit
      (f := fun p : ℕ => (1 : ℝ) / p) (fun p _ _ => by positivity)
    rw [sum_insert (by simp)] at h1
    norm_num at h1 ⊢
    linarith
  have hM2 := sum_inv_prime_Ioc_le 2 x le_rfl hx
  have hfl : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  rw [hfl] at hM2
  have hexp : Real.exp (∑ p ∈ (Iic n).filter Nat.Prime, (1 : ℝ) / p +
      ∑ p ∈ (Iic n).filter Nat.Prime, 1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤
      Real.exp (3 / 2 + 100 / Real.log 2 + Real.log (Real.log x / Real.log 2)) := by
    apply Real.exp_le_exp.mpr
    linarith
  have hR : Real.exp (3 / 2 + 100 / Real.log 2 + Real.log (Real.log x / Real.log 2)) =
      Real.exp (3 / 2 + 100 / Real.log 2) * (Real.log x / Real.log 2) := by
    rw [Real.exp_add, Real.exp_log (by positivity)]
  have e : Real.exp (3 / 2 + 100 / Real.log 2) * (Real.log x / Real.log 2) =
      Real.exp (3 / 2 + 100 / Real.log 2) / Real.log 2 * Real.log x := by ring
  linarith

end DuffinSchaeffer

end

-- ErdosLean.DuffinSchaeffer.Parts.RemoveR
section

open Finset

namespace DuffinSchaeffer

theorem alt84_sum_union_le {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have h0 : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg (fun _ _ => hf _)
  linarith

theorem alt84_esum_le (μ : ℕ → ℝ) (hμ : ∀ n, 0 ≤ μ n) (S : Finset (ℕ × ℕ)) (A B : Finset ℕ)
    (h : S ⊆ A ×ˢ B) : esum μ S ≤ wsum μ A * wsum μ B := by
  unfold esum wsum
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun e _ _ => mul_nonneg (hμ _) (hμ _))

theorem alt84_inv_sq (A : Finset ℕ) (N : ℝ) (hN : 1 ≤ N) (hA : ∀ a ∈ A, N ≤ a) :
    ∑ a ∈ A, ((a : ℝ) ^ 2)⁻¹ ≤ 2 / N := by
  set m := ⌈N⌉₊ with hm
  have hNm : N ≤ m := Nat.le_ceil N
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ m := le_trans hN hNm
    exact_mod_cast this
  have hsub : A ⊆ Ioo (m - 1) (A.sup id + 1) := by
    intro a ha
    rw [Finset.mem_Ioo]
    constructor
    · have : m ≤ a := Nat.ceil_le.2 (hA a ha)
      omega
    · have := Finset.le_sup (f := id) ha
      simp only [id] at this
      omega
  calc ∑ a ∈ A, ((a : ℝ) ^ 2)⁻¹ ≤ ∑ a ∈ Ioo (m - 1) (A.sup id + 1), ((a : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 2 / (((m - 1 : ℕ) : ℝ) + 1) := sum_Ioo_inv_sq_le _ _
    _ = 2 / (m : ℝ) := by rw [Nat.cast_sub hm1]; ring_nf
    _ ≤ 2 / N := by
        apply div_le_div_of_nonneg_left (by norm_num) (by linarith) hNm

theorem alt84_T0_log : Real.log T0 = 2000 * Real.log 10 := by
  unfold T0; rw [Real.log_pow]; push_cast; ring

theorem alt84_log10 : 2 < Real.log 10 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h1 := Real.exp_one_lt_d9
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [this]
  have h0 : 0 < Real.exp 1 := Real.exp_pos 1
  nlinarith

theorem alt84_log51 : Real.log 51 ≤ 4 - 1 / 39 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h1 : Real.exp (4 - 1 / 39) = Real.exp 1 ^ 4 * Real.exp (-(1 / 39)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  rw [h1]
  have h2 : (2.7182818283 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 :=
    pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 4
  have h3 : -(1 / 39 : ℝ) + 1 ≤ Real.exp (-(1 / 39)) := Real.add_one_le_exp _
  have h4 : 0 ≤ Real.exp 1 ^ 4 := by positivity
  nlinarith

theorem alt84_mertens (t : ℝ) (ht : T0 ≤ t) :
    Real.log (Real.log (t ^ (50 : ℕ)) / Real.log (t - 1)) + 100 / Real.log (t - 1) ≤ 4 := by
  have hT : (4 : ℝ) ≤ T0 := by
    unfold T0; exact le_trans (by norm_num) (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 10) (by norm_num))
  have ht4 : 4 ≤ t := le_trans hT ht
  have hl2 := Real.log_two_lt_d9
  have hl20 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl10 := alt84_log10
  have hlogt : 2000 * Real.log 10 ≤ Real.log t := by
    rw [← alt84_T0_log]; exact Real.log_le_log (by unfold T0; positivity) ht
  have hlt1 : Real.log t ≤ Real.log 2 + Real.log (t - 1) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  have hL : 3999 ≤ Real.log (t - 1) := by linarith
  have hLpos : 0 < Real.log (t - 1) := by linarith
  have hratio : Real.log (t ^ (50 : ℕ)) / Real.log (t - 1) ≤ 51 := by
    rw [div_le_iff₀ hLpos, Real.log_pow]
    push_cast
    linarith
  have hratio0 : 0 < Real.log (t ^ (50 : ℕ)) / Real.log (t - 1) := by
    apply div_pos _ hLpos
    rw [Real.log_pow]; push_cast; linarith
  have h1 : Real.log (Real.log (t ^ (50 : ℕ)) / Real.log (t - 1)) ≤ Real.log 51 :=
    Real.log_le_log hratio0 hratio
  have h2 : 100 / Real.log (t - 1) ≤ 100 / 3999 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL
  have h3 := alt84_log51
  have h4 : (100 : ℝ) / 3999 ≤ 1 / 39 := by norm_num
  linarith

theorem alt84_not_dvd (v w p : ℕ) (hv : 0 < v) (hw : 0 < w) (hp : p.Prime)
    (h : v.factorization p = w.factorization p) : ¬ p ∣ coprimePart v w := by
  intro hdvd
  have hv0 : v ≠ 0 := hv.ne'
  have hw0 : w ≠ 0 := hw.ne'
  have hg : (Nat.gcd v w).factorization p = v.factorization p := by
    rw [Nat.factorization_gcd hv0 hw0, Finsupp.inf_apply, h, inf_idem]
  have h1 : (v / Nat.gcd v w).factorization p = 0 := by
    rw [Nat.factorization_div (Nat.gcd_dvd_left v w), Finsupp.tsub_apply, hg, Nat.sub_self]
  have h2 : (w / Nat.gcd v w).factorization p = 0 := by
    rw [Nat.factorization_div (Nat.gcd_dvd_right v w), Finsupp.tsub_apply, hg, h, Nat.sub_self]
  have hvg0 : v / Nat.gcd v w ≠ 0 :=
    (Nat.div_pos (Nat.gcd_le_left w hv) (Nat.gcd_pos_of_pos_left w hv)).ne'
  have hwg0 : w / Nat.gcd v w ≠ 0 :=
    (Nat.div_pos (Nat.gcd_le_right v hw) (Nat.gcd_pos_of_pos_right v hw)).ne'
  unfold coprimePart at hdvd
  rcases (Nat.Prime.dvd_mul hp).1 hdvd with hd | hd
  · rcases (Nat.factorization_eq_zero_iff _ _).1 h1 with h' | h' | h'
    · exact h' hp
    · exact h' hd
    · exact hvg0 h'
  · rcases (Nat.factorization_eq_zero_iff _ _).1 h2 with h' | h' | h'
    · exact h' hp
    · exact h' hd
    · exact hwg0 h'

theorem alt84_coprimePart_ne_zero (v w : ℕ) (hv : 0 < v) (hw : 0 < w) : coprimePart v w ≠ 0 := by
  unfold coprimePart
  apply Nat.mul_ne_zero
  · exact (Nat.div_pos (Nat.gcd_le_left w hv) (Nat.gcd_pos_of_pos_left w hv)).ne'
  · exact (Nat.div_pos (Nat.gcd_le_right v hw) (Nat.gcd_pos_of_pos_right v hw)).ne'

namespace GCDGraph

theorem alt84_sharp_bound (G : GCDGraph) (p : ℕ) (hp : p.Prime) (hs : G.IsSharp p) :
    esum G.μ (G.E.filter (fun e => p ∣ coprimePart e.1 e.2)) ≤
      2 * (K40 / p) * (wsum G.μ G.V * wsum G.μ G.W) := by
  classical
  obtain ⟨k, hVk, hWk⟩ := hs
  have hsub : G.E.filter (fun e => p ∣ coprimePart e.1 e.2) ⊆
      G.E.filter (fun e => e.1.factorization p ≠ k) ∪
        G.E.filter (fun e => e.2.factorization p ≠ k) := by
    intro e he
    obtain ⟨he, hd⟩ := Finset.mem_filter.1 he
    obtain ⟨hv, hw⟩ := Finset.mem_product.1 (G.E_sub he)
    by_contra hc
    simp only [Finset.mem_union, Finset.mem_filter, not_or, not_and, not_not] at hc
    have h1 := hc.1 he
    have h2 := hc.2 he
    exact alt84_not_dvd e.1 e.2 p (G.V_pos _ hv) (G.W_pos _ hw) hp (h1.trans h2.symm) hd
  have hnn : ∀ e : ℕ × ℕ, 0 ≤ G.μ e.1 * G.μ e.2 := fun e => mul_nonneg (G.μ_nonneg _) (G.μ_nonneg _)
  have hA : esum G.μ (G.E.filter (fun e => e.1.factorization p ≠ k)) ≤
      wsum G.μ (G.V.filter (fun v => v.factorization p ≠ k)) * wsum G.μ G.W := by
    apply alt84_esum_le G.μ G.μ_nonneg
    intro e he
    obtain ⟨he, hk⟩ := Finset.mem_filter.1 he
    obtain ⟨hv, hw⟩ := Finset.mem_product.1 (G.E_sub he)
    exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hv, hk⟩, hw⟩
  have hB : esum G.μ (G.E.filter (fun e => e.2.factorization p ≠ k)) ≤
      wsum G.μ G.V * wsum G.μ (G.W.filter (fun w => w.factorization p ≠ k)) := by
    apply alt84_esum_le G.μ G.μ_nonneg
    intro e he
    obtain ⟨he, hk⟩ := Finset.mem_filter.1 he
    obtain ⟨hv, hw⟩ := Finset.mem_product.1 (G.E_sub he)
    exact Finset.mem_product.2 ⟨hv, Finset.mem_filter.2 ⟨hw, hk⟩⟩
  have hV' : wsum G.μ (G.V.filter (fun v => v.factorization p ≠ k)) ≤ K40 / p * wsum G.μ G.V := by
    have := Finset.sum_filter_add_sum_filter_not G.V (fun v => v.factorization p = k) G.μ
    unfold wsum vslice at *
    linarith
  have hW' : wsum G.μ (G.W.filter (fun w => w.factorization p ≠ k)) ≤ K40 / p * wsum G.μ G.W := by
    have := Finset.sum_filter_add_sum_filter_not G.W (fun w => w.factorization p = k) G.μ
    unfold wsum vslice at *
    linarith
  have hV0 : 0 ≤ wsum G.μ G.V := Finset.sum_nonneg (fun _ _ => G.μ_nonneg _)
  have hW0 : 0 ≤ wsum G.μ G.W := Finset.sum_nonneg (fun _ _ => G.μ_nonneg _)
  calc esum G.μ (G.E.filter (fun e => p ∣ coprimePart e.1 e.2))
      ≤ esum G.μ (G.E.filter (fun e => e.1.factorization p ≠ k) ∪
          G.E.filter (fun e => e.2.factorization p ≠ k)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hnn e)
    _ ≤ esum G.μ (G.E.filter (fun e => e.1.factorization p ≠ k)) +
          esum G.μ (G.E.filter (fun e => e.2.factorization p ≠ k)) :=
        alt84_sum_union_le _ _ _ hnn
    _ ≤ K40 / p * wsum G.μ G.V * wsum G.μ G.W + wsum G.μ G.V * (K40 / p * wsum G.μ G.W) := by
        apply add_le_add
        · exact le_trans hA (mul_le_mul_of_nonneg_right hV' hW0)
        · exact le_trans hB (mul_le_mul_of_nonneg_left hW' hV0)
    _ = 2 * (K40 / p) * (wsum G.μ G.V * wsum G.μ G.W) := by ring

theorem lemma84 (G : GCDGraph) (t : ℝ) (ht : T0 ≤ t) (hδ : 0 < G.density)
    (hflat : G.Rflat = ∅) (hδt : (10 / t) ^ (50 : ℕ) ≤ G.density)
    (hE : ∀ e ∈ G.E, 10 ≤ Lsum t e.1 e.2) :
    ∃ G' : GCDGraph, G'.IsSubgraph G ∧ G'.V = G.V ∧ G'.W = G.W ∧ G'.P = G.P ∧ G'.f = G.f ∧
      G'.g = G.g ∧ 0 < G'.quality ∧ G.quality / 2 ≤ G'.quality ∧
      ∀ e ∈ G'.E, 5 ≤ ∑ p ∈ (coprimePart e.1 e.2).primeFactors.filter
        (fun p : ℕ => t ≤ (p : ℝ) ∧ p ∉ G.R), (1 : ℝ) / p := by
  classical
  have hE0 : 0 < esum G.μ G.E := (G.density_pos_iff).1 hδ
  have hV0 := G.wsum_V_pos_of_density_pos hδ
  have hW0 := G.wsum_W_pos_of_density_pos hδ
  have hq0 : 0 < G.quality := (G.quality_pos_iff).2 hδ
  have hT1 : (4 : ℝ) ≤ T0 := by
    unfold T0; exact le_trans (by norm_num) (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 10) (by norm_num))
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  set N : ℝ := t ^ (50 : ℕ) with hN
  have htN : t ≤ N := by
    calc t = t ^ 1 := (pow_one t).symm
      _ ≤ t ^ (50 : ℕ) := pow_le_pow_right₀ ht1 (by norm_num)
  have hN1 : 1 ≤ N := le_trans ht1 htN
  have hN0 : 0 < N := by linarith
  have hsharp : ∀ p ∈ G.R, G.IsSharp p := by
    intro p hp
    have := (Finset.filter_eq_empty_iff.1 hflat) hp
    simpa using this
  have hcp0 : ∀ e ∈ G.E, coprimePart e.1 e.2 ≠ 0 := by
    intro e he
    obtain ⟨hv, hw⟩ := Finset.mem_product.1 (G.E_sub he)
    exact alt84_coprimePart_ne_zero _ _ (G.V_pos _ hv) (G.W_pos _ hw)

  set S : ℕ × ℕ → ℝ := fun e => ∑ p ∈ (coprimePart e.1 e.2).primeFactors.filter
    (fun p => p ∈ G.R ∧ N ≤ (p : ℝ)), (1 : ℝ) / p with hSdef
  have hS0 : ∀ e, 0 ≤ S e := fun e => Finset.sum_nonneg (fun _ _ => by positivity)
  set R' : Finset ℕ := G.R.filter (fun p : ℕ => N ≤ (p : ℝ)) with hR'
  have hSe : ∀ e ∈ G.E, S e = ∑ p ∈ R', if p ∣ coprimePart e.1 e.2 then (1 : ℝ) / p else 0 := by
    intro e he
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors, hR']
    constructor
    · rintro ⟨⟨_, hdvd, _⟩, hR, hNp⟩; exact ⟨⟨hR, hNp⟩, hdvd⟩
    · rintro ⟨⟨hR, hNp⟩, hdvd⟩; exact ⟨⟨G.prime_of_mem_R hR, hdvd, hcp0 e he⟩, hR, hNp⟩
  have hkey : ∑ e ∈ G.E, G.μ e.1 * G.μ e.2 * S e ≤ esum G.μ G.E / 100 := by
    have h1 : ∑ e ∈ G.E, G.μ e.1 * G.μ e.2 * S e =
        ∑ p ∈ R', (1 : ℝ) / p * esum G.μ (G.E.filter (fun e => p ∣ coprimePart e.1 e.2)) := by
      rw [Finset.sum_congr rfl (fun e he => by rw [hSe e he, Finset.mul_sum]), Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      unfold esum
      rw [Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      split_ifs <;> ring
    have h2 : ∀ p ∈ R', (1 : ℝ) / p * esum G.μ (G.E.filter (fun e => p ∣ coprimePart e.1 e.2)) ≤
        2 * K40 * (wsum G.μ G.V * wsum G.μ G.W) * ((p : ℝ) ^ 2)⁻¹ := by
      intro p hp
      have hpR := (Finset.mem_filter.1 hp).1
      have hb := G.alt84_sharp_bound p (G.prime_of_mem_R hpR) (hsharp p hpR)
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (G.prime_of_mem_R hpR).pos
      calc (1 : ℝ) / p * esum G.μ (G.E.filter (fun e => p ∣ coprimePart e.1 e.2))
          ≤ (1 : ℝ) / p * (2 * (K40 / p) * (wsum G.μ G.V * wsum G.μ G.W)) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ = 2 * K40 * (wsum G.μ G.V * wsum G.μ G.W) * ((p : ℝ) ^ 2)⁻¹ := by
            field_simp
    have h3 : ∑ p ∈ R', ((p : ℝ) ^ 2)⁻¹ ≤ 2 / N :=
      alt84_inv_sq R' N hN1 (fun a ha => (Finset.mem_filter.1 ha).2)
    have hK : (0 : ℝ) < K40 := by unfold K40; positivity
    have hVW : 0 < wsum G.μ G.V * wsum G.μ G.W := mul_pos hV0 hW0
    have hEeq : esum G.μ G.E = G.density * (wsum G.μ G.V * wsum G.μ G.W) := by
      unfold density; field_simp
    have hδN : (10 : ℝ) ^ 50 / N ≤ G.density := by
      rw [hN, ← div_pow]; exact hδt
    rw [h1]
    calc ∑ p ∈ R', (1 : ℝ) / p * esum G.μ (G.E.filter (fun e => p ∣ coprimePart e.1 e.2))
        ≤ ∑ p ∈ R', 2 * K40 * (wsum G.μ G.V * wsum G.μ G.W) * ((p : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum h2
      _ = 2 * K40 * (wsum G.μ G.V * wsum G.μ G.W) * ∑ p ∈ R', ((p : ℝ) ^ 2)⁻¹ := by
          rw [Finset.mul_sum]
      _ ≤ 2 * K40 * (wsum G.μ G.V * wsum G.μ G.W) * (2 / N) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ (10 : ℝ) ^ 50 / N * (wsum G.μ G.V * wsum G.μ G.W) / 100 := by
          have hXN : 0 ≤ (wsum G.μ G.V * wsum G.μ G.W) / N := by positivity
          have e1 : 2 * K40 * (wsum G.μ G.V * wsum G.μ G.W) * (2 / N) =
              4 * 10 ^ 40 * ((wsum G.μ G.V * wsum G.μ G.W) / N) := by unfold K40; ring
          have e2 : (10 : ℝ) ^ 50 / N * (wsum G.μ G.V * wsum G.μ G.W) / 100 =
              10 ^ 48 * ((wsum G.μ G.V * wsum G.μ G.W) / N) := by ring
          rw [e1, e2]
          nlinarith
      _ ≤ esum G.μ G.E / 100 := by
          rw [hEeq]
          have := mul_le_mul_of_nonneg_right hδN hVW.le
          linarith
  set E' := G.E.filter (fun e => S e ≤ 1) with hE'
  have hbad : esum G.μ (G.E.filter (fun e => ¬ S e ≤ 1)) ≤ esum G.μ G.E / 100 := by
    calc esum G.μ (G.E.filter (fun e => ¬ S e ≤ 1))
        ≤ ∑ e ∈ G.E.filter (fun e => ¬ S e ≤ 1), G.μ e.1 * G.μ e.2 * S e := by
          unfold esum
          apply Finset.sum_le_sum
          intro e he
          have h1 : 1 ≤ S e := le_of_lt (not_le.1 (Finset.mem_filter.1 he).2)
          have h0 : 0 ≤ G.μ e.1 * G.μ e.2 := mul_nonneg (G.μ_nonneg _) (G.μ_nonneg _)
          nlinarith
      _ ≤ ∑ e ∈ G.E, G.μ e.1 * G.μ e.2 * S e :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun e _ _ => mul_nonneg (mul_nonneg (G.μ_nonneg _) (G.μ_nonneg _)) (hS0 e))
      _ ≤ esum G.μ G.E / 100 := hkey
  have hsplit : esum G.μ E' + esum G.μ (G.E.filter (fun e => ¬ S e ≤ 1)) = esum G.μ G.E :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have hE'ge : 99 / 100 * esum G.μ G.E ≤ esum G.μ E' := by linarith
  have hE'pos : 0 < esum G.μ E' := by linarith
  let G' := G.induce G.V G.W E' (subset_refl _) (subset_refl _) (Finset.filter_subset _ _)
    ((Finset.filter_subset _ _).trans G.E_sub)
  have hq : G'.quality = G.quality * (esum G.μ E' / esum G.μ G.E) ^ 10 := by
    have hd : G'.density = esum G.μ E' / (wsum G.μ G.V * wsum G.μ G.W) := rfl
    have hqf : ∏ p ∈ G'.P, G'.qualityFactor p = ∏ p ∈ G.P, G.qualityFactor p := rfl
    have hVV : wsum G'.μ G'.V = wsum G.μ G.V := rfl
    have hWW : wsum G'.μ G'.W = wsum G.μ G.W := rfl
    unfold quality
    rw [hd, hqf, hVV, hWW]
    unfold density
    rw [div_pow, div_pow, div_pow]
    field_simp
  have hx : 99 / 100 ≤ esum G.μ E' / esum G.μ G.E := by rw [le_div_iff₀ hE0]; linarith
  refine ⟨G', ⟨rfl, subset_refl _, subset_refl _, Finset.filter_subset _ _, subset_refl _,
    fun p _ => ⟨rfl, rfl⟩⟩, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · rw [hq]; positivity
  · rw [hq]
    have h1 : (99 / 100 : ℝ) ^ 10 ≤ (esum G.μ E' / esum G.μ G.E) ^ 10 :=
      pow_le_pow_left₀ (by norm_num) hx 10
    have h2 : (1 / 2 : ℝ) ≤ (99 / 100) ^ 10 := by norm_num
    nlinarith
  · intro e he
    have he' : e ∈ E' := he
    obtain ⟨heE, hS1⟩ := Finset.mem_filter.1 he'
    have hL := hE e heE
    unfold Lsum at hL
    set A := (coprimePart e.1 e.2).primeFactors with hA
    have hsplit2 := Finset.sum_filter_add_sum_filter_not (A.filter (fun p : ℕ => t ≤ (p : ℝ)))
      (fun p => p ∉ G.R) (fun p : ℕ => (1 : ℝ) / p)
    rw [Finset.filter_filter, Finset.filter_filter] at hsplit2
    have hsub : A.filter (fun p : ℕ => t ≤ (p : ℝ) ∧ ¬ p ∉ G.R) ⊆
        A.filter (fun p : ℕ => t ≤ (p : ℝ) ∧ (p : ℝ) < N) ∪
          A.filter (fun p => p ∈ G.R ∧ N ≤ (p : ℝ)) := by
      intro p hp
      obtain ⟨hpA, htp, hpR⟩ := Finset.mem_filter.1 hp
      rw [not_not] at hpR
      rcases lt_or_ge (p : ℝ) N with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hpA, htp, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hpA, hpR, h⟩)
    have hnn : ∀ p : ℕ, (0 : ℝ) ≤ 1 / p := fun p => by positivity
    have hX : ∑ p ∈ A.filter (fun p : ℕ => t ≤ (p : ℝ) ∧ (p : ℝ) < N), (1 : ℝ) / p ≤ 4 := by
      have hsub2 : A.filter (fun p : ℕ => t ≤ (p : ℝ) ∧ (p : ℝ) < N) ⊆
          (Ioc ⌊t - 1⌋₊ ⌊N⌋₊).filter Nat.Prime := by
        intro p hp
        obtain ⟨hpA, htp, hpN⟩ := Finset.mem_filter.1 hp
        refine Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨?_, ?_⟩, Nat.prime_of_mem_primeFactors hpA⟩
        · rw [Nat.floor_lt (by linarith)]; linarith
        · exact Nat.le_floor hpN.le
      calc ∑ p ∈ A.filter (fun p : ℕ => t ≤ (p : ℝ) ∧ (p : ℝ) < N), (1 : ℝ) / p
          ≤ ∑ p ∈ (Ioc ⌊t - 1⌋₊ ⌊N⌋₊).filter Nat.Prime, (1 : ℝ) / p :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun p _ _ => hnn p)
        _ ≤ Real.log (Real.log N / Real.log (t - 1)) + 100 / Real.log (t - 1) :=
            sum_inv_prime_Ioc_le (t - 1) N (by linarith) (by linarith)
        _ ≤ 4 := alt84_mertens t ht
    have hY : ∑ p ∈ A.filter (fun p : ℕ => t ≤ (p : ℝ) ∧ ¬ p ∉ G.R), (1 : ℝ) / p ≤ 4 + 1 := by
      calc ∑ p ∈ A.filter (fun p : ℕ => t ≤ (p : ℝ) ∧ ¬ p ∉ G.R), (1 : ℝ) / p
          ≤ ∑ p ∈ A.filter (fun p : ℕ => t ≤ (p : ℝ) ∧ (p : ℝ) < N) ∪
              A.filter (fun p => p ∈ G.R ∧ N ≤ (p : ℝ)), (1 : ℝ) / p :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hnn p)
        _ ≤ ∑ p ∈ A.filter (fun p : ℕ => t ≤ (p : ℝ) ∧ (p : ℝ) < N), (1 : ℝ) / p +
              ∑ p ∈ A.filter (fun p => p ∈ G.R ∧ N ≤ (p : ℝ)), (1 : ℝ) / p :=
            alt84_sum_union_le _ _ _ hnn
        _ ≤ 4 + 1 := add_le_add hX hS1
    linarith

end GCDGraph

end DuffinSchaeffer

end

-- ErdosLean.DuffinSchaeffer.Parts.GoodSubgraph
section

open Finset

namespace DuffinSchaeffer

theorem alt71_extract {δ q δ' q' X : ℝ} (hδ : 0 < δ) (hq : 0 < q) (hq' : 0 ≤ q')
    (h : X ≤ min 1 (δ' / δ) * (q' / q)) : X * q ≤ q' ∧ X * (δ * q) ≤ δ' * q' := by
  have hr : 0 ≤ q' / q := div_nonneg hq' hq.le
  have h1 : X ≤ q' / q := by
    refine le_trans h ?_
    have := min_le_left 1 (δ' / δ)
    calc min 1 (δ' / δ) * (q' / q) ≤ 1 * (q' / q) := mul_le_mul_of_nonneg_right this hr
      _ = q' / q := one_mul _
  have h2 : X ≤ δ' / δ * (q' / q) :=
    le_trans h (mul_le_mul_of_nonneg_right (min_le_right _ _) hr)
  constructor
  · rwa [le_div_iff₀ hq] at h1
  · rw [div_mul_div_comm, le_div_iff₀ (mul_pos hδ hq)] at h2
    exact h2

theorem alt71_prod_fact (P : Finset ℕ) (f : ℕ → ℕ) (hP : ∀ p ∈ P, p.Prime) (q : ℕ) :
    (∏ p ∈ P, p ^ f p).factorization q = if q ∈ P then f q else 0 := by
  classical
  rw [Nat.factorization_prod (fun p hp => pow_ne_zero _ (hP p hp).ne_zero),
    Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (g := fun p => if p = q then f p else 0)]
  · exact Finset.sum_ite_eq' P q f
  · intro p hp
    rw [Nat.factorization_pow, (hP p hp).factorization, Finsupp.smul_apply,
      Finsupp.single_apply]
    split_ifs <;> simp

theorem alt71_prod_dvd (P : Finset ℕ) (f : ℕ → ℕ) (hP : ∀ p ∈ P, p.Prime) (v : ℕ) (hv : v ≠ 0)
    (hd : ∀ p ∈ P, p ^ f p ∣ v) : (∏ p ∈ P, p ^ f p) ∣ v := by
  classical
  have h0 : (∏ p ∈ P, p ^ f p) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun p hp => pow_ne_zero _ (hP p hp).ne_zero)
  rw [← Nat.factorization_le_iff_dvd h0 hv, Finsupp.le_def]
  intro q
  rw [alt71_prod_fact P f hP q]
  split_ifs with hq
  · exact ((hP q hq).pow_dvd_iff_le_factorization hv).1 (hd q hq)
  · exact Nat.zero_le _

theorem alt71_div_fact (P : Finset ℕ) (f : ℕ → ℕ) (hP : ∀ p ∈ P, p.Prime) (v : ℕ) (hv : v ≠ 0)
    (hd : ∀ p ∈ P, p ^ f p ∣ v) (q : ℕ) :
    (v / ∏ p ∈ P, p ^ f p).factorization q = v.factorization q - (if q ∈ P then f q else 0) := by
  rw [Nat.factorization_div (alt71_prod_dvd P f hP v hv hd), Finsupp.tsub_apply,
    alt71_prod_fact P f hP q]

theorem alt71_div_pos (P : Finset ℕ) (f : ℕ → ℕ) (hP : ∀ p ∈ P, p.Prime) (v : ℕ) (hv : 0 < v)
    (hd : ∀ p ∈ P, p ^ f p ∣ v) : 0 < v / ∏ p ∈ P, p ^ f p := by
  have h0 : 0 < (∏ p ∈ P, p ^ f p) :=
    Finset.prod_pos (fun p hp => pow_pos (hP p hp).pos _)
  exact Nat.div_pos (Nat.le_of_dvd hv (alt71_prod_dvd P f hP v hv.ne' hd)) h0

theorem alt71_not_dvd (v w p : ℕ) (hv : 0 < v) (hw : 0 < w) (hp : p.Prime)
    (h : v.factorization p = w.factorization p) : ¬ p ∣ coprimePart v w := by
  intro hdvd
  have hv0 : v ≠ 0 := hv.ne'
  have hw0 : w ≠ 0 := hw.ne'
  have hg : (Nat.gcd v w).factorization p = v.factorization p := by
    rw [Nat.factorization_gcd hv0 hw0, Finsupp.inf_apply, h, inf_idem]
  have h1 : (v / Nat.gcd v w).factorization p = 0 := by
    rw [Nat.factorization_div (Nat.gcd_dvd_left v w), Finsupp.tsub_apply, hg, Nat.sub_self]
  have h2 : (w / Nat.gcd v w).factorization p = 0 := by
    rw [Nat.factorization_div (Nat.gcd_dvd_right v w), Finsupp.tsub_apply, hg, h, Nat.sub_self]
  have hvg0 : v / Nat.gcd v w ≠ 0 :=
    (Nat.div_pos (Nat.gcd_le_left w hv) (Nat.gcd_pos_of_pos_left w hv)).ne'
  have hwg0 : w / Nat.gcd v w ≠ 0 :=
    (Nat.div_pos (Nat.gcd_le_right v hw) (Nat.gcd_pos_of_pos_right v hw)).ne'
  unfold coprimePart at hdvd
  rcases (Nat.Prime.dvd_mul hp).1 hdvd with hd | hd
  · rcases (Nat.factorization_eq_zero_iff _ _).1 h1 with h' | h' | h'
    · exact h' hp
    · exact h' hd
    · exact hvg0 h'
  · rcases (Nat.factorization_eq_zero_iff _ _).1 h2 with h' | h' | h'
    · exact h' hp
    · exact h' hd
    · exact hwg0 h'

theorem alt71_dvd_cp (v w p : ℕ) (hv : 0 < v) (hw : 0 < w)
    (h : v.factorization p ≠ w.factorization p) : p ∣ coprimePart v w := by
  have hv0 : v ≠ 0 := hv.ne'
  have hw0 : w ≠ 0 := hw.ne'
  have hg : (Nat.gcd v w).factorization p = min (v.factorization p) (w.factorization p) := by
    rw [Nat.factorization_gcd hv0 hw0, Finsupp.inf_apply]
  unfold coprimePart
  rcases lt_or_gt_of_ne h with hlt | hlt
  · apply dvd_mul_of_dvd_right
    apply Nat.dvd_of_factorization_pos
    rw [Nat.factorization_div (Nat.gcd_dvd_right v w), Finsupp.tsub_apply, hg]
    omega
  · apply dvd_mul_of_dvd_left
    apply Nat.dvd_of_factorization_pos
    rw [Nat.factorization_div (Nat.gcd_dvd_left v w), Finsupp.tsub_apply, hg]
    omega

theorem alt71_coprimePart_ne_zero (v w : ℕ) (hv : 0 < v) (hw : 0 < w) :
    coprimePart v w ≠ 0 := by
  unfold coprimePart
  apply Nat.mul_ne_zero
  · exact (Nat.div_pos (Nat.gcd_le_left w hv) (Nat.gcd_pos_of_pos_left w hv)).ne'
  · exact (Nat.div_pos (Nat.gcd_le_right v hw) (Nat.gcd_pos_of_pos_right v hw)).ne'

set_option maxRecDepth 100000 in
theorem alt71_N_le (t : ℝ) (ht : T0 < t) (N : ℕ) (h : (2 : ℝ) ^ N < t ^ (50 : ℕ)) :
    (N : ℝ) ≤ t := by
  have hT : (30000 : ℝ) ≤ T0 := by
    unfold T0
    calc (30000 : ℝ) ≤ 10 ^ 5 := by norm_num
      _ ≤ 10 ^ 2000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have ht0 : 0 < t := by linarith
  by_contra hN
  push Not at hN
  have hl := Real.log_lt_log (by positivity) h
  rw [Real.log_pow, Real.log_pow] at hl
  have hl2 := Real.log_two_gt_d9
  have hs : Real.log t = 2 * Real.log (Real.sqrt t) := by
    rw [Real.log_sqrt ht0.le]; ring
  have hsq0 : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
  have hs1 := Real.log_le_sub_one_of_pos hsq0
  have hss : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
  have hN2 : t * Real.log 2 < (N : ℝ) * Real.log 2 :=
    mul_lt_mul_of_pos_right hN (Real.log_pos (by norm_num))
  push_cast at hl

  have key : Real.sqrt t * Real.sqrt t * 0.69 < 100 * Real.sqrt t := by nlinarith
  have hsqt : Real.sqrt t < 145 := by nlinarith
  nlinarith

namespace GCDGraph

theorem alt71_newUnequal_le {H2 H1 H : GCDGraph} (h21 : H2.IsSubgraph H1) :
    newUnequal H2 H ≤ newUnequal H2 H1 + newUnequal H1 H := by
  classical
  unfold newUnequal
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union] at hp ⊢
  obtain ⟨⟨hp2, hpH⟩, hne⟩ := hp
  by_cases hp1 : p ∈ H1.P
  · right
    obtain ⟨hf, hg⟩ := h21.2.2.2.2.2 p hp1
    refine ⟨⟨hp1, hpH⟩, ?_⟩
    rwa [← hf, ← hg]
  · left
    exact ⟨⟨hp2, hp1⟩, hne⟩

theorem alt71_newUnequal_self (H : GCDGraph) : newUnequal H H = 0 := by
  unfold newUnequal
  simp

theorem alt71_sharp_of_flat (H : GCDGraph) (hflat : H.Rflat = ∅) (p : ℕ) (hp : p ∈ H.R) :
    p ∈ H.Rsharp := by
  classical
  have := (Finset.filter_eq_empty_iff.1 hflat) hp
  unfold Rsharp
  exact Finset.mem_filter.2 ⟨hp, by simpa using this⟩

set_option maxRecDepth 100000 in
theorem alt71_iterate : ∀ n : ℕ, ∀ H : GCDGraph, H.R.card = n → 0 < H.density →
    (∀ p ∈ H.R, T0 < (p : ℝ)) →
    ∃ H' : GCDGraph, H'.IsSubgraph H ∧ 0 < H'.density ∧ H'.R = ∅ ∧
      H.quality ≤ H'.quality ∧ H'.P ⊆ H.P ∪ H.R := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro H hn hδ hR
  by_cases h0 : H.R = ∅
  · exact ⟨H, IsSubgraph.refl H, hδ, h0, le_rfl, Finset.subset_union_left⟩
  have hne : H.R.Nonempty := Finset.nonempty_iff_ne_empty.2 h0
  obtain ⟨H1, hs1, hδ1, -, hPR1, hR1, hq1⟩ : ∃ H1 : GCDGraph, H1.IsSubgraph H ∧
      0 < H1.density ∧ H.P ⊂ H1.P ∧ H1.P ⊆ H.P ∪ H.R ∧ H1.R ⊂ H.R ∧
      H.quality ≤ H1.quality := by
    by_cases hf : H.Rflat.Nonempty
    · obtain ⟨H1, a, b, c, d, e, f⟩ := prop81 H hδ hR hf
      refine ⟨H1, a, b, c, d, e, ?_⟩
      have hq0 := (H.quality_pos_iff).2 hδ
      have hq1 := H1.quality_nonneg
      have := (alt71_extract hδ hq0 hq1 f).1
      have h2 : (1 : ℝ) ≤ 2 ^ newUnequal H1 H := one_le_pow₀ (by norm_num)
      nlinarith
    · have hflat : H.Rflat = ∅ := Finset.not_nonempty_iff_eq_empty.1 hf
      have hsharp : H.Rsharp.Nonempty := by
        obtain ⟨p, hp⟩ := hne
        exact ⟨p, alt71_sharp_of_flat H hflat p hp⟩
      obtain ⟨H1, a, b, c, d, e, f⟩ := prop82 H hδ hR hflat hsharp
      exact ⟨H1, a, b, c, d, e, f⟩
  have hR1' : ∀ p ∈ H1.R, T0 < (p : ℝ) := fun p hp => hR p (hR1.subset hp)
  obtain ⟨H2, hs2, hδ2, hR2, hq2, hP2⟩ :=
    ih H1.R.card (hn ▸ Finset.card_lt_card hR1) H1 rfl hδ1 hR1'
  refine ⟨H2, hs2.trans hs1, hδ2, hR2, hq1.trans hq2, ?_⟩
  intro p hp
  rcases Finset.mem_union.1 (hP2 hp) with h | h
  · exact hPR1 h
  · exact Finset.mem_union_right _ (hR1.subset h)

set_option maxRecDepth 100000 in
theorem alt71_stage2 : ∀ n : ℕ, ∀ H : GCDGraph, H.R.card = n → 0 < H.density →
    (∀ p ∈ H.R, T0 < (p : ℝ)) →
    ∃ H' : GCDGraph, H'.IsSubgraph H ∧ 0 < H'.density ∧ H'.Rflat = ∅ ∧
      (2 : ℝ) ^ (newUnequal H' H) * H.quality ≤ H'.quality ∧
      (2 : ℝ) ^ (newUnequal H' H) * (H.density * H.quality) ≤ H'.density * H'.quality := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro H hn hδ hR
  have hq0 := (H.quality_pos_iff).2 hδ
  by_cases hf : H.Rflat.Nonempty
  · obtain ⟨H1, hs1, hδ1, -, -, hR1, h81⟩ := prop81 H hδ hR hf
    have hq1 := H1.quality_nonneg
    obtain ⟨e1, e2⟩ := alt71_extract hδ hq0 hq1 h81
    have hR1' : ∀ p ∈ H1.R, T0 < (p : ℝ) := fun p hp => hR p (hR1.subset hp)
    obtain ⟨H2, hs2, hδ2, hflat2, f1, f2⟩ :=
      ih H1.R.card (hn ▸ Finset.card_lt_card hR1) H1 rfl hδ1 hR1'
    refine ⟨H2, hs2.trans hs1, hδ2, hflat2, ?_, ?_⟩
    · have hle := alt71_newUnequal_le (H := H) hs2
      have hp : (2 : ℝ) ^ (newUnequal H2 H) ≤ 2 ^ (newUnequal H2 H1 + newUnequal H1 H) :=
        pow_le_pow_right₀ (by norm_num) hle
      rw [pow_add] at hp
      have hA : (0 : ℝ) ≤ 2 ^ newUnequal H2 H1 := by positivity
      calc (2 : ℝ) ^ (newUnequal H2 H) * H.quality
          ≤ 2 ^ newUnequal H2 H1 * 2 ^ newUnequal H1 H * H.quality :=
            mul_le_mul_of_nonneg_right hp hq0.le
        _ = 2 ^ newUnequal H2 H1 * (2 ^ newUnequal H1 H * H.quality) := by ring
        _ ≤ 2 ^ newUnequal H2 H1 * H1.quality := mul_le_mul_of_nonneg_left e1 hA
        _ ≤ H2.quality := f1
    · have hle := alt71_newUnequal_le (H := H) hs2
      have hp : (2 : ℝ) ^ (newUnequal H2 H) ≤ 2 ^ (newUnequal H2 H1 + newUnequal H1 H) :=
        pow_le_pow_right₀ (by norm_num) hle
      rw [pow_add] at hp
      have hA : (0 : ℝ) ≤ 2 ^ newUnequal H2 H1 := by positivity
      have hdq : 0 ≤ H.density * H.quality := (mul_pos hδ hq0).le
      calc (2 : ℝ) ^ (newUnequal H2 H) * (H.density * H.quality)
          ≤ 2 ^ newUnequal H2 H1 * 2 ^ newUnequal H1 H * (H.density * H.quality) :=
            mul_le_mul_of_nonneg_right hp hdq
        _ = 2 ^ newUnequal H2 H1 * (2 ^ newUnequal H1 H * (H.density * H.quality)) := by ring
        _ ≤ 2 ^ newUnequal H2 H1 * (H1.density * H1.quality) :=
            mul_le_mul_of_nonneg_left e2 hA
        _ ≤ H2.density * H2.quality := f2
  · have hflat : H.Rflat = ∅ := Finset.not_nonempty_iff_eq_empty.1 hf
    refine ⟨H, IsSubgraph.refl H, hδ, hflat, ?_, ?_⟩ <;>
      simp [alt71_newUnequal_self]

theorem alt71_final (F G2 : GCDGraph) (hs : F.IsSubgraph G2) (hPF : F.P ⊆ G2.P ∪ G2.R)
    (t : ℝ) (ht : 0 < t)
    (hcount : (((G2.P.filter (fun p => G2.f p ≠ G2.g p ∧ t ≤ (p : ℝ))).card : ℕ) : ℝ) ≤ t)
    (e : ℕ × ℕ) (he : e ∈ F.E)
    (h5 : 5 ≤ ∑ p ∈ (coprimePart e.1 e.2).primeFactors.filter
        (fun p : ℕ => t ≤ (p : ℝ) ∧ p ∉ G2.R), (1 : ℝ) / p) :
    4 ≤ Lsum t (e.1 / F.aProd) (e.2 / F.bProd) := by
  classical
  obtain ⟨hv, hw⟩ := Finset.mem_product.1 (F.E_sub he)
  have hv0 := F.V_pos _ hv
  have hw0 := F.W_pos _ hw
  have hdV : ∀ p ∈ F.P, p ^ F.f p ∣ e.1 := fun p hp => F.dvd_V p hp _ hv
  have hdW : ∀ p ∈ F.P, p ^ F.g p ∣ e.2 := fun p hp => F.dvd_W p hp _ hw
  have hva := alt71_div_pos F.P F.f F.P_prime e.1 hv0 hdV
  have hwb := alt71_div_pos F.P F.g F.P_prime e.2 hw0 hdW
  set B := (coprimePart e.1 e.2).primeFactors.filter (fun p : ℕ => t ≤ (p : ℝ) ∧ p ∉ G2.R)
  set Pd := G2.P.filter (fun p => G2.f p ≠ G2.g p ∧ t ≤ (p : ℝ))
  have hsplit := Finset.sum_filter_add_sum_filter_not B (fun p => p ∈ Pd) (fun p : ℕ => (1 : ℝ) / p)
  have h1 : ∑ p ∈ B.filter (fun p => p ∈ Pd), (1 : ℝ) / p ≤ 1 := by
    calc ∑ p ∈ B.filter (fun p => p ∈ Pd), (1 : ℝ) / p ≤ ∑ p ∈ Pd, (1 : ℝ) / p := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp; exact (Finset.mem_filter.1 hp).2
          · intro p _ _; positivity
      _ ≤ ∑ p ∈ Pd, (1 : ℝ) / t := by
          apply Finset.sum_le_sum
          intro p hp
          have := (Finset.mem_filter.1 hp).2.2
          exact one_div_le_one_div_of_le ht this
      _ = (Pd.card : ℝ) / t := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 1 := by rw [div_le_one ht]; exact hcount
  have h2 : ∑ p ∈ B.filter (fun p => p ∉ Pd), (1 : ℝ) / p ≤ Lsum t (e.1 / F.aProd) (e.2 / F.bProd) := by
    unfold Lsum
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hpB, hpPd⟩ := Finset.mem_filter.1 hp
      obtain ⟨hpA, htp, hpR⟩ := Finset.mem_filter.1 hpB
      have hpp := Nat.prime_of_mem_primeFactors hpA
      have hpd := Nat.dvd_of_mem_primeFactors hpA
      have hne : e.1.factorization p ≠ e.2.factorization p := fun h =>
        alt71_not_dvd e.1 e.2 p hv0 hw0 hpp h hpd
      have hfa := alt71_div_fact F.P F.f F.P_prime e.1 hv0.ne' hdV p
      have hfb := alt71_div_fact F.P F.g F.P_prime e.2 hw0.ne' hdW p
      have hne' : (e.1 / F.aProd).factorization p ≠ (e.2 / F.bProd).factorization p := by
        unfold aProd bProd
        rw [hfa, hfb]
        by_cases hpF : p ∈ F.P
        · have hp2 : p ∈ G2.P := by
            rcases Finset.mem_union.1 (hPF hpF) with h | h
            · exact h
            · exact absurd h hpR
          have hfg2 : G2.f p = G2.g p := by
            by_contra h
            exact hpPd (Finset.mem_filter.2 ⟨hp2, h, htp⟩)
          obtain ⟨hff, hgg⟩ := hs.2.2.2.2.2 p hp2
          have hfg : F.f p = F.g p := by rw [hff, hgg, hfg2]
          have hgcd := F.gcd_E p hpF e he
          rw [Nat.factorization_gcd hv0.ne' hw0.ne', Finsupp.inf_apply] at hgcd
          simp only [hpF, ite_true]
          rw [← hfg]
          rw [← hfg] at hgcd
          have hmin : min (F.f p) (F.f p) = F.f p := min_self _
          rw [hmin] at hgcd
          change min (e.1.factorization p) (e.2.factorization p) = F.f p at hgcd
          omega
        · simp only [hpF, ite_false, Nat.sub_zero]
          exact hne
      refine Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hpp, ?_, ?_⟩, htp⟩
      · exact alt71_dvd_cp _ _ p hva hwb hne'
      · exact alt71_coprimePart_ne_zero _ _ hva hwb
    · intro p _ _; positivity
  linarith

set_option maxRecDepth 100000 in
theorem prop71 : ∃ c : ℝ, 0 < c ∧ ∀ (G : GCDGraph) (t : ℝ), G.P = ∅ → 0 < G.density →
    (∀ e ∈ G.E, 10 ≤ Lsum t e.1 e.2) → 10 * G.density ^ (-(1 : ℝ) / 50) ≤ t → T0 < t →
    ∃ G' : GCDGraph, G'.IsSubgraph G ∧ 0 < G'.density ∧ G'.R = ∅ ∧ G'.HighDegree ∧
      (c * G.density * t ^ (50 : ℕ) * G.quality ≤ G'.quality ∨
        (c * G.quality ≤ G'.quality ∧
          ∀ e ∈ G'.E, 4 ≤ Lsum t (e.1 / G'.aProd) (e.2 / G'.bProd))) := by
  obtain ⟨K, hK, hKdef⟩ : ∃ K : ℝ, 0 < K ∧ 1 / (10 : ℝ) ^ ((10 : ℕ) ^ 3000) = 1 / K :=
    ⟨_, pow_pos (by norm_num) _, rfl⟩
  refine ⟨1 / (2 * 10 ^ 50 * K), by positivity, ?_⟩
  intro G t hP hδ hL _ hT
  have hq := (G.quality_pos_iff).2 hδ
  have hT1 : (1 : ℝ) ≤ T0 := by unfold T0; exact one_le_pow₀ (by norm_num)
  have ht0 : 0 < t := by linarith

  obtain ⟨G1, hs1, hδ1, hP1, hR1, h83⟩ := prop83 G hP hδ
  rw [hKdef] at h83
  clear hKdef
  obtain ⟨e1, e1'⟩ := alt71_extract hδ hq G1.quality_nonneg h83
  have hq1 : 0 < G1.quality := (G1.quality_pos_iff).2 hδ1

  obtain ⟨G2, hs2, hδ2, hflat2, hq2, hdq2⟩ := alt71_stage2 _ G1 rfl hδ1 hR1
  set N := newUnequal G2 G1 with hNdef
  have hs2' : G2.IsSubgraph G := hs2.trans hs1
  have hRG2 : ∀ p ∈ G2.R, T0 < (p : ℝ) := fun p hp => hR1 p (R_mono hs2 hp)
  have hq2pos : 0 < G2.quality := (G2.quality_pos_iff).2 hδ2
  have h2N : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
  have F1 : G.quality ≤ K * G1.quality := by
    have := mul_le_mul_of_nonneg_left e1 hK.le
    rwa [← mul_assoc, mul_one_div_cancel hK.ne', one_mul] at this
  have F1' : G.density * G.quality ≤ K * (G1.density * G1.quality) := by
    have := mul_le_mul_of_nonneg_left e1' hK.le
    rwa [← mul_assoc, mul_one_div_cancel hK.ne', one_mul] at this
  have hq12 : G1.quality ≤ G2.quality := le_trans (le_mul_of_one_le_left hq1.le h2N) hq2
  have hGq2 : G.quality ≤ K * G2.quality :=
    le_trans F1 (mul_le_mul_of_nonneg_left hq12 hK.le)
  set A := (t / 10) ^ (50 : ℕ) with hA
  have hApos : 0 < A := by positivity
  by_cases hcase : A * G.density * G.quality ≤ K * G2.quality
  ·
    obtain ⟨G3, hs3, hδ3, hR3, hq3, -⟩ := alt71_iterate _ G2 rfl hδ2 hRG2
    obtain ⟨G4, hs4, -, -, -, hδ4, -, hq4, hHD⟩ := exists_highDegree_subgraph G3 hδ3
    refine ⟨G4, hs4.trans (hs3.trans hs2'), hδ4, ?_, hHD, Or.inl ?_⟩
    · exact Finset.subset_empty.1 (hR3 ▸ R_mono hs4)
    · have h1 : 1 / (2 * 10 ^ 50 * K) * G.density * t ^ (50 : ℕ) * G.quality =
          A * G.density * G.quality / K / 2 := by
        rw [hA, div_pow]; field_simp
      rw [h1]
      have h2 : A * G.density * G.quality / K ≤ G2.quality := by
        rw [div_le_iff₀ hK]; linarith
      have h3 : 0 ≤ A * G.density * G.quality / K :=
        div_nonneg (mul_pos (mul_pos hApos hδ) hq).le hK.le
      linarith
  ·
    push Not at hcase
    have hdq12 : G1.density * G1.quality ≤ G2.density * G2.quality :=
      le_trans (le_mul_of_one_le_left (mul_pos hδ1 hq1).le h2N) hdq2
    have hδq : 0 < G.density * G.quality := mul_pos hδ hq

    have hδ2t : (10 / t) ^ (50 : ℕ) ≤ G2.density := by
      have h1 : G.density * G.quality ≤ K * (G2.density * G2.quality) :=
        le_trans F1' (mul_le_mul_of_nonneg_left hdq12 hK.le)
      have h2 : K * (G2.density * G2.quality) < G2.density * (A * G.density * G.quality) := by
        have := mul_lt_mul_of_pos_left hcase hδ2
        have e : K * (G2.density * G2.quality) = G2.density * (K * G2.quality) := by ring
        rw [e]; exact this
      have h3 : 1 < G2.density * A := by
        have h' : 1 * (G.density * G.quality) < (G2.density * A) * (G.density * G.quality) := by
          have e : G2.density * (A * G.density * G.quality) =
              (G2.density * A) * (G.density * G.quality) := by ring
          rw [one_mul, ← e]; exact lt_of_le_of_lt h1 h2
        exact lt_of_mul_lt_mul_right h' hδq.le
      have h4 : (10 / t) ^ (50 : ℕ) * A = 1 := by
        rw [hA, ← mul_pow]; field_simp
      have h5 : (10 / t) ^ (50 : ℕ) = 1 / A := eq_one_div_of_mul_eq_one_left h4
      rw [h5, div_le_iff₀ hApos]
      linarith

    have hN : (2 : ℝ) ^ N < t ^ (50 : ℕ) := by
      have h2N0 : (0 : ℝ) ≤ 2 ^ N := by positivity
      have h1 : 2 ^ N * G.quality ≤ K * G2.quality := by
        calc 2 ^ N * G.quality ≤ 2 ^ N * (K * G1.quality) := mul_le_mul_of_nonneg_left F1 h2N0
          _ = K * (2 ^ N * G1.quality) := by ring
          _ ≤ K * G2.quality := mul_le_mul_of_nonneg_left hq2 hK.le
      have hδ1' : G.density ≤ 1 := G.density_le_one
      have hAt : A ≤ t ^ (50 : ℕ) := by
        rw [hA, div_pow]
        exact div_le_self (by positivity) (one_le_pow₀ (by norm_num))
      have h2 : 2 ^ N * G.quality < A * G.quality := by
        have : A * G.density * G.quality ≤ A * G.quality := by
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ1' hApos.le) hq.le
          rwa [mul_one] at this
        linarith
      have h3 : (2 : ℝ) ^ N < A := lt_of_mul_lt_mul_right h2 hq.le
      linarith
    have hNt : (N : ℝ) ≤ t := alt71_N_le t hT N hN

    obtain ⟨G3, hs3, hV3, hW3, hP3, hf3, hg3, hq3pos, hq3, hL3⟩ :=
      lemma84 G2 t hT.le hδ2 hflat2 hδ2t (fun e he => hL e (hs2'.2.2.2.1 he))
    have hδ3 : 0 < G3.density := (G3.quality_pos_iff).1 hq3pos
    have hRG3 : ∀ p ∈ G3.R, T0 < (p : ℝ) := fun p hp => hRG2 p (R_mono hs3 hp)

    obtain ⟨G4, hs4, hδ4, hR4, hq4, hP4⟩ := alt71_iterate _ G3 rfl hδ3 hRG3
    obtain ⟨G5, hs5, hP5, hf5, hg5, hδ5, -, hq5, hHD⟩ := exists_highDegree_subgraph G4 hδ4
    refine ⟨G5, hs5.trans (hs4.trans (hs3.trans hs2')), hδ5, ?_, hHD, Or.inr ⟨?_, ?_⟩⟩
    · exact Finset.subset_empty.1 (hR4 ▸ R_mono hs5)
    · have h1 : 1 / (2 * 10 ^ 50 * K) * G.quality ≤ G2.quality / 2 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
        have h10 : (1 : ℝ) ≤ 10 ^ 50 := one_le_pow₀ (by norm_num)
        have h' : K * G2.quality ≤ K * G2.quality * 10 ^ 50 :=
          le_mul_of_one_le_right (mul_nonneg hK.le hq2pos.le) h10
        calc G.quality ≤ K * G2.quality := hGq2
          _ ≤ K * G2.quality * 10 ^ 50 := h'
          _ = G2.quality / 2 * (2 * 10 ^ 50 * K) := by ring
      linarith
    · intro e he
      have he4 : e ∈ G4.E := hs5.2.2.2.1 he
      have he3 : e ∈ G3.E := hs4.2.2.2.1 he4
      have h5 := hL3 e he3
      have ha : G5.aProd = G4.aProd := by unfold aProd; rw [hP5, hf5]
      have hb : G5.bProd = G4.bProd := by unfold bProd; rw [hP5, hg5]
      rw [ha, hb]
      have hs42 : G4.IsSubgraph G2 := hs4.trans hs3
      have hPF : G4.P ⊆ G2.P ∪ G2.R := by
        intro p hp
        rcases Finset.mem_union.1 (hP4 hp) with h | h
        · rw [hP3] at h; exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (R_mono hs3 h)
      apply alt71_final G4 G2 hs42 hPF t ht0 _ e he4 h5
      have hsub : G2.P.filter (fun p => G2.f p ≠ G2.g p ∧ t ≤ (p : ℝ)) ⊆
          (G2.P \ G1.P).filter (fun p => G2.f p ≠ G2.g p) := by
        intro p hp
        obtain ⟨hp2, hne, htp⟩ := Finset.mem_filter.1 hp
        refine Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hp2, ?_⟩, hne⟩
        intro hp1
        have := hP1 p hp1
        linarith
      have hc := Finset.card_le_card hsub
      have hc' : (((G2.P.filter (fun p => G2.f p ≠ G2.g p ∧ t ≤ (p : ℝ))).card : ℕ) : ℝ) ≤ N := by
        exact_mod_cast hc
      linarith

end GCDGraph

end DuffinSchaeffer

end

-- ErdosLean.DuffinSchaeffer.Parts.Anatomy
section

open Finset

namespace DuffinSchaeffer

lemma sum_prod_one_add_le (N : ℕ) (T : ℝ) (g : ℕ → ℝ) (hg : ∀ p, 0 ≤ g p) :
    ∑ n ∈ Icc 1 N, ∏ p ∈ n.primeFactors.filter (fun p : ℕ => T ≤ (p : ℝ)), (1 + g p) ≤
      (N : ℝ) * ∏ p ∈ (Icc 1 N).filter (fun p : ℕ => p.Prime ∧ T ≤ (p : ℝ)),
        (1 + g p / p) := by
  classical
  set P := (Icc 1 N).filter (fun p : ℕ => p.Prime ∧ T ≤ (p : ℝ)) with hPdef
  have hsub : ∀ n ∈ Icc 1 N, n.primeFactors.filter (fun p : ℕ => T ≤ (p : ℝ)) ⊆ P := by
    intro n hn p hp
    simp only [mem_filter, Nat.mem_primeFactors] at hp
    obtain ⟨⟨hpp, hpn, hn0⟩, hT⟩ := hp
    simp only [hPdef, mem_filter, mem_Icc] at hn ⊢
    exact ⟨⟨hpp.one_lt.le, (Nat.le_of_dvd (by omega) hpn).trans hn.2⟩, hpp, hT⟩
  have step1 : ∀ n ∈ Icc 1 N,
      ∏ p ∈ n.primeFactors.filter (fun p : ℕ => T ≤ (p : ℝ)), (1 + g p)
        = ∑ A ∈ P.powerset, if A ⊆ n.primeFactors.filter (fun p : ℕ => T ≤ (p : ℝ))
            then ∏ p ∈ A, g p else 0 := by
    intro n hn
    rw [prod_one_add, ← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext A
    simp only [mem_powerset, mem_filter]
    exact ⟨fun h => ⟨h.trans (hsub n hn), h⟩, fun h => h.2⟩
  rw [sum_congr rfl step1, sum_comm]
  have hIcc : Icc 1 N = Ioc 0 N := by ext; simp; omega
  have step2 : ∀ A ∈ P.powerset,
      ∑ n ∈ Icc 1 N, (if A ⊆ n.primeFactors.filter (fun p : ℕ => T ≤ (p : ℝ))
          then ∏ p ∈ A, g p else 0) ≤ (N : ℝ) * ∏ p ∈ A, (g p / p) := by
    intro A hA
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hApr : ∀ p ∈ A, p.Prime := fun p hp => ((mem_filter.1 (mem_powerset.1 hA hp)).2).1
    have hcard : ((Icc 1 N).filter
        (fun n => A ⊆ n.primeFactors.filter (fun p : ℕ => T ≤ (p : ℝ)))).card
          ≤ N / ∏ p ∈ A, p := by
      rw [← Nat.Ioc_filter_dvd_card_eq_div, ← hIcc]
      apply card_le_card
      intro n hn
      simp only [mem_filter] at hn ⊢
      refine ⟨hn.1, ?_⟩
      apply Finset.prod_primes_dvd
      · intro p hp; exact Nat.prime_iff.1 (hApr p hp)
      · intro p hp
        have := hn.2 hp
        simp only [mem_filter, Nat.mem_primeFactors] at this
        exact this.1.2.1
    have hG : 0 ≤ ∏ p ∈ A, g p := prod_nonneg (fun p _ => hg p)
    calc (((Icc 1 N).filter
          (fun n => A ⊆ n.primeFactors.filter (fun p : ℕ => T ≤ (p : ℝ)))).card : ℝ)
            * ∏ p ∈ A, g p
          ≤ ((N / ∏ p ∈ A, p : ℕ) : ℝ) * ∏ p ∈ A, g p := by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hG
      _ ≤ ((N : ℝ) / ∏ p ∈ A, (p : ℝ)) * ∏ p ∈ A, g p := by
          gcongr; rw [← Nat.cast_prod]; exact Nat.cast_div_le
      _ = (N : ℝ) * ∏ p ∈ A, (g p / p) := by
          rw [prod_div_distrib]; try ring
  calc _ ≤ ∑ A ∈ P.powerset, (N : ℝ) * ∏ p ∈ A, (g p / p) := sum_le_sum step2
    _ = _ := by rw [← mul_sum, prod_one_add]

lemma exp_sub_one_le_eight_mul (u : ℝ) (h0 : 0 ≤ u) (h2 : u ≤ 2) :
    Real.exp u - 1 ≤ 8 * u := by
  have h1 : -u + 1 ≤ Real.exp (-u) := Real.add_one_le_exp (-u)
  have hprod : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  have hle : Real.exp u - 1 ≤ u * Real.exp u := by nlinarith [Real.exp_pos u]
  have he2 : Real.exp u ≤ 8 := by
    have : Real.exp u ≤ Real.exp 2 := Real.exp_le_exp.2 h2
    have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  nlinarith

theorem card_many_large_prime_factors_le : ∃ C : ℝ, 0 < C ∧ ∀ x t c : ℝ, 1 ≤ x → 1 ≤ t →
    1 ≤ c → c ≤ 10 →
    (((Icc 1 ⌊x⌋₊).filter (fun n : ℕ =>
        c ≤ ∑ p ∈ n.primeFactors.filter (fun p : ℕ => t ≤ (p : ℝ)), (1 : ℝ) / p)).card : ℝ) ≤
      C * x * Real.exp (-(t ^ Real.exp (c - 1))) := by
  refine ⟨Real.exp (Real.exp (300 * Real.exp 9)), Real.exp_pos _, ?_⟩
  intro x t c hx ht hc1 hc10
  set E := Real.exp (c - 1) with hE
  set T := t ^ E with hT
  set S := (Icc 1 ⌊x⌋₊).filter (fun n : ℕ =>
        c ≤ ∑ p ∈ n.primeFactors.filter (fun p : ℕ => t ≤ (p : ℝ)), (1 : ℝ) / p) with hS
  set K := Real.exp (300 * Real.exp 9) with hK
  have hE1 : 1 ≤ E := by rw [hE]; exact Real.one_le_exp (by linarith)
  have hE9 : E ≤ Real.exp 9 := Real.exp_le_exp.2 (by linarith)
  have hx0 : 0 ≤ x := by linarith
  have ht0 : 0 < t := by linarith
  have hlt0 : 0 ≤ Real.log t := Real.log_nonneg ht
  have hTexp : T = Real.exp (Real.log t * E) := Real.rpow_def_of_pos ht0 E
  have hTpos : 0 < T := by rw [hTexp]; exact Real.exp_pos _
  have hcardx : (S.card : ℝ) ≤ x := by
    have : S.card ≤ ⌊x⌋₊ := (card_filter_le _ _).trans (by simp)
    calc (S.card : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast this
      _ ≤ x := Nat.floor_le hx0
  have hK64 : 64 ≤ K := by
    have h1 : 1 ≤ Real.exp 9 := Real.one_le_exp (by norm_num)
    have := Real.add_one_le_exp (300 * Real.exp 9)
    linarith
  by_cases hts : Real.log t ≤ 300
  ·
    have hTle : T ≤ K := by
      rw [hTexp, hK]
      apply Real.exp_le_exp.2
      nlinarith
    have h1 : 1 ≤ Real.exp K * Real.exp (-T) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    calc (S.card : ℝ) ≤ x := hcardx
      _ ≤ (Real.exp K * Real.exp (-T)) * x := le_mul_of_one_le_left hx0 h1
      _ = Real.exp K * x * Real.exp (-T) := by ring
  · rw [not_le] at hts

    have htT : t ≤ T := by
      have := Real.rpow_le_rpow_of_exponent_le ht hE1
      simpa [hT] using this
    have hlog2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have ht2 : 2 ≤ t / 2 := by
      have : Real.exp 300 < t := by
        rw [← Real.exp_log ht0]; exact Real.exp_lt_exp.2 hts
      have : (4 : ℝ) ≤ Real.exp 300 := by
        have := Real.add_one_le_exp (300 : ℝ); linarith
      linarith

    set B := (Ioc ⌊t / 2⌋₊ ⌊T⌋₊).filter Nat.Prime with hB
    have hBle : ∑ p ∈ B, (1 : ℝ) / p ≤ c - 1 / 2 := by
      have hM := sum_inv_prime_Ioc_le (t / 2) T ht2 (by linarith)
      have hlogt2 : Real.log (t / 2) = Real.log t - Real.log 2 :=
        Real.log_div (by linarith) (by norm_num)
      have hlogT : Real.log T = E * Real.log t := by
        rw [hT]; exact Real.log_rpow ht0 E
      have hden : 299 ≤ Real.log t - Real.log 2 := by linarith
      have hdpos : 0 < Real.log t - Real.log 2 := by linarith
      have hr : Real.log (Real.log T / Real.log (t / 2))
          = (c - 1) + Real.log (Real.log t / (Real.log t - Real.log 2)) := by
        rw [hlogT, hlogt2, mul_div_assoc, Real.log_mul (by positivity)
          (div_pos (by linarith) hdpos).ne', hE, Real.log_exp]
      have hr2 : Real.log (Real.log t / (Real.log t - Real.log 2))
          ≤ Real.log 2 / (Real.log t - Real.log 2) := by
        have := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0:ℝ) < Real.log t) hdpos)
        have heq : Real.log t / (Real.log t - Real.log 2) - 1
            = Real.log 2 / (Real.log t - Real.log 2) := by
          field_simp; ring
        linarith
      rw [hr, hlogt2] at hM
      have h100 : 100 / (Real.log t - Real.log 2) ≤ 100 / 299 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
      have hl2 : Real.log 2 / (Real.log t - Real.log 2) ≤ 1 / 299 := by
        rw [div_le_div_iff₀ hdpos (by norm_num)]; nlinarith
      linarith

    set g : ℕ → ℝ := fun p => Real.exp (2 * T / p) - 1 with hgdef
    have hg : ∀ p, 0 ≤ g p := by
      intro p; simp only [hgdef, sub_nonneg]
      exact Real.one_le_exp (by positivity)
    set F : ℕ → ℝ := fun n =>
      ∏ p ∈ n.primeFactors.filter (fun p : ℕ => T ≤ (p : ℝ)), (1 + g p) with hFdef
    have hF0 : ∀ n, 0 ≤ F n := fun n => prod_nonneg (fun p _ => by linarith [hg p])
    have hrank : ∀ n ∈ S, 1 ≤ Real.exp (-T) * F n := by
      intro n hn
      simp only [hS, mem_filter] at hn
      obtain ⟨-, hsum⟩ := hn
      set Q := n.primeFactors.filter (fun p : ℕ => t ≤ (p : ℝ)) with hQ
      have hsplit := sum_filter_add_sum_filter_not Q (fun p : ℕ => (p : ℝ) < T)
        (fun p : ℕ => (1 : ℝ) / p)
      have hA : ∑ p ∈ Q.filter (fun p : ℕ => (p : ℝ) < T), (1 : ℝ) / p
          ≤ ∑ p ∈ B, (1 : ℝ) / p := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          simp only [hQ, mem_filter, Nat.mem_primeFactors] at hp
          obtain ⟨⟨⟨hpp, -, -⟩, htp⟩, hpT⟩ := hp
          simp only [hB, mem_filter, mem_Ioc]
          refine ⟨⟨?_, Nat.le_floor hpT.le⟩, hpp⟩
          have : (⌊t / 2⌋₊ : ℝ) < p :=
            lt_of_le_of_lt (Nat.floor_le (by linarith)) (by linarith)
          exact_mod_cast this
        · intro p _ _; positivity
      have hC : ∑ p ∈ Q.filter (fun p : ℕ => ¬ (p : ℝ) < T), (1 : ℝ) / p
          ≤ ∑ p ∈ n.primeFactors.filter (fun p : ℕ => T ≤ (p : ℝ)), (1 : ℝ) / p := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          simp only [hQ, mem_filter, not_lt] at hp ⊢
          exact ⟨hp.1.1, hp.2⟩
        · intro p _ _; positivity
      have hhalf : 1 / 2 ≤ ∑ p ∈ n.primeFactors.filter (fun p : ℕ => T ≤ (p : ℝ)),
          (1 : ℝ) / p := by linarith
      have hFe : F n = Real.exp (∑ p ∈ n.primeFactors.filter (fun p : ℕ => T ≤ (p : ℝ)),
          2 * T / p) := by
        rw [hFdef, Real.exp_sum]
        apply prod_congr rfl; intro p _; simp only [hgdef]; ring
      rw [hFe, ← Real.exp_add]
      apply Real.one_le_exp
      have : ∑ p ∈ n.primeFactors.filter (fun p : ℕ => T ≤ (p : ℝ)), 2 * T / (p : ℝ)
          = 2 * T * ∑ p ∈ n.primeFactors.filter (fun p : ℕ => T ≤ (p : ℝ)), (1 : ℝ) / p := by
        rw [mul_sum]; apply sum_congr rfl; intro p _; ring
      rw [this]; nlinarith

    set N := ⌊x⌋₊ with hN
    set P := (Icc 1 N).filter (fun p : ℕ => p.Prime ∧ T ≤ (p : ℝ)) with hP
    have hPsum : ∑ p ∈ P, g p / p ≤ 64 := by
      have hterm : ∑ p ∈ P, g p / p ≤ ∑ p ∈ P, 16 * T * ((p : ℝ) ^ 2)⁻¹ := by
        apply sum_le_sum
        intro p hp
        simp only [hP, mem_filter] at hp
        have hpT : T ≤ (p : ℝ) := hp.2.2
        have hp0 : 0 < (p : ℝ) := by linarith
        have hu2 : 2 * T / p ≤ 2 := by rw [div_le_iff₀ hp0]; linarith
        have := exp_sub_one_le_eight_mul (2 * T / p) (by positivity) hu2
        simp only [hgdef]
        rw [div_le_iff₀ hp0]
        calc Real.exp (2 * T / p) - 1 ≤ 8 * (2 * T / p) := this
          _ = 16 * T * ((p : ℝ) ^ 2)⁻¹ * p := by field_simp; ring
      have hsq : ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ ≤ 4 / T := by
        set k := ⌊T / 2⌋₊ with hk
        have hk1 : T / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
        calc ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ ≤ ∑ i ∈ Ioo k (N + 1), ((i : ℝ) ^ 2)⁻¹ := by
              apply sum_le_sum_of_subset_of_nonneg
              · intro p hp
                simp only [hP, mem_filter, mem_Icc] at hp
                simp only [mem_Ioo]
                refine ⟨?_, by omega⟩
                have : (k : ℝ) < p :=
                  lt_of_le_of_lt (Nat.floor_le (by positivity)) (by linarith [hp.2.2])
                exact_mod_cast this
              · intro i _ _; positivity
          _ ≤ 2 / ((k : ℝ) + 1) := sum_Ioo_inv_sq_le k (N + 1)
          _ ≤ 2 / (T / 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hk1.le
          _ = 4 / T := by field_simp; ring
      calc ∑ p ∈ P, g p / p ≤ ∑ p ∈ P, 16 * T * ((p : ℝ) ^ 2)⁻¹ := hterm
        _ = 16 * T * ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ := by rw [mul_sum]
        _ ≤ 16 * T * (4 / T) := by gcongr
        _ = 64 := by field_simp; ring
    have hPprod : ∏ p ∈ P, (1 + g p / p) ≤ Real.exp 64 := by
      calc ∏ p ∈ P, (1 + g p / p) ≤ ∏ p ∈ P, Real.exp (g p / p) := by
            apply Finset.prod_le_prod₀
            · intro p _; have := hg p; positivity
            · intro p _; have := Real.add_one_le_exp (g p / p); linarith
        _ = Real.exp (∑ p ∈ P, g p / p) := (Real.exp_sum _ _).symm
        _ ≤ Real.exp 64 := Real.exp_le_exp.2 hPsum
    have hall : ∑ n ∈ Icc 1 N, F n ≤ x * Real.exp 64 := by
      calc ∑ n ∈ Icc 1 N, F n ≤ (N : ℝ) * ∏ p ∈ P, (1 + g p / p) :=
            sum_prod_one_add_le N T g hg
        _ ≤ x * Real.exp 64 := by
            gcongr
            · exact prod_nonneg (fun p _ => by have := hg p; positivity)
            · exact Nat.floor_le hx0
    have hSsub : S ⊆ Icc 1 N := filter_subset _ _
    calc (S.card : ℝ) = ∑ n ∈ S, (1 : ℝ) := by simp
      _ ≤ ∑ n ∈ S, Real.exp (-T) * F n := sum_le_sum hrank
      _ ≤ ∑ n ∈ Icc 1 N, Real.exp (-T) * F n :=
          sum_le_sum_of_subset_of_nonneg hSsub (fun n _ _ => by
            have := hF0 n; positivity)
      _ = Real.exp (-T) * ∑ n ∈ Icc 1 N, F n := by rw [mul_sum]
      _ ≤ Real.exp (-T) * (x * Real.exp 64) := by gcongr
      _ ≤ Real.exp (-T) * (x * Real.exp K) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hK64) hx0) (Real.exp_pos _).le
      _ = Real.exp K * x * Real.exp (-T) := by ring

end DuffinSchaeffer

end

-- ErdosLean.DuffinSchaeffer.Parts.EdgeBound
section

open Finset

namespace DuffinSchaeffer

theorem alt63_prod_fact (P : Finset ℕ) (f : ℕ → ℕ) (hP : ∀ p ∈ P, p.Prime) (q : ℕ) :
    (∏ p ∈ P, p ^ f p).factorization q = if q ∈ P then f q else 0 := by
  classical
  rw [Nat.factorization_prod (fun p hp => pow_ne_zero _ (hP p hp).ne_zero),
    Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (g := fun p => if p = q then f p else 0)]
  · exact Finset.sum_ite_eq' P q f
  · intro p hp
    rw [Nat.factorization_pow, (hP p hp).factorization, Finsupp.smul_apply,
      Finsupp.single_apply]
    split_ifs <;> simp

theorem alt63_prod_dvd (P : Finset ℕ) (f : ℕ → ℕ) (hP : ∀ p ∈ P, p.Prime) (v : ℕ) (hv : v ≠ 0)
    (hd : ∀ p ∈ P, p ^ f p ∣ v) : (∏ p ∈ P, p ^ f p) ∣ v := by
  classical
  have h0 : (∏ p ∈ P, p ^ f p) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun p hp => pow_ne_zero _ (hP p hp).ne_zero)
  rw [← Nat.factorization_le_iff_dvd h0 hv, Finsupp.le_def]
  intro q
  rw [alt63_prod_fact P f hP q]
  split_ifs with hq
  · exact ((hP q hq).pow_dvd_iff_le_factorization hv).1 (hd q hq)
  · exact Nat.zero_le _

theorem alt63_prod_pos (P : Finset ℕ) (f : ℕ → ℕ) (hP : ∀ p ∈ P, p.Prime) :
    0 < ∏ p ∈ P, p ^ f p :=
  Finset.prod_pos (fun p hp => pow_pos (hP p hp).pos _)

theorem alt63_card_dvd_le (S : Finset ℕ) (a M : ℕ) (ha : 0 < a)
    (hS : ∀ v ∈ S, 0 < v ∧ a ∣ v ∧ v ≤ M) : (S.card : ℝ) ≤ (M : ℝ) / a := by
  have hinj : Set.InjOn (fun v => v / a) S := by
    intro x hx y hy hxy
    simp only at hxy
    obtain ⟨-, hax, -⟩ := hS x hx
    obtain ⟨-, hay, -⟩ := hS y hy
    rw [← Nat.div_mul_cancel hax, ← Nat.div_mul_cancel hay, hxy]
  have hsub : S.image (fun v => v / a) ⊆ Icc 1 (M / a) := by
    intro n hn
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hn
    obtain ⟨hv0, hav, hvM⟩ := hS v hv
    rw [Finset.mem_Icc]
    exact ⟨Nat.div_pos (Nat.le_of_dvd hv0 hav) ha, Nat.div_le_div_right hvM⟩
  have h1 : S.card ≤ M / a := by
    rw [← Finset.card_image_of_injOn hinj]
    calc (S.image (fun v => v / a)).card ≤ (Icc 1 (M / a)).card := Finset.card_le_card hsub
      _ = M / a := by simp
  calc (S.card : ℝ) ≤ ((M / a : ℕ) : ℝ) := by exact_mod_cast h1
    _ ≤ (M : ℝ) / a := Nat.cast_div_le

theorem alt63_exp_le_one_sub (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : 0 < 1 - x := by linarith
  have h2 := Real.one_sub_inv_le_log_of_pos h1
  have h3 : -2 * x ≤ 1 - (1 - x)⁻¹ := by
    rw [← div_one (1 : ℝ), one_div_one, ← one_div]
    rw [show (1 : ℝ) - 1 / (1 - x) = -x / (1 - x) by field_simp; ring]
    rw [le_div_iff₀ h1]
    nlinarith
  calc Real.exp (-2 * x) ≤ Real.exp (Real.log (1 - x)) := Real.exp_le_exp.2 (le_trans h3 h2)
    _ = 1 - x := Real.exp_log h1

theorem alt63_zeta_bound : ∃ z0 : ℝ, 0 < z0 ∧ ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
    z0 ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ) ^ ((31 : ℝ) / 30)) ^ 10 := by
  have hsum : Summable (fun n : ℕ => 1 / (n : ℝ) ^ ((31 : ℝ) / 30)) :=
    Real.summable_one_div_nat_rpow.2 (by norm_num)
  set T := ∑' n : ℕ, 1 / (n : ℝ) ^ ((31 : ℝ) / 30)
  refine ⟨Real.exp (-20 * T), Real.exp_pos _, ?_⟩
  intro S hS
  have hx : ∀ p ∈ S, 0 ≤ 1 / (p : ℝ) ^ ((31 : ℝ) / 30) ∧ 1 / (p : ℝ) ^ ((31 : ℝ) / 30) ≤ 1 / 2 := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
    constructor
    · positivity
    · have : (p : ℝ) ≤ (p : ℝ) ^ ((31 : ℝ) / 30) :=
        Real.self_le_rpow_of_one_le (by linarith) (by norm_num)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
  have hST : ∑ p ∈ S, 1 / (p : ℝ) ^ ((31 : ℝ) / 30) ≤ T :=
    hsum.sum_le_tsum S (fun n _ => by positivity)
  calc Real.exp (-20 * T) ≤ Real.exp (-20 * ∑ p ∈ S, 1 / (p : ℝ) ^ ((31 : ℝ) / 30)) :=
        Real.exp_le_exp.2 (by linarith)
    _ = ∏ p ∈ S, (Real.exp (-2 * (1 / (p : ℝ) ^ ((31 : ℝ) / 30)))) ^ 10 := by
        rw [Finset.mul_sum, Real.exp_sum]
        apply Finset.prod_congr rfl
        intro p _
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
    _ ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ) ^ ((31 : ℝ) / 30)) ^ 10 := by
        apply Finset.prod_le_prod₀
        · intro p _; positivity
        · intro p hp
          obtain ⟨h0, h1⟩ := hx p hp
          exact pow_le_pow_left₀ (Real.exp_pos _).le (alt63_exp_le_one_sub _ h0 h1) 10

theorem alt63_totient_real (n : ℕ) :
    (Nat.totient n : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
  have h := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors n)
  push_cast at h
  exact h

theorem alt63_weight_le (ψ : ℕ → ℝ) (hψ : ∀ q, 0 ≤ ψ q) (P : Finset ℕ) (f g : ℕ → ℕ)
    (v : ℕ) (hv : 0 < v) (hdv : ∀ p ∈ P, f p = g p ∧ 1 ≤ f p → p.Prime ∧ p ∣ v) :
    weight ψ v ≤ ψ v * ∏ p ∈ P, (1 - (if f p = g p ∧ 1 ≤ f p then 1 / (p : ℝ) else 0)) := by
  classical
  have hv0 : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  have hw : weight ψ v = ψ v * ∏ p ∈ v.primeFactors, (1 - (p : ℝ)⁻¹) := by
    unfold weight
    rw [alt63_totient_real v]
    field_simp
  have hP : ∏ p ∈ P, (1 - (if f p = g p ∧ 1 ≤ f p then 1 / (p : ℝ) else 0)) =
      ∏ p ∈ P.filter (fun p => f p = g p ∧ 1 ≤ f p), (1 - (p : ℝ)⁻¹) := by
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro p _
    split_ifs <;> simp
  have hsub : P.filter (fun p => f p = g p ∧ 1 ≤ f p) ⊆ v.primeFactors := by
    intro p hp
    obtain ⟨hpP, hc⟩ := Finset.mem_filter.1 hp
    obtain ⟨hpp, hpv⟩ := hdv p hpP hc
    exact Nat.mem_primeFactors.2 ⟨hpp, hpv, hv.ne'⟩
  have hle : ∏ p ∈ v.primeFactors, (1 - (p : ℝ)⁻¹) ≤
      ∏ p ∈ P.filter (fun p => f p = g p ∧ 1 ≤ f p), (1 - (p : ℝ)⁻¹) := by
    rw [← Finset.prod_sdiff hsub]
    have h1 : ∏ p ∈ v.primeFactors \ P.filter (fun p => f p = g p ∧ 1 ≤ f p),
        (1 - (p : ℝ)⁻¹) ≤ 1 := by
      apply Finset.prod_le_one₀
      · intro p hp
        have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.1 hp).1
        have : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_lt.le
        have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
        linarith
      · intro p _
        have : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
        linarith
    have h2 : 0 ≤ ∏ p ∈ P.filter (fun p => f p = g p ∧ 1 ≤ f p), (1 - (p : ℝ)⁻¹) := by
      apply Finset.prod_nonneg
      intro p hp
      have hpp := hdv p (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hp).2
      have : (1 : ℝ) ≤ p := by exact_mod_cast hpp.1.one_lt.le
      have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
      linarith
    calc (∏ p ∈ v.primeFactors \ P.filter (fun p => f p = g p ∧ 1 ≤ f p), (1 - (p : ℝ)⁻¹)) *
          ∏ p ∈ P.filter (fun p => f p = g p ∧ 1 ≤ f p), (1 - (p : ℝ)⁻¹)
        ≤ 1 * ∏ p ∈ P.filter (fun p => f p = g p ∧ 1 ≤ f p), (1 - (p : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right h1 h2
      _ = _ := one_mul _
  rw [hw, hP]
  exact mul_le_mul_of_nonneg_left hle (hψ v)

namespace GCDGraph

theorem alt63_gcd_eq (H : GCDGraph) (hR : H.R = ∅) (e : ℕ × ℕ) (he : e ∈ H.E) :
    Nat.gcd e.1 e.2 = ∏ p ∈ H.P, p ^ min (H.f p) (H.g p) := by
  classical
  obtain ⟨hv, hw⟩ := Finset.mem_product.1 (H.E_sub he)
  have hv0 := H.V_pos _ hv
  have hg0 : Nat.gcd e.1 e.2 ≠ 0 := (Nat.gcd_pos_of_pos_left _ hv0).ne'
  have hp0 : (∏ p ∈ H.P, p ^ min (H.f p) (H.g p)) ≠ 0 :=
    (alt63_prod_pos H.P _ H.P_prime).ne'
  apply Nat.eq_of_factorization_eq hg0 hp0
  intro q
  rw [alt63_prod_fact H.P _ H.P_prime q]
  split_ifs with hq
  · exact H.gcd_E q hq e he
  · rw [Nat.factorization_eq_zero_iff]
    by_contra hc
    push Not at hc
    obtain ⟨hqp, hqd, -⟩ := hc
    have : q ∈ H.R := by
      unfold R
      refine Finset.mem_sdiff.2 ⟨Finset.mem_biUnion.2 ⟨e, he, ?_⟩, hq⟩
      exact Nat.mem_primeFactors.2 ⟨hqp, hqd, hg0⟩
    rw [hR] at this
    exact absurd this (Finset.notMem_empty q)

theorem alt63_X_mul (H : GCDGraph) :
    (∏ p ∈ H.P, p ^ H.fgDist p) * (∏ p ∈ H.P, p ^ min (H.f p) (H.g p)) ^ 2 =
      H.aProd * H.bProd := by
  unfold aProd bProd
  rw [sq, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  rw [← pow_add, ← pow_add, ← pow_add]
  congr 1
  unfold fgDist
  omega

theorem alt63_quality_eq (H : GCDGraph) :
    H.quality = H.density ^ 10 * wsum H.μ H.V * wsum H.μ H.W *
      ((∏ p ∈ H.P, (p : ℝ) ^ H.fgDist p) /
        ((∏ p ∈ H.P, (1 - (if H.f p = H.g p ∧ 1 ≤ H.f p then 1 / (p : ℝ) else 0)) ^ 2) *
          ∏ p ∈ H.P, (1 - 1 / (p : ℝ) ^ ((31 : ℝ) / 30)) ^ 10)) := by
  unfold quality qualityFactor
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib]

end GCDGraph

theorem alt63_Lsum_split (t : ℝ) (x y : ℕ) (hx : 0 < x) (hy : 0 < y) :
    Lsum t x y ≤ ∑ p ∈ x.primeFactors.filter (fun p : ℕ => t ≤ (p : ℝ)), (1 : ℝ) / p +
      ∑ p ∈ y.primeFactors.filter (fun p : ℕ => t ≤ (p : ℝ)), (1 : ℝ) / p := by
  classical
  unfold Lsum
  have hsub : (coprimePart x y).primeFactors.filter (fun p : ℕ => t ≤ (p : ℝ)) ⊆
      x.primeFactors.filter (fun p : ℕ => t ≤ (p : ℝ)) ∪
        y.primeFactors.filter (fun p : ℕ => t ≤ (p : ℝ)) := by
    intro p hp
    rw [Finset.mem_filter, Nat.mem_primeFactors] at hp
    obtain ⟨⟨hpp, hpd, -⟩, htp⟩ := hp
    unfold coprimePart at hpd
    rcases (Nat.Prime.dvd_mul hpp).1 hpd with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2
        ⟨hpp, h.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left x y)), hx.ne'⟩, htp⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2
        ⟨hpp, h.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right x y)), hy.ne'⟩, htp⟩)
  calc _ ≤ ∑ p ∈ (x.primeFactors.filter (fun p : ℕ => t ≤ (p : ℝ)) ∪
          y.primeFactors.filter (fun p : ℕ => t ≤ (p : ℝ))), (1 : ℝ) / p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ _ := alt84_sum_union_le _ _ _ (fun _ => by positivity)

theorem alt63_count (S : Finset ℕ) (a M : ℕ) (ha : 0 < a) (bad : ℕ → Prop) [DecidablePred bad]
    (D : ℝ) (hD : 0 ≤ D)
    (hcount : ∀ x : ℝ, 1 ≤ x → (((Icc 1 ⌊x⌋₊).filter bad).card : ℝ) ≤ D * x)
    (hS : ∀ v ∈ S, 0 < v ∧ a ∣ v ∧ v ≤ M ∧ bad (v / a)) :
    (S.card : ℝ) ≤ D * ((M : ℝ) / a) := by
  rcases S.eq_empty_or_nonempty with h | ⟨v0, hv0⟩
  · rw [h, Finset.card_empty, Nat.cast_zero]; positivity
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hMa : 1 ≤ (M : ℝ) / a := by
    obtain ⟨h0, hd, hM, -⟩ := hS v0 hv0
    rw [le_div_iff₀ haR, one_mul]
    exact_mod_cast (Nat.le_of_dvd h0 hd).trans hM
  have hinj : Set.InjOn (fun v => v / a) S := by
    intro x hx y hy hxy
    simp only at hxy
    obtain ⟨-, hax, -⟩ := hS x hx
    obtain ⟨-, hay, -⟩ := hS y hy
    rw [← Nat.div_mul_cancel hax, ← Nat.div_mul_cancel hay, hxy]
  have hsub : S.image (fun v => v / a) ⊆ (Icc 1 ⌊(M : ℝ) / a⌋₊).filter bad := by
    intro n hn
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hn
    obtain ⟨hv0, hav, hvM, hb⟩ := hS v hv
    refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Nat.div_pos (Nat.le_of_dvd hv0 hav) ha, ?_⟩, hb⟩
    rw [Nat.floor_div_eq_div]
    exact Nat.div_le_div_right hvM
  calc (S.card : ℝ) = ((S.image (fun v => v / a)).card : ℝ) := by
        rw [Finset.card_image_of_injOn hinj]
    _ ≤ (((Icc 1 ⌊(M : ℝ) / a⌋₊).filter bad).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ D * ((M : ℝ) / a) := hcount _ hMa

theorem alt63_esum_eq (G : GCDGraph) :
    esum G.μ G.E = G.density * (wsum G.μ G.V * wsum G.μ G.W) := by
  unfold GCDGraph.density
  rcases eq_or_ne (wsum G.μ G.V * wsum G.μ G.W) 0 with h | h
  · rw [h, mul_zero]
    have := GCDGraph.alt_esum_le G.μ_nonneg G.E_sub
    rw [h] at this
    exact le_antisymm this (GCDGraph.alt_esum_nonneg G.μ_nonneg _)
  · rw [div_mul_cancel₀ _ h]

theorem alt63_fiber (H : GCDGraph) (ψ : ℕ → ℝ) (hψ : ∀ q, 0 ≤ ψ q) (t : ℝ) (ht : 0 ≤ t)
    (m : ℕ) (hM : ∀ e ∈ H.E, Mqr ψ e.1 e.2 ≤ t * m) (bad : ℕ → Prop) [DecidablePred bad]
    (D : ℝ) (hD : 0 ≤ D)
    (hcount : ∀ x : ℝ, 1 ≤ x → (((Icc 1 ⌊x⌋₊).filter bad).card : ℝ) ≤ D * x)
    (w : ℕ) (F : Finset (ℕ × ℕ)) (hF : ∀ e ∈ F, e ∈ H.E ∧ e.2 = w ∧ bad (e.1 / H.aProd)) :
    (F.card : ℝ) * ψ w ≤ D * t * m / H.aProd := by
  classical
  have ha : 0 < H.aProd := alt63_prod_pos H.P H.f H.P_prime
  have haR : (0 : ℝ) < H.aProd := by exact_mod_cast ha
  rcases F.eq_empty_or_nonempty with hFe | hFne
  · rw [hFe, Finset.card_empty, Nat.cast_zero, zero_mul]; positivity
  set S := F.image Prod.fst with hSdef
  have hSne : S.Nonempty := hFne.image _
  have hvmS : S.max' hSne ∈ S := S.max'_mem hSne
  obtain ⟨e0, he0F, he0v⟩ := Finset.mem_image.1 hvmS
  obtain ⟨he0E, he0w, -⟩ := hF e0 he0F
  have hinj : Set.InjOn Prod.fst (F : Set (ℕ × ℕ)) := by
    intro x hx y hy hxy
    have h1 := (hF x hx).2.1
    have h2 := (hF y hy).2.1
    exact Prod.ext hxy (h1.trans h2.symm)
  have hcard : F.card = S.card := (Finset.card_image_of_injOn hinj).symm
  have hcS : (S.card : ℝ) ≤ D * (((S.max' hSne : ℕ) : ℝ) / H.aProd) := by
    apply alt63_count S H.aProd (S.max' hSne) ha bad D hD hcount
    intro v hv
    obtain ⟨e, heF, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨heE, -, hb⟩ := hF e heF
    have hv := (Finset.mem_product.1 (H.E_sub heE)).1
    exact ⟨H.V_pos _ hv, alt63_prod_dvd H.P H.f H.P_prime _ (H.V_pos _ hv).ne'
      (fun p hp => H.dvd_V p hp _ hv), S.le_max' _ (Finset.mem_image_of_mem _ heF), hb⟩
  have hψw : ((S.max' hSne : ℕ) : ℝ) * ψ w ≤ t * m := by
    have h := hM e0 he0E
    unfold Mqr at h
    rw [← he0v, ← he0w]
    exact le_trans (le_max_right _ _) h
  calc (F.card : ℝ) * ψ w = S.card * ψ w := by rw [hcard]
    _ ≤ D * (((S.max' hSne : ℕ) : ℝ) / H.aProd) * ψ w := mul_le_mul_of_nonneg_right hcS (hψ w)
    _ = D / H.aProd * (((S.max' hSne : ℕ) : ℝ) * ψ w) := by ring
    _ ≤ D / H.aProd * (t * m) := mul_le_mul_of_nonneg_left hψw (by positivity)
    _ = D * t * m / H.aProd := by ring

theorem alt63_sum_fst (H : GCDGraph) (ψ : ℕ → ℝ) (hψ : ∀ q, 0 ≤ ψ q) (t : ℝ) (ht : 0 ≤ t)
    (m : ℕ) (hM : ∀ e ∈ H.E, Mqr ψ e.1 e.2 ≤ t * m) (bad : ℕ → Prop) [DecidablePred bad]
    (D : ℝ) (hD : 0 ≤ D)
    (hcount : ∀ x : ℝ, 1 ≤ x → (((Icc 1 ⌊x⌋₊).filter bad).card : ℝ) ≤ D * x) :
    ∑ e ∈ H.E.filter (fun e => bad (e.1 / H.aProd)), ψ e.2 ≤
      H.W.card * (D * t * m / H.aProd) := by
  classical
  have hmaps : ∀ e ∈ H.E.filter (fun e => bad (e.1 / H.aProd)), e.2 ∈ H.W := fun e he =>
    (Finset.mem_product.1 (H.E_sub (Finset.mem_filter.1 he).1)).2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc _ ≤ ∑ w ∈ H.W, D * t * m / H.aProd := by
        apply Finset.sum_le_sum
        intro w _
        rw [Finset.sum_congr rfl (g := fun _ => ψ w)
          (fun e he => by rw [(Finset.mem_filter.1 he).2]), Finset.sum_const, nsmul_eq_mul]
        apply alt63_fiber H ψ hψ t ht m hM bad D hD hcount w
        intro e he
        simp only [Finset.mem_filter] at he
        exact ⟨he.1.1, he.2, he.1.2⟩
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

theorem alt63_sum_snd (H : GCDGraph) (ψ : ℕ → ℝ) (hψ : ∀ q, 0 ≤ ψ q) (t : ℝ) (ht : 0 ≤ t)
    (m : ℕ) (hM : ∀ e ∈ H.E, Mqr ψ e.1 e.2 ≤ t * m) (bad : ℕ → Prop) [DecidablePred bad] :
    ∑ e ∈ H.E.filter (fun e => bad (e.2 / H.bProd)), ψ e.2 ≤
      (H.W.filter (fun w => bad (w / H.bProd))).card * (t * m / H.aProd) := by
  classical
  have hmaps : ∀ e ∈ H.E.filter (fun e => bad (e.2 / H.bProd)),
      e.2 ∈ H.W.filter (fun w => bad (w / H.bProd)) := fun e he =>
    Finset.mem_filter.2 ⟨(Finset.mem_product.1 (H.E_sub (Finset.mem_filter.1 he).1)).2,
      (Finset.mem_filter.1 he).2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc _ ≤ ∑ w ∈ H.W.filter (fun w => bad (w / H.bProd)), t * m / H.aProd := by
        apply Finset.sum_le_sum
        intro w _
        rw [Finset.sum_congr rfl (g := fun _ => ψ w)
          (fun e he => by rw [(Finset.mem_filter.1 he).2]), Finset.sum_const, nsmul_eq_mul]
        have h := alt63_fiber H ψ hψ t ht m hM (fun _ => True) 1 zero_le_one
          (fun x hx => by
            rw [Finset.filter_true_of_mem (fun _ _ => trivial), Nat.card_Icc, one_mul]
            simp only [add_tsub_cancel_right]
            exact Nat.floor_le (by linarith))
          w (((H.E.filter (fun e => bad (e.2 / H.bProd))).filter (fun e => e.2 = w)))
          (fun e he => by
            simp only [Finset.mem_filter] at he
            exact ⟨he.1.1, he.2, trivial⟩)
        rwa [one_mul] at h
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

theorem alt63_quality_le (H : GCDGraph) (ψ : ℕ → ℝ) (hψ : ∀ q, 0 ≤ ψ q) (hμ : H.μ = weight ψ)
    (z0 : ℝ) (hz0 : 0 < z0) (hz : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      z0 ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ) ^ ((31 : ℝ) / 30)) ^ 10)
    (hδ : 0 < H.density) (hHD : H.HighDegree) (w0 : ℕ) (hw0 : w0 ∈ H.W) :
    H.quality ≤ 100 / 81 / z0 * (∏ p ∈ H.P, (p : ℝ) ^ H.fgDist p) *
      ∑ e ∈ ((H.nbhdW w0) ×ˢ H.W).filter (· ∈ H.E), ψ e.1 * ψ e.2 := by
  classical
  have hq0 := H.alt63_quality_eq
  obtain ⟨hHD1, hHD2⟩ := hHD
  rw [Finset.prod_pow (s := H.P) (n := 2)] at hq0
  set δ := H.density with hδdef
  set SV := wsum H.μ H.V with hSV
  set SW := wsum H.μ H.W with hSW
  set X := ∏ p ∈ H.P, (p : ℝ) ^ H.fgDist p with hX
  set Pi1 := ∏ p ∈ H.P, (1 - (if H.f p = H.g p ∧ 1 ≤ H.f p then 1 / (p : ℝ) else 0)) with hPi1
  set Z := ∏ p ∈ H.P, (1 - 1 / (p : ℝ) ^ ((31 : ℝ) / 30)) ^ 10 with hZ
  set E2 := ((H.nbhdW w0) ×ˢ H.W).filter (· ∈ H.E) with hE2
  set Sψ := ∑ e ∈ E2, ψ e.1 * ψ e.2 with hSψ
  have hSV0 : 0 < SV := H.wsum_V_pos_of_density_pos hδ
  have hSW0 : 0 < SW := H.wsum_W_pos_of_density_pos hδ
  have hδ1 : δ ≤ 1 := H.density_le_one
  have hX0 : 0 ≤ X := Finset.prod_nonneg (fun p _ => by positivity)
  have hZz : z0 ≤ Z := hz H.P H.P_prime
  have hZ0 : 0 < Z := lt_of_lt_of_le hz0 hZz
  have hPi10 : 0 < Pi1 := by
    apply Finset.prod_pos
    intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (H.P_prime p hp).two_le
    split_ifs
    · have : (1 : ℝ) / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
      linarith
    · norm_num
  have hSig0 : 0 ≤ Sψ := Finset.sum_nonneg (fun e _ => mul_nonneg (hψ _) (hψ _))
  have hδ0 : 0 ≤ δ := H.density_nonneg
  have hwl : ∀ v, 0 < v → (∀ p ∈ H.P, H.f p = H.g p ∧ 1 ≤ H.f p → p.Prime ∧ p ∣ v) →
      weight ψ v ≤ ψ v * Pi1 := fun v hv hdv => alt63_weight_le ψ hψ H.P H.f H.g v hv hdv
  clear_value δ SV SW X Pi1 Z E2 Sψ

  have h1 : (9 * δ / 10 * SV) * (9 * δ / 10 * SW) ≤ esum H.μ E2 := by
    have heq : esum H.μ E2 = ∑ v ∈ H.nbhdW w0, H.μ v * wsum H.μ (H.nbhdV v) := by
      unfold esum wsum GCDGraph.nbhdV
      rw [hE2, Finset.sum_filter, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      split_ifs <;> simp
    rw [heq]
    calc (9 * δ / 10 * SV) * (9 * δ / 10 * SW) ≤ wsum H.μ (H.nbhdW w0) * (9 * δ / 10 * SW) :=
          mul_le_mul_of_nonneg_right (hHD2 w0 hw0) (by positivity)
      _ = ∑ v ∈ H.nbhdW w0, H.μ v * (9 * δ / 10 * SW) := by unfold wsum; rw [Finset.sum_mul]
      _ ≤ _ := Finset.sum_le_sum (fun v hv => mul_le_mul_of_nonneg_left
          (hHD1 v (Finset.mem_filter.1 hv).1) (H.μ_nonneg v))

  have hwnn : ∀ q, 0 ≤ weight ψ q := fun q =>
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hψ _)) (Nat.cast_nonneg _)
  have h2 : esum H.μ E2 ≤ Pi1 ^ 2 * Sψ := by
    unfold esum
    rw [hμ, hSψ, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e he
    rw [hE2] at he
    have heE : e ∈ H.E := (Finset.mem_filter.1 he).2
    obtain ⟨hv, hw⟩ := Finset.mem_product.1 (H.E_sub heE)
    have hv' : weight ψ e.1 ≤ ψ e.1 * Pi1 :=
      hwl e.1 (H.V_pos _ hv) (fun p hp hc =>
        ⟨H.P_prime p hp, (dvd_pow_self p (by omega : H.f p ≠ 0)).trans (H.dvd_V p hp _ hv)⟩)
    have hw' : weight ψ e.2 ≤ ψ e.2 * Pi1 :=
      hwl e.2 (H.W_pos _ hw) (fun p hp hc =>
        ⟨H.P_prime p hp, (dvd_pow_self p (by omega : H.g p ≠ 0)).trans (H.dvd_W p hp _ hw)⟩)
    calc weight ψ e.1 * weight ψ e.2 ≤ (ψ e.1 * Pi1) * (ψ e.2 * Pi1) :=
          mul_le_mul hv' hw' (hwnn _) (mul_nonneg (hψ _) hPi10.le)
      _ = Pi1 ^ 2 * (ψ e.1 * ψ e.2) := by ring

  have hA : δ ^ 10 * SV * SW ≤ 100 / 81 * (Pi1 ^ 2 * Sψ) := by
    have hδ10 : δ ^ 10 ≤ δ ^ 2 := pow_le_pow_of_le_one hδ0 hδ1 (by norm_num)
    calc δ ^ 10 * SV * SW ≤ δ ^ 2 * SV * SW := by
          have := mul_le_mul_of_nonneg_right hδ10 (mul_pos hSV0 hSW0).le
          linarith [this]
      _ = 100 / 81 * ((9 * δ / 10 * SV) * (9 * δ / 10 * SW)) := by ring
      _ ≤ 100 / 81 * (Pi1 ^ 2 * Sψ) := by
          apply mul_le_mul_of_nonneg_left (h1.trans h2) (by norm_num)
  rw [hq0]
  have hXZ : 0 ≤ X / (Pi1 ^ 2 * Z) := div_nonneg hX0 (mul_pos (pow_pos hPi10 2) hZ0).le
  calc δ ^ 10 * SV * SW * (X / (Pi1 ^ 2 * Z)) ≤ 100 / 81 * (Pi1 ^ 2 * Sψ) * (X / (Pi1 ^ 2 * Z)) :=
        mul_le_mul_of_nonneg_right hA hXZ
    _ = 100 / 81 * X * Sψ / Z := by field_simp
    _ ≤ 100 / 81 * X * Sψ / z0 := div_le_div_of_nonneg_left
          (mul_nonneg (mul_nonneg (by norm_num) hX0) hSig0) hz0 hZz
    _ = 100 / 81 / z0 * X * Sψ := by ring

theorem alt63_qH_le (ψ : ℕ → ℝ) (hψ : ∀ q, 0 ≤ ψ q) (t : ℝ) (ht : 0 ≤ t) (z0 : ℝ)
    (hz0 : 0 < z0) (hz : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      z0 ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ) ^ ((31 : ℝ) / 30)) ^ 10)
    (H : GCDGraph) (hμ : H.μ = weight ψ) (hδ : 0 < H.density) (hR : H.R = ∅)
    (hHD : H.HighDegree) (hM : ∀ e ∈ H.E, Mqr ψ e.1 e.2 ≤ t * Nat.gcd e.1 e.2)
    (B1 B2 : ℕ → Prop) [DecidablePred B1] [DecidablePred B2] (D1 D2 : ℝ) (hD1 : 0 ≤ D1)
    (hD2 : 0 ≤ D2)
    (hc1 : ∀ x : ℝ, 1 ≤ x → (((Icc 1 ⌊x⌋₊).filter B1).card : ℝ) ≤ D1 * x)
    (hc2 : ∀ x : ℝ, 1 ≤ x → (((Icc 1 ⌊x⌋₊).filter B2).card : ℝ) ≤ D2 * x)
    (hB : ∀ e ∈ H.E, B1 (e.1 / H.aProd) ∨ B2 (e.2 / H.bProd)) :
    H.quality ≤ 100 / 81 / z0 * (D1 + D2) * t ^ 2 := by
  classical
  set m := ∏ p ∈ H.P, p ^ min (H.f p) (H.g p) with hm
  have hM' : ∀ e ∈ H.E, Mqr ψ e.1 e.2 ≤ t * m := fun e he => by
    have := hM e he
    rwa [H.alt63_gcd_eq hR e he] at this
  have hWne : H.W.Nonempty := by
    rcases H.W.eq_empty_or_nonempty with h | h
    · have := H.wsum_W_pos_of_density_pos hδ
      rw [h] at this
      simp [wsum] at this
    · exact h
  have hw0 : H.W.max' hWne ∈ H.W := H.W.max'_mem hWne
  set w0 := H.W.max' hWne with hw0def
  have hw0pos : 0 < w0 := H.W_pos _ hw0
  have hw0R : (0 : ℝ) < w0 := by exact_mod_cast hw0pos
  have ha : 0 < H.aProd := alt63_prod_pos H.P H.f H.P_prime
  have hb : 0 < H.bProd := alt63_prod_pos H.P H.g H.P_prime
  have haR : (0 : ℝ) < H.aProd := by exact_mod_cast ha
  have hbR : (0 : ℝ) < H.bProd := by exact_mod_cast hb
  have hmR : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hq := alt63_quality_le H ψ hψ hμ z0 hz0 hz hδ hHD w0 hw0
  set E2 := ((H.nbhdW w0) ×ˢ H.W).filter (· ∈ H.E) with hE2
  set X := ∏ p ∈ H.P, (p : ℝ) ^ H.fgDist p with hX
  have hX0 : 0 ≤ X := Finset.prod_nonneg (fun p _ => by positivity)

  have hSig1 : ∑ e ∈ E2, ψ e.1 * ψ e.2 ≤ (t * m / w0) * ∑ e ∈ H.E, ψ e.2 := by
    calc ∑ e ∈ E2, ψ e.1 * ψ e.2 ≤ ∑ e ∈ E2, (t * m / w0) * ψ e.2 := by
          apply Finset.sum_le_sum
          intro e he
          apply mul_le_mul_of_nonneg_right _ (hψ _)
          obtain ⟨he1, -⟩ := Finset.mem_filter.1 he
          obtain ⟨hv, -⟩ := Finset.mem_product.1 he1
          have hvw0 : (e.1, w0) ∈ H.E := (Finset.mem_filter.1 hv).2
          have h := hM' _ hvw0
          unfold Mqr at h
          rw [le_div_iff₀ hw0R, mul_comm]
          exact le_trans (le_max_left _ _) h
      _ = (t * m / w0) * ∑ e ∈ E2, ψ e.2 := by rw [Finset.mul_sum]
      _ ≤ (t * m / w0) * ∑ e ∈ H.E, ψ e.2 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg (fun e he => (Finset.mem_filter.1 he).2)
            (fun e _ _ => hψ _)
  have hEeq : H.E.filter (fun e => B1 (e.1 / H.aProd)) ∪
      H.E.filter (fun e => B2 (e.2 / H.bProd)) = H.E := by
    rw [← Finset.filter_or]
    exact Finset.filter_true_of_mem hB
  have hSig2 : ∑ e ∈ H.E, ψ e.2 ≤ ∑ e ∈ H.E.filter (fun e => B1 (e.1 / H.aProd)), ψ e.2 +
      ∑ e ∈ H.E.filter (fun e => B2 (e.2 / H.bProd)), ψ e.2 := by
    calc ∑ e ∈ H.E, ψ e.2 = ∑ e ∈ (H.E.filter (fun e => B1 (e.1 / H.aProd)) ∪
          H.E.filter (fun e => B2 (e.2 / H.bProd))), ψ e.2 := by rw [hEeq]
      _ ≤ _ := alt84_sum_union_le _ _ (fun e : ℕ × ℕ => ψ e.2) (fun _ => hψ _)
  have hS1 := alt63_sum_fst H ψ hψ t ht m hM' B1 D1 hD1 hc1
  have hS2 := alt63_sum_snd H ψ hψ t ht m hM' B2
  have hbdvd : ∀ w ∈ H.W, H.bProd ∣ w := fun w hw =>
    alt63_prod_dvd H.P H.g H.P_prime w (H.W_pos w hw).ne' (fun p hp => H.dvd_W p hp w hw)
  have hWc : (H.W.card : ℝ) ≤ (w0 : ℝ) / H.bProd :=
    alt63_card_dvd_le H.W H.bProd w0 hb
      (fun w hw => ⟨H.W_pos w hw, hbdvd w hw, H.W.le_max' w hw⟩)
  have hW2 : ((H.W.filter (fun w => B2 (w / H.bProd))).card : ℝ) ≤
      D2 * ((w0 : ℝ) / H.bProd) := by
    apply alt63_count _ H.bProd w0 hb B2 D2 hD2 hc2
    intro w hw
    obtain ⟨hw, hb2⟩ := Finset.mem_filter.1 hw
    exact ⟨H.W_pos w hw, hbdvd w hw, H.W.le_max' w hw, hb2⟩
  have hXm : X * (m : ℝ) ^ 2 = (H.aProd : ℝ) * H.bProd := by
    have h := congrArg (Nat.cast : ℕ → ℝ) H.alt63_X_mul
    push_cast at h
    rw [hX, hm]
    push_cast
    exact h
  clear_value X E2
  have hK : 0 ≤ 100 / 81 / z0 * X := mul_nonneg (by positivity) hX0
  have htm : 0 ≤ t * m / w0 := div_nonneg (mul_nonneg ht hmR) hw0R.le
  have htma : 0 ≤ t * m / H.aProd := div_nonneg (mul_nonneg ht hmR) haR.le
  have hD1a : 0 ≤ D1 * t * m / H.aProd := div_nonneg (mul_nonneg (mul_nonneg hD1 ht) hmR) haR.le
  calc H.quality ≤ 100 / 81 / z0 * X * ∑ e ∈ E2, ψ e.1 * ψ e.2 := hq
    _ ≤ 100 / 81 / z0 * X * ((t * m / w0) * (H.W.card * (D1 * t * m / H.aProd) +
          (H.W.filter (fun w => B2 (w / H.bProd))).card * (t * m / H.aProd))) := by
        apply mul_le_mul_of_nonneg_left _ hK
        exact hSig1.trans (mul_le_mul_of_nonneg_left (hSig2.trans (add_le_add hS1 hS2)) htm)
    _ ≤ 100 / 81 / z0 * X * ((t * m / w0) * (((w0 : ℝ) / H.bProd) * (D1 * t * m / H.aProd) +
          (D2 * ((w0 : ℝ) / H.bProd)) * (t * m / H.aProd))) := by
        apply mul_le_mul_of_nonneg_left _ hK
        apply mul_le_mul_of_nonneg_left _ htm
        exact add_le_add (mul_le_mul_of_nonneg_right hWc hD1a)
          (mul_le_mul_of_nonneg_right hW2 htma)
    _ = 100 / 81 / z0 * (D1 + D2) * t ^ 2 * (X * (m : ℝ) ^ 2 / (H.aProd * H.bProd)) := by
        field_simp
    _ = 100 / 81 / z0 * (D1 + D2) * t ^ 2 := by
        rw [hXm, div_self (mul_pos haR hbR).ne', mul_one]

set_option maxRecDepth 100000 in
theorem prop63 : ∃ C : ℝ, 0 < C ∧ ∀ (ψ : ℕ → ℝ), (∀ q, 0 ≤ ψ q) → ∀ t : ℝ, 1 ≤ t →
    ∀ G : GCDGraph, G.μ = weight ψ → G.P = ∅ → G.V = G.W → wsum G.μ G.V ≤ 2 →
      (∀ e ∈ G.E, Mqr ψ e.1 e.2 ≤ t * Nat.gcd e.1 e.2 ∧ 10 ≤ Lsum t e.1 e.2) →
      esum G.μ G.E ≤ C / t := by
  classical
  obtain ⟨c, hc, h71⟩ := GCDGraph.prop71
  obtain ⟨z0, hz0, hz⟩ := alt63_zeta_bound
  obtain ⟨CA, hCA, hA⟩ := card_many_large_prime_factors_le
  have hT0 : 0 < T0 := by unfold T0; positivity
  have hf12 : (0 : ℝ) < (Nat.factorial 12 : ℝ) := by exact_mod_cast Nat.factorial_pos 12
  refine ⟨4 * T0 + 4 + 100 / 81 / z0 / c + 2 * (100 / 81 / z0) * CA * (Nat.factorial 12 : ℝ) / c,
    by positivity, ?_⟩
  intro ψ hψ t ht G hμ hP hVW hS hE
  set K := 100 / 81 / z0 with hKdef
  have hK : 0 < K := by positivity
  have ht0 : 0 < t := by linarith
  have hS0 : 0 ≤ wsum G.μ G.V := GCDGraph.alt_wsum_nonneg G.μ_nonneg _
  have hesum : esum G.μ G.E = G.density * (wsum G.μ G.V * wsum G.μ G.V) := by
    rw [alt63_esum_eq, hVW]
  have hqG : G.quality = G.density ^ 9 * esum G.μ G.E := by
    unfold GCDGraph.quality
    rw [hP, Finset.prod_empty, hesum, hVW]
    ring
  have hδ0 : 0 ≤ G.density := G.density_nonneg
  have hδ1 : G.density ≤ 1 := G.density_le_one
  have hE0 : 0 ≤ esum G.μ G.E := GCDGraph.alt_esum_nonneg G.μ_nonneg _
  have hSS0 : 0 ≤ wsum G.μ G.V * wsum G.μ G.V := mul_nonneg hS0 hS0
  have hSS : wsum G.μ G.V * wsum G.μ G.V ≤ 4 := by nlinarith
  have hE4 : esum G.μ G.E ≤ 4 := by
    rw [hesum]
    calc G.density * (wsum G.μ G.V * wsum G.μ G.V) ≤ 1 * 4 :=
          mul_le_mul hδ1 hSS hSS0 zero_le_one
      _ = 4 := one_mul 4
  have hB1 : 0 ≤ K / c := by positivity
  have hB2 : 0 ≤ 2 * K * CA * (Nat.factorial 12 : ℝ) / c := by positivity
  rw [le_div_iff₀ ht0]

  by_cases htT : t ≤ T0
  · have : esum G.μ G.E * t ≤ 4 * T0 :=
      mul_le_mul hE4 htT ht0.le (by norm_num)
    linarith
  push Not at htT
  by_cases hδt : G.density * t < 1
  · have : esum G.μ G.E * t ≤ 4 := by
      rw [hesum]
      calc G.density * (wsum G.μ G.V * wsum G.μ G.V) * t =
            (G.density * t) * (wsum G.μ G.V * wsum G.μ G.V) := by ring
        _ ≤ 1 * 4 := mul_le_mul hδt.le hSS hSS0 zero_le_one
        _ = 4 := one_mul 4
    linarith
  push Not at hδt
  have hδpos : 0 < G.density := by
    rcases hδ0.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hδt; linarith
  have h10 : 10 * G.density ^ (-(1 : ℝ) / 50) ≤ t := by
    have hs0 : 0 < G.density ^ (-(1 : ℝ) / 50) := Real.rpow_pos_of_pos hδpos _
    have hs50 : (G.density ^ (-(1 : ℝ) / 50)) ^ (50 : ℕ) = G.density⁻¹ := by
      rw [← Real.rpow_mul_natCast hδpos.le,
        show (-(1 : ℝ) / 50 * ((50 : ℕ) : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
    have hs50t : (G.density ^ (-(1 : ℝ) / 50)) ^ (50 : ℕ) ≤ t := by
      rw [hs50]
      calc G.density⁻¹ ≤ G.density⁻¹ * (G.density * t) :=
            le_mul_of_one_le_right (inv_nonneg.2 hδ0) hδt
        _ = t := by field_simp
    by_contra hcon
    push Not at hcon
    have h1 : t / 10 < G.density ^ (-(1 : ℝ) / 50) := by linarith
    have h2 : (t / 10) ^ (50 : ℕ) < (G.density ^ (-(1 : ℝ) / 50)) ^ (50 : ℕ) :=
      pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
    have h3 : t ≤ (t / 10) ^ (50 : ℕ) := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      have ht49 : (10 : ℝ) ^ 50 ≤ t ^ (49 : ℕ) := by
        have h1' : (10 : ℝ) ^ 50 ≤ T0 := by
          unfold T0; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
        have h2' : t ≤ t ^ (49 : ℕ) := le_self_pow₀ ht (by norm_num)
        linarith
      calc t * 10 ^ 50 ≤ t * t ^ 49 := mul_le_mul_of_nonneg_left ht49 ht0.le
        _ = t ^ 50 := by ring
    linarith
  have hL : ∀ e ∈ G.E, 10 ≤ Lsum t e.1 e.2 := fun e he => (hE e he).2
  obtain ⟨G', hs, hδ', hR', hHD', hcase⟩ := h71 G t hP hδpos hL h10 htT
  have hμ' : G'.μ = weight ψ := hs.1.trans hμ
  have hM' : ∀ e ∈ G'.E, Mqr ψ e.1 e.2 ≤ t * Nat.gcd e.1 e.2 := fun e he =>
    (hE e (hs.2.2.2.1 he)).1
  have hu9 : 1 ≤ (G.density * t) ^ 9 := one_le_pow₀ hδt
  rcases hcase with h | h
  ·
    have hq' := alt63_qH_le ψ hψ t ht0.le z0 hz0 hz G' hμ' hδ' hR' hHD' hM'
      (fun _ => False) (fun _ => True) 0 1 le_rfl zero_le_one
      (fun x _ => by simp)
      (fun x hx => by
        rw [Finset.filter_true_of_mem (fun _ _ => trivial), Nat.card_Icc, one_mul]
        simp only [add_tsub_cancel_right]
        exact Nat.floor_le (by linarith))
      (fun e _ => Or.inr trivial)
    have hu : 1 ≤ (G.density * t) ^ 10 := one_le_pow₀ hδt
    have hcE : 0 ≤ c * esum G.μ G.E * t ^ 40 :=
      mul_nonneg (mul_nonneg hc.le hE0) (by positivity)
    have hA1 : c * esum G.μ G.E * t ^ 40 * (G.density * t) ^ 10 ≤ K * t ^ 2 := by
      have h' := h.trans hq'
      rw [hqG] at h'
      calc c * esum G.μ G.E * t ^ 40 * (G.density * t) ^ 10 =
            c * G.density * t ^ 50 * (G.density ^ 9 * esum G.μ G.E) := by ring
        _ ≤ K * (0 + 1) * t ^ 2 := h'
        _ = K * t ^ 2 := by ring
    have hA2 : c * esum G.μ G.E * t ^ 40 ≤ K * t ^ 2 :=
      le_trans (le_mul_of_one_le_right hcE hu) hA1
    have hA3 : c * esum G.μ G.E * t ^ 38 ≤ K := by
      have h' : (c * esum G.μ G.E * t ^ 38) * t ^ 2 ≤ K * t ^ 2 := by
        calc (c * esum G.μ G.E * t ^ 38) * t ^ 2 = c * esum G.μ G.E * t ^ 40 := by ring
          _ ≤ _ := hA2
      exact le_of_mul_le_mul_right h' (by positivity)
    have hA4 : c * (esum G.μ G.E * t) ≤ K := by
      have h' : t ≤ t ^ 38 := le_self_pow₀ ht (by norm_num)
      calc c * (esum G.μ G.E * t) ≤ c * (esum G.μ G.E * t ^ 38) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h' hE0) hc.le
        _ = c * esum G.μ G.E * t ^ 38 := by ring
        _ ≤ K := hA3
    have : esum G.μ G.E * t ≤ K / c := by
      rw [le_div_iff₀ hc]; linarith
    have : (0 : ℝ) ≤ 4 * T0 := by positivity
    linarith
  ·
    set bad : ℕ → Prop := fun n : ℕ =>
      (2 : ℝ) ≤ ∑ p ∈ n.primeFactors.filter (fun p : ℕ => t ≤ (p : ℝ)), (1 : ℝ) / p with hbad
    set D := CA * Real.exp (-(t ^ Real.exp (2 - 1))) with hD
    have hD0 : 0 ≤ D := by positivity
    have hcount : ∀ x : ℝ, 1 ≤ x → (((Icc 1 ⌊x⌋₊).filter bad).card : ℝ) ≤ D * x := by
      intro x hx
      have h' := hA x t 2 hx ht (by norm_num) (by norm_num)
      calc (((Icc 1 ⌊x⌋₊).filter bad).card : ℝ) ≤ CA * x * Real.exp (-(t ^ Real.exp (2 - 1))) := by
            convert h' using 3
        _ = D * x := by rw [hD]; ring
    have hB : ∀ e ∈ G'.E, bad (e.1 / G'.aProd) ∨ bad (e.2 / G'.bProd) := by
      intro e he
      have hL4 := h.2 e he
      obtain ⟨hv, hw⟩ := Finset.mem_product.1 (G'.E_sub he)
      have hx : 0 < e.1 / G'.aProd :=
        Nat.div_pos (Nat.le_of_dvd (G'.V_pos _ hv) (alt63_prod_dvd G'.P G'.f G'.P_prime _
          (G'.V_pos _ hv).ne' (fun p hp => G'.dvd_V p hp _ hv)))
          (alt63_prod_pos G'.P G'.f G'.P_prime)
      have hy : 0 < e.2 / G'.bProd :=
        Nat.div_pos (Nat.le_of_dvd (G'.W_pos _ hw) (alt63_prod_dvd G'.P G'.g G'.P_prime _
          (G'.W_pos _ hw).ne' (fun p hp => G'.dvd_W p hp _ hw)))
          (alt63_prod_pos G'.P G'.g G'.P_prime)
      have hsplit := alt63_Lsum_split t _ _ hx hy
      by_contra hcon
      simp only [hbad, not_or, not_le] at hcon
      linarith [hcon.1, hcon.2]
    have hq' := alt63_qH_le ψ hψ t ht0.le z0 hz0 hz G' hμ' hδ' hR' hHD' hM'
      bad bad D D hD0 hD0 hcount hcount hB
    have hEq : esum G.μ G.E ≤ t ^ 9 * G.quality := by
      rw [hqG]
      calc esum G.μ G.E = 1 * esum G.μ G.E := (one_mul _).symm
        _ ≤ (G.density * t) ^ 9 * esum G.μ G.E := mul_le_mul_of_nonneg_right hu9 hE0
        _ = t ^ 9 * (G.density ^ 9 * esum G.μ G.E) := by ring
    have hexp : Real.exp (-(t ^ Real.exp (2 - 1))) ≤ Real.exp (-t) := by
      apply Real.exp_le_exp.2
      have : t ≤ t ^ Real.exp (2 - 1) :=
        Real.self_le_rpow_of_one_le ht (Real.one_le_exp (by norm_num))
      linarith
    have hfac : t ^ 12 * Real.exp (-t) ≤ (Nat.factorial 12 : ℝ) := by
      have h' := Real.pow_div_factorial_le_exp _ ht0.le 12
      rw [div_le_iff₀ hf12] at h'
      calc t ^ 12 * Real.exp (-t) ≤ Real.exp t * (Nat.factorial 12 : ℝ) * Real.exp (-t) :=
            mul_le_mul_of_nonneg_right h' (Real.exp_pos _).le
        _ = (Nat.factorial 12 : ℝ) * (Real.exp t * Real.exp (-t)) := by ring
        _ = (Nat.factorial 12 : ℝ) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hmain : c * (esum G.μ G.E * t) ≤ 2 * K * CA * (Nat.factorial 12 : ℝ) := by
      calc c * (esum G.μ G.E * t) ≤ c * (t ^ 9 * G.quality * t) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hEq ht0.le) hc.le
        _ = t ^ 10 * (c * G.quality) := by ring
        _ ≤ t ^ 10 * (K * (D + D) * t ^ 2) :=
            mul_le_mul_of_nonneg_left (h.1.trans hq') (by positivity)
        _ = 2 * K * CA * (t ^ 12 * Real.exp (-(t ^ Real.exp (2 - 1)))) := by rw [hD]; ring
        _ ≤ 2 * K * CA * (t ^ 12 * Real.exp (-t)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_left hexp (by positivity)
        _ ≤ 2 * K * CA * (Nat.factorial 12 : ℝ) :=
            mul_le_mul_of_nonneg_left hfac (by positivity)
    have : esum G.μ G.E * t ≤ 2 * K * CA * (Nat.factorial 12 : ℝ) / c := by
      rw [le_div_iff₀ hc]; linarith
    have : (0 : ℝ) ≤ 4 * T0 := by positivity
    linarith

theorem prop54 : ∃ C : ℝ, 0 < C ∧ ∀ (ψ : ℕ → ℝ), (∀ q, 0 ≤ ψ q) → ∀ X Y : ℕ, 1 ≤ X →
    ∑ q ∈ Icc X Y, weight ψ q ≤ 2 → ∀ t : ℝ, 1 ≤ t →
      ∑ e ∈ Et ψ X Y t, weight ψ e.1 * weight ψ e.2 ≤ C / t := by
  obtain ⟨C, hC, h63⟩ := prop63
  refine ⟨C, hC, ?_⟩
  intro ψ hψ X Y hX hsum t ht
  let G : GCDGraph :=
    { μ := weight ψ
      V := Icc X Y
      W := Icc X Y
      E := Et ψ X Y t
      P := ∅
      f := fun _ => 0
      g := fun _ => 0
      μ_nonneg := fun q => div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hψ _)) (Nat.cast_nonneg _)
      V_pos := fun v hv => by have := (Finset.mem_Icc.1 hv).1; omega
      W_pos := fun v hv => by have := (Finset.mem_Icc.1 hv).1; omega
      E_sub := Finset.filter_subset _ _
      P_prime := fun p hp => absurd hp (Finset.notMem_empty p)
      dvd_V := fun p hp => absurd hp (Finset.notMem_empty p)
      dvd_W := fun p hp => absurd hp (Finset.notMem_empty p)
      gcd_E := fun p hp => absurd hp (Finset.notMem_empty p)
      exact_V := fun p hp => absurd hp (Finset.notMem_empty p)
      exact_W := fun p hp => absurd hp (Finset.notMem_empty p) }
  exact h63 ψ hψ t ht G rfl rfl rfl hsum (fun e he => (Finset.mem_filter.1 he).2)

end DuffinSchaeffer

end

section
 

open Finset

namespace DuffinSchaeffer

namespace CoprimeSieveAux

lemma totient_real (n : ℕ) :
    (Nat.totient n : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / p) := by
  have h := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors n)
  simp only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
    Rat.cast_inv] at h
  simpa [one_div] using h

lemma prime_factor_bounds {p : ℕ} (hp : p.Prime) :
    0 < 1 - (1 : ℝ) / p ∧ 1 - (1 : ℝ) / p ≤ 1 ∧ 1 / 2 ≤ 1 - (1 : ℝ) / p := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h3 : (1 : ℝ) / p ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h4 : 0 ≤ (1 : ℝ) / p := by positivity
  refine ⟨by linarith, by linarith, by linarith⟩

lemma one_le_factor {p : ℕ} (hp : p.Prime) : 1 ≤ (1 - (1 : ℝ) / p)⁻¹ := by
  obtain ⟨h1, h2, -⟩ := prime_factor_bounds hp
  exact (one_le_inv₀ h1).mpr h2

 
noncomputable def R (n : ℕ) : ℝ := (n : ℝ) / Nat.totient n

lemma R_nonneg (n : ℕ) : 0 ≤ R n := by unfold R; positivity

lemma R_eq {n : ℕ} (hn : n ≠ 0) : R n = ∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / p)⁻¹ := by
  rw [R, totient_real, prod_inv_distrib]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [div_mul_eq_div_div, div_self this, one_div]

lemma R_mono {d n : ℕ} (hd : d ∣ n) (hn : n ≠ 0) : R d ≤ R n := by
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  rw [R_eq hd0, R_eq hn]
  have hsub : d.primeFactors ⊆ n.primeFactors := Nat.primeFactors_mono hd hn
  rw [← prod_sdiff hsub]
  have h1 : (1 : ℝ) ≤ ∏ p ∈ n.primeFactors \ d.primeFactors, (1 - (1 : ℝ) / p)⁻¹ := by
    calc (1 : ℝ) = ∏ p ∈ n.primeFactors \ d.primeFactors, (1 : ℝ) := by simp
      _ ≤ _ := prod_le_prod₀ (fun _ _ => zero_le_one)
          (fun p hp => one_le_factor (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1))
  have h2 : 0 ≤ ∏ p ∈ d.primeFactors, (1 - (1 : ℝ) / p)⁻¹ :=
    prod_nonneg (fun p hp => by linarith [one_le_factor (Nat.prime_of_mem_primeFactors hp)])
  nlinarith

lemma R_primePow {d : ℕ} (hd : IsPrimePow d) : R d ≤ 2 := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff d).mp hd
  rw [R_eq (pow_ne_zero _ hp.ne_zero), Nat.primeFactors_prime_pow hk.ne' hp, prod_singleton]
  obtain ⟨h1, -, h3⟩ := prime_factor_bounds hp
  rw [inv_le_comm₀ h1 (by norm_num)]
  have : (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
  linarith

lemma R_mul_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : R (a * b) ≤ R a * R b := by
  unfold R
  have hta : (0 : ℝ) < Nat.totient a := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero ha)
  have htb : (0 : ℝ) < Nat.totient b := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hb)
  have hsup : (Nat.totient a : ℝ) * Nat.totient b ≤ Nat.totient (a * b) := by
    exact_mod_cast Nat.totient_super_multiplicative a b
  rw [div_mul_div_comm, Nat.cast_mul]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hsup

 
noncomputable def F (m : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n.Coprime m then R n else 0, by simp [R]⟩

lemma F_apply (m n : ℕ) : F m n = if n.Coprime m then R n else 0 := rfl

lemma F_nonneg (m n : ℕ) : 0 ≤ F m n := by
  rw [F_apply]; split_ifs
  · exact R_nonneg n
  · exact le_refl 0

lemma F_mul_log_le (m n : ℕ) :
    F m n * Real.log n ≤ 2 * (ArithmeticFunction.vonMangoldt * F m) n := by
  rw [← ArithmeticFunction.vonMangoldt_sum, mul_sum, ArithmeticFunction.mul_apply]
  have hd := Nat.sum_divisorsAntidiagonal
    (fun a b => ArithmeticFunction.vonMangoldt a * F m b) (n := n)
  rw [hd, mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hid : i ∣ n := Nat.dvd_of_mem_divisors hi
  have hn0 : n ≠ 0 := (Nat.mem_divisors.mp hi).2
  have hi0 : i ≠ 0 := (Nat.pos_of_mem_divisors hi).ne'
  have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt i := ArithmeticFunction.vonMangoldt_nonneg
  by_cases h0 : ArithmeticFunction.vonMangoldt i = 0
  · rw [h0]; simp
  have hpp : IsPrimePow i := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp h0
  have hk0 : n / i ≠ 0 :=
    (Nat.div_pos (Nat.divisor_le hi) (Nat.pos_of_ne_zero hi0)).ne'
  have key : F m n ≤ 2 * F m (n / i) := by
    rw [F_apply, F_apply]
    by_cases h1 : n.Coprime m
    · have h2 : (n / i).Coprime m := Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hid) h1
      rw [if_pos h1, if_pos h2]
      calc R n = R (i * (n / i)) := by rw [Nat.mul_div_cancel' hid]
        _ ≤ R i * R (n / i) := R_mul_le hi0 hk0
        _ ≤ 2 * R (n / i) := mul_le_mul_of_nonneg_right (R_primePow hpp) (R_nonneg _)
    · rw [if_neg h1]
      split_ifs
      · linarith [R_nonneg (n / i)]
      · norm_num
  calc F m n * ArithmeticFunction.vonMangoldt i
      = ArithmeticFunction.vonMangoldt i * F m n := mul_comm _ _
    _ ≤ ArithmeticFunction.vonMangoldt i * (2 * F m (n / i)) := mul_le_mul_of_nonneg_left key hΛ
    _ = 2 * (ArithmeticFunction.vonMangoldt i * F m (n / i)) := by ring

lemma sum_F_log_le (m N : ℕ) :
    ∑ n ∈ Ioc 0 N, F m n * Real.log n ≤
      2 * (Real.log 4 + 4) * N * ∑ n ∈ Ioc 0 N, F m n / n := by
  calc ∑ n ∈ Ioc 0 N, F m n * Real.log n
      ≤ ∑ n ∈ Ioc 0 N, 2 * (ArithmeticFunction.vonMangoldt * F m) n :=
        sum_le_sum fun n _ => F_mul_log_le m n
    _ = 2 * ∑ n ∈ Ioc 0 N, (F m * ArithmeticFunction.vonMangoldt) n := by
        rw [← mul_sum, mul_comm ArithmeticFunction.vonMangoldt (F m)]
    _ = 2 * ∑ k ∈ Ioc 0 N, F m k * ∑ j ∈ Ioc 0 (N / k), ArithmeticFunction.vonMangoldt j := by
        rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
    _ ≤ 2 * ∑ k ∈ Ioc 0 N, F m k * ((Real.log 4 + 4) * ((N : ℝ) / k)) := by
        gcongr with k hk
        · exact F_nonneg m k
        · have h1 : ∑ j ∈ Ioc 0 (N / k), ArithmeticFunction.vonMangoldt j =
              Chebyshev.psi ((N / k : ℕ) : ℝ) := by
            simp [Chebyshev.psi]
          rw [h1]
          calc Chebyshev.psi ((N / k : ℕ) : ℝ) ≤ (Real.log 4 + 4) * ((N / k : ℕ) : ℝ) :=
                Chebyshev.psi_le_const_mul_self (by positivity)
            _ ≤ (Real.log 4 + 4) * ((N : ℝ) / k) := by
                gcongr
                exact Nat.cast_div_le
    _ = 2 * (Real.log 4 + 4) * N * ∑ n ∈ Ioc 0 N, F m n / n := by
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun k _ => by ring

lemma sum_F_logN_le (m N : ℕ) :
    (∑ n ∈ Ioc 0 N, F m n) * Real.log N ≤
      (2 * (Real.log 4 + 4) + 1) * N * ∑ n ∈ Ioc 0 N, F m n / n := by
  have h : ∀ n ∈ Ioc 0 N, F m n * Real.log N ≤ F m n * Real.log n + N * (F m n / n) := by
    intro n hn
    simp only [mem_Ioc] at hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.1
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le hn.1 hn.2)
    have hlog : Real.log N ≤ Real.log n + N / n := by
      have e : Real.log N = Real.log n + Real.log ((N : ℝ) / n) := by
        rw [Real.log_div hN0.ne' hn0.ne']; ring
      have h2 : Real.log ((N : ℝ) / n) ≤ N / n :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      linarith
    have := F_nonneg m n
    calc F m n * Real.log N ≤ F m n * (Real.log n + N / n) := mul_le_mul_of_nonneg_left hlog this
      _ = _ := by ring
  have hA := sum_F_log_le m N
  have e2 : (2 * (Real.log 4 + 4) + 1) * N * ∑ n ∈ Ioc 0 N, F m n / n =
      2 * (Real.log 4 + 4) * N * (∑ n ∈ Ioc 0 N, F m n / n) +
        N * ∑ n ∈ Ioc 0 N, F m n / n := by ring
  calc (∑ n ∈ Ioc 0 N, F m n) * Real.log N = ∑ n ∈ Ioc 0 N, F m n * Real.log N := sum_mul _ _ _
    _ ≤ ∑ n ∈ Ioc 0 N, (F m n * Real.log n + N * (F m n / n)) := sum_le_sum h
    _ = ∑ n ∈ Ioc 0 N, F m n * Real.log n + N * ∑ n ∈ Ioc 0 N, F m n / n := by
        rw [sum_add_distrib, mul_sum]
    _ ≤ _ := by rw [e2]; linarith

 
noncomputable def f (n : ℕ) : ℝ := 1 / (Nat.totient n : ℝ)

lemma f_nonneg (n : ℕ) : 0 ≤ f n := by unfold f; positivity

lemma f_one : f 1 = 1 := by simp [f]

lemma f_mul {a b : ℕ} (h : Nat.Coprime a b) : f (a * b) = f a * f b := by
  simp [f, Nat.totient_mul h, mul_comm]

lemma f_pow_succ {p : ℕ} (hp : p.Prime) (k : ℕ) :
    f (p ^ (k + 1)) = (1 / ((p : ℝ) - 1)) * (1 / (p : ℝ)) ^ k := by
  rw [f, Nat.totient_prime_pow_succ hp, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_le,
    Nat.cast_one, one_div_pow, div_mul_div_comm, one_mul, mul_comm]

lemma hasSum_f_pow {p : ℕ} (hp : p.Prime) :
    HasSum (fun k => f (p ^ k)) (1 / ((p : ℝ) - 1) * (1 - 1 / (p : ℝ))⁻¹ + 1) := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hr0 : 0 ≤ 1 / (p : ℝ) := by positivity
  have hr1 : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hg := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (1 / ((p : ℝ) - 1))
  have hg' : HasSum (fun k => f (p ^ (k + 1))) (1 / ((p : ℝ) - 1) * (1 - 1 / (p : ℝ))⁻¹) := by
    have : (fun k => f (p ^ (k + 1))) = fun k => (1 / ((p : ℝ) - 1)) * (1 / (p : ℝ)) ^ k := by
      funext k; exact f_pow_succ hp k
    rw [this]; exact hg
  refine (hasSum_nat_add_iff' 1).mp ?_
  rw [sum_range_one, pow_zero, f_one, add_sub_cancel_right]
  exact hg'

lemma euler_factor_le {p : ℕ} (hp : p.Prime) :
    1 / ((p : ℝ) - 1) * (1 - 1 / (p : ℝ))⁻¹ + 1 ≤
      (1 - 1 / (p : ℝ))⁻¹ * (1 + 2 * ((p : ℝ) ^ 2)⁻¹) := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  set q : ℝ := (p : ℝ) with hq
  have hq0 : q ≠ 0 := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have e1 : (1 - 1 / q)⁻¹ = q / (q - 1) := by rw [one_sub_div hq0, inv_div]
  rw [e1]
  have key : q / (q - 1) * (1 + 2 * (q ^ 2)⁻¹) - (1 / (q - 1) * (q / (q - 1)) + 1) =
      (q - 2) / (q * (q - 1) ^ 2) := by
    field_simp
    ring
  have : 0 ≤ (q - 2) / (q * (q - 1) ^ 2) := div_nonneg (by linarith) (by positivity)
  linarith

lemma prod_euler_le (N : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ p ≤ N) :
    ∏ p ∈ s, (1 / ((p : ℝ) - 1) * (1 - 1 / (p : ℝ))⁻¹ + 1) ≤
      Real.exp 4 * ∏ p ∈ s, (1 - 1 / (p : ℝ))⁻¹ := by
  have hnn : 0 ≤ ∏ p ∈ s, (1 - 1 / (p : ℝ))⁻¹ :=
    prod_nonneg fun p hp => by linarith [one_le_factor (hs p hp).1]
  calc ∏ p ∈ s, (1 / ((p : ℝ) - 1) * (1 - 1 / (p : ℝ))⁻¹ + 1)
      ≤ ∏ p ∈ s, ((1 - 1 / (p : ℝ))⁻¹ * (1 + 2 * ((p : ℝ) ^ 2)⁻¹)) := by
        refine prod_le_prod₀ (fun p hp => ?_) (fun p hp => euler_factor_le (hs p hp).1)
        have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hs p hp).1.two_le
        have : 0 ≤ 1 / ((p : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
        have := one_le_factor (hs p hp).1
        positivity
    _ = (∏ p ∈ s, (1 - 1 / (p : ℝ))⁻¹) * ∏ p ∈ s, (1 + 2 * ((p : ℝ) ^ 2)⁻¹) := prod_mul_distrib
    _ ≤ (∏ p ∈ s, (1 - 1 / (p : ℝ))⁻¹) * Real.exp 4 := by
        refine mul_le_mul_of_nonneg_left ?_ hnn
        calc ∏ p ∈ s, (1 + 2 * ((p : ℝ) ^ 2)⁻¹) ≤ ∏ p ∈ s, Real.exp (2 * ((p : ℝ) ^ 2)⁻¹) :=
              prod_le_prod₀ (fun p _ => by positivity)
                (fun p _ => by linarith [Real.add_one_le_exp (2 * ((p : ℝ) ^ 2)⁻¹)])
          _ = Real.exp (∑ p ∈ s, 2 * ((p : ℝ) ^ 2)⁻¹) := (Real.exp_sum _ _).symm
          _ ≤ Real.exp 4 := by
              apply Real.exp_le_exp.mpr
              rw [← mul_sum]
              have hsub : s ⊆ Ioo 0 (N + 1) := fun p hp => by
                have := hs p hp
                simp only [mem_Ioo]
                exact ⟨this.1.pos, by omega⟩
              have h1 := sum_le_sum_of_subset_of_nonneg hsub
                (f := fun i : ℕ => ((i : ℝ) ^ 2)⁻¹) (fun i _ _ => by positivity)
              have h2 := sum_Ioo_inv_sq_le (α := ℝ) 0 (N + 1)
              norm_num at h2
              linarith
    _ = _ := mul_comm _ _

lemma sum_F_div_le (m N : ℕ) :
    ∑ n ∈ Ioc 0 N, F m n / n ≤
      ∏ p ∈ ((Iic N).filter Nat.Prime).filter (fun p => ¬ p ∣ m),
        (1 / ((p : ℝ) - 1) * (1 - 1 / (p : ℝ))⁻¹ + 1) := by
  classical
  set s := ((Iic N).filter Nat.Prime).filter (fun p => ¬ p ∣ m) with hs
  have hsum : ∀ {p : ℕ}, p.Prime → Summable (fun n : ℕ => ‖f (p ^ n)‖) := by
    intro p hp
    simpa [Real.norm_eq_abs] using (hasSum_f_pow hp).summable.abs
  obtain ⟨-, hhas⟩ := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    (f := f) f_one (fun h => f_mul h) hsum s
  have hsP : ∀ p ∈ s, p.Prime := fun p hp => (mem_filter.mp (mem_filter.mp hp).1).2
  have hfilt : s.filter Nat.Prime = s := filter_true_of_mem hsP
  have hle : ∑ n ∈ Ioc 0 N, F m n / n = ∑ n ∈ (Ioc 0 N).filter (fun n => n.Coprime m), f n := by
    rw [sum_filter]
    refine sum_congr rfl fun n hn => ?_
    have hn0 : (n : ℝ) ≠ 0 := by
      have : 0 < n := (mem_Ioc.mp hn).1
      exact_mod_cast this.ne'
    rw [F_apply]
    split_ifs
    · unfold R f
      have ht : (Nat.totient n : ℝ) ≠ 0 := by
        have : 0 < n := (mem_Ioc.mp hn).1
        exact_mod_cast (Nat.totient_pos.mpr this).ne'
      field_simp
    · simp
  rw [hle]
  have hmem : ∀ n ∈ (Ioc 0 N).filter (fun n => n.Coprime m), n ∈ Nat.factoredNumbers s := by
    intro n hn
    obtain ⟨hnI, hcop⟩ := mem_filter.mp hn
    obtain ⟨hn1, hn2⟩ := mem_Ioc.mp hnI
    rw [Nat.mem_factoredNumbers_iff_primeFactors_subset]
    refine ⟨hn1.ne', fun p hp => ?_⟩
    obtain ⟨hpp, hpn, -⟩ := Nat.mem_primeFactors.mp hp
    simp only [hs, mem_filter, mem_Iic]
    refine ⟨⟨(Nat.le_of_dvd hn1 hpn).trans hn2, hpp⟩, fun hpm => ?_⟩
    have := Nat.dvd_gcd hpn hpm
    rw [hcop.gcd_eq_one] at this
    exact hpp.not_dvd_one this
  rw [← sum_subtype_of_mem f hmem]
  calc ∑ x ∈ ((Ioc 0 N).filter (fun n => n.Coprime m)).subtype (· ∈ Nat.factoredNumbers s), f x
      ≤ ∑' x : Nat.factoredNumbers s, f x :=
        hhas.summable.sum_le_tsum _ (fun x _ => f_nonneg x)
    _ = ∏ p ∈ s.filter Nat.Prime, ∑' k : ℕ, f (p ^ k) := hhas.tsum_eq
    _ = _ := by
        rw [hfilt]
        exact prod_congr rfl fun p hp => (hasSum_f_pow (hsP p hp)).tsum_eq

end CoprimeSieveAux

open CoprimeSieveAux in
theorem sieve_weighted_coprime : ∃ C : ℝ, 0 < C ∧ ∀ (m g : ℕ) (H : ℝ), 0 < m → 0 < g → 1 ≤ H →
    ∑ h ∈ (Icc 1 ⌊H⌋₊).filter (fun h => Nat.Coprime h m),
        ((Nat.gcd h g : ℝ) / Nat.totient (Nat.gcd h g)) ≤
      C * H * ∏ p ∈ m.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ H), (1 - (1 : ℝ) / p) := by
  obtain ⟨CM, hCM, hMert⟩ := prod_inv_one_sub_inv_prime_le
  set K : ℝ := 2 * (Real.log 4 + 4) + 1 with hK
  have hK0 : 0 < K := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4); rw [hK]; linarith
  refine ⟨max 1 (K * Real.exp 4 * CM), lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  intro m g H hm _hg hH
  have hH0 : (0 : ℝ) ≤ H := by linarith
  set N := ⌊H⌋₊ with hN
  have hN1 : 1 ≤ N := Nat.le_floor (by simpa using hH)
  have hNH : (N : ℝ) ≤ H := Nat.floor_le hH0
  set Q := ∏ p ∈ m.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ H), (1 - (1 : ℝ) / p) with hQ
  have hQpos : 0 < Q := prod_pos fun p hp =>
    (prime_factor_bounds (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)).1
  
  have hLA : ∑ h ∈ (Icc 1 N).filter (fun h => Nat.Coprime h m),
        ((Nat.gcd h g : ℝ) / Nat.totient (Nat.gcd h g)) ≤ ∑ n ∈ Ioc 0 N, F m n := by
    have hIcc : Icc 1 N = Ioc 0 N := by ext; simp; omega
    rw [← hIcc, sum_filter]
    refine sum_le_sum fun h hh => ?_
    rw [F_apply]
    split_ifs
    · exact R_mono (Nat.gcd_dvd_left h g) (by simp at hh; omega)
    · exact le_refl 0
  refine hLA.trans ?_
  rcases Nat.lt_or_ge N 2 with hN2 | hN2
  · 
    have hN1' : N = 1 := by omega
    have hA : ∑ n ∈ Ioc 0 N, F m n ≤ 1 := by
      rw [hN1']
      simp [F_apply, R]
    have hH2 : H < 2 := by
      have : ⌊H⌋₊ < 2 := hN2
      exact (Nat.floor_lt hH0).mp (by simpa using this)
    have hQ1 : Q = 1 := by
      rw [hQ]
      refine prod_eq_one fun p hp => ?_
      exfalso
      obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
      have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp1).two_le
      linarith
    rw [hQ1, mul_one]
    calc ∑ n ∈ Ioc 0 N, F m n ≤ 1 := hA
      _ = 1 * 1 := by norm_num
      _ ≤ max 1 (K * Real.exp 4 * CM) * H := by gcongr; exact le_max_left _ _
  · 
    have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    have hlogN : 0 < Real.log N := Real.log_pos (by linarith)
    set T := (Iic N).filter Nat.Prime with hT
    have hs'eq : m.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ H) = T.filter (fun p => p ∣ m) := by
      ext p
      simp only [hT, mem_filter, Nat.mem_primeFactors, mem_Iic]
      constructor
      · rintro ⟨⟨hp, hpm, -⟩, hpH⟩
        exact ⟨⟨Nat.le_floor hpH, hp⟩, hpm⟩
      · rintro ⟨⟨hpN, hp⟩, hpm⟩
        exact ⟨⟨hp, hpm, hm.ne'⟩, (Nat.le_floor_iff hH0).mp hpN⟩
    have hMN := hMert (N : ℝ) hN2'
    rw [Nat.floor_natCast] at hMN
    have hsplit := prod_filter_mul_prod_filter_not T (fun p => p ∣ m)
      (f := fun p : ℕ => (1 - (1 : ℝ) / p)⁻¹)
    have hQinv : ∏ p ∈ T.filter (fun p => p ∣ m), (1 - (1 : ℝ) / p)⁻¹ = Q⁻¹ := by
      rw [hQ, hs'eq, prod_inv_distrib]
    rw [hQinv] at hsplit
    set Ps := ∏ p ∈ T.filter (fun p => ¬ p ∣ m), (1 - (1 : ℝ) / p)⁻¹ with hPs
    have hPs : Ps ≤ CM * Real.log N * Q := by
      have e : Ps = (Q⁻¹ * Ps) * Q := by field_simp
      rw [e, hsplit]
      exact mul_le_mul_of_nonneg_right hMN hQpos.le
    have hB := sum_F_div_le m N
    have hE := prod_euler_le N (T.filter (fun p => ¬ p ∣ m)) (fun p hp => by
      simp only [hT, mem_filter, mem_Iic] at hp
      exact ⟨hp.1.2, hp.1.1⟩)
    have hB' : ∑ n ∈ Ioc 0 N, F m n / n ≤ Real.exp 4 * (CM * Real.log N * Q) :=
      hB.trans (hE.trans (mul_le_mul_of_nonneg_left hPs (Real.exp_pos 4).le))
    have hAlog := sum_F_logN_le m N
    have hN0 : (0 : ℝ) ≤ N := by positivity
    have hA : (∑ n ∈ Ioc 0 N, F m n) * Real.log N ≤
        ((K * Real.exp 4 * CM) * N * Q) * Real.log N := by
      calc (∑ n ∈ Ioc 0 N, F m n) * Real.log N
          ≤ K * N * ∑ n ∈ Ioc 0 N, F m n / n := hAlog
        _ ≤ K * N * (Real.exp 4 * (CM * Real.log N * Q)) :=
            mul_le_mul_of_nonneg_left hB' (by positivity)
        _ = ((K * Real.exp 4 * CM) * N * Q) * Real.log N := by ring
    have hA' := le_of_mul_le_mul_right hA hlogN
    calc ∑ n ∈ Ioc 0 N, F m n ≤ (K * Real.exp 4 * CM) * N * Q := hA'
      _ ≤ max 1 (K * Real.exp 4 * CM) * H * Q := by
          refine mul_le_mul_of_nonneg_right ?_ hQpos.le
          exact mul_le_mul (le_max_right _ _) hNH hN0 (by positivity)

end DuffinSchaeffer
end

 
section
 

open Finset

namespace DuffinSchaeffer

namespace UnitPairCountAux

 
lemma card_filter_range_mul_mod (Q : ℕ → Prop) [DecidablePred Q] (d k : ℕ) :
    ((range (d * k)).filter (fun s => Q (s % d))).card = k * ((range d).filter Q).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mul_add, mul_one, Finset.card_filter, Finset.sum_range_add, ← Finset.card_filter, ih,
      Finset.card_filter (p := Q)]
    have : ∀ x ∈ range d, (if Q ((d * k + x) % d) then 1 else 0) = (if Q x then 1 else 0) := by
      intro x hx
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_range.1 hx)]
    rw [Finset.sum_congr rfl this]
    ring

 
lemma card_filter_crt (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) (co : Nat.Coprime m n)
    (Q1 Q2 : ℕ → Prop) [DecidablePred Q1] [DecidablePred Q2] :
    ((range (m * n)).filter (fun s => Q1 (s % m) ∧ Q2 (s % n))).card =
      ((range m).filter Q1).card * ((range n).filter Q2).card := by
  rw [← card_product]
  refine card_bij (fun s _ => (s % m, s % n)) ?_ ?_ ?_
  · intro s hs
    simp only [mem_filter, mem_range, mem_product] at hs ⊢
    exact ⟨⟨Nat.mod_lt _ (Nat.pos_of_ne_zero hm), hs.2.1⟩,
      Nat.mod_lt _ (Nat.pos_of_ne_zero hn), hs.2.2⟩
  · intro s1 hs1 s2 hs2 heq
    simp only [mem_filter, mem_range, Prod.mk.injEq] at hs1 hs2 heq
    exact ((Nat.modEq_and_modEq_iff_modEq_mul co).1 ⟨heq.1, heq.2⟩).eq_of_lt_of_lt hs1.1 hs2.1
  · rintro ⟨x, y⟩ hxy
    simp only [mem_filter, mem_range, mem_product] at hxy
    obtain ⟨⟨hx, hQ1⟩, hy, hQ2⟩ := hxy
    have h1 : (Nat.chineseRemainder co x y : ℕ) % m = x :=
      Eq.trans (Nat.chineseRemainder co x y).prop.1 (Nat.mod_eq_of_lt hx)
    have h2 : (Nat.chineseRemainder co x y : ℕ) % n = y :=
      Eq.trans (Nat.chineseRemainder co x y).prop.2 (Nat.mod_eq_of_lt hy)
    refine ⟨Nat.chineseRemainder co x y, ?_, ?_⟩
    · simp only [mem_filter, mem_range, h1, h2]
      exact ⟨Nat.chineseRemainder_lt_mul co x y hm hn, hQ1, hQ2⟩
    · simp only [h1, h2]

 
lemma sieve (F : ℕ → ℕ) (hF : ∀ p s, p ∣ F s ↔ p ∣ F (s % p)) :
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
      ((range (∏ p ∈ P, p)).filter (fun s => ∀ p ∈ P, ¬ p ∣ F s)).card =
        ∏ p ∈ P, ((range p).filter (fun x => ¬ p ∣ F x)).card := by
  intro P
  induction P using Finset.induction_on with
  | empty => intro _; simp
  | insert p P hpP ih =>
    intro hP
    have hp : p.Prime := hP p (mem_insert_self _ _)
    have hP' : ∀ q ∈ P, q.Prime := fun q hq => hP q (mem_insert_of_mem hq)
    have hR0 : (∏ q ∈ P, q) ≠ 0 := Finset.prod_ne_zero_iff.2 (fun q hq => (hP' q hq).ne_zero)
    have co : Nat.Coprime p (∏ q ∈ P, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes hp (hP' q hq)).2 (fun h => hpP (h ▸ hq))
    rw [prod_insert hpP, prod_insert hpP, ← ih hP',
      ← card_filter_crt p _ hp.ne_zero hR0 co (fun x => ¬ p ∣ F x)
        (fun y => ∀ q ∈ P, ¬ q ∣ F y)]
    congr 1
    apply filter_congr
    intro s _
    simp only [mem_insert, forall_eq_or_imp]
    apply and_congr
    · rw [hF p s]
    · apply forall₂_congr
      intro q hq
      have hqR : q ∣ ∏ q ∈ P, q := Finset.dvd_prod_of_mem _ hq
      rw [hF q s, hF q (s % ∏ q ∈ P, q), Nat.mod_mod_of_dvd _ hqR]

 
lemma exists_root (p c e : ℕ) (hp : p.Prime) (he : ¬ p ∣ e) : ∃ x < p, p ∣ c + e * x := by
  have := Fact.mk hp
  have he' : (e : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact he
  refine ⟨((-(c : ZMod p)) / e).val, ZMod.val_lt _, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [mul_comm, div_mul_cancel₀ _ he']
  exact add_neg_cancel _

 
noncomputable def fA (p : ℕ) : ℝ := 1 - (p : ℝ)⁻¹

 
noncomputable def cfac (x y z p : ℕ) : ℝ :=
  fA p ^ 2 / ((if p ∣ x then fA p else 1) * (if p ∣ y then fA p else 1) *
    (if p ∣ z then fA p else 1))

lemma fA_pos {p : ℕ} (hp : p.Prime) : 0 < fA p := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpos : (0:ℝ) < p := by linarith
  have hinv : (p:ℝ)⁻¹ * p = 1 := inv_mul_cancel₀ hpos.ne'
  have hi0 : 0 < (p:ℝ)⁻¹ := inv_pos.2 hpos
  have := mul_le_mul_of_nonneg_left hp2 hi0.le
  unfold fA; linarith

lemma prod_fA_pos (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) : 0 < ∏ p ∈ s, fA p :=
  prod_pos (fun p hp => fA_pos (hs p hp))

lemma prod_ite_pos (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (x : ℕ) :
    0 < ∏ p ∈ s, (if p ∣ x then fA p else 1) := by
  apply prod_pos
  intro p hp
  split_ifs
  · exact fA_pos (hs p hp)
  · exact one_pos

lemma per_prime (p x y z good : ℕ) (hp : p.Prime) (h1 : good + 1 ≤ p)
    (h2 : ¬ p ∣ x → ¬ p ∣ y → ¬ p ∣ z → good + 2 ≤ p) :
    (good : ℝ) / p ≤ cfac x y z p := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpos : (0:ℝ) < p := by linarith
  have hinv : (p:ℝ)⁻¹ * p = 1 := inv_mul_cancel₀ hpos.ne'
  have hf0 : 0 < fA p := fA_pos hp
  have hf1 : fA p ≤ 1 := by
    have : 0 < (p:ℝ)⁻¹ := inv_pos.2 hpos
    unfold fA; linarith
  have hI : ∀ (P : Prop) [Decidable P],
      0 < (if P then fA p else 1) ∧ (if P then fA p else 1) ≤ 1 := by
    intro P _
    split_ifs <;> constructor <;> linarith
  have b1 := hI (p ∣ x)
  have b2 := hI (p ∣ y)
  have b3 := hI (p ∣ z)
  have e1 : p ∣ x → (if p ∣ x then fA p else 1) = fA p := fun h => by simp [h]
  have e2 : p ∣ y → (if p ∣ y then fA p else 1) = fA p := fun h => by simp [h]
  have e3 : p ∣ z → (if p ∣ z then fA p else 1) = fA p := fun h => by simp [h]
  have e1' : ¬ p ∣ x → (if p ∣ x then fA p else 1) = 1 := fun h => by simp [h]
  have e2' : ¬ p ∣ y → (if p ∣ y then fA p else 1) = 1 := fun h => by simp [h]
  have e3' : ¬ p ∣ z → (if p ∣ z then fA p else 1) = 1 := fun h => by simp [h]
  unfold cfac
  generalize (if p ∣ x then fA p else 1) = i1 at b1 e1 e1' ⊢
  generalize (if p ∣ y then fA p else 1) = i2 at b2 e2 e2' ⊢
  generalize (if p ∣ z then fA p else 1) = i3 at b3 e3 e3' ⊢
  by_cases hall : ¬ p ∣ x ∧ ¬ p ∣ y ∧ ¬ p ∣ z
  · rw [e1' hall.1, e2' hall.2.1, e3' hall.2.2, mul_one, mul_one, div_one]
    have hg2 : (good:ℝ) + 2 ≤ p := by exact_mod_cast h2 hall.1 hall.2.1 hall.2.2
    rw [div_le_iff₀ hpos]
    have e : fA p ^ 2 * p = p - 2 * ((p:ℝ)⁻¹ * p) + (p:ℝ)⁻¹ * ((p:ℝ)⁻¹ * p) := by
      unfold fA; ring
    rw [e, hinv]
    have : 0 < (p:ℝ)⁻¹ := inv_pos.2 hpos
    linarith
  · have hJ0 : 0 < i1 * i2 * i3 := mul_pos (mul_pos b1.1 b2.1) b3.1
    have hJ : i1 * i2 * i3 ≤ fA p := by
      by_cases hx : p ∣ x
      · rw [e1 hx]
        have := mul_le_mul_of_nonneg_left (mul_le_one₀ b2.2 b3.1.le b3.2) hf0.le
        nlinarith
      · by_cases hy : p ∣ y
        · rw [e2 hy]
          have := mul_le_mul_of_nonneg_left (mul_le_one₀ b1.2 b3.1.le b3.2) hf0.le
          nlinarith
        · have hz : p ∣ z := by
            by_contra hz; exact hall ⟨hx, hy, hz⟩
          rw [e3 hz]
          have := mul_le_mul_of_nonneg_left (mul_le_one₀ b1.2 b2.1.le b2.2) hf0.le
          nlinarith
    have hg1 : (good:ℝ) + 1 ≤ p := by exact_mod_cast h1
    have hA : (good:ℝ) / p ≤ fA p := by
      rw [div_le_iff₀ hpos]; unfold fA; rw [sub_mul, hinv]; linarith
    have hB : fA p ≤ fA p ^ 2 / (i1 * i2 * i3) := by
      rw [le_div_iff₀ hJ0]; nlinarith
    linarith

lemma totient_div_eq (n : ℕ) (hn : n ≠ 0) :
    (Nat.totient n : ℝ) / n = ∏ p ∈ n.primeFactors, fA p := by
  have h := Nat.totient_eq_mul_prod_factors n
  have h' : ((Nat.totient n : ℚ) : ℝ) =
      ((n * ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹) : ℚ) : ℝ) := by rw [h]
  push_cast at h'
  rw [h']
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [mul_div_cancel_left₀ _ this]
  rfl

lemma prod_inter_ite (g x : ℕ) (hx : x ≠ 0) (f : ℕ → ℝ) :
    ∏ p ∈ g.primeFactors ∩ x.primeFactors, f p =
      ∏ p ∈ g.primeFactors, (if p ∣ x then f p else 1) := by
  rw [← Finset.prod_filter]
  congr 1
  ext p
  simp only [mem_inter, mem_filter, Nat.mem_primeFactors]
  tauto

lemma prod_of_dvd (g d : ℕ) (hg : g ≠ 0) (hdg : d ∣ g) (f : ℕ → ℝ) :
    ∏ p ∈ d.primeFactors, f p = ∏ p ∈ g.primeFactors, (if p ∣ d then f p else 1) := by
  rw [← Finset.prod_filter]
  congr 1
  ext p
  simp only [mem_filter, Nat.mem_primeFactors]
  have hd : d ≠ 0 := by rintro rfl; exact hg (Nat.eq_zero_of_zero_dvd hdg)
  constructor
  · rintro ⟨hp, hpd, _⟩; exact ⟨⟨hp, hpd.trans hdg, hg⟩, hpd⟩
  · rintro ⟨⟨hp, _, _⟩, hpd⟩; exact ⟨hp, hpd, hd⟩

end UnitPairCountAux

open UnitPairCountAux in
theorem card_unit_pairs_le (q r : ℕ) (hq : 0 < q) (hr : 0 < r) (h : ℤ) :
    ((((range q) ×ˢ (range r)).filter (fun ab : ℕ × ℕ =>
        Nat.Coprime ab.1 q ∧ Nat.Coprime ab.2 r ∧
        (ab.1 : ℤ) * ((r / Nat.gcd q r : ℕ) : ℤ) - (ab.2 : ℤ) * ((q / Nat.gcd q r : ℕ) : ℤ) ≡ h
          [ZMOD (Nat.lcm q r : ℤ)])).card : ℝ) ≤
      (if Int.gcd h (coprimePart q r) = 1 then 1 else 0) *
        ((Nat.gcd q r : ℝ) * ((Nat.totient q : ℝ) / q) * ((Nat.totient r : ℝ) / r) *
          ((coprimePart q r : ℝ) / Nat.totient (coprimePart q r)) *
          ((Int.gcd h (Nat.gcd q r) : ℝ) / Nat.totient (Int.gcd h (Nat.gcd q r)))) := by
  classical
  have hg0 : 0 < Nat.gcd q r := Nat.gcd_pos_of_pos_left r hq
  have hq'0 : 0 < q / Nat.gcd q r := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_left q r)) hg0
  have hr'0 : 0 < r / Nat.gcd q r := Nat.div_pos (Nat.le_of_dvd hr (Nat.gcd_dvd_right q r)) hg0
  have cop : Nat.Coprime (q / Nat.gcd q r) (r / Nat.gcd q r) := Nat.coprime_div_gcd_div_gcd hg0
  have hqg : q = Nat.gcd q r * (q / Nat.gcd q r) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left q r)).symm
  have hrg : r = Nat.gcd q r * (r / Nat.gcd q r) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right q r)).symm
  have hmdef : coprimePart q r = (q / Nat.gcd q r) * (r / Nat.gcd q r) := rfl
  have hdg : Int.gcd h (Nat.gcd q r) ∣ Nat.gcd q r := by
    have := Int.gcd_dvd_right h (Nat.gcd q r : ℤ)
    exact_mod_cast this
  have hgl := Nat.gcd_mul_lcm q r
  generalize Nat.gcd q r = g at *
  generalize q / g = q' at *
  generalize r / g = r' at *
  obtain ⟨d, hdgcd⟩ : ∃ d, Int.gcd h g = d := ⟨_, rfl⟩
  rw [hdgcd] at hdg ⊢
  have hlcm : Nat.lcm q r = g * q' * r' := by
    apply Nat.eq_of_mul_eq_mul_left hg0
    rw [hgl, hqg, hrg]
    ring
  have hlcmZ : ((Nat.lcm q r : ℕ) : ℤ) = (g : ℤ) * q' * r' := by rw [hlcm]; push_cast; ring
  have hcopZ : IsCoprime (q' : ℤ) (r' : ℤ) := Nat.isCoprime_iff_coprime.2 cop
  have hq'Z : (q' : ℤ) ≠ 0 := by exact_mod_cast hq'0.ne'
  have hr'Z : (r' : ℤ) ≠ 0 := by exact_mod_cast hr'0.ne'
  have hgZ : (0 : ℤ) < g := by exact_mod_cast hg0
  have hd0 : d ≠ 0 := by
    rintro rfl; exact hg0.ne' (Nat.eq_zero_of_zero_dvd hdg)
  rw [hlcmZ]
  rcases Finset.eq_empty_or_nonempty (((range q) ×ˢ (range r)).filter (fun ab : ℕ × ℕ =>
        Nat.Coprime ab.1 q ∧ Nat.Coprime ab.2 r ∧
        (ab.1 : ℤ) * (r' : ℤ) - (ab.2 : ℤ) * (q' : ℤ) ≡ h [ZMOD (g : ℤ) * q' * r'])) with
    hE | ⟨⟨a0, b0⟩, h0⟩
  · rw [hE, card_empty, Nat.cast_zero]
    apply mul_nonneg (by split_ifs <;> norm_num)
    positivity
  simp only [mem_filter, mem_product, mem_range] at h0
  obtain ⟨⟨ha0, hb0⟩, hca0, hcb0, hm0⟩ := h0
  obtain ⟨k, hk⟩ := hm0.dvd
  
  have hA : IsCoprime h (q' : ℤ) := by
    have h1 : IsCoprime ((a0 : ℤ) * r') (q' : ℤ) := by
      apply IsCoprime.mul_left _ hcopZ.symm
      exact Nat.isCoprime_iff_coprime.2
        (Nat.Coprime.coprime_dvd_right (Dvd.intro_left g hqg.symm) hca0)
    have h2 := h1.add_mul_left_left (-(b0 : ℤ) + g * r' * k)
    convert h2 using 1
    linear_combination hk
  have hB : IsCoprime h (r' : ℤ) := by
    have h1 : IsCoprime (-((b0 : ℤ) * q')) (r' : ℤ) := by
      apply IsCoprime.neg_left
      apply IsCoprime.mul_left _ hcopZ
      exact Nat.isCoprime_iff_coprime.2
        (Nat.Coprime.coprime_dvd_right (Dvd.intro_left g hrg.symm) hcb0)
    have h2 := h1.add_mul_left_left ((a0 : ℤ) + g * q' * k)
    convert h2 using 1
    linear_combination hk
  have hgcd : Int.gcd h (coprimePart q r) = 1 := by
    rw [← Int.isCoprime_iff_gcd_eq_one, hmdef, Nat.cast_mul]
    exact hA.mul_right hB
  rw [if_pos hgcd, one_mul]
  
  obtain ⟨Fe, hFe⟩ : ∃ Fe : ℕ → ℕ, ∀ t, Fe t = (a0 + q' * t) * (b0 + r' * t) :=
    ⟨_, fun t => rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ,
      T = (range g).filter (fun t => ∀ p ∈ g.primeFactors, ¬ p ∣ Fe t) := ⟨_, rfl⟩
  have hsub : ((range q) ×ˢ (range r)).filter (fun ab : ℕ × ℕ =>
        Nat.Coprime ab.1 q ∧ Nat.Coprime ab.2 r ∧
        (ab.1 : ℤ) * (r' : ℤ) - (ab.2 : ℤ) * (q' : ℤ) ≡ h [ZMOD (g : ℤ) * q' * r']) ⊆
      T.image (fun t => ((a0 + q' * t) % q, (b0 + r' * t) % r)) := by
    rintro ⟨a, b⟩ hab
    simp only [mem_filter, mem_product, mem_range] at hab
    obtain ⟨⟨ha, hb⟩, hca, hcb, hm⟩ := hab
    have hd := (hm0.trans hm.symm).dvd
    have hd' : ((g : ℤ) * q' * r') ∣ ((a : ℤ) - a0) * r' - ((b : ℤ) - b0) * q' := by
      have e : ((a : ℤ) * r' - b * q') - (a0 * r' - b0 * q') =
          ((a : ℤ) - a0) * r' - ((b : ℤ) - b0) * q' := by ring
      rw [← e]; exact hd
    have h1 : (q' : ℤ) ∣ ((a : ℤ) - a0) * r' - ((b : ℤ) - b0) * q' :=
      dvd_trans ⟨g * r', by ring⟩ hd'
    have h2 : (q' : ℤ) ∣ ((a : ℤ) - a0) * r' := by
      have := dvd_add h1 (dvd_mul_left (q' : ℤ) ((b : ℤ) - b0))
      rwa [sub_add_cancel] at this
    obtain ⟨u, hu⟩ := hcopZ.dvd_of_dvd_mul_right h2
    have h1' : (r' : ℤ) ∣ ((a : ℤ) - a0) * r' - ((b : ℤ) - b0) * q' :=
      dvd_trans ⟨g * q', by ring⟩ hd'
    have h2' : (r' : ℤ) ∣ ((b : ℤ) - b0) * q' := by
      have := dvd_sub (dvd_mul_left (r' : ℤ) ((a : ℤ) - a0)) h1'
      rwa [sub_sub_cancel] at this
    obtain ⟨v, hv⟩ := hcopZ.symm.dvd_of_dvd_mul_right h2'
    have hguv : (g : ℤ) ∣ u - v := by
      rw [hu, hv] at hd'
      have hqr : ((q' : ℤ) * r') ≠ 0 := mul_ne_zero hq'Z hr'Z
      rw [← mul_dvd_mul_iff_right hqr]
      have e : (u - v) * ((q' : ℤ) * r') = q' * u * r' - r' * v * q' := by ring
      rw [e, ← mul_assoc]; exact hd'
    obtain ⟨t, htZ⟩ : ∃ t : ℕ, (t : ℤ) = u % g :=
      ⟨(u % g).toNat, Int.toNat_of_nonneg (Int.emod_nonneg u hgZ.ne')⟩
    have htg : t < g := by
      have := Int.emod_lt_of_pos u hgZ
      rw [← htZ] at this; exact_mod_cast this
    have hut : (g : ℤ) ∣ u - t := by
      rw [htZ, Int.emod_def]; exact ⟨u / g, by ring⟩
    have hvt : (g : ℤ) ∣ v - t := by
      have := dvd_sub hut hguv
      convert this using 1; ring
    have haeq : a = (a0 + q' * t) % q := by
      have hmod : a ≡ a0 + q' * t [MOD q] := by
        rw [← Int.natCast_modEq_iff]
        apply Int.modEq_of_dvd
        obtain ⟨w, hw⟩ := hut
        refine ⟨-w, ?_⟩
        rw [hqg]; push_cast
        linear_combination -hu - (q' : ℤ) * hw
      have := hmod
      unfold Nat.ModEq at this
      rw [Nat.mod_eq_of_lt ha] at this
      exact this
    have hbeq : b = (b0 + r' * t) % r := by
      have hmod : b ≡ b0 + r' * t [MOD r] := by
        rw [← Int.natCast_modEq_iff]
        apply Int.modEq_of_dvd
        obtain ⟨w, hw⟩ := hvt
        refine ⟨-w, ?_⟩
        rw [hrg]; push_cast
        linear_combination -hv - (r' : ℤ) * hw
      have := hmod
      unfold Nat.ModEq at this
      rw [Nat.mod_eq_of_lt hb] at this
      exact this
    rw [mem_image]
    refine ⟨t, ?_, Prod.ext haeq.symm hbeq.symm⟩
    rw [hT, mem_filter, mem_range]
    refine ⟨htg, ?_⟩
    intro p hp hpF
    obtain ⟨hpp, hpg, -⟩ := Nat.mem_primeFactors.1 hp
    rw [hFe] at hpF
    rcases (Nat.Prime.dvd_mul hpp).1 hpF with h' | h'
    · have hpq : p ∣ q := hpg.trans (Dvd.intro q' hqg.symm)
      have hpa : p ∣ a := by rw [haeq]; exact (Nat.dvd_mod_iff hpq).2 h'
      have := Nat.dvd_gcd hpa hpq
      rw [Nat.Coprime.gcd_eq_one hca] at this
      exact hpp.not_dvd_one this
    · have hpr : p ∣ r := hpg.trans (Dvd.intro r' hrg.symm)
      have hpb : p ∣ b := by rw [hbeq]; exact (Nat.dvd_mod_iff hpr).2 h'
      have := Nat.dvd_gcd hpb hpr
      rw [Nat.Coprime.gcd_eq_one hcb] at this
      exact hpp.not_dvd_one this
  have hcard1 := (card_le_card hsub).trans card_image_le
  
  have hFmod : ∀ p s, p ∣ Fe s ↔ p ∣ Fe (s % p) := by
    intro p s
    rw [hFe, hFe, Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
    have hs : s % p ≡ s [MOD p] := Nat.mod_modEq s p
    have : ((a0 + q' * (s % p)) * (b0 + r' * (s % p))) % p =
        ((a0 + q' * s) * (b0 + r' * s)) % p :=
      ((hs.mul_left q').add_left a0).mul ((hs.mul_left r').add_left b0)
    rw [this]
  have hGprime : ∀ p ∈ g.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hRg : (∏ p ∈ g.primeFactors, p) ∣ g := Nat.prod_primeFactors_dvd g
  have hR0 : (∏ p ∈ g.primeFactors, p) ≠ 0 :=
    prod_ne_zero_iff.2 (fun p hp => (hGprime p hp).ne_zero)
  have hTcard : T.card = (g / ∏ p ∈ g.primeFactors, p) *
      ∏ p ∈ g.primeFactors, ((range p).filter (fun x => ¬ p ∣ Fe x)).card := by
    have key := card_filter_range_mul_mod (fun y => ∀ p ∈ g.primeFactors, ¬ p ∣ Fe y)
      (∏ p ∈ g.primeFactors, p) (g / ∏ p ∈ g.primeFactors, p)
    rw [Nat.mul_div_cancel' hRg, sieve Fe hFmod _ hGprime] at key
    rw [← key, hT]
    congr 1
    apply filter_congr
    intro s _
    apply forall₂_congr
    intro p hp
    have hpR : p ∣ ∏ p ∈ g.primeFactors, p := Finset.dvd_prod_of_mem _ hp
    rw [hFmod p s, hFmod p (s % ∏ p ∈ g.primeFactors, p), Nat.mod_mod_of_dvd _ hpR]
  have hTR : (T.card : ℝ) = g * ∏ p ∈ g.primeFactors,
      ((((range p).filter (fun x => ¬ p ∣ Fe x)).card : ℝ) / p) := by
    rw [hTcard, Nat.cast_mul, Nat.cast_div hRg (by exact_mod_cast hR0), Nat.cast_prod,
      Nat.cast_prod, prod_div_distrib]
    ring
  
  have hnot : ∀ p, p.Prime → p ∣ q' → p ∣ r' → False := by
    intro p hp h1 h2
    have := Nat.dvd_gcd h1 h2
    rw [Nat.Coprime.gcd_eq_one cop] at this
    exact hp.not_dvd_one this
  have hper : ∀ p ∈ g.primeFactors,
      ((((range p).filter (fun x => ¬ p ∣ Fe x)).card : ℝ) / p) ≤ cfac q' r' d p := by
    intro p hp
    obtain ⟨hpp, hpg, -⟩ := Nat.mem_primeFactors.1 hp
    apply per_prime p q' r' d _ hpp
    · obtain ⟨x, hxp, hx⟩ : ∃ x < p, p ∣ Fe x := by
        by_cases hr' : p ∣ r'
        · obtain ⟨x, hxp, hx⟩ := exists_root p a0 q' hpp (fun hq' => hnot p hpp hq' hr')
          exact ⟨x, hxp, by rw [hFe]; exact dvd_mul_of_dvd_left hx _⟩
        · obtain ⟨x, hxp, hx⟩ := exists_root p b0 r' hpp hr'
          exact ⟨x, hxp, by rw [hFe]; exact dvd_mul_of_dvd_right hx _⟩
      have hs : (range p).filter (fun x => ¬ p ∣ Fe x) ⊆ (range p).erase x := by
        intro y hy
        rw [mem_filter] at hy
        rw [mem_erase]
        exact ⟨fun hyx => hy.2 (by rw [hyx]; exact hx), hy.1⟩
      have := card_le_card hs
      rw [card_erase_of_mem (mem_range.2 hxp), card_range] at this
      have := hpp.two_le
      omega
    · intro hq' hr' hd'
      obtain ⟨x1, hx1p, hx1⟩ := exists_root p a0 q' hpp hq'
      obtain ⟨x2, hx2p, hx2⟩ := exists_root p b0 r' hpp hr'
      have hne : x1 ≠ x2 := by
        rintro rfl
        have hpA : (p : ℤ) ∣ (a0 : ℤ) + q' * x1 := by exact_mod_cast hx1
        have hpB : (p : ℤ) ∣ (b0 : ℤ) + r' * x1 := by exact_mod_cast hx2
        have hpX : (p : ℤ) ∣ (a0 : ℤ) * r' - b0 * q' := by
          have := dvd_sub (dvd_mul_of_dvd_left hpA (r' : ℤ)) (dvd_mul_of_dvd_left hpB (q' : ℤ))
          convert this using 1; ring
        have hpgZ : (p : ℤ) ∣ (g : ℤ) := by exact_mod_cast hpg
        have hph : (p : ℤ) ∣ h := by
          have hpL : (p : ℤ) ∣ (g : ℤ) * q' * r' * k :=
            dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpgZ _) _) _
          have e : h = (h - ((a0 : ℤ) * r' - b0 * q')) + ((a0 : ℤ) * r' - b0 * q') := by ring
          rw [e, hk]
          exact dvd_add hpL hpX
        exact hd' (hdgcd ▸ Int.dvd_gcd hph hpgZ)
      have hs : (range p).filter (fun x => ¬ p ∣ Fe x) ⊆ ((range p).erase x1).erase x2 := by
        intro y hy
        rw [mem_filter] at hy
        rw [mem_erase, mem_erase]
        refine ⟨fun hyx => hy.2 ?_, fun hyx => hy.2 ?_, hy.1⟩
        · rw [hyx, hFe]; exact dvd_mul_of_dvd_right hx2 _
        · rw [hyx, hFe]; exact dvd_mul_of_dvd_left hx1 _
      have := card_le_card hs
      rw [card_erase_of_mem (mem_erase.2 ⟨hne.symm, mem_range.2 hx2p⟩),
        card_erase_of_mem (mem_range.2 hx1p), card_range] at this
      have := hpp.two_le
      omega
  
  have hpfq : q.primeFactors = g.primeFactors ∪ q'.primeFactors := by
    rw [hqg]; exact Nat.primeFactors_mul hg0.ne' hq'0.ne'
  have hpfr : r.primeFactors = g.primeFactors ∪ r'.primeFactors := by
    rw [hrg]; exact Nat.primeFactors_mul hg0.ne' hr'0.ne'
  have hGpos := prod_fA_pos g.primeFactors hGprime
  have hQpos := prod_fA_pos q'.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  have hRpos := prod_fA_pos r'.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  have hIq := prod_ite_pos g.primeFactors hGprime q'
  have hIr := prod_ite_pos g.primeFactors hGprime r'
  have hId := prod_ite_pos g.primeFactors hGprime d
  have hq_eq : (Nat.totient q : ℝ) / q = (∏ p ∈ g.primeFactors, fA p) *
      (∏ p ∈ q'.primeFactors, fA p) / ∏ p ∈ g.primeFactors, (if p ∣ q' then fA p else 1) := by
    rw [totient_div_eq q hq.ne', hpfq, ← prod_inter_ite g q' hq'0.ne']
    apply eq_div_of_mul_eq (by rw [prod_inter_ite g q' hq'0.ne']; exact hIq.ne')
    exact prod_union_inter
  have hr_eq : (Nat.totient r : ℝ) / r = (∏ p ∈ g.primeFactors, fA p) *
      (∏ p ∈ r'.primeFactors, fA p) / ∏ p ∈ g.primeFactors, (if p ∣ r' then fA p else 1) := by
    rw [totient_div_eq r hr.ne', hpfr, ← prod_inter_ite g r' hr'0.ne']
    apply eq_div_of_mul_eq (by rw [prod_inter_ite g r' hr'0.ne']; exact hIr.ne')
    exact prod_union_inter
  have hm_eq : (coprimePart q r : ℝ) / Nat.totient (coprimePart q r) =
      1 / ((∏ p ∈ q'.primeFactors, fA p) * (∏ p ∈ r'.primeFactors, fA p)) := by
    rw [← totient_div_eq q' hq'0.ne', ← totient_div_eq r' hr'0.ne', hmdef, Nat.totient_mul cop]
    have h1 : (q' : ℝ) ≠ 0 := by exact_mod_cast hq'0.ne'
    have h2 : (r' : ℝ) ≠ 0 := by exact_mod_cast hr'0.ne'
    have h3 : (Nat.totient q' : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.2 hq'0).ne'
    have h4 : (Nat.totient r' : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.2 hr'0).ne'
    push_cast
    field_simp
  have hd_eq : (d : ℝ) / Nat.totient d =
      1 / ∏ p ∈ g.primeFactors, (if p ∣ d then fA p else 1) := by
    rw [← prod_of_dvd g d hg0.ne' hdg, ← totient_div_eq d hd0]
    have h1 : (d : ℝ) ≠ 0 := by exact_mod_cast hd0
    have h3 : (Nat.totient d : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero hd0)).ne'
    field_simp
  have hRHS : (g : ℝ) * ((Nat.totient q : ℝ) / q) * ((Nat.totient r : ℝ) / r) *
      ((coprimePart q r : ℝ) / Nat.totient (coprimePart q r)) * ((d : ℝ) / Nat.totient d) =
      g * ∏ p ∈ g.primeFactors, cfac q' r' d p := by
    rw [hq_eq, hr_eq, hm_eq, hd_eq]
    simp only [cfac]
    rw [prod_div_distrib, prod_pow, prod_mul_distrib, prod_mul_distrib]
    field_simp
  rw [hRHS]
  calc (_ : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hcard1
    _ = _ := hTR
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.prod_le_prod₀
      · intro p _; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      · exact hper

end DuffinSchaeffer
end

section
open MeasureTheory Finset
namespace DuffinSchaeffer
 
theorem ovl_arith (q r a b : ℕ) (hq : 0 < q) (hr : 0 < r) :
    (a : ℝ) / q - b / r =
      (((a : ℤ) * ((r / Nat.gcd q r : ℕ) : ℤ) - (b : ℤ) * ((q / Nat.gcd q r : ℕ) : ℤ) : ℤ) : ℝ) /
        (Nat.lcm q r : ℝ) := by
  have hg : 0 < Nat.gcd q r := Nat.gcd_pos_of_pos_left r hq
  have h1 : ((Nat.gcd q r : ℕ) : ℝ) * ((q / Nat.gcd q r : ℕ) : ℝ) = q := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left q r)
  have h2 : ((Nat.gcd q r : ℕ) : ℝ) * ((r / Nat.gcd q r : ℕ) : ℝ) = r := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right q r)
  have h3 : ((Nat.gcd q r : ℕ) : ℝ) * (Nat.lcm q r : ℝ) = q * r := by
    exact_mod_cast Nat.gcd_mul_lcm q r
  have hgR : ((Nat.gcd q r : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hL : (Nat.lcm q r : ℝ) = q * r / (Nat.gcd q r : ℕ) := by
    rw [eq_div_iff hgR, mul_comm]; exact h3
  have hq' : ((q / Nat.gcd q r : ℕ) : ℝ) = q / (Nat.gcd q r : ℕ) := by
    rw [eq_div_iff hgR, mul_comm]; exact h1
  have hr' : ((r / Nat.gcd q r : ℕ) : ℝ) = r / (Nat.gcd q r : ℕ) := by
    rw [eq_div_iff hgR, mul_comm]; exact h2
  rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
    Int.cast_natCast, Int.cast_natCast, hq', hr', hL]
  field_simp

 
theorem ovl_prod_Icc (N : ℕ) (hN : 1 ≤ N) :
    ∏ n ∈ Icc 2 N, (1 - 1 / (n : ℝ) ^ 2) = ((N : ℝ) + 1) / (2 * (N : ℝ)) := by
  induction N, hN using Nat.le_induction with
  | base => rw [Finset.Icc_eq_empty (by norm_num)]; norm_num
  | succ N hN ih =>
    rw [prod_Icc_succ_top (by omega), ih]
    have : (0:ℝ) < N := by exact_mod_cast hN
    push_cast
    have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

 
theorem ovl_prod_ge_half (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) :
    (1:ℝ) / 2 ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ) ^ 2) := by
  set N := max (S.sup id) 1 with hN
  have hsub : S ⊆ Icc 2 N := fun p hp =>
    mem_Icc.2 ⟨hS p hp, le_max_of_le_left (le_sup (f := id) hp)⟩
  have hf0 : ∀ n ∈ Icc 2 N, 0 ≤ 1 - 1 / (n : ℝ) ^ 2 := by
    intro n hn
    have h2 : (2:ℝ) ≤ n := by exact_mod_cast (mem_Icc.1 hn).1
    rw [sub_nonneg, div_le_one (by positivity)]
    nlinarith
  have hf1 : ∀ n ∈ Icc 2 N, 1 - 1 / (n : ℝ) ^ 2 ≤ 1 := by
    intro n _
    exact sub_le_self _ (by positivity)
  have h := ovl_prod_Icc N (le_max_right _ _)
  rw [← prod_sdiff hsub] at h
  have hA : ∏ n ∈ Icc 2 N \ S, (1 - 1 / (n : ℝ) ^ 2) ≤ 1 :=
    prod_le_one₀ (fun n hn => hf0 n (sdiff_subset hn)) (fun n hn => hf1 n (sdiff_subset hn))
  have hB : 0 ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ) ^ 2) := prod_nonneg fun p hp => hf0 p (hsub hp)
  have hNpos : (1:ℝ) ≤ N := by exact_mod_cast le_max_right (S.sup id) 1
  have hC : (1:ℝ) / 2 ≤ ((N : ℝ) + 1) / (2 * (N : ℝ)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  calc (1:ℝ) / 2 ≤ ((N : ℝ) + 1) / (2 * (N : ℝ)) := hC
    _ = (∏ n ∈ Icc 2 N \ S, (1 - 1 / (n : ℝ) ^ 2)) * ∏ p ∈ S, (1 - 1 / (p : ℝ) ^ 2) := h.symm
    _ ≤ 1 * ∏ p ∈ S, (1 - 1 / (p : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hA hB
    _ = _ := one_mul _

 
theorem ovl_euler (m : ℕ) (hm : 0 < m) (X H : ℝ) (hXH : X ≤ H) :
    (m : ℝ) / Nat.totient m *
        ∏ p ∈ m.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ H), (1 - (1 : ℝ) / p) ≤
      2 * ∏ p ∈ m.primeFactors.filter (fun p : ℕ => X < (p : ℝ)), (1 + 1 / (p : ℝ)) := by
  have htot : (Nat.totient m : ℝ) = m * ∏ p ∈ m.primeFactors, (1 - (1 : ℝ) / p) := by
    have := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors m)
    push_cast at this
    simpa [one_div] using this
  have hpos : ∀ p ∈ m.primeFactors, 0 < 1 - (1 : ℝ) / p := by
    intro p hp
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    rw [sub_pos, div_lt_one (by linarith)]
    linarith
  set S := m.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) ≤ H) with hSdef
  set A := ∏ p ∈ m.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ H), (1 - (1 : ℝ) / p) with hAdef
  set B := ∏ p ∈ S, (1 - (1 : ℝ) / p) with hBdef
  have hAB : ∏ p ∈ m.primeFactors, (1 - (1 : ℝ) / p) = A * B :=
    (prod_filter_mul_prod_filter_not _ _ _).symm
  have hA : 0 < A := prod_pos fun p hp => hpos p (mem_filter.1 hp).1
  have hB : 0 < B := prod_pos fun p hp => hpos p (mem_filter.1 hp).1
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hlhs : (m : ℝ) / Nat.totient m * A = 1 / B := by
    rw [htot, hAB]
    field_simp
  rw [hlhs, div_le_iff₀ hB]
  set T := m.primeFactors.filter (fun p : ℕ => X < (p : ℝ)) with hTdef
  have hST : S ⊆ T := by
    intro p hp
    rw [hSdef, mem_filter] at hp
    rw [hTdef, mem_filter]
    exact ⟨hp.1, lt_of_le_of_lt hXH (not_le.1 hp.2)⟩
  have hone : ∀ p ∈ T, (1:ℝ) ≤ 1 + 1 / (p : ℝ) := fun p _ => le_add_of_nonneg_right (by positivity)
  have hTS : (1:ℝ) ≤ ∏ p ∈ T \ S, (1 + 1 / (p : ℝ)) := by
    calc (1:ℝ) = ∏ _p ∈ T \ S, (1:ℝ) := prod_const_one.symm
      _ ≤ ∏ p ∈ T \ S, (1 + 1 / (p : ℝ)) :=
        prod_le_prod₀ (fun _ _ => zero_le_one) (fun p hp => hone p (sdiff_subset hp))
  have hSnn : 0 ≤ ∏ p ∈ S, (1 + 1 / (p : ℝ)) := prod_nonneg fun p _ => by positivity
  have hQ : ∏ p ∈ S, (1 + 1 / (p : ℝ)) ≤ ∏ p ∈ T, (1 + 1 / (p : ℝ)) := by
    rw [← prod_sdiff hST]
    calc ∏ p ∈ S, (1 + 1 / (p : ℝ)) = 1 * ∏ p ∈ S, (1 + 1 / (p : ℝ)) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hTS hSnn
  have hSB : (∏ p ∈ S, (1 + 1 / (p : ℝ))) * B = ∏ p ∈ S, (1 - 1 / (p : ℝ) ^ 2) := by
    rw [hBdef, ← prod_mul_distrib]
    refine prod_congr rfl fun p _ => ?_
    ring
  have hhalf := ovl_prod_ge_half S (fun p hp =>
    (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1).two_le)
  calc (1:ℝ) ≤ 2 * ((∏ p ∈ S, (1 + 1 / (p : ℝ))) * B) := by rw [hSB]; linarith
    _ ≤ 2 * ((∏ p ∈ T, (1 + 1 / (p : ℝ))) * B) := by
        have := mul_le_mul_of_nonneg_right hQ hB.le
        linarith
    _ = 2 * (∏ p ∈ T, (1 + 1 / (p : ℝ))) * B := by ring
end DuffinSchaeffer
end

namespace DuffinSchaeffer

open Finset

noncomputable def closePairs (q r : ℕ) (R : ℝ) : Finset (ℕ × ℕ) :=
  ((range q) ×ˢ (range r)).filter fun ab =>
    Nat.Coprime ab.1 q ∧ Nat.Coprime ab.2 r ∧
    0 < dist (((ab.1 : ℝ) / q : ℝ) : UnitAddCircle) (((ab.2 : ℝ) / r : ℝ) : UnitAddCircle) ∧
    dist (((ab.1 : ℝ) / q : ℝ) : UnitAddCircle) (((ab.2 : ℝ) / r : ℝ) : UnitAddCircle) ≤ R

private noncomputable def closePairFiber (q r : ℕ) : ℕ × Bool → Finset (ℕ × ℕ) := fun ns =>
    ((range q) ×ˢ (range r)).filter (fun ab : ℕ × ℕ =>
        Nat.Coprime ab.1 q ∧ Nat.Coprime ab.2 r ∧
        (ab.1 : ℤ) * ((r / Nat.gcd q r : ℕ) : ℤ) - (ab.2 : ℤ) * ((q / Nat.gcd q r : ℕ) : ℤ) ≡
          (if ns.2 then (ns.1 : ℤ) else -(ns.1 : ℤ)) [ZMOD (Nat.lcm q r : ℤ)])

private theorem closePairs_subset_fibers (q r : ℕ) (hq : 0 < q) (hr : 0 < r) (R : ℝ) :
    closePairs q r R ⊆
      (Icc 1 ⌊R * (Nat.lcm q r : ℝ)⌋₊ ×ˢ (univ : Finset Bool)).biUnion (closePairFiber q r) := by
  have hLpos : (0 : ℝ) < Nat.lcm q r := by exact_mod_cast Nat.lcm_pos hq hr
  set N : ℕ := ⌊R * (Nat.lcm q r : ℝ)⌋₊
  rintro ⟨a, b⟩ hab
  rw [closePairs, mem_filter] at hab
  obtain ⟨hab0, hc1, hc2, hdpos, hd⟩ := hab
  simp only at hc1 hc2 hdpos hd
  set x : ℤ := (a : ℤ) * ((r / Nat.gcd q r : ℕ) : ℤ) - (b : ℤ) * ((q / Nat.gcd q r : ℕ) : ℤ)
    with hx
  have ht : (a : ℝ) / q - b / r = (x : ℝ) / (Nat.lcm q r : ℝ) := ovl_arith q r a b hq hr
  have hnorm : dist (((a : ℝ) / q : ℝ) : UnitAddCircle) (((b : ℝ) / r : ℝ) : UnitAddCircle) =
      |((a : ℝ) / q - b / r) - round ((a : ℝ) / q - b / r)| := by
    rw [dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq]
  set k := round ((a : ℝ) / q - b / r) with hk
  set z : ℤ := x - k * (Nat.lcm q r : ℤ) with hz
  have hzR : (z : ℝ) = ((a : ℝ) / q - b / r - k) * Nat.lcm q r := by
    rw [hz]
    push_cast
    rw [ht]
    field_simp
  have habsEq : ((z.natAbs : ℕ) : ℝ) =
      dist (((a : ℝ) / q : ℝ) : UnitAddCircle) (((b : ℝ) / r : ℝ) : UnitAddCircle) * (Nat.lcm q r : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs, hzR, abs_mul, abs_of_pos hLpos, hnorm]
  have hnN : z.natAbs ≤ N := Nat.le_floor (by rw [habsEq]; exact mul_le_mul_of_nonneg_right hd hLpos.le)
  have hnpos : 1 ≤ z.natAbs := by
    have hnR : (0 : ℝ) < z.natAbs := by rw [habsEq]; exact mul_pos hdpos hLpos
    exact_mod_cast hnR
  have hmod : x ≡ z [ZMOD (Nat.lcm q r : ℤ)] :=
    Int.modEq_iff_dvd.2 ⟨-k, by rw [hz]; ring⟩
  rw [mem_biUnion]
  by_cases h0 : 0 ≤ z
  · refine ⟨(z.natAbs, true), mem_product.2 ⟨mem_Icc.2 ⟨hnpos, hnN⟩, mem_univ _⟩, ?_⟩
    rw [closePairFiber, mem_filter]
    refine ⟨hab0, hc1, hc2, ?_⟩
    have : ((z.natAbs : ℕ) : ℤ) = z := Int.natAbs_of_nonneg h0
    simp only [ite_true, this]
    exact hmod
  · refine ⟨(z.natAbs, false), mem_product.2 ⟨mem_Icc.2 ⟨hnpos, hnN⟩, mem_univ _⟩, ?_⟩
    rw [closePairFiber, mem_filter]
    refine ⟨hab0, hc1, hc2, ?_⟩
    have : -((z.natAbs : ℕ) : ℤ) = z := by
      rw [Int.natCast_natAbs, abs_of_neg (not_le.1 h0), neg_neg]
    simp only [Bool.false_eq_true, ite_false, this]
    exact hmod

 
theorem closePairs_eq_empty_of_mul_lcm_lt_one (q r : ℕ) (hq : 0 < q) (hr : 0 < r)
    (R : ℝ) (h : R * (Nat.lcm q r : ℝ) < 1) : closePairs q r R = ∅ := by
  have hs := closePairs_subset_fibers q r hq hr R
  rw [Nat.floor_eq_zero.2 h, Icc_eq_empty (by decide : ¬ (1 : ℕ) ≤ 0), empty_product,
    Finset.biUnion_empty] at hs
  exact subset_empty.1 hs

 
theorem card_closePairs_le : ∃ C : ℝ, 0 < C ∧ ∀ (q r : ℕ) (hq : 0 < q) (hr : 0 < r)
    (R : ℝ), 0 ≤ R → (closePairs q r R).card ≤
      C * R * q.totient * r.totient * Real.exp (Lsum (R * (Nat.lcm q r : ℝ)) q r) := by
  obtain ⟨Cs, hCs, hsieve⟩ := sieve_weighted_coprime
  refine ⟨4 * Cs, by positivity, ?_⟩
  intro q r hq hr R hR
  have hg : 0 < Nat.gcd q r := Nat.gcd_pos_of_pos_left r hq
  have hq' : 0 < q / Nat.gcd q r := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_left q r)) hg
  have hr' : 0 < r / Nat.gcd q r := Nat.div_pos (Nat.le_of_dvd hr (Nat.gcd_dvd_right q r)) hg
  have hm : 0 < coprimePart q r := Nat.mul_pos hq' hr'
  have hgR : (0 : ℝ) < Nat.gcd q r := by exact_mod_cast hg
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hLpos : (0 : ℝ) < Nat.lcm q r := by exact_mod_cast Nat.lcm_pos hq hr
  have hLR : (Nat.lcm q r : ℝ) = q * r / Nat.gcd q r := by
    have h3 : ((Nat.gcd q r : ℕ) : ℝ) * (Nat.lcm q r : ℝ) = q * r := by exact_mod_cast Nat.gcd_mul_lcm q r
    rw [eq_div_iff hgR.ne', mul_comm]
    exact h3
  have hφm : (0 : ℝ) < Nat.totient (coprimePart q r) := by exact_mod_cast Nat.totient_pos.2 hm
  set H : ℝ := R * (Nat.lcm q r : ℝ) with hH
  set N : ℕ := ⌊H⌋₊ with hN
  set K : ℝ := (Nat.gcd q r : ℝ) * ((Nat.totient q : ℝ) / q) * ((Nat.totient r : ℝ) / r) *
    ((coprimePart q r : ℝ) / Nat.totient (coprimePart q r)) with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hH0 : 0 ≤ H := mul_nonneg hR hLpos.le
  set P := closePairs q r R with hP
  let F := closePairFiber q r
  have hsub : P ⊆ (Icc 1 N ×ˢ (univ : Finset Bool)).biUnion F :=
    closePairs_subset_fibers q r hq hr R
  set Bf : ℕ → ℝ := fun n => (if Nat.gcd n (coprimePart q r) = 1 then 1 else 0) *
      (K * ((Nat.gcd n (Nat.gcd q r) : ℝ) / Nat.totient (Nat.gcd n (Nat.gcd q r)))) with hBf
  have hBn : ∀ (n : ℕ) (s : Bool), ((F (n, s)).card : ℝ) ≤ Bf n := by
    intro n s
    have := card_unit_pairs_le q r hq hr (if s then (n : ℤ) else -(n : ℤ))
    have e1 : Int.gcd (if s then (n : ℤ) else -(n : ℤ)) ((coprimePart q r : ℕ) : ℤ) =
        Nat.gcd n (coprimePart q r) := by cases s <;> simp
    have e2 : Int.gcd (if s then (n : ℤ) else -(n : ℤ)) ((Nat.gcd q r : ℕ) : ℤ) =
        Nat.gcd n (Nat.gcd q r) := by cases s <;> simp
    rw [e1, e2] at this
    exact this
  have step2 : (P.card : ℝ) ≤ ∑ n ∈ Icc 1 N, 2 * Bf n := by
    calc (P.card : ℝ) ≤ (((Icc 1 N ×ˢ (univ : Finset Bool)).biUnion F).card : ℝ) := by
          exact_mod_cast card_le_card hsub
      _ ≤ ∑ ns ∈ Icc 1 N ×ˢ (univ : Finset Bool), ((F ns).card : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ = ∑ n ∈ Icc 1 N, ∑ s ∈ (univ : Finset Bool), ((F (n, s)).card : ℝ) :=
          sum_product _ _ _
      _ ≤ ∑ n ∈ Icc 1 N, ∑ _s ∈ (univ : Finset Bool), Bf n :=
          sum_le_sum fun n _ => sum_le_sum fun s _ => hBn n s
      _ = ∑ n ∈ Icc 1 N, 2 * Bf n := by
          refine sum_congr rfl fun n _ => ?_
          rw [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul]
          norm_num
  set S := ∑ h ∈ (Icc 1 ⌊H⌋₊).filter (fun h => Nat.Coprime h (coprimePart q r)),
    ((Nat.gcd h (Nat.gcd q r) : ℝ) / Nat.totient (Nat.gcd h (Nat.gcd q r))) with hS
  have step3 : ∑ n ∈ Icc 1 N, 2 * Bf n = 2 * K * S := by
    rw [hS, sum_filter, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    simp only [hBf, Nat.Coprime]
    split_ifs <;> ring
  
  have hPi0 : 0 ≤ ∏ p ∈ (coprimePart q r).primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ H),
      (1 - (1 : ℝ) / p) := prod_nonneg fun p hp => by
    have : (1:ℝ) ≤ p := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1).one_lt.le
    rw [sub_nonneg, div_le_one (by linarith)]
    exact this
  have step4 : S ≤ Cs * H * ∏ p ∈ (coprimePart q r).primeFactors.filter
      (fun p : ℕ => (p : ℝ) ≤ H), (1 - (1 : ℝ) / p) := by
    by_cases h1 : 1 ≤ H
    · exact hsieve _ _ H hm hg h1
    · have hN0 : ⌊H⌋₊ = 0 := Nat.floor_eq_zero.2 (not_le.1 h1)
      rw [hS, hN0, Finset.Icc_eq_empty (by norm_num), filter_empty, sum_empty]
      exact mul_nonneg (mul_nonneg hCs.le hH0) hPi0
  have hprod : ∏ p ∈ (coprimePart q r).primeFactors.filter (fun p : ℕ => H < (p : ℝ)),
      (1 + 1 / (p : ℝ)) ≤ Real.exp (Lsum H q r) := by
    calc
      _ ≤ ∏ p ∈ (coprimePart q r).primeFactors.filter (fun p : ℕ => H < (p : ℝ)),
          Real.exp (1 / (p : ℝ)) :=
        prod_le_prod₀ (fun _ _ => by positivity) (fun p _ => by simpa only [add_comm] using Real.add_one_le_exp (1 / (p : ℝ)))
      _ ≤ _ := by
        rw [← Real.exp_sum, Lsum]
        exact Real.exp_le_exp.mpr (sum_le_sum_of_subset_of_nonneg
          (fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.le⟩)
          (fun _ _ _ => by positivity))
  have hconst : K * H = R * q.totient * r.totient *
      ((coprimePart q r : ℝ) / Nat.totient (coprimePart q r)) := by
    rw [hK, hH, hLR]
    field_simp
  set Pi1 := ∏ p ∈ (coprimePart q r).primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ H),
      (1 - (1 : ℝ) / p)
  have hE := ovl_euler (coprimePart q r) hm H H le_rfl
  calc
    (P.card : ℝ) ≤ 2 * K * S := step2.trans_eq step3
    _ ≤ 2 * K * (Cs * H * Pi1) := mul_le_mul_of_nonneg_left step4 (by positivity)
    _ = 2 * Cs * (K * H) * Pi1 := by ring
    _ = (2 * Cs * R * q.totient * r.totient) *
        ((coprimePart q r : ℝ) / Nat.totient (coprimePart q r) * Pi1) := by rw [hconst]; ring
    _ ≤ (2 * Cs * R * q.totient * r.totient) * (2 * Real.exp (Lsum H q r)) :=
      mul_le_mul_of_nonneg_left (hE.trans (mul_le_mul_of_nonneg_left hprod (by norm_num))) (by positivity)
    _ = _ := by ring

end DuffinSchaeffer

open scoped BigOperators

namespace Erdos792Tail

/-- Exponentially decreasing shell mass absorbs a square-root loss. -/
theorem dyadic_sqrt_weight_bound {X : Type*} (S : Finset X) (U : X → ℕ) (w E : X → ℝ)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hU : ∀ x ∈ S, 1 < U x) (hw : ∀ x ∈ S, 0 ≤ w x)
    (hweight : ∀ k : ℕ,
      ∑ x ∈ S.filter (fun x => 4^k < U x ∧ U x ≤ 4^(k+1)), w x ≤ C / (4 : ℝ)^k)
    (hE : ∀ x ∈ S, ∀ k : ℕ, 4^k < U x → U x ≤ 4^(k+1) → E x ≤ D * (2 : ℝ)^(k+1)) :
    ∑ x ∈ S, w x * E x ≤ 4 * (C * D) := by
  classical
  let bucket (x : X) := Nat.log 4 (U x - 1)
  let M := S.sup bucket + 1
  have hmaps : ∀ x ∈ S, bucket x ∈ Finset.range M := by
    intro x hx
    apply Finset.mem_range.mpr
    dsimp [M]
    exact Nat.lt_succ_of_le (Finset.le_sup (f := bucket) hx)
  have hfiber (k : ℕ) : S.filter (fun x => bucket x = k) =
      S.filter (fun x => 4^k < U x ∧ U x ≤ 4^(k+1)) := by
    ext x
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro hx
    have hl := Nat.pow_log_le_self 4 (show U x - 1 ≠ 0 by have := hU x hx; omega)
    have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 4) (U x - 1)
    change 4^bucket x ≤ U x - 1 at hl
    change U x - 1 < 4^(bucket x+1) at hu
    have hbelow : 4^bucket x < U x := by have := hU x hx; omega
    have habove : U x ≤ 4^(bucket x+1) := by omega
    constructor
    · intro he
      rw [he] at hbelow habove
      exact ⟨hbelow, habove⟩
    · intro he
      by_contra hn
      rcases lt_or_gt_of_ne hn with h | h
      · have hb : 4^(bucket x+1) ≤ 4^k := Nat.pow_le_pow_right (by decide : 0 < 4) (by omega)
        exact (not_le_of_gt he.1) (habove.trans hb)
      · have hb : 4^(k+1) ≤ 4^bucket x := Nat.pow_le_pow_right (by decide : 0 < 4) (by omega)
        exact (not_le_of_gt hbelow) (he.2.trans hb)
  have hshell (k : ℕ) :
      (∑ x ∈ S.filter (fun x => bucket x = k), w x * E x) ≤
        2 * (C * D) * (1 / 2 : ℝ)^k := by
    rw [hfiber]
    calc
      _ ≤ ∑ x ∈ S.filter (fun x => 4^k < U x ∧ U x ≤ 4^(k+1)), w x * (D * (2 : ℝ)^(k+1)) := by
        apply Finset.sum_le_sum
        intro x hx
        obtain ⟨hxS, hxl, hxu⟩ := Finset.mem_filter.mp hx
        exact mul_le_mul_of_nonneg_left (hE x hxS k hxl hxu) (hw x hxS)
      _ = (∑ x ∈ S.filter (fun x => 4^k < U x ∧ U x ≤ 4^(k+1)), w x) *
          (D * (2 : ℝ)^(k+1)) := by rw [Finset.sum_mul]
      _ ≤ (C / (4 : ℝ)^k) * (D * (2 : ℝ)^(k+1)) :=
        mul_le_mul_of_nonneg_right (hweight k) (by positivity)
      _ = _ := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, pow_succ (2 : ℝ), div_pow, one_pow]
        field_simp
  have hgeom : (∑ k ∈ Finset.range M, (1 / 2 : ℝ)^k) ≤ 2 := by
    have hid : ∀ n : ℕ, (∑ k ∈ Finset.range n, (1 / 2 : ℝ)^k) =
        2 - 2 * (1 / 2 : ℝ)^n := by
      intro n
      induction n with
      | zero => norm_num
      | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
    rw [hid]
    exact sub_le_self _ (by positivity)
  calc
    ∑ x ∈ S, w x * E x =
        ∑ k ∈ Finset.range M, ∑ x ∈ S.filter (fun x => bucket x = k), w x * E x :=
      (Finset.sum_fiberwise_of_maps_to hmaps (fun x => w x * E x)).symm
    _ ≤ ∑ k ∈ Finset.range M, 2 * (C * D) * (1 / 2 : ℝ)^k :=
      Finset.sum_le_sum fun k _ => hshell k
    _ = (2 * (C * D)) * (∑ k ∈ Finset.range M, (1 / 2 : ℝ)^k) := by rw [← Finset.mul_sum]
    _ ≤ (2 * (C * D)) * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = _ := by ring

end Erdos792Tail
namespace DuffinSchaeffer

open Finset

/-- The sum of the numbers of reduced fractions in the prescribed denominators. -/
noncomputable def spacingMass (D : Finset ℕ) : ℝ := ∑ q ∈ D, (q.totient : ℝ)

/-- The numerical consequence of the edge estimate used for spacing. -/
def SpacingEdgeBound : Prop := ∃ C : ℝ, 0 < C ∧
  ∀ (ψ : ℕ → ℝ), (∀ q, 0 ≤ ψ q) → ∀ X Y : ℕ, 1 ≤ X →
    ∑ q ∈ Icc X Y, weight ψ q ≤ 2 → ∀ t : ℝ, 1 ≤ t →
      ∑ e ∈ Et ψ X Y t, weight ψ e.1 * weight ψ e.2 ≤ C / t

/-- Exponentiating a prime reciprocal sum over a band gives a square-root loss. -/
def SpacingBandBound : Prop := ∃ B : ℝ, 0 < B ∧ ∀ (q r : ℕ) (H X : ℝ),
  1 ≤ H → H ≤ X → Lsum X q r < 10 → Real.exp (Lsum H q r) ≤ B * Real.sqrt (X / H)

private theorem spacing_Lsum_antitone (q r : ℕ) : Antitone (fun t => Lsum t q r) := by
  intro a b hab
  unfold Lsum
  exact sum_le_sum_of_subset_of_nonneg
    (fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, hab.trans (mem_filter.mp hp).2⟩)
    (fun _ _ _ => by positivity)

private theorem exists_small_Lsum (q r : ℕ) : ∃ n : ℕ, Lsum (n : ℝ) q r < 10 := by
  let P := (coprimePart q r).primeFactors
  let n := P.sup id + 1
  refine ⟨n, ?_⟩
  have he : P.filter (fun p : ℕ => (n : ℝ) ≤ p) = ∅ := by
    apply eq_empty_iff_forall_notMem.2
    intro p hp
    obtain ⟨hm, hn⟩ := mem_filter.mp hp
    have hl : p ≤ P.sup id := le_sup (f := id) hm
    have hn' : n ≤ p := by exact_mod_cast hn
    dsimp [n] at hn'
    exact (by omega : False)
  change ∑ p ∈ P.filter (fun p : ℕ => (n : ℝ) ≤ p), (1 : ℝ) / p < 10
  rw [he, sum_empty]
  norm_num

private noncomputable def smallTail (q r : ℕ) : ℕ := Nat.find (exists_small_Lsum q r)

private theorem smallTail_spec (q r : ℕ) : Lsum (smallTail q r : ℝ) q r < 10 :=
  Nat.find_spec (exists_small_Lsum q r)

private theorem smallTail_lower (q r n : ℕ) (hn : n < smallTail q r) :
    10 ≤ Lsum (n : ℝ) q r :=
  le_of_not_gt (Nat.find_min (exists_small_Lsum q r) hn)

private theorem spacingMass_pos {D : Finset ℕ} (hD : D.Nonempty) (hpos : ∀ q ∈ D, 0 < q) :
    0 < spacingMass D := by
  apply sum_pos'
  · intro q hq
    positivity
  · obtain ⟨q, hq⟩ := hD
    exact ⟨q, hq, by exact_mod_cast Nat.totient_pos.mpr (hpos q hq)⟩

private noncomputable def normWeight (D : Finset ℕ) (e : ℕ × ℕ) : ℝ :=
  (e.1.totient : ℝ) / spacingMass D * ((e.2.totient : ℝ) / spacingMass D)

private theorem sum_normWeight {D : Finset ℕ} (hD : 0 < spacingMass D) :
    ∑ e ∈ D ×ˢ D, normWeight D e = 1 := by
  rw [sum_product]
  simp only [normWeight, ← mul_sum, ← sum_div]
  change ∑ q ∈ D, ((q.totient : ℝ) / spacingMass D) *
    (spacingMass D / spacingMass D) = 1
  rw [div_self hD.ne']
  simp only [mul_one, ← sum_div]
  change spacingMass D / spacingMass D = 1
  exact div_self hD.ne'

private theorem normalizedEdgeBound (C : ℝ)
    (hedge : ∀ (ψ : ℕ → ℝ), (∀ q, 0 ≤ ψ q) → ∀ X Y : ℕ, 1 ≤ X →
      ∑ q ∈ Icc X Y, weight ψ q ≤ 2 → ∀ t : ℝ, 1 ≤ t →
        ∑ e ∈ Et ψ X Y t, weight ψ e.1 * weight ψ e.2 ≤ C / t)
    (D : Finset ℕ) (hD : 0 < spacingMass D) (hpos : ∀ q ∈ D, 0 < q)
    (t : ℝ) (ht : 1 ≤ t) :
    ∑ e ∈ (D ×ˢ D).filter (fun e => (e.1.lcm e.2 : ℝ) / spacingMass D ≤ t ∧
        10 ≤ Lsum t e.1 e.2), normWeight D e ≤ C / t := by
  classical
  let ψ (q : ℕ) : ℝ := if q ∈ D then (q : ℝ) / spacingMass D else 0
  let Y := D.sup id
  have hψ (q : ℕ) : 0 ≤ ψ q := by dsimp [ψ]; split_ifs <;> positivity
  have hDsub : D ⊆ Icc 1 Y := by
    intro q hq
    exact mem_Icc.mpr ⟨hpos q hq, le_sup (f := id) hq⟩
  have hweight (q : ℕ) (hq : q ∈ D) : weight ψ q = (q.totient : ℝ) / spacingMass D := by
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hpos q hq
    simp only [weight, ψ, if_pos hq]
    field_simp
  have hweight0 (q : ℕ) (hq : q ∉ D) : weight ψ q = 0 := by simp [weight, ψ, hq]
  have hsum : ∑ q ∈ Icc 1 Y, weight ψ q ≤ 2 := by
    rw [← sum_subset hDsub (fun q _ hn => hweight0 q hn)]
    calc
      _ = ∑ q ∈ D, (q.totient : ℝ) / spacingMass D := sum_congr rfl hweight
      _ = 1 := by rw [← sum_div]; exact div_self hD.ne'
      _ ≤ 2 := by norm_num
  have hsub : (D ×ˢ D).filter (fun e => (e.1.lcm e.2 : ℝ) / spacingMass D ≤ t ∧
      10 ≤ Lsum t e.1 e.2) ⊆ Et ψ 1 Y t := by
    intro e he
    obtain ⟨hed, hm, hl⟩ := mem_filter.mp he
    obtain ⟨hq, hr⟩ := mem_product.mp hed
    have hg : (0 : ℝ) ≤ e.1.gcd e.2 := by positivity
    have hgcd : ((e.1.gcd e.2 : ℕ) : ℝ) * (e.1.lcm e.2 : ℝ) = (e.1 : ℝ) * e.2 := by
      exact_mod_cast Nat.gcd_mul_lcm e.1 e.2
    have hM : Mqr ψ e.1 e.2 = (e.1.lcm e.2 : ℝ) / spacingMass D * e.1.gcd e.2 := by
      simp only [Mqr, ψ, if_pos hq, if_pos hr]
      have heq : (e.2 : ℝ) * ((e.1 : ℝ) / spacingMass D) = (e.1 : ℝ) * (e.2 / spacingMass D) := by ring
      rw [heq, max_self]
      field_simp
      linarith
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hDsub hq, hDsub hr⟩,
      hM ▸ mul_le_mul_of_nonneg_right hm hg, hl⟩
  calc
    _ = ∑ e ∈ (D ×ˢ D).filter (fun e => (e.1.lcm e.2 : ℝ) / spacingMass D ≤ t ∧
        10 ≤ Lsum t e.1 e.2), weight ψ e.1 * weight ψ e.2 := by
      apply sum_congr rfl
      intro e he
      obtain ⟨hq, hr⟩ := mem_product.mp (mem_filter.mp he).1
      rw [hweight _ hq, hweight _ hr]
      rfl
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ =>
      mul_nonneg (div_nonneg (mul_nonneg (by positivity) (hψ _)) (by positivity))
        (div_nonneg (mul_nonneg (by positivity) (hψ _)) (by positivity)))).trans
      (hedge ψ hψ 1 Y le_rfl hsum t ht)

end DuffinSchaeffer

namespace DuffinSchaeffer

open Finset

/-- The expected local Euler-factor loss over pairs with nonzero possible separation. -/
theorem average_exp_Lsum (hEdge : SpacingEdgeBound) (hBand : SpacingBandBound) :
    ∃ K : ℝ, 0 < K ∧ ∀ (D : Finset ℕ), D.Nonempty → (∀ q ∈ D, 0 < q) →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        ∑ e ∈ (D ×ˢ D).filter (fun e => 1 ≤ δ / spacingMass D * (e.1.lcm e.2 : ℝ)),
          normWeight D e * Real.exp (Lsum (δ / spacingMass D * (e.1.lcm e.2 : ℝ)) e.1 e.2)
          ≤ K / Real.sqrt δ := by
  classical
  obtain ⟨C, hC, hEdge⟩ := hEdge
  obtain ⟨B, hB, hBand⟩ := hBand
  refine ⟨2 * B + 4 * (C * B), by positivity, ?_⟩
  intro D hDn hpos δ hδ hδ1
  have hD := spacingMass_pos hDn hpos
  let S (e : ℕ × ℕ) : ℝ := (e.1.lcm e.2 : ℝ) / spacingMass D
  let H (e : ℕ × ℕ) : ℝ := δ / spacingMass D * (e.1.lcm e.2 : ℝ)
  let U (e : ℕ × ℕ) : ℕ := smallTail e.1 e.2
  let loss (e : ℕ × ℕ) : ℝ := Real.exp (Lsum (H e) e.1 e.2)
  let A := (D ×ˢ D).filter fun e => 1 ≤ H e
  let good (e : ℕ × ℕ) : Prop := (U e : ℝ) ≤ 4 * S e
  let Bad := A.filter fun e => ¬ good e
  have hHS (e : ℕ × ℕ) : H e = δ * S e := by simp only [H, S]; ring
  have hH (e) (he : e ∈ A) : 1 ≤ H e := (mem_filter.mp he).2
  have hS (e) (he : e ∈ A) : 1 ≤ S e := by
    have heH := hH e he
    rw [hHS] at heH
    have hS0 : 0 ≤ S e := by dsimp [S]; positivity
    exact heH.trans (mul_le_of_le_one_left hS0 hδ1)
  have hw (e : ℕ × ℕ) : 0 ≤ normWeight D e := by unfold normWeight; positivity
  have hdpos : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  have hGood (e) (he : e ∈ A) (heg : good e) : loss e ≤ 2 * B / Real.sqrt δ := by
    have heS : 0 < S e := lt_of_lt_of_le zero_lt_one (hS e he)
    have heH : H e ≤ 4 * S e := by
      rw [hHS]
      calc
        δ * S e ≤ S e := mul_le_of_le_one_left heS.le hδ1
        _ ≤ _ := by linarith
    have ht := (spacing_Lsum_antitone e.1 e.2 heg).trans_lt (smallTail_spec e.1 e.2)
    change Real.exp (Lsum (H e) e.1 e.2) ≤ _
    refine (hBand e.1 e.2 (H e) (4 * S e) (hH e he) heH ht).trans_eq ?_
    have hratio : 4 * S e / H e = 4 / δ := by rw [hHS]; field_simp
    rw [hratio, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num]
    ring
  have hGoodSum : (∑ e ∈ A.filter good, normWeight D e * loss e) ≤ 2 * B / Real.sqrt δ := by
    calc
      _ ≤ ∑ e ∈ A.filter good, normWeight D e * (2 * B / Real.sqrt δ) :=
        sum_le_sum fun e he => mul_le_mul_of_nonneg_left
          (hGood e (mem_filter.mp he).1 (mem_filter.mp he).2) (hw e)
      _ = (∑ e ∈ A.filter good, normWeight D e) * (2 * B / Real.sqrt δ) := by rw [sum_mul]
      _ ≤ 1 * (2 * B / Real.sqrt δ) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [← sum_normWeight hD]
        exact sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans (filter_subset _ _))
          (fun e _ _ => hw e)
      _ = _ := one_mul _
  have hBadU (e) (he : e ∈ Bad) : 1 < U e := by
    obtain ⟨heA, heB⟩ := mem_filter.mp he
    have hu : 4 * S e < (U e : ℝ) := not_le.mp heB
    have hu' : (1 : ℝ) < (U e : ℝ) := by linarith [hS e heA]
    exact_mod_cast hu'
  have hWeightShell (k : ℕ) :
      ∑ e ∈ Bad.filter (fun e => 4^k < U e ∧ U e ≤ 4^(k+1)), normWeight D e ≤ C / (4 : ℝ)^k := by
    have ht : (1 : ℝ) ≤ 4^k := one_le_pow₀ (by norm_num)
    refine (sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ => hw e)).trans
      (normalizedEdgeBound C hEdge D hD hpos _ ht)
    intro e he
    obtain ⟨heB, hUlo, hUhi⟩ := mem_filter.mp he
    obtain ⟨heA, heg⟩ := mem_filter.mp heB
    have heD := (mem_filter.mp heA).1
    have hhi : (U e : ℝ) ≤ 4^(k+1) := by exact_mod_cast hUhi
    have hSlt : 4 * S e < (U e : ℝ) := not_le.mp heg
    have hSt : S e ≤ 4^k := by rw [pow_succ] at hhi; linarith
    have htail := smallTail_lower e.1 e.2 (4^k) hUlo
    push_cast at htail
    exact mem_filter.mpr ⟨heD, hSt, htail⟩
  have hLossShell (e) (he : e ∈ Bad) (k : ℕ) (_hlo : 4^k < U e) (hhi : U e ≤ 4^(k+1)) :
      loss e ≤ B * (2 : ℝ)^(k+1) := by
    obtain ⟨heA, heg⟩ := mem_filter.mp he
    have hX : H e ≤ (U e : ℝ) := by
      have hg : 4 * S e < (U e : ℝ) := not_le.mp heg
      rw [hHS]
      nlinarith only [hS e heA, hg, mul_le_mul_of_nonneg_right hδ1 (zero_le_one.trans (hS e heA))]
    have hhi' : (U e : ℝ) ≤ 4^(k+1) := by exact_mod_cast hhi
    have hr : (U e : ℝ) / H e ≤ (4 : ℝ)^(k+1) :=
      (div_le_self (by positivity) (hH e heA)).trans hhi'
    have hb := hBand e.1 e.2 (H e) (U e) (hH e heA) hX (smallTail_spec e.1 e.2)
    refine hb.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr) hB.le).trans_eq ?_)
    have hs : Real.sqrt ((4 : ℝ)^(k+1)) = (2 : ℝ)^(k+1) := by
      rw [show (4 : ℝ) = 2^2 by norm_num, ← pow_mul, Nat.mul_comm, pow_mul, Real.sqrt_sq (by positivity)]
    rw [hs]
  have hBadSum : (∑ e ∈ Bad, normWeight D e * loss e) ≤ 4 * (C * B) :=
    Erdos792Tail.dyadic_sqrt_weight_bound Bad U (normWeight D) loss hC.le hB.le hBadU
      (fun e _ => hw e) hWeightShell hLossShell
  change (∑ e ∈ A, normWeight D e * loss e) ≤ _
  rw [← sum_filter_add_sum_filter_not A good]
  calc
    _ ≤ 2 * B / Real.sqrt δ + 4 * (C * B) := add_le_add hGoodSum hBadSum
    _ ≤ _ := by
      rw [add_div]
      apply add_le_add le_rfl
      have h := Real.sqrt_le_one.mpr hδ1
      exact (le_div_iff₀ hdpos).2 (mul_le_of_le_one_right (by positivity) h)

end DuffinSchaeffer

namespace DuffinSchaeffer

open Finset

/-- A fixed fraction of this scale isolates at least half the reduced fractions. -/
theorem isolated_reduced_fraction_scale (hEdge : SpacingEdgeBound) (hBand : SpacingBandBound) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ ∀ (D : Finset ℕ), D.Nonempty → (∀ q ∈ D, 0 < q) →
      2 * (∑ q ∈ D, ∑ r ∈ D, (closePairs q r (δ / spacingMass D)).card) ≤
        ∑ q ∈ D, q.totient := by
  classical
  obtain ⟨C, hC, hLocal⟩ := card_closePairs_le
  obtain ⟨K, hK, hAverage⟩ := average_exp_Lsum hEdge hBand
  let x : ℝ := 1 / (2 + 4 * (C * K))
  have hx : 0 < x := by dsimp [x]; positivity
  have hxhalf : x ≤ 1 / 2 := by
    dsimp [x]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith [mul_pos hC hK]
  let δ := x^2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδquarter : δ ≤ 1 / 4 := by
    have hb := pow_le_pow_left₀ hx.le hxhalf 2
    norm_num at hb
    exact hb
  have hδ1 : δ ≤ 1 := by linarith
  have hsqrt : Real.sqrt δ = x := Real.sqrt_sq hx.le
  have hxK : C * K * x ≤ 1 / 2 := by
    dsimp [x]
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith [mul_pos hC hK]
  refine ⟨δ, hδ, hδquarter, ?_⟩
  intro D hDn hPos
  have hD := spacingMass_pos hDn hPos
  let R := δ / spacingMass D
  let P := D ×ˢ D
  let H (e : ℕ × ℕ) : ℝ := R * (e.1.lcm e.2 : ℝ)
  let A := P.filter (fun e => 1 ≤ H e)
  let L (e : ℕ × ℕ) : ℝ := Real.exp (Lsum (H e) e.1 e.2)
  let n (e : ℕ × ℕ) : ℝ := (closePairs e.1 e.2 R).card
  have hsum : ∑ e ∈ P, n e = ∑ e ∈ A, n e := by
    symm
    apply sum_subset (filter_subset _ _)
    intro e he heA
    obtain ⟨hq, hr⟩ := mem_product.mp he
    have hl : H e < 1 := not_le.mp fun h => heA (mem_filter.mpr ⟨he,h⟩)
    rw [show n e = ((closePairs e.1 e.2 R).card : ℝ) by rfl,
      closePairs_eq_empty_of_mul_lcm_lt_one e.1 e.2 (hPos _ hq) (hPos _ hr) R hl, card_empty, Nat.cast_zero]
  have hpoint (e) (he : e ∈ A) : n e ≤ (C * δ * spacingMass D) * (normWeight D e * L e) := by
    obtain ⟨hq, hr⟩ := mem_product.mp (mem_filter.mp he).1
    have h := hLocal e.1 e.2 (hPos _ hq) (hPos _ hr) R (by dsimp [R]; positivity)
    refine h.trans_eq ?_
    change C * R * (e.1.totient : ℝ) * (e.2.totient : ℝ) * L e = _
    unfold normWeight R
    field_simp [hD.ne']
  have htotal : ∑ e ∈ P, n e ≤ spacingMass D / 2 := by
    calc
      _ = ∑ e ∈ A, n e := hsum
      _ ≤ ∑ e ∈ A, (C * δ * spacingMass D) * (normWeight D e * L e) := sum_le_sum hpoint
      _ = (C * δ * spacingMass D) * (∑ e ∈ A, normWeight D e * L e) := by rw [mul_sum]
      _ ≤ (C * δ * spacingMass D) * (K / Real.sqrt δ) :=
        mul_le_mul_of_nonneg_left (hAverage D hDn hPos δ hδ hδ1) (by positivity)
      _ = (C * K * x) * spacingMass D := by
        rw [hsqrt]
        dsimp only [δ]
        field_simp [hx.ne']
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hxK hD.le
        linarith
  have hsumNat : (2 : ℝ) * (∑ q ∈ D, ∑ r ∈ D, ((closePairs q r R).card : ℝ)) ≤ spacingMass D := by
    have hprod : ∑ e ∈ P, n e = ∑ q ∈ D, ∑ r ∈ D, ((closePairs q r R).card : ℝ) :=
      sum_product D D n
    rw [← hprod]
    linarith
  unfold spacingMass at hsumNat
  exact_mod_cast hsumNat

end DuffinSchaeffer
namespace DuffinSchaeffer

open Finset

/-- The factor from primes between two cutoffs is absorbed by a square-root loss. -/
theorem spacingBandBound : SpacingBandBound := by
  classical
  let l := Real.log 2
  have hl : 0 < l := Real.log_pos (by norm_num)
  refine ⟨Real.exp (10 + 1 / 2 + 100 / l) * (1 + 4 / l), by positivity, ?_⟩
  intro q r H X hH hHX hXtail
  let Y := max 2 (H / 2)
  let Z := max 2 X
  have hX : 1 ≤ X := hH.trans hHX
  have hY : (2 : ℝ) ≤ Y := le_max_left _ _
  have hYZ : Y ≤ Z := max_le_max le_rfl (by linarith)
  have hYpos : 0 < Y := by linarith
  have hZpos : 0 < Z := hYpos.trans_le hYZ
  have hHpos : 0 < H := by linarith
  have hlogY : 0 < Real.log Y := Real.log_pos (by linarith)
  have hlogZ : 0 < Real.log Z := Real.log_pos (by linarith)
  have hlogYl : l ≤ Real.log Y := Real.log_le_log (by norm_num) hY
  let P := (coprimePart q r).primeFactors
  let low := P.filter (fun p : ℕ => H ≤ p)
  let high := P.filter (fun p : ℕ => X ≤ p)
  let mid := low.filter (fun p : ℕ => ¬ X ≤ p)
  let band := (Ioc ⌊Y⌋₊ ⌊Z⌋₊).filter Nat.Prime
  let f (p : ℕ) : ℝ := 1 / (p : ℝ)
  have hpart : low.filter (fun p : ℕ => X ≤ p) = high := by
    ext p
    simp only [low, high, mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,hHX.trans h.2⟩,h.2⟩⟩
  have hsum : Lsum H q r = Lsum X q r + ∑ p ∈ mid, f p := by
    change (∑ p ∈ low, f p) = (∑ p ∈ high, f p) + ∑ p ∈ mid, f p
    rw [← hpart]
    exact (sum_filter_add_sum_filter_not low (fun p : ℕ => X ≤ p) f).symm
  have hsub : mid ⊆ insert 2 band := by
    intro p hp
    obtain ⟨hlo, hpX⟩ := mem_filter.mp hp
    obtain ⟨hpP, hpH⟩ := mem_filter.mp hlo
    have hpP' := Nat.prime_of_mem_primeFactors hpP
    apply mem_insert.mpr
    by_cases h2 : p = 2
    · exact Or.inl h2
    · right
      have hp2 : (2 : ℝ) < p := by
        have : 2 < p := lt_of_le_of_ne hpP'.two_le (Ne.symm h2)
        exact_mod_cast this
      have hpY : Y < p := max_lt hp2 (by linarith)
      have hpZ : (p : ℝ) ≤ Z := (lt_of_not_ge hpX).le.trans (le_max_right _ _)
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt hYpos.le).mpr hpY, Nat.le_floor hpZ⟩, hpP'⟩
  have h2not : 2 ∉ band := by
    intro hb
    have h := (mem_Ioc.mp (mem_filter.mp hb).1).1
    have hh : 2 ≤ ⌊Y⌋₊ := Nat.le_floor (by exact_mod_cast hY)
    omega
  have hmid : ∑ p ∈ mid, f p ≤ 1 / 2 + ∑ p ∈ band, f p := by
    have h : (∑ p ∈ mid, f p) ≤ ∑ p ∈ insert 2 band, f p :=
      sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by dsimp [f]; positivity)
    rwa [sum_insert h2not] at h
  have hmert : ∑ p ∈ band, f p ≤ Real.log (Real.log Z / Real.log Y) + 100 / Real.log Y :=
    sum_inv_prime_Ioc_le Y Z hY hYZ
  have herror : 100 / Real.log Y ≤ 100 / l := div_le_div_of_nonneg_left (by norm_num) hl hlogYl
  have htot : Lsum H q r ≤ (10 + 1 / 2 + 100 / l) + Real.log (Real.log Z / Real.log Y) := by
    rw [hsum]
    linarith only [hXtail, hmid, hmert, herror]
  have h_ratio : (1 : ℝ) ≤ X / H := (le_div_iff₀ hHpos).2 (by simpa using hHX)
  have h_sqrt_ratio : (1 : ℝ) ≤ Real.sqrt (X / H) := by
    simpa using Real.sqrt_le_sqrt h_ratio
  have hbase : Z / Y ≤ 4 * (X / H) := by
    have hZ : Z ≤ 2 * X := max_le (by linarith) (by linarith)
    have hhalf : H / 2 ≤ Y := le_max_right _ _
    calc
      Z / Y ≤ (2 * X) / Y := div_le_div_of_nonneg_right hZ hYpos.le
      _ ≤ (2 * X) / (H / 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hhalf
      _ = _ := by ring
  have hlog : Real.log (Z / Y) ≤ 4 * Real.sqrt (X / H) := by
    have hZY : 0 < Z / Y := div_pos hZpos hYpos
    have hs := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hZY)
    rw [Real.log_sqrt hZY.le] at hs
    have hsq := Real.sqrt_le_sqrt hbase
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num] at hsq
    linarith only [hs, hsq]
  have hquot : Real.log Z / Real.log Y ≤ (1 + 4 / l) * Real.sqrt (X / H) := by
    have hrel : Real.log Z / Real.log Y = 1 + Real.log (Z / Y) / Real.log Y := by
      rw [Real.log_div hZpos.ne' hYpos.ne']
      field_simp
      ring
    have h1 : 0 ≤ 4 * Real.sqrt (X / H) := by positivity
    have h2 := div_le_div_of_nonneg_left h1 hl hlogYl
    rw [hrel]
    calc
      _ ≤ 1 + (4 * Real.sqrt (X / H)) / Real.log Y := by
        exact add_le_add le_rfl (div_le_div_of_nonneg_right hlog hlogY.le)
      _ ≤ Real.sqrt (X / H) + (4 * Real.sqrt (X / H)) / l := add_le_add h_sqrt_ratio h2
      _ = _ := by ring
  calc
    Real.exp (Lsum H q r) ≤ Real.exp ((10 + 1 / 2 + 100 / l) + Real.log (Real.log Z / Real.log Y)) :=
      Real.exp_le_exp.mpr htot
    _ = Real.exp (10 + 1 / 2 + 100 / l) * (Real.log Z / Real.log Y) := by
      rw [Real.exp_add, Real.exp_log (div_pos hlogZ hlogY)]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hquot (by positivity)

/-- The absolute scale at which at least half the reduced fractions are isolated. -/
theorem isolated_reduced_fraction_scale_of_edge (hEdge : SpacingEdgeBound) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ ∀ (D : Finset ℕ), D.Nonempty → (∀ q ∈ D, 0 < q) →
      2 * (∑ q ∈ D, ∑ r ∈ D, (closePairs q r (δ / spacingMass D)).card) ≤
        ∑ q ∈ D, q.totient := isolated_reduced_fraction_scale hEdge spacingBandBound

end DuffinSchaeffer
end

section

open scoped BigOperators

namespace Erdos792Isolation

/-- Isolated integral jumps on a finite cyclic grid give many cells with substantial deviation. -/
theorem isolated_jumps_deviation {G : Type*} [AddCommGroup G] [Fintype G]
    (g : ℤ →+ G) (f : G → ℝ) (L : ℕ) (good : Finset G)
    (hperiod : ∀ k : ℤ, |k| ≤ 2 * (L : ℤ) → g k = 0 → k = 0)
    (hjump : ∀ a ∈ good, 1 ≤ |f a - f (a - g 1)|)
    (hiso : ∀ a ∈ good, ∀ k : ℤ, k ≠ 0 → |k| ≤ 2 * (L : ℤ) →
      f (a + g k) = f (a + g k - g 1)) :
    letI := Classical.propDecidable;
    good.card * L ≤ (Finset.univ.filter fun a => (1 / 2 : ℝ) ≤ |f a|).card := by
  classical
  let shift (a : G) (j : ℕ) : ℤ := if (1 / 2 : ℝ) ≤ |f a| then j else -(j : ℤ) - 1
  let block (a : G) := (Finset.range L).image fun j => a + g (shift a j)
  have hprev (a : G) (x : ℤ) : a + g x - g 1 = a + g (x - 1) := by
    rw [map_sub]; abel
  have hlocal (a : G) (ha : a ∈ good) (x : ℤ) (hx : x ≠ 0) (hL : |x| ≤ 2 * (L : ℤ)) :
      f (a + g x) = f (a + g (x - 1)) := by
    rw [← hprev]
    exact hiso a ha x hx hL
  have hforward (a : G) (ha : a ∈ good) (j : ℕ) (hj : j ≤ L) :
      f (a + g (j : ℤ)) = f a := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hx : ((j + 1 : ℕ) : ℤ) ≠ 0 := by omega
      have hL : |((j + 1 : ℕ) : ℤ)| ≤ 2 * (L : ℤ) := by
        rw [abs_of_nonneg (by positivity)]
        omega
      rw [hlocal a ha _ hx hL]
      have hstep : ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) := by omega
      rw [hstep]
      exact ih (by omega)
  have hbackward (a : G) (ha : a ∈ good) (j : ℕ) (hj : j ≤ L) :
      f (a + g (-(j : ℤ) - 1)) = f (a - g 1) := by
    induction j with
    | zero => simp [sub_eq_add_neg]
    | succ j ih =>
      have hx : -(j : ℤ) - 1 ≠ 0 := by omega
      have hL : |-(j : ℤ) - 1| ≤ 2 * (L : ℤ) := by
        rw [abs_of_nonpos (by omega)]
        omega
      have hc := (hlocal a ha _ hx hL).symm.trans (ih (by omega))
      have hstep : -((j + 1 : ℕ) : ℤ) - 1 = -(j : ℤ) - 1 - 1 := by omega
      rw [hstep]
      exact hc
  have habs (a : G) (j : ℕ) (hj : j < L) : |shift a j| ≤ L := by
    unfold shift
    split
    · rw [abs_of_nonneg (by positivity)]
      omega
    · rw [abs_of_nonpos (by omega)]
      omega
  have hsize (a : G) : (block a).card = L := by
    rw [← Finset.card_range L]
    apply Finset.card_image_of_injOn
    intro j hj k hk he
    have hjL : j < L := Finset.mem_range.mp hj
    have hkL : k < L := Finset.mem_range.mp hk
    have he' : g (shift a j) = g (shift a k) := add_left_cancel he
    have hz : g (shift a j - shift a k) = 0 := by simp [map_sub, he']
    have hb : |shift a j - shift a k| ≤ 2 * (L : ℤ) := by
      calc
        _ ≤ |shift a j| + |shift a k| := abs_sub _ _
        _ ≤ _ := by linarith [habs a j hjL, habs a k hkL]
    have heq : shift a j - shift a k = 0 := hperiod _ hb hz
    unfold shift at heq
    split at heq <;> omega
  have hbig (a : G) (ha : a ∈ good) (j : ℕ) (hj : j < L) :
      (1 / 2 : ℝ) ≤ |f (a + g (shift a j))| := by
    unfold shift
    split
    · rename_i h
      rw [hforward a ha j hj.le]
      exact h
    · rename_i h
      rw [hbackward a ha j hj.le]
      have hh := (hjump a ha).trans (abs_sub _ _)
      linarith
  have hdis : (good : Set G).PairwiseDisjoint block := by
    intro a ha b hb hab
    refine Finset.disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨j, hj, hjx⟩ := Finset.mem_image.mp hx
    obtain ⟨k, hk, hkx⟩ := Finset.mem_image.mp hx'
    have hjL : j < L := Finset.mem_range.mp hj
    have hkL : k < L := Finset.mem_range.mp hk
    let D := shift a j - shift b k
    have hD : |D| ≤ 2 * (L : ℤ) := by
      calc
        _ ≤ |shift a j| + |shift b k| := abs_sub _ _
        _ ≤ _ := by linarith [habs a j hjL, habs b k hkL]
    have hDsolve : b = a + g D := by
      dsimp [D]
      rw [map_sub, ← add_sub_assoc, hjx, ← hkx]
      abel
    have hDne : D ≠ 0 := by
      intro h0
      apply hab
      simpa [h0] using hDsolve.symm
    have hnone := hiso a ha D hDne hD
    rw [← hDsolve] at hnone
    have he := hjump b hb
    rw [hnone, sub_self, abs_zero] at he
    norm_num at he
  have hsub : good.biUnion block ⊆ (Finset.univ.filter fun a : G => (1 / 2 : ℝ) ≤ |f a|) := by
    intro a ha
    obtain ⟨b, hb, hm⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbig b hb j (Finset.mem_range.mp hj)⟩
  have hc := Finset.card_le_card hsub
  simpa [Finset.card_biUnion hdis, hsize] using hc



noncomputable def closePairs {G : Type*} [AddCommGroup G]
    (g : ℤ →+ G) (L : ℕ) (D : Finset G) : Finset (G × G) := by
  classical
  exact (D ×ˢ D).filter (fun ab => ab.1 ≠ ab.2 ∧
    ∃ k : ℤ, |k| ≤ 2 * (L : ℤ) ∧ ab.2 = ab.1 + g k)

private theorem mem_closePairs {G : Type*} [AddCommGroup G]
    {g : ℤ →+ G} {L : ℕ} {D : Finset G} {a b : G} :
    (a, b) ∈ closePairs g L D ↔ a ∈ D ∧ b ∈ D ∧ a ≠ b ∧
      ∃ k : ℤ, |k| ≤ 2 * (L : ℤ) ∧ b = a + g k := by
  classical
  simp [closePairs, and_assoc]

/-- At most one starting vertex is spoiled per ordered close pair of distinct jumps. -/
theorem deviation_of_pair_bound {G : Type*} [AddCommGroup G] [Fintype G]
    (g : ℤ →+ G) (f : G → ℝ) (L : ℕ) (D : Finset G)
    (hperiod : ∀ k : ℤ, |k| ≤ 2 * (L : ℤ) → g k = 0 → k = 0)
    (hD : ∀ a : G, a ∈ D ↔ f a ≠ f (a - g 1))
    (hjump : ∀ a ∈ D, 1 ≤ |f a - f (a - g 1)|)
    (hclose : 2 * (closePairs g L D).card ≤ D.card) :
    letI := Classical.propDecidable;
       D.card * L ≤ 2 * (Finset.univ.filter fun a => (1 / 2 : ℝ) ≤ |f a|).card := by
  classical
  let bad := (closePairs g L D).image Prod.fst
  let good := D \ bad
  have hbad : bad ⊆ D := by
    intro a ha
    obtain ⟨⟨a', b⟩, hpair, rfl⟩ := Finset.mem_image.mp ha
    exact (mem_closePairs.mp hpair).1
  have hhalf : D.card ≤ 2 * good.card := by
    have hb : bad.card ≤ (closePairs g L D).card := Finset.card_image_le
    have he := Finset.card_sdiff_add_card_eq_card hbad
    change good.card + bad.card = D.card at he
    omega
  have hgood : good ⊆ D := Finset.sdiff_subset
  have hiso (a : G) (ha : a ∈ good) (k : ℤ) (hk : k ≠ 0) (hL : |k| ≤ 2 * (L : ℤ)) :
      f (a + g k) = f (a + g k - g 1) := by
    by_contra hne
    have hb : a + g k ∈ D := (hD _).mpr hne
    have hab : a ≠ a + g k := by
      intro he
      have hg0 : g k = 0 := by
        apply add_left_cancel (a := a)
        simpa using he.symm
      exact hk (hperiod k hL hg0)
    have hp : (a, a + g k) ∈ closePairs g L D := mem_closePairs.mpr
      ⟨hgood ha, hb, hab, k, hL, rfl⟩
    exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_image.mpr ⟨_, hp, rfl⟩)
  have hle := isolated_jumps_deviation g f L good hperiod (fun a ha => hjump a (hgood ha)) hiso
  calc
    D.card * L ≤ (2 * good.card) * L := Nat.mul_le_mul_right _ hhalf
    _ = 2 * (good.card * L) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hle


end Erdos792Isolation
end

section

namespace Erdos792Farey

/-- The boundary with index `x.val` represented on the unit circle. -/
noncomputable def gridAngle {Q : ℕ} (x : ZMod Q) : UnitAddCircle :=
  (((x.val : ℝ) / Q : ℝ) : UnitAddCircle)

/-- The integer-step action on the grid. -/
def gridStep (Q : ℕ) : ℤ →+ ZMod Q := Int.castAddHom (ZMod Q)

theorem index_injective {Q : ℕ} [NeZero Q] : Function.Injective (gridAngle (Q := Q)) := by
  have hQ : (0 : ℝ) < Q := by exact_mod_cast (NeZero.pos Q)
  intro x y he
  have hx : (x.val : ℝ) / Q ∈ Set.Ico (0 : ℝ) (0 + 1) := by
    constructor
    · positivity
    · rw [zero_add, div_lt_one hQ]
      exact_mod_cast ZMod.val_lt x
  have hy : (y.val : ℝ) / Q ∈ Set.Ico (0 : ℝ) (0 + 1) := by
    constructor
    · positivity
    · rw [zero_add, div_lt_one hQ]
      exact_mod_cast ZMod.val_lt y
  have hd := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) hx hy).mp he
  have hc : (x.val : ℝ) = y.val := by
    simpa only [div_mul_cancel₀ _ hQ.ne'] using congrArg (fun r : ℝ => r * Q) hd
  exact ZMod.val_injective Q (by exact_mod_cast hc)

/-- Distinct grid sites separated by a short integer step have the corresponding circular distance. -/
theorem distance_of_steps {Q : ℕ} [NeZero Q] {a b : ZMod Q} {k : ℤ}
    (he : b = a + gridStep Q k) (hk : |(k : ℝ) / Q| ≤ 1 / 2) :
    dist (gridAngle a) (gridAngle b) = |(k : ℝ) / Q| := by
  have hcast : ((((a.val : ℤ) + k : ℤ) : ZMod Q)) = (b.val : ZMod Q) := by
    push_cast
    simpa [gridStep] using he.symm
  obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ((a.val : ℤ) + k) (b.val : ℤ) Q).mp
    (by simpa only [Int.cast_natCast] using hcast)
  have hmR : (b.val : ℝ) - ((a.val : ℝ) + (k : ℝ)) = (Q : ℝ) * (m : ℝ) := by
    exact_mod_cast hm
  have hQ : (0 : ℝ) < Q := by exact_mod_cast (NeZero.pos Q)
  have hf : (b.val : ℝ) / Q - (a.val : ℝ) / Q = (k : ℝ) / Q + (m : ℝ) := by
    field_simp
    linarith
  have hZ : (((m : ℝ) : UnitAddCircle)) = 0 := by
    calc
      _ = ((m • (1 : ℝ) : ℝ) : UnitAddCircle) := by simp
      _ = m • ((1 : ℝ) : UnitAddCircle) := AddCircle.coe_zsmul (1 : ℝ)
      _ = 0 := by rw [AddCircle.coe_period]; simp
  rw [dist_comm, dist_eq_norm, gridAngle, gridAngle, ← AddCircle.coe_sub, hf, AddCircle.coe_add, hZ, add_zero]
  exact (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr (by simpa using hk)

/-- A fixed denominator dividing the modulus yields a boundary for each reduced numerator. -/
def gridFraction (Q d u : ℕ) : ZMod Q := (Q / d * u : ℕ)

theorem gridFraction_val {Q d u : ℕ} (hQ : 0 < Q) (hdu : u < d) (hdQ : d ∣ Q) :
    (gridFraction Q d u).val = Q / d * u := by
  unfold gridFraction
  apply ZMod.val_natCast_of_lt
  have hp : 0 < Q / d := Nat.div_pos (Nat.le_of_dvd hQ hdQ) (by omega)
  calc
    Q / d * u < Q / d * d := Nat.mul_lt_mul_of_pos_left hdu hp
    _ = Q := Nat.div_mul_cancel hdQ

theorem gridFraction_angle {Q d u : ℕ} (hQ : 0 < Q) (hdu : u < d) (hdQ : d ∣ Q) :
    gridAngle (gridFraction Q d u) = (((u : ℝ) / d : ℝ) : UnitAddCircle) := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hdr : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hprod : ((Q / d : ℕ) : ℝ) * d = Q := by exact_mod_cast Nat.div_mul_cancel hdQ
  unfold gridAngle
  rw [gridFraction_val hQ hdu hdQ, Nat.cast_mul]
  congr 1
  apply (div_eq_div_iff hQr.ne' hdr.ne').mpr
  linear_combination (u : ℝ) * hprod

theorem gridFraction_reduced_injective {Q d e u v : ℕ} [NeZero Q]
    (hdu : u < d) (hev : v < e) (hdQ : d ∣ Q) (heQ : e ∣ Q)
    (hcdu : u.Coprime d) (hcev : v.Coprime e)
    (heq : gridFraction Q d u = gridFraction Q e v) : d = e ∧ u = v := by
  have hQ : 0 < Q := NeZero.pos Q
  have hd : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have he : (0 : ℝ) < e := by exact_mod_cast (show 0 < e by omega)
  have hangle := congrArg gridAngle heq
  rw [gridFraction_angle hQ hdu hdQ, gridFraction_angle hQ hev heQ] at hangle
  have hu : (u : ℝ) / d ∈ Set.Ico (0 : ℝ) (0 + 1) := by
    constructor
    · positivity
    · rw [zero_add, div_lt_one hd]
      exact_mod_cast hdu
  have hv : (v : ℝ) / e ∈ Set.Ico (0 : ℝ) (0 + 1) := by
    constructor
    · positivity
    · rw [zero_add, div_lt_one he]
      exact_mod_cast hev
  have hfract := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) hu hv).mp hangle
  have hcross : u * e = v * d := by exact_mod_cast (div_eq_div_iff hd.ne' he.ne').mp hfract
  have hdvd : d ∣ e := hcdu.symm.dvd_mul_left.mp (hcross ▸ (dvd_mul_left d v))
  have hevd : e ∣ d := hcev.symm.dvd_mul_left.mp (hcross.symm ▸ (dvd_mul_left e u))
  have hde : d = e := Nat.dvd_antisymm hdvd hevd
  refine ⟨hde, ?_⟩
  subst e
  exact Nat.eq_of_mul_eq_mul_right (by omega) hcross


end Erdos792Farey
end

section

open scoped BigOperators

namespace Erdos792Farey

private def numerators (d : ℕ) : Finset ℕ :=
  (Finset.range d).filter (fun u => d.Coprime u)

/-- The grid points whose reduced denominator belongs to `D`. -/
noncomputable def points (Q : ℕ) (D : Finset ℕ) : Finset (ZMod Q) := by
  classical
  exact (D.sigma numerators).image (fun du => gridFraction Q du.1 du.2)

theorem mem_points {Q : ℕ} {D : Finset ℕ} {x : ZMod Q} :
    x ∈ points Q D ↔ ∃ d ∈ D, ∃ u < d, u.Coprime d ∧ gridFraction Q d u = x := by
  classical
  constructor
  · intro hx
    obtain ⟨⟨d,u⟩, hdu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hd,hnum⟩ := Finset.mem_sigma.mp hdu
    obtain ⟨huRange, hcop⟩ := Finset.mem_filter.mp hnum
    exact ⟨d,hd,u,Finset.mem_range.mp huRange,hcop.symm,rfl⟩
  · rintro ⟨d,hd,u,hu,hcop,rfl⟩
    exact Finset.mem_image.mpr ⟨⟨d,u⟩, Finset.mem_sigma.mpr
      ⟨hd, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu,hcop.symm⟩⟩, rfl⟩

theorem card_points {Q : ℕ} [NeZero Q] {D : Finset ℕ} (hD : ∀ d ∈ D, d ∣ Q) :
    (points Q D).card = ∑ d ∈ D, d.totient := by
  classical
  have hinj : Set.InjOn (fun du : Σ _ : ℕ, ℕ => gridFraction Q du.1 du.2) (D.sigma numerators) := by
    rintro ⟨d,u⟩ hdu ⟨e,v⟩ hev heq
    obtain ⟨hd,hu⟩ := Finset.mem_sigma.mp hdu
    obtain ⟨he,hv⟩ := Finset.mem_sigma.mp hev
    obtain ⟨hur, huc⟩ := Finset.mem_filter.mp hu
    obtain ⟨hvr, hvc⟩ := Finset.mem_filter.mp hv
    obtain ⟨rfl,rfl⟩ := gridFraction_reduced_injective (Finset.mem_range.mp hur)
      (Finset.mem_range.mp hvr) (hD _ hd) (hD _ he) huc.symm hvc.symm heq
    rfl
  unfold points
  rw [Finset.card_image_of_injOn hinj, Finset.card_sigma]
  rfl

/-- The grid close-pair count is bounded by the sum of the reduced-fraction close-pair counts. -/
theorem close_grid_pairs_le {Q : ℕ} [NeZero Q] {D : Finset ℕ} (hD : ∀ d ∈ D, d ∣ Q)
    (L : ℕ) {R : ℝ} (hLR : (2 * (L : ℝ)) / Q ≤ R) (hR : R ≤ 1 / 2) :
    (Erdos792Isolation.closePairs (gridStep Q) L (points Q D)).card ≤
      ∑ d ∈ D, ∑ e ∈ D, (DuffinSchaeffer.closePairs d e R).card := by
  classical
  let source := Erdos792Isolation.closePairs (gridStep Q) L (points Q D)
  let fibers (p : ℕ × ℕ) := DuffinSchaeffer.closePairs p.1 p.2 R
  let target := (D ×ˢ D).sigma fibers
  let encode (s : Σ _ : ℕ × ℕ, ℕ × ℕ) :=
    (gridFraction Q s.1.1 s.2.1, gridFraction Q s.1.2 s.2.2)
  have hsub : source ⊆ target.image encode := by
    rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb,hne,k,hk,hstep⟩ := Erdos792Isolation.mem_closePairs.mp hab
    obtain ⟨d,hd,u,hu,huc,haGrid⟩ := mem_points.mp ha
    obtain ⟨e,he,v,hv,hvc,hbGrid⟩ := mem_points.mp hb
    have hQr : (0 : ℝ) < Q := by exact_mod_cast (NeZero.pos Q)
    have hbnd : |(k : ℝ) / Q| ≤ R := by
      rw [abs_div, abs_of_nonneg hQr.le]
      refine (div_le_div_of_nonneg_right ?_ hQr.le).trans hLR
      exact_mod_cast hk
    have hdist : dist (gridAngle a) (gridAngle b) ≤ R :=
      (distance_of_steps hstep (hbnd.trans hR)).trans_le hbnd
    have hdistPos : 0 < dist (gridAngle a) (gridAngle b) :=
      dist_pos.mpr fun h => hne (index_injective h)
    rw [← haGrid, ← hbGrid, gridFraction_angle (NeZero.pos Q) hu (hD d hd),
      gridFraction_angle (NeZero.pos Q) hv (hD e he)] at hdist hdistPos
    have hpair : (u,v) ∈ DuffinSchaeffer.closePairs d e R := by
      rw [DuffinSchaeffer.closePairs, Finset.mem_filter]
      exact ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hu, Finset.mem_range.mpr hv⟩,
        huc,hvc,hdistPos,hdist⟩
    exact Finset.mem_image.mpr ⟨⟨(d,e),(u,v)⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_product.mpr ⟨hd,he⟩, hpair⟩, Prod.ext haGrid hbGrid⟩
  calc
    source.card ≤ (target.image encode).card := Finset.card_le_card hsub
    _ ≤ target.card := Finset.card_image_le
    _ = _ := by
      rw [Finset.card_sigma, Finset.sum_product]


end Erdos792Farey

open scoped Classical

namespace Erdos792Farey

/-- The reduced-fraction spacing estimate implies a uniform lower bound on large grid deviations. -/
theorem deviation_of_fraction_spacing {Q : ℕ} [NeZero Q] {D : Finset ℕ}
    (hD : ∀ d ∈ D, d ∣ Q) (f : ZMod Q → ℝ) {δ : ℝ} (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    (J : ℕ) (hJ : J = ∑ d ∈ D, d.totient) (hJpos : 0 < J)
    (hQlarge : 4 * (J : ℝ) ≤ δ * Q)
    (hmem : ∀ a : ZMod Q, a ∈ points Q D ↔ f a ≠ f (a - gridStep Q 1))
    (hjump : ∀ a ∈ points Q D, 1 ≤ |f a - f (a - gridStep Q 1)|)
    (hspacing : ((∑ d ∈ D, ∑ e ∈ D,
      (DuffinSchaeffer.closePairs d e (δ / (J : ℝ))).card : ℕ) : ℝ) ≤ (J : ℝ) / 2) :
    (δ / 8) * (Q : ℝ) ≤ ((Finset.univ.filter fun a : ZMod Q => (1 / 2 : ℝ) ≤ |f a|).card : ℝ) := by
  classical
  have hQr : (0 : ℝ) < Q := by exact_mod_cast (NeZero.pos Q)
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJpos
  have hJone : (1 : ℝ) ≤ J := by exact_mod_cast (show 1 ≤ J by omega)
  let R : ℝ := δ / (J : ℝ)
  let X : ℝ := R * (Q : ℝ) / 2
  let L : ℕ := ⌊X⌋₊
  have hRhalf : R ≤ 1 / 2 := by
    apply (div_le_iff₀ hJr).mpr
    linarith
  have hXeq : X * (2 * (J : ℝ)) = δ * Q := by
    dsimp [X, R]
    field_simp <;> ring
  have Xtwo : 2 ≤ X := by
    apply (le_of_mul_le_mul_right ?_ (by positivity : 0 < 2 * (J : ℝ)))
    rw [hXeq]
    linarith
  have hLup : (L : ℝ) ≤ X := Nat.floor_le (by linarith)
  have hLlo : X / 2 ≤ (L : ℝ) := by
    have hl := (Nat.sub_one_lt_floor X).le
    linarith
  have hLR : (2 * (L : ℝ)) / Q ≤ R := by
    apply (div_le_iff₀ hQr).mpr
    dsimp [X] at hLup
    linarith
  have hperiod : ∀ k : ℤ, |k| ≤ 2 * (L : ℤ) → gridStep Q k = 0 → k = 0 := by
    have htwoR : 2 * (L : ℝ) < Q := by
      have hh := (div_le_iff₀ hQr).mp (hLR.trans hRhalf)
      linarith
    have htwo : 2 * L < Q := by exact_mod_cast htwoR
    intro k hk hk0
    change (k : ZMod Q) = 0 at hk0
    have hdvdZ := (ZMod.intCast_zmod_eq_zero_iff_dvd k Q).mp hk0
    have hdvd : Q ∣ k.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdvdZ)
    by_contra hn
    have hkn := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hdvd
    rw [← Int.natCast_natAbs] at hk
    have hkN : k.natAbs ≤ 2 * L := by exact_mod_cast hk
    omega
  have hcount := close_grid_pairs_le hD L hLR hRhalf
  have hcard : (points Q D).card = J := (card_points hD).trans hJ.symm
  have hclose : 2 * (Erdos792Isolation.closePairs (gridStep Q) L (points Q D)).card ≤ (points Q D).card := by
    rw [hcard]
    have hcountR : ((Erdos792Isolation.closePairs (gridStep Q) L (points Q D)).card : ℝ) ≤
        ((∑ d ∈ D, ∑ e ∈ D, (DuffinSchaeffer.closePairs d e R).card : ℕ) : ℝ) := by
      exact_mod_cast hcount
    have hh : (2 : ℝ) * ((Erdos792Isolation.closePairs (gridStep Q) L (points Q D)).card : ℝ) ≤ J :=
      by linarith [show _ ≤ (J : ℝ) / 2 from hspacing]
    exact_mod_cast hh
  have hdev := Erdos792Isolation.deviation_of_pair_bound (gridStep Q) f L (points Q D)
    hperiod hmem hjump hclose
  rw [hcard] at hdev
  have hdevR : (J : ℝ) * L ≤ 2 * ((Finset.univ.filter fun a : ZMod Q => (1 / 2 : ℝ) ≤ |f a|).card : ℝ) := by
    exact_mod_cast hdev
  have hl := mul_le_mul_of_nonneg_left hLlo hJr.le
  linarith


end Erdos792Farey
end

section

open scoped BigOperators

namespace Erdos792Martingale

private def potential (K x : ℝ) : ℝ := (max (K - x) 0) ^ 2

private theorem potential_nonneg (K x : ℝ) : 0 ≤ potential K x := sq_nonneg _

private theorem potential_bound {K x : ℝ} (hK : 0 ≤ K) (hx : 0 ≤ x) :
    potential K x ≤ K ^ 2 := by
  unfold potential
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) hK) 2

private theorem potential_eq_sq {K x : ℝ} (hx : x ≤ K) :
    potential K x = (K - x) ^ 2 := by
  simp [potential, max_eq_left (sub_nonneg.mpr hx)]

private noncomputable def gap (K a b c m : ℝ) : ℝ :=
  (potential K a + potential K b + potential K c) / 3 - potential K m

private theorem gap_nonneg {K a b c m : ℝ}
    (hm : m = (a + b + c) / 3) : 0 ≤ gap K a b c m := by
  by_cases h : K ≤ m
  · have hmzero : potential K m = 0 := by
      simp [potential, max_eq_right (sub_nonpos.mpr h)]
    unfold gap
    rw [hmzero, sub_zero]
    exact div_nonneg
      (add_nonneg (add_nonneg (potential_nonneg K a) (potential_nonneg K b))
        (potential_nonneg K c)) (by norm_num)
  · have hmK : m ≤ K := le_of_lt (lt_of_not_ge h)
    let A := max (K - a) 0
    let B := max (K - b) 0
    let C := max (K - c) 0
    let s := (A + B + C) / 3
    have hs : K - m ≤ s := by
      dsimp [s]
      linarith [le_max_left (K - a) (0 : ℝ), le_max_left (K - b) (0 : ℝ),
        le_max_left (K - c) (0 : ℝ)]
    have hs_sq : (K - m) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (sub_nonneg.mpr hmK) hs 2
    have hs_var : s ^ 2 ≤ (A ^ 2 + B ^ 2 + C ^ 2) / 3 := by
      dsimp [s]
      nlinarith only [sq_nonneg (A - B), sq_nonneg (A - C), sq_nonneg (B - C)]
    unfold gap
    rw [potential_eq_sq hmK]
    exact sub_nonneg.mpr (hs_sq.trans hs_var)

private theorem gap_of_deviation {K a b c m : ℝ}
    (hm : m = (a + b + c) / 3) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hmK : m ≤ K / 3) (hdev : (1 / 2 : ℝ) ≤ |a - m|) :
    1 / 12 ≤ gap K a b c m := by
  have haK : a ≤ K := by linarith
  have hbK : b ≤ K := by linarith
  have hcK : c ≤ K := by linarith
  have hmK' : m ≤ K := by linarith
  unfold gap
  rw [potential_eq_sq haK, potential_eq_sq hbK, potential_eq_sq hcK, potential_eq_sq hmK']
  have hvar : ((K - a) ^ 2 + (K - b) ^ 2 + (K - c) ^ 2) / 3 - (K - m) ^ 2 =
      ((a - m) ^ 2 + (b - m) ^ 2 + (c - m) ^ 2) / 3 := by
    linear_combination 2 * (K - m) * hm
  rw [hvar]
  have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hdev 2
  rw [sq_abs] at hsq
  nlinarith only [hsq, sq_nonneg (b - m), sq_nonneg (c - m)]

section Finite

variable {Ω : Type*} [Fintype Ω]

private theorem energy_drop (f g : Ω → ℝ) (σ : Ω ≃ Ω) {ρ T : ℝ}
    (hρ : 0 < ρ) (hT : 0 < T)
    (hf : ∀ x, 0 ≤ f x)
    (hg : ∀ x, g x = (f x + f (σ x) + f (σ (σ x))) / 3)
    (hmean : ∑ x, g x = T * (Fintype.card Ω : ℝ))
    (hdev : ρ * (Fintype.card Ω : ℝ) ≤
      ((Finset.univ.filter (fun x => (1 / 2 : ℝ) ≤ |f x - g x|)).card : ℝ)) :
    let K := 6 * T / ρ
    (ρ / 24) * (Fintype.card Ω : ℝ) ≤ (∑ x, potential K (f x)) - ∑ x, potential K (g x) := by
  classical
  let K := 6 * T / ρ
  let B : Finset Ω := Finset.univ.filter (fun x => K / 3 < g x)
  let D : Finset Ω := Finset.univ.filter (fun x => (1 / 2 : ℝ) ≤ |f x - g x|)
  let E := D \ B
  have hgn (x : Ω) : 0 ≤ g x := by
    rw [hg]
    exact div_nonneg (add_nonneg (add_nonneg (hf x) (hf (σ x))) (hf (σ (σ x)))) (by norm_num)
  have hK : 0 < K := by dsimp [K]; positivity
  have hB_sum : (B.card : ℝ) * (K / 3) ≤ ∑ x ∈ B, g x := by
    calc
      (B.card : ℝ) * (K / 3) = ∑ _x ∈ B, K / 3 := by simp
      _ ≤ ∑ x ∈ B, g x := by
        apply Finset.sum_le_sum
        intro x hx
        exact (Finset.mem_filter.mp hx).2.le
  have hB_total : (B.card : ℝ) * (K / 3) ≤ T * (Fintype.card Ω : ℝ) := by
    rw [← hmean]
    exact hB_sum.trans <| Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
      (fun x _ _ => hgn x)
  have hB : (B.card : ℝ) ≤ (ρ / 2) * (Fintype.card Ω : ℝ) := by
    calc
      (B.card : ℝ) ≤ (T * (Fintype.card Ω : ℝ)) / (K / 3) :=
        (le_div_iff₀ (div_pos hK (by norm_num))).mpr hB_total
      _ = (ρ / 2) * (Fintype.card Ω : ℝ) := by
        dsimp [K]
        field_simp
        ring
  have hDEB : D ⊆ E ∪ B := by
    intro x hx
    by_cases h : x ∈ B
    · exact Finset.mem_union.mpr (Or.inr h)
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hx, h⟩))
  have hcard : (D.card : ℝ) ≤ (E.card : ℝ) + (B.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hDEB).trans (Finset.card_union_le E B)
  have hE : (ρ / 2) * (Fintype.card Ω : ℝ) ≤ (E.card : ℝ) := by
    change ρ * (Fintype.card Ω : ℝ) ≤ (D.card : ℝ) at hdev
    linarith only [hB, hcard, hdev]
  let Δ := fun x => gap K (f x) (f (σ x)) (f (σ (σ x))) (g x)
  have hΔ (x : Ω) : 0 ≤ Δ x := gap_nonneg (hg x)
  have hΔE (x : Ω) (hx : x ∈ E) : 1 / 12 ≤ Δ x := by
    obtain ⟨hxD, hxB⟩ := Finset.mem_sdiff.mp hx
    have hm : g x ≤ K / 3 := by
      have hh : ¬ K / 3 < g x := fun h =>
        hxB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact le_of_not_gt hh
    exact gap_of_deviation (hg x) (hf x) (hf (σ x)) (hf (σ (σ x))) hm
      (Finset.mem_filter.mp hxD).2
  have hsum : ∑ x, Δ x = (∑ x, potential K (f x)) - ∑ x, potential K (g x) := by
    have hσ : (∑ x, potential K (f (σ x))) = ∑ x, potential K (f x) :=
      Equiv.sum_comp σ (fun x => potential K (f x))
    have hσσ : (∑ x, potential K (f (σ (σ x)))) = ∑ x, potential K (f x) :=
      (Equiv.sum_comp σ (fun x => potential K (f (σ x)))).trans hσ
    simp only [Δ, gap, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib, hσ, hσσ]
    ring
  change _ ≤ (∑ x, potential K (f x)) - ∑ x, potential K (g x)
  rw [← hsum]
  calc
    (ρ / 24) * (Fintype.card Ω : ℝ) = ((ρ / 2) * (Fintype.card Ω : ℝ)) * (1 / 12) := by ring
    _ ≤ (E.card : ℝ) * (1 / 12) := mul_le_mul_of_nonneg_right hE (by norm_num)
    _ = ∑ _x ∈ E, (1 / 12 : ℝ) := by simp
    _ ≤ ∑ x ∈ E, Δ x := Finset.sum_le_sum hΔE
    _ ≤ ∑ x, Δ x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E) (fun x _ _ => hΔ x)

/-- The energy charge is paid only for steps where the average changes. -/
theorem selective_estimates [Nonempty Ω]
    (M : ℕ → Ω → ℝ) (σ : ℕ → Ω ≃ Ω) (base : Ω) (L : ℕ)
    (active : ℕ → Prop) [DecidablePred active] {ρ T N : ℝ}
    (hρ : 0 < ρ) (hT : 0 < T)
    (hstart : M 0 base = T + N / 3) (hend : M L base = T)
    (hnonneg : ∀ j ≤ L, ∀ x, 0 ≤ M j x)
    (havg : ∀ j < L, active j → ∀ x,
      M (j + 1) x = (M j x + M j (σ j x) + M j (σ j (σ j x))) / 3)
    (hstable : ∀ j < L, ¬active j → M (j + 1) = M j)
    (hmean : ∀ j < L, active j → ∑ x, M (j + 1) x = T * (Fintype.card Ω : ℝ))
    (hdev : ∀ j < L, active j → ρ * (Fintype.card Ω : ℝ) ≤
      ((Finset.univ.filter (fun x => (1 / 2 : ℝ) ≤ |M j x - M (j + 1) x|)).card : ℝ)) :
    (((Finset.range L).filter active).card : ℝ) ≤ 864 * T ^ 2 / ρ ^ 3 ∧
      N ≤ (3 : ℝ) ^ ((Finset.range L).filter active).card * (3 * T) := by
  let K := 6 * T / ρ
  let energy (j : ℕ) := ∑ x, potential K (M j x)
  let rate := (ρ / 24) * (Fintype.card Ω : ℝ)
  let steps (j : ℕ) := ((Finset.range j).filter active).card
  have hstep_active (j : ℕ) (ha : active j) : steps (j + 1) = steps j + 1 := by
    simp [steps, Finset.range_add_one, Finset.filter_insert, ha]
  have hstep_inactive (j : ℕ) (ha : ¬ active j) : steps (j + 1) = steps j := by
    simp [steps, Finset.range_add_one, Finset.filter_insert, ha]
  have henergy (j : ℕ) (hj : j < L) (ha : active j) : rate ≤ energy j - energy (j + 1) :=
    energy_drop (M j) (M (j + 1)) (σ j) hρ hT (hnonneg j hj.le) (havg j hj ha)
      (hmean j hj ha) (hdev j hj ha)
  have hacc (j : ℕ) (hj : j ≤ L) : (steps j : ℝ) * rate ≤ energy 0 - energy j := by
    induction j with
    | zero => simp [steps]
    | succ j ih =>
      have hj' : j < L := by omega
      by_cases ha : active j
      · rw [hstep_active j ha, Nat.cast_succ, add_mul, one_mul]
        linarith only [ih hj'.le, henergy j hj' ha]
      · rw [hstep_inactive j ha, show energy (j + 1) = energy j by
          simp only [energy, hstable j hj' ha]]
        exact ih hj'.le
  have he_bound : energy 0 ≤ K ^ 2 * (Fintype.card Ω : ℝ) := by
    calc
      energy 0 ≤ ∑ _x : Ω, K ^ 2 := by
        exact Finset.sum_le_sum (fun x _ => potential_bound (by dsimp [K]; positivity)
          (hnonneg 0 (Nat.zero_le L) x))
      _ = K ^ 2 * (Fintype.card Ω : ℝ) := by simp [mul_comm]
  have he_nonneg : 0 ≤ energy L := Finset.sum_nonneg (fun x _ => potential_nonneg _ _)
  have hcard : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsize : (steps L : ℝ) * (ρ / 24) ≤ K ^ 2 := by
    apply le_of_mul_le_mul_right _ hcard
    calc
      (steps L : ℝ) * (ρ / 24) * (Fintype.card Ω : ℝ) = (steps L : ℝ) * rate := by dsimp [rate]; ring
      _ ≤ energy 0 - energy L := hacc L le_rfl
      _ ≤ K ^ 2 * (Fintype.card Ω : ℝ) := (sub_le_self _ he_nonneg).trans he_bound
  have hchain (j : ℕ) (hj : j ≤ L) : M 0 base ≤ (3 : ℝ) ^ steps j * M j base := by
    induction j with
    | zero => simp [steps]
    | succ j ih =>
      have hj' : j < L := by omega
      by_cases ha : active j
      · have hnext : M j base ≤ 3 * M (j + 1) base := by
          rw [havg j hj' ha]
          linarith only [hnonneg j hj'.le (σ j base), hnonneg j hj'.le (σ j (σ j base))]
        calc
          M 0 base ≤ (3 : ℝ) ^ steps j * M j base := ih hj'.le
          _ ≤ (3 : ℝ) ^ steps j * (3 * M (j + 1) base) := mul_le_mul_of_nonneg_left hnext (by positivity)
          _ = (3 : ℝ) ^ steps (j + 1) * M (j + 1) base := by rw [hstep_active j ha, pow_succ]; ring
      · rw [hstep_inactive j ha, hstable j hj' ha]
        exact ih hj'.le
  constructor
  · have hb := (le_div_iff₀ (show 0 < ρ / 24 by positivity)).mpr hsize
    convert hb using 1
    dsimp [K]
    field_simp [hρ.ne']
    ring
  · have hh := hchain L le_rfl
    rw [hstart, hend] at hh
    nlinarith only [hh, hT.le]

/-- A compressed chain lists only active averaging steps. Each such step has a fixed
positive proportion of samples on which the average changes by at least a half. -/
theorem compressed_estimates [Nonempty Ω]
    (M : ℕ → Ω → ℝ) (σ : ℕ → Ω ≃ Ω) (base : Ω) (L : ℕ) {ρ T N : ℝ}
    (hρ : 0 < ρ) (hT : 0 < T)
    (hstart : M 0 base = T + N / 3) (hend : M L base = T)
    (hnonneg : ∀ j ≤ L, ∀ x, 0 ≤ M j x)
    (havg : ∀ j < L, ∀ x, M (j + 1) x = (M j x + M j (σ j x) + M j (σ j (σ j x))) / 3)
    (hmean : ∀ j < L, ∑ x, M (j + 1) x = T * (Fintype.card Ω : ℝ))
    (hdev : ∀ j < L, ρ * (Fintype.card Ω : ℝ) ≤
      ((Finset.univ.filter (fun x => (1 / 2 : ℝ) ≤ |M j x - M (j + 1) x|)).card : ℝ)) :
    (L : ℝ) ≤ 864 * T ^ 2 / ρ ^ 3 ∧ N ≤ (3 : ℝ) ^ L * (3 * T) := by
  simpa using selective_estimates M σ base L (fun _ => True) hρ hT hstart hend hnonneg
    (fun j hj _ => havg j hj) (fun _ _ h => (h trivial).elim) (fun j hj _ => hmean j hj)
    (fun j hj _ => hdev j hj)

end Finite

theorem log_le_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ Real.sqrt x := by
  let y := Real.sqrt (Real.sqrt x)
  have hy : 0 < y := Real.sqrt_pos_of_pos (Real.sqrt_pos_of_pos hx)
  have hy2 : y ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg x)
  have hy4 : y ^ 4 = x := by
    calc
      y ^ 4 = (y ^ 2) ^ 2 := by ring
      _ = x := by rw [hy2, Real.sq_sqrt hx.le]
  have hh := Real.log_le_sub_one_of_pos hy
  have hlog : Real.log x = 4 * Real.log y := by
    simpa using (congrArg Real.log hy4).symm.trans (Real.log_pow y 4)
  rw [hlog, ← hy2]
  nlinarith only [hh, sq_nonneg (y - 2)]

/-- The arithmetic consequence of the two martingale estimates. -/
theorem loglog_bound {ρ T N : ℝ} {L : ℕ} (hρ : 0 < ρ) (hT : 0 < T) (hN : 1 < N)
    (hL : (L : ℝ) ≤ 864 * T ^ 2 / ρ ^ 3)
    (hsize : N ≤ (3 : ℝ) ^ L * (3 * T)) :
    Real.log (Real.log N) ≤ Real.sqrt (864 * Real.log 3 / ρ ^ 3 + 9) * T := by
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog := Real.strictMonoOn_log.monotoneOn
    (show N ∈ Set.Ioi (0 : ℝ) from by simpa using zero_lt_one.trans hN)
    (show (3 : ℝ) ^ L * (3 * T) ∈ Set.Ioi (0 : ℝ) from by simpa using
      (show 0 < (3 : ℝ) ^ L * (3 * T) by positivity)) hsize
  rw [Real.log_mul (by positivity : 0 < (3 : ℝ) ^ L).ne'
    (by positivity : 0 < 3 * T).ne', Real.log_pow] at hlog
  have hlogterm : Real.log (3 * T) ≤ 9 * T ^ 2 := by
    nlinarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < 3 * T),
      sq_nonneg (3 * T - 1 / 2)]
  have hmult := mul_le_mul_of_nonneg_right hL h3.le
  let C := 864 * Real.log 3 / ρ ^ 3 + 9
  have hC : 0 < C := by dsimp [C]; positivity
  have hlogN : Real.log N ≤ C * T ^ 2 := by
    calc
      Real.log N ≤ (L : ℝ) * Real.log 3 + Real.log (3 * T) := hlog
      _ ≤ (864 * T ^ 2 / ρ ^ 3) * Real.log 3 + 9 * T ^ 2 := add_le_add hmult hlogterm
      _ = C * T ^ 2 := by dsimp [C]; ring
  calc
    Real.log (Real.log N) ≤ Real.sqrt (Real.log N) := log_le_sqrt (Real.log_pos hN)
    _ ≤ Real.sqrt (C * T ^ 2) := Real.sqrt_le_sqrt hlogN
    _ = Real.sqrt C * T := by rw [Real.sqrt_mul hC.le, Real.sqrt_sq hT.le]

end Erdos792Martingale
end

section

open scoped BigOperators

namespace Erdos792Midpoint

/-- The centered indicator of the middle third of the circle. -/
noncomputable def middle (x : ℝ) : ℝ :=
  if ⌊3 * x⌋ % 3 = 1 then 2 / 3 else -1 / 3

theorem residue_iff_middle (x : ℝ) :
    ⌊3 * x⌋ % 3 = 1 ↔ (1 / 3 : ℝ) ≤ Int.fract x ∧ Int.fract x < 2 / 3 := by
  have hx : 3 * x = 3 * Int.fract x + ((3 * ⌊x⌋ : ℤ) : ℝ) := by
    push_cast
    linarith only [Int.floor_add_fract x]
  rw [hx, Int.floor_add_intCast]
  have h0 : 0 ≤ ⌊3 * Int.fract x⌋ := Int.floor_nonneg.mpr (by positivity)
  have h3 : ⌊3 * Int.fract x⌋ < 3 := by
    apply Int.floor_lt.mpr
    push_cast
    linarith only [Int.fract_lt_one x]
  have hm : (⌊3 * Int.fract x⌋ + 3 * ⌊x⌋) % 3 = ⌊3 * Int.fract x⌋ := by omega
  rw [hm, Int.floor_eq_iff]
  push_cast
  constructor <;> intro h <;> constructor <;> linarith only [h.1, h.2]

theorem middle_add_int (x : ℝ) (k : ℤ) : middle (x + (k : ℝ)) = middle x := by
  unfold middle
  rw [show 3 * (x + ↑k) = 3 * x + ((3 * k : ℤ) : ℝ) by push_cast; ring,
    Int.floor_add_intCast]
  have h : (⌊3 * x⌋ + 3 * k) % 3 = ⌊3 * x⌋ % 3 := by omega
  rw [h]

theorem middle_three_translates (x : ℝ) (k : ℤ) (hk : k % 3 ≠ 0) :
    middle x + middle (x + (k : ℝ) / 3) + middle (x + 2 * (k : ℝ) / 3) = 0 := by
  have h1 : 3 * (x + (k : ℝ) / 3) = 3 * x + (k : ℝ) := by ring
  have h2 : 3 * (x + 2 * (k : ℝ) / 3) = 3 * x + ((2 * k : ℤ) : ℝ) := by push_cast; ring
  simp only [middle, h1, h2, Int.floor_add_intCast]
  rw [Int.add_emod ⌊3 * x⌋ k 3, Int.add_emod ⌊3 * x⌋ (2 * k) 3, Int.mul_emod 2 k 3]
  have h0x : 0 ≤ ⌊3 * x⌋ % 3 := Int.emod_nonneg _ (by decide)
  have h3x : ⌊3 * x⌋ % 3 < 3 := Int.emod_lt_of_pos _ (by decide)
  have h0k : 0 ≤ k % 3 := Int.emod_nonneg _ (by decide)
  have h3k : k % 3 < 3 := Int.emod_lt_of_pos _ (by decide)
  generalize ⌊3 * x⌋ % 3 = a at *
  generalize k % 3 = b at *
  interval_cases a <;> interval_cases b <;> norm_num at *

theorem middle_sumFree {x y : ℝ}
    (hx : ⌊3 * x⌋ % 3 = 1) (hy : ⌊3 * y⌋ % 3 = 1) : ⌊3 * (x + y)⌋ % 3 ≠ 1 := by
  intro hxy
  rw [residue_iff_middle] at hx hy hxy
  rcases Int.fract_add_eq_or x y with h | h <;> rw [h] at hxy
  · linarith only [hx.1, hy.1, hxy.2]
  · linarith only [hx.2, hy.2, hxy.1]

/-- The midpoints of the `q` equal cells of the circle. -/
noncomputable def midpoint {q : ℕ} (u : ZMod q) : ℝ := (u.val + (1 / 2 : ℝ)) / q

theorem midpoint_add {q : ℕ} [NeZero q] (u : ZMod q) (d : ℤ) :
    midpoint (u + (d : ZMod q)) = midpoint u + (d : ℝ) / q - (((u.val : ℤ) + d) / q : ℤ) := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hcast : ((↑(u.val : ℤ) + ↑d : ZMod q)) = u + (d : ZMod q) := by
    simp
  have hv := ZMod.val_intCast (n := q) ((u.val : ℤ) + d)
  rw [Int.cast_add, hcast] at hv
  have hd : ((u + (d : ZMod q)).val : ℤ) + (q : ℤ) * (((u.val : ℤ) + d) / q) = (u.val : ℤ) + d := by
    rw [hv]
    exact Int.emod_add_mul_ediv _ _
  have hd' : ((u + (d : ZMod q)).val : ℝ) + (q : ℝ) * (↑(((u.val : ℤ) + d) / q : ℤ) : ℝ) =
      (u.val : ℝ) + (d : ℝ) := by exact_mod_cast hd
  unfold midpoint
  field_simp [hq]
  linarith only [hd']

theorem middle_mul_midpoint_add {q : ℕ} [NeZero q] (u : ZMod q) (a d : ℤ) :
    middle ((a : ℝ) * midpoint (u + (d : ZMod q))) =
      middle ((a : ℝ) * midpoint u + (a : ℝ) * d / q) := by
  rw [midpoint_add, show (a : ℝ) * (midpoint u + (d : ℝ) / q - (((u.val : ℤ) + d) / q : ℤ)) =
      (a : ℝ) * midpoint u + (a : ℝ) * d / q + ((-(a * (((u.val : ℤ) + d) / q)) : ℤ) : ℝ) by
        push_cast; ring, middle_add_int]

theorem middle_grid_average {q : ℕ} [NeZero q] (u : ZMod q) (a d b : ℤ)
    (h : (a : ℝ) * d / q = (b : ℝ) / 3) :
    middle ((a : ℝ) * midpoint u) + middle ((a : ℝ) * midpoint (u + (d : ZMod q))) +
      middle ((a : ℝ) * midpoint (u + (d : ZMod q) + (d : ZMod q))) =
      if b % 3 = 0 then 3 * middle ((a : ℝ) * midpoint u) else 0 := by
  have ha : u + (d : ZMod q) + (d : ZMod q) = u + ((2 * d : ℤ) : ZMod q) := by
    push_cast
    ring
  rw [ha, middle_mul_midpoint_add, middle_mul_midpoint_add, h,
    show (a : ℝ) * (↑(2 * d : ℤ) : ℝ) / q = 2 * ((a : ℝ) * d / q) by push_cast; ring,
    h, show 2 * ((b : ℝ) / 3) = 2 * (b : ℝ) / 3 by ring]
  split_ifs with hb
  · have hb' : (b : ℝ) / 3 = (↑(b / 3 : ℤ) : ℝ) := by
      have he : b = 3 * (b / 3) := by omega
      have he' : (b : ℝ) = 3 * (↑(b / 3 : ℤ) : ℝ) := by exact_mod_cast he
      linarith only [he']
    rw [show (2 : ℝ) * b / 3 = 2 * ((b : ℝ) / 3) by ring, hb', middle_add_int,
      show (2 : ℝ) * (↑(b / 3 : ℤ) : ℝ) = (↑(2 * (b / 3) : ℤ) : ℝ) by push_cast; ring,
      middle_add_int]
    ring
  · exact middle_three_translates _ b hb

theorem middle_grid_mean_zero {q : ℕ} [NeZero q] (a d b : ℤ)
    (h : (a : ℝ) * d / q = (b : ℝ) / 3) (hb : b % 3 ≠ 0) :
    ∑ u : ZMod q, middle ((a : ℝ) * midpoint u) = 0 := by
  let F (u : ZMod q) := middle ((a : ℝ) * midpoint u)
  let σ : ZMod q ≃ ZMod q := Equiv.addRight (d : ZMod q)
  have hsum : ∑ u : ZMod q, (F u + F (σ u) + F (σ (σ u))) = 0 := by
    apply Finset.sum_eq_zero
    intro u _
    have he := middle_grid_average u a d b h
    rw [ite_eq_right hb] at he
    exact he
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Equiv.sum_comp σ F,
    show (∑ u : ZMod q, F (σ (σ u))) = ∑ u : ZMod q, F u by
      exact Equiv.sum_comp (σ.trans σ) F] at hsum
  change (∑ u : ZMod q, F u) = 0
  linarith only [hsum]

theorem middle_at_first_midpoint {q : ℕ} [NeZero q] (a : ℤ)
    (ha : |(a : ℝ)| < 2 * (q : ℝ) / 3) : middle ((a : ℝ) * midpoint (0 : ZMod q)) = -1 / 3 := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hv : (3 : ℝ) * ((a : ℝ) * midpoint (0 : ZMod q)) = (3 * (a : ℝ) / 2) / q := by
    simp [midpoint]
    ring
  have hlow : (-1 : ℝ) < (3 * (a : ℝ) / 2) / q := by
    apply (lt_div_iff₀ hq).mpr
    linarith only [(abs_lt.mp ha).1]
  have hhigh : (3 * (a : ℝ) / 2) / q < 1 := by
    apply (div_lt_iff₀ hq).mpr
    linarith only [(abs_lt.mp ha).2]
  have h1 : -1 ≤ ⌊(3 * (a : ℝ) / 2) / q⌋ := Int.le_floor.mpr (by push_cast; exact hlow.le)
  have h2 : ⌊(3 * (a : ℝ) / 2) / q⌋ < 1 := Int.floor_lt.mpr (by push_cast; exact hhigh)
  unfold middle
  rw [hv, ite_eq_right (by omega)]


/-- The open sampling cell whose midpoint is `midpoint u`. -/
noncomputable def cell {q : ℕ} (u : ZMod q) : Set ℝ :=
  Set.Ioo ((u.val : ℝ) / q) (((u.val : ℝ) + 1) / q)

theorem midpoint_mem_cell {q : ℕ} [NeZero q] (u : ZMod q) : midpoint u ∈ cell u := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  exact ⟨div_lt_div_of_pos_right (by linarith) hq, div_lt_div_of_pos_right (by linarith) hq⟩

private theorem scaled_cell_bounds {q n k m : ℕ} (hq : q = n * k) (hk : k ≠ 0)
    {x : ℝ} (hl : (m : ℝ) / q < x) (hu : x < ((m : ℝ) + 1) / q)
    (hqpos : 0 < (q : ℝ)) :
    ↑(m / k : ℕ) < (n : ℝ) * x ∧ (n : ℝ) * x < ↑(m / k : ℕ) + 1 := by
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hl' := (div_lt_iff₀ hqpos).mp hl
  have hu' := (lt_div_iff₀ hqpos).mp hu
  have hq' : (q : ℝ) = (n : ℝ) * (k : ℝ) := by exact_mod_cast hq
  rw [hq'] at hl' hu'
  have hadd := Nat.mod_add_div m k
  have hmod := Nat.mod_lt m (Nat.pos_of_ne_zero hk)
  have hlower : k * (m / k) ≤ m := by omega
  have hupper : m + 1 ≤ ((m / k) + 1) * k := by
    rw [Nat.add_mul, one_mul, Nat.mul_comm (m / k) k]
    omega
  constructor
  · calc
      (↑(m / k : ℕ) : ℝ) ≤ (m : ℝ) / k := (le_div_iff₀ hkpos).mpr (by
        exact_mod_cast Nat.mul_comm k (m / k) ▸ hlower)
      _ < (n : ℝ) * x := (div_lt_iff₀ hkpos).mpr (by linarith only [hl'])
  · calc
      (n : ℝ) * x < ((m : ℝ) + 1) / k := (lt_div_iff₀ hkpos).mpr (by linarith only [hu'])
      _ ≤ ↑(m / k : ℕ) + 1 := (div_le_iff₀ hkpos).mpr (by exact_mod_cast hupper)

theorem middle_eq_on_cell {q : ℕ} [NeZero q] (u : ZMod q) (a : ℤ)
    (hdiv : 3 * a.natAbs ∣ q) {x y : ℝ} (hx : x ∈ cell u) (hy : y ∈ cell u) :
    middle ((a : ℝ) * x) = middle ((a : ℝ) * y) := by
  obtain ⟨k, hk⟩ := hdiv
  have hkne : k ≠ 0 := by
    intro h
    subst k
    exact NeZero.ne q (by simpa using hk)
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have bounds {z : ℝ} (hz : z ∈ cell u) :
      ↑(u.val / k : ℕ) < ((3 * a.natAbs : ℕ) : ℝ) * z ∧
      ((3 * a.natAbs : ℕ) : ℝ) * z < ↑(u.val / k : ℕ) + 1 :=
    scaled_cell_bounds hk hkne hz.1 hz.2 hqpos
  unfold middle
  by_cases ha : 0 ≤ a
  · have hs : ((3 * a.natAbs : ℕ) : ℝ) = 3 * (a : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs,
        abs_of_nonneg (by exact_mod_cast ha : (0 : ℝ) ≤ a)]
      norm_num
    have floor_eq {z : ℝ} (hz : z ∈ cell u) : ⌊3 * ((a : ℝ) * z)⌋ = (u.val / k : ℕ) := by
      apply Int.floor_eq_iff.mpr
      simp only [Int.cast_natCast]
      have hb := bounds hz
      rw [hs] at hb
      constructor <;> linarith only [hb.1, hb.2]
    rw [floor_eq hx, floor_eq hy]
  · have hs : ((3 * a.natAbs : ℕ) : ℝ) = -(3 * (a : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs,
        abs_of_neg (by exact_mod_cast lt_of_not_ge ha : (a : ℝ) < 0)]
      push_cast
      ring
    have floor_eq {z : ℝ} (hz : z ∈ cell u) : ⌊3 * ((a : ℝ) * z)⌋ = -(↑(u.val / k : ℕ) : ℤ) - 1 := by
      apply Int.floor_eq_iff.mpr
      simp only [Int.cast_natCast, Int.cast_sub, Int.cast_neg, Int.cast_one]
      have hb := bounds hz
      rw [hs] at hb
      constructor <;> linarith only [hb.1, hb.2]
    rw [floor_eq hx, floor_eq hy]


private theorem cell_subset_Ico {q : ℕ} [NeZero q] (u : ZMod q) :
    cell u ⊆ Set.Ico (0 : ℝ) 1 := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have huv : (u.val : ℝ) + 1 ≤ (q : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (ZMod.val_lt u)
  intro x hx
  exact ⟨le_of_lt (lt_of_le_of_lt (by positivity) hx.1),
    hx.2.trans_le ((div_le_iff₀ hq).mpr (by simpa using huv))⟩

private theorem cell_disjoint {q : ℕ} [NeZero q] {u v : ZMod q} (h : u ≠ v) :
    Disjoint (cell u) (cell v) := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hv : u.val ≠ v.val := fun hv => h (ZMod.val_injective q hv)
  have separated {s t : ZMod q} (hst : s.val < t.val) : Disjoint (cell s) (cell t) := by
    apply Set.disjoint_left.mpr
    intro x hxs hxt
    have hb : (s.val : ℝ) + 1 ≤ (t.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hst
    exact (hxs.2.trans_le (div_le_div_of_nonneg_right hb hq.le)).not_gt hxt.1
  rcases lt_or_gt_of_ne hv with hlt | hgt
  · exact separated hlt
  · exact (separated hgt).symm

private theorem exists_cell_of_not_boundary {q : ℕ} [NeZero q] {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (hbd : x ∉ Set.range (fun u : ZMod q => (u.val : ℝ) / q)) :
    ∃ u : ZMod q, x ∈ cell u := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h0 : 0 ≤ ⌊x * q⌋ := Int.floor_nonneg.mpr (mul_nonneg hx.1 hq.le)
  have ht : ⌊x * q⌋ < (q : ℤ) := Int.floor_lt.mpr (by
    simp only [Int.cast_natCast]
    simpa using mul_lt_mul_of_pos_right hx.2 hq)
  let m := ⌊x * q⌋.toNat
  have hm : m < q := by omega
  let u := (m : ZMod q)
  have hv : (u.val : ℝ) = (⌊x * q⌋ : ℝ) := by
    rw [show u.val = m from ZMod.val_natCast_of_lt hm, ← Int.cast_natCast,
      Int.toNat_of_nonneg h0]
  refine ⟨u, ?_, ?_⟩
  · have hl : (u.val : ℝ) / q ≤ x := (div_le_iff₀ hq).mpr (by rw [hv]; exact Int.floor_le _)
    exact hl.lt_of_ne (fun he => hbd ⟨u, he⟩)
  · apply (lt_div_iff₀ hq).mpr
    rw [hv]
    exact Int.lt_floor_add_one (x * q)

open MeasureTheory

/-- On the unit interval a predicate constant on the open sampling cells has measure equal to
its midpoint frequency. The finitely many cell endpoints have measure zero. -/
theorem volume_eq_midpoint_frequency {q : ℕ} [NeZero q] (P : ℝ → Prop) [DecidablePred P]
    (hP : ∀ (u : ZMod q) (x : ℝ), x ∈ cell u → (P x ↔ P (midpoint u))) :
    volume.real {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ P x} =
      ((Finset.univ.filter (fun u : ZMod q => P (midpoint u))).card : ℝ) / q := by
  let S := Finset.univ.filter (fun u : ZMod q => P (midpoint u))
  let bd := Set.range (fun u : ZMod q => (u.val : ℝ) / q)
  have hb : volume bd = 0 := (Set.finite_range _).countable.measure_zero _
  have hb_ae : ∀ᵐ x ∂volume, x ∉ bd := by
    rw [ae_iff]
    simpa using hb
  have hEq : {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ P x} =ᵐ[volume] ⋃ u ∈ S, cell u := by
    filter_upwards [hb_ae] with x hx
    change (x ∈ Set.Ico (0 : ℝ) 1 ∧ P x) ↔ x ∈ ⋃ u ∈ S, cell u
    constructor
    · intro h
      obtain ⟨u, hu⟩ := exists_cell_of_not_boundary h.1 hx
      exact Set.mem_iUnion₂.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hP u x hu).mp h.2⟩, hu⟩
    · intro h
      obtain ⟨u, hu, hxu⟩ := Set.mem_iUnion₂.mp h
      exact ⟨cell_subset_Ico u hxu, (hP u x hxu).mpr (Finset.mem_filter.mp hu).2⟩
  have hvol (u : ZMod q) : volume (cell u) = ENNReal.ofReal (1 / (q : ℝ)) := by
    rw [cell, Real.volume_Ioo]
    congr 1
    ring
  rw [measureReal_congr hEq, measureReal_biUnion_finset (fun _ _ _ _ h => cell_disjoint h)
    (fun _ _ => measurableSet_Ioo) (fun u _ => hvol u ▸ ENNReal.ofReal_ne_top)]
  simp only [measureReal_def, hvol, ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / (q : ℝ)),
    Finset.sum_const, nsmul_eq_mul]
  change (S.card : ℝ) * (1 / q) = (S.card : ℝ) / q
  ring


/-- The probability of a jump of size at least one half is exactly a finite midpoint count. -/
theorem volume_jump_eq_midpoint_frequency {q : ℕ} [NeZero q] (A : Finset ℤ)
    (hdiv : ∀ a ∈ A, 3 * a.natAbs ∣ q) :
    volume.real {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧
      (1 / 2 : ℝ) ≤ |∑ a ∈ A, middle ((a : ℝ) * x)|} =
      ((Finset.univ.filter (fun u : ZMod q =>
        (1 / 2 : ℝ) ≤ |∑ a ∈ A, middle ((a : ℝ) * midpoint u)|)).card : ℝ) / q := by
  apply volume_eq_midpoint_frequency
  intro u x hx
  rw [show (∑ a ∈ A, middle ((a : ℝ) * x)) =
      ∑ a ∈ A, middle ((a : ℝ) * midpoint u) from
        Finset.sum_congr rfl fun a ha => middle_eq_on_cell u a (hdiv a ha) hx (midpoint_mem_cell u)]

/-- A common sampling modulus for signed frequencies and the required powers of three. -/
theorem exists_sampling_modulus (A : Finset ℤ) (hA : 0 ∉ A) (L : ℕ) :
    ∃ q : ℕ, 0 < q ∧ (3 ^ L ∣ q) ∧ (∀ a ∈ A, 3 * a.natAbs ∣ q) := by
  let Q := ∏ a ∈ A, 3 * a.natAbs
  have hQ : 0 < Q := Finset.prod_pos fun a ha => Nat.mul_pos (by decide)
    (Int.natAbs_pos.mpr fun h => hA (h ▸ ha))
  refine ⟨Q * 3 ^ L, Nat.mul_pos hQ (by positivity), dvd_mul_left _ _, ?_⟩
  intro a ha
  exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ ha) _

theorem middle_first_of_dvd {q : ℕ} [NeZero q] {a : ℤ} (ha : a ≠ 0)
    (hdiv : 3 * a.natAbs ∣ q) : middle ((a : ℝ) * midpoint (0 : ZMod q)) = -1 / 3 := by
  apply middle_at_first_midpoint
  have hd : 3 * a.natAbs ≤ q := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hdiv
  have hd' : 3 * |(a : ℝ)| ≤ q := by
    simpa [Nat.cast_natAbs, Int.cast_abs] using (show (((3 * a.natAbs) : ℕ) : ℝ) ≤ q by exact_mod_cast hd)
  have hap : 0 < |(a : ℝ)| := abs_pos.mpr (by exact_mod_cast ha)
  linarith only [hd', hap]

theorem middle_neg_of_not_jump (x : ℝ) (hx : (⌊3 * x⌋ : ℝ) < 3 * x) : middle (-x) = middle x := by
  have hf : ⌊3 * (-x)⌋ = -⌊3 * x⌋ - 1 := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith only [hx, Int.lt_floor_add_one (3 * x)]
  unfold middle
  rw [hf]
  have hm : (-⌊3 * x⌋ - 1) % 3 = 1 ↔ ⌊3 * x⌋ % 3 = 1 := by omega
  simp only [hm]

theorem middle_mul_natAbs_ae (a : ℤ) :
    ∀ᵐ x ∂volume, middle ((a : ℝ) * x) = middle ((a.natAbs : ℝ) * x) := by
  by_cases ha : 0 ≤ a
  · have hs : (a.natAbs : ℝ) = (a : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast ha : (0 : ℝ) ≤ a)]
    simp [hs]
  have hs : (a : ℝ) = -(a.natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs,
      abs_of_neg (by exact_mod_cast lt_of_not_ge ha : (a : ℝ) < 0), neg_neg]
  let c := 3 * (a.natAbs : ℝ)
  have hc : c ≠ 0 := by
    apply ne_of_gt
    dsimp [c]
    have hp : 0 < a.natAbs := Int.natAbs_pos.mpr (by omega)
    positivity
  have hbd : ∀ᵐ x ∂volume, x ∉ Set.range (fun n : ℤ => (n : ℝ) / c) := by
    rw [ae_iff]
    have hnull := (Set.countable_range (fun n : ℤ => (n : ℝ) / c)).measure_zero volume
    have he : {x : ℝ | ¬ x ∉ Set.range (fun n : ℤ => (n : ℝ) / c)} =
        Set.range (fun n : ℤ => (n : ℝ) / c) := by ext x; simp only [Set.mem_ofPred_eq, not_not]
    rw [he]
    exact hnull
  filter_upwards [hbd] with x hx
  rw [hs, neg_mul]
  apply middle_neg_of_not_jump
  have hle := Int.floor_le (3 * ((a.natAbs : ℝ) * x))
  apply hle.lt_of_ne
  intro he
  apply hx
  refine ⟨⌊3 * ((a.natAbs : ℝ) * x)⌋, (div_eq_iff hc).mpr ?_⟩
  dsimp [c]
  linarith only [he]


/-- Divisibility by `3 * |a|` gives zero total for that frequency on the signed midpoint grid. -/
theorem middle_grid_mean_of_dvd {q : ℕ} [NeZero q] {a : ℤ}
    (hdiv : 3 * a.natAbs ∣ q) : ∑ u : ZMod q, middle ((a : ℝ) * midpoint u) = 0 := by
  obtain ⟨d, hd⟩ := hdiv
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hd' : (q : ℝ) = 3 * (a.natAbs : ℝ) * (d : ℝ) := by exact_mod_cast hd
  have habs : (a.natAbs : ℝ) = |(a : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  by_cases h : 0 ≤ a
  · have h' : (0 : ℝ) ≤ a := by exact_mod_cast h
    rw [habs, abs_of_nonneg h'] at hd'
    apply middle_grid_mean_zero a (d : ℤ) 1 _ (by decide)
    push_cast
    field_simp [hq]
    linarith only [hd']
  · have h' : (a : ℝ) < 0 := by exact_mod_cast lt_of_not_ge h
    rw [habs, abs_of_neg h'] at hd'
    apply middle_grid_mean_zero a (d : ℤ) (-1) _ (by decide)
    push_cast
    field_simp [hq]
    linarith only [hd']

theorem scaled_translation {q : ℕ} [NeZero q] {j : ℕ} (hq : 3 ^ (j + 1) ∣ q)
    {a b : ℤ} (ha : a = 3 ^ j * b) :
    (a : ℝ) * ((q / 3 ^ (j + 1) : ℕ) : ℝ) / q = (b : ℝ) / 3 := by
  have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hd := Nat.mul_div_cancel' hq
  have hd' : (3 : ℝ) ^ (j + 1) * ((q / 3 ^ (j + 1) : ℕ) : ℝ) = (q : ℝ) := by exact_mod_cast hd
  have ha' : (a : ℝ) = 3 ^ j * (b : ℝ) := by exact_mod_cast ha
  rw [ha']
  field_simp [hqne]
  rw [← hd', pow_succ]
  ring


/-- Each absolute frequency occurs once or twice in a finite set of signed frequencies. -/
theorem signed_multiplicity_le_two (A : Finset ℤ) (n : ℕ) :
    (A.filter (fun a => a.natAbs = n)).card ≤ 2 := by
  have hsub : A.filter (fun a => a.natAbs = n) ⊆ {(n : ℤ), -(n : ℤ)} := by
    intro a ha
    have h := (Finset.mem_filter.mp ha).2
    rw [show n = (n : ℤ).natAbs by simp, Int.natAbs_eq_natAbs_iff] at h
    simpa using h
  exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))

theorem middle_signed_sum_ae (A : Finset ℤ) :
    ∀ᵐ x ∂volume,
      (∑ a ∈ A, middle ((a : ℝ) * x)) =
        ∑ n ∈ A.image Int.natAbs,
          (A.filter (fun a => a.natAbs = n)).card * middle ((n : ℝ) * x) := by
  have hall : ∀ᵐ x ∂volume, ∀ a ∈ A, middle ((a : ℝ) * x) = middle ((a.natAbs : ℝ) * x) :=
    (Finset.eventually_all A).mpr fun a _ => middle_mul_natAbs_ae a
  filter_upwards [hall] with x hx
  calc
    (∑ a ∈ A, middle ((a : ℝ) * x)) = ∑ a ∈ A, middle ((a.natAbs : ℝ) * x) :=
      Finset.sum_congr rfl hx
    _ = ∑ n ∈ A.image Int.natAbs, ∑ a ∈ A with a.natAbs = n, middle ((a.natAbs : ℝ) * x) :=
      (Finset.sum_fiberwise_of_maps_to (fun a ha => Finset.mem_image_of_mem Int.natAbs ha) _).symm
    _ = ∑ n ∈ A.image Int.natAbs,
        (A.filter (fun a => a.natAbs = n)).card * middle ((n : ℝ) * x) := by
      apply Finset.sum_congr rfl
      intro n _
      calc
        (∑ a ∈ A with a.natAbs = n, middle ((a.natAbs : ℝ) * x)) =
            ∑ _a ∈ A with _a.natAbs = n, middle ((n : ℝ) * x) := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [(Finset.mem_filter.mp ha).2]
        _ = _ := by simp

end Erdos792Midpoint
end

section

open scoped BigOperators

namespace Erdos792Jumps

def chiThree (n : ℕ) : ℤ :=
  if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

private theorem residue_three (n : ℕ) : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega

theorem chiThree_mul (a b : ℕ) : chiThree (a * b) = chiThree a * chiThree b := by
  rcases residue_three a with ha | ha | ha <;>
    rcases residue_three b with hb | hb | hb <;>
    norm_num [chiThree, Nat.mul_mod a b 3, ha, hb]

theorem chiThree_eq_zero_iff (a : ℕ) : chiThree a = 0 ↔ 3 ∣ a := by
  rw [Nat.dvd_iff_mod_eq_zero]
  rcases residue_three a with ha | ha | ha <;> norm_num [chiThree, ha]

def denominatorAggregate (B : Finset ℕ) (w : ℕ → ℤ) (d : ℕ) : ℤ :=
  ∑ b ∈ B with d ∣ 3 * b, w b * chiThree (3 * b / d)

def jump (B : Finset ℕ) (w : ℕ → ℤ) (u d : ℕ) : ℤ :=
  ∑ b ∈ B with d ∣ 3 * b, w b * chiThree (3 * b / d * u)

theorem jump_eq (B : Finset ℕ) (w : ℕ → ℤ) (u d : ℕ) :
    jump B w u d = chiThree u * denominatorAggregate B w d := by
  unfold jump denominatorAggregate
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [chiThree_mul]
  ring

theorem denominatorAggregate_zero {B : Finset ℕ} {w : ℕ → ℤ} {d : ℕ} (h : ¬3 ∣ d) :
    denominatorAggregate B w d = 0 := by
  unfold denominatorAggregate
  apply Finset.sum_eq_zero
  intro b hb
  have hd : d ∣ 3 * b := (Finset.mem_filter.mp hb).2
  have h3 : 3 ∣ d * (3 * b / d) := by
    rw [Nat.mul_div_cancel' hd]
    exact dvd_mul_right _ _
  have hp : (3 : ℕ).Prime := by decide
  have hquot := (hp.dvd_mul.mp h3).resolve_left h
  rw [(chiThree_eq_zero_iff _).mpr hquot, mul_zero]

theorem jump_nonzero_iff {B : Finset ℕ} {w : ℕ → ℤ} {u d : ℕ} (hcop : u.Coprime d) :
    jump B w u d ≠ 0 ↔ 3 ∣ d ∧ denominatorAggregate B w d ≠ 0 := by
  rw [jump_eq, mul_ne_zero_iff]
  constructor
  · intro h
    refine ⟨?_, h.2⟩
    by_contra hd
    exact h.2 (denominatorAggregate_zero hd)
  · rintro ⟨hd, h⟩
    refine ⟨fun hz => ?_, h⟩
    have hg := Nat.dvd_gcd ((chiThree_eq_zero_iff _).mp hz) hd
    rw [hcop.gcd_eq_one] at hg
    norm_num at hg

theorem jump_nonzero_iff_of_coprime {B : Finset ℕ} {w : ℕ → ℤ} {u v d : ℕ}
    (hu : u.Coprime d) (hv : v.Coprime d) :
    jump B w u d ≠ 0 ↔ jump B w v d ≠ 0 :=
  (jump_nonzero_iff hu).trans (jump_nonzero_iff hv).symm

theorem denominatorAggregate_max {B : Finset ℕ} {w : ℕ → ℤ} (hB : B.Nonempty)
    (hpos : ∀ b ∈ B, 0 < b) :
    denominatorAggregate B w (3 * B.max' hB) = w (B.max' hB) := by
  let m := B.max' hB
  have hm : m ∈ B := Finset.max'_mem B hB
  have hp : 0 < 3 * m := by have := hpos m hm; omega
  have hfiltered : (B.filter fun b => 3 * m ∣ 3 * b) = {m} := by
    ext b
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hb, hdiv⟩
      have hmb := Nat.le_of_dvd (show 0 < 3 * b by have := hpos b hb; omega) hdiv
      have hbm : b ≤ m := Finset.le_max' B b hb
      omega
    · rintro rfl
      exact ⟨hm, dvd_refl _⟩
  change (∑ b ∈ B with 3 * m ∣ 3 * b, w b * chiThree (3 * b / (3 * m))) = w m
  rw [hfiltered, Finset.sum_singleton, Nat.div_self hp]
  norm_num [chiThree]

theorem exists_nonzero_jump {B : Finset ℕ} {w : ℕ → ℤ} (hB : B.Nonempty)
    (hpos : ∀ b ∈ B, 0 < b) (hw : ∀ b ∈ B, w b ≠ 0) :
    ∃ d : ℕ, 1 < d ∧ jump B w 1 d ≠ 0 := by
  refine ⟨3 * B.max' hB, ?_, ?_⟩
  · have := hpos _ (Finset.max'_mem B hB)
    omega
  · rw [jump_eq, denominatorAggregate_max hB hpos]
    simpa [chiThree] using hw _ (Finset.max'_mem B hB)

theorem denominatorAggregate_support {B : Finset ℕ} {w : ℕ → ℤ} {d : ℕ}
    (h : denominatorAggregate B w d ≠ 0) :
    ∃ b ∈ B, d ∣ 3 * b := by
  by_contra! hno
  apply h
  apply Finset.sum_eq_zero
  intro b hb
  obtain ⟨hb, hd⟩ := Finset.mem_filter.mp hb
  exact (hno b hb hd).elim

theorem jump_denominator_dvd_grid {B : Finset ℕ} {w : ℕ → ℤ} {u d Q : ℕ}
    (hcop : u.Coprime d) (hQ : ∀ b ∈ B, 3 * b ∣ Q)
    (h : jump B w u d ≠ 0) : d ∣ Q := by
  obtain ⟨b, hb, hd⟩ := denominatorAggregate_support ((jump_nonzero_iff hcop).mp h).2
  exact dvd_trans hd (hQ b hb)

end Erdos792Jumps
end

section
open scoped BigOperators

namespace Erdos792Jumps

private theorem floor_half_grid (k : ℕ) {s : ℕ} (hs : 0 < s) :
    ⌊((k : ℝ) + 1 / 2) / s⌋ = (k / s : ℕ) ∧
    ⌊((k : ℝ) - 1 / 2) / s⌋ =
      (k / s : ℕ) - if s ∣ k then (1 : ℤ) else 0 := by
  let z := k / s
  let r := k % s
  have hks : k = z * s + r := by
    simpa [z, r, mul_comm, add_comm] using (Nat.mod_add_div k s).symm
  have hksR : (k : ℝ) = (z : ℝ) * (s : ℝ) + (r : ℝ) := by exact_mod_cast hks
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hr1 : (r : ℝ) + 1 ≤ s := by
    have hr := Nat.mod_lt k hs
    have : r + 1 ≤ s := by omega
    exact_mod_cast this
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  change ⌊((k : ℝ) + 1 / 2) / s⌋ = (z : ℤ) ∧
    ⌊((k : ℝ) - 1 / 2) / s⌋ = (z : ℤ) - if s ∣ k then 1 else 0
  constructor
  · rw [Int.floor_eq_iff, Int.cast_natCast]
    constructor
    · exact (le_div_iff₀ hsR).2 (by linarith only [hksR, hr0])
    · exact (div_lt_iff₀ hsR).2 (by linarith only [hksR, hr1])
  · by_cases hk : s ∣ k
    · have hzero : (r : ℝ) = 0 := by simp [r, Nat.mod_eq_zero_of_dvd hk]
      rw [ite_eq_left hk, Int.floor_eq_iff]
      push_cast
      constructor
      · exact (le_div_iff₀ hsR).2 (by linarith only [hksR, hsR, hzero, show (1 : ℝ) ≤ s by exact_mod_cast hs])
      · exact (div_lt_iff₀ hsR).2 (by linarith only [hksR, hzero])
    · have hpos : (1 : ℝ) ≤ r := by
        have hne : r ≠ 0 := mt Nat.dvd_iff_mod_eq_zero.mpr hk
        exact_mod_cast Nat.pos_of_ne_zero hne
      rw [ite_eq_right hk, sub_zero, Int.floor_eq_iff, Int.cast_natCast]
      constructor
      · exact (le_div_iff₀ hsR).2 (by linarith only [hksR, hpos])
      · exact (div_lt_iff₀ hsR).2 (by linarith only [hksR, hr1])

private theorem single_grid_jump (b k : ℕ) {s : ℕ} (hb : 0 < b) (hs : 0 < s) :
    let Q := 3 * b * s
    Erdos792Midpoint.middle ((b : ℝ) * ((k : ℝ) + 1 / 2) / Q) -
      Erdos792Midpoint.middle ((b : ℝ) * ((k : ℝ) - 1 / 2) / Q) =
      if s ∣ k then (chiThree (k / s) : ℝ) else 0 := by
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hsR : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  change Erdos792Midpoint.middle ((b : ℝ) * ((k : ℝ) + 1 / 2) / ((3 * b * s : ℕ) : ℝ)) -
      Erdos792Midpoint.middle ((b : ℝ) * ((k : ℝ) - 1 / 2) / ((3 * b * s : ℕ) : ℝ)) = _
  have hscale (v : ℝ) :
      3 * ((b : ℝ) * v / ((3 * b * s : ℕ) : ℝ)) = v / s := by
    push_cast
    field_simp
  obtain ⟨hr, hl⟩ := floor_half_grid k hs
  simp only [Erdos792Midpoint.middle, hscale, hr, hl]
  by_cases hk : s ∣ k
  · simp only [ite_eq_left hk]
    let z := k / s
    change ((if (z : ℤ) % 3 = 1 then 2 / 3 else -1 / 3 : ℝ) -
        (if ((z : ℤ) - 1) % 3 = 1 then 2 / 3 else -1 / 3)) = (chiThree z : ℝ)
    rcases residue_three z with hz | hz | hz
    · have h₁ : (z : ℤ) % 3 ≠ 1 := by omega
      have h₂ : ((z : ℤ) - 1) % 3 ≠ 1 := by omega
      norm_num [chiThree, hz, h₁, h₂]
    · have h₁ : (z : ℤ) % 3 = 1 := by omega
      have h₂ : ((z : ℤ) - 1) % 3 ≠ 1 := by omega
      norm_num [chiThree, hz, h₁, h₂]
    · have h₁ : (z : ℤ) % 3 ≠ 1 := by omega
      have h₂ : ((z : ℤ) - 1) % 3 = 1 := by omega
      norm_num [chiThree, hz, h₁, h₂]
  · simp [hk]

private theorem grid_jump_at_fraction {b u d Q : ℕ} (hb : 0 < b) (hd : 0 < d) (hQ : 0 < Q)
    (hu : u.Coprime d) (hdQ : d ∣ Q) (hbQ : 3 * b ∣ Q) :
    let k := Q / d * u
    Erdos792Midpoint.middle ((b : ℝ) * ((k : ℝ) + 1 / 2) / Q) -
      Erdos792Midpoint.middle ((b : ℝ) * ((k : ℝ) - 1 / 2) / Q) =
      if d ∣ 3 * b then (chiThree (3 * b / d * u) : ℝ) else 0 := by
  let s := Q / (3 * b)
  let k := Q / d * u
  have hQs : (3 * b) * s = Q := Nat.mul_div_cancel' hbQ
  have hs : 0 < s := Nat.pos_of_ne_zero fun hz => by
    rw [hz, mul_zero] at hQs
    exact hQ.ne' hQs.symm
  have hkd : d * k = u * Q := by
    change d * (Q / d * u) = _
    rw [← mul_assoc, Nat.mul_div_cancel' hdQ, mul_comm]
  change Erdos792Midpoint.middle ((b : ℝ) * ((k : ℝ) + 1 / 2) / Q) -
      Erdos792Midpoint.middle ((b : ℝ) * ((k : ℝ) - 1 / 2) / Q) = _
  rw [← hQs]
  rw [single_grid_jump b k hb hs]
  by_cases h : d ∣ 3 * b
  · have hk : k = s * (3 * b / d * u) := by
      apply Nat.eq_of_mul_eq_mul_left hd
      rw [hkd]
      calc
        u * Q = (d * (3 * b / d)) * s * u := by rw [Nat.mul_div_cancel' h, hQs, mul_comm]
        _ = _ := by ring
    rw [ite_eq_left h, ite_eq_left (show s ∣ k from ⟨_, hk⟩), hk, Nat.mul_div_cancel_left _ hs]
  · have hk : ¬s ∣ k := by
      rintro ⟨m, hm⟩
      have hmul : s * (d * m) = s * (u * (3 * b)) := by
        calc
          _ = d * k := by rw [hm]; ring
          _ = _ := by rw [hkd, ← hQs]; ring
      have hdiv : d ∣ u * (3 * b) :=
        ⟨m, (Nat.eq_of_mul_eq_mul_left hs hmul).symm⟩
      exact h (hu.symm.dvd_mul_left.mp hdiv)
    rw [ite_eq_right h, ite_eq_right hk]

theorem weighted_grid_jump {B : Finset ℕ} {w : ℕ → ℤ} {u d Q : ℕ}
    (hB : ∀ b ∈ B, 0 < b) (hd : 0 < d) (hQ : 0 < Q)
    (hu : u.Coprime d) (hdQ : d ∣ Q) (hBQ : ∀ b ∈ B, 3 * b ∣ Q) :
    let k := Q / d * u
    (∑ b ∈ B, (w b : ℝ) * Erdos792Midpoint.middle
      ((b : ℝ) * ((k : ℝ) + 1 / 2) / Q)) -
    (∑ b ∈ B, (w b : ℝ) * Erdos792Midpoint.middle
      ((b : ℝ) * ((k : ℝ) - 1 / 2) / Q)) = (jump B w u d : ℝ) := by
  dsimp only
  rw [← Finset.sum_sub_distrib]
  unfold jump
  push_cast
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro b hb
  rw [← mul_sub]
  have he := grid_jump_at_fraction (hB b hb) hd hQ hu hdQ (hBQ b hb)
  dsimp only at he
  push_cast at he
  rw [he]
  split_ifs <;> simp_all

theorem exists_grid_reduced_fraction {k Q : ℕ} (hQ : 0 < Q) (hk : k < Q) :
    ∃ u d : ℕ, 0 < d ∧ d ∣ Q ∧ u < d ∧ u.Coprime d ∧ k = Q / d * u := by
  let g := Nat.gcd k Q
  let u := k / g
  let d := Q / g
  have hgk : g ∣ k := Nat.gcd_dvd_left k Q
  have hgQ : g ∣ Q := Nat.gcd_dvd_right k Q
  have hg : 0 < g := Nat.pos_of_ne_zero (Nat.gcd_ne_zero_right hQ.ne')
  have hkug : g * u = k := Nat.mul_div_cancel' hgk
  have hQdg : g * d = Q := Nat.mul_div_cancel' hgQ
  have hd : 0 < d := Nat.pos_of_ne_zero fun hz => by
    rw [hz, mul_zero] at hQdg
    exact hQ.ne' hQdg.symm
  have hud : u < d := lt_of_mul_lt_mul_left (by rwa [hkug, hQdg]) (Nat.zero_le g)
  have hcop : u.Coprime d := Nat.coprime_div_gcd_div_gcd hg
  have hdiv : Q / d = g := by
    calc
      Q / d = (g * d) / d := congrArg (· / d) hQdg.symm
      _ = g := Nat.mul_div_cancel g hd
  refine ⟨u, d, hd, Nat.div_dvd_of_dvd hgQ, hud, hcop, ?_⟩
  rw [hdiv, hkug]

theorem weighted_grid_jump_nonzero_iff {B : Finset ℕ} {w : ℕ → ℤ} {k Q : ℕ}
    (hB : ∀ b ∈ B, 0 < b) (hQ : 0 < Q) (hk : k < Q)
    (hBQ : ∀ b ∈ B, 3 * b ∣ Q) :
    ((∑ b ∈ B, (w b : ℝ) * Erdos792Midpoint.middle
      ((b : ℝ) * ((k : ℝ) + 1 / 2) / Q)) -
    (∑ b ∈ B, (w b : ℝ) * Erdos792Midpoint.middle
      ((b : ℝ) * ((k : ℝ) - 1 / 2) / Q)) ≠ 0) ↔
      ∃ u d : ℕ, 0 < d ∧ d ∣ Q ∧ u < d ∧ u.Coprime d ∧ k = Q / d * u ∧
        3 ∣ d ∧ denominatorAggregate B w d ≠ 0 := by
  constructor
  · intro hn
    obtain ⟨u, d, hd, hdQ, hud, hcop, hk'⟩ := exists_grid_reduced_fraction hQ hk
    rw [hk', weighted_grid_jump hB hd hQ hcop hdQ hBQ] at hn
    have hj : jump B w u d ≠ 0 := by exact_mod_cast hn
    exact ⟨u, d, hd, hdQ, hud, hcop, hk', (jump_nonzero_iff hcop).mp hj⟩
  · rintro ⟨u, d, hd, hdQ, _, hcop, rfl, h3, hn⟩
    rw [weighted_grid_jump hB hd hQ hcop hdQ hBQ]
    exact_mod_cast (jump_nonzero_iff hcop).mpr ⟨h3, hn⟩

end Erdos792Jumps
end

section
open scoped BigOperators

namespace Erdos792Jumps

noncomputable def sampledFn {Q : ℕ} (B : Finset ℕ) (w : ℕ → ℤ) (x : ZMod Q) : ℝ :=
  ∑ b ∈ B, (w b : ℝ) * Erdos792Midpoint.middle ((b : ℝ) * Erdos792Midpoint.midpoint x)

def jumpDenominators (B : Finset ℕ) (w : ℕ → ℤ) : Finset ℕ :=
  (B.biUnion fun b => (3 * b).divisors).filter (fun d => 3 ∣ d ∧ denominatorAggregate B w d ≠ 0)

def gridFraction (Q d u : ℕ) : ZMod Q := ((Q / d * u : ℕ) : ZMod Q)

theorem mem_jumpDenominators_iff {B : Finset ℕ} {w : ℕ → ℤ} {d : ℕ}
    (hB : ∀ b ∈ B, 0 < b) :
    d ∈ jumpDenominators B w ↔ 3 ∣ d ∧ denominatorAggregate B w d ≠ 0 := by
  rw [jumpDenominators, Finset.mem_filter]
  constructor
  · exact And.right
  · intro h
    obtain ⟨b, hb, hdb⟩ := denominatorAggregate_support h.2
    exact ⟨Finset.mem_biUnion.mpr ⟨b, hb, Nat.mem_divisors.mpr
      ⟨hdb, Nat.mul_ne_zero (by decide) (hB b hb).ne'⟩⟩, h⟩

theorem jumpDenominators_dvd {B : Finset ℕ} {w : ℕ → ℤ} {d Q : ℕ}
    (hB : ∀ b ∈ B, 0 < b) (hBQ : ∀ b ∈ B, 3 * b ∣ Q)
    (hd : d ∈ jumpDenominators B w) : d ∣ Q := by
  obtain ⟨b, hb, hdb⟩ := denominatorAggregate_support ((mem_jumpDenominators_iff hB).mp hd).2
  exact dvd_trans hdb (hBQ b hb)

theorem gridFraction_val {Q d u : ℕ} [NeZero Q] (hdQ : d ∣ Q) (hud : u < d) :
    (gridFraction Q d u).val = Q / d * u := by
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have he : Q / d * d = Q := Nat.div_mul_cancel hdQ
  have hp : 0 < Q / d := Nat.pos_of_ne_zero fun hz => by
    rw [hz, zero_mul] at he
    exact hQ.ne' he.symm
  apply ZMod.val_natCast_of_lt
  exact (mul_lt_mul_of_pos_left hud hp).trans_eq he

theorem sampledFn_curr {Q : ℕ} (B : Finset ℕ) (w : ℕ → ℤ) (x : ZMod Q) :
    sampledFn B w x = ∑ b ∈ B, (w b : ℝ) * Erdos792Midpoint.middle
      ((b : ℝ) * ((x.val : ℝ) + 1 / 2) / Q) := by
  simp only [sampledFn, Erdos792Midpoint.midpoint, mul_div_assoc]

theorem sampledFn_prev {Q : ℕ} [NeZero Q] (B : Finset ℕ) (w : ℕ → ℤ) (x : ZMod Q) :
    sampledFn B w (x - 1) = ∑ b ∈ B, (w b : ℝ) * Erdos792Midpoint.middle
      ((b : ℝ) * ((x.val : ℝ) - 1 / 2) / Q) := by
  unfold sampledFn
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  calc
    Erdos792Midpoint.middle ((b : ℝ) * Erdos792Midpoint.midpoint (x - 1)) =
        Erdos792Midpoint.middle ((b : ℝ) * Erdos792Midpoint.midpoint x + (b : ℝ) * (-1) / Q) := by
      simpa only [Int.cast_natCast, Int.cast_neg, Int.cast_one, sub_eq_add_neg] using
        Erdos792Midpoint.middle_mul_midpoint_add x (b : ℤ) (-1)
    _ = _ := congrArg _ (by unfold Erdos792Midpoint.midpoint; ring)

theorem sampledFn_jump_eq_int {Q : ℕ} [NeZero Q] {B : Finset ℕ} {w : ℕ → ℤ}
    (hB : ∀ b ∈ B, 0 < b) (hBQ : ∀ b ∈ B, 3 * b ∣ Q) (x : ZMod Q) :
    ∃ j : ℤ, sampledFn B w x - sampledFn B w (x - 1) = j := by
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  obtain ⟨u, d, hd, hdQ, _, hcop, hx⟩ := exists_grid_reduced_fraction hQ x.val_lt
  refine ⟨jump B w u d, ?_⟩
  rw [sampledFn_curr, sampledFn_prev, hx]
  exact weighted_grid_jump hB hd hQ hcop hdQ hBQ

theorem sampledFn_jump_abs_ge_one {Q : ℕ} [NeZero Q] {B : Finset ℕ} {w : ℕ → ℤ}
    (hB : ∀ b ∈ B, 0 < b) (hBQ : ∀ b ∈ B, 3 * b ∣ Q) (x : ZMod Q)
    (hx : sampledFn B w x ≠ sampledFn B w (x - 1)) :
    1 ≤ |sampledFn B w x - sampledFn B w (x - 1)| := by
  obtain ⟨j, hj⟩ := sampledFn_jump_eq_int hB hBQ x
  have hj0 : j ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero] at hj
    exact hx (sub_eq_zero.mp hj)
  rw [hj]
  have hAbs : (1 : ℤ) ≤ |j| := by
    rcases le_or_gt 0 j with hj' | hj'
    · rw [abs_of_nonneg hj']
      omega
    · rw [abs_of_neg hj']
      omega
  exact_mod_cast hAbs

theorem mem_jumpSet_iff {Q : ℕ} [NeZero Q] {B : Finset ℕ} {w : ℕ → ℤ}
    (hB : ∀ b ∈ B, 0 < b) (hBQ : ∀ b ∈ B, 3 * b ∣ Q) (x : ZMod Q) :
    sampledFn B w x ≠ sampledFn B w (x - 1) ↔
      ∃ d ∈ jumpDenominators B w, ∃ u < d, u.Coprime d ∧ gridFraction Q d u = x := by
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  rw [← sub_ne_zero, sampledFn_curr, sampledFn_prev,
    weighted_grid_jump_nonzero_iff hB hQ x.val_lt hBQ]
  constructor
  · rintro ⟨u, d, _, _, hud, hcop, hx, h3, hn⟩
    refine ⟨d, (mem_jumpDenominators_iff hB).mpr ⟨h3, hn⟩, u, hud, hcop, ?_⟩
    rw [gridFraction, ← hx, ZMod.natCast_zmod_val]
  · rintro ⟨d, hdD, u, hud, hcop, hx⟩
    have hdQ := jumpDenominators_dvd hB hBQ hdD
    have hv : x.val = Q / d * u := hx ▸ (gridFraction_val hdQ hud)
    exact ⟨u, d, lt_of_le_of_lt (Nat.zero_le u) hud, hdQ, hud, hcop, hv,
      (mem_jumpDenominators_iff hB).mp hdD⟩

end Erdos792Jumps
end

section

open scoped Classical BigOperators
open MeasureTheory

namespace Erdos792Farey

/-- The arithmetic spacing estimate gives uniform deviation for every nonzero weighted sum. -/
theorem weighted_deviation_of_spacing {δ : ℝ} (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    (spacing : ∀ D : Finset ℕ, D.Nonempty → (∀ d ∈ D, 0 < d) →
      2 * (∑ d ∈ D, ∑ e ∈ D, (DuffinSchaeffer.closePairs d e
        (δ / (∑ q ∈ D, (q.totient : ℝ)))).card) ≤ ∑ q ∈ D, q.totient)
    (B : Finset ℕ) (hB : B.Nonempty) (hpos : ∀ b ∈ B, 0 < b) (w : ℕ → ℤ)
    (hw : ∀ b ∈ B, w b ≠ 0) :
    δ / 8 ≤ volume.real {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧
      (1 / 2 : ℝ) ≤ |∑ b ∈ B, (w b : ℝ) * Erdos792Midpoint.middle ((b : ℝ) * x)|} := by
  classical
  let D := Erdos792Jumps.jumpDenominators B w
  have hD : D.Nonempty := by
    obtain ⟨d, _, hj⟩ := Erdos792Jumps.exists_nonzero_jump hB hpos hw
    exact ⟨d, (Erdos792Jumps.mem_jumpDenominators_iff hpos).mpr
      ((Erdos792Jumps.jump_nonzero_iff (Nat.coprime_one_left d)).mp hj)⟩
  have hDpos : ∀ d ∈ D, 0 < d := by
    intro d hd
    obtain ⟨b, hb, hdb⟩ := Erdos792Jumps.denominatorAggregate_support
      ((Erdos792Jumps.mem_jumpDenominators_iff hpos).mp hd).2
    exact Nat.pos_of_dvd_of_pos hdb (by have := hpos b hb; omega)
  let J := ∑ d ∈ D, d.totient
  have hJ : 0 < J := by
    obtain ⟨d, hd⟩ := hD
    exact lt_of_lt_of_le (Nat.totient_pos.mpr (hDpos d hd))
      (Finset.single_le_sum (fun e _ => Nat.zero_le e.totient) hd)
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  obtain ⟨M, hM⟩ := exists_nat_gt (4 * (J : ℝ) / δ)
  have hMpos : 0 < M := by
    have hmr := (show 0 ≤ 4 * (J : ℝ) / δ by positivity).trans_lt hM
    exact_mod_cast hmr
  let P := ∏ b ∈ B, 3 * b
  have hP : 0 < P := Finset.prod_pos fun b hb => Nat.mul_pos (by decide) (hpos b hb)
  let Q := P * M
  have hQ : 0 < Q := Nat.mul_pos hP hMpos
  letI : NeZero Q := ⟨hQ.ne'⟩
  have hBQ : ∀ b ∈ B, 3 * b ∣ Q := by
    intro b hb
    exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hb) M
  have hQlarge : 4 * (J : ℝ) ≤ δ * Q := by
    have hMQ : M ≤ Q := by
      change M ≤ P * M
      exact Nat.le_mul_of_pos_left _ hP
    calc
      4 * (J : ℝ) ≤ δ * M := by linarith [(div_lt_iff₀ hδ).mp hM]
      _ ≤ δ * Q := mul_le_mul_of_nonneg_left (by exact_mod_cast hMQ) hδ.le
  have hdQ : ∀ d ∈ D, d ∣ Q := fun _ h => Erdos792Jumps.jumpDenominators_dvd hpos hBQ h
  let f : ZMod Q → ℝ := Erdos792Jumps.sampledFn B w
  have hmem (x : ZMod Q) : x ∈ points Q D ↔ f x ≠ f (x - gridStep Q 1) := by
    have hs : gridStep Q 1 = 1 := Int.cast_one
    rw [hs, Erdos792Jumps.mem_jumpSet_iff hpos hBQ, mem_points]
    rfl
  have hjump (x : ZMod Q) (hx : x ∈ points Q D) : 1 ≤ |f x - f (x - gridStep Q 1)| := by
    have hs : gridStep Q 1 = 1 := Int.cast_one
    rw [hs]
    apply Erdos792Jumps.sampledFn_jump_abs_ge_one hpos hBQ x
    simpa only [hs] using (hmem x).mp hx
  have hspacing : ((∑ d ∈ D, ∑ e ∈ D, (DuffinSchaeffer.closePairs d e
      (δ / (J : ℝ))).card : ℕ) : ℝ) ≤ (J : ℝ) / 2 := by
    have hh := spacing D hD hDpos
    have he : (∑ q ∈ D, (q.totient : ℝ)) = (J : ℝ) := by simp [J]
    rw [he] at hh
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    rw [mul_comm]
    exact_mod_cast hh
  have hgrid := deviation_of_fraction_spacing hdQ f hδ hδhalf J rfl hJ hQlarge hmem hjump hspacing
  rw [Erdos792Midpoint.volume_eq_midpoint_frequency (q := Q)]
  · exact (le_div_iff₀ (by exact_mod_cast hQ)).mpr hgrid
  · intro u x hx
    rw [show (∑ b ∈ B, (w b : ℝ) * Erdos792Midpoint.middle ((b : ℝ) * x)) =
      ∑ b ∈ B, (w b : ℝ) * Erdos792Midpoint.middle ((b : ℝ) * Erdos792Midpoint.midpoint u) from
        Finset.sum_congr rfl fun b hb => by
          rw [show (b : ℝ) = ((b : ℤ) : ℝ) by simp]
          rw [Erdos792Midpoint.middle_eq_on_cell u (b : ℤ) (by simpa using hBQ b hb)
            hx (Erdos792Midpoint.midpoint_mem_cell u)]]


end Erdos792Farey
end

section
open scoped BigOperators
open Filter MeasureTheory

namespace Erdos792SignedLower

open Erdos792Midpoint Erdos792Martingale

private def SumFree (B : Finset ℤ) : Prop :=
  ∀ a ∈ B, ∀ b ∈ B, a + b ∉ B

noncomputable def tail (A : Finset ℤ) (j : ℕ) : Finset ℤ :=
  A.filter (fun a => (3 : ℤ) ^ j ∣ a)

noncomputable def layer (A : Finset ℤ) (j : ℕ) : Finset ℤ := tail A j \ tail A (j + 1)

private theorem tail_subset (A : Finset ℤ) (j : ℕ) : tail A j ⊆ A := Finset.filter_subset _ _

private theorem tail_succ_subset (A : Finset ℤ) (j : ℕ) : tail A (j + 1) ⊆ tail A j := by
  intro a ha
  obtain ⟨ha, hd⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨ha, (pow_dvd_pow 3 (Nat.le_succ j)).trans hd⟩

private theorem tail_zero (A : Finset ℤ) : tail A 0 = A := by simp [tail]

private theorem tail_empty (A : Finset ℤ) (hA : 0 ∉ A) : tail A (A.sup Int.natAbs + 1) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨ha, hd⟩ := Finset.mem_filter.mp ha
  have hdiv : 3 ^ (A.sup Int.natAbs + 1) ∣ a.natAbs := Int.natCast_dvd.mp (by exact_mod_cast hd)
  have hap : 0 < a.natAbs := Int.natAbs_pos.mpr fun h => hA (h ▸ ha)
  have hle := Nat.le_of_dvd hap hdiv
  have hsup := Finset.le_sup (f := Int.natAbs) ha
  have hpow (k : ℕ) : k ≤ 3 ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      have hp : 0 < (3 : ℕ) ^ k := by positivity
      omega
  have hbig := hpow (A.sup Int.natAbs + 1)
  omega

private noncomputable def selected (A : Finset ℤ) (x : ℝ) : Finset ℤ :=
  A.filter fun a => ⌊3 * ((a : ℝ) * x)⌋ % 3 = 1

private theorem selected_sumFree (A : Finset ℤ) (x : ℝ) : SumFree (selected A x) := by
  intro a ha b hb hab
  have hn := middle_sumFree (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  apply hn
  rw [← add_mul, ← Int.cast_add]
  exact (Finset.mem_filter.mp hab).2

private theorem middle_sum_eq_centered_card (A : Finset ℤ) (x : ℝ) :
    ∑ a ∈ A, middle ((a : ℝ) * x) = ((selected A x).card : ℝ) - (A.card : ℝ) / 3 := by
  calc
    (∑ a ∈ A, middle ((a : ℝ) * x)) =
        ∑ a ∈ A, ((if ⌊3 * ((a : ℝ) * x)⌋ % 3 = 1 then (1 : ℝ) else 0) - 1 / 3) := by
      apply Finset.sum_congr rfl
      intro a _
      unfold middle
      split_ifs <;> norm_num
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter]
      simp [selected, div_eq_mul_inv]

/-- The uniform analytic input needed by the martingale. Each layer has the same exact
power of three dividing all frequencies. -/
def UniformDeviation (ρ : ℝ) : Prop :=
  ∀ (D : Finset ℤ) (j : ℕ), D.Nonempty →
    (∀ a ∈ D, (3 : ℤ) ^ j ∣ a ∧ ¬(3 : ℤ) ^ (j + 1) ∣ a) →
    ρ ≤ volume.real {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧
      (1 / 2 : ℝ) ≤ |∑ a ∈ D, middle ((a : ℝ) * x)|}

private theorem martingale_surplus (A : Finset ℤ) (hA : 0 ∉ A) (hn : 1 < A.card)
    {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T) (hdev : UniformDeviation ρ)
    (hctrl : ∀ B ⊆ A, SumFree B → (B.card : ℝ) ≤ (A.card : ℝ) / 3 + T) :
    Real.log (Real.log A.card) ≤ Real.sqrt (864 * Real.log 3 / ρ ^ 3 + 9) * T := by
  classical
  let L := A.sup Int.natAbs + 1
  obtain ⟨q, hq, hQ, hdiv⟩ := exists_sampling_modulus A hA L
  let nonzero : NeZero q := ⟨Nat.ne_of_gt hq⟩
  let M (j : ℕ) (u : ZMod q) := T - ∑ a ∈ tail A j, middle ((a : ℝ) * midpoint u)
  let shift (j : ℕ) : ZMod q := ↑(q / 3 ^ (j + 1) : ℕ)
  let σ (j : ℕ) := Equiv.addRight (shift j)
  let active (j : ℕ) : Prop := (layer A j).Nonempty
  have hstart : M 0 0 = T + (A.card : ℝ) / 3 := by
    have he (a : ℤ) (ha : a ∈ A) := middle_first_of_dvd (fun h => hA (h ▸ ha)) (hdiv a ha)
    dsimp only [M]
    rw [tail_zero, Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul]
    ring
  have hend : M L 0 = T := by simp [M, L, tail_empty A hA]
  have hdiff (j : ℕ) (u : ZMod q) : M j u - M (j + 1) u =
      - ∑ a ∈ layer A j, middle ((a : ℝ) * midpoint u) := by
    change T - (∑ a ∈ tail A j, middle ((a : ℝ) * midpoint u)) -
      (T - ∑ a ∈ tail A (j + 1), middle ((a : ℝ) * midpoint u)) =
      - ∑ a ∈ tail A j \ tail A (j + 1), middle ((a : ℝ) * midpoint u)
    linarith only [Finset.sum_sdiff (s₁ := tail A (j + 1)) (s₂ := tail A j)
      (f := fun a => middle ((a : ℝ) * midpoint u)) (tail_succ_subset A j)]
  have havg (j : ℕ) (hj : j < L) (u : ZMod q) :
      M (j + 1) u = (M j u + M j (σ j u) + M j (σ j (σ j u))) / 3 := by
    let f (z : ZMod q) (a : ℤ) := middle ((a : ℝ) * midpoint z)
    have hp : 3 ^ (j + 1) ∣ q := (pow_dvd_pow 3 (show j + 1 ≤ L by omega)).trans hQ
    have hs (a : ℤ) (ha : a ∈ tail A j) : f u a + f (σ j u) a + f (σ j (σ j u)) a =
        if a ∈ tail A (j + 1) then 3 * f u a else 0 := by
      obtain ⟨haA, hd⟩ := Finset.mem_filter.mp ha
      obtain ⟨b, hb⟩ := hd
      have hb3 : b % 3 = 0 ↔ a ∈ tail A (j + 1) := by
        rw [tail, Finset.mem_filter, and_iff_right haA, ← Int.dvd_iff_emod_eq_zero,
          hb, pow_succ, Int.mul_dvd_mul_iff_left (pow_ne_zero _ (by decide))]
      have hh := middle_grid_average u a (↑(q / 3 ^ (j + 1) : ℕ) : ℤ) b (by
        push_cast
        exact scaled_translation hp hb)
      have hσ (v : ZMod q) : σ j v = v + shift j := rfl
      simpa only [hb3, f, hσ, shift, Int.cast_natCast] using hh
    have he : (∑ a ∈ tail A j, f u a) + (∑ a ∈ tail A j, f (σ j u) a) +
        (∑ a ∈ tail A j, f (σ j (σ j u)) a) = 3 * ∑ a ∈ tail A (j + 1), f u a := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_congr rfl hs,
        ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (tail_succ_subset A j),
        Finset.mul_sum]
    change T - (∑ a ∈ tail A (j + 1), f u a) =
      ((T - ∑ a ∈ tail A j, f u a) + (T - ∑ a ∈ tail A j, f (σ j u) a) +
        (T - ∑ a ∈ tail A j, f (σ j (σ j u)) a)) / 3
    linarith only [he]
  have hnonneg (j : ℕ) (hj : j ≤ L) (u : ZMod q) : 0 ≤ M j u := by
    induction j generalizing u with
    | zero =>
      dsimp only [M]
      rw [tail_zero, middle_sum_eq_centered_card]
      have hh := hctrl (selected A (midpoint u)) (Finset.filter_subset _ _) (selected_sumFree A (midpoint u))
      linarith only [hh]
    | succ j ih =>
      rw [havg j (by omega)]
      exact div_nonneg (add_nonneg (add_nonneg (ih (by omega) u) (ih (by omega) (σ j u)))
        (ih (by omega) (σ j (σ j u)))) (by norm_num)
  have hstable (j : ℕ) (_ : j < L) (h : ¬ active j) : M (j + 1) = M j := by
    funext u
    have he : layer A j = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hh := hdiff j u
    rw [he, Finset.sum_empty, neg_zero] at hh
    linarith only [hh]
  have hmean (j : ℕ) (_ : j < L) (_ : active j) : ∑ u, M (j + 1) u = T * (Fintype.card (ZMod q) : ℝ) := by
    dsimp [M]
    rw [Finset.sum_sub_distrib, Finset.sum_comm]
    have he : ∑ a ∈ tail A (j + 1), ∑ u : ZMod q, middle ((a : ℝ) * midpoint u) = 0 :=
      Finset.sum_eq_zero fun a ha => middle_grid_mean_of_dvd (hdiv a (tail_subset A (j + 1) ha))
    rw [he, sub_zero, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_comm]
  have hdeviation (j : ℕ) (_ : j < L) (ha : active j) : ρ * (Fintype.card (ZMod q) : ℝ) ≤
      ((Finset.univ.filter (fun u : ZMod q => (1 / 2 : ℝ) ≤ |M j u - M (j + 1) u|)).card : ℝ) := by
    have hD (a : ℤ) (ha : a ∈ layer A j) : (3 : ℤ) ^ j ∣ a ∧ ¬(3 : ℤ) ^ (j + 1) ∣ a := by
      obtain ⟨hs, hn⟩ := Finset.mem_sdiff.mp ha
      obtain ⟨haA, hd⟩ := Finset.mem_filter.mp hs
      exact ⟨hd, fun h => hn (Finset.mem_filter.mpr ⟨haA, h⟩)⟩
    have hh := hdev (layer A j) j ha hD
    rw [volume_jump_eq_midpoint_frequency (q := q) (layer A j) fun a h =>
      hdiv a (tail_subset A j (Finset.mem_sdiff.mp h).1)] at hh
    have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
    simpa only [hdiff, abs_neg, ZMod.card] using (le_div_iff₀ hq').mp hh
  obtain ⟨hsteps, hsize⟩ := selective_estimates M σ 0 L active hρ hT hstart hend
    hnonneg (fun j hj _ => havg j hj) hstable hmean hdeviation
  exact loglog_bound hρ hT (by exact_mod_cast hn) hsteps hsize

/-- The uniform deviation input implies the requested logarithmic surplus for signed sets. -/
theorem signed_lower_of_uniform_deviation {ρ : ℝ} (hρ : 0 < ρ) (hdev : UniformDeviation ρ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ A : Finset ℤ, A.card = n → 0 ∉ A →
        ∃ B ⊆ A, SumFree B ∧ (n : ℝ) / 3 + c * Real.log (Real.log n) ≤ B.card := by
  let C := Real.sqrt (864 * Real.log 3 / ρ ^ 3 + 9)
  have Cpos : 0 < C := by
    dsimp [C]
    have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
    positivity
  refine ⟨1 / (2 * C), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn A hcard hA
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : 0 < Real.log (Real.log n) := by
    apply Real.log_pos
    exact (Real.lt_log_iff_exp_lt (by linarith)).mpr (Real.exp_one_lt_three.trans_le hn')
  let T := 1 / (2 * C) * Real.log (Real.log n)
  have hT : 0 < T := by dsimp [T]; positivity
  by_contra! hfalse
  have hctrl : ∀ B ⊆ A, SumFree B → (B.card : ℝ) ≤ (A.card : ℝ) / 3 + T := by
    intro B hB hs
    rw [hcard]
    exact (hfalse B hB hs).le
  have hh := martingale_surplus A hA (by omega) hρ hT hdev hctrl
  rw [hcard] at hh
  change Real.log (Real.log n) ≤ C * T at hh
  have hhalf : C * T = Real.log (Real.log n) / 2 := by
    dsimp [T]
    field_simp [Cpos.ne']
  rw [hhalf] at hh
  linarith only [hh, hm]

end Erdos792SignedLower
end

section
open MeasureTheory
open scoped ENNReal

namespace Erdos792SignedLower

private theorem volume_real_cut_eq {P : ℝ → Prop} :
    volume.real {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ P x} =
      volume.real {x : ℝ | x ∈ Set.Ioc (0 : ℝ) 1 ∧ P x} := by
  have away (a : ℝ) : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ a := by
    rw [ae_iff]
    simp
  apply measureReal_congr
  filter_upwards [away 0, away 1] with x hx0 hx1
  change (0 ≤ x ∧ x < 1) ∧ P x ↔ (0 < x ∧ x ≤ 1) ∧ P x
  constructor
  · rintro ⟨⟨h0, h1⟩, hP⟩
    exact ⟨⟨h0.lt_of_ne hx0.symm, h1.le⟩, hP⟩
  · rintro ⟨⟨h0, h1⟩, hP⟩
    exact ⟨⟨h0.le, h1.lt_of_ne hx1⟩, hP⟩

/-- A measurable periodic predicate has unchanged density after nonzero integer dilation. -/
theorem volume_real_dilate_periodic (P : ℝ → Prop) (hP : MeasurableSet {x : ℝ | P x})
    (hperiod : ∀ x : ℝ, ∀ k : ℤ, P (x + (k : ℝ)) ↔ P x) {n : ℤ} (hn : n ≠ 0) :
    volume.real {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ P ((n : ℝ) * x)} =
      volume.real {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ P x} := by
  let E := AddCircle.measurableEquivIco (1 : ℝ) 0
  let S : Set (AddCircle (1 : ℝ)) := {u | P ((E u : ℝ))}
  have hS : MeasurableSet S := hP.preimage (measurable_subtype_coe.comp E.measurable)
  have hmk (x : ℝ) : (x : AddCircle (1 : ℝ)) ∈ S ↔ P x := by
    change P ((AddCircle.equivIco (1 : ℝ) 0 (x : AddCircle (1 : ℝ))) : ℝ) ↔ P x
    rw [show ((AddCircle.equivIco (1 : ℝ) 0 (x : AddCircle (1 : ℝ))) : ℝ) = Int.fract x by
        simp]
    have hp := hperiod (Int.fract x) ⌊x⌋
    rw [Int.fract_add_floor] at hp
    exact hp.symm
  let N (u : AddCircle (1 : ℝ)) := n • u
  have hN : MeasurePreserving N volume volume := Measure.measurePreserving_zsmul volume hn
  have hpre : MeasurableSet (N ⁻¹' S) := hS.preimage hN.measurable
  have hlift (U : Set (AddCircle (1 : ℝ))) (hU : MeasurableSet U) :
      volume.real U = volume.real {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ (x : AddCircle (1 : ℝ)) ∈ U} := by
    rw [volume_real_cut_eq]
    simp only [measureReal_def]
    congr 1
    have h := AddCircle.add_projection_respects_measure (1 : ℝ) 0 hU
    simp only [zero_add] at h
    rw [h]
    congr 1
    ext x
    exact and_comm
  have hpre_eq (x : ℝ) : (x : AddCircle (1 : ℝ)) ∈ N ⁻¹' S ↔ P ((n : ℝ) * x) := by
    change n • (x : AddCircle (1 : ℝ)) ∈ S ↔ _
    rw [← AddCircle.coe_zsmul, hmk, zsmul_eq_mul]
  calc
    volume.real {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ P ((n : ℝ) * x)} = volume.real (N ⁻¹' S) := by
      rw [hlift _ hpre]
      simp only [hpre_eq]
    _ = volume.real S := by simpa only [measureReal_def] using congrArg ENNReal.toReal (hN.measure_preimage hS.nullMeasurableSet)
    _ = volume.real {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ P x} := by
      rw [hlift _ hS]
      simp only [hmk]

end Erdos792SignedLower
end

section
open scoped BigOperators
open MeasureTheory

namespace Erdos792SignedLower

open Erdos792Midpoint

/-- The uniform estimate on positive frequencies, reduced to ones undivisible by three.
The weights are the absolute-frequency multiplicities of a signed set. -/
def UniformWeightedDeviation (ρ : ℝ) : Prop :=
  ∀ (B : Finset ℕ) (w : ℕ → ℤ), B.Nonempty →
    (∀ b ∈ B, 0 < b ∧ ¬3 ∣ b) → (∀ b ∈ B, 1 ≤ w b ∧ w b ≤ 2) →
    ρ ≤ volume.real {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧
      (1 / 2 : ℝ) ≤ |∑ b ∈ B, (w b : ℝ) * middle ((b : ℝ) * x)|}

private theorem middle_measurable : Measurable middle := by
  have hfloor : Measurable (fun x : ℝ => ⌊3 * x⌋ % 3) :=
    (measurable_of_countable (fun n : ℤ => n % 3)).comp (Int.measurable_floor.comp (by fun_prop))
  unfold middle
  exact Measurable.ite (hfloor (measurableSet_singleton (1 : ℤ))) measurable_const measurable_const

/-- Each signed valuation layer reduces to weighted positive normalized frequencies. -/
theorem uniform_deviation_of_weighted {ρ : ℝ} (h : UniformWeightedDeviation ρ) : UniformDeviation ρ := by
  classical
  intro D j hDn hD
  let p := (3 : ℤ) ^ j
  let divF (a : ℤ) := a / p
  let E := D.image divF
  have hp : p ≠ 0 := by dsimp [p]; exact pow_ne_zero _ (by decide)
  have hdiv_eq (a : ℤ) (ha : a ∈ D) : p * divF a = a := by
    change p * (a / p) = a
    rw [mul_comm]
    exact Int.ediv_mul_cancel (hD a ha).1
  have hd_inj : Set.InjOn divF (↑D : Set ℤ) := by
    intro a ha b hb he
    rw [← hdiv_eq a ha, ← hdiv_eq b hb, he]
  have hE (e : ℤ) (he : e ∈ E) : ¬(3 : ℤ) ∣ e := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
    intro h3
    apply (hD a ha).2
    rw [pow_succ]
    change p * 3 ∣ a
    rw [← hdiv_eq a ha]
    exact mul_dvd_mul_left _ h3
  let B := E.image Int.natAbs
  let w (b : ℕ) : ℤ := (E.filter (fun a => a.natAbs = b)).card
  have hB (b : ℕ) (hb : b ∈ B) : 0 < b ∧ ¬3 ∣ b := by
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hb
    have hne := hE e he
    refine ⟨Int.natAbs_pos.mpr ?_, fun h3 => hne (Int.natCast_dvd.mpr h3)⟩
    intro hez
    exact hne (hez ▸ dvd_zero _)
  have hw (b : ℕ) (hb : b ∈ B) : 1 ≤ w b ∧ w b ≤ 2 := by
    obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hb
    have hp : 0 < (E.filter (fun a => a.natAbs = b)).card :=
      Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, heq⟩⟩
    dsimp only [w]
    exact ⟨by exact_mod_cast Nat.succ_le_of_lt hp,
      by exact_mod_cast signed_multiplicity_le_two E b⟩
  have hbound := h B w ((hDn.image divF).image Int.natAbs) hB hw
  let P (x : ℝ) := (1 / 2 : ℝ) ≤ |∑ a ∈ E, middle ((a : ℝ) * x)|
  have hP : MeasurableSet {x : ℝ | P x} := by
    apply measurableSet_le measurable_const
    exact (Finset.measurable_sum E (fun a _ => middle_measurable.comp (by fun_prop))).abs
  have hperiod (x : ℝ) (k : ℤ) : P (x + (k : ℝ)) ↔ P x := by
    have he : (∑ a ∈ E, middle ((a : ℝ) * (x + (k : ℝ)))) = ∑ a ∈ E, middle ((a : ℝ) * x) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [mul_add, ← Int.cast_mul, middle_add_int]
    simp only [P, he]
  have hPvol : ρ ≤ volume.real {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ P x} := by
    have hset : {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ P x} =ᵐ[volume]
        {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧
          (1 / 2 : ℝ) ≤ |∑ b ∈ B, (w b : ℝ) * middle ((b : ℝ) * x)|} := by
      filter_upwards [middle_signed_sum_ae E] with x hx
      dsimp [P]
      rw [hx]
      simp only [B, w, Int.cast_natCast]
    rw [measureReal_congr hset]
    exact hbound
  have hscaled (x : ℝ) : (∑ a ∈ D, middle ((a : ℝ) * x)) =
      ∑ e ∈ E, middle ((e : ℝ) * ((p : ℝ) * x)) := by
    dsimp only [E]
    rw [Finset.sum_image hd_inj]
    apply Finset.sum_congr rfl
    intro a ha
    congr 1
    have he : (p : ℝ) * (divF a : ℝ) = (a : ℝ) := by exact_mod_cast hdiv_eq a ha
    calc
      (a : ℝ) * x = ((p : ℝ) * (divF a : ℝ)) * x := by rw [he]
      _ = (divF a : ℝ) * ((p : ℝ) * x) := by ring
  have hevent : {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧
      (1 / 2 : ℝ) ≤ |∑ a ∈ D, middle ((a : ℝ) * x)|} =
      {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ P ((p : ℝ) * x)} := by
    ext x
    simp only [Set.mem_ofPred_eq, P, hscaled]
  rw [hevent, volume_real_dilate_periodic P hP hperiod hp]
  exact hPvol

/-- The weighted analytic estimate transfers directly to the midpoint grid. -/
theorem volume_weighted_eq_midpoint_frequency {q : ℕ} [NeZero q] (B : Finset ℕ) (w : ℕ → ℤ)
    (hdiv : ∀ b ∈ B, 3 * b ∣ q) :
    volume.real {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧
      (1 / 2 : ℝ) ≤ |∑ b ∈ B, (w b : ℝ) * middle ((b : ℝ) * x)|} =
      ((Finset.univ.filter (fun u : ZMod q =>
        (1 / 2 : ℝ) ≤ |∑ b ∈ B, (w b : ℝ) * middle ((b : ℝ) * midpoint u)|)).card : ℝ) / q := by
  apply volume_eq_midpoint_frequency
  intro u x hx
  have he : (∑ b ∈ B, (w b : ℝ) * middle ((b : ℝ) * x)) =
      ∑ b ∈ B, (w b : ℝ) * middle ((b : ℝ) * midpoint u) := by
    apply Finset.sum_congr rfl
    intro b hb
    have hh := middle_eq_on_cell u (b : ℤ) (by simpa using hdiv b hb) hx (midpoint_mem_cell u)
    rw [Int.cast_natCast] at hh
    rw [hh]
  rw [he]

end Erdos792SignedLower
end

section
open Filter
open scoped Topology

namespace Erdos792SignedLower

/-- The uniform deviation input implies both parts of the frozen statement. -/
theorem frozen_if_uniform_deviation {ρ : ℝ} (hρ : 0 < ρ) (hdev : UniformDeviation ρ) :
    (
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
open scoped Topology in
let f (n : ℕ) := sInf {k : ℕ | ∃ A : Finset ℤ, A.card = n ∧
  (A.powerset.filter (fun B => ∀ a ∈ B, ∀ b ∈ B, a+b ∉ B)).sup Finset.card = k};
(∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (n : ℝ)/3 + c*Real.log (Real.log n) ≤ (f n : ℝ)) ∧
  Tendsto (fun n : ℕ => (f n : ℝ)/n) atTop (𝓝 ((1 : ℝ)/3))
) :=
  Erdos792Bridge.frozen_from_lower (signed_lower_of_uniform_deviation hρ hdev)

end Erdos792SignedLower
end


open scoped BigOperators

theorem Conjectures.Erdos.P792 : (
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
open scoped Topology in
let f (n : ℕ) := sInf {k : ℕ | ∃ A : Finset ℤ, A.card = n ∧
  (A.powerset.filter (fun B => ∀ a ∈ B, ∀ b ∈ B, a+b ∉ B)).sup Finset.card = k};
(∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (n : ℝ)/3 + c*Real.log (Real.log n) ≤ (f n : ℝ)) ∧
  Tendsto (fun n : ℕ => (f n : ℝ)/n) atTop (𝓝 ((1 : ℝ)/3))
) := by
  obtain ⟨δ, hδ, hδsmall, hspacing⟩ :=
    DuffinSchaeffer.isolated_reduced_fraction_scale_of_edge DuffinSchaeffer.prop54
  have hw : Erdos792SignedLower.UniformWeightedDeviation (δ / 8) := by
    intro B w hB hBw hwB
    exact Erdos792Farey.weighted_deviation_of_spacing hδ (by linarith)
      (by simpa only [DuffinSchaeffer.spacingMass] using hspacing)
      B hB (fun b hb => (hBw b hb).1) w (fun b hb => by have := (hwB b hb).1; omega)
  exact Erdos792SignedLower.frozen_if_uniform_deviation (by positivity)
    (Erdos792SignedLower.uniform_deviation_of_weighted hw)
