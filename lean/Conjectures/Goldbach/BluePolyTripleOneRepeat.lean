import Mathlib
import Conjectures.Cuts.Taskf7c18a375028fb1ff2783f5b

/- The fiber argument follows the approach of CubicTripleCount.shift_le in
   Conjectures.Cuts.Task5f8ff67b596f0651541b8a63. Here we compare two different
   distributions. The second uses a reflected difference. -/

namespace GoldbachOneRepeat

open Finset

def matchesOf {β : Type*} [Fintype β] (f g : β → ℤ) : Finset (β × β) :=
  univ.filter fun p => f p.1 = g p.2

theorem mixed_le {β : Type*} [Fintype β] (f g : β → ℤ)
    (hdiag : (matchesOf g g).card ≤ (matchesOf f f).card) :
    (matchesOf f g).card ≤ (matchesOf f f).card := by
  classical
  let S := univ.image f ∪ univ.image g
  let fiber (h : β → ℤ) (t : ℤ) := univ.filter fun x => h x = t
  have count (h k : β → ℤ) (cover : ∀ x, h x ∈ S) :
      (matchesOf h k).card = ∑ t ∈ S, (fiber h t).card * (fiber k t).card := by
    rw [card_eq_sum_card_fiberwise (f := fun z : β × β => h z.1)
        (s := matchesOf h k) (t := S) (fun z _ => cover z.1)]
    refine sum_congr rfl fun t _ => ?_
    rw [← card_product]
    apply congrArg Finset.card
    ext z
    simp only [matchesOf, fiber, mem_product, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨a, b⟩ => ⟨b, a.symm.trans b⟩, fun ⟨a, b⟩ => ⟨a.trans b.symm, a⟩⟩
  have hf (x : β) : f x ∈ S := mem_union_left _ (mem_image_of_mem _ (mem_univ x))
  have hg (x : β) : g x ∈ S := mem_union_right _ (mem_image_of_mem _ (mem_univ x))
  have h : 2 * (matchesOf f g).card ≤ (matchesOf f f).card + (matchesOf g g).card := by
    rw [count f g hf, count f f hf, count g g hg, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun t _ => by
      simpa only [sq, mul_assoc] using two_mul_le_add_sq (fiber f t).card (fiber g t).card
  omega

/-- Holding the repeated index fixed costs at most one copy of the pair energy.
    This works for arbitrary integer weights, with repetitions allowed on both sides. -/
theorem repeated_le {α : Type*} [Fintype α] [DecidableEq α] (v : α → ℤ) :
    let w := fun x : Fin 3 → α => ∑ i, v (x i)
    let f := fun x : Fin 2 → α => ∑ i, v (x i)
    ((univ : Finset ((Fin 3 → α) × (Fin 3 → α))).filter
      (fun z => w z.1 = w z.2 ∧ z.1 0 = z.1 1)).card ≤
      (matchesOf f f).card * Fintype.card α := by
  classical
  intro w f
  let S := (univ : Finset ((Fin 3 → α) × (Fin 3 → α))).filter
    (fun z => w z.1 = w z.2 ∧ z.1 0 = z.1 1)
  let first := fun z : (Fin 3 → α) × (Fin 3 → α) => z.1 0
  have maps : ∀ z ∈ S, first z ∈ (univ : Finset α) := fun _ _ => mem_univ _
  change S.card ≤ _ * Fintype.card α
  rw [← card_univ]
  refine card_le_mul_card_image_of_maps_to maps (matchesOf f f).card ?_
  intro a _
  let g := fun u : Fin 2 → α => 2 * v a + v (u 0) - v (u 1)
  let swap : (Fin 2 → α) × (Fin 2 → α) → (Fin 2 → α) × (Fin 2 → α) :=
    fun z => (![z.1 0, z.2 1], ![z.2 0, z.1 1])
  have inv : Function.Involutive swap := by
    intro z
    apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
  have hdiag : (matchesOf g g).card ≤ (matchesOf f f).card := by
    refine card_le_card_of_injOn swap ?_ inv.injective.injOn
    intro z hz
    have he := (mem_filter.mp hz).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    dsimp only [g] at he
    simp only [f, Fin.sum_univ_two]
    change v (z.1 0) + v (z.2 1) = v (z.2 0) + v (z.1 1)
    omega
  let pack : (Fin 3 → α) × (Fin 3 → α) → (Fin 2 → α) × (Fin 2 → α) :=
    fun z => (![z.2 0, z.2 1], ![z.1 2, z.2 2])
  let unpack : (Fin 2 → α) × (Fin 2 → α) → (Fin 3 → α) × (Fin 3 → α) :=
    fun u => (![a, a, u.2 0], ![u.1 0, u.1 1, u.2 1])
  have back (z) (hz : z ∈ S.filter (fun z => first z = a)) : unpack (pack z) = z := by
    obtain ⟨hs, hx⟩ := mem_filter.mp hz
    have he := (mem_filter.mp hs).2.2
    change z.1 0 = a at hx
    apply Prod.ext
    · funext i
      fin_cases i
      · exact hx.symm
      · exact hx.symm.trans he
      · rfl
    · funext i
      fin_cases i <;> rfl
  refine le_trans ?_ (mixed_le f g hdiag)
  refine card_le_card_of_injOn pack ?_ ?_
  · intro z hz
    obtain ⟨hs, hx⟩ := mem_filter.mp hz
    obtain ⟨he, hr⟩ := (mem_filter.mp hs).2
    change z.1 0 = a at hx
    simp only [w, Fin.sum_univ_three] at he
    rw [← hr, hx] at he
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simp only [f, Fin.sum_univ_two, g]
    change v (z.2 0) + v (z.2 1) = 2 * v a + v (z.1 2) - v (z.2 2)
    omega
  · intro z hz y hy h
    exact (back z hz).symm.trans ((congrArg unpack h).trans (back y hy))

/-- The polynomial estimate only needs degree two. The other four coordinates
    may coincide with the repeated index or with one another. -/
theorem polynomial_bound (P : Polynomial ℤ) (hP : 2 ≤ P.natDegree)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℕ, A ⊆ Icc 1 M →
      let w := fun x : Fin 3 → ↥A => ∑ i, P.eval ((x i : ℕ) : ℤ)
      (((univ : Finset ((Fin 3 → ↥A) × (Fin 3 → ↥A))).filter
        (fun z => w z.1 = w z.2 ∧ z.1 0 = z.1 1)).card : ℝ) ≤
        K * (M : ℝ)^ε * (A.card : ℝ)^3 := by
  obtain ⟨K, hK, hE⟩ := Conjectures.Cuts.Taskf7c18a375028fb1ff2783f5b P hP ε hε
  refine ⟨K, hK, ?_⟩
  intro M hM A hA w
  let f := fun x : Fin 2 → ↥A => ∑ i, P.eval ((x i : ℕ) : ℤ)
  have h := repeated_le (α := ↥A) (fun a => P.eval ((a : ℕ) : ℤ))
  dsimp only at h
  rw [Fintype.card_coe] at h
  have henergy : ((matchesOf f f).card : ℝ) ≤ K * (M : ℝ)^ε * (A.card : ℝ)^2 :=
    hE M hM A hA
  calc
    _ ≤ ((matchesOf f f).card : ℝ) * A.card := by exact_mod_cast h
    _ ≤ (K * (M : ℝ)^ε * (A.card : ℝ)^2) * A.card :=
      mul_le_mul_of_nonneg_right henergy (Nat.cast_nonneg _)
    _ = _ := by ring

end GoldbachOneRepeat

theorem Conjectures.Goldbach.BluePolyTripleOneRepeat : (by
  classical
  exact
    ∀ P : Polynomial ℤ, 3 ≤ P.natDegree → ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 M →
    let wt := fun x : Fin 3 → (↥A) => ∑ i, P.eval ((x i : ℕ):ℤ)
    (((Finset.univ : Finset ((Fin 3 → (↥A)) × (Fin 3 → (↥A)))).filter (fun z => wt z.1=wt z.2 ∧ (∀ i j, z.1 i ≠ z.2 j) ∧ z.1 0=z.1 1 ∧ z.1 1≠z.1 2 ∧ Function.Injective z.2)).card:ℝ) ≤ K*(M:ℝ)^ε*(A.card:ℝ)^3) := by
  classical
  intro P hP ε hε
  obtain ⟨K, hK, h⟩ := GoldbachOneRepeat.polynomial_bound P (by omega) ε hε
  refine ⟨K, hK, ?_⟩
  intro M hM A hA wt
  refine le_trans ?_ (h M hM A hA)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro z hz
  obtain ⟨hu, he, _, hr, _⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨hu, he, hr⟩
