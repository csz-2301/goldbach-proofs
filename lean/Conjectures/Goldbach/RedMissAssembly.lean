import Mathlib
import Conjectures.Goldbach.RoughFifthBridge
import Conjectures.Goldbach.RoughFifthMass

/-!
# Assembly for RedMissCentralRoughSemiprimes (round 67 attack)

witnesses(n) = #{p < n : p prime ∧ (n−p prime ∨ central rough semiprime)}
C(n) = {p < n : p prime ∧ n < 3p ∧ 3p < 2n ∧ 1 < n−p ∧ n < minFac(n−p)^5}

A_k = #{p ∈ C(n) : Ω(n−p) = k}  (k ≤ 4 since minFac > n^(1/5))

witnesses(n) ≥ A₁ + A₂            (set containment; A₂ = central rough semiprimes)
A₁ + A₂ = |C| − A₃ − A₄         (partition of C)
|C| ≥ c·n/log²n                  (RoughFifthMass, verified module)

Remaining pieces (attacked in later rounds):
  L1: A₃ + A₄ = o(n/log²n)  (rough 3-4-almost-prime upper bound)
  L2: or Liouville route: Σ_{p∈C} λ(n−p) = o(Θ) (Chowla-type)

With L1: witnesses ≥ (c − o(1))·n/log²n — absolute-constant theorem.
The singular-scaling target (1.9728·Θ) needs Chen's switching on top.
-/

namespace Conjectures.Goldbach.RedMissAssembly

open ArithmeticFunction

/-- The witness set contains every p in C whose complement has at most two
prime factors (Ω ≤ 2): prime complements (Ω=1) and central rough semiprime
complements (Ω=2). -/
theorem witnesses_ge_A1_A2 (n : ℕ) :
    ((Finset.range n).filter
        (fun p => p.Prime ∧ ((n - p).Prime ∨
          (n < 3 * p ∧ 3 * p < 2 * n ∧ 1 < n - p ∧ n < (n - p).minFac ^ 5 ∧
            ArithmeticFunction.cardFactors (n - p) = 2)))).card ≥
      ((Finset.range n).filter
        (fun p => p.Prime ∧ n < 3 * p ∧ 3 * p < 2 * n ∧ 1 < n - p ∧
          n < (n - p).minFac ^ 5 ∧
          ArithmeticFunction.cardFactors (n - p) ≤ 2)).card := by
  refine Finset.card_mono ?_
  intro p hp
  have hfp : p ∈ Finset.range n ∧ p.Prime ∧ n < 3 * p ∧ 3 * p < 2 * n ∧ 1 < n - p ∧
      n < (n - p).minFac ^ 5 ∧
      ArithmeticFunction.cardFactors (n - p) ≤ 2 :=
    Finset.mem_filter.mp hp
  have hpp : p.Prime := hfp.2.1
  have hw : n < 3 * p := hfp.2.2.1
  have h3 : 3 * p < 2 * n := hfp.2.2.2.1
  have h1 : 1 < n - p := hfp.2.2.2.2.1
  have hmin : n < (n - p).minFac ^ 5 := hfp.2.2.2.2.2.1
  have hcard : ArithmeticFunction.cardFactors (n - p) ≤ 2 := hfp.2.2.2.2.2.2
  have hpos : 1 ≤ ArithmeticFunction.cardFactors (n - p) :=
    ArithmeticFunction.cardFactors_pos_iff_one_lt.2 h1
  have hc : ArithmeticFunction.cardFactors (n - p) = 1 ∨
      ArithmeticFunction.cardFactors (n - p) = 2 := by omega
  rcases hc with h1' | h2'
  · exact Finset.mem_filter.mpr ⟨hfp.1, ⟨hpp, Or.inl (ArithmeticFunction.cardFactors_eq_one_iff_prime.mp h1')⟩⟩
  · exact Finset.mem_filter.mpr ⟨hfp.1, ⟨hpp, Or.inr ⟨hw, h3, h1, hmin, h2'⟩⟩⟩

/-- The A₁+A₂ part of C is all of C minus the Ω=3 and Ω=4 parts. -/
theorem A1_A2_eq_card_sub (n : ℕ) :
    ((Finset.range n).filter
        (fun p => p.Prime ∧ n < 3 * p ∧ 3 * p < 2 * n ∧ 1 < n - p ∧
          n < (n - p).minFac ^ 5 ∧
          ArithmeticFunction.cardFactors (n - p) ≤ 2)).card =
      ((Finset.range n).filter
        (fun p => p.Prime ∧ n < 3 * p ∧ 3 * p < 2 * n ∧ 1 < n - p ∧
          n < (n - p).minFac ^ 5)).card -
      ((Finset.range n).filter
        (fun p => p.Prime ∧ n < 3 * p ∧ 3 * p < 2 * n ∧ 1 < n - p ∧
          n < (n - p).minFac ^ 5 ∧
          ArithmeticFunction.cardFactors (n - p) = 3)).card -
      ((Finset.range n).filter
        (fun p => p.Prime ∧ n < 3 * p ∧ 3 * p < 2 * n ∧ 1 < n - p ∧
          n < (n - p).minFac ^ 5 ∧
          ArithmeticFunction.cardFactors (n - p) = 4)).card := by
  set S : Finset ℕ := (Finset.range n).filter
    (fun p => p.Prime ∧ n < 3 * p ∧ 3 * p < 2 * n ∧ 1 < n - p ∧
      n < (n - p).minFac ^ 5) with hS
  set S1 : Finset ℕ := (Finset.range n).filter
    (fun p => p.Prime ∧ n < 3 * p ∧ 3 * p < 2 * n ∧ 1 < n - p ∧
      n < (n - p).minFac ^ 5 ∧ ArithmeticFunction.cardFactors (n - p) ≤ 2) with hS1
  set S3 : Finset ℕ := (Finset.range n).filter
    (fun p => p.Prime ∧ n < 3 * p ∧ 3 * p < 2 * n ∧ 1 < n - p ∧
      n < (n - p).minFac ^ 5 ∧ ArithmeticFunction.cardFactors (n - p) = 3) with hS3
  set S4 : Finset ℕ := (Finset.range n).filter
    (fun p => p.Prime ∧ n < 3 * p ∧ 3 * p < 2 * n ∧ 1 < n - p ∧
      n < (n - p).minFac ^ 5 ∧ ArithmeticFunction.cardFactors (n - p) = 4) with hS4
  have hS34 : S3 ∩ S4 = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr ?_
    intro p hp
    obtain ⟨h3, h4⟩ := Finset.mem_inter.mp hp
    rw [hS3] at h3
    rw [hS4] at h4
    simp only [Finset.mem_filter] at h3 h4
    omega
  have hS1S34 : S1 ∩ (S3 ∪ S4) = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr ?_
    intro p hp
    obtain ⟨h1, h34⟩ := Finset.mem_inter.mp hp
    rcases Finset.mem_union.mp h34 with h3 | h4
    · rw [hS1] at h1
      rw [hS3] at h3
      simp only [Finset.mem_filter] at h1 h3
      omega
    · rw [hS1] at h1
      rw [hS4] at h4
      simp only [Finset.mem_filter] at h1 h4
      omega
  have hsplit : S = S1 ∪ (S3 ∪ S4) := by
    ext p
    simp only [Finset.mem_union, hS, hS1, hS3, hS4]
    constructor
    · intro h
      obtain ⟨hrange, ⟨hpp, hw, h3, h1, hmin⟩⟩ := Finset.mem_filter.mp h
      have h4 : ArithmeticFunction.cardFactors (n - p) ≤ 4 :=
        Conjectures.Goldbach.RoughFifthBridge_aux.cardFactors_le_four (n - p) n
          h1 (by omega) hmin
      have hsplit' : ArithmeticFunction.cardFactors (n - p) ≤ 2 ∨
          ArithmeticFunction.cardFactors (n - p) = 3 ∨
          ArithmeticFunction.cardFactors (n - p) = 4 := by omega
      rcases hsplit' with hs | hs | hs
      · exact Or.inl (Finset.mem_filter.mpr
          ⟨hrange, ⟨hpp, hw, h3, h1, hmin, hs⟩⟩)
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr
          ⟨hrange, ⟨hpp, hw, h3, h1, hmin, hs⟩⟩))
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr
          ⟨hrange, ⟨hpp, hw, h3, h1, hmin, hs⟩⟩))
    · intro h
      rcases h with h | h
      · obtain ⟨hr, h1f⟩ := Finset.mem_filter.mp h
        obtain ⟨hpp, hw, h3, h1, hmin, _⟩ := h1f
        exact Finset.mem_filter.mpr ⟨hr, ⟨hpp, hw, h3, h1, hmin⟩⟩
      · rcases h with h3 | h4
        · obtain ⟨hr, h3f⟩ := Finset.mem_filter.mp h3
          obtain ⟨hpp, hw, h3', h1, hmin, _⟩ := h3f
          exact Finset.mem_filter.mpr ⟨hr, ⟨hpp, hw, h3', h1, hmin⟩⟩
        · obtain ⟨hr, h4f⟩ := Finset.mem_filter.mp h4
          obtain ⟨hpp, hw, h3', h1, hmin, _⟩ := h4f
          exact Finset.mem_filter.mpr ⟨hr, ⟨hpp, hw, h3', h1, hmin⟩⟩
  have hkey : S1.card = S.card - S3.card - S4.card := by
    have hA : S.card + (S1 ∩ (S3 ∪ S4)).card = S1.card + (S3 ∪ S4).card := by
      rw [hsplit]
      exact Finset.card_union_add_card_inter S1 (S3 ∪ S4)
    have hB : (S3 ∪ S4).card + (S3 ∩ S4).card = S3.card + S4.card :=
      Finset.card_union_add_card_inter S3 S4
    rw [hS1S34] at hA
    rw [hS34] at hB
    rw [Finset.card_empty] at hA hB
    simp only [add_zero] at hA hB
    omega
  rw [hS, hS1, hS3, hS4] at hkey
  exact hkey

end Conjectures.Goldbach.RedMissAssembly
