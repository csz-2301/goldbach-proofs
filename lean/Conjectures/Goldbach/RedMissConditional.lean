import Mathlib
import Conjectures.Goldbach.RoughFifthBridge
import Conjectures.Goldbach.RoughFifthMass
import Conjectures.Goldbach.BlueRoughFifthExplicitMass
import Conjectures.Goldbach.RedMissAssembly

/-!
# Conditional reduction for the central-rough Chen lower bound (round 69)

Empirical findings (redmiss_decompose.py, redmiss_trend.py, N up to 10^7):
  * |C|/Theta -> ~1.85, (A3+A4)/Theta -> ~0.21 (decaying like (loglog)^2/log),
  * A1+A2 (central only) -> ~1.64 < 1.9728: the round-63 assembly map is
    INSUFFICIENT for the frozen constant 1233/625.
  * The frozen target needs the full-range prime complements G(n) >= 1.33*Theta,
    i.e. 58% of the Hardy-Littlewood main term -- binary Goldbach strength
    (parity barrier).

ACHIEVABLE THEOREM (this file, machine-verified reduction):
  If the Omega-cap holds -- #{p in C : Omega(n-p) in {3,4}} = o(Theta) --
  then witnesses_central(n) >= (2*(4/3)*log(3/2) - eps)*Theta(n),
  where witnesses_central = prime complements in C + central rough semiprime
  complements.  The constant 2*(4/3)*log(3/2) = 1.0812... comes from
  BlueRoughFifthExplicitMass (Suzuki linear sieve, verified module).
-/

namespace Conjectures.Goldbach.RedMissConditional

open ArithmeticFunction

/-- Singular factor of n (odd prime factors). -/
noncomputable def D (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

/-- The central rough candidate set C (same filter as the verified mass
theorem's let-bound C). -/
def Cset (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter
    (fun p => p.Prime ∧ n < 3 * p ∧ 3 * p < 2 * n ∧ 1 < n - p ∧
      n < (n - p).minFac ^ 5)

/-- The Omega<=2 part of C (prime complements + rough semiprime complements). -/
def C2 (n : ℕ) : Finset ℕ :=
  (Cset n).filter
    (fun p => ArithmeticFunction.cardFactors (n - p) ≤ 2)

/-- The Omega=3 part of C. -/
def C3 (n : ℕ) : Finset ℕ :=
  (Cset n).filter
    (fun p => ArithmeticFunction.cardFactors (n - p) = 3)

/-- The Omega=4 part of C. -/
def C4 (n : ℕ) : Finset ℕ :=
  (Cset n).filter
    (fun p => ArithmeticFunction.cardFactors (n - p) = 4)

/-- The central-rough witness set: prime complements inside C plus central
rough semiprime complements (Omega = 2). -/
def witnesses_central (n : ℕ) : Finset ℕ :=
  C2 n

/-- The Omega>=3 part inside C (the cap set). -/
def omegaCap (n : ℕ) : Finset ℕ :=
  C3 n ∪ C4 n

theorem witnesses_central_eq (n : ℕ) :
    witnesses_central n = C2 n := rfl

/-- Additive partition: witnesses + Omega3 + Omega4 = |C| (no subtraction). -/
theorem witnesses_partition (n : ℕ) :
    (witnesses_central n).card + (C3 n).card + (C4 n).card = (Cset n).card := by
  have h : Cset n = C2 n ∪ C3 n ∪ C4 n := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, C2, C3, C4]
    by_cases hC : p ∈ Cset n
    · have hC' := hC
      simp only [Finset.mem_filter, Finset.mem_range, Cset] at hC'
      obtain ⟨hpr, hpp, hn3p, h3p2n, h1, hmin⟩ := hC'
      have hΩ1 : 1 ≤ ArithmeticFunction.cardFactors (n - p) :=
        ArithmeticFunction.cardFactors_pos_iff_one_lt.2 h1
      have hΩ4 : ArithmeticFunction.cardFactors (n - p) ≤ 4 :=
        Conjectures.Goldbach.RoughFifthBridge_aux.cardFactors_le_four (n - p) n
          h1 (by omega) hmin
      constructor
      · by_cases h2 : ArithmeticFunction.cardFactors (n - p) ≤ 2
        · exact fun _ => Or.inl (Or.inl (And.intro hC h2))
        · by_cases h3 : ArithmeticFunction.cardFactors (n - p) = 3
          · exact fun _ => Or.inl (Or.inr (And.intro hC h3))
          · have hΩeq4 : ArithmeticFunction.cardFactors (n - p) = 4 := by omega
            exact fun _ => Or.inr (And.intro hC hΩeq4)
      · rintro u
        exact Or.elim u (fun h => Or.elim h (fun h => h.1) (fun h => h.1))
          (fun u => u.1)
    · exact ⟨fun h => absurd h hC, fun h => absurd h (by tauto)⟩
  rw [witnesses_central_eq, h]
  have hdisj23 : (C2 n ∩ C3 n) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr (fun p hp => by
      simp only [Finset.mem_inter, Finset.mem_filter, C2, C3, Cset] at hp
      omega)
  have hdisj4 : ((C2 n ∪ C3 n) ∩ C4 n) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr (fun p hp => by
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_filter, C2, C3,
        C4, Cset] at hp
      obtain ⟨u, h4⟩ := hp
      rcases u with (h | h)
      · omega
      · omega)
  have h1 := Finset.card_union_add_card_inter (C2 n ∪ C3 n) (C4 n)
  rw [hdisj4, Finset.card_empty] at h1
  have h2 := Finset.card_union_add_card_inter (C2 n) (C3 n)
  rw [hdisj23, Finset.card_empty] at h2
  nlinarith [h1, h2]

/-- The cap set is the union of the Omega=3 and Omega=4 parts (disjoint). -/
theorem omegaCap_eq_union (n : ℕ) : omegaCap n = C3 n ∪ C4 n := rfl

theorem omegaCap_card_eq (n : ℕ) :
    (omegaCap n).card = (C3 n).card + (C4 n).card := by
  rw [omegaCap_eq_union]
  have hdisj : (C3 n ∩ C4 n) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr (fun p hp => by
      simp only [Finset.mem_inter, Finset.mem_filter, C3, C4, Cset] at hp
      omega)
  have h := Finset.card_union_add_card_inter (C3 n) (C4 n)
  rw [hdisj, Finset.card_empty] at h
  nlinarith [h]

/-- The conditional reduction: the Omega-cap conjecture (o(Theta) control of
Omega=3,4 counts inside C) implies the central-rough Chen lower bound with
constant 2*(4/3)*log(3/2) = 1.0812... -/
theorem central_lower_bound_of_omega_cap :
    (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → Even n →
      ((omegaCap n).card : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤
        ε * ((2 : ℝ) * (∏' p : ℕ, if p.Prime ∧ 2 < p then
          1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * D n) * (n : ℝ)) →
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → Even n →
      (2 * (4 / 3 : ℝ) * Real.log (3 / 2) - ε) *
        ((∏' p : ℕ, if p.Prime ∧ 2 < p then
          1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * D n) * (n : ℝ) ≤
        ((witnesses_central n).card : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
  intro hcap ε hε
  have hmass := Conjectures.Goldbach.BlueRoughFifthExplicitMass
    (ε := (ε / 4)) (by linarith)
  obtain ⟨N₁, hN₁, hmass⟩ := hmass
  have hcap' := hcap (ε / 4) (by linarith)
  obtain ⟨N₂, hN₂⟩ := hcap'
  refine ⟨max N₁ N₂, fun n hn hne => ?_⟩
  have h1 := hmass n (le_trans (le_max_left _ _) hn) hne
  have h2 := hN₂ n (le_trans (le_max_right _ _) hn) hne
  have hpart : (((witnesses_central n).card : ℝ) + ((C3 n).card : ℝ) +
      ((C4 n).card : ℝ)) = ((Cset n).card : ℝ) := by
    exact_mod_cast witnesses_partition n
  have hL : (0 : ℝ) < (Real.log (n : ℝ)) ^ 2 := by
    have hn4 : (4 : ℕ) ≤ n := by omega
    have h1n' : (1 : ℕ) < n := by omega
    have h1n : (1 : ℝ) < (n : ℝ) := by exact_mod_cast h1n'
    exact sq_pos_of_ne_zero (Real.log_pos h1n).ne'
  have h1' : ((4 / 3 : ℝ) * Real.log (3 / 2) - ε / 4) *
      ((2 : ℝ) * (∏' p : ℕ, if p.Prime ∧ 2 < p then
        1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * D n) * (n : ℝ) ≤
      ((Cset n).card : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
    have hmassC := hmass n (le_trans (le_max_left _ _) hn) hne
    field_simp at hmassC
    field_simp
    exact (div_le_iff₀ hL).mp hmassC
  have h2' : ((omegaCap n).card : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤
      (ε / 4) * ((2 : ℝ) * (∏' p : ℕ, if p.Prime ∧ 2 < p then
        1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * D n) * (n : ℝ) := h2
  have hUC : ((omegaCap n).card : ℝ) =
      ((C3 n).card : ℝ) + ((C4 n).card : ℝ) := by
    exact_mod_cast omegaCap_card_eq n
  have hpartL : (((witnesses_central n).card : ℝ) + ((C3 n).card : ℝ) +
      ((C4 n).card : ℝ)) * (Real.log (n : ℝ)) ^ 2 =
      ((Cset n).card : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
    rw [hpart]
  have hUCL : ((omegaCap n).card : ℝ) * (Real.log (n : ℝ)) ^ 2 =
      (((C3 n).card : ℝ) + ((C4 n).card : ℝ)) * (Real.log (n : ℝ)) ^ 2 := by
    rw [hUC]
  nlinarith [hpartL, hUCL, h1', h2', hε]

end Conjectures.Goldbach.RedMissConditional
