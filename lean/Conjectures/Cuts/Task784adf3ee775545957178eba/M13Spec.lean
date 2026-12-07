import Mathlib
import Main
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae
import Conjectures.Cuts.Taskc98e29c7c40440bfed306184
import Conjectures.Cuts.Task784adf3ee775545957178eba.M11S3WheelLarge30P02
import Conjectures.Cuts.Task784adf3ee775545957178eba.M12Const

noncomputable section

namespace T784G4.Spec

open Finset T784G4.Const T784.DeMoivreJensen
open scoped Polynomial

def wheelCount (w : ℕ) (t : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊t⌋₊).filter (fun n => n.Coprime w)).card

abbrev Atom (B0 : ℕ) := {a : Fin (B0 + 1) // 1 < a.val ∧ a.val.Coprime wheel}
def atomVal {B0 : ℕ} (a : Atom B0) : ℕ := a.val.val

structure SplitMap where
  bin : ℕ → ℕ
  theta : ℕ → ℝ
  h1 : ℕ → ℕ
  bin_lt : ∀ n, 41 ≤ n → n ≤ B → bin n + 1 < lenB
  theta_bounds : ∀ n, 41 ≤ n → n ≤ B → 0 ≤ theta n ∧ theta n ≤ 1
  bin_log : ∀ n, 41 ≤ n → n ≤ B →
    |(((off + bin n : ℕ) : ℝ) + theta n) - (M : ℝ) * Real.log (n : ℝ)| ≤ eps1
  h1_lt : ∀ i < lenB, h1 i < 2 ^ W1
  h1_zero : ∀ i, lenB ≤ i → h1 i = 0
  h1_spec : ∀ i < lenB,
    ((h1 i : ℝ) / (qSplit : ℝ)) =
      (∑ a : Atom B with bin (atomVal a) = i, (1 - theta (atomVal a))) +
      (∑ a : Atom B with bin (atomVal a) + 1 = i, theta (atomVal a))

def poly1 (sm : SplitMap) : ℕ[X] :=
  ∑ i ∈ range lenB, Polynomial.C (sm.h1 i) * (Polynomial.X : ℕ[X]) ^ i

def poly2 (sm : SplitMap) : ℕ[X] :=
  ∑ c ∈ range (lenB / 2 + 1), Polynomial.C (hat2 sm.h1 c) * (Polynomial.X : ℕ[X]) ^ c

def poly4 (sm : SplitMap) : ℕ[X] :=
  ∑ c ∈ range (lenB / 4 + 2), Polynomial.C (hat4 sm.h1 c) * (Polynomial.X : ℕ[X]) ^ c

def fk1 (sm : SplitMap) (k i : ℕ) : ℕ := (poly1 sm ^ k).coeff i
def fk2 (sm : SplitMap) (k i : ℕ) : ℕ := (poly2 sm ^ k).coeff i
def fk4 (sm : SplitMap) (k i : ℕ) : ℕ := (poly4 sm ^ k).coeff i

def gridU (r : ℕ) : ℕ := jMin + gStep * r
def node (j : ℕ) : ℕ := ⌊Real.exp ((j : ℝ) / (M : ℝ))⌋₊
def g (r : ℕ) : ℕ := node (gridU r)

def shortRampSum (U : ℕ) : ℝ :=
  ∑ n ∈ range (node U + 1),
    (∑ k ∈ range 8, (-1 : ℝ) ^ k / ((k : ℝ) + 1) * Real.log (n : ℝ) *
      (T784.LogSplit.atoms B ^ (k + 1)) n) *
      ramp (U : ℝ) (L : ℝ) ((M : ℝ) * Real.log (n : ℝ))

def largeRampSum (U : ℕ) : ℝ :=
  ∑ n ∈ range (node U + 1),
    T784.LogSplit.D (T784.LogSplit.rough wheel (ArithmeticFunction.moebius : T784.LogSplit.AF) *
      T784.LogSplit.largeFactors (T784.LogSplit.rough wheel (ArithmeticFunction.zeta : T784.LogSplit.AF)) B) n *
      ramp (U : ℝ) (L : ℝ) ((M : ℝ) * Real.log (n : ℝ))

theorem pb_jensen_real_upper (l : List ℝ) (hk : 1 ≤ l.length) (hl : ∀ t ∈ l, 0 ≤ t ∧ t ≤ 1)
    (S m : ℤ) (α : ℝ) (hα : 0 ≤ α ∧ α ≤ 1) :
    ∑ r ∈ Finset.range (l.length + 1), max 0 (((m : ℝ) + α) - ((S : ℝ) + r)) * pbPMF l r -
      max 0 (((m : ℝ) + α) - ((S : ℝ) + l.sum)) ≤
      (((((l.length + 1) / 2 : ℕ) * (((l.length + 1) + 1) / 2 : ℕ) : ℕ) : ℝ) / ((l.length + 1 : ℕ) : ℝ)) *
        ((1 - α) * (if 0 ≤ m - S ∧ m - S ≤ l.length then pbPMF l (m - S).toNat else 0) +
         α * (if 0 ≤ m + 1 - S ∧ m + 1 - S ≤ l.length then pbPMF l (m + 1 - S).toNat else 0)) := by
  have hl' : ∀ t ∈ (1 - α) :: l, 0 ≤ t ∧ t ≤ 1 := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht'
    · constructor <;> linarith
    · exact hl t ht'
  have hk' : 2 ≤ ((1 - α) :: l).length := by simp; omega
  have hup := pb_jensen_single_bin_upper ((1 - α) :: l) hk' hl' S (m + 1)
  have hgt : ∀ (ls : List ℝ) (k : ℕ), ls.length < k → pbPMF ls k = 0 := by
    intro ls
    induction ls with
    | nil => intro k hk; simp only [List.length_nil] at hk; simp [pbPMF, Nat.ne_of_gt hk]
    | cons u us ihu =>
      intro k hk
      simp only [List.length_cons] at hk
      simp only [pbPMF]
      have hk0 : k ≠ 0 := by omega
      rw [ite_eq_right hk0, ihu k (by omega), ihu (k - 1) (by omega)]
      ring
  have hmean : (((m + 1 : ℤ) : ℝ) - ((S : ℝ) + ((1 - α) :: l).sum)) =
      ((m : ℝ) + α) - ((S : ℝ) + l.sum) := by
    simp only [Int.cast_add, Int.cast_one, List.sum_cons]
    ring
  have hsum :
      ∑ r ∈ Finset.range (((1 - α) :: l).length + 1),
        max 0 (((m + 1 : ℤ) : ℝ) - ((S : ℝ) + r)) * pbPMF ((1 - α) :: l) r =
      ∑ r ∈ Finset.range (l.length + 1),
        max 0 (((m : ℝ) + α) - ((S : ℝ) + r)) * pbPMF l r := by
    simp only [List.length_cons, pbPMF]
    have hsplit : ∀ r : ℕ,
        max 0 (((m + 1 : ℤ) : ℝ) - ((S : ℝ) + r)) *
          ((1 - (1 - α)) * pbPMF l r + (if r = 0 then 0 else (1 - α) * pbPMF l (r - 1))) =
        α * max 0 (((m : ℝ) + 1) - ((S : ℝ) + r)) * pbPMF l r +
        (1 - α) * (if r = 0 then 0 else max 0 (((m : ℝ) + 1) - ((S : ℝ) + r)) * pbPMF l (r - 1)) := by
      intro r
      push_cast
      split_ifs <;> ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    have h0 : ∑ r ∈ Finset.range (l.length + 1 + 1),
        α * max 0 (((m : ℝ) + 1) - ((S : ℝ) + r)) * pbPMF l r =
        ∑ r ∈ Finset.range (l.length + 1),
          α * max 0 (((m : ℝ) + 1) - ((S : ℝ) + r)) * pbPMF l r := by
      rw [Finset.sum_range_succ, hgt l (l.length + 1) (by omega), mul_zero, add_zero]
    have h1 : ∑ r ∈ Finset.range (l.length + 1 + 1),
        (1 - α) * (if r = 0 then 0 else max 0 (((m : ℝ) + 1) - ((S : ℝ) + r)) * pbPMF l (r - 1)) =
        ∑ r ∈ Finset.range (l.length + 1),
          (1 - α) * max 0 ((m : ℝ) - ((S : ℝ) + r)) * pbPMF l r := by
      rw [Finset.sum_range_succ']
      simp only [ite_true, mul_zero, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ite_false, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun r _ => ?_
      have heq : (m : ℝ) + 1 - ((S : ℝ) + ((r + 1 : ℕ) : ℝ)) = (m : ℝ) - ((S : ℝ) + (r : ℝ)) := by
        push_cast; ring
      rw [heq]; ring
    rw [h0, h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hcomb : α * max 0 (((m : ℝ) + 1) - ((S : ℝ) + r)) + (1 - α) * max 0 ((m : ℝ) - ((S : ℝ) + r)) =
        max 0 (((m : ℝ) + α) - ((S : ℝ) + r)) := by
      have hInt : (S : ℤ) + (r : ℤ) ≤ m ∨ m + 1 ≤ (S : ℤ) + (r : ℤ) := by omega
      rcases hInt with hle | hge
      · have hleR : (S : ℝ) + (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hle
        rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
        ring
      · have hgeR : (m : ℝ) + 1 ≤ (S : ℝ) + (r : ℝ) := by exact_mod_cast hge
        rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
        ring
    linarith [congrArg (· * pbPMF l r) hcomb]
  have hpmf :
      (if 0 ≤ (m + 1) - S ∧ (m + 1) - S ≤ ((1 - α) :: l).length then pbPMF ((1 - α) :: l) ((m + 1) - S).toNat else 0) =
      (1 - α) * (if 0 ≤ m - S ∧ m - S ≤ l.length then pbPMF l (m - S).toNat else 0) +
      α * (if 0 ≤ m + 1 - S ∧ m + 1 - S ≤ l.length then pbPMF l (m + 1 - S).toNat else 0) := by
    simp only [List.length_cons]
    by_cases hA : 0 ≤ m + 1 - S ∧ m + 1 - S ≤ (l.length : ℤ) + 1
    · rw [ite_eq_left (by omega)]
      simp only [pbPMF]
      have h1a : 1 - (1 - α) = α := by ring
      rw [h1a]
      by_cases h0 : (m + 1 - S).toNat = 0
      · have hm1 : m + 1 - S = 0 := by omega
        rw [ite_eq_left h0, ite_eq_right (by omega), ite_eq_left (by omega)]
        simp [hm1]
      · rw [ite_eq_right h0]
        have hsub : (m + 1 - S).toNat - 1 = (m - S).toNat := by omega
        rw [hsub, ite_eq_left (by omega)]
        by_cases htop : m + 1 - S ≤ l.length
        · rw [ite_eq_left (by omega)]; ring
        · rw [ite_eq_right (by omega), hgt l (m + 1 - S).toNat (by omega)]; ring
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; ring
  rw [hmean, hsum, hpmf] at hup
  simpa only [List.length_cons] using hup

end T784G4.Spec

end
