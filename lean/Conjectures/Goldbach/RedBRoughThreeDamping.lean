import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.RedBRoughThreeDamping : (by
  classical
  exact
    (∀ T : ℕ → ℝ, (∀ j, 1 ≤ j → j ≤ 4 → 0 ≤ T j) → T 1 = 0 →
    let G := fun t : ℝ => ∑ j ∈ Finset.Icc 1 4, T j*(-t)^j
    let M := ∑ j ∈ Finset.Icc 1 4, T j
    135*G (1/3)-54*G (2/3)+10*G 1 = M ∧ M/199 ≤ max |G (1/3)| (max |G (2/3)| |G 1|)) ∧
    (∃ T : ℕ → ℝ, T 1=0 ∧ T 2=139 ∧ T 3=396 ∧ T 4=261 ∧
    let G := fun t : ℝ => ∑ j ∈ Finset.Icc 1 4, T j*(-t)^j
    G (1/3)=4 ∧ G (2/3) = -4 ∧ G 1=4)) := by
  classical
  have sum4 (f : ℕ → ℝ) :
      (∑ j ∈ Finset.Icc 1 4, f j) = f 1 + (f 2 + (f 3 + f 4)) := by
    rw [show Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) from by decide]
    norm_num
  constructor
  · intro T _ h1 G M
    have hid : 135 * G (1 / 3) - 54 * G (2 / 3) + 10 * G 1 = M := by
      dsimp only [G, M]
      simp only [sum4, h1]
      ring
    refine ⟨hid, ?_⟩
    let B := max |G (1 / 3)| (max |G (2 / 3)| |G 1|)
    have ha : G (1 / 3) ≤ B := (le_abs_self _).trans (le_max_left _ _)
    have hb : -G (2 / 3) ≤ B :=
      (neg_le_abs _).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hc : G 1 ≤ B :=
      (le_abs_self _).trans ((le_max_right _ _).trans (le_max_right _ _))
    change M / 199 ≤ B
    linarith only [hid, ha, hb, hc]
  · refine ⟨fun j => if j = 2 then 139 else if j = 3 then 396 else
                       if j = 4 then 261 else 0, ?_⟩
    norm_num [sum4]
