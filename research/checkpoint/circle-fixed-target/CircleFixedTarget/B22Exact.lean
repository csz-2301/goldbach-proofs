import CircleFixedTarget.Splits
import Conjectures.Goldbach.B22FixedTargetReduction

open Finset
open GoldbachTransitionSquare
open Conjectures.Goldbach.B22FixedTargetReduction_aux

namespace CircleFixedTarget

noncomputable section

open scoped Classical

def exactB22Part (n : ℕ) (p : ℕ → ℕ → Prop) : ℂ :=
  ∑ a ∈ Icc 1 n, ∑ x ∈ Icc 1 (n / a),
    ∑ b ∈ Icc 1 n, ∑ y ∈ Icc 1 (n / b),
      if a * x + b * y = n ∧ p a b then
        (primePairWeight n a x : ℂ) * (primePairWeight n b y : ℂ)
      else 0

def balancedPair (n a b : ℕ) : Prop :=
  (max a b : ℝ) ≤ Real.exp ((1 + Real.log n) ^ (3 / 50 : ℝ)) * (min a b : ℝ)

theorem exactB22Part_split_within (n : ℕ) (region pilot : ℕ → ℕ → Prop) :
    exactB22Part n (fun a b => region a b ∧ pilot a b) +
      exactB22Part n (fun a b => region a b ∧ ¬ pilot a b) = exactB22Part n region := by
  unfold exactB22Part
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : a * x + b * y = n <;> by_cases hR : region a b <;>
    by_cases hP : pilot a b <;> simp [h, hR, hP]

theorem exactB22Part_split (n : ℕ) (p : ℕ → ℕ → Prop) :
    exactB22Part n p + exactB22Part n (fun a b => ¬ p a b) = fixedTarget n := by
  calc
    _ = exactB22Part n (fun _ _ => True) := by
      simpa only [true_and] using exactB22Part_split_within n (fun _ _ => True) p
    _ = fixedTarget n := by rw [fixedTarget_eq_prime_pairs]; simp [exactB22Part]

/-- The correction for replacing the exterior by the exact additive coefficient is explicit. -/
theorem b22_recovery_from_exact
    (hCentral : Saving centralArcValue)
    (hBalanced : Saving (fun n => exactB22Part n (balancedPair n)))
    (hSeparated : Saving (fun n => exactB22Part n (fun a b => ¬ balancedPair n a b))) :
    Frozen.B22 := by
  change smallEven fullValue
  apply (frozen_iff_fixed_target_of_central_saving hCentral).mpr
  exact Saving.add hBalanced hSeparated (fun n _ => exactB22Part_split n (balancedPair n))

/-- The pilot and its residual may be budgeted within the balanced part of the exact sum. -/
theorem b22_recovery_from_exact_pilot (pilot : ℕ → ℕ → ℕ → Prop)
    (hCentral : Saving centralArcValue)
    (hPilot : Saving (fun n => exactB22Part n (fun a b => balancedPair n a b ∧ pilot n a b)))
    (hRest : Saving (fun n => exactB22Part n (fun a b => balancedPair n a b ∧ ¬ pilot n a b)))
    (hSeparated : Saving (fun n => exactB22Part n (fun a b => ¬ balancedPair n a b))) :
    Frozen.B22 := by
  refine b22_recovery_from_exact hCentral (Saving.add hPilot hRest ?_) hSeparated
  exact fun n _ => exactB22Part_split_within n (balancedPair n) (pilot n)

end

end CircleFixedTarget
