import CircleFixedTarget.Splits
import Conjectures.Goldbach.FrontierType2B2B3ShortStep

open Finset MeasureTheory

namespace CircleFixedTarget

private theorem short_weight_eq (n m : ℕ) :
    (b23Short n m : ℂ) =
      DyadicMixedB3ShortStep.shortCoeff n (edgeTwo n) (edgeThree n) (verifiedStepCap n) m := by
  simp only [b23Short, DyadicMixedB3ShortStep.shortCoeff, DyadicMixedB3ShortStep.Ucut,
    DyadicMixedB3ShortStep.bigStep, DyadicMixedB3ShortStep.muReal, cutoff, mu, lambda,
    verifiedStepCap, min_self, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_neg]
  refine sum_congr (by ext a; simp) fun a _ => ?_
  exact sum_congr (by ext d; simp) (fun d _ => rfl)

theorem verified_b23_short : B23Short := by
  intro e he
  obtain ⟨N, hN⟩ := DyadicMixedB3ShortStep.deepIntegral_eventually e he
  refine ⟨N, fun n hn _ => ?_⟩
  have heq : pairIntegral (wideArcs n)ᶜ n (upperCoefficient n .second lambda) (b23Short n) =
      DyadicMixedB3ShortStep.deepIntegral n (edgeTwo n) (edgeThree n) (verifiedStepCap n) := by
    unfold pairIntegral DyadicMixedB3ShortStep.deepIntegral
    apply intervalIntegral.integral_congr
    intro t _
    simp only [series, DyadicMixedB4ArcDecomposition.plainPolynomial, short_weight_eq] <;> rfl
  change ‖pairIntegral (wideArcs n)ᶜ n (upperCoefficient n .second lambda) (b23Short n)‖ ≤ e * (n : ℝ)
  rw [heq]
  exact hN n hn (edgeTwo n) (edgeThree n) (verifiedStepCap n)

theorem b23_recovery (hLong : B23Long) : Frozen.B23 :=
  b23_recovery_of_short verified_b23_short hLong

end CircleFixedTarget
