import Conjectures.Erdos.P1144.Erdos1144DeskBridge
import Conjectures.Erdos.P1144.Part08

open Filter MeasureTheory
open scoped Topology Classical

namespace Erdos1144Desk

private theorem public_sign_eq (w : ℕ → Bool) (m : ℕ) :
    Erdos.Problem1144.f w m = randomValue w m := by
  unfold Erdos.Problem1144.f Erdos.Problem1144.sfKernel randomValue
  rw [Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro p _
  change (if m.factorization p % 2 = 1 then Erdos.Problem1144.eps w p else 1) =
    Erdos.Problem1144.eps w p ^ m.factorization p
  rw [pow_eq_pow_mod _ (Erdos.Problem1144.eps_sq w p)]
  have hh : m.factorization p % 2 = 0 ∨ m.factorization p % 2 = 1 := by omega
  rcases hh with hh | hh <;> simp [hh]

/-- The published theorem implies the exact frozen target on the desk. -/
theorem from_public_theorem (h : Erdos.Problem1144.Erdos1144) :
    (letI := Classical.propDecidable;
     let f (S : Finset ℕ) (m : ℕ) : ℝ :=
       ∏ p ∈ m.primeFactors, (if p ∈ S then (-1 : ℝ) else 1) ^ (m.factorization p);
     let partialSum (S : Finset ℕ) (n : ℕ) := ∑ m ∈ Finset.Icc 1 n, f S m;
     ∀ B M : ℕ, Tendsto (fun X : ℕ =>
       let Ω := (Finset.range (X+1)).powerset;
       ((Ω.filter (fun S => ∃ n ∈ Finset.Icc (max 1 M) X,
         (B : ℝ) * Real.sqrt n < partialSum S n)).card : ℝ) / Ω.card) atTop (𝓝 1)) := by
  have hEq (w : ℕ → Bool) (k : ℕ) : Erdos.Problem1144.normSum w k =
      randomPartial w (k+1) / Real.sqrt ((k+1 : ℕ) : ℝ) := by
    simp only [Erdos.Problem1144.normSum, Erdos.Problem1144.S, randomPartial, public_sign_eq]
  change ∀ᵐ w ∂μ, ∀ A : ℝ, ∃ᶠ k : ℕ in atTop, A ≤ Erdos.Problem1144.normSum w k at h
  simp only [hEq] at h
  dsimp only
  intro B M
  convert deskFromUnbounded h B M using 1
  funext X
  congr 1

end Erdos1144Desk

