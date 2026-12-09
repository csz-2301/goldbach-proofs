import Mathlib
import Conjectures.Goldbach.RoughFifthBridge
import Conjectures.Goldbach.RoughFifthMass

/-!
# RedMissCentralRoughSemiprimes (claimed round 63)

Chen-type lower bound in the central rough window: for all sufficiently
large even n, the number of witnesses
  p prime with n−p prime, or n−p a central fifth-root-rough semiprime
  (n/3 < p < 2n/3, both factors of n−p exceed n^(1/5), counted with
  multiplicity in squares)
is at least (1233/625)·Θ(n), where Θ is half the singular series times
n/log²n.

Assembly map (the proof decomposes into the following pieces):
  1. RoughFifthBridge (verified): the exact identity
     2·#{p ∈ C : n−p prime} = |C| − Σ_{p∈C} λ(n−p) − 2·#{p ∈ C : Ω(n−p)=3}
     where C is the central rough candidate set.
  2. RoughFifthMass (verified): the Suzuki linear-sieve lower bound for
     the sifted count |C| (dimension one, main term Θ, error o(Θ)).
  3. Liouville-sum control: Σ_{p∈C} λ(n−p) = o(Θ) — the signed sum
     over central rough complements (requires the Type I/II estimates
     in the switching region).
  4. Ω=3 count control: #{p ∈ C : Ω(n−p)=3} = o(Θ) — bounded by the
     two open central semiprime cap tasks.
  5. Semiprime count: #{p : n−p semiprime, central rough} ≥ c·Θ —
     from the Buchstab switching on the rough side.

The witnesses count = prime complements + semiprime complements; the
target 1.9728·Θ is the Chen constant with the central-rough restriction.
-/

theorem Conjectures.Goldbach.RedMissCentralRoughSemiprimes : (by
  classical
  exact
    let twin : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1
    let Θ := fun n : ℕ => twin * (∏ p ∈ n.primeFactors.filter (fun p => 2 < p),
      ((p : ℝ)-1)/((p : ℝ)-2)) * (n : ℝ)/(Real.log (n : ℝ))^2
    let witnesses := fun n : ℕ => (Finset.range n).filter (fun p =>
      p.Prime ∧ ((n-p).Prime ∨
        (n < 3*p ∧ 3*p < 2*n ∧ 1 < n-p ∧ n < (n-p).minFac^5 ∧
          ArithmeticFunction.cardFactors (n-p) = 2)))
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ N₀, Even n →
      (1233/625 : ℝ) * Θ n ≤ ((witnesses n).card : ℝ)) := by
  sorry
