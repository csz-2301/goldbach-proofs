import Mathlib
import Conjectures.Goldbach.BlueType2B2NearPrimeArcCancellation

/-!
# Intermediate prime gaps for the large-prime rows of the (2,2) task

The theorem `BNA.main` of the verified module `Conjectures.Goldbach.BlueType2B2NearPrimeArcCancellation`
gives the bound `K (2D+1) n^(19/32)` for every `D`, with no restriction on the size of `D`.
The frozen statement of that module only exposed it for `D <= n^(3/8)`; the same estimate
therefore holds on the range `D <= n^(2/5)` asked here.
-/

theorem Conjectures.Goldbach.Type2B22IntermediatePrimeGap : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let U := fun n : ℕ => ⌊(n : ℝ)^(1/16 : ℝ)⌋₊
    let L := fun n : ℕ => ⌊(n : ℝ)^(1/4 : ℝ)⌋₊
    let B := fun n : ℕ => ⌊(n : ℝ)^(1/3 : ℝ)⌋₊
    let H : ℕ → ℕ := fun n => 256 * B n * (Nat.log 2 (n+2))^2
    let wide := fun n : ℕ => {t : ℝ | ∃ q a : ℕ,
      1 ≤ q ∧ q ≤ B n ∧ a ≤ q ∧ Nat.Coprime a q ∧
        |t-(a : ℝ)/q| ≤ (H n : ℝ)/((q : ℝ)*n)}
    let P := fun n : ℕ => (Finset.range (n+1)).filter (fun p => n.sqrt < p ∧ Nat.Prime p)
    let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ)
    let C := fun n p a : ℕ =>
      if L n < a ∧ U n < p ∧ a*p ≤ n
      then (((∑ d ∈ a.divisors.filter (fun d => U n < d), μ d) * Real.log p : ℝ) : ℂ)
      else 0
    let R := fun n p : ℕ => fun t : ℝ =>
      ∑ a ∈ Finset.range (B n+1), C n p a * e ((a : ℝ)*p*t)
    ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, 64 ≤ N₀ ∧ ∀ n ≥ N₀, Even n →
      ∀ D : ℕ, 1 ≤ D → D ≤ ⌊(n : ℝ)^(2/5 : ℝ)⌋₊ →
        let A := ((P n).product (P n)).filter (fun pq : ℕ × ℕ =>
          pq.1 ≠ pq.2 ∧ |(pq.1 : ℤ)-pq.2| ≤ D)
        ‖∫ t in (Set.Icc (0 : ℝ) 1 ∩ wide n),
          (∑ pq ∈ A, R n pq.1 t * R n pq.2 t) * e (-(n : ℝ)*t)‖ ≤
            K*(2*(D : ℝ)+1)*(n : ℝ)^(19/32 : ℝ)) := by
  obtain ⟨K, hK, N₀, h64, est⟩ := BNA.main
  exact ⟨K, hK, N₀, h64, fun n hn _ D _ _ => est n hn D⟩
