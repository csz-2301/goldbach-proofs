import CircleFixedTarget.Frozen
import Conjectures.Goldbach.B13BilateralVaughanReduction
import Conjectures.Goldbach.B13NondividingResidueReduction

open Finset MeasureTheory

namespace CircleFixedTarget

noncomputable section

/-- The inner and outer signed terms of the verified B13 residue reduction. -/
def b13ResidueParts : ℕ → ℂ × ℂ :=
  let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
      let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t))
      let Q := fun n : ℕ => (Nat.log 2 (n+2))^2
      let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊
      let H := fun n : ℕ => 256 * Q₁ n * Q n
      let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}
      let Λ := ArithmeticFunction.vonMangoldt
      let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ)
      let U := fun n : ℕ => ⌊(n:ℝ)^(1/16:ℝ)⌋₊
      let B₁ := fun n : ℕ => ⌊(n:ℝ)^(1/4:ℝ)⌋₊
      let B₂ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊
      let B₃ := fun n : ℕ => ⌊(n:ℝ)^(2/3:ℝ)⌋₊
      let τ₁ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => U n < a ∧ a ≤ B₁ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a)
      let τ₃ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => B₂ n < a ∧ a ≤ B₃ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a)
      let Jdeep := fun (n : ℕ) (u v : ℕ → ℝ) => intervalIntegral (fun t => (wideArcs n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n:ℝ)*x)) t) (0:ℝ) 1 MeasureTheory.volume
      let M := (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
      let truncate : ArithmeticFunction ℝ → ℕ → ArithmeticFunction ℝ := fun f H => ⟨fun m => if m ≤ H then f m else 0, by simp⟩
      let PL := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 96 : ℝ)⌋₊
      let PR := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 256 : ℝ)⌋₊
      let K := fun n : ℕ => ⌊(n : ℝ) ^ (33 / 64 : ℝ)⌋₊
      let Lcap := fun n : ℕ => ⌊(n : ℝ) ^ (3 / 10 : ℝ)⌋₊
      let split := fun n : ℕ => ⌊(n : ℝ) ^ (7 / 12 : ℝ)⌋₊
      let stepCap := fun n : ℕ => U n * ⌊(n : ℝ) ^ (111 / 256 : ℝ)⌋₊
      let F := fun (P : ℕ) => ((M - truncate M P) * (Λ - truncate Λ P) : ArithmeticFunction ℝ)
      let u := fun i : ℕ × ℕ => i.1 * i.2
      let vl := fun j : (Σ _ : ℕ, ℕ) => j.2 * j.1
      let vh := fun j : (Σ _ : ℕ, ℕ × ℕ) => j.1 * j.2.1 * j.2.2
      let X := fun n : ℕ => (((Finset.Ioc (U n) (B₁ n) ×ˢ Finset.Icc 1 n).filter (fun i => Lcap n < u i)).filter (fun i => u i ≤ n))
      let Y := fun n : ℕ => (Finset.Ioc (U n) (min n (K n))).sigma (fun b => Finset.Icc 1 (min (U n) (n / b)))
      let Z := fun n : ℕ => ((Finset.Icc 1 (U n)).sigma (fun d => Finset.Ioc (B₂ n / d) (min (split n / d) (n / (K n + 1) / d)) ×ˢ Finset.Icc 1 n)).filter (fun j => vh j ≤ n)
      let geo := fun (g a b : ℕ) (t : ℝ) => ∑ s ∈ Finset.Ioc a b, E (((g * s : ℕ) : ℝ) * t)
      let integral := fun (n g h a b c d : ℕ) => (let e := g.gcd h; let A := max (a : ℤ) (((n : ℤ) - (h : ℤ)*d - 1)/(g : ℤ)); let B := min (b : ℤ) (((n : ℤ) - (h : ℤ)*((c : ℤ)+1))/(g : ℤ)); let m : ℤ := (h/e : ℕ); let z := ((n/e : ℕ) : ℤ) * Nat.gcdA (g/e) (h/e) % m; let volume : ℝ := if e ∣ n then ((max 0 (B-A) : ℤ) : ℝ)/((h/e : ℕ) : ℝ) else 0; let discrepancy : ℝ := if e ∣ n then (if A ≤ B then ((((A-z) % m : ℤ) : ℝ) - (((B-z) % m : ℤ) : ℝ))/(m : ℝ) else 0) else 0; (discrepancy : ℂ) + ((volume : ℂ) - (intervalIntegral (fun x => (wideArcs n).indicator (fun t => E (((-(n : ℤ)) : ℝ) * t) * (geo g a b t * geo h c d t)) x) (0 : ℝ) 1 MeasureTheory.volume)))
      let w := fun (n : ℕ) (i : ℕ × ℕ) => ((∑ d ∈ (Nat.divisors i.1).filter (fun d => U n < d), μ d : ℝ) : ℂ) * (F (PL n) i.2 : ℂ)
      let errorPart := fun (n g h a b c d : ℕ) => (let e := g.gcd h; let A := max (a : ℤ) (((n : ℤ) - (h : ℤ)*d - 1)/(g : ℤ)); let B := min (b : ℤ) (((n : ℤ) - (h : ℤ)*((c : ℤ)+1))/(g : ℤ)); let m : ℤ := (h/e : ℕ); let z := ((n/e : ℕ) : ℤ) * Nat.gcdA (g/e) (h/e) % m; if e ∣ n then (if A ≤ B then ((((A-z) % m : ℤ) : ℝ) - (((B-z) % m : ℤ) : ℝ))/(m : ℝ) else 0) else 0)
      let expandedCap := fun n : ℕ => ⌊(n : ℝ)^(511/768 : ℝ)⌋₊
      let inside := fun (n u v : ℕ) =>
        stepCap n^2 < u*v ∧ u.gcd v ≤ stepCap n
      let outside := fun (n u v : ℕ) =>
        (stepCap n^2 < u*v ∧ u.gcd v ≤ stepCap n) ∧ ¬(u ≤ expandedCap n ∧ v ≤ expandedCap n)
      let insideLow := fun n : ℕ =>
        ∑ i ∈ (X n).filter (fun i => u i ≤ expandedCap n),
        ∑ j ∈ ((Y n).filter (fun j => ¬j.1 ∣ n)).filter (fun j => vl j ≤ expandedCap n),
          @ite ℂ (inside n (u i) (vl j)) (Classical.propDecidable _) (w n i*((-(μ j.2 : ℂ))*(Λ j.1 : ℂ))*
            (errorPart n (u i) (vl j) 0 (n/u i) 0 (min (B₃ n/j.2) (n/vl j)) : ℂ)) 0
      let insideHigh := fun n : ℕ =>
        ∑ i ∈ (X n).filter (fun i => u i ≤ expandedCap n),
        ∑ j ∈ (Z n).filter (fun j => vh j ≤ expandedCap n),
          @ite ℂ (inside n (u i) (vh j)) (Classical.propDecidable _) (w n i*((-(μ j.1 : ℂ))*(F (PR n) j.2.2 : ℂ))*
            (errorPart n (u i) (vh j) 0 (n/u i) (K n/j.2.2) (n/vh j) : ℂ)) 0
      let outsideLow := fun n : ℕ =>
        ∑ i ∈ X n, ∑ j ∈ (Y n).filter (fun j => ¬j.1 ∣ n),
          @ite ℂ (outside n (u i) (vl j)) (Classical.propDecidable _) (w n i*((-(μ j.2 : ℂ))*(Λ j.1 : ℂ))*
            integral n (u i) (vl j) 0 (n/u i) 0 (min (B₃ n/j.2) (n/vl j))) 0
      let outsideHigh := fun n : ℕ =>
        ∑ i ∈ X n, ∑ j ∈ Z n,
          @ite ℂ (outside n (u i) (vh j)) (Classical.propDecidable _) (w n i*((-(μ j.1 : ℂ))*(F (PR n) j.2.2 : ℂ))*
            integral n (u i) (vh j) 0 (n/u i) (K n/j.2.2) (n/vh j)) 0
  fun n => (insideLow n + insideHigh n, outsideLow n + outsideHigh n)

def B13Inner : Prop := Saving (fun n => (b13ResidueParts n).1)
def B13Outer : Prop := Saving (fun n => (b13ResidueParts n).2)

theorem b13_recovery (hInner : B13Inner) (hOuter : B13Outer) : Frozen.B13 := by
  apply Conjectures.Goldbach.B13BilateralVaughanReduction.mpr
  apply Conjectures.Goldbach.B13NondividingResidueReduction.mpr
  exact Saving.add hInner hOuter (fun _ _ => rfl)

end

end CircleFixedTarget
