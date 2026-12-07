import CircleFixedTarget.Splits
import CircleFixedTarget.B13Residue
import CircleFixedTarget.B23Trusted

open Finset MeasureTheory

namespace CircleFixedTarget

noncomputable section

def PublishedB11Near : Prop :=
  by
  classical
  exact
    let E := fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    let U := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
    let B₁ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
    let B₂ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
    let B₃ := fun n : ℕ => ⌊(n : ℝ) ^ (2 / 3 : ℝ)⌋₊
    let H : ℕ → ℕ := fun n => 256 * B₂ n * (Nat.log 2 (n + 2)) ^ 2
    let W := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ B₂ n ∧ a ≤ q ∧
      Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))}
    let Λ := fun k : ℕ => ArithmeticFunction.vonMangoldt k
    let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ)
    let A := fun (n lo hi : ℕ) => (Finset.range (n + 1)).sigma fun m =>
      (m.divisors.filter (fun a => lo < a ∧ a ≤ hi ∧ U n < m / a)).sigma fun a =>
        a.divisors.filter fun d => d ≤ U n
    let I := fun (n : ℕ) (h : ℤ) =>
      intervalIntegral (fun t => (W n)ᶜ.indicator (fun x => E ((h : ℝ) * x)) t)
        (0 : ℝ) 1 MeasureTheory.volume
    let weight := fun (r : Σ _ : ℕ, Σ _ : ℕ, ℕ) => -μ r.2.2 * Λ (r.1 / r.2.1)
    let selected := fun (n : ℕ) (r t : Σ _ : ℕ, Σ _ : ℕ, ℕ) => Int.natAbs (((r.1 / r.2.1 : ℕ) : ℤ) - ((t.1 / t.2.1 : ℕ) : ℤ)) ≤ ⌊(n : ℝ) ^ (23 / 32 : ℝ)⌋₊
    let F := fun n : ℕ =>
      ∑ r ∈ A n (U n) (B₁ n), ∑ t ∈ A n (U n) (B₁ n),
        if selected n r t then
          (weight r : ℂ) * (weight t : ℂ) * I n ((r.1 : ℤ) + t.1 - n)
        else 0
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖F n‖ ≤ e * (n : ℝ)

private theorem b11near_iff : PublishedB11Near ↔ B11Near := by
  unfold PublishedB11Near B11Near Saving
  refine forall_congr' fun e => imp_congr_right fun _ => exists_congr fun N =>
    forall_congr' fun n => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  apply iff_of_eq
  apply congrArg (fun z : ℂ => ‖z‖ ≤ e * (n : ℝ))
  simp only [deepPart, part]
  refine sum_congr rfl fun r _ => sum_congr rfl fun t _ => ?_
  by_cases h : closeLong n r t <;>
    simp only [closeLong, Atom.long, Atom.short, Atom.physical] at h ⊢ <;>
    simp only [h, not_true_eq_false, not_false_eq_true, if_true, if_false] <;> rfl

def PublishedB11Far : Prop :=
  by
  classical
  exact
    let E := fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    let U := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
    let B₁ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
    let B₂ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
    let B₃ := fun n : ℕ => ⌊(n : ℝ) ^ (2 / 3 : ℝ)⌋₊
    let H : ℕ → ℕ := fun n => 256 * B₂ n * (Nat.log 2 (n + 2)) ^ 2
    let W := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ B₂ n ∧ a ≤ q ∧
      Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))}
    let Λ := fun k : ℕ => ArithmeticFunction.vonMangoldt k
    let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ)
    let A := fun (n lo hi : ℕ) => (Finset.range (n + 1)).sigma fun m =>
      (m.divisors.filter (fun a => lo < a ∧ a ≤ hi ∧ U n < m / a)).sigma fun a =>
        a.divisors.filter fun d => d ≤ U n
    let I := fun (n : ℕ) (h : ℤ) =>
      intervalIntegral (fun t => (W n)ᶜ.indicator (fun x => E ((h : ℝ) * x)) t)
        (0 : ℝ) 1 MeasureTheory.volume
    let weight := fun (r : Σ _ : ℕ, Σ _ : ℕ, ℕ) => -μ r.2.2 * Λ (r.1 / r.2.1)
    let selected := fun (n : ℕ) (r t : Σ _ : ℕ, Σ _ : ℕ, ℕ) => Int.natAbs (((r.1 / r.2.1 : ℕ) : ℤ) - ((t.1 / t.2.1 : ℕ) : ℤ)) ≤ ⌊(n : ℝ) ^ (23 / 32 : ℝ)⌋₊
    let F := fun n : ℕ =>
      ∑ r ∈ A n (U n) (B₁ n), ∑ t ∈ A n (U n) (B₁ n),
        if ¬ selected n r t then
          (weight r : ℂ) * (weight t : ℂ) * I n ((r.1 : ℤ) + t.1 - n)
        else 0
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖F n‖ ≤ e * (n : ℝ)

private theorem b11far_iff : PublishedB11Far ↔ B11Far := by
  unfold PublishedB11Far B11Far Saving
  refine forall_congr' fun e => imp_congr_right fun _ => exists_congr fun N =>
    forall_congr' fun n => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  apply iff_of_eq
  apply congrArg (fun z : ℂ => ‖z‖ ≤ e * (n : ℝ))
  simp only [deepPart, part]
  refine sum_congr rfl fun r _ => sum_congr rfl fun t _ => ?_
  by_cases h : closeLong n r t <;>
    simp only [closeLong, Atom.long, Atom.short, Atom.physical] at h ⊢ <;>
    simp only [h, not_true_eq_false, not_false_eq_true, if_true, if_false] <;> rfl

def PublishedB12Mixed : Prop :=
  by
  classical
  exact
    let E := fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    let U := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
    let B₁ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
    let B₂ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
    let B₃ := fun n : ℕ => ⌊(n : ℝ) ^ (2 / 3 : ℝ)⌋₊
    let H : ℕ → ℕ := fun n => 256 * B₂ n * (Nat.log 2 (n + 2)) ^ 2
    let W := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ B₂ n ∧ a ≤ q ∧
      Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))}
    let Λ := fun k : ℕ => ArithmeticFunction.vonMangoldt k
    let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ)
    let S := fun (n : ℕ) (v : ℕ → ℝ) (t : ℝ) =>
      ∑ k ∈ Finset.range (n + 1), (v k : ℂ) * E ((k : ℝ) * t)
    let J := fun (n : ℕ) (u v : ℕ → ℝ) =>
      intervalIntegral (fun t => (W n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n : ℝ) * x)) t)
        (0 : ℝ) 1 MeasureTheory.volume
    let coeff := fun (n lo hi : ℕ) (v : ℕ → ℝ) (m : ℕ) =>
      ∑ a ∈ m.divisors.filter (fun a => lo < a ∧ a ≤ hi ∧ U n < m / a),
        (∑ d ∈ a.divisors.filter (fun d => U n < d), μ d) * v (m / a)
    let M := (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
    let mangoldt : ArithmeticFunction ℝ := ArithmeticFunction.vonMangoldt
    let zeta : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
    let trunc : ArithmeticFunction ℝ → ℕ → ArithmeticFunction ℝ := fun f D =>
      ⟨fun k => if k ≤ D then f k else 0, by simp⟩
    let L := fun n : ℕ =>
      (show ArithmeticFunction ℝ from
        trunc M (U n) * ArithmeticFunction.log - (trunc M (U n) * trunc mangoldt (U n)) * zeta +
          trunc mangoldt (U n))
    let R := fun n : ℕ =>
      (show ArithmeticFunction ℝ from
        (M - trunc M (U n)) * (mangoldt - trunc mangoldt (U n)) * zeta)
    let F := fun n : ℕ => J n (coeff n (U n) (B₁ n) (L n)) (coeff n (B₁ n) (B₂ n) Λ) +
      J n (coeff n (U n) (B₁ n) (R n)) (coeff n (B₁ n) (B₂ n) (L n))
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖F n‖ ≤ e * (n : ℝ)

example : PublishedB12Mixed ↔ B12Mixed := Iff.rfl

def PublishedB12Bilateral : Prop :=
  by
  classical
  exact
    let E := fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    let U := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
    let B₁ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
    let B₂ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
    let B₃ := fun n : ℕ => ⌊(n : ℝ) ^ (2 / 3 : ℝ)⌋₊
    let H : ℕ → ℕ := fun n => 256 * B₂ n * (Nat.log 2 (n + 2)) ^ 2
    let W := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ B₂ n ∧ a ≤ q ∧
      Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))}
    let Λ := fun k : ℕ => ArithmeticFunction.vonMangoldt k
    let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ)
    let S := fun (n : ℕ) (v : ℕ → ℝ) (t : ℝ) =>
      ∑ k ∈ Finset.range (n + 1), (v k : ℂ) * E ((k : ℝ) * t)
    let J := fun (n : ℕ) (u v : ℕ → ℝ) =>
      intervalIntegral (fun t => (W n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n : ℝ) * x)) t)
        (0 : ℝ) 1 MeasureTheory.volume
    let coeff := fun (n lo hi : ℕ) (v : ℕ → ℝ) (m : ℕ) =>
      ∑ a ∈ m.divisors.filter (fun a => lo < a ∧ a ≤ hi ∧ U n < m / a),
        (∑ d ∈ a.divisors.filter (fun d => U n < d), μ d) * v (m / a)
    let M := (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
    let mangoldt : ArithmeticFunction ℝ := ArithmeticFunction.vonMangoldt
    let zeta : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
    let trunc : ArithmeticFunction ℝ → ℕ → ArithmeticFunction ℝ := fun f D =>
      ⟨fun k => if k ≤ D then f k else 0, by simp⟩
    let L := fun n : ℕ =>
      (show ArithmeticFunction ℝ from
        trunc M (U n) * ArithmeticFunction.log - (trunc M (U n) * trunc mangoldt (U n)) * zeta +
          trunc mangoldt (U n))
    let R := fun n : ℕ =>
      (show ArithmeticFunction ℝ from
        (M - trunc M (U n)) * (mangoldt - trunc mangoldt (U n)) * zeta)
    let F := fun n : ℕ => J n (coeff n (U n) (B₁ n) (R n)) (coeff n (B₁ n) (B₂ n) (R n))
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖F n‖ ≤ e * (n : ℝ)

example : PublishedB12Bilateral ↔ B12Bilateral := Iff.rfl

def PublishedB13Inner : Prop :=
  by
  classical
  exact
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
    let F := fun n : ℕ => insideLow n + insideHigh n
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖F n‖ ≤ e * (n : ℝ)

example : PublishedB13Inner ↔ B13Inner := Iff.rfl

def PublishedB13Outer : Prop :=
  by
  classical
  exact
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
    let F := fun n : ℕ => outsideLow n + outsideHigh n
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖F n‖ ≤ e * (n : ℝ)

example : PublishedB13Outer ↔ B13Outer := Iff.rfl

def PublishedB22Balanced : Prop :=
  by
  classical
  exact
    let E := fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    let U := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
    let B₁ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
    let B₂ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
    let B₃ := fun n : ℕ => ⌊(n : ℝ) ^ (2 / 3 : ℝ)⌋₊
    let H : ℕ → ℕ := fun n => 256 * B₂ n * (Nat.log 2 (n + 2)) ^ 2
    let W := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ B₂ n ∧ a ≤ q ∧
      Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))}
    let Λ := fun k : ℕ => ArithmeticFunction.vonMangoldt k
    let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ)
    let A := fun (n lo hi : ℕ) => (Finset.range (n + 1)).sigma fun m =>
      (m.divisors.filter (fun a => lo < a ∧ a ≤ hi ∧ U n < m / a)).sigma fun a =>
        a.divisors.filter fun d => d ≤ U n
    let I := fun (n : ℕ) (h : ℤ) =>
      intervalIntegral (fun t => (W n)ᶜ.indicator (fun x => E ((h : ℝ) * x)) t)
        (0 : ℝ) 1 MeasureTheory.volume
    let weight := fun (r : Σ _ : ℕ, Σ _ : ℕ, ℕ) => -μ r.2.2 * Λ (r.1 / r.2.1)
    let selected := fun (n : ℕ) (r t : Σ _ : ℕ, Σ _ : ℕ, ℕ) => (max r.2.1 t.2.1 : ℝ) ≤ Real.exp ((1 + Real.log n) ^ (3 / 50 : ℝ)) * (min r.2.1 t.2.1 : ℝ)
    let F := fun n : ℕ =>
      ∑ r ∈ A n (B₁ n) (B₂ n), ∑ t ∈ A n (B₁ n) (B₂ n),
        if selected n r t then
          (weight r : ℂ) * (weight t : ℂ) * I n ((r.1 : ℤ) + t.1 - n)
        else 0
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖F n‖ ≤ e * (n : ℝ)

example : PublishedB22Balanced ↔ B22Balanced := Iff.rfl

def PublishedB22Separated : Prop :=
  by
  classical
  exact
    let E := fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    let U := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
    let B₁ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
    let B₂ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
    let B₃ := fun n : ℕ => ⌊(n : ℝ) ^ (2 / 3 : ℝ)⌋₊
    let H : ℕ → ℕ := fun n => 256 * B₂ n * (Nat.log 2 (n + 2)) ^ 2
    let W := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ B₂ n ∧ a ≤ q ∧
      Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))}
    let Λ := fun k : ℕ => ArithmeticFunction.vonMangoldt k
    let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ)
    let A := fun (n lo hi : ℕ) => (Finset.range (n + 1)).sigma fun m =>
      (m.divisors.filter (fun a => lo < a ∧ a ≤ hi ∧ U n < m / a)).sigma fun a =>
        a.divisors.filter fun d => d ≤ U n
    let I := fun (n : ℕ) (h : ℤ) =>
      intervalIntegral (fun t => (W n)ᶜ.indicator (fun x => E ((h : ℝ) * x)) t)
        (0 : ℝ) 1 MeasureTheory.volume
    let weight := fun (r : Σ _ : ℕ, Σ _ : ℕ, ℕ) => -μ r.2.2 * Λ (r.1 / r.2.1)
    let selected := fun (n : ℕ) (r t : Σ _ : ℕ, Σ _ : ℕ, ℕ) => (max r.2.1 t.2.1 : ℝ) ≤ Real.exp ((1 + Real.log n) ^ (3 / 50 : ℝ)) * (min r.2.1 t.2.1 : ℝ)
    let F := fun n : ℕ =>
      ∑ r ∈ A n (B₁ n) (B₂ n), ∑ t ∈ A n (B₁ n) (B₂ n),
        if ¬ selected n r t then
          (weight r : ℂ) * (weight t : ℂ) * I n ((r.1 : ℤ) + t.1 - n)
        else 0
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖F n‖ ≤ e * (n : ℝ)

example : PublishedB22Separated ↔ B22Separated := Iff.rfl

def PublishedB23Long : Prop :=
  by
  classical
  exact
    let E := fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    let U := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
    let B₁ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
    let B₂ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
    let B₃ := fun n : ℕ => ⌊(n : ℝ) ^ (2 / 3 : ℝ)⌋₊
    let H : ℕ → ℕ := fun n => 256 * B₂ n * (Nat.log 2 (n + 2)) ^ 2
    let W := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ B₂ n ∧ a ≤ q ∧
      Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))}
    let Λ := fun k : ℕ => ArithmeticFunction.vonMangoldt k
    let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ)
    let S := fun (n : ℕ) (v : ℕ → ℝ) (t : ℝ) =>
      ∑ k ∈ Finset.range (n + 1), (v k : ℂ) * E ((k : ℝ) * t)
    let J := fun (n : ℕ) (u v : ℕ → ℝ) =>
      intervalIntegral (fun t => (W n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n : ℝ) * x)) t)
        (0 : ℝ) 1 MeasureTheory.volume
    let coeff := fun (n lo hi : ℕ) (v : ℕ → ℝ) (m : ℕ) =>
      ∑ a ∈ m.divisors.filter (fun a => lo < a ∧ a ≤ hi ∧ U n < m / a),
        (∑ d ∈ a.divisors.filter (fun d => U n < d), μ d) * v (m / a)
    let cap := fun n : ℕ => U n * ⌊(n : ℝ) ^ (111 / 256 : ℝ)⌋₊
    let R := fun n m : ℕ =>
      ∑ a ∈ m.divisors.filter (fun a => B₂ n < a ∧ U n < m / a),
        ∑ d ∈ a.divisors.filter (fun d => d ≤ U n ∧ cap n < d * (m / a) ∧ a ≤ B₃ n),
          -μ d * Λ (m / a)
    let F := fun n : ℕ => J n (coeff n (B₁ n) (B₂ n) Λ) (R n)
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖F n‖ ≤ e * (n : ℝ)

example : PublishedB23Long ↔ B23Long := Iff.rfl

def PublishedB33Small : Prop :=
  by
  classical
  exact
    let E := fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    let U := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
    let B₁ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
    let B₂ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
    let B₃ := fun n : ℕ => ⌊(n : ℝ) ^ (2 / 3 : ℝ)⌋₊
    let H : ℕ → ℕ := fun n => 256 * B₂ n * (Nat.log 2 (n + 2)) ^ 2
    let W := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ B₂ n ∧ a ≤ q ∧
      Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))}
    let Λ := fun k : ℕ => ArithmeticFunction.vonMangoldt k
    let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ)
    let A := fun (n lo hi : ℕ) => (Finset.range (n + 1)).sigma fun m =>
      (m.divisors.filter (fun a => lo < a ∧ a ≤ hi ∧ U n < m / a)).sigma fun a =>
        a.divisors.filter fun d => d ≤ U n
    let I := fun (n : ℕ) (h : ℤ) =>
      intervalIntegral (fun t => (W n)ᶜ.indicator (fun x => E ((h : ℝ) * x)) t)
        (0 : ℝ) 1 MeasureTheory.volume
    let weight := fun (r : Σ _ : ℕ, Σ _ : ℕ, ℕ) => -μ r.2.2 * Λ (r.1 / r.2.1)
    let selected := fun (n : ℕ) (r t : Σ _ : ℕ, Σ _ : ℕ, ℕ) => min (r.1 / r.2.1) (t.1 / t.2.1) ≤ ⌊(n : ℝ) ^ (7 / 16 : ℝ)⌋₊ ∨
      max (r.1 / r.2.1) (t.1 / t.2.1) ≤ ⌊(n : ℝ) ^ (59 / 128 : ℝ)⌋₊
    let F := fun n : ℕ =>
      ∑ r ∈ A n (B₂ n) (B₃ n), ∑ t ∈ A n (B₂ n) (B₃ n),
        if selected n r t then
          (weight r : ℂ) * (weight t : ℂ) * I n ((r.1 : ℤ) + t.1 - n)
        else 0
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      -(e * (n : ℝ)) ≤ (F n).re

private theorem b33small_iff : PublishedB33Small ↔ B33Small := by
  unfold PublishedB33Small B33Small LowerSaving
  refine forall_congr' fun e => imp_congr_right fun _ => exists_congr fun N =>
    forall_congr' fun n => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  apply iff_of_eq
  apply congrArg (fun z : ℂ => -(e * (n : ℝ)) ≤ z.re)
  simp only [deepPart, part]
  refine sum_congr rfl fun r _ => sum_congr rfl fun t _ => ?_
  by_cases h : smallMarkers n r t <;>
    simp only [smallMarkers, Atom.long, Atom.short, Atom.physical] at h ⊢ <;>
    simp only [h, not_true_eq_false, not_false_eq_true, if_true, if_false] <;> rfl

def PublishedB33Rest : Prop :=
  by
  classical
  exact
    let E := fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    let U := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
    let B₁ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
    let B₂ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
    let B₃ := fun n : ℕ => ⌊(n : ℝ) ^ (2 / 3 : ℝ)⌋₊
    let H : ℕ → ℕ := fun n => 256 * B₂ n * (Nat.log 2 (n + 2)) ^ 2
    let W := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ B₂ n ∧ a ≤ q ∧
      Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))}
    let Λ := fun k : ℕ => ArithmeticFunction.vonMangoldt k
    let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ)
    let A := fun (n lo hi : ℕ) => (Finset.range (n + 1)).sigma fun m =>
      (m.divisors.filter (fun a => lo < a ∧ a ≤ hi ∧ U n < m / a)).sigma fun a =>
        a.divisors.filter fun d => d ≤ U n
    let I := fun (n : ℕ) (h : ℤ) =>
      intervalIntegral (fun t => (W n)ᶜ.indicator (fun x => E ((h : ℝ) * x)) t)
        (0 : ℝ) 1 MeasureTheory.volume
    let weight := fun (r : Σ _ : ℕ, Σ _ : ℕ, ℕ) => -μ r.2.2 * Λ (r.1 / r.2.1)
    let selected := fun (n : ℕ) (r t : Σ _ : ℕ, Σ _ : ℕ, ℕ) => min (r.1 / r.2.1) (t.1 / t.2.1) ≤ ⌊(n : ℝ) ^ (7 / 16 : ℝ)⌋₊ ∨
      max (r.1 / r.2.1) (t.1 / t.2.1) ≤ ⌊(n : ℝ) ^ (59 / 128 : ℝ)⌋₊
    let F := fun n : ℕ =>
      ∑ r ∈ A n (B₂ n) (B₃ n), ∑ t ∈ A n (B₂ n) (B₃ n),
        if ¬ selected n r t then
          (weight r : ℂ) * (weight t : ℂ) * I n ((r.1 : ℤ) + t.1 - n)
        else 0
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      -(e * (n : ℝ)) ≤ (F n).re

private theorem b33rest_iff : PublishedB33Rest ↔ B33Rest := by
  unfold PublishedB33Rest B33Rest LowerSaving
  refine forall_congr' fun e => imp_congr_right fun _ => exists_congr fun N =>
    forall_congr' fun n => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  apply iff_of_eq
  apply congrArg (fun z : ℂ => -(e * (n : ℝ)) ≤ z.re)
  simp only [deepPart, part]
  refine sum_congr rfl fun r _ => sum_congr rfl fun t _ => ?_
  by_cases h : smallMarkers n r t <;>
    simp only [smallMarkers, Atom.long, Atom.short, Atom.physical] at h ⊢ <;>
    simp only [h, not_true_eq_false, not_false_eq_true, if_true, if_false] <;> rfl

theorem b11_catalogue_bridge :
    PublishedB11Near → PublishedB11Far → Frozen.B11 :=
  fun near far => b11_recovery (b11near_iff.mp near) (b11far_iff.mp far)

theorem b12_catalogue_bridge :
    PublishedB12Mixed → PublishedB12Bilateral → Frozen.B12 :=
  b12_recovery

theorem b13_catalogue_bridge :
    PublishedB13Inner → PublishedB13Outer → Frozen.B13 :=
  b13_recovery

theorem b22_catalogue_bridge :
    PublishedB22Balanced → PublishedB22Separated → Frozen.B22 :=
  b22_recovery

theorem b23_catalogue_bridge :
    PublishedB23Long → Frozen.B23 :=
  b23_recovery

theorem b33_catalogue_bridge :
    PublishedB33Small → PublishedB33Rest → Frozen.B33 :=
  fun small rest => b33_recovery (b33small_iff.mp small) (b33rest_iff.mp rest)

end

end CircleFixedTarget
