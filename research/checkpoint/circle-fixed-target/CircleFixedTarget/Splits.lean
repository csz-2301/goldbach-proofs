import CircleFixedTarget.Kernel
import CircleFixedTarget.Frozen

open Finset MeasureTheory
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace CircleFixedTarget

noncomputable section

/-! B11 partitions the original deep kernel by the long-cofactor gap. -/

def closeLong (n : ℕ) (r t : Atom) : Prop :=
  Int.natAbs ((r.long : ℤ) - t.long) ≤ ⌊(n : ℝ) ^ (23 / 32 : ℝ)⌋₊

def B11Near : Prop := Saving (deepPart .first .first closeLong)
def B11Far : Prop := Saving (deepPart .first .first (fun n r t => ¬ closeLong n r t))

theorem b11_recovery (hNear : B11Near) (hFar : B11Far) : Frozen.B11 :=
  Savings_to_cell .first .first closeLong hNear hFar

/-! B12 uses a second exact Vaughan split on the long weights. -/

def truncate (f : ArithmeticFunction ℝ) (D : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun m => if m ≤ D then f m else 0, by simp⟩

def vaughanMain (D : ℕ) : ArithmeticFunction ℝ :=
  (truncate (μ : ArithmeticFunction ℝ) D) * ArithmeticFunction.log -
  ((truncate (μ : ArithmeticFunction ℝ) D) * truncate ArithmeticFunction.vonMangoldt D) *
    (ζ : ArithmeticFunction ℝ) + truncate ArithmeticFunction.vonMangoldt D

def vaughanRest (D : ℕ) : ArithmeticFunction ℝ :=
  (((μ : ArithmeticFunction ℝ) - truncate (μ : ArithmeticFunction ℝ) D) *
    (ArithmeticFunction.vonMangoldt - truncate ArithmeticFunction.vonMangoldt D)) *
    (ζ : ArithmeticFunction ℝ)

theorem secondary_vaughan (D : ℕ) :
    vaughanMain D + vaughanRest D = ArithmeticFunction.vonMangoldt := by
  let M := (μ : ArithmeticFunction ℝ)
  let u := truncate M D
  let v := truncate ArithmeticFunction.vonMangoldt D
  let Z := (ζ : ArithmeticFunction ℝ)
  change u * ArithmeticFunction.log - (u * v) * Z + v +
    ((M - u) * (ArithmeticFunction.vonMangoldt - v)) * Z = ArithmeticFunction.vonMangoldt
  rw [← ArithmeticFunction.vonMangoldt_mul_zeta]
  change u * (ArithmeticFunction.vonMangoldt * Z) - (u * v) * Z + v +
    ((M - u) * (ArithmeticFunction.vonMangoldt - v)) * Z = ArithmeticFunction.vonMangoldt
  have inv : M * Z = 1 := ArithmeticFunction.coe_moebius_mul_coe_zeta
  calc
    _ = (M * Z) * ArithmeticFunction.vonMangoldt + (1 - M * Z) * v := by ring
    _ = _ := by rw [inv]; simp

theorem coefficient_add (n : ℕ) (band : Band) (u v : ℕ → ℝ) :
    upperCoefficient n band (fun k => u k + v k) =
      fun m => upperCoefficient n band u m + upperCoefficient n band v m := by
  funext m
  simp only [upperCoefficient, mul_add, sum_add_distrib]

theorem pair_add_left (s : Set ℝ) (hs : MeasurableSet s) (n : ℕ) (u v w : ℕ → ℝ) :
    pairIntegral s n (fun m => u m + v m) w =
      pairIntegral s n u w + pairIntegral s n v w := by
  simp only [pairIntegral_eq s hs, Complex.ofReal_add, add_mul, sum_add_distrib]

theorem pair_add_right (s : Set ℝ) (hs : MeasurableSet s) (n : ℕ) (u v w : ℕ → ℝ) :
    pairIntegral s n u (fun m => v m + w m) =
      pairIntegral s n u v + pairIntegral s n u w := by
  simp only [pairIntegral_eq s hs, Complex.ofReal_add, mul_add, add_mul, sum_add_distrib]

def b12Main (n : ℕ) : ℕ → ℝ := vaughanMain (cutoff n)
def b12Rest (n : ℕ) : ℕ → ℝ := vaughanRest (cutoff n)

theorem b12_vaughan_weights (n : ℕ) (band : Band) :
    upperCoefficient n band lambda = fun m =>
      upperCoefficient n band (b12Main n) m + upperCoefficient n band (b12Rest n) m := by
  have heq : lambda = fun k => b12Main n k + b12Rest n k := by
    funext k
    exact DFunLike.congr_fun (secondary_vaughan (cutoff n)).symm k
  rw [← coefficient_add, ← heq]

def b12Mixed (n : ℕ) : ℂ :=
  pairIntegral (wideArcs n)ᶜ n
      (upperCoefficient n .first (b12Main n)) (upperCoefficient n .second lambda) +
    pairIntegral (wideArcs n)ᶜ n
      (upperCoefficient n .first (b12Rest n)) (upperCoefficient n .second (b12Main n))

def b12Bilateral (n : ℕ) : ℂ :=
  pairIntegral (wideArcs n)ᶜ n
    (upperCoefficient n .first (b12Rest n)) (upperCoefficient n .second (b12Rest n))

theorem b12_partition (n : ℕ) : b12Mixed n + b12Bilateral n = cell .first .second n := by
  unfold cell b12Mixed b12Bilateral
  rw [b12_vaughan_weights n .first, pair_add_left _ (wideArcs_measurable n).compl,
    add_assoc]
  congr 1
  rw [b12_vaughan_weights n .second, pair_add_right _ (wideArcs_measurable n).compl]

def B12Mixed : Prop := Saving b12Mixed
def B12Bilateral : Prop := Saving b12Bilateral

theorem b12_recovery (hMixed : B12Mixed) (hBilateral : B12Bilateral) : Frozen.B12 :=
  Saving.add hMixed hBilateral (fun n _ => b12_partition n)

/-! B22 uses one scale boundary and complementary subsets of the same finite sum. -/

def balancedShorts (n : ℕ) (r t : Atom) : Prop :=
  (max r.short t.short : ℝ) ≤
    Real.exp ((1 + Real.log n) ^ (3 / 50 : ℝ)) * (min r.short t.short : ℝ)

def B22Balanced : Prop := Saving (deepPart .second .second balancedShorts)
def B22Separated : Prop :=
  Saving (deepPart .second .second (fun n r t => ¬ balancedShorts n r t))

theorem b22_recovery (hBalanced : B22Balanced) (hSeparated : B22Separated) : Frozen.B22 :=
  Savings_to_cell .second .second balancedShorts hBalanced hSeparated

/-! B23 retains exactly the verified short-step cutoff. -/

def verifiedStepCap (n : ℕ) : ℕ := cutoff n * ⌊(n : ℝ) ^ (111 / 256 : ℝ)⌋₊

def b23Short (n m : ℕ) : ℝ :=
  ∑ a ∈ m.divisors.filter (fun a => edgeTwo n < a ∧ cutoff n < m / a),
    ∑ d ∈ a.divisors.filter
        (fun d => d ≤ cutoff n ∧ d * (m / a) ≤ verifiedStepCap n ∧ a ≤ edgeThree n),
      -mu d * lambda (m / a)

def b23Long (n m : ℕ) : ℝ :=
  ∑ a ∈ m.divisors.filter (fun a => edgeTwo n < a ∧ cutoff n < m / a),
    ∑ d ∈ a.divisors.filter
        (fun d => d ≤ cutoff n ∧ verifiedStepCap n < d * (m / a) ∧ a ≤ edgeThree n),
      -mu d * lambda (m / a)

theorem step_coefficient_eq (n : ℕ) (hn : 1 ≤ n) :
    upperCoefficient n .third lambda = fun m => b23Short n m + b23Long n m := by
  funext m
  unfold upperCoefficient b23Short b23Long shortDivisors lower upper
  rw [← sum_add_distrib]
  rw [Finset.sum_filter]
  simp only [Finset.sum_filter]
  refine sum_congr rfl fun a _ => ?_
  by_cases hlow : edgeTwo n < a <;> by_cases hhi : a ≤ edgeThree n <;>
    by_cases hp : cutoff n < m / a
  all_goals try simp [hlow, hhi, hp]
  have ha : 1 < a := (one_le_lower n hn .third).trans_lt hlow
  have hw := mobiusWeight_eq n ha
  rw [Finset.sum_filter] at hw
  rw [← hw]
  unfold mobiusWeight
  simp only [Finset.sum_filter, Finset.sum_mul]
  rw [← Finset.sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  by_cases hd : d ≤ cutoff n <;> by_cases hstep : d * (m / a) ≤ verifiedStepCap n
  all_goals simp [hhi, hd, hstep, lt_of_not_ge, ite_mul]

def B23Short : Prop :=
  Saving (fun n => pairIntegral (wideArcs n)ᶜ n (upperCoefficient n .second lambda) (b23Short n))

def B23Long : Prop :=
  Saving (fun n => pairIntegral (wideArcs n)ᶜ n (upperCoefficient n .second lambda) (b23Long n))

theorem b23_recovery_of_short (hShort : B23Short) (hLong : B23Long) : Frozen.B23 := by
  change Saving (cell .second .third)
  apply Saving.add hShort hLong
  intro n hn
  unfold cell
  rw [step_coefficient_eq n hn, pair_add_right _ (wideArcs_measurable n).compl]

/-! B33 keeps the original one-sided target on both complementary parts. -/

def smallMarkers (n : ℕ) (r t : Atom) : Prop :=
  min r.long t.long ≤ ⌊(n : ℝ) ^ (7 / 16 : ℝ)⌋₊ ∨
  max r.long t.long ≤ ⌊(n : ℝ) ^ (59 / 128 : ℝ)⌋₊

def B33Small : Prop := LowerSaving (deepPart .third .third smallMarkers)
def B33Rest : Prop :=
  LowerSaving (deepPart .third .third (fun n r t => ¬ smallMarkers n r t))

theorem b33_recovery (hSmall : B33Small) (hRest : B33Rest) : Frozen.B33 :=
  lowerSavings_to_cell .third .third smallMarkers hSmall hRest

end

end CircleFixedTarget
