import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic

open Finset MeasureTheory

namespace CircleFixedTarget

noncomputable section

inductive Band where
  | first
  | second
  | third

def cutoff (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
def edgeOne (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
def edgeTwo (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
def edgeThree (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (2 / 3 : ℝ)⌋₊

def lower (n : ℕ) : Band → ℕ
  | .first => cutoff n
  | .second => edgeOne n
  | .third => edgeTwo n

def upper (n : ℕ) : Band → ℕ
  | .first => edgeOne n
  | .second => edgeTwo n
  | .third => edgeThree n

def shortDivisors (n : ℕ) (band : Band) (m : ℕ) : Finset ℕ :=
  m.divisors.filter fun a => lower n band < a ∧ a ≤ upper n band ∧ cutoff n < m / a

def height (n : ℕ) : ℕ := 256 * edgeTwo n * (Nat.log 2 (n + 2)) ^ 2

def wideArcs (n : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ edgeTwo n ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |t - (a : ℝ) / (q : ℝ)| ≤ (height n : ℝ) / ((q : ℝ) * (n : ℝ))}

theorem wideArcs_measurable (n : ℕ) : MeasurableSet (wideArcs n) := by
  let arc (q a : ℕ) : Set ℝ :=
    if 1 ≤ q ∧ q ≤ edgeTwo n ∧ a ≤ q ∧ Nat.Coprime a q then
      {t : ℝ | |t - (a : ℝ) / (q : ℝ)| ≤ (height n : ℝ) / ((q : ℝ) * (n : ℝ))}
    else ∅
  have eq : wideArcs n = ⋃ q : ℕ, ⋃ a : ℕ, arc q a := by
    ext t
    simp only [wideArcs, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨q, a, hq, hQ, ha, hc, h⟩
      refine ⟨q, a, ?_⟩
      dsimp only [arc]
      rw [ite_eq_left (show 1 ≤ q ∧ q ≤ edgeTwo n ∧ a ≤ q ∧ Nat.Coprime a q from ⟨hq, hQ, ha, hc⟩)]
      exact h
    · rintro ⟨q, a, h⟩
      dsimp only [arc] at h
      by_cases hc : 1 ≤ q ∧ q ≤ edgeTwo n ∧ a ≤ q ∧ Nat.Coprime a q
      · rw [ite_eq_left hc] at h
        exact ⟨q, a, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, h⟩
      · rw [ite_eq_right hc] at h
        exact (Set.notMem_empty t h).elim
  rw [eq]
  exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => by
    unfold arc
    split
    · exact (isClosed_le (continuous_id.sub continuous_const).abs continuous_const).measurableSet
    · exact MeasurableSet.empty

def phase (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

theorem phase_add (x y : ℝ) : phase x * phase y = phase (x + y) := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

def mode (h : ℤ) (t : ℝ) : ℂ := phase ((h : ℝ) * t)

def series (n : ℕ) (v : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ m ∈ range (n + 1), (v m : ℂ) * phase ((m : ℝ) * t)

def pairIntegral (s : Set ℝ) (n : ℕ) (u v : ℕ → ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..1, s.indicator (fun x => series n u x * series n v x *
    phase (-(n : ℝ) * x)) t

def kernel (s : Set ℝ) (h : ℤ) : ℂ :=
  ∫ t in (0 : ℝ)..1, s.indicator (mode h) t

theorem kernel_integrable (s : Set ℝ) (hs : MeasurableSet s) (h : ℤ) :
    IntervalIntegrable (s.indicator (mode h)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hc : Continuous (mode h) := by unfold mode phase; fun_prop
  exact hc.integrableOn_Ioc.indicator hs

theorem pairIntegral_eq (s : Set ℝ) (hs : MeasurableSet s) (n : ℕ) (u v : ℕ → ℝ) :
    pairIntegral s n u v = ∑ m ∈ range (n + 1), ∑ k ∈ range (n + 1),
      (u m : ℂ) * (v k : ℂ) * kernel s ((m : ℤ) + k - n) := by
  let f (m k : ℕ) : ℝ → ℂ := fun t =>
    (u m : ℂ) * (v k : ℂ) * s.indicator (mode ((m : ℤ) + k - n)) t
  have hf (m k : ℕ) : IntervalIntegrable (f m k) volume 0 1 :=
    (kernel_integrable s hs _).const_mul _
  calc
    _ = ∫ t in (0 : ℝ)..1, ∑ m ∈ range (n + 1), ∑ k ∈ range (n + 1), f m k t := by
      apply intervalIntegral.integral_congr
      intro t _
      by_cases ht : t ∈ s
      · simp only [Set.indicator_of_mem ht, series, f, mode]
        rw [sum_mul_sum, sum_mul]
        refine sum_congr rfl fun m _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun k _ => ?_
        calc
          _ = (u m : ℂ) * (v k : ℂ) *
              (phase ((m : ℝ) * t) * phase ((k : ℝ) * t) * phase (-(n : ℝ) * t)) := by ring
          _ = _ := by rw [phase_add, phase_add]; push_cast; ring_nf
      · simp [f, ht]
    _ = ∑ m ∈ range (n + 1), ∑ k ∈ range (n + 1), ∫ t in (0 : ℝ)..1, f m k t := by
      rw [intervalIntegral.integral_finsetSum]
      · refine sum_congr rfl fun m _ => ?_
        exact intervalIntegral.integral_finsetSum fun k _ => hf m k
      · intro m _
        convert IntervalIntegrable.sum (f := f m) (range (n + 1)) (fun k _ => hf m k) using 1
        ext t
        simp only [Finset.sum_apply]
    _ = _ := by simp only [f, intervalIntegral.integral_const_mul, kernel]

def mu (d : ℕ) : ℝ := ((ArithmeticFunction.moebius d : ℤ) : ℝ)

def upperCoefficient (n : ℕ) (band : Band) (v : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ a ∈ shortDivisors n band m,
    (∑ d ∈ a.divisors.filter (fun d => cutoff n < d), mu d) * v (m / a)

def mobiusWeight (n a : ℕ) : ℝ :=
  ∑ d ∈ a.divisors.filter (fun d => d ≤ cutoff n), -mu d

theorem mobiusWeight_eq (n : ℕ) {a : ℕ} (ha : 1 < a) :
    mobiusWeight n a = ∑ d ∈ a.divisors.filter (fun d => cutoff n < d), mu d := by
  have total : (∑ d ∈ a.divisors, mu d) = 0 := by
    unfold mu
    exact_mod_cast (show (∑ d ∈ a.divisors, ArithmeticFunction.moebius d) = 0 by
      rw [← ArithmeticFunction.coe_mul_zeta_apply (f := ArithmeticFunction.moebius),
        ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply_ne (by omega)])
  have h := sum_filter_add_sum_filter_not a.divisors (fun d => cutoff n < d) mu
  rw [total] at h
  unfold mobiusWeight
  rw [sum_neg_distrib]
  simp only [not_lt] at h
  linarith

theorem one_le_lower (n : ℕ) (hn : 1 ≤ n) (band : Band) : 1 ≤ lower n band := by
  have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn
  cases band
  · exact Nat.le_floor (Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1 / 16))
  · exact Nat.le_floor (Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1 / 4))
  · exact Nat.le_floor (Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1 / 3))

abbrev Atom := Σ _ : ℕ, Σ _ : ℕ, ℕ

def atoms (n : ℕ) (band : Band) : Finset Atom :=
  (range (n + 1)).sigma fun m =>
    (shortDivisors n band m).sigma fun a =>
      a.divisors.filter fun d => d ≤ cutoff n

def Atom.physical (r : Atom) : ℕ := r.1
def Atom.short (r : Atom) : ℕ := r.2.1
def Atom.divisor (r : Atom) : ℕ := r.2.2
def Atom.long (r : Atom) : ℕ := r.physical / r.short
def Atom.weight (v : ℕ → ℝ) (r : Atom) : ℝ := -mu r.divisor * v r.long

theorem sum_atoms (n : ℕ) (hn : 1 ≤ n) (band : Band) (v : ℕ → ℝ) (f : ℕ → ℂ) :
    (∑ r ∈ atoms n band, (r.weight v : ℂ) * f r.physical) =
      ∑ m ∈ range (n + 1), (upperCoefficient n band v m : ℂ) * f m := by
  simp only [atoms, Finset.sum_sigma, Atom.weight, Atom.divisor, Atom.long, Atom.physical, Atom.short,
    upperCoefficient, Complex.ofReal_sum, Complex.ofReal_mul, sum_mul]
  refine sum_congr rfl fun m _ => sum_congr rfl fun a ha => ?_
  have hl : 1 < a := (one_le_lower n hn band).trans_lt ((mem_filter.mp ha).2.1)
  simp only [← sum_mul, ← Complex.ofReal_sum]
  exact congrArg (fun z : ℝ => (z : ℂ) * (v (m / a) : ℂ) * f m) (mobiusWeight_eq n hl)

def part (s : Set ℝ) (n : ℕ) (i j : Band) (u v : ℕ → ℝ)
    (p : Atom → Atom → Prop) [DecidableRel p] : ℂ :=
  ∑ r ∈ atoms n i, ∑ t ∈ atoms n j,
    if p r t then
      (r.weight u : ℂ) * (t.weight v : ℂ) * kernel s ((r.physical : ℤ) + t.physical - n)
    else 0

theorem part_split (s : Set ℝ) (n : ℕ) (i j : Band) (u v : ℕ → ℝ)
    (p : Atom → Atom → Prop) [DecidableRel p] :
    part s n i j u v p + part s n i j u v (fun r t => ¬ p r t) =
      part s n i j u v (fun _ _ => True) := by
  unfold part
  rw [← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun t _ => by by_cases h : p r t <;> simp [h]

theorem part_total (s : Set ℝ) (hs : MeasurableSet s) (n : ℕ) (hn : 1 ≤ n)
    (i j : Band) (u v : ℕ → ℝ) :
    part s n i j u v (fun _ _ => True) =
      pairIntegral s n (upperCoefficient n i u) (upperCoefficient n j v) := by
  rw [pairIntegral_eq s hs]
  simp only [part, ite_true, mul_assoc]
  calc
    _ = ∑ r ∈ atoms n i, (r.weight u : ℂ) *
        ∑ t ∈ atoms n j, (t.weight v : ℂ) * kernel s ((r.physical : ℤ) + t.physical - n) := by
      simp only [mul_sum]
    _ = ∑ r ∈ atoms n i, (r.weight u : ℂ) *
        ∑ k ∈ range (n + 1), (upperCoefficient n j v k : ℂ) * kernel s ((r.physical : ℤ) + k - n) := by
      refine sum_congr rfl fun r _ => ?_
      exact congrArg ((r.weight u : ℂ) * ·)
        (sum_atoms n hn j v (fun k => kernel s ((r.physical : ℤ) + k - n)))
    _ = _ := by
      exact sum_atoms n hn i u
        (fun m => ∑ k ∈ range (n + 1),
          (upperCoefficient n j v k : ℂ) * kernel s ((m : ℤ) + k - n)) |>.trans (by
            simp only [mul_sum])

def lambda : ℕ → ℝ := ArithmeticFunction.vonMangoldt

def cell (i j : Band) (n : ℕ) : ℂ :=
  pairIntegral (wideArcs n)ᶜ n (upperCoefficient n i lambda) (upperCoefficient n j lambda)

def deepPart (i j : Band) (p : ℕ → Atom → Atom → Prop)
    [∀ n, DecidableRel (p n)] (n : ℕ) : ℂ :=
  part (wideArcs n)ᶜ n i j lambda lambda (p n)

theorem deepPart_split (i j : Band) (p : ℕ → Atom → Atom → Prop)
    [∀ n, DecidableRel (p n)] (n : ℕ) (hn : 1 ≤ n) :
    deepPart i j p n + deepPart i j (fun n r t => ¬ p n r t) n = cell i j n := by
  exact (part_split ..).trans (part_total _ (wideArcs_measurable n).compl n hn i j lambda lambda)

def Saving (f : ℕ → ℂ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → ‖f n‖ ≤ e * (n : ℝ)

def LowerSaving (f : ℕ → ℂ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → -(e * (n : ℝ)) ≤ (f n).re

theorem Saving.add {f g h : ℕ → ℂ} (hf : Saving f) (hg : Saving g)
    (heq : ∀ n : ℕ, 1 ≤ n → f n + g n = h n) : Saving h := by
  intro e he
  obtain ⟨N, hN⟩ := hf (e / 2) (half_pos he)
  obtain ⟨M, hM⟩ := hg (e / 2) (half_pos he)
  refine ⟨max 1 (max N M), fun n hn hEven => ?_⟩
  rw [← heq n (le_trans (le_max_left _ _) hn)]
  have hF := hN n ((le_max_left N M).trans ((le_max_right 1 _).trans hn)) hEven
  have hG := hM n ((le_max_right N M).trans ((le_max_right 1 _).trans hn)) hEven
  linarith only [norm_add_le (f n) (g n), hF, hG]

theorem LowerSaving.add {f g h : ℕ → ℂ} (hf : LowerSaving f) (hg : LowerSaving g)
    (heq : ∀ n : ℕ, 1 ≤ n → f n + g n = h n) : LowerSaving h := by
  intro e he
  obtain ⟨N, hN⟩ := hf (e / 2) (half_pos he)
  obtain ⟨M, hM⟩ := hg (e / 2) (half_pos he)
  refine ⟨max 1 (max N M), fun n hn hEven => ?_⟩
  rw [← heq n (le_trans (le_max_left _ _) hn), Complex.add_re]
  have hF := hN n ((le_max_left N M).trans ((le_max_right 1 _).trans hn)) hEven
  have hG := hM n ((le_max_right N M).trans ((le_max_right 1 _).trans hn)) hEven
  linarith only [hF, hG]

theorem Savings_to_cell (i j : Band) (p : ℕ → Atom → Atom → Prop)
    [∀ n, DecidableRel (p n)]
    (h₁ : Saving (deepPart i j p))
    (h₂ : Saving (deepPart i j (fun n r t => ¬ p n r t))) : Saving (cell i j) :=
  h₁.add h₂ (deepPart_split i j p)

theorem lowerSavings_to_cell (i j : Band) (p : ℕ → Atom → Atom → Prop)
    [∀ n, DecidableRel (p n)]
    (h₁ : LowerSaving (deepPart i j p))
    (h₂ : LowerSaving (deepPart i j (fun n r t => ¬ p n r t))) : LowerSaving (cell i j) :=
  h₁.add h₂ (deepPart_split i j p)

end

end CircleFixedTarget
