import Conjectures.Erdos.P1144.Erdos1144FiniteWindow
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Analysis.Real.Sqrt

open Filter MeasureTheory Set Finset
open scoped Topology ENNReal Classical

namespace Erdos1144Desk

noncomputable def μ : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ => coin)

instance : IsProbabilityMeasure μ := by
  unfold μ
  infer_instance

noncomputable def randomValue (w : ℕ → Bool) (m : ℕ) : ℝ :=
  ∏ p ∈ m.primeFactors, (if w p then (1 : ℝ) else -1) ^ (m.factorization p)

noncomputable def randomPartial (w : ℕ → Bool) (n : ℕ) : ℝ :=
  ∑ m ∈ Icc 1 n, randomValue w m

noncomputable def finiteValue (A : Finset ℕ) (m : ℕ) : ℝ :=
  letI := Classical.propDecidable;
  ∏ p ∈ m.primeFactors, (if p ∈ A then (-1 : ℝ) else 1) ^ (m.factorization p)

noncomputable def finitePartial (A : Finset ℕ) (n : ℕ) : ℝ := ∑ m ∈ Icc 1 n, finiteValue A m

private theorem finiteValue_eq (I : Finset ℕ) (w : ℕ → Bool) (m : ℕ)
    (h : ∀ p ∈ m.primeFactors, p ∈ I) :
    finiteValue (negativeSupport (I.restrict w)) m = randomValue w m := by
  unfold finiteValue randomValue
  apply Finset.prod_congr rfl
  intro p hp
  have hmem : p ∈ negativeSupport (I.restrict w) ↔ w p = false :=
    mem_negativeSupport (I.restrict w) ⟨p, h p hp⟩
  cases hpw : w p <;> simp [hpw] at hmem <;> simp [hmem]

private theorem finitePartial_eq (w : ℕ → Bool) {n X : ℕ} (hnX : n ≤ X) :
    finitePartial (negativeSupport ((range (X+1)).restrict w)) n = randomPartial w n := by
  unfold finitePartial randomPartial
  apply Finset.sum_congr rfl
  intro m hm
  obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hm
  apply finiteValue_eq
  intro p hp
  have hpm := Nat.le_of_dvd (by omega : 0 < m) (Nat.dvd_of_mem_primeFactors hp)
  exact Finset.mem_range.mpr (by omega)

private def hit (B : ℕ) (w : ℕ → Bool) (n : ℕ) : Prop :=
  (B : ℝ) * Real.sqrt n < randomPartial w n

private def finiteEvent (B M X : ℕ) (A : Finset ℕ) : Prop :=
  ∃ n ∈ Finset.Icc (max 1 M) X, (B : ℝ) * Real.sqrt n < finitePartial A n

private theorem event_eq_cylinder (B M X : ℕ) :
    {w : ℕ → Bool | ∃ n, max 1 M ≤ n ∧ n ≤ X ∧ hit B w n} =
      cylinder (range (X+1)) {z | finiteEvent B M X (negativeSupport z)} := by
  ext w
  change (∃ n, max 1 M ≤ n ∧ n ≤ X ∧ hit B w n) ↔
    finiteEvent B M X (negativeSupport ((range (X+1)).restrict w))
  unfold finiteEvent hit
  constructor
  · rintro ⟨n, hM, hX, hc⟩
    refine ⟨n, Finset.mem_Icc.mpr ⟨hM, hX⟩, ?_⟩
    rw [finitePartial_eq w hX]
    exact hc
  · rintro ⟨n, hn, hc⟩
    obtain ⟨hM, hX⟩ := Finset.mem_Icc.mp hn
    rw [finitePartial_eq w hX] at hc
    exact ⟨n, hM, hX, hc⟩

/-- This assumption is the almost-sure statement in the public proof.
The conclusion is the finite probability target used by the desk. -/
theorem deskFromUnbounded
    (h : ∀ᵐ w ∂μ, ∀ A : ℝ, ∃ᶠ k : ℕ in atTop,
      A ≤ randomPartial w (k+1) / Real.sqrt ((k+1 : ℕ) : ℝ)) :
    ∀ B M : ℕ, Tendsto (fun X : ℕ =>
      let space := (range (X+1)).powerset
      ((space.filter (fun A => ∃ n ∈ Finset.Icc (max 1 M) X,
        (B : ℝ) * Real.sqrt n < finitePartial A n)).card : ℝ) / space.card) atTop (𝓝 1) := by
  intro B M
  have hLate : ∀ᵐ w ∂μ, ∃ n, max 1 M ≤ n ∧ hit B w n := by
    filter_upwards [h] with w hw
    obtain ⟨k, hk, hM⟩ := ((hw ((B : ℝ)+1)).and_eventually (eventually_ge_atTop M)).exists
    refine ⟨k+1, by omega, ?_⟩
    have hSqrt : 0 < Real.sqrt ((k+1 : ℕ) : ℝ) := by positivity
    have hc := (le_div_iff₀ hSqrt).mp hk
    unfold hit
    linarith only [hc, hSqrt]
  have hlim := finiteWindowProbability μ (hit B) (max 1 M) hLate
  convert hlim using 1
  funext X
  rw [event_eq_cylinder B M X]
  exact (powersetProbability (range (X+1)) (finiteEvent B M X)).symm

end Erdos1144Desk

