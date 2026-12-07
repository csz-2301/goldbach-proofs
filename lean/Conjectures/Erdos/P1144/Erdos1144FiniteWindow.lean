import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.Instances.ENNReal.Lemmas

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Erdos1144Desk

/-- Almost-sure arbitrarily late crossings imply that the probability of at
least one crossing in a finite, expanding window tends to one. -/
theorem finiteWindowProbability {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (cross : Ω → ℕ → Prop) (M : ℕ)
    (h : ∀ᵐ w ∂μ, ∃ n, M ≤ n ∧ cross w n) :
    Tendsto (fun X : ℕ => (μ {w | ∃ n, M ≤ n ∧ n ≤ X ∧ cross w n}).toReal) atTop (𝓝 1) := by
  let E (X : ℕ) : Set Ω := {w | ∃ n, M ≤ n ∧ n ≤ X ∧ cross w n}
  have hMono : Monotone E := by
    intro a b hab w hw
    obtain ⟨n, hM, ha, hc⟩ := hw
    exact ⟨n, hM, ha.trans hab, hc⟩
  have hTotal : μ (⋃ X : ℕ, E X) = 1 := by
    calc
      μ (⋃ X : ℕ, E X) = μ Set.univ := by
        apply measure_congr
        filter_upwards [h] with w hw
        obtain ⟨n, hM, hc⟩ := hw
        exact iff_of_true (mem_iUnion.mpr ⟨n, ⟨n, hM, le_rfl, hc⟩⟩) (mem_univ w)
      _ = 1 := measure_univ
  have hlim := tendsto_measure_iUnion_atTop (μ := μ) hMono
  rw [hTotal] at hlim
  have hRe := ((ENNReal.continuousAt_toReal (by simp : (1 : ℝ≥0∞) ≠ ⊤)).tendsto).comp hlim
  change Tendsto (fun X : ℕ => (μ (E X)).toReal) atTop (𝓝 ((1 : ℝ≥0∞).toReal)) at hRe
  simpa only [ENNReal.toReal_one] using hRe

/-- The fair coin measure, with the same convention as the public proof. -/
noncomputable def coin : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

instance : IsProbabilityMeasure coin where
  measure_univ := by simp [coin, ENNReal.inv_two_add_inv_two]

private theorem coin_singleton (b : Bool) : coin {b} = 1 / 2 := by
  cases b <;> simp [coin]

/-- Every finite cylinder has probability equal to the number of its
Boolean assignments divided by the number of all assignments. -/
theorem finiteAssignmentsProbability (I : Finset ℕ) (s : Finset (↑I → Bool)) :
    (Measure.infinitePi (fun _ : ℕ => coin)) (cylinder I (s : Set (↑I → Bool))) =
      (s.card : ℝ≥0∞) * (1 / 2)^I.card := by
  rw [Measure.infinitePi_cylinder _ s.measurableSet, ← sum_measure_singleton]
  simp_rw [Measure.pi_singleton, coin_singleton]
  simp [Finset.sum_const, nsmul_eq_mul]

open scoped Classical in
/-- Record the coordinates carrying the negative sign as a subset of `I`. -/
noncomputable def negativeSupport {I : Finset ℕ} (w : ↑I → Bool) : Finset ℕ :=
  I.filter (fun p => ∃ hp : p ∈ I, w ⟨p, hp⟩ = false)

@[simp] theorem mem_negativeSupport {I : Finset ℕ} (w : ↑I → Bool) (p : ↑I) :
    (p : ℕ) ∈ negativeSupport w ↔ w p = false := by
  cases p with
  | mk p hp => simp [negativeSupport, hp]

private noncomputable def supportEquiv (I : Finset ℕ) : (↑I → Bool) ≃ ↑I.powerset := by
  classical
  refine ⟨fun w => ⟨negativeSupport w, Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩,
    fun S p => decide ((p : ℕ) ∉ (S : Finset ℕ)), ?_, ?_⟩
  · intro w
    funext p
    change decide ((p : ℕ) ∉ negativeSupport w) = w p
    cases hw : w p <;> simp [hw]
  · intro S
    apply Subtype.ext
    ext p
    by_cases hp : p ∈ I
    · rw [show p ∈ negativeSupport (fun a : ↑I => decide ((a : ℕ) ∉ (S : Finset ℕ))) ↔
          decide (p ∉ (S : Finset ℕ)) = false by exact mem_negativeSupport _ ⟨p, hp⟩]
      simp
    · have hS : p ∉ (S : Finset ℕ) := fun h => hp ((Finset.mem_powerset.mp S.property) h)
      simp [negativeSupport, hp, hS]

/-- The platform's uniform enumeration of finite sign sets is exactly
the corresponding cylinder event in the infinite product space. -/
theorem powersetProbability (I : Finset ℕ) (Q : Finset ℕ → Prop) [DecidablePred Q] :
    ((Measure.infinitePi (fun _ : ℕ => coin))
      (cylinder I {w | Q (negativeSupport w)})).toReal =
      ((I.powerset.filter Q).card : ℝ) / (I.powerset.card : ℝ) := by
  classical
  let A := (Finset.univ : Finset (↑I → Bool)).filter (fun w => Q (negativeSupport w))
  have hA : (A : Set (↑I → Bool)) = {w | Q (negativeSupport w)} := by
    ext w
    simp [A]
  let e := supportEquiv I
  have hcard : A.card = (I.powerset.filter Q).card := by
    refine Finset.card_bij (fun w _ => (e w).val) ?_ ?_ ?_
    · intro w hw
      exact Finset.mem_filter.mpr ⟨(e w).property, (Finset.mem_filter.mp hw).2⟩
    · intro a _ b _ h
      exact e.injective (Subtype.ext h)
    · intro S hS
      have hmem := Finset.mem_filter.mp hS
      let z : ↑I.powerset := ⟨S, hmem.1⟩
      let w := e.symm z
      have hw : e w = z := e.apply_symm_apply z
      refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, congrArg Subtype.val hw⟩
      change Q (e w).val
      simpa only [hw] using hmem.2
  rw [← hA, finiteAssignmentsProbability, hcard, Finset.card_powerset, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_div]
  norm_num [one_div_pow, div_eq_mul_inv]

end Erdos1144Desk

