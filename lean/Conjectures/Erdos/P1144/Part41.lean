import Conjectures.Erdos.P1144.Part40
import Conjectures.Erdos.P1144.Part34
import Conjectures.Erdos.P1144.Part14
import Conjectures.Erdos.P1144.Part39
import Conjectures.Erdos.P1144.Part05
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Conjectures.Erdos.P1144.Part26
import Conjectures.Erdos.P1144.Part11
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

-- Adapted from Sigurd William Rachlew Høystad's Erdős #1144 proof.
-- https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6
-- Apache-2.0, see the original project license and third-party notices.

-- Adapted from Erdos/Problem1144/HarperPathSuffix.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section










private theorem map_split_Iic_natAdd
    {d m : Nat} (k : Fin m) :
    (Finset.univ.map (Fin.castAddEmb m)) ∪
        ((Finset.Iic k).map (Fin.natAddEmb d)) =
      Finset.Iic (Fin.natAdd d k) := by
  ext q
  refine Fin.addCases ?_ ?_ q
  · intro i
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ,
      true_and, Fin.castAddEmb_apply, Finset.mem_Iic]
    constructor
    · intro _h
      change i.val ≤ d + k.val
      omega
    · intro _h
      exact Or.inl ⟨i, rfl⟩
  · intro i
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ,
      true_and, Fin.castAddEmb_apply, Fin.natAddEmb_apply,
      Finset.mem_Iic]
    constructor
    · rintro (⟨j, hj⟩ | ⟨j, hj, hji⟩)
      · have hval := congrArg Fin.val hj
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
        omega
      · have hval := congrArg Fin.val hji
        simp only [Fin.val_natAdd] at hval
        change d + i.val ≤ d + k.val
        omega
    · intro hi
      right
      refine ⟨i, ?_, rfl⟩
      change d + i.val ≤ d + k.val at hi
      exact Fin.le_iff_val_le_val.mpr (by omega)

private theorem map_Iic_castAdd_general
    {d m : Nat} (k : Fin d) :
    (Finset.Iic k).map (Fin.castAddEmb m) =
      Finset.Iic (Fin.castAdd m k) := by
  ext q
  refine Fin.addCases ?_ ?_ q
  · intro i
    simp only [Finset.mem_map, Finset.mem_Iic, Fin.castAddEmb_apply]
    constructor
    · rintro ⟨j, hj, hji⟩
      have hji' : j = i := by
        apply Fin.ext
        have hval := congrArg Fin.val hji
        simpa only [Fin.val_castAdd] using hval
      simpa only [hji', Fin.le_iff_val_le_val, Fin.val_castAdd] using hj
    · intro hi
      refine ⟨i, ?_, rfl⟩
      exact_mod_cast hi
  · intro i
    simp only [Finset.mem_map, Finset.mem_Iic, Fin.castAddEmb_apply]
    constructor
    · rintro ⟨j, _hj, hji⟩
      have hval := congrArg Fin.val hji
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
      omega
    · intro hi
      have hval : d + i.val ≤ k.val := by
        exact_mod_cast hi
      omega


theorem harperPathPartialSum_addCases_castAdd
    {d m : Nat} (u : Fin d → Real) (v : Fin m → Real) (k : Fin d) :
    Problem520.harperPathPartialSum (Fin.addCases u v) (Fin.castAdd m k) =
      Problem520.harperPathPartialSum u k := by
  unfold Problem520.harperPathPartialSum
  rw [← map_Iic_castAdd_general k, Finset.sum_map]
  simp only [Fin.castAddEmb_apply, Fin.addCases_left]


theorem harperPathPartialSum_addCases_natAdd
    {d m : Nat} (u : Fin d → Real) (v : Fin m → Real) (k : Fin m) :
    Problem520.harperPathPartialSum (Fin.addCases u v) (Fin.natAdd d k) =
      (∑ i, u i) + Problem520.harperPathPartialSum v k := by
  unfold Problem520.harperPathPartialSum
  rw [← map_split_Iic_natAdd k]
  have hdisj : Disjoint
      (Finset.univ.map (Fin.castAddEmb m))
      ((Finset.Iic k).map (Fin.natAddEmb d)) := by
    rw [Finset.disjoint_left]
    intro q hleft hright
    obtain ⟨i, _hi, hiq⟩ := Finset.mem_map.mp hleft
    obtain ⟨j, _hj, hjq⟩ := Finset.mem_map.mp hright
    have hval := congrArg Fin.val (hiq.trans hjq.symm)
    simp only [Fin.castAddEmb_apply, Fin.natAddEmb_apply,
      Fin.val_castAdd, Fin.val_natAdd] at hval
    omega
  rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
  simp only [Fin.castAddEmb_apply, Fin.natAddEmb_apply,
    Fin.addCases_left, Fin.addCases_right]

theorem harperPairFirstPath_addCases
    {d m : Nat} (u : Fin d → Real × Real) (v : Fin m → Real × Real) :
    harperPairFirstPath (Fin.addCases u v) =
      Fin.addCases (harperPairFirstPath u) (harperPairFirstPath v) := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp only [harperPairFirstPath, Fin.addCases_left]
  · intro j
    simp only [harperPairFirstPath, Fin.addCases_right]

theorem harperPairSecondPath_addCases
    {d m : Nat} (u : Fin d → Real × Real) (v : Fin m → Real × Real) :
    harperPairSecondPath (Fin.addCases u v) =
      Fin.addCases (harperPairSecondPath u) (harperPairSecondPath v) := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp only [harperPairSecondPath, Fin.addCases_left]
  · intro j
    simp only [harperPairSecondPath, Fin.addCases_right]


def harperPairedPrefixTerminalSum
    {d : Nat} (u : Fin d → Real × Real) : Real × Real :=
  (∑ i, (u i).1, ∑ i, (u i).2)


def harperPairFinSplit
    {d m : Nat} (v : Fin (d + m) → Real × Real) :
    (Fin d → Real × Real) × (Fin m → Real × Real) :=
  (fun i ↦ v (Fin.castAdd m i), fun j ↦ v (Fin.natAdd d j))

theorem harperPairFinSplit_addCases
    {d m : Nat} (v : Fin (d + m) → Real × Real) :
    Fin.addCases (harperPairFinSplit v).1 (harperPairFinSplit v).2 = v := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp only [harperPairFinSplit, Fin.addCases_left]
  · intro j
    simp only [harperPairFinSplit, Fin.addCases_right]



theorem measurePreserving_harperPairFinSplit
    (d m : Nat) (M : Fin (d + m) → Measure (Real × Real))
    [∀ i, IsProbabilityMeasure (M i)] :
    MeasurePreserving (harperPairFinSplit (d := d) (m := m))
      (Measure.pi M)
      ((Measure.pi (fun i : Fin d ↦ M (Fin.castAdd m i))).prod
        (Measure.pi (fun j : Fin m ↦ M (Fin.natAdd d j)))) := by
  let E : (Fin d ⊕ Fin m → Real × Real) ≃ᵐ
      (Fin (d + m) → Real × Real) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin (d + m) ↦ Real × Real)
      (finSumFinEquiv (m := d) (n := m))
  have hcongr := measurePreserving_piCongrLeft M
    (finSumFinEquiv (m := d) (n := m))
  have hsum := measurePreserving_sumPiEquivProdPi
    (fun sigma : Fin d ⊕ Fin m ↦ M (finSumFinEquiv sigma))
  exact hsum.comp (hcongr.symm E)

theorem measurable_finAddCases_pair (d m : Nat) :
    Measurable
      (fun z : (Fin d → Real × Real) × (Fin m → Real × Real) ↦
        (Fin.addCases z.1 z.2 : Fin (d + m) → Real × Real)) := by
  apply measurable_pi_iff.mpr
  intro i
  refine Fin.addCases
    (motive := fun i ↦ Measurable
      (fun z : (Fin d → Real × Real) × (Fin m → Real × Real) ↦
        (Fin.addCases z.1 z.2 : Fin (d + m) → Real × Real) i))
    ?_ ?_ i
  · intro j
    simp only [Fin.addCases_left]
    exact
      (measurable_pi_apply j).comp measurable_fst
  · intro j
    simp only [Fin.addCases_right]
    exact
      (measurable_pi_apply j).comp measurable_snd


theorem measurable_finAddCases_fixedLeft
    {d m : Nat} (u : Fin d → Real × Real) :
    Measurable (fun v : Fin m → Real × Real ↦
      (Fin.addCases u v : Fin (d + m) → Real × Real)) := by
  apply measurable_pi_iff.mpr
  intro i
  refine Fin.addCases
    (motive := fun i ↦ Measurable
      (fun v : Fin m → Real × Real ↦
        (Fin.addCases u v : Fin (d + m) → Real × Real) i))
    ?_ ?_ i
  · intro j
    simpa only [Fin.addCases_left] using measurable_const
  · intro j
    simpa only [Fin.addCases_right] using measurable_pi_apply j



theorem pi_real_eq_prefixSuffix_prod_real
    {d m : Nat} (M : Fin (d + m) → Measure (Real × Real))
    [∀ i, IsProbabilityMeasure (M i)]
    (A : Set (Fin (d + m) → Real × Real)) (hA : MeasurableSet A) :
    (Measure.pi M).real A =
      ((Measure.pi (fun i : Fin d ↦ M (Fin.castAdd m i))).prod
        (Measure.pi (fun j : Fin m ↦ M (Fin.natAdd d j)))).real
          ((fun z : (Fin d → Real × Real) ×
              (Fin m → Real × Real) ↦
                Fin.addCases z.1 z.2) ⁻¹' A) := by
  let split := harperPairFinSplit (d := d) (m := m)
  let join := fun z : (Fin d → Real × Real) ×
      (Fin m → Real × Real) ↦
        (Fin.addCases z.1 z.2 : Fin (d + m) → Real × Real)
  let B := join ⁻¹' A
  have hB : MeasurableSet B :=
    hA.preimage (measurable_finAddCases_pair d m)
  have hsplit := measurePreserving_harperPairFinSplit d m M
  have hpre : split ⁻¹' B = A := by
    ext v
    simp only [split, B, join, Set.mem_preimage]
    rw [harperPairFinSplit_addCases]
  have hmap := map_measureReal_apply (μ := Measure.pi M)
    hsplit.measurable hB
  rw [hsplit.map_eq] at hmap
  change
    ((Measure.pi (fun i : Fin d ↦ M (Fin.castAdd m i))).prod
      (Measure.pi (fun j : Fin m ↦ M (Fin.natAdd d j)))).real B =
        (Measure.pi M).real (split ⁻¹' B) at hmap
  rw [hpre] at hmap
  simpa only [B, join] using hmap.symm



theorem pi_real_le_of_suffix_fiberwise
    {d m : Nat} (M : Fin (d + m) → Measure (Real × Real))
    [∀ i, IsProbabilityMeasure (M i)]
    (A : Set (Fin (d + m) → Real × Real)) (hA : MeasurableSet A)
    (C : Real)
    (hfiber : ∀ u : Fin d → Real × Real,
      (Measure.pi (fun j : Fin m ↦ M (Fin.natAdd d j))).real
        {v | Fin.addCases u v ∈ A} ≤ C) :
    (Measure.pi M).real A ≤ C := by
  let R : Measure (Fin d → Real × Real) :=
    Measure.pi (fun i : Fin d ↦ M (Fin.castAdd m i))
  let mu : Measure (Fin m → Real × Real) :=
    Measure.pi (fun j : Fin m ↦ M (Fin.natAdd d j))
  let B : Set ((Fin d → Real × Real) ×
      (Fin m → Real × Real)) :=
    (fun z ↦ Fin.addCases z.1 z.2) ⁻¹' A
  have hB : MeasurableSet B :=
    hA.preimage (measurable_finAddCases_pair d m)
  have htransport := pi_real_eq_prefixSuffix_prod_real M A hA
  have hlift := probability_prod_real_le_of_fiberwise
    R mu mu (A := B) (B := (∅ : Set ((Fin d → Real × Real) ×
      (Fin m → Real × Real)))) hB MeasurableSet.empty 1 C (by
      intro u
      have hu := hfiber u
      change mu.real (Prod.mk u ⁻¹' B) ≤ C at hu
      have hempty : Prod.mk u ⁻¹'
          (∅ : Set ((Fin d → Real × Real) ×
            (Fin m → Real × Real))) = ∅ := rfl
      rw [hempty, measureReal_empty, zero_add]
      simpa only [one_mul] using hu)
  change (Measure.pi M).real A ≤ C
  rw [htransport]
  simpa only [one_mul, measureReal_empty, zero_add] using hlift




theorem pi_real_le_prefixEvent_mul_of_suffix_fiberwise
    {d m : Nat} (M : Fin (d + m) → Measure (Real × Real))
    [∀ i, IsProbabilityMeasure (M i)]
    (A : Set (Fin (d + m) → Real × Real)) (hA : MeasurableSet A)
    (E : Set (Fin d → Real × Real)) (hE : MeasurableSet E)
    (C : Real)
    (hprefix : ∀ u : Fin d → Real × Real,
      ∀ v : Fin m → Real × Real, Fin.addCases u v ∈ A → u ∈ E)
    (hfiber : ∀ u ∈ E,
      (Measure.pi (fun j : Fin m ↦ M (Fin.natAdd d j))).real
        {v | Fin.addCases u v ∈ A} ≤ C) :
    (Measure.pi M).real A ≤
      (Measure.pi (fun i : Fin d ↦ M (Fin.castAdd m i))).real E * C := by
  let R : Measure (Fin d → Real × Real) :=
    Measure.pi (fun i : Fin d ↦ M (Fin.castAdd m i))
  let mu : Measure (Fin m → Real × Real) :=
    Measure.pi (fun j : Fin m ↦ M (Fin.natAdd d j))
  let B : Set ((Fin d → Real × Real) ×
      (Fin m → Real × Real)) :=
    (fun z ↦ (Fin.addCases z.1 z.2 : Fin (d + m) → Real × Real)) ⁻¹' A
  have hB : MeasurableSet B :=
    hA.preimage (measurable_finAddCases_pair d m)
  have hBint : Integrable (B.indicator
      (1 : ((Fin d → Real × Real) ×
        (Fin m → Real × Real)) → Real)) (R.prod mu) :=
    (integrable_const (1 : Real)).indicator hB
  have hrepr : (R.prod mu).real B =
      ∫ u, (mu.real (Prod.mk u ⁻¹' B)) ∂ R := by
    rw [← integral_indicator_one (μ := R.prod mu) hB,
      integral_prod _ hBint]
    apply integral_congr_ae
    exact ae_of_all R fun u ↦ by
      change (∫ v, B.indicator
          (1 : ((Fin d → Real × Real) ×
            (Fin m → Real × Real)) → Real) (u, v) ∂mu) =
        mu.real (Prod.mk u ⁻¹' B)
      rw [← integral_indicator_one (μ := mu) (measurable_prodMk_left hB)]
      rfl
  have hsourceIntegrable : Integrable
      (fun u ↦ mu.real (Prod.mk u ⁻¹' B)) R :=
    Measure.integrable_measure_prodMk_left hB
      (measure_ne_top (R.prod mu) B)
  have htargetIntegrable : Integrable
      (fun u ↦ C * E.indicator (1 : (Fin d → Real × Real) → Real) u) R :=
    ((integrable_const (1 : Real)).indicator hE).const_mul C
  have hpoint (u : Fin d → Real × Real) :
      mu.real (Prod.mk u ⁻¹' B) ≤
        C * E.indicator (1 : (Fin d → Real × Real) → Real) u := by
    by_cases hu : u ∈ E
    · simp only [Set.indicator_of_mem hu, Pi.one_apply, mul_one]
      have hfu := hfiber u hu
      change mu.real (Prod.mk u ⁻¹' B) ≤ C at hfu
      exact hfu
    · simp only [Set.indicator_of_notMem hu, mul_zero]
      have hempty : Prod.mk u ⁻¹' B = ∅ := by
        ext v
        constructor
        · intro hv
          exact False.elim (hu (hprefix u v hv))
        · intro hv
          exact False.elim hv
      rw [hempty, measureReal_empty]
  have htransport := pi_real_eq_prefixSuffix_prod_real M A hA
  rw [htransport, hrepr]
  calc
    (∫ u, (mu.real (Prod.mk u ⁻¹' B)) ∂ R) ≤
        ∫ u, (C * E.indicator
          (1 : (Fin d → Real × Real) → Real) u) ∂ R := by
      exact integral_mono hsourceIntegrable htargetIntegrable hpoint
    _ = C * R.real E := by
      rw [integral_const_mul, integral_indicator_one hE]
    _ = R.real E * C := by ring





set_option maxHeartbeats 600000 in
theorem pi_real_le_prefixEvent_mul_of_bufferSuffix_fiberwise
    {r b m : Nat} (M : Fin (r + (b + m)) → Measure (Real × Real))
    [∀ i, IsProbabilityMeasure (M i)]
    (A : Set (Fin (r + (b + m)) → Real × Real))
    (hA : MeasurableSet A)
    (E : Set (Fin r → Real × Real)) (hE : MeasurableSet E)
    (C : Real)
    (hprefix : ∀ u : Fin r → Real × Real,
      ∀ z : Fin (b + m) → Real × Real,
        Fin.addCases u z ∈ A → u ∈ E)
    (hfiber : ∀ u ∈ E, ∀ w : Fin b → Real × Real,
      (Measure.pi (fun j : Fin m ↦
        M (Fin.natAdd r (Fin.natAdd b j)))).real
          {v | Fin.addCases u (Fin.addCases w v) ∈ A} ≤ C) :
    (Measure.pi M).real A ≤
      (Measure.pi (fun i : Fin r ↦
        M (Fin.castAdd (b + m) i))).real E * C := by
  apply pi_real_le_prefixEvent_mul_of_suffix_fiberwise
    (d := r) (m := b + m) M A hA E hE C
    hprefix
  intro u hu
  let N : Fin (b + m) → Measure (Real × Real) := fun j ↦
    M (Fin.natAdd r j)
  have hsection : MeasurableSet
      {z : Fin (b + m) → Real × Real | Fin.addCases u z ∈ A} := by
    exact hA.preimage (measurable_finAddCases_fixedLeft u)
  apply pi_real_le_of_suffix_fiberwise (d := b) (m := m) N
    {z : Fin (b + m) → Real × Real | Fin.addCases u z ∈ A}
    hsection C
  intro w
  change (Measure.pi (fun j : Fin m =>
    M (Fin.natAdd r (Fin.natAdd b j)))).real
      {v | Fin.addCases u (Fin.addCases w v) ∈ A} ≤ C
  exact hfiber u hu w



def harperPairedSuffixLower
    {d m : Nat} (lower : Fin (d + m) → Real)
    (u : Fin d → Real × Real) (k : Fin m) : Real :=
  min
    (lower (Fin.natAdd d k) - (harperPairedPrefixTerminalSum u).1)
    (lower (Fin.natAdd d k) - (harperPairedPrefixTerminalSum u).2)



def harperPairedSuffixUpper
    {d m : Nat} (upper : Fin (d + m) → Real)
    (u : Fin d → Real × Real) (k : Fin m) : Real :=
  max
    (upper (Fin.natAdd d k) - (harperPairedPrefixTerminalSum u).1)
    (upper (Fin.natAdd d k) - (harperPairedPrefixTerminalSum u).2)




theorem mem_harperPairedSuffixBarrier_of_addCases_mem
    {d m : Nat} (lower upper : Fin (d + m) → Real)
    (u : Fin d → Real × Real) (v : Fin m → Real × Real)
    (hfull : Fin.addCases u v ∈
      harperPairedPartialSumBarrierSet lower upper) :
    v ∈ harperPairedPartialSumBarrierSet
      (harperPairedSuffixLower lower u)
      (harperPairedSuffixUpper upper u) := by
  rcases hfull with ⟨hfirst, hsecond⟩
  change harperPairFirstPath (Fin.addCases u v) ∈
    Problem520.harperPartialSumBarrierSet lower upper at hfirst
  change harperPairSecondPath (Fin.addCases u v) ∈
    Problem520.harperPartialSumBarrierSet lower upper at hsecond
  rw [harperPairFirstPath_addCases] at hfirst
  rw [harperPairSecondPath_addCases] at hsecond
  rw [Problem520.mem_harperPartialSumBarrierSet] at hfirst hsecond
  change
    harperPairFirstPath v ∈ Problem520.harperPartialSumBarrierSet
        (harperPairedSuffixLower lower u)
        (harperPairedSuffixUpper upper u) ∧
      harperPairSecondPath v ∈ Problem520.harperPartialSumBarrierSet
        (harperPairedSuffixLower lower u)
        (harperPairedSuffixUpper upper u)
  rw [Problem520.mem_harperPartialSumBarrierSet,
    Problem520.mem_harperPartialSumBarrierSet]
  constructor
  · intro k
    have hf := hfirst (Fin.natAdd d k)
    have hsum := harperPathPartialSum_addCases_natAdd
      (harperPairFirstPath u) (harperPairFirstPath v) k
    rw [hsum] at hf
    constructor
    · exact (min_le_left _ _).trans (by
        dsimp only [harperPairedPrefixTerminalSum,
          harperPairFirstPath] at hf ⊢
        linarith [hf.1])
    · exact (by
        apply le_max_of_le_left
        dsimp only [harperPairedPrefixTerminalSum,
          harperPairFirstPath] at hf ⊢
        linarith [hf.2])
  · intro k
    have hs := hsecond (Fin.natAdd d k)
    have hsum := harperPathPartialSum_addCases_natAdd
      (harperPairSecondPath u) (harperPairSecondPath v) k
    rw [hsum] at hs
    constructor
    · exact (min_le_right _ _).trans (by
        dsimp only [harperPairedPrefixTerminalSum,
          harperPairSecondPath] at hs ⊢
        linarith [hs.1])
    · exact (by
        apply le_max_of_le_right
        dsimp only [harperPairedPrefixTerminalSum,
          harperPairSecondPath] at hs ⊢
        linarith [hs.2])



theorem harperPairedPrefixTerminalSum_bounds_of_logBallot_continuation
    {start d m : Nat} (hd : 0 < d)
    (u : Fin d → Real × Real) (v : Fin m → Real × Real)
    (hfull : Fin.addCases u v ∈ harperPairedPartialSumBarrierSet
      (harper1144LogBallotLowerBarrier start (d + m))
      (harper1144LogBallotUpperBarrier (d + m))) :
    -64 * (d : Real) ≤ (harperPairedPrefixTerminalSum u).1 ∧
      (harperPairedPrefixTerminalSum u).1 ≤ 1 ∧
      -64 * (d : Real) ≤ (harperPairedPrefixTerminalSum u).2 ∧
      (harperPairedPrefixTerminalSum u).2 ≤ 1 := by
  let last : Fin d := ⟨d - 1, by omega⟩
  let fullLast : Fin (d + m) := Fin.castAdd m last
  rcases hfull with ⟨hfirst, hsecond⟩
  change harperPairFirstPath (Fin.addCases u v) ∈
    Problem520.harperPartialSumBarrierSet
      (harper1144LogBallotLowerBarrier start (d + m))
      (harper1144LogBallotUpperBarrier (d + m)) at hfirst
  change harperPairSecondPath (Fin.addCases u v) ∈
    Problem520.harperPartialSumBarrierSet
      (harper1144LogBallotLowerBarrier start (d + m))
      (harper1144LogBallotUpperBarrier (d + m)) at hsecond
  rw [harperPairFirstPath_addCases,
    Problem520.mem_harperPartialSumBarrierSet] at hfirst
  rw [harperPairSecondPath_addCases,
    Problem520.mem_harperPartialSumBarrierSet] at hsecond
  have hf := hfirst fullLast
  have hs := hsecond fullLast
  have hsumFirst := harperPathPartialSum_addCases_castAdd
    (harperPairFirstPath u) (harperPairFirstPath v) last
  have hsumSecond := harperPathPartialSum_addCases_castAdd
    (harperPairSecondPath u) (harperPairSecondPath v) last
  change Problem520.harperPathPartialSum
      (Fin.addCases (harperPairFirstPath u) (harperPairFirstPath v))
        fullLast = _ at hsumFirst
  change Problem520.harperPathPartialSum
      (Fin.addCases (harperPairSecondPath u) (harperPairSecondPath v))
        fullLast = _ at hsumSecond
  rw [hsumFirst] at hf
  rw [hsumSecond] at hs
  have hIic : Finset.Iic last = Finset.univ := by
    ext i
    simp only [Finset.mem_Iic, Finset.mem_univ, iff_true]
    apply Fin.le_iff_val_le_val.mpr
    dsimp only [last]
    omega
  unfold Problem520.harperPathPartialSum at hf hs
  rw [hIic] at hf hs
  have hlower := le_max_right
    (harperScheduledAutomaticLowerBarrier start (d + m) fullLast)
    (-64 * ((fullLast.val + 1 : Nat) : Real))
  have hfullLastVal : fullLast.val + 1 = d := by
    dsimp only [fullLast, last]
    simp only [Fin.val_castAdd]
    omega
  have hupper := harper1144LogBallotUpperBarrier_le_one (d + m) fullLast
  dsimp only [harperPairedPrefixTerminalSum, harperPairFirstPath,
    harperPairSecondPath]
  rw [hfullLastVal] at hlower
  simp only [harper1144LogBallotLowerBarrier] at hf hs
  rw [hfullLastVal] at hf hs
  simp only [harperPairFirstPath, harperPairSecondPath] at hf hs
  exact ⟨hlower.trans hf.1, hf.2.trans hupper,
    hlower.trans hs.1, hs.2.trans hupper⟩



theorem harperPairedSuffixUpper_logBallot_le
    {start d m : Nat} (hd : 0 < d)
    (u : Fin d → Real × Real) (v : Fin m → Real × Real)
    (hfull : Fin.addCases u v ∈ harperPairedPartialSumBarrierSet
      (harper1144LogBallotLowerBarrier start (d + m))
      (harper1144LogBallotUpperBarrier (d + m)))
    (k : Fin m) :
    harperPairedSuffixUpper (harper1144LogBallotUpperBarrier (d + m)) u k ≤
      64 * (d : Real) := by
  have hb := harperPairedPrefixTerminalSum_bounds_of_logBallot_continuation
    hd u v hfull
  dsimp only [harperPairedPrefixTerminalSum] at hb
  have helapsedNat : 2 ≤ d + k.val + 1 := by omega
  have helapsed : (2 : Real) ≤ ((d + k.val + 1 : Nat) : Real) := by
    exact_mod_cast helapsedNat
  have hlog : Real.log 2 ≤ Real.log ((d + k.val + 1 : Nat) : Real) :=
    Real.log_le_log (by norm_num) helapsed
  have hupperZero :
      harper1144LogBallotUpperBarrier (d + m) (Fin.natAdd d k) ≤ 0 := by
    unfold harper1144LogBallotUpperBarrier
    simp only [Fin.val_natAdd]
    nlinarith [Real.log_two_gt_d9]
  unfold harperPairedSuffixUpper
  apply max_le
  · dsimp only [harperPairedPrefixTerminalSum]
    linarith [hb.1]
  · dsimp only [harperPairedPrefixTerminalSum]
    linarith [hb.2.2.1]






theorem neg_sixtyFour_mul_suffixElapsed_sub_one_le_harperPairedSuffixLower_logBallot
    {start d m : Nat} (hd : 0 < d)
    (u : Fin d → Real × Real) (v : Fin m → Real × Real)
    (hfull : Fin.addCases u v ∈ harperPairedPartialSumBarrierSet
      (harper1144LogBallotLowerBarrier start (d + m))
      (harper1144LogBallotUpperBarrier (d + m)))
    (k : Fin m) :
    -64 * ((d + k.val + 1 : Nat) : Real) - 1 ≤
      harperPairedSuffixLower
        (harper1144LogBallotLowerBarrier start (d + m)) u k := by
  have hb := harperPairedPrefixTerminalSum_bounds_of_logBallot_continuation
    hd u v hfull
  dsimp only [harperPairedPrefixTerminalSum] at hb
  have hlower :
      -64 * ((d + k.val + 1 : Nat) : Real) ≤
        harper1144LogBallotLowerBarrier start (d + m)
          (Fin.natAdd d k) := by
    exact le_max_right _ _
  unfold harperPairedSuffixLower
  apply le_min
  · dsimp only [harperPairedPrefixTerminalSum]
    linarith [hb.2.1]
  · dsimp only [harperPairedPrefixTerminalSum]
    linarith [hb.2.2.2]



theorem neg_sixtyFour_mul_add_sub_one_le_harperPairedSuffixLower_logBallot
    {start d m : Nat} (hd : 0 < d)
    (u : Fin d → Real × Real) (v : Fin m → Real × Real)
    (hfull : Fin.addCases u v ∈ harperPairedPartialSumBarrierSet
      (harper1144LogBallotLowerBarrier start (d + m))
      (harper1144LogBallotUpperBarrier (d + m)))
    (k : Fin m) :
    -64 * ((d + m : Nat) : Real) - 1 ≤
      harperPairedSuffixLower
        (harper1144LogBallotLowerBarrier start (d + m)) u k := by
  have hb := harperPairedPrefixTerminalSum_bounds_of_logBallot_continuation
    hd u v hfull
  dsimp only [harperPairedPrefixTerminalSum] at hb
  have helapsed : (d + k.val + 1 : Real) ≤ d + m := by
    exact_mod_cast (show d + k.val + 1 ≤ d + m by omega)
  have hlower :
      -64 * ((d + k.val + 1 : Nat) : Real) ≤
        harper1144LogBallotLowerBarrier start (d + m)
          (Fin.natAdd d k) := by
    exact le_max_right _ _
  norm_num only [Nat.cast_add, Nat.cast_one] at hlower
  unfold harperPairedSuffixLower
  norm_num only [Nat.cast_add] at ⊢
  apply le_min
  · dsimp only [harperPairedPrefixTerminalSum]
    linarith [hb.2.1]
  · dsimp only [harperPairedPrefixTerminalSum]
    linarith [hb.2.2.2]



theorem harperPairedSuffix_logBallot_corridorWidth_le
    {start d m : Nat} (hd : 0 < d)
    (u : Fin d → Real × Real) (v : Fin m → Real × Real)
    (hfull : Fin.addCases u v ∈ harperPairedPartialSumBarrierSet
      (harper1144LogBallotLowerBarrier start (d + m))
      (harper1144LogBallotUpperBarrier (d + m)))
    (k : Fin m) :
    harperPairedSuffixUpper (harper1144LogBallotUpperBarrier (d + m)) u k -
        harperPairedSuffixLower
          (harper1144LogBallotLowerBarrier start (d + m)) u k ≤
      128 * ((d + m : Nat) : Real) + 1 := by
  have hu := harperPairedSuffixUpper_logBallot_le hd u v hfull k
  have hl :=
    neg_sixtyFour_mul_add_sub_one_le_harperPairedSuffixLower_logBallot
      hd u v hfull k
  have hdle : (d : Real) ≤ d + m := by norm_num
  norm_num only [Nat.cast_add] at hu hl ⊢
  linarith







theorem harperScheduledTwoHeightScaledBarrier_finiteReplacement
    (y start m q : Nat) (t s : Real)
    (lower upper : Fin m → Real)
    (hq : 4 ≤ q) (hmq : m ≤ q)
    (hcorridor : ∀ i, upper i - lower i ≤ 64 * (q : Real) + 1)
    (hfrequency : ∀ i : Fin m,
      4 * (q : Real) ^ (6 : Nat) ≤
        Real.sqrt
          (Problem520.harperBlockEndpoint (start + i.val) : Real))
    (hendpoint : ∀ i : Fin m,
      1048576 * (q : Real) ^ (48 : Nat) ≤
        Real.sqrt
          (Problem520.harperBlockEndpoint (start + i.val) : Real))
    (hcovariance : ∀ i : Fin m,
      |harperTwoHeightBlockCoordinateCovariance y
          (Problem520.harperScheduledPrimeBlock y (start + i.val))
          t s t s| ≤ 1 / (q : Real) ^ (40 : Nat)) :
    let beta : Real :=
      ((1 - 2 / (q : Real) ^ (4 : Nat)) ^ (2 : Nat)) ^ (2 : Nat)
    let expand : Real := 4 * (1 / (q : Real) ^ (2 : Nat))
    let err : Real := 6 / (q : Real) ^ (4 : Nat)
    let P : Fin m → Measure (Real × Real) := fun i ↦
      harperTwoHeightBallotBlockLaw y
        (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s
    let Q : Fin m → Measure (Real × Real) := fun i ↦
      harperTwoHeightDriftedIndependentGaussianBlockLaw y
        (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s
    beta ^ m * (Measure.pi P).real
        (harperPairedPartialSumBarrierSet lower upper) ≤
      (Measure.pi Q).real
          (harperPairedPartialSumBarrierSet
            (fun k ↦ lower k - (m : Real) * expand)
            (fun k ↦ upper k + (m : Real) * expand)) +
        (m : Real) * err := by
  dsimp only
  let beta : Real :=
    ((1 - 2 / (q : Real) ^ (4 : Nat)) ^ (2 : Nat)) ^ (2 : Nat)
  let expand : Real := 4 * (1 / (q : Real) ^ (2 : Nat))
  let err : Real := 6 / (q : Real) ^ (4 : Nat)
  let P : Fin m → Measure (Real × Real) := fun i ↦
    harperTwoHeightBallotBlockLaw y
      (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s
  let Q : Fin m → Measure (Real × Real) := fun i ↦
    harperTwoHeightDriftedIndependentGaussianBlockLaw y
      (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s
  have hqR : (4 : Real) ≤ q := by exact_mod_cast hq
  have hqPos : (0 : Real) < q := by linarith
  have hfracNonneg : 0 ≤ 2 / (q : Real) ^ (4 : Nat) := by positivity
  have hqPow : (2 : Real) ≤ (q : Real) ^ (4 : Nat) := by
    nlinarith [sq_nonneg ((q : Real) ^ (2 : Nat) - 1)]
  have hfracOne : 2 / (q : Real) ^ (4 : Nat) ≤ 1 := by
    exact (div_le_one (by positivity)).mpr hqPow
  have hbeta0 : 0 ≤ beta := by
    dsimp only [beta]
    positivity
  have hbeta1 : beta ≤ 1 := by
    dsimp only [beta]
    have huLower : -1 ≤ 1 - 2 / (q : Real) ^ (4 : Nat) := by linarith
    have huUpper : 1 - 2 / (q : Real) ^ (4 : Nat) ≤ 1 := by linarith
    have huSq :
        (1 - 2 / (q : Real) ^ (4 : Nat)) ^ (2 : Nat) ≤ 1 := by
      nlinarith [sq_nonneg
        (1 - 2 / (q : Real) ^ (4 : Nat) - 1),
        sq_nonneg (1 - 2 / (q : Real) ^ (4 : Nat) + 1)]
    nlinarith [sq_nonneg
      ((1 - 2 / (q : Real) ^ (4 : Nat)) ^ (2 : Nat))]
  have herr : 0 ≤ err := by
    dsimp only [err]
    positivity
  have hexpand : 0 ≤ expand := by
    dsimp only [expand]
    positivity
  apply pi_harperPairedBarrier_finite_replacement
    P Q lower upper beta err expand (65 * (q : Real) - 1)
    hbeta0 hbeta1 herr hexpand
  · intro r hr
    let i : Fin m := ⟨r, hr⟩
    have hbase := hcorridor i
    have hrq : (r : Real) ≤ q := by
      exact_mod_cast (show r ≤ q by omega)
    have hsmall : 2 * (r : Real) * expand ≤ 2 := by
      dsimp only [expand]
      have hden : 0 < (q : Real) ^ (2 : Nat) := by positivity
      rw [show 2 * (r : Real) * (4 * (1 / (q : Real) ^ (2 : Nat))) =
        (8 * (r : Real)) / (q : Real) ^ (2 : Nat) by
          field_simp
          ring]
      apply (div_le_iff₀ hden).mpr
      nlinarith
    change upper i - lower i + 2 * (r : Real) * expand ≤
      65 * (q : Real) - 1
    linarith
  · intro i a b c d hab hcd habWidth hcdWidth
    dsimp only [P, Q, beta, expand, err]
    exact
      harperScheduledTwoHeightBallotClosedRectangleMass_le_driftedGaussian_cutoff
        y (start + i.val) q t s hq hab hcd habWidth hcdWidth
          (hfrequency i) (hendpoint i) (hcovariance i)


theorem harperScheduledScaledDriftedGaussianPath_real_le_independent
    (y start m q : Nat) (t s : Real) (hq : 1 ≤ q) (hmq : m ≤ q)
    (lower upper : Fin m → Real)
    (hdriftFirst : ∀ i : Fin m,
      |harperTwoHeightRelativeBlockDrift y
          (Problem520.harperScheduledPrimeBlock y (start + i.val))
          t s t t| ≤ 1 / (q : Real) ^ (2 : Nat))
    (hdriftSecond : ∀ i : Fin m,
      |harperTwoHeightRelativeBlockDrift y
          (Problem520.harperScheduledPrimeBlock y (start + i.val))
          t s s s| ≤ 1 / (q : Real) ^ (2 : Nat)) :
    (Measure.pi (fun i : Fin m ↦
      harperTwoHeightDriftedIndependentGaussianBlockLaw y
        (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s)).real
        (harperPairedPartialSumBarrierSet lower upper) ≤
      (Measure.pi (fun i : Fin m ↦
        harperTwoHeightIndependentGaussianBlockLaw y
          (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s)).real
        (harperPairedPartialSumBarrierSet
          (fun k ↦ lower k - 1 / (q : Real))
          (fun k ↦ upper k + 1 / (q : Real))) := by
  let G : Fin m → Measure (Real × Real) := fun i ↦
    harperTwoHeightIndependentGaussianBlockLaw y
      (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s
  let drift : Fin m → Real × Real := fun i ↦
    harperTwoHeightBallotBlockDrift y
      (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s
  have hqPos : (0 : Real) < q := by exact_mod_cast hq
  have hprefix
      (coord : (Real × Real) → Real)
      (hcoord : ∀ i : Fin m, |coord (drift i)| ≤
        1 / (q : Real) ^ (2 : Nat))
      (k : Fin m) :
      |∑ i ∈ Finset.Iic k, coord (drift i)| ≤ 1 / (q : Real) := by
    calc
      |∑ i ∈ Finset.Iic k, coord (drift i)| ≤
          ∑ i ∈ Finset.Iic k, |coord (drift i)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.Iic k,
          1 / (q : Real) ^ (2 : Nat) := by
        exact Finset.sum_le_sum fun i _hi ↦ hcoord i
      _ = ((k.val + 1 : Nat) : Real) *
          (1 / (q : Real) ^ (2 : Nat)) := by
        rw [Finset.sum_const, Fin.card_Iic, nsmul_eq_mul]
      _ ≤ (q : Real) * (1 / (q : Real) ^ (2 : Nat)) := by
        gcongr
        exact_mod_cast (show k.val + 1 ≤ q by omega)
      _ = 1 / (q : Real) := by field_simp
  have hfirst : ∀ k : Fin m,
      |∑ i ∈ Finset.Iic k, (drift i).1| ≤ 1 / (q : Real) := by
    apply hprefix Prod.fst
    intro i
    exact hdriftFirst i
  have hsecond : ∀ k : Fin m,
      |∑ i ∈ Finset.Iic k, (drift i).2| ≤ 1 / (q : Real) := by
    apply hprefix Prod.snd
    intro i
    exact hdriftSecond i
  have hmass := pi_translated_pairedBarrier_real_le_relaxed
    G drift lower upper (1 / (q : Real)) hfirst hsecond
  simpa only [G, drift, harperTwoHeightBallotBlockDrift,
    harperTwoHeightDriftedIndependentGaussianBlockLaw] using hmass


theorem harperScheduledTwoHeightScaledBarrierPath_le_independentGaussian
    (y start m q : Nat) (t s : Real)
    (lower upper : Fin m → Real)
    (hq : 4 ≤ q) (hmq : m ≤ q)
    (hcorridor : ∀ i, upper i - lower i ≤ 64 * (q : Real) + 1)
    (hfrequency : ∀ i : Fin m,
      4 * (q : Real) ^ (6 : Nat) ≤
        Real.sqrt
          (Problem520.harperBlockEndpoint (start + i.val) : Real))
    (hendpoint : ∀ i : Fin m,
      1048576 * (q : Real) ^ (48 : Nat) ≤
        Real.sqrt
          (Problem520.harperBlockEndpoint (start + i.val) : Real))
    (hcovariance : ∀ i : Fin m,
      |harperTwoHeightBlockCoordinateCovariance y
          (Problem520.harperScheduledPrimeBlock y (start + i.val))
          t s t s| ≤ 1 / (q : Real) ^ (40 : Nat))
    (hdriftFirst : ∀ i : Fin m,
      |harperTwoHeightRelativeBlockDrift y
          (Problem520.harperScheduledPrimeBlock y (start + i.val))
          t s t t| ≤ 1 / (q : Real) ^ (2 : Nat))
    (hdriftSecond : ∀ i : Fin m,
      |harperTwoHeightRelativeBlockDrift y
          (Problem520.harperScheduledPrimeBlock y (start + i.val))
          t s s s| ≤ 1 / (q : Real) ^ (2 : Nat)) :
    let beta : Real :=
      ((1 - 2 / (q : Real) ^ (4 : Nat)) ^ (2 : Nat)) ^ (2 : Nat)
    let D : Real :=
      (m : Real) * (4 * (1 / (q : Real) ^ (2 : Nat))) +
        1 / (q : Real)
    beta ^ m * (Measure.pi (fun i : Fin m ↦
      harperTwoHeightBallotBlockLaw y
        (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s)).real
          (harperPairedPartialSumBarrierSet lower upper) ≤
      (Measure.pi (fun i : Fin m ↦
        harperTwoHeightIndependentGaussianBlockLaw y
          (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s)).real
          (harperPairedPartialSumBarrierSet
            (fun k ↦ lower k - D) (fun k ↦ upper k + D)) +
        (m : Real) * (6 / (q : Real) ^ (4 : Nat)) := by
  dsimp only
  let expand : Real := 4 * (1 / (q : Real) ^ (2 : Nat))
  let D : Real := (m : Real) * expand + 1 / (q : Real)
  let Q : Fin m → Measure (Real × Real) := fun i ↦
    harperTwoHeightDriftedIndependentGaussianBlockLaw y
      (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s
  have hreplace := harperScheduledTwoHeightScaledBarrier_finiteReplacement
    y start m q t s lower upper hq hmq hcorridor
      hfrequency hendpoint hcovariance
  dsimp only at hreplace
  have hremove := harperScheduledScaledDriftedGaussianPath_real_le_independent
    y start m q t s (by omega) hmq
      (fun k ↦ lower k - (m : Real) * expand)
      (fun k ↦ upper k + (m : Real) * expand)
      hdriftFirst hdriftSecond
  have hlower :
      (fun k : Fin m ↦
        (lower k - (m : Real) * expand) - 1 / (q : Real)) =
        fun k ↦ lower k - D := by
    funext k
    dsimp only [D]
    ring
  have hupper :
      (fun k : Fin m ↦
        (upper k + (m : Real) * expand) + 1 / (q : Real)) =
        fun k ↦ upper k + D := by
    funext k
    dsimp only [D]
    ring
  rw [hlower, hupper] at hremove
  exact hreplace.trans (add_le_add hremove le_rfl)



theorem harperScheduledTwoHeightScaledArbitraryBarrier_real_le
    (y start m q : Nat) (t s : Real)
    (lower upper : Fin m → Real) (a : Real)
    (hm : 4 ≤ m) (hq : 4 ≤ q) (hmq : m ≤ q)
    (ha : 0 ≤ a) (hupperBarrier : ∀ k, upper k ≤ a)
    (hcorridor : ∀ i, upper i - lower i ≤ 64 * (q : Real) + 1)
    (hfrequency : ∀ i : Fin m,
      4 * (q : Real) ^ (6 : Nat) ≤
        Real.sqrt
          (Problem520.harperBlockEndpoint (start + i.val) : Real))
    (hendpoint : ∀ i : Fin m,
      1048576 * (q : Real) ^ (48 : Nat) ≤
        Real.sqrt
          (Problem520.harperBlockEndpoint (start + i.val) : Real))
    (hcovariance : ∀ i : Fin m,
      |harperTwoHeightBlockCoordinateCovariance y
          (Problem520.harperScheduledPrimeBlock y (start + i.val))
          t s t s| ≤ 1 / (q : Real) ^ (40 : Nat))
    (hdriftFirst : ∀ i : Fin m,
      |harperTwoHeightRelativeBlockDrift y
          (Problem520.harperScheduledPrimeBlock y (start + i.val))
          t s t t| ≤ 1 / (q : Real) ^ (2 : Nat))
    (hdriftSecond : ∀ i : Fin m,
      |harperTwoHeightRelativeBlockDrift y
          (Problem520.harperScheduledPrimeBlock y (start + i.val))
          t s s s| ≤ 1 / (q : Real) ^ (2 : Nat))
    (hvarianceFirst : ∀ i : Fin m,
      (1 / 3 : Real) <
          harperTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y (start + i.val))
            t s t t ∧
        harperTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y (start + i.val))
            t s t t < (3 / 8 : Real))
    (hvarianceSecond : ∀ i : Fin m,
      (1 / 3 : Real) <
          harperTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y (start + i.val))
            t s s s ∧
        harperTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y (start + i.val))
            t s s s < (3 / 8 : Real)) :
    (Measure.pi (fun i : Fin m ↦
      harperTwoHeightBallotBlockLaw y
        (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s)).real
        (harperPairedPartialSumBarrierSet lower upper) ≤
      5000 * (a + 4) ^ (2 : Nat) * (m : Real)⁻¹ := by
  let beta : Real :=
    ((1 - 2 / (q : Real) ^ (4 : Nat)) ^ (2 : Nat)) ^ (2 : Nat)
  let D : Real :=
    (m : Real) * (4 * (1 / (q : Real) ^ (2 : Nat))) +
      1 / (q : Real)
  let p : Real :=
    (Measure.pi (fun i : Fin m ↦
      harperTwoHeightBallotBlockLaw y
        (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s)).real
        (harperPairedPartialSumBarrierSet lower upper)
  have hpath :=
    harperScheduledTwoHeightScaledBarrierPath_le_independentGaussian
      y start m q t s lower upper hq hmq hcorridor
        hfrequency hendpoint hcovariance hdriftFirst hdriftSecond
  dsimp only at hpath
  let variance₁ : Fin m → NNReal := fun i ↦
    harperTwoHeightCoordinateVarianceNNReal y
      (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s t
  let variance₂ : Fin m → NNReal := fun i ↦
    harperTwoHeightCoordinateVarianceNNReal y
      (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s s
  have hmPos : 0 < m := by omega
  have hmR : (4 : Real) ≤ m := by exact_mod_cast hm
  have hqR : (4 : Real) ≤ q := by exact_mod_cast hq
  have hqPos : (0 : Real) < q := by positivity
  have hmPosR : (0 : Real) < m := by positivity
  have hmqR : (m : Real) ≤ q := by exact_mod_cast hmq
  have hqSq : (m : Real) ^ (2 : Nat) ≤ (q : Real) ^ (2 : Nat) := by
    gcongr
  have hDle : D ≤ 5 / (m : Real) := by
    dsimp only [D]
    have hratio :
        (m : Real) / (q : Real) ^ (2 : Nat) ≤ 1 / (m : Real) := by
      apply (div_le_iff₀ (by positivity : (0 : Real) <
        (q : Real) ^ (2 : Nat))).mpr
      rw [show 1 / (m : Real) * (q : Real) ^ (2 : Nat) =
        (q : Real) ^ (2 : Nat) / (m : Real) by ring]
      exact (le_div_iff₀ hmPosR).mpr (by nlinarith [hqSq])
    have hfirst :
        (m : Real) * (4 * (1 / (q : Real) ^ (2 : Nat))) ≤
          4 / (m : Real) := by
      calc
        _ = 4 * ((m : Real) / (q : Real) ^ (2 : Nat)) := by ring
        _ ≤ 4 * (1 / (m : Real)) := by gcongr
        _ = 4 / (m : Real) := by ring
    have hsecond : 1 / (q : Real) ≤ 1 / (m : Real) := by
      exact one_div_le_one_div_of_le hmPosR hmqR
    calc
      _ ≤ 4 / (m : Real) + 1 / (m : Real) :=
        (add_le_add) hfirst hsecond
      _ = 5 / (m : Real) := by ring
  have hDleTwo : D ≤ 2 := by
    have hfive : 5 / (m : Real) ≤ 2 := by
      apply (div_le_iff₀ hmPosR).mpr
      nlinarith
    exact hDle.trans hfive
  have hupperRelax (k : Fin m) : upper k + D ≤ a + 2 := by
    linarith [hupperBarrier k]
  have hlower₁ (i : Fin m) : (1 / 3 : NNReal) ≤ variance₁ i := by
    apply NNReal.coe_le_coe.mp
    change (1 / 3 : Real) ≤
      harperTwoHeightBlockCoordinateCovariance y
        (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s t t
    exact (hvarianceFirst i).1.le
  have hupper₁ (i : Fin m) : variance₁ i ≤ (3 / 8 : NNReal) := by
    apply NNReal.coe_le_coe.mp
    change harperTwoHeightBlockCoordinateCovariance y
        (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s t t ≤
      (3 / 8 : Real)
    exact (hvarianceFirst i).2.le
  have hlower₂ (i : Fin m) : (1 / 3 : NNReal) ≤ variance₂ i := by
    apply NNReal.coe_le_coe.mp
    change (1 / 3 : Real) ≤
      harperTwoHeightBlockCoordinateCovariance y
        (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s s s
    exact (hvarianceSecond i).1.le
  have hupper₂ (i : Fin m) : variance₂ i ≤ (3 / 8 : NNReal) := by
    apply NNReal.coe_le_coe.mp
    change harperTwoHeightBlockCoordinateCovariance y
        (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s s s ≤
      (3 / 8 : Real)
    exact (hvarianceSecond i).2.le
  have hgaussian := independentGaussianPairedBarrier_real_le
    m hmPos variance₁ variance₂
    (fun k ↦ lower k - D) (fun k ↦ upper k + D)
    (a + 2) (by linarith) hupperRelax
    hlower₁ hupper₁ hlower₂ hupper₂
  have hsum : a + 2 + 2 = a + 4 := by ring
  rw [hsum] at hgaussian
  have hgaussian' :
      (Measure.pi (fun i : Fin m ↦
        harperTwoHeightIndependentGaussianBlockLaw y
          (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s)).real
          (harperPairedPartialSumBarrierSet
            (fun k ↦ lower k - D) (fun k ↦ upper k + D)) ≤
        4096 * (a + 4) ^ (2 : Nat) * (m : Real)⁻¹ := by
    simpa only [variance₁, variance₂,
      harperTwoHeightIndependentGaussianBlockLaw] using hgaussian
  have hweighted : beta ^ m * p ≤
      4096 * (a + 4) ^ (2 : Nat) * (m : Real)⁻¹ +
        (m : Real) * (6 / (q : Real) ^ (4 : Nat)) := by
    dsimp only [beta, D, p]
    exact hpath.trans (add_le_add hgaussian' le_rfl)
  have herrSmall :
      (m : Real) * (6 / (q : Real) ^ (4 : Nat)) ≤
        6 / (m : Real) := by
    have hqSqLeFourth : (q : Real) ^ (2 : Nat) ≤
        (q : Real) ^ (4 : Nat) := by
      have hqSqOne : (1 : Real) ≤ (q : Real) ^ (2 : Nat) := by
        nlinarith [sq_nonneg ((q : Real) - 1)]
      calc
        (q : Real) ^ (2 : Nat) ≤
            (q : Real) ^ (2 : Nat) * (q : Real) ^ (2 : Nat) := by
          nlinarith
        _ = (q : Real) ^ (4 : Nat) := by ring
    have hmSqLeFourth : (m : Real) ^ (2 : Nat) ≤
        (q : Real) ^ (4 : Nat) := hqSq.trans hqSqLeFourth
    have hratio :
        (m : Real) / (q : Real) ^ (4 : Nat) ≤ 1 / (m : Real) := by
      apply (div_le_iff₀ (by positivity : (0 : Real) <
        (q : Real) ^ (4 : Nat))).mpr
      rw [show 1 / (m : Real) * (q : Real) ^ (4 : Nat) =
        (q : Real) ^ (4 : Nat) / (m : Real) by ring]
      exact (le_div_iff₀ hmPosR).mpr (by nlinarith [hmSqLeFourth])
    calc
      _ = 6 * ((m : Real) / (q : Real) ^ (4 : Nat)) := by ring
      _ ≤ 6 * (1 / (m : Real)) := by gcongr
      _ = 6 / (m : Real) := by ring
  have haSq : (16 : Real) ≤ (a + 4) ^ (2 : Nat) := by
    nlinarith [sq_nonneg a]
  have hright :
      4096 * (a + 4) ^ (2 : Nat) * (m : Real)⁻¹ +
          (m : Real) * (6 / (q : Real) ^ (4 : Nat)) ≤
        4375 * (a + 4) ^ (2 : Nat) * (m : Real)⁻¹ := by
    calc
      _ ≤ 4096 * (a + 4) ^ (2 : Nat) * (m : Real)⁻¹ +
          6 / (m : Real) := add_le_add le_rfl herrSmall
      _ = (4096 * (a + 4) ^ (2 : Nat) + 6) *
          (m : Real)⁻¹ := by field_simp
      _ ≤ (4375 * (a + 4) ^ (2 : Nat)) * (m : Real)⁻¹ := by
        gcongr
        nlinarith
      _ = _ := by ring
  have hretBase : (7 / 8 : Real) ≤
      1 - 8 / (q : Real) ^ (3 : Nat) := by
    have hden : 0 < (q : Real) ^ (3 : Nat) := by positivity
    have hqCube : (64 : Real) ≤ (q : Real) ^ (3 : Nat) := by
      calc
        (64 : Real) = (4 : Real) ^ (3 : Nat) := by norm_num
        _ ≤ (q : Real) ^ (3 : Nat) := by gcongr
    have hinv : 8 / (q : Real) ^ (3 : Nat) ≤ 1 / 8 := by
      apply (div_le_iff₀ hden).mpr
      nlinarith
    linarith
  have hret : (7 / 8 : Real) ≤ beta ^ m :=
    hretBase.trans (by
      dsimp only [beta]
      exact one_sub_eight_div_cube_le_harperTwoHeightCutoff_retention
        (m := m) (n := q) (by omega) hmq)
  have hp0 : 0 ≤ p := by
    dsimp only [p]
    exact measureReal_nonneg
  have hpScaled : (7 / 8 : Real) * p ≤
      4375 * (a + 4) ^ (2 : Nat) * (m : Real)⁻¹ :=
    (mul_le_mul_of_nonneg_right hret hp0).trans
      (hweighted.trans hright)
  change p ≤ 5000 * (a + 4) ^ (2 : Nat) * (m : Real)⁻¹
  have hscaledTarget :
      (7 / 8 : Real) *
          (5000 * (a + 4) ^ (2 : Nat) * (m : Real)⁻¹) =
        4375 * (a + 4) ^ (2 : Nat) * (m : Real)⁻¹ := by ring
  exact (mul_le_mul_iff_right₀ (by norm_num : (0 : Real) < 7 / 8)).mp (by
    rw [hscaledTarget]
    exact hpScaled)






theorem harperScheduledTwoHeightLogBallotSuffix_real_le
    (y start d m : Nat) (t s : Real)
    (hd : 0 < d) (hm : 4 ≤ m)
    (u : Fin d → Real × Real) (v : Fin m → Real × Real)
    (hfull : Fin.addCases u v ∈ harperPairedPartialSumBarrierSet
      (harper1144LogBallotLowerBarrier start (d + m))
      (harper1144LogBallotUpperBarrier (d + m)))
    (hfrequency : ∀ i : Fin m,
      4 * ((2 * (d + m) : Nat) : Real) ^ (6 : Nat) ≤
        Real.sqrt
          (Problem520.harperBlockEndpoint (start + d + i.val) : Real))
    (hendpoint : ∀ i : Fin m,
      1048576 * ((2 * (d + m) : Nat) : Real) ^ (48 : Nat) ≤
        Real.sqrt
          (Problem520.harperBlockEndpoint (start + d + i.val) : Real))
    (hcovariance : ∀ i : Fin m,
      |harperTwoHeightBlockCoordinateCovariance y
          (Problem520.harperScheduledPrimeBlock y (start + d + i.val))
          t s t s| ≤
        1 / ((2 * (d + m) : Nat) : Real) ^ (40 : Nat))
    (hdriftFirst : ∀ i : Fin m,
      |harperTwoHeightRelativeBlockDrift y
          (Problem520.harperScheduledPrimeBlock y (start + d + i.val))
          t s t t| ≤
        1 / ((2 * (d + m) : Nat) : Real) ^ (2 : Nat))
    (hdriftSecond : ∀ i : Fin m,
      |harperTwoHeightRelativeBlockDrift y
          (Problem520.harperScheduledPrimeBlock y (start + d + i.val))
          t s s s| ≤
        1 / ((2 * (d + m) : Nat) : Real) ^ (2 : Nat))
    (hvarianceFirst : ∀ i : Fin m,
      (1 / 3 : Real) <
          harperTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y (start + d + i.val))
            t s t t ∧
        harperTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y (start + d + i.val))
            t s t t < (3 / 8 : Real))
    (hvarianceSecond : ∀ i : Fin m,
      (1 / 3 : Real) <
          harperTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y (start + d + i.val))
            t s s s ∧
        harperTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y (start + d + i.val))
            t s s s < (3 / 8 : Real)) :
    (Measure.pi (fun i : Fin m ↦
      harperTwoHeightBallotBlockLaw y
        (Problem520.harperScheduledPrimeBlock y (start + d + i.val)) t s)).real
        (harperPairedPartialSumBarrierSet
          (harperPairedSuffixLower
            (harper1144LogBallotLowerBarrier start (d + m)) u)
          (harperPairedSuffixUpper
            (harper1144LogBallotUpperBarrier (d + m)) u)) ≤
      5000 * (64 * (d : Real) + 4) ^ (2 : Nat) * (m : Real)⁻¹ := by
  let q : Nat := 2 * (d + m)
  have hq : 4 ≤ q := by
    dsimp only [q]
    omega
  have hmq : m ≤ q := by
    dsimp only [q]
    omega
  apply harperScheduledTwoHeightScaledArbitraryBarrier_real_le
    y (start + d) m q t s
    (harperPairedSuffixLower
      (harper1144LogBallotLowerBarrier start (d + m)) u)
    (harperPairedSuffixUpper
      (harper1144LogBallotUpperBarrier (d + m)) u)
    (64 * (d : Real)) hm hq hmq (by positivity)
  · intro k
    exact harperPairedSuffixUpper_logBallot_le hd u v hfull k
  · intro k
    have hw := harperPairedSuffix_logBallot_corridorWidth_le
      hd u v hfull k
    dsimp only [q]
    norm_num only [Nat.cast_mul, Nat.cast_ofNat]
    linarith
  · simpa only [q, add_assoc] using hfrequency
  · simpa only [q, add_assoc] using hendpoint
  · simpa only [q, add_assoc] using hcovariance
  · simpa only [q, add_assoc] using hdriftFirst
  · simpa only [q, add_assoc] using hdriftSecond
  · simpa only [q, add_assoc] using hvarianceFirst
  · simpa only [q, add_assoc] using hvarianceSecond



def harperPairedLogBallotPrefixSet
    (start d m : Nat) : Set (Fin d → Real × Real) :=
  harperPairedPartialSumBarrierSet
    (fun k ↦ harper1144LogBallotLowerBarrier start (d + m)
      (Fin.castAdd m k))
    (fun k ↦ harper1144LogBallotUpperBarrier (d + m)
      (Fin.castAdd m k))

theorem harperScheduledAutomaticLowerBarrier_castAdd
    (start d m : Nat) (k : Fin d) :
    harperScheduledAutomaticLowerBarrier start (d + m) (Fin.castAdd m k) =
      harperScheduledAutomaticLowerBarrier start d k := by
  unfold harperScheduledAutomaticLowerBarrier
    Problem520.harperCumulativeCellWidth
  have hmoderate :
      (∑ i ∈ Finset.Iic (Fin.castAdd m k),
          Problem520.harperScheduledModerateRadius start (d + m) i) =
        ∑ i ∈ Finset.Iic k,
          Problem520.harperScheduledModerateRadius start d i := by
    rw [← map_Iic_castAdd_general k, Finset.sum_map]
    rfl
  have hwidth :
      (∑ i ∈ Finset.Iic (Fin.castAdd m k),
          Problem520.harperScheduledRelativeCellWidth start (d + m) i) =
        ∑ i ∈ Finset.Iic k,
          Problem520.harperScheduledRelativeCellWidth start d i := by
    rw [← map_Iic_castAdd_general k, Finset.sum_map]
    rfl
  rw [hmoderate, hwidth]

theorem harper1144LogBallotLowerBarrier_castAdd
    (start d m : Nat) (k : Fin d) :
    harper1144LogBallotLowerBarrier start (d + m) (Fin.castAdd m k) =
      harper1144LogBallotLowerBarrier start d k := by
  unfold harper1144LogBallotLowerBarrier
  rw [harperScheduledAutomaticLowerBarrier_castAdd]
  rfl


theorem harperPairedLogBallotPrefixSet_eq
    (start d m : Nat) :
    harperPairedLogBallotPrefixSet start d m =
      harperPairedPartialSumBarrierSet
        (harper1144LogBallotLowerBarrier start d)
        (harper1144LogBallotUpperBarrier d) := by
  unfold harperPairedLogBallotPrefixSet
  congr 1
  · funext k
    exact harper1144LogBallotLowerBarrier_castAdd start d m k

theorem measurableSet_harperPairedLogBallotPrefixSet
    (start d m : Nat) :
    MeasurableSet (harperPairedLogBallotPrefixSet start d m) := by
  exact measurableSet_harperPairedPartialSumBarrierSet _ _

theorem harperTwoHeightCubeLaw_logBallotPrefixInter_eq_pi
    (y start d m : Nat) (t s : Real) :
    (harperTwoHeightCubeLaw y t s).real
        (harper1144LogBallotCubeEvent y start d t ∩
          harper1144LogBallotCubeEvent y start d s) =
      (Measure.pi (fun i : Fin d ↦
        harperTwoHeightBallotBlockLaw y
          (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s)).real
        (harperPairedLogBallotPrefixSet start d m) := by
  have hproduct :=
    harperTwoHeightCubeLaw_real_preimage_scheduledBallotBlockVectors_eq_pi
      y start d t s
      (harperPairedPartialSumBarrierSet
        (harper1144LogBallotLowerBarrier start d)
        (harper1144LogBallotUpperBarrier d))
      (measurableSet_harperPairedPartialSumBarrierSet
        (harper1144LogBallotLowerBarrier start d)
        (harper1144LogBallotUpperBarrier d))
  rw [preimage_scheduledBallotBlockVectors_pairedLogBarrier_eq_inter] at hproduct
  rw [harperPairedLogBallotPrefixSet_eq]
  exact hproduct

theorem mem_harperPairedLogBallotPrefixSet_of_addCases_mem
    {start d m : Nat} (u : Fin d → Real × Real)
    (v : Fin m → Real × Real)
    (hfull : Fin.addCases u v ∈ harperPairedPartialSumBarrierSet
      (harper1144LogBallotLowerBarrier start (d + m))
      (harper1144LogBallotUpperBarrier (d + m))) :
    u ∈ harperPairedLogBallotPrefixSet start d m := by
  rcases hfull with ⟨hfirst, hsecond⟩
  change harperPairFirstPath (Fin.addCases u v) ∈
    Problem520.harperPartialSumBarrierSet
      (harper1144LogBallotLowerBarrier start (d + m))
      (harper1144LogBallotUpperBarrier (d + m)) at hfirst
  change harperPairSecondPath (Fin.addCases u v) ∈
    Problem520.harperPartialSumBarrierSet
      (harper1144LogBallotLowerBarrier start (d + m))
      (harper1144LogBallotUpperBarrier (d + m)) at hsecond
  rw [harperPairFirstPath_addCases,
    Problem520.mem_harperPartialSumBarrierSet] at hfirst
  rw [harperPairSecondPath_addCases,
    Problem520.mem_harperPartialSumBarrierSet] at hsecond
  change
    harperPairFirstPath u ∈ Problem520.harperPartialSumBarrierSet
        (fun k ↦ harper1144LogBallotLowerBarrier start (d + m)
          (Fin.castAdd m k))
        (fun k ↦ harper1144LogBallotUpperBarrier (d + m)
          (Fin.castAdd m k)) ∧
      harperPairSecondPath u ∈ Problem520.harperPartialSumBarrierSet
        (fun k ↦ harper1144LogBallotLowerBarrier start (d + m)
          (Fin.castAdd m k))
        (fun k ↦ harper1144LogBallotUpperBarrier (d + m)
          (Fin.castAdd m k))
  rw [Problem520.mem_harperPartialSumBarrierSet,
    Problem520.mem_harperPartialSumBarrierSet]
  constructor
  · intro k
    have hk := hfirst (Fin.castAdd m k)
    rw [harperPathPartialSum_addCases_castAdd] at hk
    exact hk
  · intro k
    have hk := hsecond (Fin.castAdd m k)
    rw [harperPathPartialSum_addCases_castAdd] at hk
    exact hk



theorem harperScheduledTwoHeightLogBallotProduct_real_le_prefix_mul
    (y start d m : Nat) (t s : Real)
    (hd : 0 < d) (hm : 4 ≤ m)
    (hfrequency : ∀ i : Fin m,
      4 * ((2 * (d + m) : Nat) : Real) ^ (6 : Nat) ≤
        Real.sqrt
          (Problem520.harperBlockEndpoint (start + d + i.val) : Real))
    (hendpoint : ∀ i : Fin m,
      1048576 * ((2 * (d + m) : Nat) : Real) ^ (48 : Nat) ≤
        Real.sqrt
          (Problem520.harperBlockEndpoint (start + d + i.val) : Real))
    (hcovariance : ∀ i : Fin m,
      |harperTwoHeightBlockCoordinateCovariance y
          (Problem520.harperScheduledPrimeBlock y (start + d + i.val))
          t s t s| ≤
        1 / ((2 * (d + m) : Nat) : Real) ^ (40 : Nat))
    (hdriftFirst : ∀ i : Fin m,
      |harperTwoHeightRelativeBlockDrift y
          (Problem520.harperScheduledPrimeBlock y (start + d + i.val))
          t s t t| ≤
        1 / ((2 * (d + m) : Nat) : Real) ^ (2 : Nat))
    (hdriftSecond : ∀ i : Fin m,
      |harperTwoHeightRelativeBlockDrift y
          (Problem520.harperScheduledPrimeBlock y (start + d + i.val))
          t s s s| ≤
        1 / ((2 * (d + m) : Nat) : Real) ^ (2 : Nat))
    (hvarianceFirst : ∀ i : Fin m,
      (1 / 3 : Real) <
          harperTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y (start + d + i.val))
            t s t t ∧
        harperTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y (start + d + i.val))
            t s t t < (3 / 8 : Real))
    (hvarianceSecond : ∀ i : Fin m,
      (1 / 3 : Real) <
          harperTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y (start + d + i.val))
            t s s s ∧
        harperTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y (start + d + i.val))
            t s s s < (3 / 8 : Real)) :
    (Measure.pi (fun i : Fin (d + m) ↦
      harperTwoHeightBallotBlockLaw y
        (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s)).real
        (harperPairedPartialSumBarrierSet
          (harper1144LogBallotLowerBarrier start (d + m))
          (harper1144LogBallotUpperBarrier (d + m))) ≤
      (Measure.pi (fun i : Fin d ↦
        harperTwoHeightBallotBlockLaw y
          (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s)).real
          (harperPairedLogBallotPrefixSet start d m) *
        (5000 * (64 * (d : Real) + 4) ^ (2 : Nat) * (m : Real)⁻¹) := by
  let M : Fin (d + m) → Measure (Real × Real) := fun i ↦
    harperTwoHeightBallotBlockLaw y
      (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s
  apply pi_real_le_prefixEvent_mul_of_suffix_fiberwise M
    (harperPairedPartialSumBarrierSet
      (harper1144LogBallotLowerBarrier start (d + m))
      (harper1144LogBallotUpperBarrier (d + m)))
    (measurableSet_harperPairedPartialSumBarrierSet _ _)
    (harperPairedLogBallotPrefixSet start d m)
    (measurableSet_harperPairedLogBallotPrefixSet start d m)
    (5000 * (64 * (d : Real) + 4) ^ (2 : Nat) * (m : Real)⁻¹)
  · intro u v huv
    exact mem_harperPairedLogBallotPrefixSet_of_addCases_mem u v huv
  · intro u _hu
    by_cases hcont : ∃ v : Fin m → Real × Real,
        Fin.addCases u v ∈ harperPairedPartialSumBarrierSet
          (harper1144LogBallotLowerBarrier start (d + m))
          (harper1144LogBallotUpperBarrier (d + m))
    · obtain ⟨v, hv⟩ := hcont
      have hsubset :
          {w : Fin m → Real × Real | Fin.addCases u w ∈
            harperPairedPartialSumBarrierSet
              (harper1144LogBallotLowerBarrier start (d + m))
              (harper1144LogBallotUpperBarrier (d + m))} ⊆
            harperPairedPartialSumBarrierSet
              (harperPairedSuffixLower
                (harper1144LogBallotLowerBarrier start (d + m)) u)
              (harperPairedSuffixUpper
                (harper1144LogBallotUpperBarrier (d + m)) u) := by
        intro w hw
        exact mem_harperPairedSuffixBarrier_of_addCases_mem _ _ u w hw
      have hsuffix := harperScheduledTwoHeightLogBallotSuffix_real_le
        y start d m t s hd hm u v hv hfrequency hendpoint hcovariance
          hdriftFirst hdriftSecond hvarianceFirst hvarianceSecond
      exact (measureReal_mono hsubset (measure_ne_top _ _)).trans (by
        simpa only [M, Fin.val_natAdd, add_assoc] using hsuffix)
    · have hempty :
          {w : Fin m → Real × Real | Fin.addCases u w ∈
            harperPairedPartialSumBarrierSet
              (harper1144LogBallotLowerBarrier start (d + m))
              (harper1144LogBallotUpperBarrier (d + m))} = ∅ := by
        ext w
        constructor
        · intro hw
          exact False.elim (hcont ⟨w, hw⟩)
        · intro hw
          exact False.elim hw
      rw [hempty, measureReal_empty]
      positivity




theorem exists_harper1144LogBallot_rooted_prefix_suffix_le :
    ∃ B > 0, ∃ J : Nat,
      ∀ start d m y : Nat, J + 1 ≤ start → 0 < d → 4 ≤ m →
        Problem520.harperBlockEndpoint (start + (d + m)) ≤ y →
          ∀ t ∈ harperLowerVerticalBand,
            ∀ s ∈ harperLowerVerticalBand,
              (∀ i : Fin m,
                4 * ((2 * (d + m) : Nat) : Real) ^ (6 : Nat) ≤
                  Real.sqrt
                    (Problem520.harperBlockEndpoint
                      (start + d + i.val) : Real)) →
              (∀ i : Fin m,
                1048576 * ((2 * (d + m) : Nat) : Real) ^ (48 : Nat) ≤
                  Real.sqrt
                    (Problem520.harperBlockEndpoint
                      (start + d + i.val) : Real)) →
              (∀ i : Fin m,
                |harperTwoHeightBlockCoordinateCovariance y
                    (Problem520.harperScheduledPrimeBlock y
                      (start + d + i.val)) t s t s| ≤
                  1 / ((2 * (d + m) : Nat) : Real) ^ (40 : Nat)) →
              (∀ i : Fin m,
                |harperTwoHeightRelativeBlockDrift y
                    (Problem520.harperScheduledPrimeBlock y
                      (start + d + i.val)) t s t t| ≤
                  1 / ((2 * (d + m) : Nat) : Real) ^ (2 : Nat)) →
              (∀ i : Fin m,
                |harperTwoHeightRelativeBlockDrift y
                    (Problem520.harperScheduledPrimeBlock y
                      (start + d + i.val)) t s s s| ≤
                  1 / ((2 * (d + m) : Nat) : Real) ^ (2 : Nat)) →
              (∀ i : Fin m,
                (1 / 3 : Real) <
                    harperTwoHeightBlockCoordinateCovariance y
                      (Problem520.harperScheduledPrimeBlock y
                        (start + d + i.val)) t s t t ∧
                  harperTwoHeightBlockCoordinateCovariance y
                      (Problem520.harperScheduledPrimeBlock y
                        (start + d + i.val)) t s t t < (3 / 8 : Real)) →
              (∀ i : Fin m,
                (1 / 3 : Real) <
                    harperTwoHeightBlockCoordinateCovariance y
                      (Problem520.harperScheduledPrimeBlock y
                        (start + d + i.val)) t s s s ∧
                  harperTwoHeightBlockCoordinateCovariance y
                      (Problem520.harperScheduledPrimeBlock y
                        (start + d + i.val)) t s s s < (3 / 8 : Real)) →
                let P := Problem520.harperScheduledPrimeRangeFrom y start d
                harperTwoHeightCorrelation y t s *
                    (harperTwoHeightCubeLaw y t s).real
                      (harper1144LogBallotCubeEvent y start (d + m) t ∩
                        harper1144LogBallotCubeEvent y start (d + m) s) ≤
                  ((B * (2 : Real) ^ d / (d : Real) ^ (4 : Nat)) *
                    harperSubsetCorrelation y Pᶜ t s) *
                      (5000 * (64 * (d : Real) + 4) ^ (2 : Nat) *
                        (m : Real)⁻¹) := by
  obtain ⟨B, hB, J, hroot⟩ :=
    exists_harper1144LogBallot_correlation_probability_le_powTwo_div_fourth_compl
  refine ⟨B, hB, J, ?_⟩
  intro start d m y hstart hd hm hy t ht s hs
    hfrequency hendpoint hcovariance hdriftFirst hdriftSecond
    hvarianceFirst hvarianceSecond
  dsimp only
  let C : Real :=
    5000 * (64 * (d : Real) + 4) ^ (2 : Nat) * (m : Real)⁻¹
  let M : Real := B * (2 : Real) ^ d / (d : Real) ^ (4 : Nat)
  have hprefixY : Problem520.harperBlockEndpoint (start + d) ≤ y := by
    apply (Problem520.strictMono_harperBlockEndpoint.monotone ?_).trans hy
    omega
  let last : Fin d := ⟨d - 1, by omega⟩
  have hlastVal : last.val + 1 = d := by
    dsimp only [last]
    omega
  have hprefixRoot := hroot start d y hstart hprefixY t ht s hs last
  dsimp only at hprefixRoot
  rw [hlastVal] at hprefixRoot
  have hprefixProduct :=
    harperScheduledTwoHeightLogBallotProduct_real_le_prefix_mul
      y start d m t s hd hm hfrequency hendpoint hcovariance
        hdriftFirst hdriftSecond hvarianceFirst hvarianceSecond
  have hfullEq :=
    harperTwoHeightCubeLaw_real_preimage_scheduledBallotBlockVectors_eq_pi
      y start (d + m) t s
      (harperPairedPartialSumBarrierSet
        (harper1144LogBallotLowerBarrier start (d + m))
        (harper1144LogBallotUpperBarrier (d + m)))
      (measurableSet_harperPairedPartialSumBarrierSet
        (harper1144LogBallotLowerBarrier start (d + m))
        (harper1144LogBallotUpperBarrier (d + m)))
  rw [preimage_scheduledBallotBlockVectors_pairedLogBarrier_eq_inter] at hfullEq
  have hprefixEq :=
    harperTwoHeightCubeLaw_logBallotPrefixInter_eq_pi
      y start d m t s
  have hprob :
      (harperTwoHeightCubeLaw y t s).real
          (harper1144LogBallotCubeEvent y start (d + m) t ∩
            harper1144LogBallotCubeEvent y start (d + m) s) ≤
        (harperTwoHeightCubeLaw y t s).real
          (harper1144LogBallotCubeEvent y start d t ∩
            harper1144LogBallotCubeEvent y start d s) * C := by
    rw [hfullEq, hprefixEq]
    simpa only [C] using hprefixProduct
  have hcorrNonneg : 0 ≤ harperTwoHeightCorrelation y t s :=
    (harperTwoHeightCorrelation_pos y t s).le
  have hCnonneg : 0 ≤ C := by
    dsimp only [C]
    positivity
  calc
    harperTwoHeightCorrelation y t s *
        (harperTwoHeightCubeLaw y t s).real
          (harper1144LogBallotCubeEvent y start (d + m) t ∩
            harper1144LogBallotCubeEvent y start (d + m) s) ≤
      harperTwoHeightCorrelation y t s *
        ((harperTwoHeightCubeLaw y t s).real
          (harper1144LogBallotCubeEvent y start d t ∩
            harper1144LogBallotCubeEvent y start d s) * C) :=
        mul_le_mul_of_nonneg_left hprob hcorrNonneg
    _ = (harperTwoHeightCorrelation y t s *
        (harperTwoHeightCubeLaw y t s).real
          (harper1144LogBallotCubeEvent y start d t ∩
            harper1144LogBallotCubeEvent y start d s)) * C := by ring
    _ ≤ (M * harperSubsetCorrelation y
        (Problem520.harperScheduledPrimeRangeFrom y start d)ᶜ t s) * C :=
      mul_le_mul_of_nonneg_right (by simpa only [M] using hprefixRoot) hCnonneg
    _ = _ := by rfl





theorem exists_harper1144LogBallot_rooted_commonPrefix_suffix_le :
    ∃ B > 0, ∃ J : Nat,
      ∀ start r d m y : Nat, J + 1 ≤ start → 0 < r → r ≤ d → 4 ≤ m →
        Problem520.harperBlockEndpoint (start + (d + m)) ≤ y →
          ∀ t ∈ harperLowerVerticalBand,
            ∀ s ∈ harperLowerVerticalBand,
              (∀ i : Fin m,
                4 * ((2 * (d + m) : Nat) : Real) ^ (6 : Nat) ≤
                  Real.sqrt
                    (Problem520.harperBlockEndpoint
                      (start + d + i.val) : Real)) →
              (∀ i : Fin m,
                1048576 * ((2 * (d + m) : Nat) : Real) ^ (48 : Nat) ≤
                  Real.sqrt
                    (Problem520.harperBlockEndpoint
                      (start + d + i.val) : Real)) →
              (∀ i : Fin m,
                |harperTwoHeightBlockCoordinateCovariance y
                    (Problem520.harperScheduledPrimeBlock y
                      (start + d + i.val)) t s t s| ≤
                  1 / ((2 * (d + m) : Nat) : Real) ^ (40 : Nat)) →
              (∀ i : Fin m,
                |harperTwoHeightRelativeBlockDrift y
                    (Problem520.harperScheduledPrimeBlock y
                      (start + d + i.val)) t s t t| ≤
                  1 / ((2 * (d + m) : Nat) : Real) ^ (2 : Nat)) →
              (∀ i : Fin m,
                |harperTwoHeightRelativeBlockDrift y
                    (Problem520.harperScheduledPrimeBlock y
                      (start + d + i.val)) t s s s| ≤
                  1 / ((2 * (d + m) : Nat) : Real) ^ (2 : Nat)) →
              (∀ i : Fin m,
                (1 / 3 : Real) <
                    harperTwoHeightBlockCoordinateCovariance y
                      (Problem520.harperScheduledPrimeBlock y
                        (start + d + i.val)) t s t t ∧
                  harperTwoHeightBlockCoordinateCovariance y
                      (Problem520.harperScheduledPrimeBlock y
                        (start + d + i.val)) t s t t < (3 / 8 : Real)) →
              (∀ i : Fin m,
                (1 / 3 : Real) <
                    harperTwoHeightBlockCoordinateCovariance y
                      (Problem520.harperScheduledPrimeBlock y
                        (start + d + i.val)) t s s s ∧
                  harperTwoHeightBlockCoordinateCovariance y
                      (Problem520.harperScheduledPrimeBlock y
                        (start + d + i.val)) t s s s < (3 / 8 : Real)) →
                let P := Problem520.harperScheduledPrimeRangeFrom y start r
                harperTwoHeightCorrelation y t s *
                    (harperTwoHeightCubeLaw y t s).real
                      (harper1144LogBallotCubeEvent y start (d + m) t ∩
                        harper1144LogBallotCubeEvent y start (d + m) s) ≤
                  ((B * (2 : Real) ^ r / (r : Real) ^ (4 : Nat)) *
                    harperSubsetCorrelation y Pᶜ t s) *
                      (5000 * (64 * (d : Real) + 4) ^ (2 : Nat) *
                        (m : Real)⁻¹) := by
  obtain ⟨B, hB, J, hroot⟩ :=
    exists_harper1144LogBallot_correlation_probability_le_powTwo_div_fourth_compl
  refine ⟨B, hB, J, ?_⟩
  intro start r d m y hstart hr hrd hm hy t ht s hs
    hfrequency hendpoint hcovariance hdriftFirst hdriftSecond
    hvarianceFirst hvarianceSecond
  dsimp only
  let C : Real :=
    5000 * (64 * (d : Real) + 4) ^ (2 : Nat) * (m : Real)⁻¹
  let M : Real := B * (2 : Real) ^ r / (r : Real) ^ (4 : Nat)
  have hprefixY : Problem520.harperBlockEndpoint (start + d) ≤ y := by
    apply (Problem520.strictMono_harperBlockEndpoint.monotone ?_).trans hy
    omega
  let commonLast : Fin d := ⟨r - 1, by omega⟩
  have hcommonLastVal : commonLast.val + 1 = r := by
    dsimp only [commonLast]
    omega
  have hprefixRoot := hroot start d y hstart hprefixY t ht s hs commonLast
  dsimp only at hprefixRoot
  rw [hcommonLastVal] at hprefixRoot
  have hprefixProduct :=
    harperScheduledTwoHeightLogBallotProduct_real_le_prefix_mul
      y start d m t s (hr.trans_le hrd) hm hfrequency hendpoint hcovariance
        hdriftFirst hdriftSecond hvarianceFirst hvarianceSecond
  have hfullEq :=
    harperTwoHeightCubeLaw_real_preimage_scheduledBallotBlockVectors_eq_pi
      y start (d + m) t s
      (harperPairedPartialSumBarrierSet
        (harper1144LogBallotLowerBarrier start (d + m))
        (harper1144LogBallotUpperBarrier (d + m)))
      (measurableSet_harperPairedPartialSumBarrierSet
        (harper1144LogBallotLowerBarrier start (d + m))
        (harper1144LogBallotUpperBarrier (d + m)))
  rw [preimage_scheduledBallotBlockVectors_pairedLogBarrier_eq_inter] at hfullEq
  have hprefixEq :=
    harperTwoHeightCubeLaw_logBallotPrefixInter_eq_pi
      y start d m t s
  have hprob :
      (harperTwoHeightCubeLaw y t s).real
          (harper1144LogBallotCubeEvent y start (d + m) t ∩
            harper1144LogBallotCubeEvent y start (d + m) s) ≤
        (harperTwoHeightCubeLaw y t s).real
          (harper1144LogBallotCubeEvent y start d t ∩
            harper1144LogBallotCubeEvent y start d s) * C := by
    rw [hfullEq, hprefixEq]
    simpa only [C] using hprefixProduct
  have hcorrNonneg : 0 ≤ harperTwoHeightCorrelation y t s :=
    (harperTwoHeightCorrelation_pos y t s).le
  have hCnonneg : 0 ≤ C := by
    dsimp only [C]
    positivity
  calc
    harperTwoHeightCorrelation y t s *
        (harperTwoHeightCubeLaw y t s).real
          (harper1144LogBallotCubeEvent y start (d + m) t ∩
            harper1144LogBallotCubeEvent y start (d + m) s) ≤
      harperTwoHeightCorrelation y t s *
        ((harperTwoHeightCubeLaw y t s).real
          (harper1144LogBallotCubeEvent y start d t ∩
            harper1144LogBallotCubeEvent y start d s) * C) :=
        mul_le_mul_of_nonneg_left hprob hcorrNonneg
    _ = (harperTwoHeightCorrelation y t s *
        (harperTwoHeightCubeLaw y t s).real
          (harper1144LogBallotCubeEvent y start d t ∩
            harper1144LogBallotCubeEvent y start d s)) * C := by ring
    _ ≤ (M * harperSubsetCorrelation y
        (Problem520.harperScheduledPrimeRangeFrom y start r)ᶜ t s) * C :=
      mul_le_mul_of_nonneg_right (by simpa only [M] using hprefixRoot) hCnonneg
    _ = _ := by rfl



theorem harperScheduledTwoHeightLogBallotProduct_real_le
    (y start d m : Nat) (t s : Real)
    (hd : 0 < d) (hm : 4 ≤ m)
    (hfrequency : ∀ i : Fin m,
      4 * ((2 * (d + m) : Nat) : Real) ^ (6 : Nat) ≤
        Real.sqrt
          (Problem520.harperBlockEndpoint (start + d + i.val) : Real))
    (hendpoint : ∀ i : Fin m,
      1048576 * ((2 * (d + m) : Nat) : Real) ^ (48 : Nat) ≤
        Real.sqrt
          (Problem520.harperBlockEndpoint (start + d + i.val) : Real))
    (hcovariance : ∀ i : Fin m,
      |harperTwoHeightBlockCoordinateCovariance y
          (Problem520.harperScheduledPrimeBlock y (start + d + i.val))
          t s t s| ≤
        1 / ((2 * (d + m) : Nat) : Real) ^ (40 : Nat))
    (hdriftFirst : ∀ i : Fin m,
      |harperTwoHeightRelativeBlockDrift y
          (Problem520.harperScheduledPrimeBlock y (start + d + i.val))
          t s t t| ≤
        1 / ((2 * (d + m) : Nat) : Real) ^ (2 : Nat))
    (hdriftSecond : ∀ i : Fin m,
      |harperTwoHeightRelativeBlockDrift y
          (Problem520.harperScheduledPrimeBlock y (start + d + i.val))
          t s s s| ≤
        1 / ((2 * (d + m) : Nat) : Real) ^ (2 : Nat))
    (hvarianceFirst : ∀ i : Fin m,
      (1 / 3 : Real) <
          harperTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y (start + d + i.val))
            t s t t ∧
        harperTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y (start + d + i.val))
            t s t t < (3 / 8 : Real))
    (hvarianceSecond : ∀ i : Fin m,
      (1 / 3 : Real) <
          harperTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y (start + d + i.val))
            t s s s ∧
        harperTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y (start + d + i.val))
            t s s s < (3 / 8 : Real)) :
    (Measure.pi (fun i : Fin (d + m) ↦
      harperTwoHeightBallotBlockLaw y
        (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s)).real
        (harperPairedPartialSumBarrierSet
          (harper1144LogBallotLowerBarrier start (d + m))
          (harper1144LogBallotUpperBarrier (d + m))) ≤
      5000 * (64 * (d : Real) + 4) ^ (2 : Nat) * (m : Real)⁻¹ := by
  let M : Fin (d + m) → Measure (Real × Real) := fun i ↦
    harperTwoHeightBallotBlockLaw y
      (Problem520.harperScheduledPrimeBlock y (start + i.val)) t s
  apply pi_real_le_of_suffix_fiberwise M
    (harperPairedPartialSumBarrierSet
      (harper1144LogBallotLowerBarrier start (d + m))
      (harper1144LogBallotUpperBarrier (d + m)))
    (measurableSet_harperPairedPartialSumBarrierSet
      (harper1144LogBallotLowerBarrier start (d + m))
      (harper1144LogBallotUpperBarrier (d + m)))
    (5000 * (64 * (d : Real) + 4) ^ (2 : Nat) * (m : Real)⁻¹)
  intro u
  by_cases hu : ∃ v : Fin m → Real × Real,
      Fin.addCases u v ∈ harperPairedPartialSumBarrierSet
        (harper1144LogBallotLowerBarrier start (d + m))
        (harper1144LogBallotUpperBarrier (d + m))
  · obtain ⟨v, hv⟩ := hu
    have hsubset :
        {w : Fin m → Real × Real | Fin.addCases u w ∈
          harperPairedPartialSumBarrierSet
            (harper1144LogBallotLowerBarrier start (d + m))
            (harper1144LogBallotUpperBarrier (d + m))} ⊆
          harperPairedPartialSumBarrierSet
            (harperPairedSuffixLower
              (harper1144LogBallotLowerBarrier start (d + m)) u)
            (harperPairedSuffixUpper
              (harper1144LogBallotUpperBarrier (d + m)) u) := by
      intro w hw
      exact mem_harperPairedSuffixBarrier_of_addCases_mem _ _ u w hw
    have hsuffix := harperScheduledTwoHeightLogBallotSuffix_real_le
      y start d m t s hd hm u v hv hfrequency hendpoint hcovariance
        hdriftFirst hdriftSecond hvarianceFirst hvarianceSecond
    exact (measureReal_mono hsubset (measure_ne_top _ _)).trans (by
      simpa only [M, Fin.val_natAdd, add_assoc] using hsuffix)
  · have hempty :
        {w : Fin m → Real × Real | Fin.addCases u w ∈
          harperPairedPartialSumBarrierSet
            (harper1144LogBallotLowerBarrier start (d + m))
            (harper1144LogBallotUpperBarrier (d + m))} = ∅ := by
      ext w
      constructor
      · intro hw
        exact False.elim (hu ⟨w, hw⟩)
      · intro hw
        exact False.elim hw
    rw [hempty, measureReal_empty]
    positivity



theorem harperTwoHeightLogBallotInter_split_le
    (y start d m : Nat) (t s : Real)
    (hd : 0 < d) (hm : 4 ≤ m)
    (hfrequency : ∀ i : Fin m,
      4 * ((2 * (d + m) : Nat) : Real) ^ (6 : Nat) ≤
        Real.sqrt
          (Problem520.harperBlockEndpoint (start + d + i.val) : Real))
    (hendpoint : ∀ i : Fin m,
      1048576 * ((2 * (d + m) : Nat) : Real) ^ (48 : Nat) ≤
        Real.sqrt
          (Problem520.harperBlockEndpoint (start + d + i.val) : Real))
    (hcovariance : ∀ i : Fin m,
      |harperTwoHeightBlockCoordinateCovariance y
          (Problem520.harperScheduledPrimeBlock y (start + d + i.val))
          t s t s| ≤
        1 / ((2 * (d + m) : Nat) : Real) ^ (40 : Nat))
    (hdriftFirst : ∀ i : Fin m,
      |harperTwoHeightRelativeBlockDrift y
          (Problem520.harperScheduledPrimeBlock y (start + d + i.val))
          t s t t| ≤
        1 / ((2 * (d + m) : Nat) : Real) ^ (2 : Nat))
    (hdriftSecond : ∀ i : Fin m,
      |harperTwoHeightRelativeBlockDrift y
          (Problem520.harperScheduledPrimeBlock y (start + d + i.val))
          t s s s| ≤
        1 / ((2 * (d + m) : Nat) : Real) ^ (2 : Nat))
    (hvarianceFirst : ∀ i : Fin m,
      (1 / 3 : Real) <
          harperTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y (start + d + i.val))
            t s t t ∧
        harperTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y (start + d + i.val))
            t s t t < (3 / 8 : Real))
    (hvarianceSecond : ∀ i : Fin m,
      (1 / 3 : Real) <
          harperTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y (start + d + i.val))
            t s s s ∧
        harperTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y (start + d + i.val))
            t s s s < (3 / 8 : Real)) :
    (harperTwoHeightCubeLaw y t s).real
        (harper1144LogBallotCubeEvent y start (d + m) t ∩
          harper1144LogBallotCubeEvent y start (d + m) s) ≤
      5000 * (64 * (d : Real) + 4) ^ (2 : Nat) * (m : Real)⁻¹ := by
  have hproduct :=
    harperTwoHeightCubeLaw_real_preimage_scheduledBallotBlockVectors_eq_pi
      y start (d + m) t s
      (harperPairedPartialSumBarrierSet
        (harper1144LogBallotLowerBarrier start (d + m))
        (harper1144LogBallotUpperBarrier (d + m)))
      (measurableSet_harperPairedPartialSumBarrierSet
        (harper1144LogBallotLowerBarrier start (d + m))
        (harper1144LogBallotUpperBarrier (d + m)))
  rw [preimage_scheduledBallotBlockVectors_pairedLogBarrier_eq_inter] at hproduct
  rw [hproduct]
  exact harperScheduledTwoHeightLogBallotProduct_real_le
    y start d m t s hd hm hfrequency hendpoint hcovariance
      hdriftFirst hdriftSecond hvarianceFirst hvarianceSecond




theorem pi_harperPairedBarrier_real_le_of_suffix
    {d m : Nat} (M : Fin (d + m) → Measure (Real × Real))
    [∀ i, IsProbabilityMeasure (M i)]
    (lower upper : Fin (d + m) → Real) (C : Real) (hC : 0 ≤ C)
    (hsuffix : ∀ u : Fin d → Real × Real,
      (∃ v : Fin m → Real × Real,
        Fin.addCases u v ∈ harperPairedPartialSumBarrierSet lower upper) →
      (Measure.pi (fun j : Fin m ↦ M (Fin.natAdd d j))).real
          (harperPairedPartialSumBarrierSet
            (harperPairedSuffixLower lower u)
            (harperPairedSuffixUpper upper u)) ≤ C) :
    (Measure.pi M).real (harperPairedPartialSumBarrierSet lower upper) ≤ C := by
  apply pi_real_le_of_suffix_fiberwise M
    (harperPairedPartialSumBarrierSet lower upper)
    (measurableSet_harperPairedPartialSumBarrierSet lower upper) C
  intro u
  by_cases hu : ∃ v : Fin m → Real × Real,
      Fin.addCases u v ∈ harperPairedPartialSumBarrierSet lower upper
  · have hsubset :
        {v : Fin m → Real × Real |
          Fin.addCases u v ∈ harperPairedPartialSumBarrierSet lower upper} ⊆
          harperPairedPartialSumBarrierSet
            (harperPairedSuffixLower lower u)
            (harperPairedSuffixUpper upper u) := by
      intro v hv
      exact mem_harperPairedSuffixBarrier_of_addCases_mem
        lower upper u v hv
    exact (measureReal_mono hsubset (measure_ne_top _ _)).trans
      (hsuffix u hu)
  · have hempty :
        {v : Fin m → Real × Real |
          Fin.addCases u v ∈ harperPairedPartialSumBarrierSet lower upper} =
          ∅ := by
      ext v
      constructor
      · intro hv
        exact False.elim (hu ⟨v, hv⟩)
      · intro hv
        exact False.elim hv
    rw [hempty, measureReal_empty]
    exact hC

end
end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceGapEnvelope.lean.
section

open Finset Set MeasureTheory
open scoped BigOperators Classical

namespace Erdos.Problem1144

noncomputable section



def candidateCovarianceGapCutoff (start stop : ℕ) (g : ℝ) : ℕ :=
  start + Nat.find (show ∃ n : ℕ, stop ≤ start + n ∨
    Problem520.invLog (Problem520.harperBlockEndpoint (start + n)) ≤ g from
      ⟨stop, Or.inl (Nat.le_add_left stop start)⟩)



def candidateCovarianceGapEnvelope (start stop : ℕ) (g : ℝ) : ℝ :=
  min (Real.log (Problem520.harperBlockEndpoint stop : ℝ))
    (max (Real.log (Problem520.harperBlockEndpoint start : ℝ))
      (2 / max g (Problem520.invLog (Problem520.harperBlockEndpoint stop))))

private theorem endpoint_invLog_antitone :
    Antitone (fun j => Problem520.invLog (Problem520.harperBlockEndpoint j)) := by
  intro a b hab
  apply inv_anti₀
  · exact Real.log_pos (by exact_mod_cast
      (show 1 < Problem520.harperBlockEndpoint a from
        lt_of_lt_of_le (by norm_num) (Problem520.harperBlockEndpoint_ge_sixteen a)))
  · exact Real.log_le_log (by exact_mod_cast Problem520.harperBlockEndpoint_pos a)
      (by exact_mod_cast Problem520.monotone_harperBlockEndpoint hab)




theorem candidate_covarianceGapCutoff_spec (start stop : ℕ) (hss : start ≤ stop) (g : ℝ) :
    let j := candidateCovarianceGapCutoff start stop g
    start ≤ j ∧ j ≤ stop ∧
      (j < stop → Problem520.invLog (Problem520.harperBlockEndpoint j) ≤ g) ∧
      (j = start ∨ g < 2 * Problem520.invLog (Problem520.harperBlockEndpoint j)) := by
  let h : ∃ n : ℕ, stop ≤ start + n ∨
      Problem520.invLog (Problem520.harperBlockEndpoint (start + n)) ≤ g :=
    ⟨stop, Or.inl (Nat.le_add_left stop start)⟩
  let n := Nat.find h
  change start ≤ start + n ∧ start + n ≤ stop ∧
    (start + n < stop → Problem520.invLog (Problem520.harperBlockEndpoint (start + n)) ≤ g) ∧
    (start + n = start ∨ g < 2 * Problem520.invLog (Problem520.harperBlockEndpoint (start + n)))
  have hn : n ≤ stop - start := Nat.find_min' h (Or.inl (by omega))
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro hj
    exact (Nat.find_spec h).resolve_left (by omega)
  · by_cases hn0 : n = 0
    · exact Or.inl (by omega)
    · right
      have hprev : ¬(stop ≤ start + (n - 1) ∨
          Problem520.invLog (Problem520.harperBlockEndpoint (start + (n - 1))) ≤ g) :=
        Nat.find_min h (by dsimp only [n]; omega)
      have heq : start + n = start + (n - 1) + 1 := by omega
      have hg : g < Problem520.invLog (Problem520.harperBlockEndpoint (start + (n - 1))) :=
        lt_of_not_ge (fun hle => hprev (Or.inr hle))
      rw [heq, Problem520.invLog_harperBlockEndpoint_eq, pow_succ]
      rw [Problem520.invLog_harperBlockEndpoint_eq] at hg
      nlinarith




theorem candidate_log_gapCutoff_le_envelope
    (start stop : ℕ) (hss : start ≤ stop) (g : ℝ) :
    Real.log (Problem520.harperBlockEndpoint (candidateCovarianceGapCutoff start stop g) : ℝ) ≤
      candidateCovarianceGapEnvelope start stop g := by
  let j := candidateCovarianceGapCutoff start stop g
  obtain ⟨hstart, hstop, _, hround⟩ := candidate_covarianceGapCutoff_spec start stop hss g
  have hlogj : 0 < Real.log (Problem520.harperBlockEndpoint j : ℝ) :=
    lt_of_lt_of_le zero_lt_one (Problem520.one_le_log_harperBlockEndpoint j)
  have hlogstop : 0 < Real.log (Problem520.harperBlockEndpoint stop : ℝ) :=
    lt_of_lt_of_le zero_lt_one (Problem520.one_le_log_harperBlockEndpoint stop)
  have htop : Real.log (Problem520.harperBlockEndpoint j : ℝ) ≤
      Real.log (Problem520.harperBlockEndpoint stop : ℝ) :=
    Real.log_le_log (by exact_mod_cast Problem520.harperBlockEndpoint_pos j)
      (by exact_mod_cast Problem520.monotone_harperBlockEndpoint hstop)
  apply le_min htop
  by_cases hg : g < Problem520.invLog (Problem520.harperBlockEndpoint stop)
  · have hmax : max g (Problem520.invLog (Problem520.harperBlockEndpoint stop)) =
        Problem520.invLog (Problem520.harperBlockEndpoint stop) := max_eq_right hg.le
    apply le_trans htop
    apply le_trans _ (le_max_right _ _)
    rw [hmax, Problem520.invLog, div_inv_eq_mul]
    linarith
  · have hgs : Problem520.invLog (Problem520.harperBlockEndpoint stop) ≤ g := le_of_not_gt hg
    have hgpos : 0 < g := (Problem520.invLog_harperBlockEndpoint_pos stop).trans_le hgs
    rw [max_eq_left hgs]
    rcases hround with hj | hr
    · simpa only [j, hj] using le_max_left
        (Real.log (Problem520.harperBlockEndpoint start : ℝ)) (2 / g)
    · apply le_trans _ (le_max_right _ _)
      apply (le_div_iff₀ hgpos).mpr
      have hr' : g * Real.log (Problem520.harperBlockEndpoint j : ℝ) < 2 := by
        dsimp only [Problem520.invLog] at hr
        have hh := (lt_div_iff₀ hlogj).mp (show g < 2 /
          Real.log (Problem520.harperBlockEndpoint j : ℝ) by simpa only [div_eq_mul_inv] using hr)
        exact hh
      nlinarith



theorem candidate_covarianceGapCutoff_ge_of_gap_lt
    (start stop a : ℕ) (hsa : start < a) (has : a ≤ stop) (g : ℝ)
    (hg : g < Problem520.invLog (Problem520.harperBlockEndpoint (a - 1))) :
    a ≤ candidateCovarianceGapCutoff start stop g := by
  obtain ⟨_, hjstop, hfit, _⟩ := candidate_covarianceGapCutoff_spec start stop (by omega) g
  by_contra h
  have hj : candidateCovarianceGapCutoff start stop g ≤ a - 1 := by omega
  have hfit' := hfit (by omega)
  have hmono := endpoint_invLog_antitone hj
  linarith



theorem candidate_continuous_gapEnvelope (start stop : ℕ) :
    Continuous (candidateCovarianceGapEnvelope start stop) := by
  apply continuous_const.min
  apply continuous_const.max
  apply continuous_const.div (continuous_id.max continuous_const)
  intro g
  exact ne_of_gt ((Problem520.invLog_harperBlockEndpoint_pos stop).trans_le (le_max_right _ _))

theorem candidate_gapEnvelope_nonneg (start stop : ℕ) (g : ℝ) :
    0 ≤ candidateCovarianceGapEnvelope start stop g := by
  apply le_min
  · exact (Problem520.one_le_log_harperBlockEndpoint stop).trans' (by norm_num)
  · exact (Problem520.one_le_log_harperBlockEndpoint start).trans' (by norm_num) |>.trans
      (le_max_left _ _)


theorem candidate_gapEnvelope_le_top (start stop : ℕ) (g : ℝ) :
    candidateCovarianceGapEnvelope start stop g ≤ Real.log (Problem520.harperBlockEndpoint stop : ℝ) :=
  min_le_left _ _

end

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperRankinEulerProduct.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace Erdos
namespace Problem1144

noncomputable section










noncomputable def harperRankinEulerDensity
    (y : ℕ) (a : ℝ) (omega : Problem520.Omega) (t : ℝ) : ℝ :=
  ∏ p ∈ (y + 1).primesBelow, harperRankinEulerFactor omega p a t

theorem harperRankinEulerDensity_nonneg
    (y : ℕ) (a : ℝ) (omega : Problem520.Omega) (t : ℝ) :
    0 ≤ harperRankinEulerDensity y a omega t := by
  unfold harperRankinEulerDensity
  exact Finset.prod_nonneg fun p hp ↦
    harperRankinEulerFactor_nonneg omega p a t


noncomputable def harperRankinPrimeEnergyNormalizer
    (y : ℕ) (a : ℝ) : ℝ :=
  ∏ p ∈ (y + 1).primesBelow, harperRankinEulerNormalizer p a

theorem harperRankinPrimeEnergyNormalizer_pos (y : ℕ) (a : ℝ) :
    0 < harperRankinPrimeEnergyNormalizer y a := by
  unfold harperRankinPrimeEnergyNormalizer
  exact Finset.prod_pos fun p hp ↦ harperRankinEulerNormalizer_pos p a


noncomputable def normalizedHarperRankinEulerDensity
    (y : ℕ) (a : ℝ) (omega : Problem520.Omega) (t : ℝ) : ℝ :=
  harperRankinEulerDensity y a omega t /
    harperRankinPrimeEnergyNormalizer y a


theorem harperRankinPrimeEnergyNormalizer_eq_cube
    (y : ℕ) (a : ℝ) :
    harperRankinPrimeEnergyNormalizer y a =
      harperRankinEnergyNormalizer y a := by
  unfold harperRankinPrimeEnergyNormalizer harperRankinEnergyNormalizer
  exact (Finset.prod_coe_sort ((y + 1).primesBelow)
    (fun p ↦ harperRankinEulerNormalizer p a)).symm

theorem harperRankinCubeDensity_harperPrimeRestriction
    (y : ℕ) (a t : ℝ) (omega : Problem520.Omega) :
    harperRankinCubeDensity y a t
        (Problem520.harperPrimeRestriction y omega) =
      harperRankinEulerDensity y a omega t := by
  unfold harperRankinCubeDensity harperRankinEulerDensity
    harperRankinCoordinateFactor
  calc
    (∏ p : Problem520.HarperPrimeIndex y,
        harperRankinEulerFactor
          (fun _ ↦ Problem520.harperPrimeRestriction y omega p) p.1 a t) =
        ∏ p : Problem520.HarperPrimeIndex y,
          harperRankinEulerFactor omega p.1 a t := by
      apply Finset.prod_congr rfl
      intro p hp
      cases hsign : omega p.1 <;>
        simp [harperRankinEulerFactor, Problem520.ε,
          Problem520.harperPrimeRestriction, hsign]
    _ = ∏ p ∈ (y + 1).primesBelow,
        harperRankinEulerFactor omega p a t :=
      Finset.prod_coe_sort ((y + 1).primesBelow)
        (fun p ↦ harperRankinEulerFactor omega p a t)

theorem normalizedHarperRankinCubeDensity_harperPrimeRestriction
    (y : ℕ) (a t : ℝ) (omega : Problem520.Omega) :
    normalizedHarperRankinCubeDensity y a t
        (Problem520.harperPrimeRestriction y omega) =
      normalizedHarperRankinEulerDensity y a omega t := by
  unfold normalizedHarperRankinCubeDensity
    normalizedHarperRankinEulerDensity
  rw [harperRankinCubeDensity_harperPrimeRestriction,
    harperRankinPrimeEnergyNormalizer_eq_cube]


theorem integral_harperRankinTiltedCubeLaw_eq_omega
    (y : ℕ) (a t : ℝ)
    (g : Problem520.HarperPrimeCube y → ℝ) :
    (∫ eta, g eta ∂harperRankinTiltedCubeLaw y a t) =
      ∫ omega,
        normalizedHarperRankinEulerDensity y a omega t *
          g (Problem520.harperPrimeRestriction y omega) ∂Problem520.μ := by
  calc
    (∫ eta, g eta ∂harperRankinTiltedCubeLaw y a t) =
        ∫ eta, normalizedHarperRankinCubeDensity y a t eta * g eta
          ∂Measure.pi (fun _ : Problem520.HarperPrimeIndex y ↦
            Problem520.coin) :=
      integral_harperRankinTiltedCubeLaw_eq y a t g
    _ = ∫ omega,
        normalizedHarperRankinEulerDensity y a omega t *
          g (Problem520.harperPrimeRestriction y omega) ∂Problem520.μ := by
      rw [← Problem520.integral_comp_harperPrimeRestriction_mu y
        (fun eta ↦ normalizedHarperRankinCubeDensity y a t eta * g eta)]
      apply integral_congr_ae
      exact ae_of_all Problem520.μ fun omega ↦ by
        change normalizedHarperRankinCubeDensity y a t
            (Problem520.harperPrimeRestriction y omega) *
              g (Problem520.harperPrimeRestriction y omega) =
          normalizedHarperRankinEulerDensity y a omega t *
            g (Problem520.harperPrimeRestriction y omega)
        rw [normalizedHarperRankinCubeDensity_harperPrimeRestriction]


theorem harperRankinTiltedCubeLaw_real_apply_eq_omega
    (y : ℕ) (a t : ℝ)
    (A : Set (Problem520.HarperPrimeCube y)) :
    (harperRankinTiltedCubeLaw y a t).real A =
      ∫ omega in Problem520.harperPrimeRestriction y ⁻¹' A,
        normalizedHarperRankinEulerDensity y a omega t ∂Problem520.μ := by
  have hA : MeasurableSet A := Set.toFinite A |>.measurableSet
  have hpre : MeasurableSet
      (Problem520.harperPrimeRestriction y ⁻¹' A) :=
    hA.preimage (Problem520.measurable_harperPrimeRestriction y)
  rw [← integral_indicator_one (μ := harperRankinTiltedCubeLaw y a t) hA,
    integral_harperRankinTiltedCubeLaw_eq_omega]
  rw [← integral_indicator hpre]
  apply integral_congr_ae
  exact ae_of_all Problem520.μ fun omega ↦ by
    by_cases hmem : Problem520.harperPrimeRestriction y omega ∈ A
    · simp [Set.indicator_of_mem, hmem]
    · simp [Set.indicator_of_notMem, hmem]


end

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperShiftedLatticeSuffix.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section














def harperPairedRelaxedPartialSumBarrierSet {n : Nat}
    (lower upper : Fin n → Real) : Set (Fin n → Real × Real) :=
  harperPairedPartialSumBarrierSet
    (fun k ↦ lower k - 1) (fun k ↦ upper k + 1)




theorem coordinateNeighborhood_pairedBarrier_subset_relaxed
    {n : Nat} (lower upper epsilon : Fin n → Real)
    (hepsilon : ∀ i, 0 ≤ epsilon i)
    (hsum : (∑ i, epsilon i) ≤ 1) :
    harperPairPathCoordinateNeighborhood
        (harperPairedPartialSumBarrierSet lower upper) epsilon ⊆
      harperPairedRelaxedPartialSumBarrierSet lower upper := by
  intro y hy
  obtain ⟨x, hx, hcoordinate⟩ := hy
  have hxPair :
      (fun i ↦ (x i).1) ∈
          Problem520.harperPartialSumBarrierSet lower upper ∧
        (fun i ↦ (x i).2) ∈
          Problem520.harperPartialSumBarrierSet lower upper := hx
  have hinside (b : Bool) :
      (fun i ↦ if b then (y i).2 else (y i).1) ∈
        Problem520.harperPartialSumBarrierSet
          (fun k ↦ lower k - 1) (fun k ↦ upper k + 1) := by
    let xp : Fin n → Real := fun i ↦ if b then (x i).2 else (x i).1
    let yp : Fin n → Real := fun i ↦ if b then (y i).2 else (y i).1
    have hxp : xp ∈ Problem520.harperPartialSumBarrierSet lower upper := by
      cases b with
      | false => simpa only [xp, Bool.false_eq_true, if_false] using hxPair.1
      | true => simpa only [xp, if_true] using hxPair.2
    have hcoord : ∀ i, |yp i - xp i| ≤ epsilon i := by
      intro i
      cases b with
      | false => simpa only [yp, xp, Bool.false_eq_true, if_false] using (hcoordinate i).1
      | true => simpa only [yp, xp, if_true] using (hcoordinate i).2
    intro k
    have hdiff := abs_harperPathPartialSum_sub_le_total_of_coordinatewise
      hepsilon hcoord k
    have hdiff' :
        |Problem520.harperPathPartialSum yp k -
            Problem520.harperPathPartialSum xp k| ≤ 1 :=
      hdiff.trans hsum
    have hxbounds :=
      Problem520.mem_harperPartialSumBarrierSet.mp hxp k
    have hdiffBounds := abs_le.mp hdiff'
    change
      lower k - 1 ≤ Problem520.harperPathPartialSum yp k ∧
        Problem520.harperPathPartialSum yp k ≤ upper k + 1
    constructor <;> linarith
  change
    (fun i ↦ (y i).1) ∈
        Problem520.harperPartialSumBarrierSet
          (fun k ↦ lower k - 1) (fun k ↦ upper k + 1) ∧
      (fun i ↦ (y i).2) ∈
        Problem520.harperPartialSumBarrierSet
          (fun k ↦ lower k - 1) (fun k ↦ upper k + 1)
  exact ⟨by simpa using hinside false, by simpa using hinside true⟩





theorem exists_harperScheduledTwoHeightPairedBarrier_le_gaussianRelaxed :
    ∃ J : Nat, ∀ shell start n y : Nat,
      J + (shell + 1) ≤ start →
      Problem520.harperBlockEndpoint (start + n) ≤ y →
        ∀ t ∈ harperLowerVerticalBand,
          ∀ s ∈ harperLowerVerticalBand,
            (1 / 2 : Real) ^ (shell + 1) < |t - s| →
              ∀ lower upper R : Fin n → Real,
                (∀ x ∈ harperPairedPartialSumBarrierSet lower upper,
                  ∀ i, |(x i).1| ≤ R i ∧ |(x i).2| ≤ R i) →
                (∀ i, 2 * R i + 5 ≤
                  (1 / 16 : Real) *
                    Real.sqrt (((2 ^ (start + i.val) : Nat) : Real))) →
                (Measure.pi (fun i : Fin n ↦
                  harperTwoHeightPrimeBlockVectorLaw y
                    (Problem520.harperScheduledPrimeBlock y
                      (start + i.val)) t s)).real
                    (harperPairedPartialSumBarrierSet lower upper) ≤
                  4 * Real.exp 4 *
                    (Measure.pi (fun i : Fin n ↦
                      harperTwoHeightGaussianLaw y
                        (Problem520.harperScheduledPrimeBlock y
                          (start + i.val)) t s)).real
                      (harperPairedRelaxedPartialSumBarrierSet lower upper) := by
  obtain ⟨Jpath, hpath⟩ :=
    exists_harperScheduledTwoHeightRelativeShiftedPath_le
  let J := max 6 Jpath
  refine ⟨J, ?_⟩
  intro shell start n y hstart hy t ht s hs hsep lower upper R
    hcoordinate hmoderate
  have hstartSix : 6 ≤ start := by
    dsimp only [J] at hstart
    omega
  have hstartPath : Jpath + (shell + 1) ≤ start := by
    dsimp only [J] at hstart
    omega
  let delta : Fin n → Real := fun i ↦
    Problem520.harperScheduledRelativeIntervalWidth (start + i.val)
  let h : Fin n → Real := fun i ↦
    harperScheduledBivariateExpansionRadius (start + i.val)
  let period : Fin n → Real := fun i ↦
    harperShiftedLatticePeriod (delta i) (h i)
  have hdelta (i : Fin n) : 0 ≤ delta i :=
    (Problem520.harperScheduledRelativeIntervalWidth_pos _).le
  have hh (i : Fin n) : 0 ≤ h i :=
    (harperScheduledBivariateExpansionRadius_pos _).le
  have hperiodPos (i : Fin n) : 0 < period i := by
    dsimp only [period, delta, h, harperShiftedLatticePeriod]
    exact add_pos_of_pos_of_nonneg
      (Problem520.harperScheduledRelativeIntervalWidth_pos _)
      (mul_nonneg (by norm_num)
        (harperScheduledBivariateExpansionRadius_pos _).le)
  have hbounded :
      ∀ x ∈ harperPairedPartialSumBarrierSet lower upper, ∀ i,
        (x i).1 ∈ Icc (-(R i)) (R i) ∧
          (x i).2 ∈ Icc (-(R i)) (R i) := by
    intro x hx i
    exact ⟨abs_le.mp (hcoordinate x hx i).1,
      abs_le.mp (hcoordinate x hx i).2⟩
  have hgeometry :
      ∀ phi : Fin n → UnitAddCircle × UnitAddCircle,
        ∃ active : Finset (Fin n → Int × Int),
          harperPairedPartialSumBarrierSet lower upper ∩
              harperShiftedPairPathCoreSet delta h phi ⊆
            ⋃ z ∈ active,
              harperShiftedPairPathCoreCell delta h phi z ∧
          (∀ z ∈ active, ∀ i,
            let j := start + i.val
            let delta :=
              Problem520.harperScheduledRelativeIntervalWidth j
            let h := harperScheduledBivariateExpansionRadius j
            let a := ((z i).1 : Real) +
              harperUnitPhaseRepresentative (phi i).1
            let b := ((z i).2 : Real) +
              harperUnitPhaseRepresentative (phi i).2
            |a * harperShiftedLatticePeriod delta h| +
                |b * harperShiftedLatticePeriod delta h| + 3 ≤
              (1 / 16 : Real) *
                Real.sqrt (((2 ^ j : Nat) : Real))) ∧
          (⋃ z ∈ active,
              harperShiftedPairPathFullCell delta h phi z) ⊆
            harperPairedRelaxedPartialSumBarrierSet lower upper := by
    intro phi
    obtain ⟨active, hcover, hmeets⟩ :=
      exists_finite_shiftedPairPathCoreCell_cover_of_bounded
        (harperPairedPartialSumBarrierSet lower upper)
        delta h R phi (fun i ↦ by
          simpa only [period] using hperiodPos i) hbounded
    refine ⟨active, hcover, ?_, ?_⟩
    · intro z hz i
      dsimp only
      obtain ⟨x, hxBarrier, hxCell⟩ := hmeets z hz
      have hxAll :
          (x i).1 ∈ harperShiftedCoreCell
              (delta i) (h i) (phi i).1 (z i).1 ∧
            (x i).2 ∈ harperShiftedCoreCell
              (delta i) (h i) (phi i).2 (z i).2 := by
        simpa only [harperShiftedPairPathCoreCell, Set.mem_pi,
          Set.mem_univ, forall_const, harperShiftedPairCoreCell,
          Set.mem_prod] using hxCell i
      have hdeltaOne : delta i ≤ 1 := by
        exact Problem520.harperScheduledRelativeIntervalWidth_le_one _
      have ha := abs_shiftedCoreCell_lower_le_abs_add_delta
        (hdelta i) hxAll.1
      have hb := abs_shiftedCoreCell_lower_le_abs_add_delta
        (hdelta i) hxAll.2
      have hxBound := hcoordinate x hxBarrier i
      have hmod := hmoderate i
      dsimp only [delta, h] at ha hb ⊢
      calc
        |(((z i).1 : Real) +
              harperUnitPhaseRepresentative (phi i).1) *
            harperShiftedLatticePeriod
              (Problem520.harperScheduledRelativeIntervalWidth
                (start + i.val))
              (harperScheduledBivariateExpansionRadius
                (start + i.val))| +
          |(((z i).2 : Real) +
              harperUnitPhaseRepresentative (phi i).2) *
            harperShiftedLatticePeriod
              (Problem520.harperScheduledRelativeIntervalWidth
                (start + i.val))
              (harperScheduledBivariateExpansionRadius
                (start + i.val))| + 3 ≤
            2 * R i + 5 := by
              nlinarith
        _ ≤ (1 / 16 : Real) *
            Real.sqrt (((2 ^ (start + i.val) : Nat) : Real)) := hmod
    · apply (iUnion_fullCells_subset_coordinateNeighborhood_of_meets
          (harperPairedPartialSumBarrierSet lower upper)
          delta h phi active hdelta hh hmeets).trans
      apply coordinateNeighborhood_pairedBarrier_subset_relaxed
        lower upper period
      · intro i
        exact (hperiodPos i).le
      · dsimp only [period, delta, h]
        exact sum_harperScheduled_shiftedLatticePeriod_le_one hstartSix
  have hraw := hpath shell start n y hstartPath hy t ht s hs hsep
    (harperPairedPartialSumBarrierSet lower upper)
    (harperPairedRelaxedPartialSumBarrierSet lower upper)
    (measurableSet_harperPairedPartialSumBarrierSet lower upper)
    (by simpa only [delta, h] using hgeometry)
  apply le_four_mul_exp_four_of_harperScheduled_products
    (start := start) (n := n) hstartSix
    measureReal_nonneg measureReal_nonneg
  simpa only [harperPairedRelaxedPartialSumBarrierSet] using hraw





theorem abs_coordinate_le_of_suffix_partialSum_guard
    {d n : Nat} (omega : Fin n → Real)
    (hlower : ∀ k : Fin n,
      -64 * ((d + k.val + 1 : Nat) : Real) - 1 ≤
        Problem520.harperPathPartialSum omega k)
    (hupper : ∀ k : Fin n,
      Problem520.harperPathPartialSum omega k ≤ 64 * (d : Real))
    (i : Fin n) :
    |omega i| ≤ 128 * ((d + i.val + 1 : Nat) : Real) + 2 := by
  have habsSum (k : Fin n) :
      |Problem520.harperPathPartialSum omega k| ≤
        64 * ((d + k.val + 1 : Nat) : Real) + 1 := by
    rw [abs_le]
    constructor
    · linarith [hlower k]
    · have hdleNat : d ≤ d + k.val + 1 := by omega
      have hdle : (d : Real) ≤ ((d + k.val + 1 : Nat) : Real) := by
        exact_mod_cast hdleNat
      linarith [hupper k]
  by_cases hi : i.val = 0
  · have hset : Finset.Iic i = {i} := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_singleton]
      constructor
      · intro hji
        apply Fin.eq_of_val_eq
        have hj0 : j.val = 0 := by omega
        exact hj0.trans hi.symm
      · rintro rfl
        exact le_rfl
    have hiBound := habsSum i
    unfold Problem520.harperPathPartialSum at hiBound
    rw [hset, Finset.sum_singleton] at hiBound
    have hnonneg : 0 ≤ 64 * ((d + i.val + 1 : Nat) : Real) + 1 := by
      positivity
    nlinarith
  · let p : Fin n := ⟨i.val - 1, by omega⟩
    have hset : Finset.Iic i = insert i (Finset.Iic p) := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_insert]
      constructor
      · intro hj
        by_cases hji : j = i
        · exact Or.inl hji
        · right
          change j.val ≤ p.val
          dsimp only [p]
          have hne : j.val ≠ i.val := by
            intro heq
            exact hji (Fin.eq_of_val_eq heq)
          omega
      · rintro (rfl | hj)
        · exact le_rfl
        · exact hj.trans (by
            change p.val ≤ i.val
            dsimp only [p]
            omega)
    have hinot : i ∉ Finset.Iic p := by
      simp only [Finset.mem_Iic]
      change ¬ i.val ≤ p.val
      dsimp only [p]
      omega
    have hsplit :
        Problem520.harperPathPartialSum omega i =
          omega i + Problem520.harperPathPartialSum omega p := by
      unfold Problem520.harperPathPartialSum
      rw [hset, Finset.sum_insert hinot]
    have hcoord : omega i =
        Problem520.harperPathPartialSum omega i -
          Problem520.harperPathPartialSum omega p := by
      linarith
    rw [hcoord]
    calc
      |Problem520.harperPathPartialSum omega i -
          Problem520.harperPathPartialSum omega p| ≤
          |Problem520.harperPathPartialSum omega i| +
            |Problem520.harperPathPartialSum omega p| := abs_sub _ _
      _ ≤ (64 * ((d + i.val + 1 : Nat) : Real) + 1) +
          (64 * ((d + p.val + 1 : Nat) : Real) + 1) := by
        exact add_le_add (habsSum i) (habsSum p)
      _ ≤ 128 * ((d + i.val + 1 : Nat) : Real) + 2 := by
        have hp : d + p.val + 1 ≤ d + i.val + 1 := by
          dsimp only [p]
          omega
        exact_mod_cast (show
          (64 * (d + i.val + 1) + 1) +
              (64 * (d + p.val + 1) + 1) ≤
            128 * (d + i.val + 1) + 2 by omega)



theorem abs_coordinates_le_of_mem_harperPairedSuffix_logBallot
    {start d m : Nat} (hd : 0 < d)
    (u : Fin d → Real × Real) (v : Fin m → Real × Real)
    (hfull : Fin.addCases u v ∈ harperPairedPartialSumBarrierSet
      (harper1144LogBallotLowerBarrier start (d + m))
      (harper1144LogBallotUpperBarrier (d + m)))
    (x : Fin m → Real × Real)
    (hx : x ∈ harperPairedPartialSumBarrierSet
      (harperPairedSuffixLower
        (harper1144LogBallotLowerBarrier start (d + m)) u)
      (harperPairedSuffixUpper
        (harper1144LogBallotUpperBarrier (d + m)) u))
    (i : Fin m) :
    |(x i).1| ≤ 128 * ((d + i.val + 1 : Nat) : Real) + 2 ∧
      |(x i).2| ≤ 128 * ((d + i.val + 1 : Nat) : Real) + 2 := by
  let lower := harperPairedSuffixLower
    (harper1144LogBallotLowerBarrier start (d + m)) u
  let upper := harperPairedSuffixUpper
    (harper1144LogBallotUpperBarrier (d + m)) u
  have hxPair :
      (fun k ↦ (x k).1) ∈
          Problem520.harperPartialSumBarrierSet lower upper ∧
        (fun k ↦ (x k).2) ∈
          Problem520.harperPartialSumBarrierSet lower upper := hx
  have hlower (k : Fin m) :
      -64 * ((d + k.val + 1 : Nat) : Real) - 1 ≤ lower k := by
    exact
      neg_sixtyFour_mul_suffixElapsed_sub_one_le_harperPairedSuffixLower_logBallot
        hd u v hfull k
  have hupper (k : Fin m) : upper k ≤ 64 * (d : Real) := by
    exact harperPairedSuffixUpper_logBallot_le hd u v hfull k
  constructor
  · apply abs_coordinate_le_of_suffix_partialSum_guard
      (fun k ↦ (x k).1)
    · intro k
      exact (hlower k).trans
        (Problem520.mem_harperPartialSumBarrierSet.mp hxPair.1 k).1
    · intro k
      exact (Problem520.mem_harperPartialSumBarrierSet.mp hxPair.1 k).2.trans
        (hupper k)
  · apply abs_coordinate_le_of_suffix_partialSum_guard
      (fun k ↦ (x k).2)
    · intro k
      exact (hlower k).trans
        (Problem520.mem_harperPartialSumBarrierSet.mp hxPair.2 k).1
    · intro k
      exact (Problem520.mem_harperPartialSumBarrierSet.mp hxPair.2 k).2.trans
        (hupper k)

private theorem scheduled_moderate_suffix_nat_bound (i : Nat) :
    (4096 * (i + 1) + 144) ^ 2 ≤ 2 ^ (30 + i) := by
  by_cases hi : i < 2
  · interval_cases i <;> norm_num
  · have hi2 : 2 ≤ i := by omega
    induction i, hi2 using Nat.le_induction with
    | base => norm_num
    | succ i hi ih =>
        have hgrowth :
            (4096 * (i + 1 + 1) + 144) ^ 2 ≤
              2 * (4096 * (i + 1) + 144) ^ 2 := by
          nlinarith
        calc
          (4096 * (i + 1 + 1) + 144) ^ 2 ≤
              2 * (4096 * (i + 1) + 144) ^ 2 := hgrowth
          _ ≤ 2 * 2 ^ (30 + i) := Nat.mul_le_mul_left 2 (ih (by omega))
          _ = 2 ^ (30 + (i + 1)) := by
            rw [show 30 + (i + 1) = (30 + i) + 1 by omega, pow_succ]
            omega

theorem harperScheduled_suffixEnvelope_le_moderateWindow
    {baseStart : Nat} (hstart : 30 ≤ baseStart) (i : Nat) :
    256 * (((i + 1 : Nat) : Real)) + 9 ≤
      (1 / 16 : Real) *
        Real.sqrt (((2 ^ (baseStart + i) : Nat) : Real)) := by
  have hnatBase := scheduled_moderate_suffix_nat_bound i
  have hexponent : 30 + i ≤ baseStart + i := by omega
  have hnatPow : 2 ^ (30 + i) ≤ 2 ^ (baseStart + i) :=
    Nat.pow_le_pow_right (by norm_num) hexponent
  have hnat : (4096 * (i + 1) + 144) ^ 2 ≤ 2 ^ (baseStart + i) :=
    hnatBase.trans hnatPow
  have hreal :
      ((4096 * (i + 1) + 144 : Nat) : Real) ^ 2 ≤
        ((2 ^ (baseStart + i) : Nat) : Real) := by exact_mod_cast hnat
  have hsqrt :
      (16 : Real) * (256 * (((i + 1 : Nat) : Real)) + 9) ≤
        Real.sqrt (((2 ^ (baseStart + i) : Nat) : Real)) := by
    apply Real.le_sqrt_of_sq_le
    convert hreal using 1 <;> push_cast <;> ring
  nlinarith




theorem exists_harperScheduledTwoHeightCenteredLogBallotSuffix_le_gaussianRelaxed :
    ∃ J : Nat, ∀ shell baseStart d m y : Nat,
      J ≤ baseStart → shell + 1 ≤ d →
      Problem520.harperBlockEndpoint (baseStart + d + m) ≤ y →
        ∀ t ∈ harperLowerVerticalBand,
          ∀ s ∈ harperLowerVerticalBand,
            (1 / 2 : Real) ^ (shell + 1) < |t - s| →
              ∀ u : Fin d → Real × Real,
                ∀ v : Fin m → Real × Real,
                  Fin.addCases u v ∈ harperPairedPartialSumBarrierSet
                    (harper1144LogBallotLowerBarrier baseStart (d + m))
                    (harper1144LogBallotUpperBarrier (d + m)) →
                  let lower := harperPairedSuffixLower
                    (harper1144LogBallotLowerBarrier baseStart (d + m)) u
                  let upper := harperPairedSuffixUpper
                    (harper1144LogBallotUpperBarrier (d + m)) u
                  (Measure.pi (fun i : Fin m ↦
                    harperTwoHeightPrimeBlockVectorLaw y
                      (Problem520.harperScheduledPrimeBlock y
                        (baseStart + d + i.val)) t s)).real
                      (harperPairedPartialSumBarrierSet lower upper) ≤
                    4 * Real.exp 4 *
                      (Measure.pi (fun i : Fin m ↦
                        harperTwoHeightGaussianLaw y
                          (Problem520.harperScheduledPrimeBlock y
                            (baseStart + d + i.val)) t s)).real
                        (harperPairedRelaxedPartialSumBarrierSet lower upper) := by
  obtain ⟨Jpath, hpath⟩ :=
    exists_harperScheduledTwoHeightPairedBarrier_le_gaussianRelaxed
  let J := max 30 Jpath
  refine ⟨J, ?_⟩
  intro shell baseStart d m y hstart hd hy t ht s hs hsep u v hfull
  dsimp only
  have hbaseThirty : 30 ≤ baseStart :=
    (le_max_left 30 Jpath).trans hstart
  have hpathStart : Jpath + (shell + 1) ≤ baseStart + d := by
    have hJpath : Jpath ≤ baseStart :=
      (le_max_right 30 Jpath).trans hstart
    omega
  have hdPos : 0 < d := by omega
  let lower := harperPairedSuffixLower
    (harper1144LogBallotLowerBarrier baseStart (d + m)) u
  let upper := harperPairedSuffixUpper
    (harper1144LogBallotUpperBarrier (d + m)) u
  let R : Fin m → Real := fun i ↦
    128 * ((d + i.val + 1 : Nat) : Real) + 2
  apply hpath shell (baseStart + d) m y hpathStart (by
      simpa only [add_assoc] using hy) t ht s hs hsep lower upper R
  · intro x hx i
    simpa only [lower, upper, R] using
      abs_coordinates_le_of_mem_harperPairedSuffix_logBallot
        hdPos u v hfull x hx i
  · intro i
    have hmod := harperScheduled_suffixEnvelope_le_moderateWindow
      hbaseThirty (d + i.val)
    dsimp only [R]
    rw [show
      2 * (128 * ((d + i.val + 1 : Nat) : Real) + 2) + 5 =
          256 * (((d + i.val + 1 : Nat) : Real)) + 9 by ring]
    simpa only [add_assoc] using hmod

end

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceGapProduct.lean.
section

open Finset Set MeasureTheory
open scoped BigOperators Classical

namespace Erdos.Problem1144

noncomputable section


def candidateCovariancePrefixSaving (a : ℕ) (W : ℝ) (j : ℕ) : ℝ :=
  if a ≤ j then (W ^ 1000)⁻¹ else W ^ 6



def candidateCovarianceGapSaving (a : ℕ) (W g : ℝ) : ℝ :=
  if g < Problem520.invLog (Problem520.harperBlockEndpoint (a - 1))
    then (W ^ 1000)⁻¹ else W ^ 6



theorem candidate_prefixCaps_mul_survivor_ratios_eq
    {ι : Type*} [Fintype ι] (stop : ℕ) (j : ι → ℕ) (hj : ∀ i, j i ≤ stop)
    (alpha : ι → ℝ) :
    let s := Finset.univ.filter (fun i => j i < stop)
    (∏ i, (Real.log (Problem520.harperBlockEndpoint (j i) : ℝ) * alpha i) ^ 2) *
      (∏ i : s, Real.log (Problem520.harperBlockEndpoint stop : ℝ) /
        Real.log (Problem520.harperBlockEndpoint (j i) : ℝ)) =
      ∏ i, Real.log (Problem520.harperBlockEndpoint stop : ℝ) *
        Real.log (Problem520.harperBlockEndpoint (j i) : ℝ) * alpha i ^ 2 := by
  classical
  dsimp only
  rw [Finset.prod_coe_sort (Finset.univ.filter (fun i => j i < stop))
    (fun i => Real.log (Problem520.harperBlockEndpoint stop : ℝ) /
      Real.log (Problem520.harperBlockEndpoint (j i) : ℝ)), Finset.prod_filter,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : j i < stop
  · rw [if_pos hi]
    have hlog : Real.log (Problem520.harperBlockEndpoint (j i) : ℝ) ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le zero_lt_one (Problem520.one_le_log_harperBlockEndpoint (j i)))
    field_simp
  · have he : j i = stop := by have := hj i; omega
    rw [if_neg hi, he]
    ring



theorem candidate_gap_caps_mul_ratios_le_product_envelope
    {ι : Type*} [Fintype ι] (start stop : ℕ) (hss : start ≤ stop)
    (g alpha : ι → ℝ) :
    let j := fun i => candidateCovarianceGapCutoff start stop (g i)
    let s := Finset.univ.filter (fun i => j i < stop)
    (∏ i, (Real.log (Problem520.harperBlockEndpoint (j i) : ℝ) * alpha i) ^ 2) *
      (∏ i : s, Real.log (Problem520.harperBlockEndpoint stop : ℝ) /
        Real.log (Problem520.harperBlockEndpoint (j i) : ℝ)) ≤
      ∏ i, Real.log (Problem520.harperBlockEndpoint stop : ℝ) *
        candidateCovarianceGapEnvelope start stop (g i) * alpha i ^ 2 := by
  classical
  dsimp only
  rw [candidate_prefixCaps_mul_survivor_ratios_eq stop _
    (fun i => (candidate_covarianceGapCutoff_spec start stop hss (g i)).2.1)]
  apply Finset.prod_le_prod₀
  · intro i _
    have h0 (k : ℕ) : 0 ≤ Real.log (Problem520.harperBlockEndpoint k : ℝ) :=
      (Problem520.one_le_log_harperBlockEndpoint k).trans' (by norm_num)
    exact mul_nonneg (mul_nonneg (h0 stop) (h0 _)) (sq_nonneg _)
  · intro i _
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left (candidate_log_gapCutoff_le_envelope start stop hss (g i))
      ((Problem520.one_le_log_harperBlockEndpoint stop).trans' (by norm_num))



theorem candidate_prefixSaving_gapCutoff_le_gapSaving
    (start stop a : ℕ) (hsa : start < a) (has : a ≤ stop)
    (W : ℝ) (hW : 1 ≤ W) (g : ℝ) :
    candidateCovariancePrefixSaving a W (candidateCovarianceGapCutoff start stop g) ≤
      candidateCovarianceGapSaving a W g := by
  by_cases hg : g < Problem520.invLog (Problem520.harperBlockEndpoint (a - 1))
  · simp only [candidateCovarianceGapSaving, if_pos hg, candidateCovariancePrefixSaving,
      if_pos (candidate_covarianceGapCutoff_ge_of_gap_lt start stop a hsa has g hg), le_refl]
  · rw [candidateCovarianceGapSaving, if_neg hg]
    unfold candidateCovariancePrefixSaving
    split_ifs
    · exact (inv_le_one_of_one_le₀ (one_le_pow₀ hW)).trans (one_le_pow₀ hW)
    · exact le_rfl

theorem candidate_prefixSaving_nonneg (a j : ℕ) (W : ℝ) :
    0 ≤ candidateCovariancePrefixSaving a W j := by
  unfold candidateCovariancePrefixSaving
  split_ifs <;> positivity



end

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceResonanceSliceGapMass.lean.
section

open MeasureTheory Set
open scoped Interval

namespace Erdos.Problem1144

private theorem clipped_reciprocal_le {L g : ℝ} (hL : 0 < L) (hg : 0 ≤ g) :
    min L (2 / max g L⁻¹) ≤ 3 * L / (1 + L * g) := by
  let H := min L (2 / max g L⁻¹)
  have hmax : 0 < max g L⁻¹ := (inv_pos.mpr hL).trans_le (le_max_right _ _)
  have hH : 0 ≤ H := le_min hL.le (div_nonneg (by norm_num) hmax.le)
  have hHL : H ≤ L := min_le_left _ _
  have hHg : H * g ≤ 2 := by
    calc
      _ ≤ H * max g L⁻¹ := mul_le_mul_of_nonneg_left (le_max_left _ _) hH
      _ ≤ 2 := (le_div_iff₀ hmax).mp (min_le_right _ _)
  apply (le_div_iff₀ (by positivity : 0 < 1 + L * g)).mpr
  have h := mul_le_mul_of_nonneg_left hHg hL.le
  dsimp [H] at *
  nlinarith

private theorem min_max_le_add_min {L A R : ℝ} (hL : 0 ≤ L) (hA : 0 ≤ A) (hR : 0 ≤ R) :
    min L (max A R) ≤ A + min L R := by
  by_cases hAR : A ≤ R
  · rw [max_eq_right hAR]
    exact le_add_of_nonneg_left hA
  · rw [max_eq_left (le_of_not_ge hAR)]
    exact (min_le_right _ _).trans (le_add_of_nonneg_right (le_min hL hR))



theorem candidate_gapEnvelope_le_regularized_reciprocal
    (start stop : ℕ) {g : ℝ} (hg : 0 ≤ g) :
    candidateCovarianceGapEnvelope start stop g ≤
      Real.log (Problem520.harperBlockEndpoint start : ℝ) +
        3 * Real.log (Problem520.harperBlockEndpoint stop : ℝ) /
          (1 + Real.log (Problem520.harperBlockEndpoint stop : ℝ) * g) := by
  let A := Real.log (Problem520.harperBlockEndpoint start : ℝ)
  let L := Real.log (Problem520.harperBlockEndpoint stop : ℝ)
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (Problem520.one_le_log_harperBlockEndpoint stop)
  have hA : 0 ≤ A := (Problem520.one_le_log_harperBlockEndpoint start).trans' (by norm_num)
  have hmax : 0 < max g L⁻¹ := (inv_pos.mpr hL).trans_le (le_max_right _ _)
  change min L (max A (2 / max g L⁻¹)) ≤ _
  exact (min_max_le_add_min hL.le hA (div_nonneg (by norm_num) hmax.le)).trans
    (add_le_add (le_refl _) (clipped_reciprocal_le hL hg))



theorem candidate_gapEnvelope_le_reciprocal
    (start stop : ℕ) {g : ℝ} (hg : 0 < g) :
    candidateCovarianceGapEnvelope start stop g ≤
      Real.log (Problem520.harperBlockEndpoint start : ℝ) + 2 / g := by
  have hA : 0 ≤ Real.log (Problem520.harperBlockEndpoint start : ℝ) :=
    (Problem520.one_le_log_harperBlockEndpoint start).trans' (by norm_num)
  unfold candidateCovarianceGapEnvelope
  apply (min_le_right _ _).trans
  apply max_le
  · exact le_add_of_nonneg_right (by positivity)
  · exact (div_le_div_of_nonneg_left (by norm_num) hg (le_max_left _ _)).trans
      (le_add_of_nonneg_left hA)

private theorem regularized_reciprocal_integral {L M : ℝ} (hL : 0 < L) (hM : 0 ≤ M) :
    (∫ g in Icc (0 : ℝ) M, L / (1 + L * g)) = Real.log (1 + L * M) := by
  have hder (x : ℝ) (hx : x ∈ uIcc (0 : ℝ) M) :
      HasDerivAt (fun t => Real.log (1 + L * t)) (L / (1 + L * x)) x := by
    have hx0 : 0 ≤ x := (uIcc_of_le hM ▸ hx).1
    have hpos : 0 < 1 + L * x := by positivity
    convert (((hasDerivAt_const x (1 : ℝ)).add
      ((hasDerivAt_id x).const_mul L)).log hpos.ne') using 1 <;> dsimp <;> ring
  have hi : IntervalIntegrable (fun g : ℝ => L / (1 + L * g)) volume 0 M := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div
    · exact continuous_const.continuousOn
    · exact (continuous_const.add
        (continuous_const.mul continuous_id)).continuousOn
    · intro x hx
      have hx0 : 0 ≤ x := (uIcc_of_le hM ▸ hx).1
      change 1 + L * x ≠ 0
      exact ne_of_gt (by positivity)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hM,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hder hi]
  simp



theorem candidate_integral_gapEnvelope_le (start stop : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    (∫ g in Icc (0 : ℝ) M, candidateCovarianceGapEnvelope start stop g) ≤
      Real.log (Problem520.harperBlockEndpoint start : ℝ) * M +
        3 * Real.log (1 + Real.log (Problem520.harperBlockEndpoint stop : ℝ) * M) := by
  let A := Real.log (Problem520.harperBlockEndpoint start : ℝ)
  let L := Real.log (Problem520.harperBlockEndpoint stop : ℝ)
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (Problem520.one_le_log_harperBlockEndpoint stop)
  have hr : IntegrableOn (fun g : ℝ => L / (1 + L * g)) (Icc 0 M) := by
    apply ContinuousOn.integrableOn_Icc
    apply ContinuousOn.div
    · exact continuous_const.continuousOn
    · exact (continuous_const.add
        (continuous_const.mul continuous_id)).continuousOn
    · intro x hx
      have hx0 := hx.1
      change 1 + L * x ≠ 0
      exact ne_of_gt (by positivity)
  have heq : (fun g : ℝ => A + 3 * L / (1 + L * g)) =
      fun g => A + 3 * (L / (1 + L * g)) := by funext g; ring
  calc
    _ ≤ ∫ g in Icc (0 : ℝ) M, A + 3 * L / (1 + L * g) := by
      apply setIntegral_mono_on (candidate_continuous_gapEnvelope start stop |>.integrableOn_Icc)
        (by rw [heq]; exact (integrable_const A).add (hr.const_mul 3)) measurableSet_Icc
      intro g hg
      exact candidate_gapEnvelope_le_regularized_reciprocal start stop hg.1
    _ = _ := by
      rw [heq, integral_add (integrable_const A) (hr.const_mul 3), integral_const_mul,
        regularized_reciprocal_integral hL hM, setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le hM]
      dsimp [A, L]
      ring

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceCosineEnvelope.lean.
section

open Finset
open scoped BigOperators

namespace Erdos.Problem1144
noncomputable section


def candidatePrimeCosinePrefix (y : ℕ) (τ : ℝ) : ℝ :=
  ∑ p ∈ (y + 1).primesBelow, Real.cos (τ * Real.log (p : ℝ)) / p

theorem candidate_abs_primeCosinePrefix_le_reciprocalPrefix (y : ℕ) (τ : ℝ) :
    |candidatePrimeCosinePrefix y τ| ≤ Problem520.primeReciprocalPrefix y := by
  unfold candidatePrimeCosinePrefix Problem520.primeReciprocalPrefix
  calc
    _ ≤ ∑ p ∈ (y + 1).primesBelow,
        |Real.cos (τ * Real.log (p : ℝ)) / p| := abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum fun p hp => by
      rw [abs_div, show |(p : ℝ)| = (p : ℝ) from abs_of_nonneg (Nat.cast_nonneg p)]
      simpa only [one_div] using div_le_div_of_nonneg_right
        (Real.abs_cos_le_one (τ * Real.log (p : ℝ))) (Nat.cast_nonneg p)



theorem candidate_one_le_gapEnvelope (start stop : ℕ) (g : ℝ) :
    1 ≤ candidateCovarianceGapEnvelope start stop g := by
  exact le_min (Problem520.one_le_log_harperBlockEndpoint stop)
    ((Problem520.one_le_log_harperBlockEndpoint start).trans (le_max_left _ _))



theorem candidate_gapEnvelope_two_height_le (start stop : ℕ) (h t : ℝ)
    (hh : 0 < h) (ht : h ≤ |t|) :
    candidateCovarianceGapEnvelope start stop |2 * t| ≤
      max (Real.log (Problem520.harperBlockEndpoint start : ℝ)) (1 / h) := by
  apply (min_le_right _ _).trans
  apply max_le_max le_rfl
  have hden : 2 * h ≤ max |2 * t|
      (Problem520.invLog (Problem520.harperBlockEndpoint stop)) := by
    apply le_trans _ (le_max_left _ _)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  calc
    2 / max |2 * t| (Problem520.invLog (Problem520.harperBlockEndpoint stop)) ≤
        2 / (2 * h) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
    _ = 1 / h := by ring




theorem candidate_exists_primeCosinePrefix_gapEnvelope_bound :
    ∃ C > 0, ∃ J : ℕ, ∀ start stop : ℕ, J ≤ start → start ≤ stop →
      ∀ τ : ℝ, |τ| ≤ candidateCovarianceHeightWindow start →
        |candidatePrimeCosinePrefix (Problem520.harperBlockEndpoint stop) τ| ≤
          C + Real.log (candidateCovarianceGapEnvelope start stop |τ|) := by
  obtain ⟨D, hD, J, htail⟩ := candidate_exists_growingHeight_primeTail_bound
  let C₀ : ℝ := 1 - Real.log (Real.log 2) +
    2 * (Real.log 4 + 4) / Real.log 2
  have hprefix (j : ℕ) (τ : ℝ) :
      |candidatePrimeCosinePrefix (Problem520.harperBlockEndpoint j) τ| ≤
        |C₀| + Real.log (Real.log (Problem520.harperBlockEndpoint j : ℝ)) := by
    have hy : 2 ≤ Problem520.harperBlockEndpoint j :=
      (by norm_num : 2 ≤ 16).trans (Problem520.harperBlockEndpoint_ge_sixteen j)
    have h := Problem520.primeReciprocalPrefix_le_logLog_add_const hy
    change Problem520.primeReciprocalPrefix (Problem520.harperBlockEndpoint j) ≤
      Real.log (Real.log (Problem520.harperBlockEndpoint j : ℝ)) + C₀ at h
    have ha := candidate_abs_primeCosinePrefix_le_reciprocalPrefix
      (Problem520.harperBlockEndpoint j) τ
    linarith [le_abs_self C₀]
  refine ⟨|C₀| + 4 + D, by positivity, J, ?_⟩
  intro start stop hstart hss τ hτwin
  let j := candidateCovarianceGapCutoff start stop |τ|
  obtain ⟨hsj, hjs, hfit, _⟩ := candidate_covarianceGapCutoff_spec start stop hss |τ|
  have hlogj : 0 < Real.log (Problem520.harperBlockEndpoint j : ℝ) :=
    zero_lt_one.trans_le (Problem520.one_le_log_harperBlockEndpoint j)
  have hlog : Real.log (Real.log (Problem520.harperBlockEndpoint j : ℝ)) ≤
      Real.log (candidateCovarianceGapEnvelope start stop |τ|) :=
    Real.log_le_log hlogj (candidate_log_gapCutoff_le_envelope start stop hss |τ|)
  by_cases heq : j = stop
  · have hp := hprefix j τ
    rw [heq] at hp hlog
    linarith
  · have hjlt : j < stop := lt_of_le_of_ne hjs heq
    have hellfit : Problem520.invLog (Problem520.harperBlockEndpoint j) ≤ |τ| := hfit hjlt
    have hτpos : 0 < |τ| :=
      (Problem520.invLog_harperBlockEndpoint_pos j).trans_le hellfit
    have hτne : τ ≠ 0 := abs_pos.mp hτpos
    have hBj : Problem520.harperBlockEndpoint j ≤ Problem520.harperBlockEndpoint stop :=
      Problem520.monotone_harperBlockEndpoint hjs
    have ht := htail j (Problem520.harperBlockEndpoint stop) (hstart.trans hsj) hBj τ hτne
      (hτwin.trans (candidateCovarianceHeightWindow_monotone hsj))
    have hell0 := (Problem520.invLog_harperBlockEndpoint_pos j).le
    have hell1 := Problem520.invLog_harperBlockEndpoint_le_one j
    have ht₁ : (4 / |τ|) * Problem520.invLog (Problem520.harperBlockEndpoint j) ≤ 4 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hτpos]
      nlinarith
    have ht₂ : D * Problem520.invLog (Problem520.harperBlockEndpoint j) ^ 2 ≤ D := by
      nlinarith [mul_nonneg hD.le (show
        0 ≤ 1 - Problem520.invLog (Problem520.harperBlockEndpoint j) ^ 2 by nlinarith)]
    have hsplit : candidatePrimeCosinePrefix (Problem520.harperBlockEndpoint stop) τ =
        candidatePrimeCosinePrefix (Problem520.harperBlockEndpoint j) τ +
          ∑ p ∈ (Ioc (Problem520.harperBlockEndpoint j)
            (Problem520.harperBlockEndpoint stop)).filter Nat.Prime,
            Real.cos (τ * Real.log (p : ℝ)) / p := by
      unfold candidatePrimeCosinePrefix
      rw [Problem520.primesBelow_succ_eq_union_freshPrimes hBj,
        Finset.sum_union (Problem520.primesBelow_succ_disjoint_freshPrimes _ _),
        Problem520.freshPrimes_eq_Ioc_filter_prime]
    rw [hsplit]
    have ha := abs_add_le
      (candidatePrimeCosinePrefix (Problem520.harperBlockEndpoint j) τ)
      (∑ p ∈ (Ioc (Problem520.harperBlockEndpoint j)
        (Problem520.harperBlockEndpoint stop)).filter Nat.Prime,
        Real.cos (τ * Real.log (p : ℝ)) / p)
    have hp := hprefix j τ
    linarith

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateWeightedEulerRatio.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace Erdos.Problem1144

noncomputable section













private theorem shifted_radius_sq_le_inv {p : ℕ} (hp : p.Prime)
    {a : ℝ} (ha : 0 ≤ a) :
    harperRankinEulerRadius p a ^ 2 ≤ (p : ℝ)⁻¹ := by
  have h := pow_le_pow_left₀ (harperRankinEulerRadius_nonneg p a)
    (harperRankinEulerRadius_le_inv_sqrt hp.one_le ha) 2
  calc
    _ ≤ (Real.sqrt (p : ℝ))⁻¹ ^ 2 := h
    _ = _ := by rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg p)]

private theorem shifted_radius_sq_le_half {p : ℕ} (hp : p.Prime)
    {a : ℝ} (ha : 0 ≤ a) :
    harperRankinEulerRadius p a ^ 2 ≤ 1 / 2 := by
  refine (shifted_radius_sq_le_inv hp ha).trans ?_
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 2) hp2

private theorem scalar_euler_ratio_mean {r c : ℝ}
    (hr : 0 ≤ r) (hr2 : r ^ 2 ≤ 1 / 2) :
    ((1 + r ^ 2 - 2 * r * c) / (1 + r ^ 2 - 2 * r) +
      (1 + r ^ 2 + 2 * r * c) / (1 + r ^ 2 + 2 * r)) / 2 =
      1 + 4 * r ^ 2 * (1 - c) / (1 - r ^ 2) ^ 2 := by
  have hr1 : r < 1 := by nlinarith
  have hm : 1 + r ^ 2 - 2 * r ≠ 0 := by nlinarith [sq_pos_of_pos (by linarith : 0 < 1 - r)]
  have hp : 1 + r ^ 2 + 2 * r ≠ 0 := by positivity
  have hd : 1 - r ^ 2 ≠ 0 := by linarith
  have hprod : (1 + r ^ 2 - 2 * r) * (1 + r ^ 2 + 2 * r) =
      (1 - r ^ 2) ^ 2 := by ring
  rw [div_add_div _ _ hm hp, hprod]
  field_simp [hd]
  ring


theorem candidate_integral_shifted_euler_ratio_prime {p : ℕ}
    (hp : p.Prime) {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    (∫ b, harperRankinCoordinateFactor p a t b /
        harperRankinCoordinateFactor p a 0 b ∂Problem520.coin) =
      1 + 4 * harperRankinEulerRadius p a ^ 2 *
        (1 - Real.cos (t * Real.log (p : ℝ))) /
          (1 - harperRankinEulerRadius p a ^ 2) ^ 2 := by
  rw [Problem520.integral_coin_bool]
  simp only [harperRankinCoordinateFactor, harperRankinEulerFactor_eq,
    Problem520.ε, Bool.false_eq_true, if_false, if_true, zero_mul,
    Real.cos_zero, mul_one]
  convert scalar_euler_ratio_mean
    (harperRankinEulerRadius_nonneg p a) (shifted_radius_sq_le_half hp ha)
    using 1
  ring


theorem candidate_integral_shifted_euler_ratio_prime_le_exp {p : ℕ}
    (hp : p.Prime) {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    (∫ b, harperRankinCoordinateFactor p a t b /
        harperRankinCoordinateFactor p a 0 b ∂Problem520.coin) ≤
      Real.exp (8 * t ^ 2 * Real.log (p : ℝ) ^ 2 / (p : ℝ)) := by
  rw [candidate_integral_shifted_euler_ratio_prime hp ha]
  let r := harperRankinEulerRadius p a
  let θ := t * Real.log (p : ℝ)
  have hr2 : r ^ 2 ≤ 1 / 2 := shifted_radius_sq_le_half hp ha
  have hrinv : r ^ 2 ≤ (p : ℝ)⁻¹ := shifted_radius_sq_le_inv hp ha
  have hd : 1 / 4 ≤ (1 - r ^ 2) ^ 2 := by nlinarith [sq_nonneg r]
  have hdpos : 0 < (1 - r ^ 2) ^ 2 := by linarith
  have hc0 : 0 ≤ 1 - Real.cos θ := sub_nonneg.mpr (Real.cos_le_one θ)
  have hc : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
  have hnum : 4 * r ^ 2 * (1 - Real.cos θ) ≤
      8 * (p : ℝ)⁻¹ * θ ^ 2 * (1 - r ^ 2) ^ 2 := by
    calc
      4 * r ^ 2 * (1 - Real.cos θ) ≤ 2 * r ^ 2 * θ ^ 2 := by
        nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hc)]
      _ ≤ 2 * (p : ℝ)⁻¹ * θ ^ 2 := by gcongr
      _ ≤ 8 * (p : ℝ)⁻¹ * θ ^ 2 * (1 - r ^ 2) ^ 2 := by
        nlinarith [mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p))
          (sq_nonneg θ)) (sub_nonneg.mpr hd)]
  have hratio : 4 * r ^ 2 * (1 - Real.cos θ) / (1 - r ^ 2) ^ 2 ≤
      8 * t ^ 2 * Real.log (p : ℝ) ^ 2 / (p : ℝ) := by
    calc
      _ ≤ 8 * (p : ℝ)⁻¹ * θ ^ 2 := (div_le_iff₀ hdpos).2 hnum
      _ = _ := by dsimp [θ]; ring
  calc
    _ ≤ 1 + (8 * t ^ 2 * Real.log (p : ℝ) ^ 2 / (p : ℝ)) := by
      simpa only [add_comm] using add_le_add_left hratio 1
    _ ≤ _ := by
      simpa only [add_comm] using
        (Real.add_one_le_exp (8 * t ^ 2 * Real.log (p : ℝ) ^ 2 / (p : ℝ)))


def candidateShiftedEulerRatio (y : ℕ) (a t : ℝ)
    (ω : Problem520.Omega) : ℝ :=
  harperRankinEulerDensity y a ω t / harperRankinEulerDensity y a ω 0


theorem candidate_integral_shifted_euler_ratio (y : ℕ)
    {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    (∫ ω, candidateShiftedEulerRatio y a t ω ∂Problem520.μ) =
      ∏ p ∈ (y + 1).primesBelow,
        (1 + 4 * harperRankinEulerRadius p a ^ 2 *
          (1 - Real.cos (t * Real.log (p : ℝ))) /
            (1 - harperRankinEulerRadius p a ^ 2) ^ 2) := by
  let g : Problem520.HarperPrimeCube y → ℝ := fun η ↦
    ∏ p : Problem520.HarperPrimeIndex y,
      harperRankinCoordinateFactor p.1 a t (η p) /
        harperRankinCoordinateFactor p.1 a 0 (η p)
  have hg (ω : Problem520.Omega) :
      g (Problem520.harperPrimeRestriction y ω) =
        candidateShiftedEulerRatio y a t ω := by
    dsimp [g]
    rw [Finset.prod_div_distrib]
    change harperRankinCubeDensity y a t (Problem520.harperPrimeRestriction y ω) /
      harperRankinCubeDensity y a 0 (Problem520.harperPrimeRestriction y ω) = _
    rw [harperRankinCubeDensity_harperPrimeRestriction,
      harperRankinCubeDensity_harperPrimeRestriction]
    rfl
  rw [show candidateShiftedEulerRatio y a t =
      fun ω ↦ g (Problem520.harperPrimeRestriction y ω) from funext fun ω ↦ (hg ω).symm,
    Problem520.integral_comp_harperPrimeRestriction_mu]
  have hf := Problem520.integral_prod_harperFairCubeLaw y
    (fun p b ↦ harperRankinCoordinateFactor p.1 a t b /
      harperRankinCoordinateFactor p.1 a 0 b)
  change (∫ η, g η ∂Problem520.harperFairCubeLaw y) = _
  rw [show g = _ from rfl, hf]
  rw [← Finset.prod_coe_sort ((y + 1).primesBelow)
    (fun p ↦ 1 + 4 * harperRankinEulerRadius p a ^ 2 *
      (1 - Real.cos (t * Real.log (p : ℝ))) /
        (1 - harperRankinEulerRadius p a ^ 2) ^ 2)]
  apply Finset.prod_congr rfl
  intro p _
  exact candidate_integral_shifted_euler_ratio_prime
    (Nat.mem_primesBelow.mp p.2).2 ha t


theorem candidate_integral_shifted_euler_ratio_le_exp (y : ℕ)
    {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    (∫ ω, candidateShiftedEulerRatio y a t ω ∂Problem520.μ) ≤
      Real.exp (8 * t ^ 2 *
        ∑ p ∈ (y + 1).primesBelow, Real.log (p : ℝ) ^ 2 / (p : ℝ)) := by
  rw [candidate_integral_shifted_euler_ratio y ha]
  calc
    _ ≤ ∏ p ∈ (y + 1).primesBelow,
        Real.exp (8 * t ^ 2 * Real.log (p : ℝ) ^ 2 / (p : ℝ)) := by
      apply Finset.prod_le_prod₀
      · intro p hp
        have hc : 0 ≤ 1 - Real.cos (t * Real.log (p : ℝ)) :=
          sub_nonneg.mpr (Real.cos_le_one _)
        positivity
      · intro p hp
        rw [← candidate_integral_shifted_euler_ratio_prime (Nat.mem_primesBelow.mp hp).2 ha]
        exact candidate_integral_shifted_euler_ratio_prime_le_exp
          (Nat.mem_primesBelow.mp hp).2 ha t
    _ = _ := by
      rw [← Real.exp_sum]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intros
      ring


theorem candidate_sum_prime_log_sq_div_le {y : ℕ} (hy : 1 ≤ y) :
    (∑ p ∈ (y + 1).primesBelow, Real.log (p : ℝ) ^ 2 / (p : ℝ)) ≤
      Real.log (y : ℝ) * (Real.log (y : ℝ) + (Real.log 4 + 4)) := by
  have hly : 0 ≤ Real.log (y : ℝ) := Real.log_nonneg (by exact_mod_cast hy)
  calc
    _ ≤ Real.log (y : ℝ) * Problem520.weightedPrimeReciprocalPrefix y := by
      unfold Problem520.weightedPrimeReciprocalPrefix
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p hp
      have hpP := (Nat.mem_primesBelow.mp hp).2
      have hpy : (p : ℝ) ≤ y := by exact_mod_cast (Nat.lt_succ_iff.mp (Nat.mem_primesBelow.mp hp).1)
      have hlp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpP.one_le)
      have hlog := Real.log_le_log (by exact_mod_cast hpP.pos) hpy
      calc
        Real.log (p : ℝ) ^ 2 / (p : ℝ) = Real.log (p : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) := by ring
        _ ≤ Real.log (y : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) :=
          mul_le_mul_of_nonneg_right hlog (div_nonneg hlp (Nat.cast_nonneg p))
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Problem520.weightedPrimeReciprocalPrefix_le_log_add_const hy) hly


theorem candidate_integral_shifted_euler_ratio_local_le {y : ℕ}
    (hy : 2 ≤ y) {a t : ℝ} (ha : 0 ≤ a)
    (ht : |t| ≤ (Real.log (y : ℝ))⁻¹) :
    (∫ ω, candidateShiftedEulerRatio y a t ω ∂Problem520.μ) ≤
      Real.exp (8 * (1 + (Real.log 4 + 4) / Real.log 2)) := by
  have hly : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2y : Real.log 2 ≤ Real.log (y : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hy)
  have ht2 : t ^ 2 ≤ (Real.log (y : ℝ))⁻¹ ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg t) ht 2
  have hC : 0 ≤ Real.log 4 + 4 := by positivity
  have hlocal : t ^ 2 * Real.log (y : ℝ) ^ 2 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right ht2 (sq_nonneg (Real.log (y : ℝ)))
    simpa [← mul_pow, hly.ne'] using h
  have hcoeff : 1 + (Real.log 4 + 4) / Real.log (y : ℝ) ≤
      1 + (Real.log 4 + 4) / Real.log 2 := by
    gcongr
  refine (candidate_integral_shifted_euler_ratio_le_exp y ha t).trans ?_
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ 8 * t ^ 2 * (Real.log (y : ℝ) *
        (Real.log (y : ℝ) + (Real.log 4 + 4))) :=
      mul_le_mul_of_nonneg_left (candidate_sum_prime_log_sq_div_le (by omega)) (by positivity)
    _ = 8 * (t ^ 2 * Real.log (y : ℝ) ^ 2) *
        (1 + (Real.log 4 + 4) / Real.log (y : ℝ)) := by field_simp
    _ ≤ 8 * 1 * (1 + (Real.log 4 + 4) / Real.log 2) := by gcongr
    _ = _ := by ring

end
end Erdos.Problem1144

end
