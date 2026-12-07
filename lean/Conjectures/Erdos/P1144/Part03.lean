import Conjectures.Erdos.P1144.Part01
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Conjectures.Erdos.P1144.Part02
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Pi

-- Adapted from Sigurd William Rachlew Høystad's Erdős #1144 proof.
-- https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6
-- Apache-2.0, see the original project license and third-party notices.

-- Adapted from Erdos/Problem520/LocalizedDoob.lean.
section

open Finset MeasureTheory Set
open scoped ENNReal

namespace Erdos
namespace Problem520










section

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
  {𝒜 : Filtration ℕ m0} {X : ℕ → Ω → ℝ}



theorem Martingale.indicator_initial [IsFiniteMeasure μ]
    (hX : Martingale X 𝒜 μ) {A : Set Ω}
    (hA : MeasurableSet[𝒜 0] A) :
    Martingale (fun n => A.indicator (X n)) 𝒜 μ := by
  let gate : Ω → ℝ := A.indicator (fun _ => 1)
  have hgate (n : ℕ) : StronglyMeasurable[𝒜 n] gate := by
    apply StronglyMeasurable.indicator stronglyMeasurable_const
    exact (𝒜.mono (Nat.zero_le n)) A hA
  have hpoint (n : ℕ) : A.indicator (X n) = gate * X n := by
    funext ω
    by_cases hω : ω ∈ A <;> simp [gate, hω]
  have hint (n : ℕ) : Integrable (A.indicator (X n)) μ := by
    exact (hX.integrable n).indicator ((𝒜.le 0) A hA)
  apply martingale_nat
  · intro n
    change StronglyMeasurable[𝒜 n] (A.indicator (X n))
    rw [hpoint]
    exact (hgate n).mul (hX.stronglyAdapted n)
  · exact hint
  · intro n
    rw [hpoint n, hpoint (n + 1)]
    have hpull := condExp_mul_of_stronglyMeasurable_left
      (hgate n) (by simpa [← hpoint (n + 1)] using hint (n + 1))
      (hX.integrable (n + 1))
    filter_upwards [hX.condExp_ae_eq (Nat.le_succ n), hpull] with ω hmart hpullω
    rw [hpullω]
    change gate ω * X n ω = gate ω * μ[X (n + 1) | 𝒜 n] ω
    rw [hmart]




theorem Martingale.measure_initial_inter_maximal_le [IsProbabilityMeasure μ]
    (hX : Martingale X 𝒜 μ) (hXnonneg : ∀ n ω, 0 ≤ X n ω)
    {A : Set Ω} (hA : MeasurableSet[𝒜 0] A)
    {a u : ℝ} (ha : 0 ≤ a) (hu : 0 < u)
    (hinitial : ∀ ω ∈ A, X 0 ω ≤ a) (n : ℕ) :
    ENNReal.ofReal u * μ (A ∩ {ω | u ≤ finiteRunningMax X n ω}) ≤
      ENNReal.ofReal a := by
  let G : ℕ → Ω → ℝ := fun k => A.indicator (X k)
  have hG : Martingale G 𝒜 μ := Martingale.indicator_initial hX hA
  have hGnonneg : 0 ≤ G := by
    intro k ω
    by_cases hω : ω ∈ A <;> simp [G, hω, hXnonneg]
  let E : Set Ω := {ω | u ≤ finiteRunningMax G n ω}
  have hE : E = A ∩ {ω | u ≤ finiteRunningMax X n ω} := by
    ext ω
    by_cases hω : ω ∈ A
    · have hpath : (fun k => G k ω) = fun k => X k ω := by
        funext k
        simp [G, hω]
      simp only [E, Set.mem_setOf_eq, Set.mem_inter_iff, hω, true_and]
      unfold finiteRunningMax
      simp_rw [hpath]
    · have hpath : (fun k => G k ω) = fun _k => 0 := by
        funext k
        simp [G, hω]
      simp only [E, Set.mem_setOf_eq, Set.mem_inter_iff, hω, false_and,
        iff_false]
      unfold finiteRunningMax
      simp_rw [hpath]
      simpa using (not_le_of_gt hu)
  have hmax := maximal_ineq hG.submartingale hGnonneg
    (ε := ⟨u, hu.le⟩) n
  have htotal : ∫ ω, G n ω ∂μ ≤ a := by
    calc
      (∫ ω, G n ω ∂μ) = ∫ ω, G 0 ω ∂μ := by
        symm
        simpa only [setIntegral_univ] using
          hG.setIntegral_eq (Nat.zero_le n) (s := Set.univ) MeasurableSet.univ
      _ ≤ ∫ _ω, a ∂μ := by
        exact integral_mono (f := G 0) (g := fun _ω : Ω => a)
          (hG.integrable 0) (integrable_const a) (fun ω => by
          by_cases hω : ω ∈ A
          · simpa [G, hω] using hinitial ω hω
          · simp [G, hω, ha])
      _ = a := by simp
  have hset : ∫ ω in E, G n ω ∂μ ≤ a := by
    exact (setIntegral_le_integral (hG.integrable n)
      (ae_of_all μ fun ω => hGnonneg n ω)).trans htotal
  have hmaxE : ENNReal.ofReal u * μ E ≤
      ENNReal.ofReal (∫ ω in E, G n ω ∂μ) := by
    let t : NNReal := ⟨u, hu.le⟩
    have heq : ENNReal.ofReal (t : ℝ) = (t : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
    change ENNReal.ofReal u = (t : ℝ≥0∞) at heq
    rw [heq]
    exact hmax
  rw [hE] at hmaxE hset
  calc
    ENNReal.ofReal u * μ (A ∩ {ω | u ≤ finiteRunningMax X n ω}) ≤
        ENNReal.ofReal
          (∫ ω in A ∩ {ω | u ≤ finiteRunningMax X n ω}, G n ω ∂μ) := hmaxE
    _ ≤ ENNReal.ofReal a := ENNReal.ofReal_le_ofReal hset


theorem Martingale.measureReal_initial_inter_maximal_le [IsProbabilityMeasure μ]
    (hX : Martingale X 𝒜 μ) (hXnonneg : ∀ n ω, 0 ≤ X n ω)
    {A : Set Ω} (hA : MeasurableSet[𝒜 0] A)
    {a u : ℝ} (ha : 0 ≤ a) (hu : 0 < u)
    (hinitial : ∀ ω ∈ A, X 0 ω ≤ a) (n : ℕ) :
    μ.real (A ∩ {ω | u ≤ finiteRunningMax X n ω}) ≤ a / u := by
  have h := Martingale.measure_initial_inter_maximal_le
    hX hXnonneg hA ha hu hinitial n
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hu.le,
    ENNReal.toReal_ofReal ha] at hreal
  change u * μ.real (A ∩ {ω | u ≤ finiteRunningMax X n ω}) ≤ a at hreal
  exact (le_div_iff₀ hu).2 (by simpa [mul_comm] using hreal)

end

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceSumDifference.lean.
section

open MeasureTheory Set

namespace Erdos.Problem1144
noncomputable section



def candidateCovarianceSumDifference (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 - z.2, z.1 + z.2)

theorem candidate_measurableEmbedding_sumDifference :
    MeasurableEmbedding candidateCovarianceSumDifference := by
  apply Continuous.measurableEmbedding (by unfold candidateCovarianceSumDifference; fun_prop)
  intro x y h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  dsimp [candidateCovarianceSumDifference] at h₁ h₂
  ext <;> linarith

theorem candidate_measurePreserving_sumDifference :
    MeasurePreserving candidateCovarianceSumDifference
      (volume.prod volume) ((ENNReal.ofReal (1 / 2 : ℝ)) • (volume.prod volume)) := by
  let c := ENNReal.ofReal (1 / 2 : ℝ)
  have hs : MeasurePreserving (fun x : ℝ => 2 * x) volume (c • volume) := by
    refine ⟨by fun_prop, ?_⟩
    simpa [c] using Real.map_volume_mul_left (by norm_num : (2 : ℝ) ≠ 0)
  have h := (measurePreserving_prod_add volume (c • volume)).comp
    (((MeasurePreserving.id volume).prod hs).comp
      (measurePreserving_sub_prod volume volume))
  rw [Measure.prod_smul_right] at h
  convert h using 1
  funext z
  dsimp [candidateCovarianceSumDifference, Function.comp_def]
  congr 1
  ring


theorem candidate_integrable_sumDifference_product {f g : ℝ → ℝ}
    (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun z : ℝ × ℝ => f (z.1 - z.2) * g (z.1 + z.2))
      (volume.prod volume) := by
  have hi := (hf.mul_prod hg).smul_measure (ENNReal.ofReal_ne_top :
    ENNReal.ofReal (1 / 2 : ℝ) ≠ ⊤)
  exact candidate_measurePreserving_sumDifference.integrable_comp_of_integrable hi



theorem candidate_integral_sumDifference_product (f g : ℝ → ℝ) :
    (∫ z : ℝ × ℝ, f (z.1 - z.2) * g (z.1 + z.2) ∂volume.prod volume) =
      (1 / 2 : ℝ) * (∫ u, f u) * (∫ v, g v) := by
  have h := candidate_measurePreserving_sumDifference.integral_comp
    candidate_measurableEmbedding_sumDifference (fun z => f z.1 * g z.2)
  dsimp only [candidateCovarianceSumDifference] at h
  rw [integral_smul_measure, integral_prod_mul] at h
  simpa [ENNReal.toReal_ofReal, smul_eq_mul, mul_assoc] using h

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceResonanceSliceProduct.lean.
section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace Erdos.Problem1144



def candidateAffineResonanceGraph {Ω : Type*} (a : ℝ) (b : Ω → ℝ)
    (m : ℤ) (ε : ℝ) : Set (ℝ × Ω) :=
  {z | |a * z.1 + b z.2 - (m : ℝ)| ≤ ε}

theorem candidate_measurableSet_affineResonanceGraph {Ω : Type*} [MeasurableSpace Ω]
    (a : ℝ) {b : Ω → ℝ} (hb : Measurable b) (m : ℤ) (ε : ℝ) :
    MeasurableSet (candidateAffineResonanceGraph a b m ε) :=
  measurableSet_le (((measurable_const.mul measurable_fst).add
    (hb.comp measurable_snd)).sub measurable_const).abs measurable_const




theorem candidate_integral_product_resonanceSlice_le
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [SFinite ν]
    {a l u ε K : ℝ} (ha : a ≠ 0) (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (b : Ω → ℝ) (hb : Measurable b) (m : ℤ)
    (w : ℝ → ℝ) (hw : Measurable w)
    (hwn : ∀ x ∈ Icc l u, 0 ≤ w x) (hwb : ∀ x ∈ Icc l u, w x ≤ K)
    (v : Ω → ℝ) (hvi : Integrable v ν) (hvn : ∀ᵐ z ∂ν, 0 ≤ v z) :
    (∫ z, (candidateAffineResonanceGraph a b m ε).indicator
      (fun z => w z.1 * v z.2) z ∂((volume.restrict (Icc l u)).prod ν)) ≤
      ((2 * ε / |a|) * K) * ∫ z, v z ∂ν := by
  let G := candidateAffineResonanceGraph a b m ε
  have hG : MeasurableSet G := candidate_measurableSet_affineResonanceGraph a hb m ε
  have hwi : IntegrableOn w (Icc l u) := by
    apply Integrable.of_bound hw.aestronglyMeasurable K
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hwn x hx)]
    exact hwb x hx
  have hi := (hwi.mul_prod hvi).indicator hG
  rw [integral_prod_symm _ hi]
  have hpoint (z : Ω) (hz : 0 ≤ v z) :
      (∫ x in Icc l u, G.indicator (fun z => w z.1 * v z.2) (x, z)) ≤
        ((2 * ε / |a|) * K) * v z := by
    have heq : (fun x => G.indicator (fun z => w z.1 * v z.2) (x, z)) =
        fun x => (candidateAffineResonanceSlice a (b z) m ε).indicator w x * v z := by
      funext x
      by_cases hx : x ∈ candidateAffineResonanceSlice a (b z) m ε
      · have hxG : (x, z) ∈ G := hx
        rw [Set.indicator_of_mem hxG, Set.indicator_of_mem hx]
      · have hxG : (x, z) ∉ G := hx
        rw [Set.indicator_of_notMem hxG, Set.indicator_of_notMem hx, zero_mul]
    rw [heq, integral_mul_const]
    exact mul_le_mul_of_nonneg_right
      (candidate_integral_boundedGap_resonanceSlice_le ha hε hK (b z) m w hw hwn hwb) hz
  have h := integral_mono_ae hi.integral_prod_right (hvi.const_mul ((2 * ε / |a|) * K))
    (hvn.mono fun z hz => hpoint z hz)
  rwa [integral_const_mul] at h




theorem candidate_integral_finiteProduct_resonanceSlice_le
    {ι : Type*} [Fintype ι] {a l u ε K : ℝ}
    (ha : a ≠ 0) (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (b : (ι → ℝ) → ℝ) (hb : Measurable b) (m : ℤ)
    (w : ℝ → ℝ) (hw : Measurable w)
    (hwn : ∀ x ∈ Icc l u, 0 ≤ w x) (hwb : ∀ x ∈ Icc l u, w x ≤ K)
    (lower upper : ι → ℝ) (v : ι → ℝ → ℝ)
    (hvi : ∀ i, IntegrableOn (v i) (Icc (lower i) (upper i)))
    (hvn : ∀ i x, x ∈ Icc (lower i) (upper i) → 0 ≤ v i x) :
    (∫ z, (candidateAffineResonanceGraph a b m ε).indicator
      (fun z => w z.1 * ∏ i, (Icc (lower i) (upper i)).indicator (v i) (z.2 i)) z
        ∂((volume.restrict (Icc l u)).prod (Measure.pi fun _ : ι => (volume : Measure ℝ)))) ≤
      ((2 * ε / |a|) * K) * ∏ i, ∫ x in Icc (lower i) (upper i), v i x := by
  classical
  let V : (ι → ℝ) → ℝ := fun z => ∏ i, (Icc (lower i) (upper i)).indicator (v i) (z i)
  have hiV : Integrable V (Measure.pi fun _ : ι => (volume : Measure ℝ)) :=
    Integrable.fintype_prod (fun i => (hvi i).integrable_indicator measurableSet_Icc)
  have hnV (z : ι → ℝ) : 0 ≤ V z := by
    apply Finset.prod_nonneg
    intro i hi
    exact Set.indicator_nonneg (fun x hx => hvn i x hx) (z i)
  have h := candidate_integral_product_resonanceSlice_le _ ha hε hK b hb m w hw hwn hwb V hiV (ae_of_all _ hnV)
  convert h using 1
  unfold V
  rw [integral_fintype_prod_eq_prod]
  simp_rw [integral_indicator measurableSet_Icc]




theorem candidate_integral_finiteProduct_reciprocalGap_resonanceSlice_le
    {ι : Type*} [Fintype ι] {a δ l u ε A B : ℝ}
    (ha : a ≠ 0) (hδ : 0 < δ) (hδl : δ ≤ l) (hε : 0 ≤ ε)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (b : (ι → ℝ) → ℝ) (hb : Measurable b) (m : ℤ)
    (w : ℝ → ℝ) (hw : Measurable w)
    (hwn : ∀ x ∈ Icc l u, 0 ≤ w x) (hwb : ∀ x ∈ Icc l u, w x ≤ A + B / x)
    (lower upper : ι → ℝ) (v : ι → ℝ → ℝ)
    (hvi : ∀ i, IntegrableOn (v i) (Icc (lower i) (upper i)))
    (hvn : ∀ i x, x ∈ Icc (lower i) (upper i) → 0 ≤ v i x) :
    (∫ z, (candidateAffineResonanceGraph a b m ε).indicator
      (fun z => w z.1 * ∏ i, (Icc (lower i) (upper i)).indicator (v i) (z.2 i)) z
        ∂((volume.restrict (Icc l u)).prod (Measure.pi fun _ : ι => (volume : Measure ℝ)))) ≤
      ((2 * ε / |a|) * (A + B / δ)) * ∏ i, ∫ x in Icc (lower i) (upper i), v i x := by
  apply candidate_integral_finiteProduct_resonanceSlice_le ha hε (by positivity)
    b hb m w hw hwn ?_ lower upper v hvi hvn
  intro x hx
  exact (hwb x hx).trans (add_le_add (le_refl A)
    (div_le_div_of_nonneg_left hB hδ (hδl.trans hx.1)))

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/Basic.lean.
section

namespace Erdos
namespace Problem1144





















end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem520/CaichReduction.lean.
section

open Asymptotics Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace Erdos
namespace Problem520


























def thinBlockFailure {Ω : Type*}
    (smallEnergyBad : Set Ω) (thinBad : ℕ → Set Ω) (J : ℕ) : Set Ω :=
  smallEnergyBad ∪ ⋃ j ∈ Finset.range J, thinBad (j + 1)




theorem measureReal_thinBlockFailure_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (smallEnergyBad : Set Ω) (thinBad : ℕ → Set Ω)
    (J : ℕ) (q : ℝ)
    (hthin : ∀ j, j ∈ Finset.range J → μ.real (thinBad (j + 1)) ≤ q) :
    μ.real (thinBlockFailure smallEnergyBad thinBad J)
      ≤ μ.real smallEnergyBad + (J : ℝ) * q := by
  rw [thinBlockFailure]
  calc
    μ.real (smallEnergyBad ∪ ⋃ j ∈ Finset.range J, thinBad (j + 1))
        ≤ μ.real smallEnergyBad +
            μ.real (⋃ j ∈ Finset.range J, thinBad (j + 1)) :=
      measureReal_union_le _ _
    _ ≤ μ.real smallEnergyBad +
          ∑ j ∈ Finset.range J, μ.real (thinBad (j + 1)) := by
      gcongr
      exact measureReal_biUnion_finset_le _ _
    _ ≤ μ.real smallEnergyBad + ∑ _j ∈ Finset.range J, q := by
      gcongr with j hj
      exact hthin j hj
    _ = μ.real smallEnergyBad + (J : ℝ) * q := by simp




theorem summable_measureReal_thinBlockFailure
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (smallEnergyBad : ℕ → Set Ω) (thinBad : ℕ → ℕ → Set Ω)
    (J : ℕ → ℕ) (D : ℝ) (K : ℕ)
    (hJ : ∀ ell, (J ell : ℝ) ≤ D * (ell : ℝ) ^ K)
    (hsmall : Summable fun ell => μ.real (smallEnergyBad ell))
    (hthin : ∀ ell j, j ∈ Finset.range (J ell) →
      μ.real (thinBad ell (j + 1)) ≤ (1 / 2 : ℝ) ^ ell) :
    Summable fun ell =>
      μ.real (thinBlockFailure (smallEnergyBad ell) (thinBad ell) (J ell)) := by
  apply Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) _
    (hsmall.add (summable_const_mul_polynomial_mul_two_pow D K))
  intro ell
  refine (measureReal_thinBlockFailure_le μ _ _ _ _ (hthin ell)).trans ?_
  rw [add_le_add_iff_left]
  calc
    (J ell : ℝ) * (1 / 2 : ℝ) ^ ell
        ≤ (D * (ell : ℝ) ^ K) * (1 / 2 : ℝ) ^ ell :=
      mul_le_mul_of_nonneg_right (hJ ell) (pow_nonneg (by norm_num) ell)
    _ = D * ((ell : ℝ) ^ K * (1 / 2 : ℝ) ^ ell) := by ring





theorem ae_eventually_notMem_of_summable_measureReal
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {bad : ℕ → Set Ω} (hbad : Summable fun ell => μ.real (bad ell)) :
    ∀ᵐ omega ∂μ, ∀ᶠ ell : ℕ in atTop, omega ∉ bad ell := by
  apply ae_eventually_notMem
  have heq : (fun ell => μ (bad ell)) =
      (fun ell => ENNReal.ofReal (μ.real (bad ell))) := by
    funext ell
    exact (ofReal_measureReal (μ := μ) (s := bad ell)).symm
  rw [heq]
  exact hbad.tsum_ofReal_ne_top






theorem ae_eventually_thinBlockGood
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (smallEnergyBad : ℕ → Set Ω) (thinBad : ℕ → ℕ → Set Ω)
    (J : ℕ → ℕ) (D : ℝ) (K : ℕ)
    (hJ : ∀ ell, (J ell : ℝ) ≤ D * (ell : ℝ) ^ K)
    (hsmall : Summable fun ell => μ.real (smallEnergyBad ell))
    (hthin : ∀ ell j, j ∈ Finset.range (J ell) →
      μ.real (thinBad ell (j + 1)) ≤ (1 / 2 : ℝ) ^ ell) :
    ∀ᵐ omega ∂μ, ∀ᶠ ell : ℕ in atTop,
      omega ∉ thinBlockFailure (smallEnergyBad ell) (thinBad ell) (J ell) :=
  ae_eventually_notMem_of_summable_measureReal
    (summable_measureReal_thinBlockFailure μ smallEnergyBad thinBad J D K
      hJ hsmall hthin)




theorem summable_of_eventually_le_exp_neg_nat {u : ℕ → ℝ}
    (hu : ∀ ell, 0 ≤ u ell)
    (hbound : ∀ᶠ ell : ℕ in atTop, u ell ≤ Real.exp (-(ell : ℝ))) :
    Summable u := by
  apply Real.summable_exp_neg_nat.of_norm_bounded_eventually_nat
  filter_upwards [hbound] with ell hell
  simpa [Real.norm_eq_abs, abs_of_nonneg (hu ell)] using hell





theorem summable_log_rpow_mul_nat_rpow_neg (a : ℝ) {b : ℝ} (hb : 1 < b) :
    Summable fun ell : ℕ =>
      Real.log (ell : ℝ) ^ a * (ell : ℝ) ^ (-b) := by
  let s : ℝ := (b - 1) / 2
  have hs : 0 < s := by dsimp [s]; linarith
  have hpower : s - b < -1 := by dsimp [s]; linarith
  have hlog := isLittleO_log_rpow_rpow_atTop a hs
  have hboundReal :
      ∀ᶠ x : ℝ in atTop, Real.log x ^ a ≤ x ^ s := by
    filter_upwards [hlog.eventuallyLE, eventually_ge_atTop (1 : ℝ)] with x hx hxone
    have hlogNonneg : 0 ≤ Real.log x := Real.log_nonneg hxone
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlogNonneg _),
      abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hxone) _)] using hx
  have hboundNat :
      ∀ᶠ ell : ℕ in atTop,
        Real.log (ell : ℝ) ^ a ≤ (ell : ℝ) ^ s :=
    tendsto_natCast_atTop_atTop.eventually hboundReal
  apply (Real.summable_nat_rpow.mpr hpower).of_norm_bounded_eventually_nat
  filter_upwards [hboundNat, eventually_ge_atTop (1 : ℕ)] with ell hell hellOne
  have hxOne : (1 : ℝ) ≤ (ell : ℝ) := by exact_mod_cast hellOne
  have hxPos : (0 : ℝ) < (ell : ℝ) := zero_lt_one.trans_le hxOne
  have hlogNonneg : 0 ≤ Real.log (ell : ℝ) := Real.log_nonneg hxOne
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (Real.rpow_nonneg hlogNonneg _) (Real.rpow_nonneg hxPos.le _))]
  calc
    Real.log (ell : ℝ) ^ a * (ell : ℝ) ^ (-b)
        ≤ (ell : ℝ) ^ s * (ell : ℝ) ^ (-b) :=
      mul_le_mul_of_nonneg_right hell (Real.rpow_nonneg hxPos.le _)
    _ = (ell : ℝ) ^ (s - b) := by
      rw [← Real.rpow_add hxPos]
      congr 1



theorem summable_caich_smallEnergy_budget :
    Summable fun ell : ℕ =>
      Real.log (ell : ℝ) ^ (1 / 6 : ℝ) *
        (ell : ℝ) ^ (-3 / 2 : ℝ) := by
  simpa only [neg_div] using
    (summable_log_rpow_mul_nat_rpow_neg (1 / 6 : ℝ)
      (b := (3 / 2 : ℝ)) (by norm_num))



theorem summable_measureReal_of_caich_smallEnergy_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {bad : ℕ → Set Ω} (C : ℝ)
    (hbound : ∀ᶠ ell : ℕ in atTop,
      μ.real (bad ell) ≤ C *
        (Real.log (ell : ℝ) ^ (1 / 6 : ℝ) *
          (ell : ℝ) ^ (-3 / 2 : ℝ))) :
    Summable fun ell => μ.real (bad ell) := by
  apply (summable_caich_smallEnergy_budget.mul_left C).of_norm_bounded_eventually_nat
  filter_upwards [hbound] with ell hell
  simpa [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg] using hell




theorem caich_qv_prefactor_le {ell : ℕ} (hell : 1 ≤ ell) :
    Real.sqrt
        ((ell : ℝ) ^ 10 * (ell : ℝ) * Real.log (ell : ℝ))
      ≤ (ell : ℝ) ^ 10 := by
  have hxOne : (1 : ℝ) ≤ (ell : ℝ) := by exact_mod_cast hell
  have hxNonneg : (0 : ℝ) ≤ (ell : ℝ) := zero_le_one.trans hxOne
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · have hlog : Real.log (ell : ℝ) ≤ (ell : ℝ) :=
      Real.log_le_self hxNonneg
    have hxNine : (ell : ℝ) ≤ (ell : ℝ) ^ 9 :=
      le_self_pow₀ hxOne (by norm_num)
    calc
      (ell : ℝ) ^ 10 * (ell : ℝ) * Real.log (ell : ℝ)
          ≤ (ell : ℝ) ^ 10 * (ell : ℝ) * (ell : ℝ) ^ 9 :=
        mul_le_mul_of_nonneg_left (hlog.trans hxNine)
          (mul_nonneg (pow_nonneg hxNonneg _) hxNonneg)
      _ = ((ell : ℝ) ^ 10) ^ 2 := by ring



theorem eventually_caich_qv_prefactor_le :
    ∀ᶠ ell : ℕ in atTop,
      Real.sqrt
          ((ell : ℝ) ^ 10 * (ell : ℝ) * Real.log (ell : ℝ))
        ≤ (ell : ℝ) ^ 10 := by
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with ell hell
  exact caich_qv_prefactor_le hell



theorem caich_qv_power_identity {ell : ℕ} (hell : 0 < ell) (K : ℝ) :
    (ell : ℝ) ^ 10 / (ell : ℝ) ^ (K / 2) =
      (ell : ℝ) ^ (10 - K / 2) := by
  rw [← Real.rpow_natCast]
  exact (Real.rpow_sub (by exact_mod_cast hell) (10 : ℝ) (K / 2)).symm





theorem isLittleO_rpow_rpow_atTop_of_lt {p q : ℝ} (hpq : p < q) :
    (fun x : ℝ => x ^ p) =o[atTop] fun x : ℝ => x ^ q := by
  refine (isLittleO_iff_tendsto' ?_).mpr ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx hzero
    exact (Real.rpow_pos_of_pos hx q).ne' hzero |>.elim
  · have hlim := tendsto_rpow_neg_atTop (sub_pos.mpr hpq)
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [← Real.rpow_sub hx]
    congr 1
    ring









theorem summable_exp_rpow_sub_rpow
    {C c p q : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hpq : p < q) (hq : 1 < q) :
    Summable fun ell : ℕ =>
      Real.exp (C * (ell : ℝ) ^ p - c * (ell : ℝ) ^ q) := by
  have hCp : (fun x : ℝ => C * x ^ p) =o[atTop] fun x : ℝ => x ^ q :=
    (isLittleO_rpow_rpow_atTop_of_lt hpq).const_mul_left C
  have hOne : (fun x : ℝ => x) =o[atTop] fun x : ℝ => x ^ q := by
    simpa only [Real.rpow_one] using
      (isLittleO_rpow_rpow_atTop_of_lt hq :
        (fun x : ℝ => x ^ (1 : ℝ)) =o[atTop] fun x : ℝ => x ^ q)
  have hdomReal :
      ∀ᶠ x : ℝ in atTop, C * x ^ p + x ≤ c * x ^ q := by
    have hbound := (hCp.add hOne).bound hc
    filter_upwards [hbound, eventually_ge_atTop (0 : ℝ)] with x hx hnonneg
    simpa [Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (mul_nonneg hC (Real.rpow_nonneg hnonneg _)) hnonneg),
      abs_of_nonneg (Real.rpow_nonneg hnonneg _)] using hx
  have hdomNat :
      ∀ᶠ ell : ℕ in atTop,
        C * (ell : ℝ) ^ p + ell ≤ c * (ell : ℝ) ^ q :=
    tendsto_natCast_atTop_atTop.eventually hdomReal
  apply Real.summable_exp_neg_nat.of_norm_bounded_eventually_nat
  filter_upwards [hdomNat] with ell hell
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  apply Real.exp_monotone
  linarith





theorem caich_concentration_exponent_gap {K : ℕ} {η : ℝ}
    (hgap : 10 < 2 * (K : ℝ) * η) :
    (K : ℝ) < (K : ℝ) + 2 * (K : ℝ) * η - 10 := by
  linarith






theorem summable_caich_concentration_budget
    {C c η : ℝ} {K : ℕ} (hC : 0 ≤ C) (hc : 0 < c)
    (hK : 1 ≤ K) (hgap : 10 < 2 * (K : ℝ) * η) :
    Summable fun ell : ℕ =>
      Real.exp
        (C * (ell : ℝ) ^ (K : ℝ) -
          c * (ell : ℝ) ^ ((K : ℝ) + 2 * (K : ℝ) * η - 10)) := by
  apply summable_exp_rpow_sub_rpow hC hc
    (caich_concentration_exponent_gap hgap)
  have hKreal : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  exact hKreal.trans_lt (caich_concentration_exponent_gap hgap)











structure CaichPostTailInputs {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (M : Ω → ℕ → ℝ) where
  

  J : ℝ → ℕ → ℕ
  

  blockDegree : ℝ → ℕ
  blockDegree_pos : ∀ η, 0 < η → 1 ≤ blockDegree η
  
  blockConstant : ℝ → ℝ
  blockCount_le : ∀ η, 0 < η → ∀ ell,
    (J η ell : ℝ) ≤ blockConstant η * (ell : ℝ) ^ blockDegree η
  
  smallEnergyBad : ℝ → ℕ → Set Ω
  


  thinBlockBad : ℝ → ℕ → ℕ → Set Ω
  
  smallEnergyConstant : ℝ → ℝ
  

  smallEnergy_measure_le : ∀ η, 0 < η →
    ∀ᶠ ell : ℕ in atTop,
      μ.real (smallEnergyBad η ell) ≤ smallEnergyConstant η *
        (Real.log (ell : ℝ) ^ (1 / 6 : ℝ) *
          (ell : ℝ) ^ (-3 / 2 : ℝ))
  
  thinBlock_tail : ∀ η, 0 < η → ∀ ell j, j ∈ Finset.range (J η ell) →
    μ.real (thinBlockBad η ell (j + 1)) ≤ (1 / 2 : ℝ) ^ ell
  

  paperBad : ℝ → ℕ → Set Ω
  paperBad_summable : ∀ η, 0 < η →
    Summable fun ell => μ.real (paperBad η ell)
  
  concentrationBad : ℝ → ℕ → Set Ω
  
  entropyConstant : ℝ → ℝ
  entropyConstant_nonneg : ∀ η, 0 < η → 0 ≤ entropyConstant η
  
  decayConstant : ℝ → ℝ
  decayConstant_pos : ∀ η, 0 < η → 0 < decayConstant η
  
  concentration_gap : ∀ η, 0 < η →
    10 < 2 * (blockDegree η : ℝ) * η
  

  concentration_measure_le : ∀ η, 0 < η → ∀ ell,
    μ.real (concentrationBad η ell) ≤
      Real.exp
        (entropyConstant η * (ell : ℝ) ^ (blockDegree η : ℝ) -
          decayConstant η *
            (ell : ℝ) ^ ((blockDegree η : ℝ) +
              2 * (blockDegree η : ℝ) * η - 10))
  
  level : ℝ → ℕ → ℕ
  level_tendsto : ∀ η, 0 < η → Tendsto (level η) atTop atTop
  

  boundConstant : ℝ → ℝ
  boundConstant_nonneg : ∀ η, 0 < η → 0 ≤ boundConstant η
  

  bound_of_good : ∀ η, 0 < η → ∀ omega N,
    omega ∉ thinBlockFailure (smallEnergyBad η (level η N))
      (thinBlockBad η (level η N)) (J η (level η N)) →
    omega ∉ paperBad η (level η N) →
    omega ∉ concentrationBad η (level η N) →
    |M omega N| ≤ boundConstant η * criticalScale η N




theorem criticalUpperBound_of_caichPostTailInputs
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {M : Ω → ℕ → ℝ} (h : CaichPostTailInputs μ M) :
    CriticalUpperBound μ M := by
  intro η hη
  have hsmallEnergySummable :
      Summable fun ell => μ.real (h.smallEnergyBad η ell) :=
    summable_measureReal_of_caich_smallEnergy_bound μ (h.smallEnergyConstant η)
      (h.smallEnergy_measure_le η hη)
  have hthin :
      ∀ᵐ omega ∂μ, ∀ᶠ ell : ℕ in atTop,
        omega ∉ thinBlockFailure (h.smallEnergyBad η ell)
          (h.thinBlockBad η ell) (h.J η ell) :=
    ae_eventually_thinBlockGood (h.smallEnergyBad η) (h.thinBlockBad η) (h.J η)
      (h.blockConstant η) (h.blockDegree η) (h.blockCount_le η hη)
      hsmallEnergySummable (h.thinBlock_tail η hη)
  have hpaper :
      ∀ᵐ omega ∂μ, ∀ᶠ ell : ℕ in atTop,
        omega ∉ h.paperBad η ell :=
    ae_eventually_notMem_of_summable_measureReal (h.paperBad_summable η hη)
  have hconcentrationSummable :
      Summable fun ell => μ.real (h.concentrationBad η ell) :=
    Summable.of_nonneg_of_le (fun _ => measureReal_nonneg)
      (h.concentration_measure_le η hη)
      (summable_caich_concentration_budget
        (h.entropyConstant_nonneg η hη) (h.decayConstant_pos η hη)
        (h.blockDegree_pos η hη) (h.concentration_gap η hη))
  have hconcentration :
      ∀ᵐ omega ∂μ, ∀ᶠ ell : ℕ in atTop,
        omega ∉ h.concentrationBad η ell :=
    ae_eventually_notMem_of_summable_measureReal hconcentrationSummable
  filter_upwards [hthin, hpaper, hconcentration] with omega
      hthinOmega hpaperOmega hconcentrationOmega
  refine ⟨h.boundConstant η, h.boundConstant_nonneg η hη, ?_⟩
  filter_upwards [(h.level_tendsto η hη).eventually hthinOmega,
      (h.level_tendsto η hη).eventually hpaperOmega,
      (h.level_tendsto η hη).eventually hconcentrationOmega] with N hNthin hNpaper hNconc
  exact h.bound_of_good η hη omega N hNthin hNpaper hNconc

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/AEInterpolation.lean.
section

open Filter MeasureTheory

namespace Erdos
namespace Problem520













def AETestPointBound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (M : Ω → ℕ → ℝ) (scale : ℕ → ℝ)
    (test : ℕ → ℕ) : Prop :=
  ∀ᵐ omega ∂μ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ k : ℕ in atTop,
      |M omega (test k)| ≤ C * scale (test k)





def AEIntervalIncrementBound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (M : Ω → ℕ → ℝ) (scale : ℕ → ℝ)
    (test : ℕ → ℕ) : Prop :=
  ∀ᵐ omega ∂μ, ∃ D : ℝ, 0 ≤ D ∧
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ,
      test k ≤ N → N ≤ test (k + 1) →
        |M omega N - M omega (test k)| ≤ D * scale (test (k + 1))




def AdjacentScaleComparable (scale : ℕ → ℝ) (test : ℕ → ℕ)
    (A : ℝ) : Prop :=
  0 ≤ A ∧ ∀ᶠ k : ℕ in atTop, ∀ N : ℕ,
    test k ≤ N → N ≤ test (k + 1) →
      scale (test k) ≤ A * scale N ∧
      scale (test (k + 1)) ≤ A * scale N



theorem eventually_exists_testBracket
    {test : ℕ → ℕ} (hcofinal : Tendsto test atTop atTop) :
    ∀ᶠ N : ℕ in atTop, ∃ k : ℕ,
      test k ≤ N ∧ N ≤ test (k + 1) := by
  filter_upwards [eventually_gt_atTop (test 0)] with N hN
  have hex : ∃ j : ℕ, N ≤ test j := by
    have heventually : ∀ᶠ j : ℕ in atTop, N ≤ test j :=
      hcofinal.eventually (eventually_ge_atTop N)
    exact heventually.exists
  let j := Nat.find hex
  have hj : N ≤ test j := Nat.find_spec hex
  have hj0 : j ≠ 0 := by
    intro hjzero
    have : N ≤ test 0 := by simpa [hjzero] using hj
    omega
  obtain ⟨k, hjk⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  rw [hjk] at hj
  refine ⟨k, ?_, ?_⟩
  · have hnot : ¬N ≤ test k := by
      intro hNk
      have hfind : Nat.find hex ≤ k := Nat.find_min' hex hNk
      change j ≤ k at hfind
      rw [hjk] at hfind
      omega
    omega
  · simpa [Nat.succ_eq_add_one] using hj




theorem eventually_exists_testBracket_and
    {test : ℕ → ℕ} (htest : Monotone test)
    (hcofinal : Tendsto test atTop atTop) {P : ℕ → Prop}
    (hP : ∀ᶠ k : ℕ in atTop, P k) :
    ∀ᶠ N : ℕ in atTop, ∃ k : ℕ,
      test k ≤ N ∧ N ≤ test (k + 1) ∧ P k := by
  rw [eventually_atTop] at hP
  obtain ⟨k₀, hk₀⟩ := hP
  filter_upwards [eventually_exists_testBracket hcofinal,
      eventually_gt_atTop (test k₀)] with N hbracket hN
  obtain ⟨k, hkN, hNk⟩ := hbracket
  refine ⟨k, hkN, hNk, hk₀ k ?_⟩
  by_contra hnot
  have hsucc : k + 1 ≤ k₀ := by omega
  have := htest hsucc
  omega







theorem ae_eventually_bound_of_testPoints_and_increments
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M : Ω → ℕ → ℝ} {scale : ℕ → ℝ} {test : ℕ → ℕ} {A : ℝ}
    (htest : Monotone test) (hcofinal : Tendsto test atTop atTop)
    (hscale : AdjacentScaleComparable scale test A)
    (hpoints : AETestPointBound μ M scale test)
    (hincrements : AEIntervalIncrementBound μ M scale test) :
    ∀ᵐ omega ∂μ, ∃ E : ℝ, 0 ≤ E ∧
      ∀ᶠ N : ℕ in atTop, |M omega N| ≤ E * scale N := by
  rcases hscale with ⟨hA, hscale⟩
  filter_upwards [hpoints, hincrements] with omega hpoint hincrement
  obtain ⟨C, hC, hpoint⟩ := hpoint
  obtain ⟨D, hD, hincrement⟩ := hincrement
  refine ⟨A * (C + D), mul_nonneg hA (add_nonneg hC hD), ?_⟩
  have hindex : ∀ᶠ k : ℕ in atTop,
      |M omega (test k)| ≤ C * scale (test k) ∧
      (∀ N : ℕ, test k ≤ N → N ≤ test (k + 1) →
        |M omega N - M omega (test k)| ≤ D * scale (test (k + 1))) ∧
      (∀ N : ℕ, test k ≤ N → N ≤ test (k + 1) →
        scale (test k) ≤ A * scale N ∧
        scale (test (k + 1)) ≤ A * scale N) := by
    filter_upwards [hpoint, hincrement, hscale] with k hkpoint hkincrement hkscale
    exact ⟨hkpoint, hkincrement, hkscale⟩
  filter_upwards [eventually_exists_testBracket_and htest hcofinal hindex] with N hN
  obtain ⟨k, hkN, hNk, hkpoint, hkincrement, hkscale⟩ := hN
  have hbase : |M omega (test k)| ≤ C * (A * scale N) :=
    hkpoint.trans (mul_le_mul_of_nonneg_left (hkscale N hkN hNk).1 hC)
  have hinc : |M omega N - M omega (test k)| ≤ D * (A * scale N) :=
    (hkincrement N hkN hNk).trans
      (mul_le_mul_of_nonneg_left (hkscale N hkN hNk).2 hD)
  calc
    |M omega N| =
        |M omega (test k) + (M omega N - M omega (test k))| := by ring_nf
    _ ≤ |M omega (test k)| + |M omega N - M omega (test k)| := abs_add_le _ _
    _ ≤ C * (A * scale N) + D * (A * scale N) := add_le_add hbase hinc
    _ = A * (C + D) * scale N := by ring




theorem criticalUpperBound_of_ae_testPoints_and_increments
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M : Ω → ℕ → ℝ} (test : ℝ → ℕ → ℕ) (A : ℝ → ℝ)
    (htest : ∀ η : ℝ, 0 < η → Monotone (test η))
    (hcofinal : ∀ η : ℝ, 0 < η → Tendsto (test η) atTop atTop)
    (hscale : ∀ η : ℝ, 0 < η →
      AdjacentScaleComparable (criticalScale η) (test η) (A η))
    (hpoints : ∀ η : ℝ, 0 < η →
      AETestPointBound μ M (criticalScale η) (test η))
    (hincrements : ∀ η : ℝ, 0 < η →
      AEIntervalIncrementBound μ M (criticalScale η) (test η)) :
    CriticalUpperBound μ M := by
  intro η hη
  exact ae_eventually_bound_of_testPoints_and_increments
    (htest η hη) (hcofinal η hη) (hscale η hη)
    (hpoints η hη) (hincrements η hη)

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateGaussianLowerTailAsymptotics.lean.
section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped Topology

namespace Erdos.Problem1144




theorem candidate_tendsto_mul_gaussianPDFReal_atTop
    {α : Type*} {l : Filter α} {m K : α → ℝ}
    (hm : Tendsto m l atTop)
    (hK : (fun t ↦ K t ^ 2) =o[l] (fun t ↦ Real.log (m t))) :
    Tendsto (fun t ↦ m t * gaussianPDFReal 0 1 (Real.sqrt 2 * K t + 1)) l atTop := by
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hc : 0 < c := by dsimp only [c]; positivity
  have hlog : Tendsto (fun t ↦ Real.log (m t)) l atTop := Real.tendsto_log_atTop.comp hm
  have hhalf : Tendsto (fun t ↦ (1 / 2 : ℝ) * Real.log (m t) - 1) l atTop := by
    simpa only [sub_eq_add_neg] using
      tendsto_atTop_add_const_right l (-1 : ℝ) (hlog.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
  have hsmall : Tendsto (fun t ↦ c * Real.exp ((1 / 2 : ℝ) * Real.log (m t) - 1)) l atTop :=
    (Real.tendsto_exp_atTop.comp hhalf).const_mul_atTop hc
  apply tendsto_atTop_mono' l _ hsmall
  filter_upwards [hm.eventually_ge_atTop 1,
    hK.bound (by norm_num : (0 : ℝ) < 1 / 4)] with t hm1 hk
  have hm0 : 0 < m t := by linarith
  have hlog0 : 0 ≤ Real.log (m t) := Real.log_nonneg hm1
  simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (K t)), abs_of_nonneg hlog0] at hk
  have hs : (Real.sqrt 2 * K t) ^ 2 = 2 * K t ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hquad : (Real.sqrt 2 * K t + 1) ^ 2 / 2 ≤ 2 * K t ^ 2 + 1 := by
    nlinarith [sq_nonneg (Real.sqrt 2 * K t - 1)]
  have he : (1 / 2 : ℝ) * Real.log (m t) - 1 ≤
      Real.log (m t) - (Real.sqrt 2 * K t + 1) ^ 2 / 2 := by linarith
  calc
    _ ≤ c * Real.exp (Real.log (m t) - (Real.sqrt 2 * K t + 1) ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hc.le
    _ = m t * gaussianPDFReal 0 1 (Real.sqrt 2 * K t + 1) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hm0]
      simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, c]
      rw [neg_div]
      ring

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateGaussianSlepianFinite.lean.
section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace Erdos.Problem1144


noncomputable abbrev candidatePiGaussian (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => gaussianReal 0 1)


theorem candidate_integrable_gaussian_coordinate {n : ℕ} (i : Fin n) :
    Integrable (fun x : Fin n → ℝ => x i) (candidatePiGaussian n) := by
  exact (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i).integrable_comp_of_integrable
      ((memLp_id_gaussianReal (μ := 0) (v := 1) (1 : NNReal)).integrable (by norm_num))


theorem candidate_integrable_piGaussian_of_bounded {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, ‖f x‖ ≤ C) : Integrable f (candidatePiGaussian n) := by
  exact Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)


theorem candidate_integrable_gaussian_coordinate_mul {n : ℕ} (i : Fin n)
    {f : (Fin n → ℝ) → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, ‖f x‖ ≤ C) :
    Integrable (fun x => x i * f x) (candidatePiGaussian n) :=
  (candidate_integrable_gaussian_coordinate i).mul_bdd
    hf.aestronglyMeasurable (ae_of_all _ hC)


def CandidateHasCoordinateDeriv {n : ℕ} (i : Fin (n + 1))
    (f df : (Fin (n + 1) → ℝ) → ℝ) : Prop :=
  ∀ t (y : Fin n → ℝ), HasDerivAt
    (fun s => f ((MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (n + 1) => ℝ) i).symm (s, y)))
    (df ((MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (n + 1) => ℝ) i).symm (t, y))) t



theorem candidate_piGaussian_integration_by_parts {n : ℕ} (i : Fin (n + 1))
    {f df : (Fin (n + 1) → ℝ) → ℝ}
    (hd : CandidateHasCoordinateDeriv i f df)
    (hf : Measurable f) (hdf : Measurable df) {B C : ℝ}
    (hB : ∀ x, ‖f x‖ ≤ B) (hC : ∀ x, ‖df x‖ ≤ C) :
    (∫ x, x i * f x ∂candidatePiGaussian (n + 1)) =
      ∫ x, df x ∂candidatePiGaussian (n + 1) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have he : MeasurePreserving e (candidatePiGaussian (n + 1))
      ((gaussianReal 0 1).prod (candidatePiGaussian n)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 1) i
  have hi := candidate_integrable_gaussian_coordinate_mul i hf hB
  have hdi := candidate_integrable_piGaussian_of_bounded hdf hC
  have his := he.symm.integrable_comp_of_integrable hi
  have hdis := he.symm.integrable_comp_of_integrable hdi
  simp only [Function.comp_def] at his hdis
  rw [← he.symm.integral_comp' (fun x => x i * f x),
    ← he.symm.integral_comp' df]
  rw [integral_prod_symm _ his, integral_prod_symm _ hdis]
  apply integral_congr_ae
  filter_upwards [] with y
  have hm : Measurable (fun t : ℝ => df (e.symm (t, y))) :=
    hdf.comp (e.symm.measurable.comp (measurable_id.prodMk measurable_const))
  have h := candidate_standardGaussian_integration_by_parts
    (fun t => hd t y) hm
    (fun t => show |f (e.symm (t, y))| ≤ B from hB _)
    (fun t => show |df (e.symm (t, y))| ≤ C from hC _)
  simpa [e] using h



theorem candidate_piGaussian_prod_integration_by_parts {n : ℕ}
    (i : Fin (n + 1)) {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [SFinite ν]
    {f df : (Fin (n + 1) → ℝ) × Ω → ℝ}
    (hd : ∀ y, CandidateHasCoordinateDeriv i (fun x => f (x, y))
      (fun x => df (x, y)))
    (hf : Measurable f) (hdf : Measurable df) {B C : Ω → ℝ}
    (hB : ∀ x y, ‖f (x, y)‖ ≤ B y) (hC : ∀ x y, ‖df (x, y)‖ ≤ C y)
    (hi : Integrable (fun z => z.1 i * f z) ((candidatePiGaussian (n + 1)).prod ν))
    (hdi : Integrable df ((candidatePiGaussian (n + 1)).prod ν)) :
    (∫ z, z.1 i * f z ∂((candidatePiGaussian (n + 1)).prod ν)) =
      ∫ z, df z ∂((candidatePiGaussian (n + 1)).prod ν) := by
  rw [integral_prod_symm _ hi, integral_prod_symm _ hdi]
  apply integral_congr_ae
  filter_upwards [] with y
  exact candidate_piGaussian_integration_by_parts i (hd y)
    (hf.comp (measurable_id.prodMk measurable_const))
    (hdf.comp (measurable_id.prodMk measurable_const)) (fun x => hB x y) (fun x => hC x y)

end Erdos.Problem1144

end
