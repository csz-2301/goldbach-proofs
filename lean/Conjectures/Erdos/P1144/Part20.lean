import Mathlib.Probability.Independence.ZeroOne
import Conjectures.Erdos.P1144.Part10
import Conjectures.Erdos.P1144.Part16
import Conjectures.Erdos.P1144.Part18
import Conjectures.Erdos.P1144.Part09

-- Adapted from Sigurd William Rachlew Høystad's Erdős #1144 proof.
-- https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6
-- Apache-2.0, see the original project license and third-party notices.

-- Adapted from Erdos/Problem1144/EndpointSeparationBridge.lean.
section

open MeasureTheory Filter
open scoped BigOperators ENNReal Topology

namespace Erdos
namespace Problem1144















def AbsErdos1144 : Prop :=
  ∀ᵐ omega ∂mu, ∀ A : ℝ, ∃ᶠ N : ℕ in atTop, A ≤ |normSum omega N|


def NegativeErdos1144 : Prop :=
  ∀ᵐ omega ∂mu, ∀ A : ℝ, ∃ᶠ N : ℕ in atTop, A ≤ -normSum omega N


def positiveErdos1144Point (omega : Omega) : Prop :=
  ∀ A : ℝ, ∃ᶠ N : ℕ in atTop, A ≤ normSum omega N


def negativeErdos1144Point (omega : Omega) : Prop :=
  ∀ A : ℝ, ∃ᶠ N : ℕ in atTop, A ≤ -normSum omega N


def absErdos1144Point (omega : Omega) : Prop :=
  ∀ A : ℝ, ∃ᶠ N : ℕ in atTop, A ≤ |normSum omega N|



def positiveErdos1144Event : Set Omega :=
  {omega | positiveErdos1144Point omega}


def negativeErdos1144Event : Set Omega :=
  {omega | negativeErdos1144Point omega}




theorem measurableSet_positiveErdos1144Event :
    MeasurableSet positiveErdos1144Event := by
  rw [show positiveErdos1144Event =
      ⋂ k : ℕ, ⋂ n0 : ℕ,
        ⋃ N : ℕ, {omega : Omega | n0 ≤ N ∧ (k : ℝ) ≤ normSum omega N} by
    ext omega
    simp only [positiveErdos1144Event, Set.mem_setOf_eq, Set.mem_iInter,
      Set.mem_iUnion]
    constructor
    · intro h k n0
      rcases (frequently_atTop.mp (h k)) n0 with ⟨N, hN_ge, hN⟩
      exact ⟨N, hN_ge, hN⟩
    · intro h A
      rcases exists_nat_ge A with ⟨k, hAk⟩
      rw [frequently_atTop]
      intro n0
      rcases h k n0 with ⟨N, hN_ge, hN⟩
      exact ⟨N, hN_ge, le_trans hAk hN⟩]
  refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun n0 =>
    MeasurableSet.iUnion fun N => ?_
  by_cases hN : n0 ≤ N
  · simpa [hN] using measurableSet_le measurable_const (measurable_normSum N)
  · simp [hN]





structure PositiveErdos1144MeasureZeroOne where
  measure_zero_or_one : mu positiveErdos1144Event = 0 ∨ mu positiveErdos1144Event = 1



abbrev coordinateTailMeasurableSpace : MeasurableSpace Omega :=
  limsup
    (fun n : ℕ => MeasurableSpace.comap (fun omega : Omega => omega n) inferInstance)
    atTop


abbrev coordinateTailFromMeasurableSpace (n : ℕ) : MeasurableSpace Omega :=
  ⨆ i : ℕ, ⨆ _hi : i ≥ n,
    MeasurableSpace.comap (fun omega : Omega => omega i) inferInstance









structure PositiveNegativeMeasureSymmetry where
  measure_eq : mu positiveErdos1144Event = mu negativeErdos1144Event




structure PositiveNegativeMeasureDomination where
  negative_le_positive : mu negativeErdos1144Event ≤ mu positiveErdos1144Event



def positiveNegativeMeasureDomination_of_measureSymmetry
    (h : PositiveNegativeMeasureSymmetry) :
    PositiveNegativeMeasureDomination where
  negative_le_positive := by
    rw [← h.measure_eq]



theorem positive_zero_one_of_measure_zero_or_one
    (h : PositiveErdos1144MeasureZeroOne) :
    (∀ᵐ omega ∂mu, positiveErdos1144Point omega) ∨
      (∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega) := by
  rcases h.measure_zero_or_one with hzero | hone
  · right
    have hnot_mem : ∀ᵐ omega ∂mu, omega ∉ positiveErdos1144Event :=
      measure_eq_zero_iff_ae_notMem.mp hzero
    filter_upwards [hnot_mem] with omega homega
    simpa [positiveErdos1144Event] using homega
  · left
    have hmem : positiveErdos1144Event ∈ ae mu :=
      (MeasureTheory.mem_ae_iff_prob_eq_one measurableSet_positiveErdos1144Event).mpr hone
    exact hmem









theorem pointwise_absErdos1144_imp_positive_or_negative
    (omega : Omega)
    (habs : absErdos1144Point omega) :
    positiveErdos1144Point omega ∨ negativeErdos1144Point omega := by
  by_cases hpos : positiveErdos1144Point omega
  · exact Or.inl hpos
  · right
    rw [negativeErdos1144Point]
    rw [positiveErdos1144Point] at hpos
    rw [not_forall] at hpos
    rcases hpos with ⟨A0, hnot_freq⟩
    have hnot_eventually :
        ∀ᶠ N : ℕ in atTop, ¬ A0 ≤ normSum omega N :=
      not_frequently.mp hnot_freq
    intro B
    let C : ℝ := max (max A0 B) 1
    have hA0C : A0 ≤ C := by
      exact le_trans (le_max_left A0 B) (le_max_left (max A0 B) 1)
    have hBC : B ≤ C := by
      exact le_trans (le_max_right A0 B) (le_max_left (max A0 B) 1)
    exact
      ((habs C).and_eventually hnot_eventually).mono fun N hN => by
        rcases hN with ⟨habsN, hnotN⟩
        let x : ℝ := normSum omega N
        have hx_lt_A0 : x < A0 := lt_of_not_ge hnotN
        have hx_lt_C : x < C := lt_of_lt_of_le hx_lt_A0 hA0C
        have hx_neg : x < 0 := by
          by_contra hx_not_neg
          have hx_nonneg : 0 ≤ x := le_of_not_gt hx_not_neg
          have hx_abs : |x| = x := abs_of_nonneg hx_nonneg
          have hC_le_x : C ≤ x := by
            simpa [x, hx_abs] using habsN
          linarith
        have hC_le_neg : C ≤ -x := by
          simpa [x, abs_of_neg hx_neg] using habsN
        exact le_trans hBC hC_le_neg




theorem absErdos1144_imp_positive_or_negative_ae
    (h : AbsErdos1144) :
    ∀ᵐ omega ∂mu, positiveErdos1144Point omega ∨ negativeErdos1144Point omega := by
  filter_upwards [h] with omega homega
  exact
    pointwise_absErdos1144_imp_positive_or_negative omega
      (by simpa [absErdos1144Point] using homega)






structure AbsToPositiveSignAdapter where
  abs : AbsErdos1144
  positive_zero_one :
    (∀ᵐ omega ∂mu, positiveErdos1144Point omega) ∨
      (∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega)
  negative_null_of_positive_null :
    (∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega) →
      (∀ᵐ omega ∂mu, ¬ negativeErdos1144Point omega)



structure PositiveNegativeSignSymmetry where
  transform : Omega → Omega
  measurePreserving : MeasurePreserving transform mu mu
  negative_imp_positive_transform :
    ∀ omega, negativeErdos1144Point omega →
      positiveErdos1144Point (transform omega)



theorem negative_null_of_positive_null_of_signSymmetry
    (h : PositiveNegativeSignSymmetry)
    (hpos_null : ∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega) :
    ∀ᵐ omega ∂mu, ¬ negativeErdos1144Point omega := by
  have hmap :
      ∀ᵐ omega ∂(mu.map h.transform), ¬ positiveErdos1144Point omega := by
    simpa [h.measurePreserving.map_eq] using hpos_null
  have hpull :
      ∀ᵐ omega ∂mu, ¬ positiveErdos1144Point (h.transform omega) :=
    MeasureTheory.ae_of_ae_map h.measurePreserving.aemeasurable hmap
  filter_upwards [hpull] with omega hpull hneg
  exact hpull (h.negative_imp_positive_transform omega hneg)



theorem negative_null_of_positive_null_of_measureDomination
    (h : PositiveNegativeMeasureDomination)
    (hpos_null : ∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega) :
    ∀ᵐ omega ∂mu, ¬ negativeErdos1144Point omega := by
  have hpos_zero : mu positiveErdos1144Event = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hpos_null] with omega homega
    simpa [positiveErdos1144Event] using homega
  have hneg_zero : mu negativeErdos1144Event = 0 := by
    exact le_antisymm (by simpa [hpos_zero] using h.negative_le_positive) (zero_le)
  have hnot_mem : ∀ᵐ omega ∂mu, omega ∉ negativeErdos1144Event :=
    measure_eq_zero_iff_ae_notMem.mp hneg_zero
  filter_upwards [hnot_mem] with omega homega
  simpa [negativeErdos1144Event] using homega




noncomputable def absToPositiveSignAdapter_of_signSymmetry
    (habs : AbsErdos1144)
    (hzero :
      (∀ᵐ omega ∂mu, positiveErdos1144Point omega) ∨
        (∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega))
    (hsym : PositiveNegativeSignSymmetry) :
    AbsToPositiveSignAdapter where
  abs := habs
  positive_zero_one := hzero
  negative_null_of_positive_null :=
    negative_null_of_positive_null_of_signSymmetry hsym




noncomputable def absToPositiveSignAdapter_of_measureDomination
    (habs : AbsErdos1144)
    (hzero :
      (∀ᵐ omega ∂mu, positiveErdos1144Point omega) ∨
        (∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega))
    (hdom : PositiveNegativeMeasureDomination) :
    AbsToPositiveSignAdapter where
  abs := habs
  positive_zero_one := hzero
  negative_null_of_positive_null :=
    negative_null_of_positive_null_of_measureDomination hdom




noncomputable def absToPositiveSignAdapter_of_measureSymmetry
    (habs : AbsErdos1144)
    (hzero :
      (∀ᵐ omega ∂mu, positiveErdos1144Point omega) ∨
        (∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega))
    (hsym : PositiveNegativeMeasureSymmetry) :
    AbsToPositiveSignAdapter :=
  absToPositiveSignAdapter_of_measureDomination
    habs
    hzero
    (positiveNegativeMeasureDomination_of_measureSymmetry hsym)



noncomputable def absToPositiveSignAdapter_of_measureZeroOneSignSymmetry
    (habs : AbsErdos1144)
    (hzero : PositiveErdos1144MeasureZeroOne)
    (hsym : PositiveNegativeSignSymmetry) :
    AbsToPositiveSignAdapter :=
  absToPositiveSignAdapter_of_signSymmetry
    habs
    (positive_zero_one_of_measure_zero_or_one hzero)
    hsym



noncomputable def absToPositiveSignAdapter_of_measureZeroOneMeasureDomination
    (habs : AbsErdos1144)
    (hzero : PositiveErdos1144MeasureZeroOne)
    (hdom : PositiveNegativeMeasureDomination) :
    AbsToPositiveSignAdapter :=
  absToPositiveSignAdapter_of_measureDomination
    habs
    (positive_zero_one_of_measure_zero_or_one hzero)
    hdom



noncomputable def absToPositiveSignAdapter_of_measureZeroOneMeasureSymmetry
    (habs : AbsErdos1144)
    (hzero : PositiveErdos1144MeasureZeroOne)
    (hsym : PositiveNegativeMeasureSymmetry) :
    AbsToPositiveSignAdapter :=
  absToPositiveSignAdapter_of_measureZeroOneMeasureDomination
    habs
    hzero
    (positiveNegativeMeasureDomination_of_measureSymmetry hsym)



theorem erdos1144_of_absToPositiveSignAdapter
    (h : AbsToPositiveSignAdapter) :
    Erdos1144 := by
  rcases h.positive_zero_one with hpos | hpos_null
  · simpa [Erdos1144, positiveErdos1144Point] using hpos
  · have hneg_null : ∀ᵐ omega ∂mu, ¬ negativeErdos1144Point omega :=
      h.negative_null_of_positive_null hpos_null
    have hsign : ∀ᵐ omega ∂mu,
        positiveErdos1144Point omega ∨ negativeErdos1144Point omega :=
      absErdos1144_imp_positive_or_negative_ae h.abs
    have hfalse : ∀ᵐ _omega ∂mu, False := by
      filter_upwards [hsign, hpos_null, hneg_null] with omega hpn hp hn
      exact hpn.elim hp hn
    have hbot : ae mu = ⊥ := eventually_false_iff_eq_bot.mp hfalse
    exact False.elim ((inferInstance : NeBot (ae mu)).ne hbot)






theorem erdos1144_of_absErdos1144_of_measureZeroOneMeasureDomination
    (habs : AbsErdos1144)
    (hzero : PositiveErdos1144MeasureZeroOne)
    (hdom : PositiveNegativeMeasureDomination) :
    Erdos1144 :=
  erdos1144_of_absToPositiveSignAdapter
    (absToPositiveSignAdapter_of_measureZeroOneMeasureDomination habs hzero hdom)










def absBlockSuccess (X Y : ℕ → ℕ) (M : ℕ → ℝ) (omega : Omega) (j : ℕ) :
    Prop :=
  ∃ N ∈ Finset.Icc (X j) (Y j), M j ≤ |normSum omega N|


def absBlockFailure (X Y : ℕ → ℕ) (M : ℕ → ℝ) (j : ℕ) : Set Omega :=
  {omega | ¬ absBlockSuccess X Y M omega j}


structure AbsBlockOmega where
  X : ℕ → ℕ
  Y : ℕ → ℕ
  M : ℕ → ℝ
  fail : ℕ → ℝ≥0∞
  X_tendsto : Tendsto X atTop atTop
  M_tendsto : Tendsto M atTop atTop
  fail_summable : (∑' j, fail j) ≠ ⊤
  prob_fail :
    ∀ j, mu (absBlockFailure X Y M j) ≤ fail j


theorem absErdos1144_of_absBlockOmega
    (h : AbsBlockOmega) :
    AbsErdos1144 := by
  let F : ℕ → Set Omega := absBlockFailure h.X h.Y h.M
  have htsum : (∑' j, mu (F j)) ≠ ⊤ := by
    exact ne_top_of_le_ne_top h.fail_summable (ENNReal.tsum_le_tsum h.prob_fail)
  have hbc : mu (limsup F atTop) = 0 :=
    MeasureTheory.measure_limsup_atTop_eq_zero (μ := mu) (s := F) htsum
  have hnotlimsup : ∀ᵐ omega ∂mu, omega ∉ limsup F atTop := by
    rw [MeasureTheory.ae_iff]
    simpa using hbc
  filter_upwards [hnotlimsup] with omega homega A
  have hsucc_eventually :
      ∀ᶠ j : ℕ in atTop, absBlockSuccess h.X h.Y h.M omega j := by
    rw [Filter.mem_limsup_iff_frequently_mem] at homega
    simpa [F, absBlockFailure, Filter.Frequently] using homega
  rw [Filter.Frequently]
  intro hbad
  rw [eventually_atTop] at hbad
  rcases hbad with ⟨N0, hN0⟩
  have hMev : ∀ᶠ j : ℕ in atTop, A ≤ h.M j :=
    h.M_tendsto.eventually_ge_atTop A
  have hXev : ∀ᶠ j : ℕ in atTop, N0 ≤ h.X j :=
    h.X_tendsto.eventually_ge_atTop N0
  rcases (hsucc_eventually.and (hMev.and hXev)).exists with
    ⟨j, hsucc, hMj, hXj⟩
  rcases hsucc with ⟨N, hNmem, hMle⟩
  have hXleN : h.X j ≤ N := (Finset.mem_Icc.mp hNmem).1
  exact hN0 N (le_trans hXj hXleN) (le_trans hMj hMle)


def endpointSeparationValue
    (X : ℕ → Omega → ℝ) (lambda : ℝ) (a b : ℕ) (omega : Omega) : ℝ :=
  X b omega - lambda * X a omega


def endpointSeparationLargeEvent
    (X : ℕ → Omega → ℝ) (lambda : ℝ) (a b : ℕ) (T : ℝ) : Set Omega :=
  {omega | T ≤ |endpointSeparationValue X lambda a b omega|}


def endpointAbsPairSuccessEvent
    (X : ℕ → Omega → ℝ) (M : ℝ) (a b : ℕ) : Set Omega :=
  {omega | M ≤ |X a omega| ∨ M ≤ |X b omega|}


theorem measurableSet_endpointAbsPairSuccessEvent
    (M : ℝ) (a b : ℕ) :
    MeasurableSet
      (endpointAbsPairSuccessEvent (fun N omega => normSum omega N) M a b) := by
  have ha : MeasurableSet {omega : Omega | M ≤ |normSum omega a|} :=
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp (measurable_normSum a))
  have hb : MeasurableSet {omega : Omega | M ≤ |normSum omega b|} :=
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp (measurable_normSum b))
  exact ha.union hb



theorem endpointSeparationLarge_subset_endpointAbsPairSuccess
    (X : ℕ → Omega → ℝ) (lambda M T : ℝ) (a b : ℕ)
    (hT : (1 + |lambda|) * M < T) :
    endpointSeparationLargeEvent X lambda a b T ⊆
      endpointAbsPairSuccessEvent X M a b := by
  intro omega hsep
  by_contra hnot
  rw [endpointAbsPairSuccessEvent, Set.mem_setOf_eq, not_or] at hnot
  rcases hnot with ⟨ha_not, hb_not⟩
  have ha_lt : |X a omega| < M := lt_of_not_ge ha_not
  have hb_lt : |X b omega| < M := lt_of_not_ge hb_not
  have hsep_bound :
      |endpointSeparationValue X lambda a b omega| <
        (1 + |lambda|) * M := by
    calc
      |endpointSeparationValue X lambda a b omega|
          = |X b omega - lambda * X a omega| := rfl
      _ ≤ |X b omega| + |lambda * X a omega| := abs_sub _ _
      _ = |X b omega| + |lambda| * |X a omega| := by rw [abs_mul]
      _ < M + |lambda| * M := by
            exact add_lt_add_of_lt_of_le hb_lt
              (mul_le_mul_of_nonneg_left (le_of_lt ha_lt) (abs_nonneg lambda))
      _ = (1 + |lambda|) * M := by ring
  change T ≤ |endpointSeparationValue X lambda a b omega| at hsep
  linarith


def shiftedFreshLargeEvent (A Z : Omega → ℝ) (U : ℝ) : Set Omega :=
  {omega | U ≤ |A omega + Z omega|}


def shiftedFreshReflectedLargeEvent (A Z : Omega → ℝ) (U : ℝ) : Set Omega :=
  {omega | U ≤ |A omega - Z omega|}


def freshLargeEvent (Z : Omega → ℝ) (U : ℝ) : Set Omega :=
  {omega | U ≤ |Z omega|}






theorem measureReal_freshLargeEvent_lower_of_second_fourth
    (Z : Omega → ℝ) (U V K : ℝ)
    (hZ : Measurable Z)
    (hV : 0 < V)
    (hK : 0 < K)
    (hU_sq : U ^ 2 ≤ V / 2)
    (hsecond_int : Integrable (fun omega => (Z omega) ^ 2) mu)
    (hfourth_int : Integrable (fun omega => (Z omega) ^ 4) mu)
    (hsecond : V ≤ ∫ omega, (Z omega) ^ 2 ∂mu)
    (hfourth : (∫ omega, (Z omega) ^ 4 ∂mu) ≤ K * V ^ 2) :
    1 / (4 * K) ≤ mu.real (freshLargeEvent Z U) := by
  let E := freshLargeEvent Z U
  let Y : Omega → ℝ := fun omega => (Z omega) ^ 2
  let Q : Omega → ℝ := fun omega => (Z omega) ^ 4
  have hE : MeasurableSet E := by
    exact measurableSet_le measurable_const (continuous_abs.measurable.comp hZ)
  have hY_int : Integrable Y mu := hsecond_int
  have hQ_int : Integrable Q mu := hfourth_int
  have hEY_int : Integrable (fun omega => E.indicator Y omega) mu :=
    hY_int.indicator hE
  have hprob_univ : mu.real Set.univ = 1 := by
    rw [measureReal_def, measure_univ]
    norm_num
  have hY_upper_point :
      ∀ omega, Y omega ≤ V / 2 + E.indicator Y omega := by
    intro omega
    by_cases homega : omega ∈ E
    · rw [Set.indicator_of_mem homega]
      linarith [show 0 ≤ V / 2 by positivity]
    · have hlt : |Z omega| < U := lt_of_not_ge homega
      have habs_le : |Z omega| ≤ U := le_of_lt hlt
      have hsquare_abs : |Z omega| ^ 2 ≤ U ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg (Z omega)) habs_le 2
      have hY_le_U : Y omega ≤ U ^ 2 := by
        rw [← abs_pow] at hsquare_abs
        simpa [Y, abs_of_nonneg (sq_nonneg (Z omega))] using hsquare_abs
      have hY_le_V : Y omega ≤ V / 2 := hY_le_U.trans hU_sq
      simpa [E, Y, homega] using hY_le_V
  have hY_integral_upper :
      (∫ omega, Y omega ∂mu) ≤
        ∫ omega, (V / 2 + E.indicator Y omega) ∂mu := by
    exact
      integral_mono hY_int ((integrable_const (V / 2)).add hEY_int)
        hY_upper_point
  have hEY_lower : V / 2 ≤ ∫ omega, E.indicator Y omega ∂mu := by
    have hupper :
        (∫ omega, Y omega ∂mu) ≤
          V / 2 + ∫ omega, E.indicator Y omega ∂mu := by
      calc
        (∫ omega, Y omega ∂mu)
            ≤ ∫ omega, (V / 2 + E.indicator Y omega) ∂mu := hY_integral_upper
        _ = V / 2 + ∫ omega, E.indicator Y omega ∂mu := by
              rw [integral_add (integrable_const (V / 2)) hEY_int]
              simp [integral_const, hprob_univ]
    linarith
  have hden_pos : 0 < 4 * K * V := by positivity
  have hKV_pos : 0 < K * V := by positivity
  let Rhs : Omega → ℝ :=
    fun omega => Q omega / (4 * K * V) +
      (K * V) * E.indicator (fun _ : Omega => (1 : ℝ)) omega
  have hRhs_int : Integrable Rhs mu := by
    refine (hQ_int.div_const (4 * K * V)).add ?_
    exact ((integrable_const (1 : ℝ)).indicator hE).const_mul (K * V)
  have hYoung_point : ∀ omega, E.indicator Y omega ≤ Rhs omega := by
    intro omega
    by_cases homega : omega ∈ E
    · have hq_eq : Q omega = (Y omega) ^ 2 := by
        simp [Q, Y]
        ring
      have hyoung : Y omega ≤ Q omega / (4 * K * V) + K * V := by
        rw [hq_eq]
        field_simp [hden_pos.ne']
        nlinarith [sq_nonneg (Y omega - 2 * K * V)]
      simpa [Rhs, Y, homega] using hyoung
    · have hnonneg : 0 ≤ Q omega / (4 * K * V) := by
        exact div_nonneg (by positivity) hden_pos.le
      simp [Rhs, Y, homega, hnonneg]
  have hEY_upper :
      (∫ omega, E.indicator Y omega ∂mu) ≤
        V / 4 + K * V * mu.real E := by
    have hmono :
        (∫ omega, E.indicator Y omega ∂mu) ≤ ∫ omega, Rhs omega ∂mu :=
      integral_mono hEY_int hRhs_int hYoung_point
    have hRhs_eval :
        (∫ omega, Rhs omega ∂mu) =
          (∫ omega, Q omega ∂mu) / (4 * K * V) + K * V * mu.real E := by
      have hIndOne :
          (∫ omega, E.indicator (fun _ : Omega => (1 : ℝ)) omega ∂mu) =
            mu.real E := by
        exact MeasureTheory.integral_indicator_one (μ := mu) hE
      rw [show (∫ omega, Rhs omega ∂mu) =
          (∫ omega, Q omega / (4 * K * V) ∂mu) +
            ∫ omega,
              (K * V) * E.indicator (fun _ : Omega => (1 : ℝ)) omega ∂mu by
            rw [integral_add (hQ_int.div_const (4 * K * V))
              (((integrable_const (1 : ℝ)).indicator hE).const_mul (K * V))]]
      rw [integral_div]
      rw [integral_const_mul]
      rw [hIndOne]
    calc
      (∫ omega, E.indicator Y omega ∂mu)
          ≤ ∫ omega, Rhs omega ∂mu := hmono
      _ = (∫ omega, Q omega ∂mu) / (4 * K * V) + K * V * mu.real E :=
          hRhs_eval
      _ ≤ (K * V ^ 2) / (4 * K * V) + K * V * mu.real E := by
          have hfourthQ : (∫ omega, Q omega ∂mu) ≤ K * V ^ 2 := by
            simpa [Q] using hfourth
          have hdivle :
              (∫ omega, Q omega ∂mu) / (4 * K * V) ≤
                (K * V ^ 2) / (4 * K * V) :=
            div_le_div_of_nonneg_right hfourthQ hden_pos.le
          simpa [add_comm, add_left_comm, add_assoc] using
            (add_le_add_left) hdivle (K * V * mu.real E)
      _ = V / 4 + K * V * mu.real E := by
          field_simp [hK.ne', hV.ne']
  have hmain : V / 2 ≤ V / 4 + K * V * mu.real E :=
    hEY_lower.trans hEY_upper
  have hmul : V / 4 ≤ K * V * mu.real E := by linarith
  have hdiv : V / 4 / (K * V) ≤ mu.real E := by
    have hmul' : V / 4 ≤ mu.real E * (K * V) := by
      rwa [mul_comm] at hmul
    exact (div_le_iff₀ hKV_pos).2 hmul'
  calc
    1 / (4 * K) = V / 4 / (K * V) := by
      field_simp [hK.ne', hV.ne']
    _ ≤ mu.real E := hdiv



def remainderSmallEvent (R : Omega → ℝ) (eps : ℝ) : Set Omega :=
  {omega | |R omega| ≤ eps}



theorem freshLarge_subset_shiftedFresh_or_reflected
    (A Z : Omega → ℝ) (U : ℝ) :
    freshLargeEvent Z U ⊆
      shiftedFreshLargeEvent A Z U ∪ shiftedFreshReflectedLargeEvent A Z U := by
  intro omega hfresh
  by_contra hnot
  rw [Set.mem_union, not_or] at hnot
  rcases hnot with ⟨hnotPlus, hnotMinus⟩
  change ¬ U ≤ |A omega + Z omega| at hnotPlus
  change ¬ U ≤ |A omega - Z omega| at hnotMinus
  have hplus_lt : |A omega + Z omega| < U := lt_of_not_ge hnotPlus
  have hminus_lt : |A omega - Z omega| < U := lt_of_not_ge hnotMinus
  have hdiff_le :
      |(A omega + Z omega) - (A omega - Z omega)| ≤
        |A omega + Z omega| + |A omega - Z omega| :=
    abs_sub _ _
  have hdiff_eq :
      |(A omega + Z omega) - (A omega - Z omega)| = 2 * |Z omega| := by
    rw [show (A omega + Z omega) - (A omega - Z omega) = 2 * Z omega by ring]
    simp [abs_mul]
  have htwo_lt : 2 * |Z omega| < 2 * U := by
    rw [hdiff_eq] at hdiff_le
    linarith
  have hz_lt : |Z omega| < U := by
    nlinarith
  change U ≤ |Z omega| at hfresh
  linarith




theorem measureReal_shiftedFreshLarge_lower_of_freshLarge
    (A Z : Omega → ℝ) (U p : ℝ)
    (hreflect :
      mu.real (shiftedFreshLargeEvent A Z U) =
        mu.real (shiftedFreshReflectedLargeEvent A Z U))
    (hfresh : p ≤ mu.real (freshLargeEvent Z U)) :
    p / 2 ≤ mu.real (shiftedFreshLargeEvent A Z U) := by
  let F := freshLargeEvent Z U
  let P := shiftedFreshLargeEvent A Z U
  let R := shiftedFreshReflectedLargeEvent A Z U
  have hsubset : F ⊆ P ∪ R :=
    freshLarge_subset_shiftedFresh_or_reflected A Z U
  have hF_le : mu.real F ≤ mu.real P + mu.real R := by
    calc
      mu.real F ≤ mu.real (P ∪ R) := measureReal_mono hsubset
      _ ≤ mu.real P + mu.real R := measureReal_union_le P R
  have hF_le_two : mu.real F ≤ 2 * mu.real P := by
    linarith
  linarith




theorem measureReal_shiftedFreshLarge_eq_reflected_of_measurePreserving
    (A Z : Omega → ℝ) (U : ℝ) (tau : Omega → Omega)
    (htau : MeasurePreserving tau mu mu)
    (hA : ∀ omega, A (tau omega) = A omega)
    (hZ : ∀ omega, Z (tau omega) = -Z omega) :
    mu.real (shiftedFreshLargeEvent A Z U) =
      mu.real (shiftedFreshReflectedLargeEvent A Z U) := by
  let P := shiftedFreshLargeEvent A Z U
  let R := shiftedFreshReflectedLargeEvent A Z U
  have hpreP : tau ⁻¹' P = R := by
    ext omega
    simp [P, R, shiftedFreshLargeEvent, shiftedFreshReflectedLargeEvent,
      hA omega, hZ omega, sub_eq_add_neg]
  have hpreR : tau ⁻¹' R = P := by
    ext omega
    simp [P, R, shiftedFreshLargeEvent, shiftedFreshReflectedLargeEvent,
      hA omega, hZ omega, sub_eq_add_neg]
  have hR_le_P : mu R ≤ mu P := by
    calc
      mu R = mu (tau ⁻¹' P) := by rw [hpreP]
      _ ≤ mu P := htau.measure_preimage_le P
  have hP_le_R : mu P ≤ mu R := by
    calc
      mu P = mu (tau ⁻¹' R) := by rw [hpreR]
      _ ≤ mu R := htau.measure_preimage_le R
  have hmeasure : mu P = mu R := le_antisymm hP_le_R hR_le_P
  simp [P, R, measureReal_def, hmeasure]




theorem shiftedFreshLarge_inter_remainderSmall_subset_separationLarge
    (D A Z R : Omega → ℝ) (U eps T : ℝ)
    (hdecomp : ∀ omega, D omega = A omega + Z omega + R omega)
    (hT : T ≤ U - eps) :
    shiftedFreshLargeEvent A Z U ∩ remainderSmallEvent R eps ⊆
      {omega | T ≤ |D omega|} := by
  intro omega homega
  rcases homega with ⟨hfresh, hrem⟩
  change U ≤ |A omega + Z omega| at hfresh
  change |R omega| ≤ eps at hrem
  have htri : |A omega + Z omega| ≤ |D omega| + |R omega| := by
    have hAZ : A omega + Z omega = D omega - R omega := by
      rw [hdecomp omega]
      ring
    rw [hAZ]
    simpa [sub_eq_add_neg, abs_neg] using abs_add_le (D omega) (-(R omega))
  change T ≤ |D omega|
  linarith



theorem shiftedFreshLarge_inter_remainderSmall_subset_endpointAbsPairSuccess
    (X : ℕ → Omega → ℝ) (lambda M T U eps : ℝ) (a b : ℕ)
    (A Z R : Omega → ℝ)
    (hdecomp :
      ∀ omega,
        endpointSeparationValue X lambda a b omega =
          A omega + Z omega + R omega)
    (hT : T ≤ U - eps)
    (hM : (1 + |lambda|) * M < T) :
    shiftedFreshLargeEvent A Z U ∩ remainderSmallEvent R eps ⊆
      endpointAbsPairSuccessEvent X M a b := by
  intro omega homega
  exact
    endpointSeparationLarge_subset_endpointAbsPairSuccess X lambda M T a b hM
      ((shiftedFreshLarge_inter_remainderSmall_subset_separationLarge
          (fun omega => endpointSeparationValue X lambda a b omega)
          A Z R U eps T hdecomp hT)
        homega)




theorem measureReal_lower_of_inter_good_subset
    (E G S : Set Omega) (p q : ℝ)
    (hsubset : E ∩ G ⊆ S)
    (hE : p ≤ mu.real E)
    (hbad : mu.real Gᶜ ≤ q) :
    p - q ≤ mu.real S := by
  have hcover : E ⊆ S ∪ Gᶜ := by
    intro omega homega
    by_cases hG : omega ∈ G
    · exact Or.inl (hsubset ⟨homega, hG⟩)
    · exact Or.inr hG
  have hE_le : mu.real E ≤ mu.real S + mu.real Gᶜ := by
    calc
      mu.real E ≤ mu.real (S ∪ Gᶜ) := measureReal_mono hcover
      _ ≤ mu.real S + mu.real Gᶜ := measureReal_union_le S Gᶜ
  linarith



theorem measure_compl_le_of_measureReal_ge_one_sub
    (S : Set Omega) (delta : ℝ)
    (hS : MeasurableSet S)
    (hlower : 1 - delta ≤ mu.real S) :
    mu Sᶜ ≤ ENNReal.ofReal delta := by
  have hreal : mu.real Sᶜ ≤ delta := by
    have hsum := probReal_add_probReal_compl (μ := mu) hS
    linarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top mu Sᶜ)]
  exact ENNReal.ofReal_le_ofReal hreal




theorem measureReal_endpointAbsPairSuccess_lower_of_freshLarge
    (X : ℕ → Omega → ℝ) (lambda M T U eps : ℝ) (a b : ℕ)
    (A Z R : Omega → ℝ) (p q : ℝ)
    (hdecomp :
      ∀ omega,
        endpointSeparationValue X lambda a b omega =
          A omega + Z omega + R omega)
    (hT : T ≤ U - eps)
    (hM : (1 + |lambda|) * M < T)
    (hreflect :
      mu.real (shiftedFreshLargeEvent A Z U) =
        mu.real (shiftedFreshReflectedLargeEvent A Z U))
    (hfresh : p ≤ mu.real (freshLargeEvent Z U))
    (hbad : mu.real (remainderSmallEvent R eps)ᶜ ≤ q) :
    p / 2 - q ≤ mu.real (endpointAbsPairSuccessEvent X M a b) := by
  have hshift :
      p / 2 ≤ mu.real (shiftedFreshLargeEvent A Z U) :=
    measureReal_shiftedFreshLarge_lower_of_freshLarge A Z U p hreflect hfresh
  exact
    measureReal_lower_of_inter_good_subset
      (shiftedFreshLargeEvent A Z U)
      (remainderSmallEvent R eps)
      (endpointAbsPairSuccessEvent X M a b)
      (p / 2) q
      (shiftedFreshLarge_inter_remainderSmall_subset_endpointAbsPairSuccess
        X lambda M T U eps a b A Z R hdecomp hT hM)
      hshift hbad



theorem measureReal_abs_error_gt_le_second
    (E : Omega → ℝ) (A V : ℝ)
    (hA : 0 < A)
    (hint : Integrable (fun omega => (E omega) ^ 2) mu)
    (hsecond : (∫ omega, (E omega) ^ 2 ∂mu) ≤ V) :
    mu.real {omega | A < |E omega|} ≤ V / A ^ 2 := by
  let T : Set Omega := {omega | A ^ 2 ≤ (E omega) ^ 2}
  have hsubset : {omega | A < |E omega|} ⊆ T := by
    intro omega hlt
    have hAle : A ≤ |E omega| := le_of_lt hlt
    have hsquare : A ^ 2 ≤ |E omega| ^ 2 :=
      pow_le_pow_left₀ hA.le hAle 2
    rw [← abs_pow] at hsquare
    simpa [T, abs_of_nonneg (by positivity : 0 ≤ (E omega) ^ 2)] using hsquare
  have hnonneg : 0 ≤ᵐ[mu] fun omega => (E omega) ^ 2 :=
    ae_of_all _ fun omega => by positivity
  have hmarkov :=
    mul_meas_ge_le_integral_of_nonneg (μ := mu)
      (f := fun omega => (E omega) ^ 2)
      hnonneg hint (A ^ 2)
  have hTreal : mu.real T ≤ V / A ^ 2 := by
    have hmul : A ^ 2 * mu.real T ≤ V :=
      le_trans hmarkov hsecond
    rw [le_div_iff₀ (pow_pos hA 2)]
    simpa [mul_comm] using hmul
  exact (measureReal_mono hsubset).trans hTreal



theorem measureReal_remainderSmall_compl_le_second
    (R : Omega → ℝ) (eps second : ℝ)
    (heps : 0 < eps)
    (hint : Integrable (fun omega => (R omega) ^ 2) mu)
    (hsecond : (∫ omega, (R omega) ^ 2 ∂mu) ≤ second) :
    mu.real (remainderSmallEvent R eps)ᶜ ≤ second / eps ^ 2 := by
  have hsubset :
      (remainderSmallEvent R eps)ᶜ ⊆ {omega | eps < |R omega|} := by
    intro omega hnot
    change ¬ |R omega| ≤ eps at hnot
    exact lt_of_not_ge hnot
  calc
    mu.real (remainderSmallEvent R eps)ᶜ
        ≤ mu.real {omega | eps < |R omega|} :=
          measureReal_mono hsubset
    _ ≤ second / eps ^ 2 :=
          measureReal_abs_error_gt_le_second R eps second heps hint hsecond





theorem measureReal_endpointAbsPairSuccess_lower_of_second_fourth
    (X : ℕ → Omega → ℝ) (lambda M T U eps : ℝ) (a b : ℕ)
    (A Z R : Omega → ℝ) (V K second : ℝ)
    (hZ : Measurable Z)
    (hV : 0 < V)
    (hK : 0 < K)
    (heps : 0 < eps)
    (hdecomp :
      ∀ omega,
        endpointSeparationValue X lambda a b omega =
          A omega + Z omega + R omega)
    (hT : T ≤ U - eps)
    (hM : (1 + |lambda|) * M < T)
    (hreflect :
      mu.real (shiftedFreshLargeEvent A Z U) =
        mu.real (shiftedFreshReflectedLargeEvent A Z U))
    (hU_sq : U ^ 2 ≤ V / 2)
    (hZsecond_int : Integrable (fun omega => (Z omega) ^ 2) mu)
    (hZfourth_int : Integrable (fun omega => (Z omega) ^ 4) mu)
    (hZsecond : V ≤ ∫ omega, (Z omega) ^ 2 ∂mu)
    (hZfourth : (∫ omega, (Z omega) ^ 4 ∂mu) ≤ K * V ^ 2)
    (hRsecond_int : Integrable (fun omega => (R omega) ^ 2) mu)
    (hRsecond : (∫ omega, (R omega) ^ 2 ∂mu) ≤ second) :
    1 / (8 * K) - second / eps ^ 2 ≤
      mu.real (endpointAbsPairSuccessEvent X M a b) := by
  have hfresh :
      1 / (4 * K) ≤ mu.real (freshLargeEvent Z U) :=
    measureReal_freshLargeEvent_lower_of_second_fourth Z U V K hZ hV hK
      hU_sq hZsecond_int hZfourth_int hZsecond hZfourth
  have hbad :
      mu.real (remainderSmallEvent R eps)ᶜ ≤ second / eps ^ 2 :=
    measureReal_remainderSmall_compl_le_second R eps second heps
      hRsecond_int hRsecond
  have hlower :
      (1 / (4 * K)) / 2 - second / eps ^ 2 ≤
        mu.real (endpointAbsPairSuccessEvent X M a b) :=
    measureReal_endpointAbsPairSuccess_lower_of_freshLarge X lambda M T U eps a b
      A Z R (1 / (4 * K)) (second / eps ^ 2)
      hdecomp hT hM hreflect hfresh hbad
  have hconst : (1 / (4 * K)) / 2 = 1 / (8 * K) := by
    field_simp [hK.ne']
    ring
  rwa [hconst] at hlower




theorem measureReal_endpointAbsPairSuccess_lower_of_second_fourth_of_measurePreserving
    (X : ℕ → Omega → ℝ) (lambda M T U eps : ℝ) (a b : ℕ)
    (A Z R : Omega → ℝ) (V K second : ℝ) (tau : Omega → Omega)
    (hZmeas : Measurable Z)
    (hV : 0 < V)
    (hK : 0 < K)
    (heps : 0 < eps)
    (hdecomp :
      ∀ omega,
        endpointSeparationValue X lambda a b omega =
          A omega + Z omega + R omega)
    (hT : T ≤ U - eps)
    (hM : (1 + |lambda|) * M < T)
    (htau : MeasurePreserving tau mu mu)
    (hA : ∀ omega, A (tau omega) = A omega)
    (hZflip : ∀ omega, Z (tau omega) = -Z omega)
    (hU_sq : U ^ 2 ≤ V / 2)
    (hZsecond_int : Integrable (fun omega => (Z omega) ^ 2) mu)
    (hZfourth_int : Integrable (fun omega => (Z omega) ^ 4) mu)
    (hZsecond : V ≤ ∫ omega, (Z omega) ^ 2 ∂mu)
    (hZfourth : (∫ omega, (Z omega) ^ 4 ∂mu) ≤ K * V ^ 2)
    (hRsecond_int : Integrable (fun omega => (R omega) ^ 2) mu)
    (hRsecond : (∫ omega, (R omega) ^ 2 ∂mu) ≤ second) :
    1 / (8 * K) - second / eps ^ 2 ≤
      mu.real (endpointAbsPairSuccessEvent X M a b) := by
  exact
    measureReal_endpointAbsPairSuccess_lower_of_second_fourth
      X lambda M T U eps a b A Z R V K second hZmeas hV hK heps hdecomp hT hM
      (measureReal_shiftedFreshLarge_eq_reflected_of_measurePreserving
        A Z U tau htau hA hZflip)
      hU_sq hZsecond_int hZfourth_int hZsecond hZfourth hRsecond_int hRsecond




theorem measureReal_endpointAbsPairSuccess_lower_of_second_fourth_zero_remainder
    (X : ℕ → Omega → ℝ) (lambda M T U : ℝ) (a b : ℕ)
    (A Z : Omega → ℝ) (V K : ℝ)
    (hZ : Measurable Z)
    (hV : 0 < V)
    (hK : 0 < K)
    (hdecomp :
      ∀ omega,
        endpointSeparationValue X lambda a b omega =
          A omega + Z omega)
    (hT : T ≤ U)
    (hM : (1 + |lambda|) * M < T)
    (hreflect :
      mu.real (shiftedFreshLargeEvent A Z U) =
        mu.real (shiftedFreshReflectedLargeEvent A Z U))
    (hU_sq : U ^ 2 ≤ V / 2)
    (hZsecond_int : Integrable (fun omega => (Z omega) ^ 2) mu)
    (hZfourth_int : Integrable (fun omega => (Z omega) ^ 4) mu)
    (hZsecond : V ≤ ∫ omega, (Z omega) ^ 2 ∂mu)
    (hZfourth : (∫ omega, (Z omega) ^ 4 ∂mu) ≤ K * V ^ 2) :
    1 / (8 * K) ≤ mu.real (endpointAbsPairSuccessEvent X M a b) := by
  let R : Omega → ℝ := fun _ => 0
  have hdecomp' :
      ∀ omega,
        endpointSeparationValue X lambda a b omega =
          A omega + Z omega + R omega := by
    intro omega
    simp [R, hdecomp omega]
  have hT' : T ≤ U - 0 := by simpa using hT
  have hbad : mu.real (remainderSmallEvent R 0)ᶜ ≤ (0 : ℝ) := by
    have hcompl : (remainderSmallEvent R 0)ᶜ = (∅ : Set Omega) := by
      ext omega
      simp [remainderSmallEvent, R]
    rw [hcompl, measureReal_def, measure_empty]
    norm_num
  have hfresh :
      1 / (4 * K) ≤ mu.real (freshLargeEvent Z U) :=
    measureReal_freshLargeEvent_lower_of_second_fourth Z U V K hZ hV hK
      hU_sq hZsecond_int hZfourth_int hZsecond hZfourth
  have hlower :
      (1 / (4 * K)) / 2 - 0 ≤
        mu.real (endpointAbsPairSuccessEvent X M a b) :=
    measureReal_endpointAbsPairSuccess_lower_of_freshLarge X lambda M T U 0 a b
      A Z R (1 / (4 * K)) 0 hdecomp' hT' hM hreflect hfresh hbad
  have hconst : (1 / (4 * K)) / 2 = 1 / (8 * K) := by
    field_simp [hK.ne']
    ring
  rwa [hconst, sub_zero] at hlower



theorem
    measureReal_endpointAbsPairSuccess_lower_of_second_fourth_zero_remainder_of_measurePreserving
    (X : ℕ → Omega → ℝ) (lambda M T U : ℝ) (a b : ℕ)
    (A Z : Omega → ℝ) (V K : ℝ) (tau : Omega → Omega)
    (hZmeas : Measurable Z)
    (hV : 0 < V)
    (hK : 0 < K)
    (hdecomp :
      ∀ omega,
        endpointSeparationValue X lambda a b omega =
          A omega + Z omega)
    (hT : T ≤ U)
    (hM : (1 + |lambda|) * M < T)
    (htau : MeasurePreserving tau mu mu)
    (hA : ∀ omega, A (tau omega) = A omega)
    (hZflip : ∀ omega, Z (tau omega) = -Z omega)
    (hU_sq : U ^ 2 ≤ V / 2)
    (hZsecond_int : Integrable (fun omega => (Z omega) ^ 2) mu)
    (hZfourth_int : Integrable (fun omega => (Z omega) ^ 4) mu)
    (hZsecond : V ≤ ∫ omega, (Z omega) ^ 2 ∂mu)
    (hZfourth : (∫ omega, (Z omega) ^ 4 ∂mu) ≤ K * V ^ 2) :
    1 / (8 * K) ≤ mu.real (endpointAbsPairSuccessEvent X M a b) := by
  exact
    measureReal_endpointAbsPairSuccess_lower_of_second_fourth_zero_remainder
      X lambda M T U a b A Z V K hZmeas hV hK hdecomp hT hM
      (measureReal_shiftedFreshLarge_eq_reflected_of_measurePreserving
        A Z U tau htau hA hZflip)
      hU_sq hZsecond_int hZfourth_int hZsecond hZfourth






theorem measureReal_endpointAbsPairSuccess_lower_of_epsLinearForm_of_measurePreserving
    (X : ℕ → Omega → ℝ) (lambda M T U eps : ℝ) (a b : ℕ)
    (A R : Omega → ℝ) (s : Finset ℕ) (coeff : ℕ → ℝ)
    (second : ℝ) (tau : Omega → Omega)
    (hV : 0 < ∑ p ∈ s, coeff p ^ 2)
    (heps : 0 < eps)
    (hdecomp :
      ∀ omega,
        endpointSeparationValue X lambda a b omega =
          A omega + epsLinearForm s coeff omega + R omega)
    (hT : T ≤ U - eps)
    (hM : (1 + |lambda|) * M < T)
    (htau : MeasurePreserving tau mu mu)
    (hA : ∀ omega, A (tau omega) = A omega)
    (hZflip : ∀ omega,
      epsLinearForm s coeff (tau omega) = -epsLinearForm s coeff omega)
    (hU_sq : U ^ 2 ≤ (∑ p ∈ s, coeff p ^ 2) / 2)
    (hRsecond_int : Integrable (fun omega => (R omega) ^ 2) mu)
    (hRsecond : (∫ omega, (R omega) ^ 2 ∂mu) ≤ second) :
    (1 : ℝ) / 24 - second / eps ^ 2 ≤
      mu.real (endpointAbsPairSuccessEvent X M a b) := by
  have h :=
    measureReal_endpointAbsPairSuccess_lower_of_second_fourth_of_measurePreserving
      X lambda M T U eps a b A (epsLinearForm s coeff) R
      (∑ p ∈ s, coeff p ^ 2) 3 second tau
      (measurable_epsLinearForm s coeff)
      hV
      (by norm_num : (0 : ℝ) < 3)
      heps
      hdecomp
      hT
      hM
      htau
      hA
      hZflip
      hU_sq
      (integrable_epsLinearForm_sq s coeff)
      (integrable_epsLinearForm_fourth s coeff)
      (by rw [integral_epsLinearForm_sq_eq_sum_sq])
      (integral_epsLinearForm_fourth_le_three_sum_sq_sq s coeff)
      hRsecond_int
      hRsecond
  norm_num at h ⊢
  exact h




theorem measureReal_endpointAbsPairSuccess_lower_of_epsLinearForm_of_freshSignFlip
    (X : ℕ → Omega → ℝ) (lambda M T U eps : ℝ) (a b : ℕ)
    (A R : Omega → ℝ) (s : Finset ℕ) (coeff : ℕ → ℝ) (second : ℝ)
    (hV : 0 < ∑ p ∈ s, coeff p ^ 2)
    (heps : 0 < eps)
    (hdecomp :
      ∀ omega,
        endpointSeparationValue X lambda a b omega =
          A omega + epsLinearForm s coeff omega + R omega)
    (hT : T ≤ U - eps)
    (hM : (1 + |lambda|) * M < T)
    (hA : ∀ omega, A (freshSignFlip s omega) = A omega)
    (hU_sq : U ^ 2 ≤ (∑ p ∈ s, coeff p ^ 2) / 2)
    (hRsecond_int : Integrable (fun omega => (R omega) ^ 2) mu)
    (hRsecond : (∫ omega, (R omega) ^ 2 ∂mu) ≤ second) :
    (1 : ℝ) / 24 - second / eps ^ 2 ≤
      mu.real (endpointAbsPairSuccessEvent X M a b) :=
  measureReal_endpointAbsPairSuccess_lower_of_epsLinearForm_of_measurePreserving
    X lambda M T U eps a b A R s coeff second (freshSignFlip s)
    hV heps hdecomp hT hM
    (measurePreserving_freshSignFlip s)
    hA
    (epsLinearForm_freshSignFlip s coeff)
    hU_sq hRsecond_int hRsecond




theorem
    measureReal_endpointAbsPairSuccess_lower_of_epsLinearForm_zero_remainder_of_measurePreserving
    (X : ℕ → Omega → ℝ) (lambda M T U : ℝ) (a b : ℕ)
    (A : Omega → ℝ) (s : Finset ℕ) (coeff : ℕ → ℝ) (tau : Omega → Omega)
    (hV : 0 < ∑ p ∈ s, coeff p ^ 2)
    (hdecomp :
      ∀ omega,
        endpointSeparationValue X lambda a b omega =
          A omega + epsLinearForm s coeff omega)
    (hT : T ≤ U)
    (hM : (1 + |lambda|) * M < T)
    (htau : MeasurePreserving tau mu mu)
    (hA : ∀ omega, A (tau omega) = A omega)
    (hZflip : ∀ omega,
      epsLinearForm s coeff (tau omega) = -epsLinearForm s coeff omega)
    (hU_sq : U ^ 2 ≤ (∑ p ∈ s, coeff p ^ 2) / 2) :
    (1 : ℝ) / 24 ≤ mu.real (endpointAbsPairSuccessEvent X M a b) := by
  have h :=
    measureReal_endpointAbsPairSuccess_lower_of_second_fourth_zero_remainder_of_measurePreserving
      X lambda M T U a b A (epsLinearForm s coeff)
      (∑ p ∈ s, coeff p ^ 2) 3 tau
      (measurable_epsLinearForm s coeff)
      hV
      (by norm_num : (0 : ℝ) < 3)
      hdecomp
      hT
      hM
      htau
      hA
      hZflip
      hU_sq
      (integrable_epsLinearForm_sq s coeff)
      (integrable_epsLinearForm_fourth s coeff)
      (by rw [integral_epsLinearForm_sq_eq_sum_sq])
      (integral_epsLinearForm_fourth_le_three_sum_sq_sq s coeff)
  norm_num at h ⊢
  exact h




theorem
    measureReal_endpointAbsPairSuccess_lower_of_epsLinearForm_zero_remainder_of_freshSignFlip
    (X : ℕ → Omega → ℝ) (lambda M T U : ℝ) (a b : ℕ)
    (A : Omega → ℝ) (s : Finset ℕ) (coeff : ℕ → ℝ)
    (hV : 0 < ∑ p ∈ s, coeff p ^ 2)
    (hdecomp :
      ∀ omega,
        endpointSeparationValue X lambda a b omega =
          A omega + epsLinearForm s coeff omega)
    (hT : T ≤ U)
    (hM : (1 + |lambda|) * M < T)
    (hA : ∀ omega, A (freshSignFlip s omega) = A omega)
    (hU_sq : U ^ 2 ≤ (∑ p ∈ s, coeff p ^ 2) / 2) :
    (1 : ℝ) / 24 ≤ mu.real (endpointAbsPairSuccessEvent X M a b) :=
  measureReal_endpointAbsPairSuccess_lower_of_epsLinearForm_zero_remainder_of_measurePreserving
    X lambda M T U a b A s coeff (freshSignFlip s)
    hV hdecomp hT hM
    (measurePreserving_freshSignFlip s)
    hA
    (epsLinearForm_freshSignFlip s coeff)
    hU_sq















structure EndpointSeparationFiniteFreshWalkCertificate where
  X : ℕ → Omega → ℝ
  lambda : ℝ
  M : ℝ
  T : ℝ
  U : ℝ
  eps : ℝ
  a : ℕ
  b : ℕ
  A : Omega → ℝ
  R : Omega → ℝ
  freshSet : Finset ℕ
  coeff : ℕ → ℝ
  second : ℝ
  variance_pos : 0 < ∑ p ∈ freshSet, coeff p ^ 2
  eps_pos : 0 < eps
  decomp :
    ∀ omega,
      endpointSeparationValue X lambda a b omega =
        A omega + epsLinearForm freshSet coeff omega + R omega
  separation_threshold : T ≤ U - eps
  endpoint_screen : (1 + |lambda|) * M < T
  background_invariant :
    ∀ omega, A (freshSignFlip freshSet omega) = A omega
  fresh_threshold_sq : U ^ 2 ≤ (∑ p ∈ freshSet, coeff p ^ 2) / 2
  remainder_sq_integrable : Integrable (fun omega => (R omega) ^ 2) mu
  remainder_second_le :
    (∫ omega, (R omega) ^ 2 ∂mu) ≤ second






structure EndpointSeparationFiniteFreshWalkZeroRemainderCertificate where
  X : ℕ → Omega → ℝ
  lambda : ℝ
  M : ℝ
  T : ℝ
  U : ℝ
  a : ℕ
  b : ℕ
  A : Omega → ℝ
  freshSet : Finset ℕ
  coeff : ℕ → ℝ
  variance_pos : 0 < ∑ p ∈ freshSet, coeff p ^ 2
  decomp :
    ∀ omega,
      endpointSeparationValue X lambda a b omega =
        A omega + epsLinearForm freshSet coeff omega
  separation_threshold : T ≤ U
  endpoint_screen : (1 + |lambda|) * M < T
  background_invariant :
    ∀ omega, A (freshSignFlip freshSet omega) = A omega
  fresh_threshold_sq : U ^ 2 ≤ (∑ p ∈ freshSet, coeff p ^ 2) / 2

namespace EndpointSeparationFiniteFreshWalkZeroRemainderCertificate



theorem measureReal_endpointAbsPairSuccess_lower
    (h : EndpointSeparationFiniteFreshWalkZeroRemainderCertificate) :
    (1 : ℝ) / 24 ≤
      mu.real (endpointAbsPairSuccessEvent h.X h.M h.a h.b) :=
  measureReal_endpointAbsPairSuccess_lower_of_epsLinearForm_zero_remainder_of_freshSignFlip
    h.X h.lambda h.M h.T h.U h.a h.b h.A h.freshSet h.coeff h.variance_pos
    h.decomp h.separation_threshold h.endpoint_screen h.background_invariant
    h.fresh_threshold_sq

end EndpointSeparationFiniteFreshWalkZeroRemainderCertificate



theorem endpointAbsPairSuccess_subset_absBlockSuccess
    (lo hi : ℕ → ℕ) (M : ℕ → ℝ) (a b j : ℕ)
    (ha : a ∈ Finset.Icc (lo j) (hi j))
    (hb : b ∈ Finset.Icc (lo j) (hi j)) :
    endpointAbsPairSuccessEvent (fun N omega => normSum omega N) (M j) a b ⊆
      {omega | absBlockSuccess lo hi M omega j} := by
  intro omega homega
  change M j ≤ |normSum omega a| ∨ M j ≤ |normSum omega b| at homega
  rcases homega with hleft | hright
  · exact ⟨a, ha, hleft⟩
  · exact ⟨b, hb, hright⟩


def endpointPositivePairSuccessEvent (M : ℝ) (a b : ℕ) : Set Omega :=
  {omega | M ≤ normSum omega a ∨ M ≤ normSum omega b}


theorem measurableSet_endpointPositivePairSuccessEvent
    (M : ℝ) (a b : ℕ) :
    MeasurableSet (endpointPositivePairSuccessEvent M a b) := by
  have ha : MeasurableSet {omega : Omega | M ≤ normSum omega a} :=
    measurableSet_le measurable_const (measurable_normSum a)
  have hb : MeasurableSet {omega : Omega | M ≤ normSum omega b} :=
    measurableSet_le measurable_const (measurable_normSum b)
  exact ha.union hb




theorem endpointPositivePairSuccess_subset_blockSuccess
    (lo hi : ℕ → ℕ) (M : ℕ → ℝ) (a b j : ℕ)
    (ha : a ∈ Finset.Icc (lo j) (hi j))
    (hb : b ∈ Finset.Icc (lo j) (hi j)) :
    endpointPositivePairSuccessEvent (M j) a b ⊆
      {omega | blockSuccess lo hi M omega j} := by
  intro omega homega
  change M j ≤ normSum omega a ∨ M j ≤ normSum omega b at homega
  rcases homega with hleft | hright
  · exact ⟨a, ha, hleft⟩
  · exact ⟨b, hb, hright⟩



def endpointPositiveScreenFailureEvent
    (indexSet : ℕ → Finset ℕ) (a b : ℕ → ℕ → ℕ) (M : ℕ → ℝ)
    (j : ℕ) : Set Omega :=
  {omega |
    ∀ r, r ∈ indexSet j →
      omega ∉ endpointPositivePairSuccessEvent (M j) (a j r) (b j r)}



theorem endpointPositiveScreenFailureEvent_compl_eq_exists_pairSuccess
    (indexSet : ℕ → Finset ℕ) (a b : ℕ → ℕ → ℕ) (M : ℕ → ℝ)
    (j : ℕ) :
    (endpointPositiveScreenFailureEvent indexSet a b M j)ᶜ =
      {omega |
        ∃ r, r ∈ indexSet j ∧
          omega ∈ endpointPositivePairSuccessEvent (M j) (a j r) (b j r)} := by
  ext omega
  simp [endpointPositiveScreenFailureEvent]



theorem measurableSet_endpointPositiveScreenFailureEvent
    (indexSet : ℕ → Finset ℕ) (a b : ℕ → ℕ → ℕ) (M : ℕ → ℝ)
    (j : ℕ) :
    MeasurableSet (endpointPositiveScreenFailureEvent indexSet a b M j) := by
  rw [show endpointPositiveScreenFailureEvent indexSet a b M j =
      ⋂ r, if r ∈ indexSet j then
        (endpointPositivePairSuccessEvent (M j) (a j r) (b j r))ᶜ
      else Set.univ by
        ext omega
        simp [endpointPositiveScreenFailureEvent]]
  exact MeasurableSet.iInter fun r => by
    by_cases hr : r ∈ indexSet j
    · simp [hr, (measurableSet_endpointPositivePairSuccessEvent
        (M j) (a j r) (b j r)).compl]
    · simp [hr]




theorem measure_endpointPositiveScreenFailureEvent_le_of_exists_pairSuccess_measureReal
    (indexSet : ℕ → Finset ℕ) (a b : ℕ → ℕ → ℕ) (M : ℕ → ℝ)
    (j : ℕ) (delta : ℝ)
    (hpierce :
      1 - delta ≤
        mu.real
          {omega |
            ∃ r, r ∈ indexSet j ∧
              omega ∈ endpointPositivePairSuccessEvent (M j) (a j r) (b j r)}) :
    mu (endpointPositiveScreenFailureEvent indexSet a b M j) ≤
      ENNReal.ofReal delta := by
  let F := endpointPositiveScreenFailureEvent indexSet a b M j
  have hcompl_lower : 1 - delta ≤ mu.real Fᶜ := by
    simpa [F, endpointPositiveScreenFailureEvent_compl_eq_exists_pairSuccess]
      using hpierce
  have hle : mu (Fᶜ)ᶜ ≤ ENNReal.ofReal delta :=
    measure_compl_le_of_measureReal_ge_one_sub Fᶜ delta
      (measurableSet_endpointPositiveScreenFailureEvent indexSet a b M j).compl
      hcompl_lower
  simpa [F] using hle


noncomputable def endpointPositivePairSuccessCountReal
    (indexSet : ℕ → Finset ℕ) (a b : ℕ → ℕ → ℕ) (M : ℕ → ℝ)
    (j : ℕ) (omega : Omega) : ℝ := by
  classical
  exact
    (((indexSet j).filter fun r =>
      omega ∈ endpointPositivePairSuccessEvent (M j) (a j r) (b j r)).card : ℝ)



theorem endpointPositivePairSuccessCountReal_eq_sum_indicator
    (indexSet : ℕ → Finset ℕ) (a b : ℕ → ℕ → ℕ) (M : ℕ → ℝ)
    (j : ℕ) (omega : Omega) :
    endpointPositivePairSuccessCountReal indexSet a b M j omega =
      ∑ r ∈ indexSet j,
        (endpointPositivePairSuccessEvent (M j) (a j r) (b j r)).indicator
          (fun _ : Omega => (1 : ℝ)) omega := by
  classical
  unfold endpointPositivePairSuccessCountReal
  rw [Finset.card_filter]
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  by_cases hpair : omega ∈ endpointPositivePairSuccessEvent (M j) (a j r) (b j r)
  · simp [hpair]
  · simp [hpair]


def endpointPositivePairScreenJointSuccessEvent
    (M : ℕ → ℝ) (a b : ℕ → ℕ → ℕ) (j r s : ℕ) : Set Omega :=
  endpointPositivePairSuccessEvent (M j) (a j r) (b j r) ∩
    endpointPositivePairSuccessEvent (M j) (a j s) (b j s)


theorem measurableSet_endpointPositivePairScreenJointSuccessEvent
    (M : ℕ → ℝ) (a b : ℕ → ℕ → ℕ) (j r s : ℕ) :
    MeasurableSet (endpointPositivePairScreenJointSuccessEvent M a b j r s) := by
  exact
    (measurableSet_endpointPositivePairSuccessEvent (M j) (a j r) (b j r)).inter
      (measurableSet_endpointPositivePairSuccessEvent (M j) (a j s) (b j s))



theorem endpointPositivePairSuccessCountReal_sq_eq_sum_joint_indicator
    (indexSet : ℕ → Finset ℕ) (a b : ℕ → ℕ → ℕ) (M : ℕ → ℝ)
    (j : ℕ) (omega : Omega) :
    (endpointPositivePairSuccessCountReal indexSet a b M j omega) ^ 2 =
      ∑ r ∈ indexSet j, ∑ s ∈ indexSet j,
        (endpointPositivePairScreenJointSuccessEvent M a b j r s).indicator
          (fun _ : Omega => (1 : ℝ)) omega := by
  classical
  rw [endpointPositivePairSuccessCountReal_eq_sum_indicator]
  rw [pow_two, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  refine Finset.sum_congr rfl fun s hs => ?_
  by_cases hrω :
      omega ∈ endpointPositivePairSuccessEvent (M j) (a j r) (b j r)
  · by_cases hsω :
        omega ∈ endpointPositivePairSuccessEvent (M j) (a j s) (b j s)
    · simp [endpointPositivePairScreenJointSuccessEvent, hrω, hsω]
    · simp [endpointPositivePairScreenJointSuccessEvent, hrω, hsω]
  · simp [endpointPositivePairScreenJointSuccessEvent, hrω]


theorem integrable_endpointPositivePairSuccessCountReal
    (indexSet : ℕ → Finset ℕ) (a b : ℕ → ℕ → ℕ) (M : ℕ → ℝ)
    (j : ℕ) :
    Integrable (endpointPositivePairSuccessCountReal indexSet a b M j) mu := by
  classical
  rw [show endpointPositivePairSuccessCountReal indexSet a b M j =
      fun omega =>
        ∑ r ∈ indexSet j,
          (endpointPositivePairSuccessEvent (M j) (a j r) (b j r)).indicator
            (fun _ : Omega => (1 : ℝ)) omega by
        funext omega
        exact endpointPositivePairSuccessCountReal_eq_sum_indicator
          indexSet a b M j omega]
  refine integrable_finsetSum (indexSet j) ?_
  intro r _hr
  exact
    (integrable_const (1 : ℝ)).indicator
      (measurableSet_endpointPositivePairSuccessEvent (M j) (a j r) (b j r))


theorem integrable_endpointPositivePairSuccessCountReal_sq
    (indexSet : ℕ → Finset ℕ) (a b : ℕ → ℕ → ℕ) (M : ℕ → ℝ)
    (j : ℕ) :
    Integrable
      (fun omega => (endpointPositivePairSuccessCountReal indexSet a b M j omega) ^ 2)
      mu := by
  classical
  rw [show
      (fun omega =>
        (endpointPositivePairSuccessCountReal indexSet a b M j omega) ^ 2) =
        fun omega =>
          ∑ r ∈ indexSet j, ∑ s ∈ indexSet j,
            (endpointPositivePairScreenJointSuccessEvent M a b j r s).indicator
              (fun _ : Omega => (1 : ℝ)) omega by
        funext omega
        exact endpointPositivePairSuccessCountReal_sq_eq_sum_joint_indicator
          indexSet a b M j omega]
  refine integrable_finsetSum (indexSet j) ?_
  intro r _hr
  refine integrable_finsetSum (indexSet j) ?_
  intro s _hs
  exact
    (integrable_const (1 : ℝ)).indicator
      (measurableSet_endpointPositivePairScreenJointSuccessEvent M a b j r s)


theorem integral_endpointPositivePairSuccessCountReal
    (indexSet : ℕ → Finset ℕ) (a b : ℕ → ℕ → ℕ) (M : ℕ → ℝ)
    (j : ℕ) :
    (∫ omega, endpointPositivePairSuccessCountReal indexSet a b M j omega ∂mu)
      =
    ∑ r ∈ indexSet j,
      mu.real (endpointPositivePairSuccessEvent (M j) (a j r) (b j r)) := by
  classical
  rw [show
      (fun omega => endpointPositivePairSuccessCountReal indexSet a b M j omega) =
        fun omega =>
          ∑ r ∈ indexSet j,
            (endpointPositivePairSuccessEvent (M j) (a j r) (b j r)).indicator
              (fun _ : Omega => (1 : ℝ)) omega by
        funext omega
        exact endpointPositivePairSuccessCountReal_eq_sum_indicator
          indexSet a b M j omega]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun r _hr => ?_
    exact
      MeasureTheory.integral_indicator_one
        (measurableSet_endpointPositivePairSuccessEvent (M j) (a j r) (b j r))
  · intro r _hr
    exact
      (integrable_const (1 : ℝ)).indicator
        (measurableSet_endpointPositivePairSuccessEvent (M j) (a j r) (b j r))


theorem integral_endpointPositivePairSuccessCountReal_sq
    (indexSet : ℕ → Finset ℕ) (a b : ℕ → ℕ → ℕ) (M : ℕ → ℝ)
    (j : ℕ) :
    (∫ omega, (endpointPositivePairSuccessCountReal indexSet a b M j omega) ^ 2 ∂mu)
      =
    ∑ r ∈ indexSet j, ∑ s ∈ indexSet j,
      mu.real (endpointPositivePairScreenJointSuccessEvent M a b j r s) := by
  classical
  rw [show
      (fun omega =>
        (endpointPositivePairSuccessCountReal indexSet a b M j omega) ^ 2) =
        fun omega =>
          ∑ r ∈ indexSet j, ∑ s ∈ indexSet j,
            (endpointPositivePairScreenJointSuccessEvent M a b j r s).indicator
              (fun _ : Omega => (1 : ℝ)) omega by
        funext omega
        exact endpointPositivePairSuccessCountReal_sq_eq_sum_joint_indicator
          indexSet a b M j omega]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun r _hr => ?_
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun s _hs => ?_
      exact
        MeasureTheory.integral_indicator_one
          (measurableSet_endpointPositivePairScreenJointSuccessEvent M a b j r s)
    · intro s _hs
      exact
        (integrable_const (1 : ℝ)).indicator
          (measurableSet_endpointPositivePairScreenJointSuccessEvent M a b j r s)
  · intro r _hr
    refine integrable_finsetSum (indexSet j) ?_
    intro s _hs
    exact
      (integrable_const (1 : ℝ)).indicator
        (measurableSet_endpointPositivePairScreenJointSuccessEvent M a b j r s)



theorem endpointPositiveScreenFailureEvent_subset_count_lt_half
    (indexSet : ℕ → Finset ℕ) (a b : ℕ → ℕ → ℕ) (M : ℕ → ℝ)
    (j : ℕ) (m : ℝ) (hm : 0 < m) :
    endpointPositiveScreenFailureEvent indexSet a b M j ⊆
      {omega |
        endpointPositivePairSuccessCountReal indexSet a b M j omega < m / 2} := by
  classical
  intro omega hfail
  have hfilter :
      ((indexSet j).filter fun r =>
        omega ∈ endpointPositivePairSuccessEvent (M j) (a j r) (b j r)) = ∅ := by
    ext r
    constructor
    · intro hr
      rw [Finset.mem_filter] at hr
      exact (hfail r hr.1 hr.2).elim
    · intro hr
      simp at hr
  have hcount :
      endpointPositivePairSuccessCountReal indexSet a b M j omega = 0 := by
    unfold endpointPositivePairSuccessCountReal
    rw [hfilter]
    simp
  change endpointPositivePairSuccessCountReal indexSet a b M j omega < m / 2
  rw [hcount]
  linarith



theorem measure_endpointPositiveScreenFailureEvent_le_count_second
    (indexSet : ℕ → Finset ℕ) (a b : ℕ → ℕ → ℕ) (M : ℕ → ℝ)
    (j : ℕ) (countMean countSecond : ℝ)
    (hmean_pos : 0 < countMean)
    (hsecond_int :
      Integrable
        (fun omega =>
          (endpointPositivePairSuccessCountReal indexSet a b M j omega -
            ∫ omega',
              endpointPositivePairSuccessCountReal indexSet a b M j omega' ∂mu) ^ 2)
        mu)
    (hmean :
      countMean ≤
        ∫ omega, endpointPositivePairSuccessCountReal indexSet a b M j omega ∂mu)
    (hsecond :
      (∫ omega,
          (endpointPositivePairSuccessCountReal indexSet a b M j omega -
            ∫ omega',
              endpointPositivePairSuccessCountReal indexSet a b M j omega' ∂mu) ^ 2 ∂mu)
        ≤ countSecond) :
    mu (endpointPositiveScreenFailureEvent indexSet a b M j) ≤
      ENNReal.ofReal (4 * countSecond / countMean ^ 2) := by
  calc
    mu (endpointPositiveScreenFailureEvent indexSet a b M j)
        ≤ mu
            {omega |
              endpointPositivePairSuccessCountReal indexSet a b M j omega <
                countMean / 2} :=
          measure_mono
            (endpointPositiveScreenFailureEvent_subset_count_lt_half
              indexSet a b M j countMean hmean_pos)
    _ ≤ ENNReal.ofReal (4 * countSecond / countMean ^ 2) :=
          measure_lt_half_mean_le_centered_second
            (endpointPositivePairSuccessCountReal indexSet a b M j)
            countMean countSecond hmean_pos hsecond_int hmean hsecond



theorem blockFailure_subset_endpointPositiveScreenFailureEvent
    (lo hi : ℕ → ℕ) (M : ℕ → ℝ)
    (indexSet : ℕ → Finset ℕ) (a b : ℕ → ℕ → ℕ) (j : ℕ)
    (hendpoints :
      ∀ r, r ∈ indexSet j →
        a j r ∈ Finset.Icc (lo j) (hi j) ∧
          b j r ∈ Finset.Icc (lo j) (hi j)) :
    blockFailure lo hi M j ⊆
      endpointPositiveScreenFailureEvent indexSet a b M j := by
  intro omega hfail r hr hpair
  rcases hendpoints r hr with ⟨ha, hb⟩
  have hblock :
      omega ∈ {omega | blockSuccess lo hi M omega j} :=
    endpointPositivePairSuccess_subset_blockSuccess lo hi M (a j r) (b j r) j
      ha hb hpair
  exact hfail hblock



theorem measure_blockFailure_le_endpointPositiveScreenFailureEvent
    (lo hi : ℕ → ℕ) (M : ℕ → ℝ)
    (indexSet : ℕ → Finset ℕ) (a b : ℕ → ℕ → ℕ) (j : ℕ)
    (hendpoints :
      ∀ r, r ∈ indexSet j →
        a j r ∈ Finset.Icc (lo j) (hi j) ∧
          b j r ∈ Finset.Icc (lo j) (hi j)) :
    mu (blockFailure lo hi M j) ≤
      mu (endpointPositiveScreenFailureEvent indexSet a b M j) :=
  measure_mono
    (blockFailure_subset_endpointPositiveScreenFailureEvent
      lo hi M indexSet a b j hendpoints)




structure EndpointSeparationDirectPositiveScreenCertificate where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  M : ℕ → ℝ
  indexSet : ℕ → Finset ℕ
  a : ℕ → ℕ → ℕ
  b : ℕ → ℕ → ℕ
  fail : ℕ → ℝ≥0∞
  lo_tendsto_atTop : Tendsto lo atTop atTop
  M_tendsto_atTop : Tendsto M atTop atTop
  fail_summable : (∑' j, fail j) ≠ ⊤
  endpoints_in_block :
    ∀ j r, r ∈ indexSet j →
      a j r ∈ Finset.Icc (lo j) (hi j) ∧
        b j r ∈ Finset.Icc (lo j) (hi j)
  prob_screen_failure :
    ∀ j, mu (endpointPositiveScreenFailureEvent indexSet a b M j) ≤ fail j


noncomputable def positiveBlockOmega_of_endpointSeparationDirectPositiveScreenCertificate
    (h : EndpointSeparationDirectPositiveScreenCertificate) :
    PositiveBlockOmega where
  X := h.lo
  Y := h.hi
  M := h.M
  fail := h.fail
  X_tendsto := h.lo_tendsto_atTop
  M_tendsto := h.M_tendsto_atTop
  fail_summable := h.fail_summable
  prob_fail := by
    intro j
    calc
      mu (blockFailure h.lo h.hi h.M j)
          ≤ mu (endpointPositiveScreenFailureEvent h.indexSet h.a h.b h.M j) := by
            exact
              measure_blockFailure_le_endpointPositiveScreenFailureEvent
                h.lo h.hi h.M h.indexSet h.a h.b j
                (fun r hr => h.endpoints_in_block j r hr)
      _ ≤ h.fail j := h.prob_screen_failure j





structure EndpointSeparationDirectPositiveScreenCountCertificate where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  M : ℕ → ℝ
  indexSet : ℕ → Finset ℕ
  a : ℕ → ℕ → ℕ
  b : ℕ → ℕ → ℕ
  countMean : ℕ → ℝ
  countSecond : ℕ → ℝ
  lo_tendsto_atTop : Tendsto lo atTop atTop
  M_tendsto_atTop : Tendsto M atTop atTop
  countMean_pos : ∀ j, 0 < countMean j
  fail_summable :
    (∑' j, ENNReal.ofReal (4 * countSecond j / countMean j ^ 2)) ≠ ⊤
  endpoints_in_block :
    ∀ j r, r ∈ indexSet j →
      a j r ∈ Finset.Icc (lo j) (hi j) ∧
        b j r ∈ Finset.Icc (lo j) (hi j)
  count_centered_second_integrable :
    ∀ j,
      Integrable
        (fun omega =>
          (endpointPositivePairSuccessCountReal indexSet a b M j omega -
            ∫ omega',
              endpointPositivePairSuccessCountReal indexSet a b M j omega' ∂mu) ^ 2)
        mu
  count_mean_lower :
    ∀ j,
      countMean j ≤
        ∫ omega, endpointPositivePairSuccessCountReal indexSet a b M j omega ∂mu
  count_centered_second_upper :
    ∀ j,
      (∫ omega,
          (endpointPositivePairSuccessCountReal indexSet a b M j omega -
            ∫ omega',
              endpointPositivePairSuccessCountReal indexSet a b M j omega' ∂mu) ^ 2 ∂mu)
        ≤ countSecond j



noncomputable def endpointSeparationDirectPositiveScreenCertificate_of_count
    (h : EndpointSeparationDirectPositiveScreenCountCertificate) :
    EndpointSeparationDirectPositiveScreenCertificate where
  lo := h.lo
  hi := h.hi
  M := h.M
  indexSet := h.indexSet
  a := h.a
  b := h.b
  fail := fun j => ENNReal.ofReal (4 * h.countSecond j / h.countMean j ^ 2)
  lo_tendsto_atTop := h.lo_tendsto_atTop
  M_tendsto_atTop := h.M_tendsto_atTop
  fail_summable := h.fail_summable
  endpoints_in_block := h.endpoints_in_block
  prob_screen_failure := by
    intro j
    exact
      measure_endpointPositiveScreenFailureEvent_le_count_second
        h.indexSet h.a h.b h.M j (h.countMean j) (h.countSecond j)
        (h.countMean_pos j) (h.count_centered_second_integrable j)
        (h.count_mean_lower j) (h.count_centered_second_upper j)




structure EndpointSeparationDirectPositiveScreenCountRealBudgetCertificate where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  M : ℕ → ℝ
  indexSet : ℕ → Finset ℕ
  a : ℕ → ℕ → ℕ
  b : ℕ → ℕ → ℕ
  countMean : ℕ → ℝ
  countSecond : ℕ → ℝ
  failBound : ℕ → ℝ
  lo_tendsto_atTop : Tendsto lo atTop atTop
  M_tendsto_atTop : Tendsto M atTop atTop
  countMean_pos : ∀ j, 0 < countMean j
  failBound_summable : Summable failBound
  failBudget_le_failBound :
    ∀ j, 4 * countSecond j / countMean j ^ 2 ≤ failBound j
  endpoints_in_block :
    ∀ j r, r ∈ indexSet j →
      a j r ∈ Finset.Icc (lo j) (hi j) ∧
        b j r ∈ Finset.Icc (lo j) (hi j)
  count_centered_second_integrable :
    ∀ j,
      Integrable
        (fun omega =>
          (endpointPositivePairSuccessCountReal indexSet a b M j omega -
            ∫ omega',
              endpointPositivePairSuccessCountReal indexSet a b M j omega' ∂mu) ^ 2)
        mu
  count_mean_lower :
    ∀ j,
      countMean j ≤
        ∫ omega, endpointPositivePairSuccessCountReal indexSet a b M j omega ∂mu
  count_centered_second_upper :
    ∀ j,
      (∫ omega,
          (endpointPositivePairSuccessCountReal indexSet a b M j omega -
            ∫ omega',
              endpointPositivePairSuccessCountReal indexSet a b M j omega' ∂mu) ^ 2 ∂mu)
        ≤ countSecond j



noncomputable def endpointSeparationDirectPositiveScreenCountCertificate_of_realBudget
    (h : EndpointSeparationDirectPositiveScreenCountRealBudgetCertificate) :
    EndpointSeparationDirectPositiveScreenCountCertificate where
  lo := h.lo
  hi := h.hi
  M := h.M
  indexSet := h.indexSet
  a := h.a
  b := h.b
  countMean := h.countMean
  countSecond := h.countSecond
  lo_tendsto_atTop := h.lo_tendsto_atTop
  M_tendsto_atTop := h.M_tendsto_atTop
  countMean_pos := h.countMean_pos
  fail_summable := by
    have hle :
        (∑' j, ENNReal.ofReal (4 * h.countSecond j / h.countMean j ^ 2))
          ≤ ∑' j, ENNReal.ofReal (h.failBound j) := by
      exact ENNReal.tsum_le_tsum fun j =>
        ENNReal.ofReal_le_ofReal (h.failBudget_le_failBound j)
    exact ne_top_of_le_ne_top h.failBound_summable.tsum_ofReal_ne_top hle
  endpoints_in_block := h.endpoints_in_block
  count_centered_second_integrable := h.count_centered_second_integrable
  count_mean_lower := h.count_mean_lower
  count_centered_second_upper := h.count_centered_second_upper



noncomputable def endpointSeparationDirectPositiveScreenCertificate_of_countRealBudget
    (h : EndpointSeparationDirectPositiveScreenCountRealBudgetCertificate) :
    EndpointSeparationDirectPositiveScreenCertificate :=
  endpointSeparationDirectPositiveScreenCertificate_of_count
    (endpointSeparationDirectPositiveScreenCountCertificate_of_realBudget h)






structure EndpointSeparationDirectPositiveScreenTailProbabilityCertificate where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  M : ℕ → ℝ
  indexSet : ℕ → Finset ℕ
  a : ℕ → ℕ → ℕ
  b : ℕ → ℕ → ℕ
  tailLower : ℕ → ℕ → ℝ
  pairUpper : ℕ → ℕ → ℕ → ℝ
  countMean : ℕ → ℝ
  countRawSecond : ℕ → ℝ
  lo_tendsto_atTop : Tendsto lo atTop atTop
  M_tendsto_atTop : Tendsto M atTop atTop
  countMean_pos : ∀ j, 0 < countMean j
  fail_summable :
    (∑' j, ENNReal.ofReal (4 * (4 * countRawSecond j) / countMean j ^ 2)) ≠ ⊤
  endpoints_in_block :
    ∀ j r, r ∈ indexSet j →
      a j r ∈ Finset.Icc (lo j) (hi j) ∧
        b j r ∈ Finset.Icc (lo j) (hi j)
  countMean_le_tailLower_sum :
    ∀ j,
      countMean j ≤
        ∑ r ∈ indexSet j, tailLower j r
  pairUpper_sum_le_countRawSecond :
    ∀ j,
      (∑ r ∈ indexSet j, ∑ s ∈ indexSet j, pairUpper j r s)
        ≤ countRawSecond j
  tailLower_le_prob :
    ∀ j r, r ∈ indexSet j →
      tailLower j r ≤
        mu.real (endpointPositivePairSuccessEvent (M j) (a j r) (b j r))
  pair_prob_le_pairUpper :
    ∀ j r s, r ∈ indexSet j → s ∈ indexSet j →
      mu.real (endpointPositivePairScreenJointSuccessEvent M a b j r s)
        ≤ pairUpper j r s





structure EndpointSeparationDirectPositiveScreenUniformTailProbabilityCertificate where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  M : ℕ → ℝ
  indexSet : ℕ → Finset ℕ
  a : ℕ → ℕ → ℕ
  b : ℕ → ℕ → ℕ
  beta : ℕ → ℝ
  tailUpper : ℕ → ℝ
  pairUpper : ℕ → ℝ
  countMean : ℕ → ℝ
  countRawSecond : ℕ → ℝ
  lo_tendsto_atTop : Tendsto lo atTop atTop
  M_tendsto_atTop : Tendsto M atTop atTop
  countMean_pos : ∀ j, 0 < countMean j
  fail_summable :
    (∑' j, ENNReal.ofReal (4 * (4 * countRawSecond j) / countMean j ^ 2)) ≠ ⊤
  endpoints_in_block :
    ∀ j r, r ∈ indexSet j →
      a j r ∈ Finset.Icc (lo j) (hi j) ∧
        b j r ∈ Finset.Icc (lo j) (hi j)
  countMean_le_beta_sum :
    ∀ j,
      countMean j ≤
        ∑ _r ∈ indexSet j, beta j
  pairBudget_le_countRawSecond :
    ∀ j,
      (∑ r ∈ indexSet j, ∑ s ∈ indexSet j,
        if r = s then tailUpper j else pairUpper j)
        ≤ countRawSecond j
  beta_le_tail_prob :
    ∀ j r, r ∈ indexSet j →
      beta j ≤
        mu.real (endpointPositivePairSuccessEvent (M j) (a j r) (b j r))
  tail_prob_le_tailUpper :
    ∀ j r, r ∈ indexSet j →
      mu.real (endpointPositivePairSuccessEvent (M j) (a j r) (b j r))
        ≤ tailUpper j
  offdiag_pair_prob_le_pairUpper :
    ∀ j r s, r ∈ indexSet j → s ∈ indexSet j → r ≠ s →
      mu.real (endpointPositivePairScreenJointSuccessEvent M a b j r s)
        ≤ pairUpper j



noncomputable def endpointSeparationDirectPositiveScreenTailProbabilityCertificate_of_uniform
    (h : EndpointSeparationDirectPositiveScreenUniformTailProbabilityCertificate) :
    EndpointSeparationDirectPositiveScreenTailProbabilityCertificate where
  lo := h.lo
  hi := h.hi
  M := h.M
  indexSet := h.indexSet
  a := h.a
  b := h.b
  tailLower := fun j _r => h.beta j
  pairUpper := fun j r s => if r = s then h.tailUpper j else h.pairUpper j
  countMean := h.countMean
  countRawSecond := h.countRawSecond
  lo_tendsto_atTop := h.lo_tendsto_atTop
  M_tendsto_atTop := h.M_tendsto_atTop
  countMean_pos := h.countMean_pos
  fail_summable := h.fail_summable
  endpoints_in_block := h.endpoints_in_block
  countMean_le_tailLower_sum := h.countMean_le_beta_sum
  pairUpper_sum_le_countRawSecond := h.pairBudget_le_countRawSecond
  tailLower_le_prob := h.beta_le_tail_prob
  pair_prob_le_pairUpper := by
    intro j r s hr hs
    by_cases hrs : r = s
    · subst s
      have hsubset :
          endpointPositivePairScreenJointSuccessEvent h.M h.a h.b j r r ⊆
            endpointPositivePairSuccessEvent (h.M j) (h.a j r) (h.b j r) := by
        intro omega homega
        exact homega.1
      have hdiag :
          mu.real (endpointPositivePairScreenJointSuccessEvent h.M h.a h.b j r r)
            ≤
          mu.real (endpointPositivePairSuccessEvent (h.M j) (h.a j r) (h.b j r)) :=
        measureReal_mono hsubset
      simpa using (hdiag.trans (h.tail_prob_le_tailUpper j r hr))
    · simpa [hrs] using h.offdiag_pair_prob_le_pairUpper j r s hr hs hrs



structure EndpointSeparationDirectPositiveScreenUniformRealBudgetCertificate where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  M : ℕ → ℝ
  indexSet : ℕ → Finset ℕ
  a : ℕ → ℕ → ℕ
  b : ℕ → ℕ → ℕ
  beta : ℕ → ℝ
  tailUpper : ℕ → ℝ
  pairUpper : ℕ → ℝ
  countMean : ℕ → ℝ
  countRawSecond : ℕ → ℝ
  failBound : ℕ → ℝ
  lo_tendsto_atTop : Tendsto lo atTop atTop
  M_tendsto_atTop : Tendsto M atTop atTop
  countMean_pos : ∀ j, 0 < countMean j
  failBound_summable : Summable failBound
  failBudget_le_failBound :
    ∀ j, 4 * (4 * countRawSecond j) / countMean j ^ 2 ≤ failBound j
  endpoints_in_block :
    ∀ j r, r ∈ indexSet j →
      a j r ∈ Finset.Icc (lo j) (hi j) ∧
        b j r ∈ Finset.Icc (lo j) (hi j)
  countMean_le_beta_sum :
    ∀ j,
      countMean j ≤
        ∑ _r ∈ indexSet j, beta j
  pairBudget_le_countRawSecond :
    ∀ j,
      (∑ r ∈ indexSet j, ∑ s ∈ indexSet j,
        if r = s then tailUpper j else pairUpper j)
        ≤ countRawSecond j
  beta_le_tail_prob :
    ∀ j r, r ∈ indexSet j →
      beta j ≤
        mu.real (endpointPositivePairSuccessEvent (M j) (a j r) (b j r))
  tail_prob_le_tailUpper :
    ∀ j r, r ∈ indexSet j →
      mu.real (endpointPositivePairSuccessEvent (M j) (a j r) (b j r))
        ≤ tailUpper j
  offdiag_pair_prob_le_pairUpper :
    ∀ j r s, r ∈ indexSet j → s ∈ indexSet j → r ≠ s →
      mu.real (endpointPositivePairScreenJointSuccessEvent M a b j r s)
        ≤ pairUpper j



noncomputable def
    endpointSeparationDirectPositiveScreenUniformTailProbabilityCertificate_of_realBudget
    (h : EndpointSeparationDirectPositiveScreenUniformRealBudgetCertificate) :
    EndpointSeparationDirectPositiveScreenUniformTailProbabilityCertificate where
  lo := h.lo
  hi := h.hi
  M := h.M
  indexSet := h.indexSet
  a := h.a
  b := h.b
  beta := h.beta
  tailUpper := h.tailUpper
  pairUpper := h.pairUpper
  countMean := h.countMean
  countRawSecond := h.countRawSecond
  lo_tendsto_atTop := h.lo_tendsto_atTop
  M_tendsto_atTop := h.M_tendsto_atTop
  countMean_pos := h.countMean_pos
  fail_summable := by
    have hle :
        (∑' j,
            ENNReal.ofReal
              (4 * (4 * h.countRawSecond j) / h.countMean j ^ 2))
          ≤ ∑' j, ENNReal.ofReal (h.failBound j) := by
      exact ENNReal.tsum_le_tsum fun j =>
        ENNReal.ofReal_le_ofReal (h.failBudget_le_failBound j)
    exact ne_top_of_le_ne_top h.failBound_summable.tsum_ofReal_ne_top hle
  endpoints_in_block := h.endpoints_in_block
  countMean_le_beta_sum := h.countMean_le_beta_sum
  pairBudget_le_countRawSecond := h.pairBudget_le_countRawSecond
  beta_le_tail_prob := h.beta_le_tail_prob
  tail_prob_le_tailUpper := h.tail_prob_le_tailUpper
  offdiag_pair_prob_le_pairUpper := h.offdiag_pair_prob_le_pairUpper






structure EndpointSeparationDirectPositiveScreenCardinalityTailProbabilityCertificate where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  M : ℕ → ℝ
  indexSet : ℕ → Finset ℕ
  a : ℕ → ℕ → ℕ
  b : ℕ → ℕ → ℕ
  beta : ℕ → ℝ
  pairEnvelope : ℕ → ℝ
  countMean : ℕ → ℝ
  countRawSecond : ℕ → ℝ
  lo_tendsto_atTop : Tendsto lo atTop atTop
  M_tendsto_atTop : Tendsto M atTop atTop
  countMean_pos : ∀ j, 0 < countMean j
  fail_summable :
    (∑' j, ENNReal.ofReal (4 * (4 * countRawSecond j) / countMean j ^ 2)) ≠ ⊤
  endpoints_in_block :
    ∀ j r, r ∈ indexSet j →
      a j r ∈ Finset.Icc (lo j) (hi j) ∧
        b j r ∈ Finset.Icc (lo j) (hi j)
  countMean_le_card_beta :
    ∀ j, countMean j ≤ ((indexSet j).card : ℝ) * beta j
  pairEnvelopeBudget_le_countRawSecond :
    ∀ j, ((indexSet j).card : ℝ) ^ 2 * pairEnvelope j ≤ countRawSecond j
  beta_le_tail_prob :
    ∀ j r, r ∈ indexSet j →
      beta j ≤
        mu.real (endpointPositivePairSuccessEvent (M j) (a j r) (b j r))
  tail_prob_le_pairEnvelope :
    ∀ j r, r ∈ indexSet j →
      mu.real (endpointPositivePairSuccessEvent (M j) (a j r) (b j r))
        ≤ pairEnvelope j
  offdiag_pair_prob_le_pairEnvelope :
    ∀ j r s, r ∈ indexSet j → s ∈ indexSet j → r ≠ s →
      mu.real (endpointPositivePairScreenJointSuccessEvent M a b j r s)
        ≤ pairEnvelope j



noncomputable def
    endpointSeparationDirectPositiveScreenUniformTailProbabilityCertificate_of_cardinality
    (h : EndpointSeparationDirectPositiveScreenCardinalityTailProbabilityCertificate) :
    EndpointSeparationDirectPositiveScreenUniformTailProbabilityCertificate where
  lo := h.lo
  hi := h.hi
  M := h.M
  indexSet := h.indexSet
  a := h.a
  b := h.b
  beta := h.beta
  tailUpper := h.pairEnvelope
  pairUpper := h.pairEnvelope
  countMean := h.countMean
  countRawSecond := h.countRawSecond
  lo_tendsto_atTop := h.lo_tendsto_atTop
  M_tendsto_atTop := h.M_tendsto_atTop
  countMean_pos := h.countMean_pos
  fail_summable := h.fail_summable
  endpoints_in_block := h.endpoints_in_block
  countMean_le_beta_sum := by
    intro j
    calc
      h.countMean j
          ≤ ((h.indexSet j).card : ℝ) * h.beta j := h.countMean_le_card_beta j
      _ = ∑ _r ∈ h.indexSet j, h.beta j := by
            simp [Finset.sum_const, nsmul_eq_mul]
  pairBudget_le_countRawSecond := by
    intro j
    calc
      (∑ r ∈ h.indexSet j, ∑ s ∈ h.indexSet j,
        if r = s then h.pairEnvelope j else h.pairEnvelope j)
          = ((h.indexSet j).card : ℝ) ^ 2 * h.pairEnvelope j := by
            simp [Finset.sum_const, nsmul_eq_mul, pow_two]
            ring
      _ ≤ h.countRawSecond j := h.pairEnvelopeBudget_le_countRawSecond j
  beta_le_tail_prob := h.beta_le_tail_prob
  tail_prob_le_tailUpper := h.tail_prob_le_pairEnvelope
  offdiag_pair_prob_le_pairUpper := h.offdiag_pair_prob_le_pairEnvelope



noncomputable def endpointSeparationDirectPositiveScreenCountCertificate_of_tailProbability
    (h : EndpointSeparationDirectPositiveScreenTailProbabilityCertificate) :
    EndpointSeparationDirectPositiveScreenCountCertificate where
  lo := h.lo
  hi := h.hi
  M := h.M
  indexSet := h.indexSet
  a := h.a
  b := h.b
  countMean := h.countMean
  countSecond := fun j => 4 * h.countRawSecond j
  lo_tendsto_atTop := h.lo_tendsto_atTop
  M_tendsto_atTop := h.M_tendsto_atTop
  countMean_pos := h.countMean_pos
  fail_summable := h.fail_summable
  endpoints_in_block := h.endpoints_in_block
  count_centered_second_integrable := by
    intro j
    let D : Omega → ℝ :=
      endpointPositivePairSuccessCountReal h.indexSet h.a h.b h.M j
    have hmajor_int :
        Integrable (fun omega => 2 *
          (D omega ^ 2 + (∫ omega, D omega ∂mu) ^ 2)) mu := by
      exact ((integrable_endpointPositivePairSuccessCountReal_sq
        h.indexSet h.a h.b h.M j).add
        (integrable_const ((∫ omega, D omega ∂mu) ^ 2))).const_mul 2
    refine Integrable.mono' hmajor_int ?_ ?_
    · have hcenter_ae :=
        (((integrable_endpointPositivePairSuccessCountReal
          h.indexSet h.a h.b h.M j).sub
          (integrable_const (∫ omega, D omega ∂mu))).aemeasurable.pow_const 2)
      exact hcenter_ae.aestronglyMeasurable
    · filter_upwards [] with omega
      rw [Real.norm_eq_abs,
        abs_of_nonneg
          (by positivity : 0 ≤ (D omega - ∫ omega, D omega ∂mu) ^ 2)]
      nlinarith [sq_nonneg (D omega - ∫ omega, D omega ∂mu),
        sq_nonneg (D omega + ∫ omega, D omega ∂mu)]
  count_mean_lower := by
    intro j
    calc
      h.countMean j
          ≤ ∑ r ∈ h.indexSet j, h.tailLower j r :=
            h.countMean_le_tailLower_sum j
      _ ≤
          ∑ r ∈ h.indexSet j,
            mu.real
              (endpointPositivePairSuccessEvent (h.M j) (h.a j r) (h.b j r)) := by
            refine Finset.sum_le_sum fun r hr => ?_
            exact h.tailLower_le_prob j r hr
      _ =
          ∫ omega,
            endpointPositivePairSuccessCountReal h.indexSet h.a h.b h.M j omega ∂mu := by
            exact
              (integral_endpointPositivePairSuccessCountReal
                h.indexSet h.a h.b h.M j).symm
  count_centered_second_upper := by
    intro j
    let D : Omega → ℝ :=
      endpointPositivePairSuccessCountReal h.indexSet h.a h.b h.M j
    calc
      (∫ omega, (D omega - ∫ omega', D omega' ∂mu) ^ 2 ∂mu)
          ≤ 4 * ∫ omega, D omega ^ 2 ∂mu :=
            centered_second_le_four_raw_second
              (D := D)
              (integrable_endpointPositivePairSuccessCountReal
                h.indexSet h.a h.b h.M j)
              (integrable_endpointPositivePairSuccessCountReal_sq
                h.indexSet h.a h.b h.M j)
      _ ≤
          4 *
            (∑ r ∈ h.indexSet j, ∑ s ∈ h.indexSet j,
              mu.real
                (endpointPositivePairScreenJointSuccessEvent h.M h.a h.b j r s)) := by
            rw [integral_endpointPositivePairSuccessCountReal_sq
              h.indexSet h.a h.b h.M j]
      _ ≤ 4 * (∑ r ∈ h.indexSet j, ∑ s ∈ h.indexSet j,
            h.pairUpper j r s) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 4)
            refine Finset.sum_le_sum fun r hr => ?_
            refine Finset.sum_le_sum fun s hs => ?_
            exact h.pair_prob_le_pairUpper j r s hr hs
      _ ≤ 4 * h.countRawSecond j := by
            exact mul_le_mul_of_nonneg_left
              (h.pairUpper_sum_le_countRawSecond j) (by norm_num : (0 : ℝ) ≤ 4)



noncomputable def endpointSeparationDirectPositiveScreenCertificate_of_tailProbability
    (h : EndpointSeparationDirectPositiveScreenTailProbabilityCertificate) :
    EndpointSeparationDirectPositiveScreenCertificate :=
  endpointSeparationDirectPositiveScreenCertificate_of_count
    (endpointSeparationDirectPositiveScreenCountCertificate_of_tailProbability h)



noncomputable def endpointSeparationDirectPositiveScreenCertificate_of_uniformTailProbability
    (h : EndpointSeparationDirectPositiveScreenUniformTailProbabilityCertificate) :
    EndpointSeparationDirectPositiveScreenCertificate :=
  endpointSeparationDirectPositiveScreenCertificate_of_tailProbability
    (endpointSeparationDirectPositiveScreenTailProbabilityCertificate_of_uniform h)





noncomputable def endpointSeparationDirectPositiveScreenCertificate_of_uniformRealBudget
    (h : EndpointSeparationDirectPositiveScreenUniformRealBudgetCertificate) :
    EndpointSeparationDirectPositiveScreenCertificate :=
  endpointSeparationDirectPositiveScreenCertificate_of_uniformTailProbability
    (endpointSeparationDirectPositiveScreenUniformTailProbabilityCertificate_of_realBudget h)




noncomputable def endpointSeparationDirectPositiveScreenCertificate_of_cardinalityTailProbability
    (h : EndpointSeparationDirectPositiveScreenCardinalityTailProbabilityCertificate) :
    EndpointSeparationDirectPositiveScreenCertificate :=
  endpointSeparationDirectPositiveScreenCertificate_of_uniformTailProbability
    (endpointSeparationDirectPositiveScreenUniformTailProbabilityCertificate_of_cardinality h)







structure EndpointSeparationDirectPositiveScreenCardinalityRealBudgetCertificate where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  M : ℕ → ℝ
  indexSet : ℕ → Finset ℕ
  a : ℕ → ℕ → ℕ
  b : ℕ → ℕ → ℕ
  beta : ℕ → ℝ
  pairEnvelope : ℕ → ℝ
  countMean : ℕ → ℝ
  countRawSecond : ℕ → ℝ
  failBound : ℕ → ℝ
  lo_tendsto_atTop : Tendsto lo atTop atTop
  M_tendsto_atTop : Tendsto M atTop atTop
  countMean_pos : ∀ j, 0 < countMean j
  failBound_summable : Summable failBound
  failBudget_le_failBound :
    ∀ j, 4 * (4 * countRawSecond j) / countMean j ^ 2 ≤ failBound j
  endpoints_in_block :
    ∀ j r, r ∈ indexSet j →
      a j r ∈ Finset.Icc (lo j) (hi j) ∧
        b j r ∈ Finset.Icc (lo j) (hi j)
  countMean_le_card_beta :
    ∀ j, countMean j ≤ ((indexSet j).card : ℝ) * beta j
  pairEnvelopeBudget_le_countRawSecond :
    ∀ j, ((indexSet j).card : ℝ) ^ 2 * pairEnvelope j ≤ countRawSecond j
  beta_le_tail_prob :
    ∀ j r, r ∈ indexSet j →
      beta j ≤
        mu.real (endpointPositivePairSuccessEvent (M j) (a j r) (b j r))
  tail_prob_le_pairEnvelope :
    ∀ j r, r ∈ indexSet j →
      mu.real (endpointPositivePairSuccessEvent (M j) (a j r) (b j r))
        ≤ pairEnvelope j
  offdiag_pair_prob_le_pairEnvelope :
    ∀ j r s, r ∈ indexSet j → s ∈ indexSet j → r ≠ s →
      mu.real (endpointPositivePairScreenJointSuccessEvent M a b j r s)
        ≤ pairEnvelope j



noncomputable def
    endpointSeparationDirectPositiveScreenCardinalityTailProbabilityCertificate_of_realBudget
    (h : EndpointSeparationDirectPositiveScreenCardinalityRealBudgetCertificate) :
    EndpointSeparationDirectPositiveScreenCardinalityTailProbabilityCertificate where
  lo := h.lo
  hi := h.hi
  M := h.M
  indexSet := h.indexSet
  a := h.a
  b := h.b
  beta := h.beta
  pairEnvelope := h.pairEnvelope
  countMean := h.countMean
  countRawSecond := h.countRawSecond
  lo_tendsto_atTop := h.lo_tendsto_atTop
  M_tendsto_atTop := h.M_tendsto_atTop
  countMean_pos := h.countMean_pos
  fail_summable := by
    have hle :
        (∑' j,
            ENNReal.ofReal
              (4 * (4 * h.countRawSecond j) / h.countMean j ^ 2))
          ≤ ∑' j, ENNReal.ofReal (h.failBound j) := by
      exact ENNReal.tsum_le_tsum fun j =>
        ENNReal.ofReal_le_ofReal (h.failBudget_le_failBound j)
    exact ne_top_of_le_ne_top h.failBound_summable.tsum_ofReal_ne_top hle
  endpoints_in_block := h.endpoints_in_block
  countMean_le_card_beta := h.countMean_le_card_beta
  pairEnvelopeBudget_le_countRawSecond := h.pairEnvelopeBudget_le_countRawSecond
  beta_le_tail_prob := h.beta_le_tail_prob
  tail_prob_le_pairEnvelope := h.tail_prob_le_pairEnvelope
  offdiag_pair_prob_le_pairEnvelope := h.offdiag_pair_prob_le_pairEnvelope



noncomputable def endpointSeparationDirectPositiveScreenCertificate_of_cardinalityRealBudget
    (h : EndpointSeparationDirectPositiveScreenCardinalityRealBudgetCertificate) :
    EndpointSeparationDirectPositiveScreenCertificate :=
  endpointSeparationDirectPositiveScreenCertificate_of_cardinalityTailProbability
    (endpointSeparationDirectPositiveScreenCardinalityTailProbabilityCertificate_of_realBudget h)





structure EndpointSeparationDirectPositivePiercedScreenCertificate where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  M : ℕ → ℝ
  indexSet : ℕ → Finset ℕ
  a : ℕ → ℕ → ℕ
  b : ℕ → ℕ → ℕ
  fail : ℕ → ℝ
  lo_tendsto_atTop : Tendsto lo atTop atTop
  M_tendsto_atTop : Tendsto M atTop atTop
  fail_summable : (∑' j, ENNReal.ofReal (fail j)) ≠ ⊤
  endpoints_in_block :
    ∀ j r, r ∈ indexSet j →
      a j r ∈ Finset.Icc (lo j) (hi j) ∧
        b j r ∈ Finset.Icc (lo j) (hi j)
  prob_some_pair_success :
    ∀ j,
      1 - fail j ≤
        mu.real
          {omega |
            ∃ r, r ∈ indexSet j ∧
              omega ∈ endpointPositivePairSuccessEvent (M j) (a j r) (b j r)}



noncomputable def endpointSeparationDirectPositiveScreenCertificate_of_pierced
    (h : EndpointSeparationDirectPositivePiercedScreenCertificate) :
    EndpointSeparationDirectPositiveScreenCertificate where
  lo := h.lo
  hi := h.hi
  M := h.M
  indexSet := h.indexSet
  a := h.a
  b := h.b
  fail := fun j => ENNReal.ofReal (h.fail j)
  lo_tendsto_atTop := h.lo_tendsto_atTop
  M_tendsto_atTop := h.M_tendsto_atTop
  fail_summable := h.fail_summable
  endpoints_in_block := h.endpoints_in_block
  prob_screen_failure := by
    intro j
    exact
      measure_endpointPositiveScreenFailureEvent_le_of_exists_pairSuccess_measureReal
        h.indexSet h.a h.b h.M j (h.fail j) (h.prob_some_pair_success j)




structure EndpointSeparationDirectPositivePiercedScreenRealSummableCertificate where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  M : ℕ → ℝ
  indexSet : ℕ → Finset ℕ
  a : ℕ → ℕ → ℕ
  b : ℕ → ℕ → ℕ
  fail : ℕ → ℝ
  lo_tendsto_atTop : Tendsto lo atTop atTop
  M_tendsto_atTop : Tendsto M atTop atTop
  fail_summable : Summable fail
  endpoints_in_block :
    ∀ j r, r ∈ indexSet j →
      a j r ∈ Finset.Icc (lo j) (hi j) ∧
        b j r ∈ Finset.Icc (lo j) (hi j)
  prob_some_pair_success :
    ∀ j,
      1 - fail j ≤
        mu.real
          {omega |
            ∃ r, r ∈ indexSet j ∧
              omega ∈ endpointPositivePairSuccessEvent (M j) (a j r) (b j r)}



noncomputable def endpointSeparationDirectPositivePiercedScreenCertificate_of_realSummable
    (h : EndpointSeparationDirectPositivePiercedScreenRealSummableCertificate) :
    EndpointSeparationDirectPositivePiercedScreenCertificate where
  lo := h.lo
  hi := h.hi
  M := h.M
  indexSet := h.indexSet
  a := h.a
  b := h.b
  fail := h.fail
  lo_tendsto_atTop := h.lo_tendsto_atTop
  M_tendsto_atTop := h.M_tendsto_atTop
  fail_summable := h.fail_summable.tsum_ofReal_ne_top
  endpoints_in_block := h.endpoints_in_block
  prob_some_pair_success := h.prob_some_pair_success





def endpointAbsScreenFailureEvent
    (indexSet : ℕ → Finset ℕ) (a b : ℕ → ℕ → ℕ) (M : ℕ → ℝ)
    (j : ℕ) : Set Omega :=
  {omega |
    ∀ r, r ∈ indexSet j →
      omega ∉
        endpointAbsPairSuccessEvent
          (fun N omega => normSum omega N) (M j) (a j r) (b j r)}



theorem endpointAbsScreenFailureEvent_compl_eq_exists_pairSuccess
    (indexSet : ℕ → Finset ℕ) (a b : ℕ → ℕ → ℕ) (M : ℕ → ℝ)
    (j : ℕ) :
    (endpointAbsScreenFailureEvent indexSet a b M j)ᶜ =
      {omega |
        ∃ r, r ∈ indexSet j ∧
          omega ∈
            endpointAbsPairSuccessEvent
              (fun N omega => normSum omega N) (M j) (a j r) (b j r)} := by
  ext omega
  simp [endpointAbsScreenFailureEvent]



theorem measurableSet_endpointAbsScreenFailureEvent
    (indexSet : ℕ → Finset ℕ) (a b : ℕ → ℕ → ℕ) (M : ℕ → ℝ)
    (j : ℕ) :
    MeasurableSet (endpointAbsScreenFailureEvent indexSet a b M j) := by
  rw [show endpointAbsScreenFailureEvent indexSet a b M j =
      ⋂ r, if r ∈ indexSet j then
        (endpointAbsPairSuccessEvent
          (fun N omega => normSum omega N) (M j) (a j r) (b j r))ᶜ
      else Set.univ by
        ext omega
        simp [endpointAbsScreenFailureEvent]]
  exact MeasurableSet.iInter fun r => by
    by_cases hr : r ∈ indexSet j
    · simp [hr, (measurableSet_endpointAbsPairSuccessEvent
        (M j) (a j r) (b j r)).compl]
    · simp [hr]




theorem measure_endpointAbsScreenFailureEvent_le_of_exists_pairSuccess_measureReal
    (indexSet : ℕ → Finset ℕ) (a b : ℕ → ℕ → ℕ) (M : ℕ → ℝ)
    (j : ℕ) (delta : ℝ)
    (hpierce :
      1 - delta ≤
        mu.real
          {omega |
            ∃ r, r ∈ indexSet j ∧
              omega ∈
                endpointAbsPairSuccessEvent
                  (fun N omega => normSum omega N) (M j) (a j r) (b j r)}) :
    mu (endpointAbsScreenFailureEvent indexSet a b M j) ≤
      ENNReal.ofReal delta := by
  let F := endpointAbsScreenFailureEvent indexSet a b M j
  have hcompl_lower : 1 - delta ≤ mu.real Fᶜ := by
    simpa [F, endpointAbsScreenFailureEvent_compl_eq_exists_pairSuccess]
      using hpierce
  have hle : mu (Fᶜ)ᶜ ≤ ENNReal.ofReal delta :=
    measure_compl_le_of_measureReal_ge_one_sub Fᶜ delta
      (measurableSet_endpointAbsScreenFailureEvent indexSet a b M j).compl
      hcompl_lower
  simpa [F] using hle


noncomputable def endpointAbsPairSuccessCountReal
    (indexSet : ℕ → Finset ℕ) (a b : ℕ → ℕ → ℕ) (M : ℕ → ℝ)
    (j : ℕ) (omega : Omega) : ℝ := by
  classical
  exact
    (((indexSet j).filter fun r =>
      omega ∈
        endpointAbsPairSuccessEvent
          (fun N omega => normSum omega N) (M j) (a j r) (b j r)).card : ℝ)



theorem endpointAbsPairSuccessCountReal_eq_sum_indicator
    (indexSet : ℕ → Finset ℕ) (a b : ℕ → ℕ → ℕ) (M : ℕ → ℝ)
    (j : ℕ) (omega : Omega) :
    endpointAbsPairSuccessCountReal indexSet a b M j omega =
      ∑ r ∈ indexSet j,
        (endpointAbsPairSuccessEvent
          (fun N omega => normSum omega N) (M j) (a j r) (b j r)).indicator
          (fun _ : Omega => (1 : ℝ)) omega := by
  classical
  unfold endpointAbsPairSuccessCountReal
  rw [Finset.card_filter]
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  by_cases hpair :
      omega ∈
        endpointAbsPairSuccessEvent
          (fun N omega => normSum omega N) (M j) (a j r) (b j r)
  · simp [hpair]
  · simp [hpair]


noncomputable def endpointAbsPairScreenJointSuccessEvent
    (M : ℕ → ℝ) (a b : ℕ → ℕ → ℕ) (j r s : ℕ) : Set Omega :=
  endpointAbsPairSuccessEvent
      (fun N omega => normSum omega N) (M j) (a j r) (b j r) ∩
    endpointAbsPairSuccessEvent
      (fun N omega => normSum omega N) (M j) (a j s) (b j s)


theorem measurableSet_endpointAbsPairScreenJointSuccessEvent
    (M : ℕ → ℝ) (a b : ℕ → ℕ → ℕ) (j r s : ℕ) :
    MeasurableSet (endpointAbsPairScreenJointSuccessEvent M a b j r s) := by
  exact
    (measurableSet_endpointAbsPairSuccessEvent (M j) (a j r) (b j r)).inter
      (measurableSet_endpointAbsPairSuccessEvent (M j) (a j s) (b j s))



theorem endpointAbsPairSuccessCountReal_sq_eq_sum_joint_indicator
    (indexSet : ℕ → Finset ℕ) (a b : ℕ → ℕ → ℕ) (M : ℕ → ℝ)
    (j : ℕ) (omega : Omega) :
    (endpointAbsPairSuccessCountReal indexSet a b M j omega) ^ 2 =
      ∑ r ∈ indexSet j, ∑ s ∈ indexSet j,
        (endpointAbsPairScreenJointSuccessEvent M a b j r s).indicator
          (fun _ : Omega => (1 : ℝ)) omega := by
  classical
  rw [endpointAbsPairSuccessCountReal_eq_sum_indicator]
  rw [pow_two, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  refine Finset.sum_congr rfl fun s hs => ?_
  by_cases hrω :
      omega ∈
        endpointAbsPairSuccessEvent
          (fun N omega => normSum omega N) (M j) (a j r) (b j r)
  · by_cases hsω :
        omega ∈
          endpointAbsPairSuccessEvent
            (fun N omega => normSum omega N) (M j) (a j s) (b j s)
    · simp [endpointAbsPairScreenJointSuccessEvent, hrω, hsω]
    · simp [endpointAbsPairScreenJointSuccessEvent, hrω, hsω]
  · simp [endpointAbsPairScreenJointSuccessEvent, hrω]


theorem integrable_endpointAbsPairSuccessCountReal
    (indexSet : ℕ → Finset ℕ) (a b : ℕ → ℕ → ℕ) (M : ℕ → ℝ)
    (j : ℕ) :
    Integrable (endpointAbsPairSuccessCountReal indexSet a b M j) mu := by
  classical
  rw [show endpointAbsPairSuccessCountReal indexSet a b M j =
      fun omega =>
        ∑ r ∈ indexSet j,
          (endpointAbsPairSuccessEvent
            (fun N omega => normSum omega N) (M j) (a j r) (b j r)).indicator
            (fun _ : Omega => (1 : ℝ)) omega by
        funext omega
        exact endpointAbsPairSuccessCountReal_eq_sum_indicator indexSet a b M j omega]
  refine integrable_finsetSum (indexSet j) ?_
  intro r _hr
  exact
    (integrable_const (1 : ℝ)).indicator
      (measurableSet_endpointAbsPairSuccessEvent (M j) (a j r) (b j r))


theorem integrable_endpointAbsPairSuccessCountReal_sq
    (indexSet : ℕ → Finset ℕ) (a b : ℕ → ℕ → ℕ) (M : ℕ → ℝ)
    (j : ℕ) :
    Integrable
      (fun omega => (endpointAbsPairSuccessCountReal indexSet a b M j omega) ^ 2)
      mu := by
  classical
  rw [show
      (fun omega =>
        (endpointAbsPairSuccessCountReal indexSet a b M j omega) ^ 2) =
        fun omega =>
          ∑ r ∈ indexSet j, ∑ s ∈ indexSet j,
            (endpointAbsPairScreenJointSuccessEvent M a b j r s).indicator
              (fun _ : Omega => (1 : ℝ)) omega by
        funext omega
        exact endpointAbsPairSuccessCountReal_sq_eq_sum_joint_indicator
          indexSet a b M j omega]
  refine integrable_finsetSum (indexSet j) ?_
  intro r _hr
  refine integrable_finsetSum (indexSet j) ?_
  intro s _hs
  exact
    (integrable_const (1 : ℝ)).indicator
      (measurableSet_endpointAbsPairScreenJointSuccessEvent M a b j r s)


theorem integral_endpointAbsPairSuccessCountReal
    (indexSet : ℕ → Finset ℕ) (a b : ℕ → ℕ → ℕ) (M : ℕ → ℝ)
    (j : ℕ) :
    (∫ omega, endpointAbsPairSuccessCountReal indexSet a b M j omega ∂mu)
      =
    ∑ r ∈ indexSet j,
      mu.real
        (endpointAbsPairSuccessEvent
          (fun N omega => normSum omega N) (M j) (a j r) (b j r)) := by
  classical
  rw [show
      (fun omega => endpointAbsPairSuccessCountReal indexSet a b M j omega) =
        fun omega =>
          ∑ r ∈ indexSet j,
            (endpointAbsPairSuccessEvent
              (fun N omega => normSum omega N) (M j) (a j r) (b j r)).indicator
              (fun _ : Omega => (1 : ℝ)) omega by
        funext omega
        exact endpointAbsPairSuccessCountReal_eq_sum_indicator indexSet a b M j omega]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun r _hr => ?_
    exact
      MeasureTheory.integral_indicator_one
        (measurableSet_endpointAbsPairSuccessEvent (M j) (a j r) (b j r))
  · intro r _hr
    exact
      (integrable_const (1 : ℝ)).indicator
        (measurableSet_endpointAbsPairSuccessEvent (M j) (a j r) (b j r))


theorem integral_endpointAbsPairSuccessCountReal_sq
    (indexSet : ℕ → Finset ℕ) (a b : ℕ → ℕ → ℕ) (M : ℕ → ℝ)
    (j : ℕ) :
    (∫ omega, (endpointAbsPairSuccessCountReal indexSet a b M j omega) ^ 2 ∂mu)
      =
    ∑ r ∈ indexSet j, ∑ s ∈ indexSet j,
      mu.real (endpointAbsPairScreenJointSuccessEvent M a b j r s) := by
  classical
  rw [show
      (fun omega =>
        (endpointAbsPairSuccessCountReal indexSet a b M j omega) ^ 2) =
        fun omega =>
          ∑ r ∈ indexSet j, ∑ s ∈ indexSet j,
            (endpointAbsPairScreenJointSuccessEvent M a b j r s).indicator
              (fun _ : Omega => (1 : ℝ)) omega by
        funext omega
        exact endpointAbsPairSuccessCountReal_sq_eq_sum_joint_indicator
          indexSet a b M j omega]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun r _hr => ?_
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun s _hs => ?_
      exact
        MeasureTheory.integral_indicator_one
          (measurableSet_endpointAbsPairScreenJointSuccessEvent M a b j r s)
    · intro s _hs
      exact
        (integrable_const (1 : ℝ)).indicator
          (measurableSet_endpointAbsPairScreenJointSuccessEvent M a b j r s)
  · intro r _hr
    refine integrable_finsetSum (indexSet j) ?_
    intro s _hs
    exact
      (integrable_const (1 : ℝ)).indicator
        (measurableSet_endpointAbsPairScreenJointSuccessEvent M a b j r s)



theorem endpointAbsScreenFailureEvent_subset_count_lt_half
    (indexSet : ℕ → Finset ℕ) (a b : ℕ → ℕ → ℕ) (M : ℕ → ℝ)
    (j : ℕ) (m : ℝ) (hm : 0 < m) :
    endpointAbsScreenFailureEvent indexSet a b M j ⊆
      {omega | endpointAbsPairSuccessCountReal indexSet a b M j omega < m / 2} := by
  classical
  intro omega hfail
  have hfilter :
      ((indexSet j).filter fun r =>
        omega ∈
          endpointAbsPairSuccessEvent
            (fun N omega => normSum omega N) (M j) (a j r) (b j r)) = ∅ := by
    ext r
    constructor
    · intro hr
      rw [Finset.mem_filter] at hr
      exact (hfail r hr.1 hr.2).elim
    · intro hr
      simp at hr
  have hcount :
      endpointAbsPairSuccessCountReal indexSet a b M j omega = 0 := by
    unfold endpointAbsPairSuccessCountReal
    rw [hfilter]
    simp
  change endpointAbsPairSuccessCountReal indexSet a b M j omega < m / 2
  rw [hcount]
  linarith



theorem measure_endpointAbsScreenFailureEvent_le_count_second
    (indexSet : ℕ → Finset ℕ) (a b : ℕ → ℕ → ℕ) (M : ℕ → ℝ)
    (j : ℕ) (countMean countSecond : ℝ)
    (hmean_pos : 0 < countMean)
    (hsecond_int :
      Integrable
        (fun omega =>
          (endpointAbsPairSuccessCountReal indexSet a b M j omega -
            ∫ omega',
              endpointAbsPairSuccessCountReal indexSet a b M j omega' ∂mu) ^ 2)
        mu)
    (hmean :
      countMean ≤
        ∫ omega, endpointAbsPairSuccessCountReal indexSet a b M j omega ∂mu)
    (hsecond :
      (∫ omega,
          (endpointAbsPairSuccessCountReal indexSet a b M j omega -
            ∫ omega',
              endpointAbsPairSuccessCountReal indexSet a b M j omega' ∂mu) ^ 2 ∂mu)
        ≤ countSecond) :
    mu (endpointAbsScreenFailureEvent indexSet a b M j) ≤
      ENNReal.ofReal (4 * countSecond / countMean ^ 2) := by
  calc
    mu (endpointAbsScreenFailureEvent indexSet a b M j)
        ≤ mu
            {omega |
              endpointAbsPairSuccessCountReal indexSet a b M j omega <
                countMean / 2} :=
          measure_mono
            (endpointAbsScreenFailureEvent_subset_count_lt_half
              indexSet a b M j countMean hmean_pos)
    _ ≤ ENNReal.ofReal (4 * countSecond / countMean ^ 2) :=
          measure_lt_half_mean_le_centered_second
            (endpointAbsPairSuccessCountReal indexSet a b M j)
            countMean countSecond hmean_pos hsecond_int hmean hsecond





theorem absBlockFailure_subset_endpointAbsScreenFailureEvent
    (lo hi : ℕ → ℕ) (M : ℕ → ℝ)
    (indexSet : ℕ → Finset ℕ) (a b : ℕ → ℕ → ℕ) (j : ℕ)
    (hendpoints :
      ∀ r, r ∈ indexSet j →
        a j r ∈ Finset.Icc (lo j) (hi j) ∧
          b j r ∈ Finset.Icc (lo j) (hi j)) :
    absBlockFailure lo hi M j ⊆
      endpointAbsScreenFailureEvent indexSet a b M j := by
  intro omega hfail r hr hpair
  rcases hendpoints r hr with ⟨ha, hb⟩
  have habs :
      omega ∈ {omega | absBlockSuccess lo hi M omega j} :=
    endpointAbsPairSuccess_subset_absBlockSuccess lo hi M (a j r) (b j r) j ha hb
      hpair
  exact hfail habs



theorem measure_absBlockFailure_le_endpointAbsScreenFailureEvent
    (lo hi : ℕ → ℕ) (M : ℕ → ℝ)
    (indexSet : ℕ → Finset ℕ) (a b : ℕ → ℕ → ℕ) (j : ℕ)
    (hendpoints :
      ∀ r, r ∈ indexSet j →
        a j r ∈ Finset.Icc (lo j) (hi j) ∧
          b j r ∈ Finset.Icc (lo j) (hi j)) :
    mu (absBlockFailure lo hi M j) ≤
      mu (endpointAbsScreenFailureEvent indexSet a b M j) :=
  measure_mono
    (absBlockFailure_subset_endpointAbsScreenFailureEvent
      lo hi M indexSet a b j hendpoints)






structure EndpointSeparationAbsScreenCertificate where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  M : ℕ → ℝ
  indexSet : ℕ → Finset ℕ
  a : ℕ → ℕ → ℕ
  b : ℕ → ℕ → ℕ
  fail : ℕ → ℝ≥0∞
  lo_tendsto_atTop : Tendsto lo atTop atTop
  M_tendsto_atTop : Tendsto M atTop atTop
  fail_summable : (∑' j, fail j) ≠ ⊤
  endpoints_in_block :
    ∀ j r, r ∈ indexSet j →
      a j r ∈ Finset.Icc (lo j) (hi j) ∧
        b j r ∈ Finset.Icc (lo j) (hi j)
  prob_screen_failure :
    ∀ j, mu (endpointAbsScreenFailureEvent indexSet a b M j) ≤ fail j





structure EndpointSeparationAbsScreenCountCertificate where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  M : ℕ → ℝ
  indexSet : ℕ → Finset ℕ
  a : ℕ → ℕ → ℕ
  b : ℕ → ℕ → ℕ
  countMean : ℕ → ℝ
  countSecond : ℕ → ℝ
  lo_tendsto_atTop : Tendsto lo atTop atTop
  M_tendsto_atTop : Tendsto M atTop atTop
  countMean_pos : ∀ j, 0 < countMean j
  fail_summable :
    (∑' j, ENNReal.ofReal (4 * countSecond j / countMean j ^ 2)) ≠ ⊤
  endpoints_in_block :
    ∀ j r, r ∈ indexSet j →
      a j r ∈ Finset.Icc (lo j) (hi j) ∧
        b j r ∈ Finset.Icc (lo j) (hi j)
  count_centered_second_integrable :
    ∀ j,
      Integrable
        (fun omega =>
          (endpointAbsPairSuccessCountReal indexSet a b M j omega -
            ∫ omega',
              endpointAbsPairSuccessCountReal indexSet a b M j omega' ∂mu) ^ 2)
        mu
  count_mean_lower :
    ∀ j,
      countMean j ≤
        ∫ omega, endpointAbsPairSuccessCountReal indexSet a b M j omega ∂mu
  count_centered_second_upper :
    ∀ j,
      (∫ omega,
          (endpointAbsPairSuccessCountReal indexSet a b M j omega -
            ∫ omega',
              endpointAbsPairSuccessCountReal indexSet a b M j omega' ∂mu) ^ 2 ∂mu)
        ≤ countSecond j



noncomputable def endpointSeparationAbsScreenCertificate_of_count
    (h : EndpointSeparationAbsScreenCountCertificate) :
    EndpointSeparationAbsScreenCertificate where
  lo := h.lo
  hi := h.hi
  M := h.M
  indexSet := h.indexSet
  a := h.a
  b := h.b
  fail := fun j => ENNReal.ofReal (4 * h.countSecond j / h.countMean j ^ 2)
  lo_tendsto_atTop := h.lo_tendsto_atTop
  M_tendsto_atTop := h.M_tendsto_atTop
  fail_summable := h.fail_summable
  endpoints_in_block := h.endpoints_in_block
  prob_screen_failure := by
    intro j
    exact
      measure_endpointAbsScreenFailureEvent_le_count_second
        h.indexSet h.a h.b h.M j (h.countMean j) (h.countSecond j)
        (h.countMean_pos j) (h.count_centered_second_integrable j)
        (h.count_mean_lower j) (h.count_centered_second_upper j)


noncomputable def absBlockOmega_of_endpointSeparationAbsScreenCertificate
    (h : EndpointSeparationAbsScreenCertificate) :
    AbsBlockOmega where
  X := h.lo
  Y := h.hi
  M := h.M
  fail := h.fail
  X_tendsto := h.lo_tendsto_atTop
  M_tendsto := h.M_tendsto_atTop
  fail_summable := h.fail_summable
  prob_fail := by
    intro j
    calc
      mu (absBlockFailure h.lo h.hi h.M j)
          ≤ mu (endpointAbsScreenFailureEvent h.indexSet h.a h.b h.M j) := by
            exact
              measure_absBlockFailure_le_endpointAbsScreenFailureEvent
                h.lo h.hi h.M h.indexSet h.a h.b j
                (fun r hr => h.endpoints_in_block j r hr)
      _ ≤ h.fail j := h.prob_screen_failure j





theorem absErdos1144_of_endpointSeparationAbsScreenCertificate
    (h : EndpointSeparationAbsScreenCertificate) :
    AbsErdos1144 :=
  absErdos1144_of_absBlockOmega
    (absBlockOmega_of_endpointSeparationAbsScreenCertificate h)




structure EndpointSeparationAbsScreenCountRealBudgetCertificate where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  M : ℕ → ℝ
  indexSet : ℕ → Finset ℕ
  a : ℕ → ℕ → ℕ
  b : ℕ → ℕ → ℕ
  countMean : ℕ → ℝ
  countSecond : ℕ → ℝ
  failBound : ℕ → ℝ
  lo_tendsto_atTop : Tendsto lo atTop atTop
  M_tendsto_atTop : Tendsto M atTop atTop
  countMean_pos : ∀ j, 0 < countMean j
  failBound_summable : Summable failBound
  failBudget_le_failBound :
    ∀ j, 4 * countSecond j / countMean j ^ 2 ≤ failBound j
  endpoints_in_block :
    ∀ j r, r ∈ indexSet j →
      a j r ∈ Finset.Icc (lo j) (hi j) ∧
        b j r ∈ Finset.Icc (lo j) (hi j)
  count_centered_second_integrable :
    ∀ j,
      Integrable
        (fun omega =>
          (endpointAbsPairSuccessCountReal indexSet a b M j omega -
            ∫ omega',
              endpointAbsPairSuccessCountReal indexSet a b M j omega' ∂mu) ^ 2)
        mu
  count_mean_lower :
    ∀ j,
      countMean j ≤
        ∫ omega, endpointAbsPairSuccessCountReal indexSet a b M j omega ∂mu
  count_centered_second_upper :
    ∀ j,
      (∫ omega,
          (endpointAbsPairSuccessCountReal indexSet a b M j omega -
            ∫ omega',
              endpointAbsPairSuccessCountReal indexSet a b M j omega' ∂mu) ^ 2 ∂mu)
        ≤ countSecond j



noncomputable def endpointSeparationAbsScreenCountCertificate_of_realBudget
    (h : EndpointSeparationAbsScreenCountRealBudgetCertificate) :
    EndpointSeparationAbsScreenCountCertificate where
  lo := h.lo
  hi := h.hi
  M := h.M
  indexSet := h.indexSet
  a := h.a
  b := h.b
  countMean := h.countMean
  countSecond := h.countSecond
  lo_tendsto_atTop := h.lo_tendsto_atTop
  M_tendsto_atTop := h.M_tendsto_atTop
  countMean_pos := h.countMean_pos
  fail_summable := by
    have hle :
        (∑' j, ENNReal.ofReal (4 * h.countSecond j / h.countMean j ^ 2))
          ≤ ∑' j, ENNReal.ofReal (h.failBound j) := by
      exact ENNReal.tsum_le_tsum fun j =>
        ENNReal.ofReal_le_ofReal (h.failBudget_le_failBound j)
    exact ne_top_of_le_ne_top h.failBound_summable.tsum_ofReal_ne_top hle
  endpoints_in_block := h.endpoints_in_block
  count_centered_second_integrable := h.count_centered_second_integrable
  count_mean_lower := h.count_mean_lower
  count_centered_second_upper := h.count_centered_second_upper



noncomputable def endpointSeparationAbsScreenCertificate_of_countRealBudget
    (h : EndpointSeparationAbsScreenCountRealBudgetCertificate) :
    EndpointSeparationAbsScreenCertificate :=
  endpointSeparationAbsScreenCertificate_of_count
    (endpointSeparationAbsScreenCountCertificate_of_realBudget h)






structure EndpointSeparationAbsScreenTailProbabilityCertificate where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  M : ℕ → ℝ
  indexSet : ℕ → Finset ℕ
  a : ℕ → ℕ → ℕ
  b : ℕ → ℕ → ℕ
  tailLower : ℕ → ℕ → ℝ
  pairUpper : ℕ → ℕ → ℕ → ℝ
  countMean : ℕ → ℝ
  countRawSecond : ℕ → ℝ
  lo_tendsto_atTop : Tendsto lo atTop atTop
  M_tendsto_atTop : Tendsto M atTop atTop
  countMean_pos : ∀ j, 0 < countMean j
  fail_summable :
    (∑' j, ENNReal.ofReal (4 * (4 * countRawSecond j) / countMean j ^ 2)) ≠ ⊤
  endpoints_in_block :
    ∀ j r, r ∈ indexSet j →
      a j r ∈ Finset.Icc (lo j) (hi j) ∧
        b j r ∈ Finset.Icc (lo j) (hi j)
  countMean_le_tailLower_sum :
    ∀ j,
      countMean j ≤
        ∑ r ∈ indexSet j, tailLower j r
  pairUpper_sum_le_countRawSecond :
    ∀ j,
      (∑ r ∈ indexSet j, ∑ s ∈ indexSet j, pairUpper j r s)
        ≤ countRawSecond j
  tailLower_le_prob :
    ∀ j r, r ∈ indexSet j →
      tailLower j r ≤
        mu.real
          (endpointAbsPairSuccessEvent
            (fun N omega => normSum omega N) (M j) (a j r) (b j r))
  pair_prob_le_pairUpper :
    ∀ j r s, r ∈ indexSet j → s ∈ indexSet j →
      mu.real (endpointAbsPairScreenJointSuccessEvent M a b j r s)
        ≤ pairUpper j r s





structure EndpointSeparationAbsScreenUniformTailProbabilityCertificate where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  M : ℕ → ℝ
  indexSet : ℕ → Finset ℕ
  a : ℕ → ℕ → ℕ
  b : ℕ → ℕ → ℕ
  beta : ℕ → ℝ
  tailUpper : ℕ → ℝ
  pairUpper : ℕ → ℝ
  countMean : ℕ → ℝ
  countRawSecond : ℕ → ℝ
  lo_tendsto_atTop : Tendsto lo atTop atTop
  M_tendsto_atTop : Tendsto M atTop atTop
  countMean_pos : ∀ j, 0 < countMean j
  fail_summable :
    (∑' j, ENNReal.ofReal (4 * (4 * countRawSecond j) / countMean j ^ 2)) ≠ ⊤
  endpoints_in_block :
    ∀ j r, r ∈ indexSet j →
      a j r ∈ Finset.Icc (lo j) (hi j) ∧
        b j r ∈ Finset.Icc (lo j) (hi j)
  countMean_le_beta_sum :
    ∀ j,
      countMean j ≤
        ∑ _r ∈ indexSet j, beta j
  pairBudget_le_countRawSecond :
    ∀ j,
      (∑ r ∈ indexSet j, ∑ s ∈ indexSet j,
        if r = s then tailUpper j else pairUpper j)
        ≤ countRawSecond j
  beta_le_tail_prob :
    ∀ j r, r ∈ indexSet j →
      beta j ≤
        mu.real
          (endpointAbsPairSuccessEvent
            (fun N omega => normSum omega N) (M j) (a j r) (b j r))
  tail_prob_le_tailUpper :
    ∀ j r, r ∈ indexSet j →
      mu.real
          (endpointAbsPairSuccessEvent
            (fun N omega => normSum omega N) (M j) (a j r) (b j r))
        ≤ tailUpper j
  offdiag_pair_prob_le_pairUpper :
    ∀ j r s, r ∈ indexSet j → s ∈ indexSet j → r ≠ s →
      mu.real (endpointAbsPairScreenJointSuccessEvent M a b j r s)
        ≤ pairUpper j



noncomputable def endpointSeparationAbsScreenTailProbabilityCertificate_of_uniform
    (h : EndpointSeparationAbsScreenUniformTailProbabilityCertificate) :
    EndpointSeparationAbsScreenTailProbabilityCertificate where
  lo := h.lo
  hi := h.hi
  M := h.M
  indexSet := h.indexSet
  a := h.a
  b := h.b
  tailLower := fun j _r => h.beta j
  pairUpper := fun j r s => if r = s then h.tailUpper j else h.pairUpper j
  countMean := h.countMean
  countRawSecond := h.countRawSecond
  lo_tendsto_atTop := h.lo_tendsto_atTop
  M_tendsto_atTop := h.M_tendsto_atTop
  countMean_pos := h.countMean_pos
  fail_summable := h.fail_summable
  endpoints_in_block := h.endpoints_in_block
  countMean_le_tailLower_sum := h.countMean_le_beta_sum
  pairUpper_sum_le_countRawSecond := h.pairBudget_le_countRawSecond
  tailLower_le_prob := h.beta_le_tail_prob
  pair_prob_le_pairUpper := by
    intro j r s hr hs
    by_cases hrs : r = s
    · subst s
      have hsubset :
          endpointAbsPairScreenJointSuccessEvent h.M h.a h.b j r r ⊆
            endpointAbsPairSuccessEvent
              (fun N omega => normSum omega N) (h.M j) (h.a j r) (h.b j r) := by
        intro omega homega
        exact homega.1
      have hdiag :
          mu.real (endpointAbsPairScreenJointSuccessEvent h.M h.a h.b j r r)
            ≤
          mu.real
            (endpointAbsPairSuccessEvent
              (fun N omega => normSum omega N) (h.M j) (h.a j r) (h.b j r)) :=
        measureReal_mono hsubset
      simpa using (hdiag.trans (h.tail_prob_le_tailUpper j r hr))
    · simpa [hrs] using h.offdiag_pair_prob_le_pairUpper j r s hr hs hrs



structure EndpointSeparationAbsScreenUniformRealBudgetCertificate where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  M : ℕ → ℝ
  indexSet : ℕ → Finset ℕ
  a : ℕ → ℕ → ℕ
  b : ℕ → ℕ → ℕ
  beta : ℕ → ℝ
  tailUpper : ℕ → ℝ
  pairUpper : ℕ → ℝ
  countMean : ℕ → ℝ
  countRawSecond : ℕ → ℝ
  failBound : ℕ → ℝ
  lo_tendsto_atTop : Tendsto lo atTop atTop
  M_tendsto_atTop : Tendsto M atTop atTop
  countMean_pos : ∀ j, 0 < countMean j
  failBound_summable : Summable failBound
  failBudget_le_failBound :
    ∀ j, 4 * (4 * countRawSecond j) / countMean j ^ 2 ≤ failBound j
  endpoints_in_block :
    ∀ j r, r ∈ indexSet j →
      a j r ∈ Finset.Icc (lo j) (hi j) ∧
        b j r ∈ Finset.Icc (lo j) (hi j)
  countMean_le_beta_sum :
    ∀ j,
      countMean j ≤
        ∑ _r ∈ indexSet j, beta j
  pairBudget_le_countRawSecond :
    ∀ j,
      (∑ r ∈ indexSet j, ∑ s ∈ indexSet j,
        if r = s then tailUpper j else pairUpper j)
        ≤ countRawSecond j
  beta_le_tail_prob :
    ∀ j r, r ∈ indexSet j →
      beta j ≤
        mu.real
          (endpointAbsPairSuccessEvent
            (fun N omega => normSum omega N) (M j) (a j r) (b j r))
  tail_prob_le_tailUpper :
    ∀ j r, r ∈ indexSet j →
      mu.real
          (endpointAbsPairSuccessEvent
            (fun N omega => normSum omega N) (M j) (a j r) (b j r))
        ≤ tailUpper j
  offdiag_pair_prob_le_pairUpper :
    ∀ j r s, r ∈ indexSet j → s ∈ indexSet j → r ≠ s →
      mu.real (endpointAbsPairScreenJointSuccessEvent M a b j r s)
        ≤ pairUpper j



noncomputable def endpointSeparationAbsScreenUniformTailProbabilityCertificate_of_realBudget
    (h : EndpointSeparationAbsScreenUniformRealBudgetCertificate) :
    EndpointSeparationAbsScreenUniformTailProbabilityCertificate where
  lo := h.lo
  hi := h.hi
  M := h.M
  indexSet := h.indexSet
  a := h.a
  b := h.b
  beta := h.beta
  tailUpper := h.tailUpper
  pairUpper := h.pairUpper
  countMean := h.countMean
  countRawSecond := h.countRawSecond
  lo_tendsto_atTop := h.lo_tendsto_atTop
  M_tendsto_atTop := h.M_tendsto_atTop
  countMean_pos := h.countMean_pos
  fail_summable := by
    have hle :
        (∑' j,
            ENNReal.ofReal
              (4 * (4 * h.countRawSecond j) / h.countMean j ^ 2))
          ≤ ∑' j, ENNReal.ofReal (h.failBound j) := by
      exact ENNReal.tsum_le_tsum fun j =>
        ENNReal.ofReal_le_ofReal (h.failBudget_le_failBound j)
    exact ne_top_of_le_ne_top h.failBound_summable.tsum_ofReal_ne_top hle
  endpoints_in_block := h.endpoints_in_block
  countMean_le_beta_sum := h.countMean_le_beta_sum
  pairBudget_le_countRawSecond := h.pairBudget_le_countRawSecond
  beta_le_tail_prob := h.beta_le_tail_prob
  tail_prob_le_tailUpper := h.tail_prob_le_tailUpper
  offdiag_pair_prob_le_pairUpper := h.offdiag_pair_prob_le_pairUpper






structure EndpointSeparationAbsScreenCardinalityTailProbabilityCertificate where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  M : ℕ → ℝ
  indexSet : ℕ → Finset ℕ
  a : ℕ → ℕ → ℕ
  b : ℕ → ℕ → ℕ
  beta : ℕ → ℝ
  pairEnvelope : ℕ → ℝ
  countMean : ℕ → ℝ
  countRawSecond : ℕ → ℝ
  lo_tendsto_atTop : Tendsto lo atTop atTop
  M_tendsto_atTop : Tendsto M atTop atTop
  countMean_pos : ∀ j, 0 < countMean j
  fail_summable :
    (∑' j, ENNReal.ofReal (4 * (4 * countRawSecond j) / countMean j ^ 2)) ≠ ⊤
  endpoints_in_block :
    ∀ j r, r ∈ indexSet j →
      a j r ∈ Finset.Icc (lo j) (hi j) ∧
        b j r ∈ Finset.Icc (lo j) (hi j)
  countMean_le_card_beta :
    ∀ j, countMean j ≤ ((indexSet j).card : ℝ) * beta j
  pairEnvelopeBudget_le_countRawSecond :
    ∀ j, ((indexSet j).card : ℝ) ^ 2 * pairEnvelope j ≤ countRawSecond j
  beta_le_tail_prob :
    ∀ j r, r ∈ indexSet j →
      beta j ≤
        mu.real
          (endpointAbsPairSuccessEvent
            (fun N omega => normSum omega N) (M j) (a j r) (b j r))
  tail_prob_le_pairEnvelope :
    ∀ j r, r ∈ indexSet j →
      mu.real
          (endpointAbsPairSuccessEvent
            (fun N omega => normSum omega N) (M j) (a j r) (b j r))
        ≤ pairEnvelope j
  offdiag_pair_prob_le_pairEnvelope :
    ∀ j r s, r ∈ indexSet j → s ∈ indexSet j → r ≠ s →
      mu.real (endpointAbsPairScreenJointSuccessEvent M a b j r s)
        ≤ pairEnvelope j



noncomputable def endpointSeparationAbsScreenUniformTailProbabilityCertificate_of_cardinality
    (h : EndpointSeparationAbsScreenCardinalityTailProbabilityCertificate) :
    EndpointSeparationAbsScreenUniformTailProbabilityCertificate where
  lo := h.lo
  hi := h.hi
  M := h.M
  indexSet := h.indexSet
  a := h.a
  b := h.b
  beta := h.beta
  tailUpper := h.pairEnvelope
  pairUpper := h.pairEnvelope
  countMean := h.countMean
  countRawSecond := h.countRawSecond
  lo_tendsto_atTop := h.lo_tendsto_atTop
  M_tendsto_atTop := h.M_tendsto_atTop
  countMean_pos := h.countMean_pos
  fail_summable := h.fail_summable
  endpoints_in_block := h.endpoints_in_block
  countMean_le_beta_sum := by
    intro j
    calc
      h.countMean j
          ≤ ((h.indexSet j).card : ℝ) * h.beta j := h.countMean_le_card_beta j
      _ = ∑ _r ∈ h.indexSet j, h.beta j := by
            simp [Finset.sum_const, nsmul_eq_mul]
  pairBudget_le_countRawSecond := by
    intro j
    calc
      (∑ r ∈ h.indexSet j, ∑ s ∈ h.indexSet j,
        if r = s then h.pairEnvelope j else h.pairEnvelope j)
          = ((h.indexSet j).card : ℝ) ^ 2 * h.pairEnvelope j := by
            simp [Finset.sum_const, nsmul_eq_mul, pow_two]
            ring
      _ ≤ h.countRawSecond j := h.pairEnvelopeBudget_le_countRawSecond j
  beta_le_tail_prob := h.beta_le_tail_prob
  tail_prob_le_tailUpper := h.tail_prob_le_pairEnvelope
  offdiag_pair_prob_le_pairUpper := h.offdiag_pair_prob_le_pairEnvelope



noncomputable def endpointSeparationAbsScreenCountCertificate_of_tailProbability
    (h : EndpointSeparationAbsScreenTailProbabilityCertificate) :
    EndpointSeparationAbsScreenCountCertificate where
  lo := h.lo
  hi := h.hi
  M := h.M
  indexSet := h.indexSet
  a := h.a
  b := h.b
  countMean := h.countMean
  countSecond := fun j => 4 * h.countRawSecond j
  lo_tendsto_atTop := h.lo_tendsto_atTop
  M_tendsto_atTop := h.M_tendsto_atTop
  countMean_pos := h.countMean_pos
  fail_summable := h.fail_summable
  endpoints_in_block := h.endpoints_in_block
  count_centered_second_integrable := by
    intro j
    let D : Omega → ℝ :=
      endpointAbsPairSuccessCountReal h.indexSet h.a h.b h.M j
    have hmajor_int :
        Integrable (fun omega => 2 *
          (D omega ^ 2 + (∫ omega, D omega ∂mu) ^ 2)) mu := by
      exact ((integrable_endpointAbsPairSuccessCountReal_sq
        h.indexSet h.a h.b h.M j).add
        (integrable_const ((∫ omega, D omega ∂mu) ^ 2))).const_mul 2
    refine Integrable.mono' hmajor_int ?_ ?_
    · have hcenter_ae :=
        (((integrable_endpointAbsPairSuccessCountReal
          h.indexSet h.a h.b h.M j).sub
          (integrable_const (∫ omega, D omega ∂mu))).aemeasurable.pow_const 2)
      exact hcenter_ae.aestronglyMeasurable
    · filter_upwards [] with omega
      rw [Real.norm_eq_abs,
        abs_of_nonneg
          (by positivity : 0 ≤ (D omega - ∫ omega, D omega ∂mu) ^ 2)]
      nlinarith [sq_nonneg (D omega - ∫ omega, D omega ∂mu),
        sq_nonneg (D omega + ∫ omega, D omega ∂mu)]
  count_mean_lower := by
    intro j
    calc
      h.countMean j
          ≤ ∑ r ∈ h.indexSet j, h.tailLower j r :=
            h.countMean_le_tailLower_sum j
      _ ≤
          ∑ r ∈ h.indexSet j,
            mu.real
              (endpointAbsPairSuccessEvent
                (fun N omega => normSum omega N) (h.M j) (h.a j r) (h.b j r)) := by
            refine Finset.sum_le_sum fun r hr => ?_
            exact h.tailLower_le_prob j r hr
      _ =
          ∫ omega,
            endpointAbsPairSuccessCountReal h.indexSet h.a h.b h.M j omega ∂mu := by
            exact
              (integral_endpointAbsPairSuccessCountReal
                h.indexSet h.a h.b h.M j).symm
  count_centered_second_upper := by
    intro j
    let D : Omega → ℝ :=
      endpointAbsPairSuccessCountReal h.indexSet h.a h.b h.M j
    calc
      (∫ omega, (D omega - ∫ omega', D omega' ∂mu) ^ 2 ∂mu)
          ≤ 4 * ∫ omega, D omega ^ 2 ∂mu :=
            centered_second_le_four_raw_second
              (D := D)
              (integrable_endpointAbsPairSuccessCountReal h.indexSet h.a h.b h.M j)
              (integrable_endpointAbsPairSuccessCountReal_sq
                h.indexSet h.a h.b h.M j)
      _ ≤
          4 *
            (∑ r ∈ h.indexSet j, ∑ s ∈ h.indexSet j,
              mu.real (endpointAbsPairScreenJointSuccessEvent h.M h.a h.b j r s)) := by
            rw [integral_endpointAbsPairSuccessCountReal_sq h.indexSet h.a h.b h.M j]
      _ ≤ 4 * (∑ r ∈ h.indexSet j, ∑ s ∈ h.indexSet j,
            h.pairUpper j r s) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 4)
            refine Finset.sum_le_sum fun r hr => ?_
            refine Finset.sum_le_sum fun s hs => ?_
            exact h.pair_prob_le_pairUpper j r s hr hs
      _ ≤ 4 * h.countRawSecond j := by
            exact mul_le_mul_of_nonneg_left
              (h.pairUpper_sum_le_countRawSecond j) (by norm_num : (0 : ℝ) ≤ 4)



noncomputable def endpointSeparationAbsScreenCertificate_of_tailProbability
    (h : EndpointSeparationAbsScreenTailProbabilityCertificate) :
    EndpointSeparationAbsScreenCertificate :=
  endpointSeparationAbsScreenCertificate_of_count
    (endpointSeparationAbsScreenCountCertificate_of_tailProbability h)



noncomputable def endpointSeparationAbsScreenCertificate_of_uniformTailProbability
    (h : EndpointSeparationAbsScreenUniformTailProbabilityCertificate) :
    EndpointSeparationAbsScreenCertificate :=
  endpointSeparationAbsScreenCertificate_of_tailProbability
    (endpointSeparationAbsScreenTailProbabilityCertificate_of_uniform h)







structure EndpointSeparationAbsScreenTailProbabilityFiniteFreshWalkRealBudgetCertificate
    where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  M : ℕ → ℝ
  indexSet : ℕ → Finset ℕ
  a : ℕ → ℕ → ℕ
  b : ℕ → ℕ → ℕ
  tailLower : ℕ → ℕ → ℝ
  pairUpper : ℕ → ℕ → ℕ → ℝ
  countMean : ℕ → ℝ
  countRawSecond : ℕ → ℝ
  failBound : ℕ → ℝ
  lambda : ℕ → ℕ → ℝ
  T : ℕ → ℕ → ℝ
  U : ℕ → ℕ → ℝ
  eps : ℕ → ℕ → ℝ
  A : ℕ → ℕ → Omega → ℝ
  R : ℕ → ℕ → Omega → ℝ
  freshSet : ℕ → ℕ → Finset ℕ
  coeff : ℕ → ℕ → ℕ → ℝ
  second : ℕ → ℕ → ℝ
  lo_tendsto_atTop : Tendsto lo atTop atTop
  M_tendsto_atTop : Tendsto M atTop atTop
  countMean_pos : ∀ j, 0 < countMean j
  failBound_summable : Summable failBound
  failBudget_le_failBound :
    ∀ j, 4 * (4 * countRawSecond j) / countMean j ^ 2 ≤ failBound j
  endpoints_in_block :
    ∀ j r, r ∈ indexSet j →
      a j r ∈ Finset.Icc (lo j) (hi j) ∧
        b j r ∈ Finset.Icc (lo j) (hi j)
  countMean_le_tailLower_sum :
    ∀ j, countMean j ≤ ∑ r ∈ indexSet j, tailLower j r
  pairUpper_sum_le_countRawSecond :
    ∀ j,
      (∑ r ∈ indexSet j, ∑ s ∈ indexSet j, pairUpper j r s)
        ≤ countRawSecond j
  tailLower_le_freshLower :
    ∀ j r, r ∈ indexSet j →
      tailLower j r ≤ (1 : ℝ) / 24 - second j r / eps j r ^ 2
  variance_pos :
    ∀ j r, r ∈ indexSet j →
      0 < ∑ p ∈ freshSet j r, coeff j r p ^ 2
  eps_pos :
    ∀ j r, r ∈ indexSet j → 0 < eps j r
  decomp :
    ∀ j r, r ∈ indexSet j →
      ∀ omega,
        endpointSeparationValue
            (fun N omega => normSum omega N) (lambda j r) (a j r) (b j r) omega =
          A j r omega + epsLinearForm (freshSet j r) (coeff j r) omega +
            R j r omega
  separation_threshold :
    ∀ j r, r ∈ indexSet j → T j r ≤ U j r - eps j r
  endpoint_screen :
    ∀ j r, r ∈ indexSet j → (1 + |lambda j r|) * M j < T j r
  background_invariant :
    ∀ j r, r ∈ indexSet j →
      ∀ omega, A j r (freshSignFlip (freshSet j r) omega) = A j r omega
  fresh_threshold_sq :
    ∀ j r, r ∈ indexSet j →
      U j r ^ 2 ≤ (∑ p ∈ freshSet j r, coeff j r p ^ 2) / 2
  remainder_sq_integrable :
    ∀ j r, r ∈ indexSet j →
      Integrable (fun omega => (R j r omega) ^ 2) mu
  remainder_second_le :
    ∀ j r, r ∈ indexSet j →
      (∫ omega, (R j r omega) ^ 2 ∂mu) ≤ second j r
  pair_prob_le_pairUpper :
    ∀ j r s, r ∈ indexSet j → s ∈ indexSet j →
      mu.real (endpointAbsPairScreenJointSuccessEvent M a b j r s)
        ≤ pairUpper j r s



noncomputable def
    endpointSeparationAbsScreenTailProbabilityCertificate_of_finiteFreshWalkRealBudget
    (h :
      EndpointSeparationAbsScreenTailProbabilityFiniteFreshWalkRealBudgetCertificate) :
    EndpointSeparationAbsScreenTailProbabilityCertificate where
  lo := h.lo
  hi := h.hi
  M := h.M
  indexSet := h.indexSet
  a := h.a
  b := h.b
  tailLower := h.tailLower
  pairUpper := h.pairUpper
  countMean := h.countMean
  countRawSecond := h.countRawSecond
  lo_tendsto_atTop := h.lo_tendsto_atTop
  M_tendsto_atTop := h.M_tendsto_atTop
  countMean_pos := h.countMean_pos
  fail_summable := by
    have hle :
        (∑' j,
            ENNReal.ofReal
              (4 * (4 * h.countRawSecond j) / h.countMean j ^ 2))
          ≤ ∑' j, ENNReal.ofReal (h.failBound j) := by
      exact ENNReal.tsum_le_tsum fun j =>
        ENNReal.ofReal_le_ofReal (h.failBudget_le_failBound j)
    exact ne_top_of_le_ne_top h.failBound_summable.tsum_ofReal_ne_top hle
  endpoints_in_block := h.endpoints_in_block
  countMean_le_tailLower_sum := h.countMean_le_tailLower_sum
  pairUpper_sum_le_countRawSecond := h.pairUpper_sum_le_countRawSecond
  tailLower_le_prob := by
    intro j r hr
    calc
      h.tailLower j r
          ≤ (1 : ℝ) / 24 - h.second j r / h.eps j r ^ 2 :=
            h.tailLower_le_freshLower j r hr
      _ ≤
          mu.real
            (endpointAbsPairSuccessEvent
              (fun N omega => normSum omega N) (h.M j) (h.a j r) (h.b j r)) :=
            measureReal_endpointAbsPairSuccess_lower_of_epsLinearForm_of_freshSignFlip
              (fun N omega => normSum omega N) (h.lambda j r) (h.M j)
              (h.T j r) (h.U j r) (h.eps j r) (h.a j r) (h.b j r)
              (h.A j r) (h.R j r) (h.freshSet j r) (h.coeff j r)
              (h.second j r) (h.variance_pos j r hr) (h.eps_pos j r hr)
              (h.decomp j r hr) (h.separation_threshold j r hr)
              (h.endpoint_screen j r hr) (h.background_invariant j r hr)
              (h.fresh_threshold_sq j r hr) (h.remainder_sq_integrable j r hr)
              (h.remainder_second_le j r hr)
  pair_prob_le_pairUpper := h.pair_prob_le_pairUpper



noncomputable def endpointSeparationAbsScreenCertificate_of_finiteFreshWalkTailRealBudget
    (h :
      EndpointSeparationAbsScreenTailProbabilityFiniteFreshWalkRealBudgetCertificate) :
    EndpointSeparationAbsScreenCertificate :=
  endpointSeparationAbsScreenCertificate_of_tailProbability
    (endpointSeparationAbsScreenTailProbabilityCertificate_of_finiteFreshWalkRealBudget h)




structure
    EndpointSeparationAbsScreenTailProbabilityFiniteFreshWalkZeroRemainderRealBudgetCertificate
    where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  M : ℕ → ℝ
  indexSet : ℕ → Finset ℕ
  a : ℕ → ℕ → ℕ
  b : ℕ → ℕ → ℕ
  tailLower : ℕ → ℕ → ℝ
  pairUpper : ℕ → ℕ → ℕ → ℝ
  countMean : ℕ → ℝ
  countRawSecond : ℕ → ℝ
  failBound : ℕ → ℝ
  lambda : ℕ → ℕ → ℝ
  T : ℕ → ℕ → ℝ
  U : ℕ → ℕ → ℝ
  A : ℕ → ℕ → Omega → ℝ
  freshSet : ℕ → ℕ → Finset ℕ
  coeff : ℕ → ℕ → ℕ → ℝ
  lo_tendsto_atTop : Tendsto lo atTop atTop
  M_tendsto_atTop : Tendsto M atTop atTop
  countMean_pos : ∀ j, 0 < countMean j
  failBound_summable : Summable failBound
  failBudget_le_failBound :
    ∀ j, 4 * (4 * countRawSecond j) / countMean j ^ 2 ≤ failBound j
  endpoints_in_block :
    ∀ j r, r ∈ indexSet j →
      a j r ∈ Finset.Icc (lo j) (hi j) ∧
        b j r ∈ Finset.Icc (lo j) (hi j)
  countMean_le_tailLower_sum :
    ∀ j, countMean j ≤ ∑ r ∈ indexSet j, tailLower j r
  pairUpper_sum_le_countRawSecond :
    ∀ j,
      (∑ r ∈ indexSet j, ∑ s ∈ indexSet j, pairUpper j r s)
        ≤ countRawSecond j
  tailLower_le_one_over_twenty_four :
    ∀ j r, r ∈ indexSet j → tailLower j r ≤ (1 : ℝ) / 24
  variance_pos :
    ∀ j r, r ∈ indexSet j →
      0 < ∑ p ∈ freshSet j r, coeff j r p ^ 2
  decomp :
    ∀ j r, r ∈ indexSet j →
      ∀ omega,
        endpointSeparationValue
            (fun N omega => normSum omega N) (lambda j r) (a j r) (b j r) omega =
          A j r omega + epsLinearForm (freshSet j r) (coeff j r) omega
  separation_threshold :
    ∀ j r, r ∈ indexSet j → T j r ≤ U j r
  endpoint_screen :
    ∀ j r, r ∈ indexSet j → (1 + |lambda j r|) * M j < T j r
  background_invariant :
    ∀ j r, r ∈ indexSet j →
      ∀ omega, A j r (freshSignFlip (freshSet j r) omega) = A j r omega
  fresh_threshold_sq :
    ∀ j r, r ∈ indexSet j →
      U j r ^ 2 ≤ (∑ p ∈ freshSet j r, coeff j r p ^ 2) / 2
  pair_prob_le_pairUpper :
    ∀ j r s, r ∈ indexSet j → s ∈ indexSet j →
      mu.real (endpointAbsPairScreenJointSuccessEvent M a b j r s)
        ≤ pairUpper j r s



noncomputable def
    endpointSeparationAbsScreenTailProbabilityCertificate_of_finiteWalkZeroRemainder
    (h :
      EndpointSeparationAbsScreenTailProbabilityFiniteFreshWalkZeroRemainderRealBudgetCertificate) :
    EndpointSeparationAbsScreenTailProbabilityCertificate where
  lo := h.lo
  hi := h.hi
  M := h.M
  indexSet := h.indexSet
  a := h.a
  b := h.b
  tailLower := h.tailLower
  pairUpper := h.pairUpper
  countMean := h.countMean
  countRawSecond := h.countRawSecond
  lo_tendsto_atTop := h.lo_tendsto_atTop
  M_tendsto_atTop := h.M_tendsto_atTop
  countMean_pos := h.countMean_pos
  fail_summable := by
    have hle :
        (∑' j,
            ENNReal.ofReal
              (4 * (4 * h.countRawSecond j) / h.countMean j ^ 2))
          ≤ ∑' j, ENNReal.ofReal (h.failBound j) := by
      exact ENNReal.tsum_le_tsum fun j =>
        ENNReal.ofReal_le_ofReal (h.failBudget_le_failBound j)
    exact ne_top_of_le_ne_top h.failBound_summable.tsum_ofReal_ne_top hle
  endpoints_in_block := h.endpoints_in_block
  countMean_le_tailLower_sum := h.countMean_le_tailLower_sum
  pairUpper_sum_le_countRawSecond := h.pairUpper_sum_le_countRawSecond
  tailLower_le_prob := by
    intro j r hr
    let cert : EndpointSeparationFiniteFreshWalkZeroRemainderCertificate := {
      X := fun N omega => normSum omega N
      lambda := h.lambda j r
      M := h.M j
      T := h.T j r
      U := h.U j r
      a := h.a j r
      b := h.b j r
      A := h.A j r
      freshSet := h.freshSet j r
      coeff := h.coeff j r
      variance_pos := h.variance_pos j r hr
      decomp := h.decomp j r hr
      separation_threshold := h.separation_threshold j r hr
      endpoint_screen := h.endpoint_screen j r hr
      background_invariant := h.background_invariant j r hr
      fresh_threshold_sq := h.fresh_threshold_sq j r hr }
    calc
      h.tailLower j r
          ≤ (1 : ℝ) / 24 := h.tailLower_le_one_over_twenty_four j r hr
      _ ≤
          mu.real
            (endpointAbsPairSuccessEvent
              (fun N omega => normSum omega N) (h.M j) (h.a j r) (h.b j r)) :=
            by simpa [cert] using cert.measureReal_endpointAbsPairSuccess_lower
  pair_prob_le_pairUpper := h.pair_prob_le_pairUpper



noncomputable def endpointSeparationAbsScreenCertificate_of_finiteWalkZeroRemainderTail
    (h :
      EndpointSeparationAbsScreenTailProbabilityFiniteFreshWalkZeroRemainderRealBudgetCertificate) :
    EndpointSeparationAbsScreenCertificate :=
  endpointSeparationAbsScreenCertificate_of_tailProbability
    (endpointSeparationAbsScreenTailProbabilityCertificate_of_finiteWalkZeroRemainder h)





noncomputable def endpointSeparationAbsScreenCertificate_of_uniformRealBudget
    (h : EndpointSeparationAbsScreenUniformRealBudgetCertificate) :
    EndpointSeparationAbsScreenCertificate :=
  endpointSeparationAbsScreenCertificate_of_uniformTailProbability
    (endpointSeparationAbsScreenUniformTailProbabilityCertificate_of_realBudget h)




noncomputable def endpointSeparationAbsScreenCertificate_of_cardinalityTailProbability
    (h : EndpointSeparationAbsScreenCardinalityTailProbabilityCertificate) :
    EndpointSeparationAbsScreenCertificate :=
  endpointSeparationAbsScreenCertificate_of_uniformTailProbability
    (endpointSeparationAbsScreenUniformTailProbabilityCertificate_of_cardinality h)





structure EndpointSeparationAbsScreenCardinalityRealBudgetCertificate where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  M : ℕ → ℝ
  indexSet : ℕ → Finset ℕ
  a : ℕ → ℕ → ℕ
  b : ℕ → ℕ → ℕ
  beta : ℕ → ℝ
  pairEnvelope : ℕ → ℝ
  countMean : ℕ → ℝ
  countRawSecond : ℕ → ℝ
  failBound : ℕ → ℝ
  lo_tendsto_atTop : Tendsto lo atTop atTop
  M_tendsto_atTop : Tendsto M atTop atTop
  countMean_pos : ∀ j, 0 < countMean j
  failBound_summable : Summable failBound
  failBudget_le_failBound :
    ∀ j, 4 * (4 * countRawSecond j) / countMean j ^ 2 ≤ failBound j
  endpoints_in_block :
    ∀ j r, r ∈ indexSet j →
      a j r ∈ Finset.Icc (lo j) (hi j) ∧
        b j r ∈ Finset.Icc (lo j) (hi j)
  countMean_le_card_beta :
    ∀ j, countMean j ≤ ((indexSet j).card : ℝ) * beta j
  pairEnvelopeBudget_le_countRawSecond :
    ∀ j, ((indexSet j).card : ℝ) ^ 2 * pairEnvelope j ≤ countRawSecond j
  beta_le_tail_prob :
    ∀ j r, r ∈ indexSet j →
      beta j ≤
        mu.real
          (endpointAbsPairSuccessEvent
            (fun N omega => normSum omega N) (M j) (a j r) (b j r))
  tail_prob_le_pairEnvelope :
    ∀ j r, r ∈ indexSet j →
      mu.real
          (endpointAbsPairSuccessEvent
            (fun N omega => normSum omega N) (M j) (a j r) (b j r))
        ≤ pairEnvelope j
  offdiag_pair_prob_le_pairEnvelope :
    ∀ j r s, r ∈ indexSet j → s ∈ indexSet j → r ≠ s →
      mu.real (endpointAbsPairScreenJointSuccessEvent M a b j r s)
        ≤ pairEnvelope j



noncomputable def endpointSeparationAbsScreenCardinalityTailProbabilityCertificate_of_realBudget
    (h : EndpointSeparationAbsScreenCardinalityRealBudgetCertificate) :
    EndpointSeparationAbsScreenCardinalityTailProbabilityCertificate where
  lo := h.lo
  hi := h.hi
  M := h.M
  indexSet := h.indexSet
  a := h.a
  b := h.b
  beta := h.beta
  pairEnvelope := h.pairEnvelope
  countMean := h.countMean
  countRawSecond := h.countRawSecond
  lo_tendsto_atTop := h.lo_tendsto_atTop
  M_tendsto_atTop := h.M_tendsto_atTop
  countMean_pos := h.countMean_pos
  fail_summable := by
    have hle :
        (∑' j,
            ENNReal.ofReal
              (4 * (4 * h.countRawSecond j) / h.countMean j ^ 2))
          ≤ ∑' j, ENNReal.ofReal (h.failBound j) := by
      exact ENNReal.tsum_le_tsum fun j =>
        ENNReal.ofReal_le_ofReal (h.failBudget_le_failBound j)
    exact ne_top_of_le_ne_top h.failBound_summable.tsum_ofReal_ne_top hle
  endpoints_in_block := h.endpoints_in_block
  countMean_le_card_beta := h.countMean_le_card_beta
  pairEnvelopeBudget_le_countRawSecond := h.pairEnvelopeBudget_le_countRawSecond
  beta_le_tail_prob := h.beta_le_tail_prob
  tail_prob_le_pairEnvelope := h.tail_prob_le_pairEnvelope
  offdiag_pair_prob_le_pairEnvelope := h.offdiag_pair_prob_le_pairEnvelope



noncomputable def endpointSeparationAbsScreenCertificate_of_cardinalityRealBudget
    (h : EndpointSeparationAbsScreenCardinalityRealBudgetCertificate) :
    EndpointSeparationAbsScreenCertificate :=
  endpointSeparationAbsScreenCertificate_of_cardinalityTailProbability
    (endpointSeparationAbsScreenCardinalityTailProbabilityCertificate_of_realBudget h)











structure EndpointSeparationAbsScreenCardinalityFiniteFreshWalkRealBudgetCertificate where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  M : ℕ → ℝ
  indexSet : ℕ → Finset ℕ
  a : ℕ → ℕ → ℕ
  b : ℕ → ℕ → ℕ
  beta : ℕ → ℝ
  pairEnvelope : ℕ → ℝ
  countMean : ℕ → ℝ
  countRawSecond : ℕ → ℝ
  failBound : ℕ → ℝ
  lambda : ℕ → ℕ → ℝ
  T : ℕ → ℕ → ℝ
  U : ℕ → ℕ → ℝ
  eps : ℕ → ℕ → ℝ
  A : ℕ → ℕ → Omega → ℝ
  R : ℕ → ℕ → Omega → ℝ
  freshSet : ℕ → ℕ → Finset ℕ
  coeff : ℕ → ℕ → ℕ → ℝ
  second : ℕ → ℕ → ℝ
  lo_tendsto_atTop : Tendsto lo atTop atTop
  M_tendsto_atTop : Tendsto M atTop atTop
  countMean_pos : ∀ j, 0 < countMean j
  failBound_summable : Summable failBound
  failBudget_le_failBound :
    ∀ j, 4 * (4 * countRawSecond j) / countMean j ^ 2 ≤ failBound j
  endpoints_in_block :
    ∀ j r, r ∈ indexSet j →
      a j r ∈ Finset.Icc (lo j) (hi j) ∧
        b j r ∈ Finset.Icc (lo j) (hi j)
  countMean_le_card_beta :
    ∀ j, countMean j ≤ ((indexSet j).card : ℝ) * beta j
  pairEnvelopeBudget_le_countRawSecond :
    ∀ j, ((indexSet j).card : ℝ) ^ 2 * pairEnvelope j ≤ countRawSecond j
  beta_le_freshLower :
    ∀ j r, r ∈ indexSet j →
      beta j ≤ (1 : ℝ) / 24 - second j r / eps j r ^ 2
  variance_pos :
    ∀ j r, r ∈ indexSet j →
      0 < ∑ p ∈ freshSet j r, coeff j r p ^ 2
  eps_pos :
    ∀ j r, r ∈ indexSet j → 0 < eps j r
  decomp :
    ∀ j r, r ∈ indexSet j →
      ∀ omega,
        endpointSeparationValue
            (fun N omega => normSum omega N) (lambda j r) (a j r) (b j r) omega =
          A j r omega + epsLinearForm (freshSet j r) (coeff j r) omega +
            R j r omega
  separation_threshold :
    ∀ j r, r ∈ indexSet j → T j r ≤ U j r - eps j r
  endpoint_screen :
    ∀ j r, r ∈ indexSet j → (1 + |lambda j r|) * M j < T j r
  background_invariant :
    ∀ j r, r ∈ indexSet j →
      ∀ omega, A j r (freshSignFlip (freshSet j r) omega) = A j r omega
  fresh_threshold_sq :
    ∀ j r, r ∈ indexSet j →
      U j r ^ 2 ≤ (∑ p ∈ freshSet j r, coeff j r p ^ 2) / 2
  remainder_sq_integrable :
    ∀ j r, r ∈ indexSet j →
      Integrable (fun omega => (R j r omega) ^ 2) mu
  remainder_second_le :
    ∀ j r, r ∈ indexSet j →
      (∫ omega, (R j r omega) ^ 2 ∂mu) ≤ second j r
  tail_prob_le_pairEnvelope :
    ∀ j r, r ∈ indexSet j →
      mu.real
          (endpointAbsPairSuccessEvent
            (fun N omega => normSum omega N) (M j) (a j r) (b j r))
        ≤ pairEnvelope j
  offdiag_pair_prob_le_pairEnvelope :
    ∀ j r s, r ∈ indexSet j → s ∈ indexSet j → r ≠ s →
      mu.real (endpointAbsPairScreenJointSuccessEvent M a b j r s)
        ≤ pairEnvelope j




noncomputable def endpointSeparationAbsScreenCardinalityRealBudgetCertificate_of_finiteFreshWalk
    (h : EndpointSeparationAbsScreenCardinalityFiniteFreshWalkRealBudgetCertificate) :
    EndpointSeparationAbsScreenCardinalityRealBudgetCertificate where
  lo := h.lo
  hi := h.hi
  M := h.M
  indexSet := h.indexSet
  a := h.a
  b := h.b
  beta := h.beta
  pairEnvelope := h.pairEnvelope
  countMean := h.countMean
  countRawSecond := h.countRawSecond
  failBound := h.failBound
  lo_tendsto_atTop := h.lo_tendsto_atTop
  M_tendsto_atTop := h.M_tendsto_atTop
  countMean_pos := h.countMean_pos
  failBound_summable := h.failBound_summable
  failBudget_le_failBound := h.failBudget_le_failBound
  endpoints_in_block := h.endpoints_in_block
  countMean_le_card_beta := h.countMean_le_card_beta
  pairEnvelopeBudget_le_countRawSecond := h.pairEnvelopeBudget_le_countRawSecond
  beta_le_tail_prob := by
    intro j r hr
    calc
      h.beta j
          ≤ (1 : ℝ) / 24 - h.second j r / h.eps j r ^ 2 :=
            h.beta_le_freshLower j r hr
      _ ≤
          mu.real
            (endpointAbsPairSuccessEvent
              (fun N omega => normSum omega N) (h.M j) (h.a j r) (h.b j r)) :=
            measureReal_endpointAbsPairSuccess_lower_of_epsLinearForm_of_freshSignFlip
              (fun N omega => normSum omega N) (h.lambda j r) (h.M j)
              (h.T j r) (h.U j r) (h.eps j r) (h.a j r) (h.b j r)
              (h.A j r) (h.R j r) (h.freshSet j r) (h.coeff j r)
              (h.second j r) (h.variance_pos j r hr) (h.eps_pos j r hr)
              (h.decomp j r hr) (h.separation_threshold j r hr)
              (h.endpoint_screen j r hr) (h.background_invariant j r hr)
              (h.fresh_threshold_sq j r hr) (h.remainder_sq_integrable j r hr)
              (h.remainder_second_le j r hr)
  tail_prob_le_pairEnvelope := h.tail_prob_le_pairEnvelope
  offdiag_pair_prob_le_pairEnvelope := h.offdiag_pair_prob_le_pairEnvelope



noncomputable def endpointSeparationAbsScreenCertificate_of_finiteFreshWalkCardinalityRealBudget
    (h : EndpointSeparationAbsScreenCardinalityFiniteFreshWalkRealBudgetCertificate) :
    EndpointSeparationAbsScreenCertificate :=
  endpointSeparationAbsScreenCertificate_of_cardinalityRealBudget
    (endpointSeparationAbsScreenCardinalityRealBudgetCertificate_of_finiteFreshWalk h)










structure EndpointSeparationAbsScreenCardinalityFiniteFreshWalkZeroRemainderRealBudgetCertificate
    where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  M : ℕ → ℝ
  indexSet : ℕ → Finset ℕ
  a : ℕ → ℕ → ℕ
  b : ℕ → ℕ → ℕ
  beta : ℕ → ℝ
  pairEnvelope : ℕ → ℝ
  countMean : ℕ → ℝ
  countRawSecond : ℕ → ℝ
  failBound : ℕ → ℝ
  lambda : ℕ → ℕ → ℝ
  T : ℕ → ℕ → ℝ
  U : ℕ → ℕ → ℝ
  A : ℕ → ℕ → Omega → ℝ
  freshSet : ℕ → ℕ → Finset ℕ
  coeff : ℕ → ℕ → ℕ → ℝ
  lo_tendsto_atTop : Tendsto lo atTop atTop
  M_tendsto_atTop : Tendsto M atTop atTop
  countMean_pos : ∀ j, 0 < countMean j
  failBound_summable : Summable failBound
  failBudget_le_failBound :
    ∀ j, 4 * (4 * countRawSecond j) / countMean j ^ 2 ≤ failBound j
  endpoints_in_block :
    ∀ j r, r ∈ indexSet j →
      a j r ∈ Finset.Icc (lo j) (hi j) ∧
        b j r ∈ Finset.Icc (lo j) (hi j)
  countMean_le_card_beta :
    ∀ j, countMean j ≤ ((indexSet j).card : ℝ) * beta j
  pairEnvelopeBudget_le_countRawSecond :
    ∀ j, ((indexSet j).card : ℝ) ^ 2 * pairEnvelope j ≤ countRawSecond j
  beta_le_one_over_twenty_four :
    ∀ j r, r ∈ indexSet j → beta j ≤ (1 : ℝ) / 24
  variance_pos :
    ∀ j r, r ∈ indexSet j →
      0 < ∑ p ∈ freshSet j r, coeff j r p ^ 2
  decomp :
    ∀ j r, r ∈ indexSet j →
      ∀ omega,
        endpointSeparationValue
            (fun N omega => normSum omega N) (lambda j r) (a j r) (b j r) omega =
          A j r omega + epsLinearForm (freshSet j r) (coeff j r) omega
  separation_threshold :
    ∀ j r, r ∈ indexSet j → T j r ≤ U j r
  endpoint_screen :
    ∀ j r, r ∈ indexSet j → (1 + |lambda j r|) * M j < T j r
  background_invariant :
    ∀ j r, r ∈ indexSet j →
      ∀ omega, A j r (freshSignFlip (freshSet j r) omega) = A j r omega
  fresh_threshold_sq :
    ∀ j r, r ∈ indexSet j →
      U j r ^ 2 ≤ (∑ p ∈ freshSet j r, coeff j r p ^ 2) / 2
  tail_prob_le_pairEnvelope :
    ∀ j r, r ∈ indexSet j →
      mu.real
          (endpointAbsPairSuccessEvent
            (fun N omega => normSum omega N) (M j) (a j r) (b j r))
        ≤ pairEnvelope j
  offdiag_pair_prob_le_pairEnvelope :
    ∀ j r s, r ∈ indexSet j → s ∈ indexSet j → r ≠ s →
      mu.real (endpointAbsPairScreenJointSuccessEvent M a b j r s)
        ≤ pairEnvelope j




noncomputable def
    endpointSeparationAbsScreenCardinalityRealBudgetCertificate_of_finiteFreshWalkZeroRemainder
    (h : EndpointSeparationAbsScreenCardinalityFiniteFreshWalkZeroRemainderRealBudgetCertificate) :
    EndpointSeparationAbsScreenCardinalityRealBudgetCertificate where
  lo := h.lo
  hi := h.hi
  M := h.M
  indexSet := h.indexSet
  a := h.a
  b := h.b
  beta := h.beta
  pairEnvelope := h.pairEnvelope
  countMean := h.countMean
  countRawSecond := h.countRawSecond
  failBound := h.failBound
  lo_tendsto_atTop := h.lo_tendsto_atTop
  M_tendsto_atTop := h.M_tendsto_atTop
  countMean_pos := h.countMean_pos
  failBound_summable := h.failBound_summable
  failBudget_le_failBound := h.failBudget_le_failBound
  endpoints_in_block := h.endpoints_in_block
  countMean_le_card_beta := h.countMean_le_card_beta
  pairEnvelopeBudget_le_countRawSecond := h.pairEnvelopeBudget_le_countRawSecond
  beta_le_tail_prob := by
    intro j r hr
    let cert : EndpointSeparationFiniteFreshWalkZeroRemainderCertificate := {
      X := fun N omega => normSum omega N
      lambda := h.lambda j r
      M := h.M j
      T := h.T j r
      U := h.U j r
      a := h.a j r
      b := h.b j r
      A := h.A j r
      freshSet := h.freshSet j r
      coeff := h.coeff j r
      variance_pos := h.variance_pos j r hr
      decomp := h.decomp j r hr
      separation_threshold := h.separation_threshold j r hr
      endpoint_screen := h.endpoint_screen j r hr
      background_invariant := h.background_invariant j r hr
      fresh_threshold_sq := h.fresh_threshold_sq j r hr }
    calc
      h.beta j
          ≤ (1 : ℝ) / 24 := h.beta_le_one_over_twenty_four j r hr
      _ ≤
          mu.real
            (endpointAbsPairSuccessEvent
              (fun N omega => normSum omega N) (h.M j) (h.a j r) (h.b j r)) :=
            by simpa [cert] using cert.measureReal_endpointAbsPairSuccess_lower
  tail_prob_le_pairEnvelope := h.tail_prob_le_pairEnvelope
  offdiag_pair_prob_le_pairEnvelope := h.offdiag_pair_prob_le_pairEnvelope



noncomputable def
    endpointSeparationAbsScreenCertificate_of_finiteFreshWalkZeroRemainderCardinalityRealBudget
    (h : EndpointSeparationAbsScreenCardinalityFiniteFreshWalkZeroRemainderRealBudgetCertificate) :
    EndpointSeparationAbsScreenCertificate :=
  endpointSeparationAbsScreenCertificate_of_cardinalityRealBudget
    (endpointSeparationAbsScreenCardinalityRealBudgetCertificate_of_finiteFreshWalkZeroRemainder h)









structure EndpointSeparationAbsScreenUniformFiniteFreshWalkRealBudgetCertificate where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  M : ℕ → ℝ
  indexSet : ℕ → Finset ℕ
  a : ℕ → ℕ → ℕ
  b : ℕ → ℕ → ℕ
  beta : ℕ → ℝ
  tailUpper : ℕ → ℝ
  pairUpper : ℕ → ℝ
  countMean : ℕ → ℝ
  countRawSecond : ℕ → ℝ
  failBound : ℕ → ℝ
  lambda : ℕ → ℕ → ℝ
  T : ℕ → ℕ → ℝ
  U : ℕ → ℕ → ℝ
  eps : ℕ → ℕ → ℝ
  A : ℕ → ℕ → Omega → ℝ
  R : ℕ → ℕ → Omega → ℝ
  freshSet : ℕ → ℕ → Finset ℕ
  coeff : ℕ → ℕ → ℕ → ℝ
  second : ℕ → ℕ → ℝ
  lo_tendsto_atTop : Tendsto lo atTop atTop
  M_tendsto_atTop : Tendsto M atTop atTop
  countMean_pos : ∀ j, 0 < countMean j
  failBound_summable : Summable failBound
  failBudget_le_failBound :
    ∀ j, 4 * (4 * countRawSecond j) / countMean j ^ 2 ≤ failBound j
  endpoints_in_block :
    ∀ j r, r ∈ indexSet j →
      a j r ∈ Finset.Icc (lo j) (hi j) ∧
        b j r ∈ Finset.Icc (lo j) (hi j)
  countMean_le_beta_sum :
    ∀ j, countMean j ≤ ∑ _r ∈ indexSet j, beta j
  pairBudget_le_countRawSecond :
    ∀ j,
      (∑ r ∈ indexSet j, ∑ s ∈ indexSet j,
        if r = s then tailUpper j else pairUpper j)
        ≤ countRawSecond j
  beta_le_freshLower :
    ∀ j r, r ∈ indexSet j →
      beta j ≤ (1 : ℝ) / 24 - second j r / eps j r ^ 2
  variance_pos :
    ∀ j r, r ∈ indexSet j →
      0 < ∑ p ∈ freshSet j r, coeff j r p ^ 2
  eps_pos :
    ∀ j r, r ∈ indexSet j → 0 < eps j r
  decomp :
    ∀ j r, r ∈ indexSet j →
      ∀ omega,
        endpointSeparationValue
            (fun N omega => normSum omega N) (lambda j r) (a j r) (b j r) omega =
          A j r omega + epsLinearForm (freshSet j r) (coeff j r) omega +
            R j r omega
  separation_threshold :
    ∀ j r, r ∈ indexSet j → T j r ≤ U j r - eps j r
  endpoint_screen :
    ∀ j r, r ∈ indexSet j → (1 + |lambda j r|) * M j < T j r
  background_invariant :
    ∀ j r, r ∈ indexSet j →
      ∀ omega, A j r (freshSignFlip (freshSet j r) omega) = A j r omega
  fresh_threshold_sq :
    ∀ j r, r ∈ indexSet j →
      U j r ^ 2 ≤ (∑ p ∈ freshSet j r, coeff j r p ^ 2) / 2
  remainder_sq_integrable :
    ∀ j r, r ∈ indexSet j →
      Integrable (fun omega => (R j r omega) ^ 2) mu
  remainder_second_le :
    ∀ j r, r ∈ indexSet j →
      (∫ omega, (R j r omega) ^ 2 ∂mu) ≤ second j r
  tail_prob_le_tailUpper :
    ∀ j r, r ∈ indexSet j →
      mu.real
          (endpointAbsPairSuccessEvent
            (fun N omega => normSum omega N) (M j) (a j r) (b j r))
        ≤ tailUpper j
  offdiag_pair_prob_le_pairUpper :
    ∀ j r s, r ∈ indexSet j → s ∈ indexSet j → r ≠ s →
      mu.real (endpointAbsPairScreenJointSuccessEvent M a b j r s)
        ≤ pairUpper j




noncomputable def endpointSeparationAbsScreenUniformRealBudgetCertificate_of_finiteFreshWalk
    (h : EndpointSeparationAbsScreenUniformFiniteFreshWalkRealBudgetCertificate) :
    EndpointSeparationAbsScreenUniformRealBudgetCertificate where
  lo := h.lo
  hi := h.hi
  M := h.M
  indexSet := h.indexSet
  a := h.a
  b := h.b
  beta := h.beta
  tailUpper := h.tailUpper
  pairUpper := h.pairUpper
  countMean := h.countMean
  countRawSecond := h.countRawSecond
  failBound := h.failBound
  lo_tendsto_atTop := h.lo_tendsto_atTop
  M_tendsto_atTop := h.M_tendsto_atTop
  countMean_pos := h.countMean_pos
  failBound_summable := h.failBound_summable
  failBudget_le_failBound := h.failBudget_le_failBound
  endpoints_in_block := h.endpoints_in_block
  countMean_le_beta_sum := h.countMean_le_beta_sum
  pairBudget_le_countRawSecond := h.pairBudget_le_countRawSecond
  beta_le_tail_prob := by
    intro j r hr
    calc
      h.beta j
          ≤ (1 : ℝ) / 24 - h.second j r / h.eps j r ^ 2 :=
            h.beta_le_freshLower j r hr
      _ ≤
          mu.real
            (endpointAbsPairSuccessEvent
              (fun N omega => normSum omega N) (h.M j) (h.a j r) (h.b j r)) :=
            measureReal_endpointAbsPairSuccess_lower_of_epsLinearForm_of_freshSignFlip
              (fun N omega => normSum omega N) (h.lambda j r) (h.M j)
              (h.T j r) (h.U j r) (h.eps j r) (h.a j r) (h.b j r)
              (h.A j r) (h.R j r) (h.freshSet j r) (h.coeff j r)
              (h.second j r) (h.variance_pos j r hr) (h.eps_pos j r hr)
              (h.decomp j r hr) (h.separation_threshold j r hr)
              (h.endpoint_screen j r hr) (h.background_invariant j r hr)
              (h.fresh_threshold_sq j r hr) (h.remainder_sq_integrable j r hr)
              (h.remainder_second_le j r hr)
  tail_prob_le_tailUpper := h.tail_prob_le_tailUpper
  offdiag_pair_prob_le_pairUpper := h.offdiag_pair_prob_le_pairUpper



noncomputable def endpointSeparationAbsScreenCertificate_of_finiteFreshWalkUniformRealBudget
    (h : EndpointSeparationAbsScreenUniformFiniteFreshWalkRealBudgetCertificate) :
    EndpointSeparationAbsScreenCertificate :=
  endpointSeparationAbsScreenCertificate_of_uniformRealBudget
    (endpointSeparationAbsScreenUniformRealBudgetCertificate_of_finiteFreshWalk h)




structure EndpointSeparationAbsScreenUniformFiniteFreshWalkZeroRemainderRealBudgetCertificate
    where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  M : ℕ → ℝ
  indexSet : ℕ → Finset ℕ
  a : ℕ → ℕ → ℕ
  b : ℕ → ℕ → ℕ
  beta : ℕ → ℝ
  tailUpper : ℕ → ℝ
  pairUpper : ℕ → ℝ
  countMean : ℕ → ℝ
  countRawSecond : ℕ → ℝ
  failBound : ℕ → ℝ
  lambda : ℕ → ℕ → ℝ
  T : ℕ → ℕ → ℝ
  U : ℕ → ℕ → ℝ
  A : ℕ → ℕ → Omega → ℝ
  freshSet : ℕ → ℕ → Finset ℕ
  coeff : ℕ → ℕ → ℕ → ℝ
  lo_tendsto_atTop : Tendsto lo atTop atTop
  M_tendsto_atTop : Tendsto M atTop atTop
  countMean_pos : ∀ j, 0 < countMean j
  failBound_summable : Summable failBound
  failBudget_le_failBound :
    ∀ j, 4 * (4 * countRawSecond j) / countMean j ^ 2 ≤ failBound j
  endpoints_in_block :
    ∀ j r, r ∈ indexSet j →
      a j r ∈ Finset.Icc (lo j) (hi j) ∧
        b j r ∈ Finset.Icc (lo j) (hi j)
  countMean_le_beta_sum :
    ∀ j, countMean j ≤ ∑ _r ∈ indexSet j, beta j
  pairBudget_le_countRawSecond :
    ∀ j,
      (∑ r ∈ indexSet j, ∑ s ∈ indexSet j,
        if r = s then tailUpper j else pairUpper j)
        ≤ countRawSecond j
  beta_le_one_over_twenty_four :
    ∀ j r, r ∈ indexSet j → beta j ≤ (1 : ℝ) / 24
  variance_pos :
    ∀ j r, r ∈ indexSet j →
      0 < ∑ p ∈ freshSet j r, coeff j r p ^ 2
  decomp :
    ∀ j r, r ∈ indexSet j →
      ∀ omega,
        endpointSeparationValue
            (fun N omega => normSum omega N) (lambda j r) (a j r) (b j r) omega =
          A j r omega + epsLinearForm (freshSet j r) (coeff j r) omega
  separation_threshold :
    ∀ j r, r ∈ indexSet j → T j r ≤ U j r
  endpoint_screen :
    ∀ j r, r ∈ indexSet j → (1 + |lambda j r|) * M j < T j r
  background_invariant :
    ∀ j r, r ∈ indexSet j →
      ∀ omega, A j r (freshSignFlip (freshSet j r) omega) = A j r omega
  fresh_threshold_sq :
    ∀ j r, r ∈ indexSet j →
      U j r ^ 2 ≤ (∑ p ∈ freshSet j r, coeff j r p ^ 2) / 2
  tail_prob_le_tailUpper :
    ∀ j r, r ∈ indexSet j →
      mu.real
          (endpointAbsPairSuccessEvent
            (fun N omega => normSum omega N) (M j) (a j r) (b j r))
        ≤ tailUpper j
  offdiag_pair_prob_le_pairUpper :
    ∀ j r s, r ∈ indexSet j → s ∈ indexSet j → r ≠ s →
      mu.real (endpointAbsPairScreenJointSuccessEvent M a b j r s)
        ≤ pairUpper j




noncomputable def
    endpointSeparationAbsScreenUniformRealBudgetCertificate_of_finiteFreshWalkZeroRemainder
    (h :
      EndpointSeparationAbsScreenUniformFiniteFreshWalkZeroRemainderRealBudgetCertificate) :
    EndpointSeparationAbsScreenUniformRealBudgetCertificate where
  lo := h.lo
  hi := h.hi
  M := h.M
  indexSet := h.indexSet
  a := h.a
  b := h.b
  beta := h.beta
  tailUpper := h.tailUpper
  pairUpper := h.pairUpper
  countMean := h.countMean
  countRawSecond := h.countRawSecond
  failBound := h.failBound
  lo_tendsto_atTop := h.lo_tendsto_atTop
  M_tendsto_atTop := h.M_tendsto_atTop
  countMean_pos := h.countMean_pos
  failBound_summable := h.failBound_summable
  failBudget_le_failBound := h.failBudget_le_failBound
  endpoints_in_block := h.endpoints_in_block
  countMean_le_beta_sum := h.countMean_le_beta_sum
  pairBudget_le_countRawSecond := h.pairBudget_le_countRawSecond
  beta_le_tail_prob := by
    intro j r hr
    let cert : EndpointSeparationFiniteFreshWalkZeroRemainderCertificate := {
      X := fun N omega => normSum omega N
      lambda := h.lambda j r
      M := h.M j
      T := h.T j r
      U := h.U j r
      a := h.a j r
      b := h.b j r
      A := h.A j r
      freshSet := h.freshSet j r
      coeff := h.coeff j r
      variance_pos := h.variance_pos j r hr
      decomp := h.decomp j r hr
      separation_threshold := h.separation_threshold j r hr
      endpoint_screen := h.endpoint_screen j r hr
      background_invariant := h.background_invariant j r hr
      fresh_threshold_sq := h.fresh_threshold_sq j r hr }
    calc
      h.beta j
          ≤ (1 : ℝ) / 24 := h.beta_le_one_over_twenty_four j r hr
      _ ≤
          mu.real
            (endpointAbsPairSuccessEvent
              (fun N omega => normSum omega N) (h.M j) (h.a j r) (h.b j r)) :=
            by simpa [cert] using cert.measureReal_endpointAbsPairSuccess_lower
  tail_prob_le_tailUpper := h.tail_prob_le_tailUpper
  offdiag_pair_prob_le_pairUpper := h.offdiag_pair_prob_le_pairUpper



noncomputable def
    endpointSeparationAbsScreenCertificate_of_finiteFreshWalkZeroRemainderUniformRealBudget
    (h :
      EndpointSeparationAbsScreenUniformFiniteFreshWalkZeroRemainderRealBudgetCertificate) :
    EndpointSeparationAbsScreenCertificate :=
  endpointSeparationAbsScreenCertificate_of_uniformRealBudget
    (endpointSeparationAbsScreenUniformRealBudgetCertificate_of_finiteFreshWalkZeroRemainder h)





structure EndpointSeparationAbsPiercedScreenCertificate where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  M : ℕ → ℝ
  indexSet : ℕ → Finset ℕ
  a : ℕ → ℕ → ℕ
  b : ℕ → ℕ → ℕ
  fail : ℕ → ℝ
  lo_tendsto_atTop : Tendsto lo atTop atTop
  M_tendsto_atTop : Tendsto M atTop atTop
  fail_summable : (∑' j, ENNReal.ofReal (fail j)) ≠ ⊤
  endpoints_in_block :
    ∀ j r, r ∈ indexSet j →
      a j r ∈ Finset.Icc (lo j) (hi j) ∧
        b j r ∈ Finset.Icc (lo j) (hi j)
  prob_some_pair_success :
    ∀ j,
      1 - fail j ≤
        mu.real
          {omega |
            ∃ r, r ∈ indexSet j ∧
              omega ∈
                endpointAbsPairSuccessEvent
                  (fun N omega => normSum omega N) (M j) (a j r) (b j r)}



noncomputable def endpointSeparationAbsScreenCertificate_of_pierced
    (h : EndpointSeparationAbsPiercedScreenCertificate) :
    EndpointSeparationAbsScreenCertificate where
  lo := h.lo
  hi := h.hi
  M := h.M
  indexSet := h.indexSet
  a := h.a
  b := h.b
  fail := fun j => ENNReal.ofReal (h.fail j)
  lo_tendsto_atTop := h.lo_tendsto_atTop
  M_tendsto_atTop := h.M_tendsto_atTop
  fail_summable := h.fail_summable
  endpoints_in_block := h.endpoints_in_block
  prob_screen_failure := by
    intro j
    exact
      measure_endpointAbsScreenFailureEvent_le_of_exists_pairSuccess_measureReal
        h.indexSet h.a h.b h.M j (h.fail j) (h.prob_some_pair_success j)




structure EndpointSeparationAbsPiercedScreenRealSummableCertificate where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  M : ℕ → ℝ
  indexSet : ℕ → Finset ℕ
  a : ℕ → ℕ → ℕ
  b : ℕ → ℕ → ℕ
  fail : ℕ → ℝ
  lo_tendsto_atTop : Tendsto lo atTop atTop
  M_tendsto_atTop : Tendsto M atTop atTop
  fail_summable : Summable fail
  endpoints_in_block :
    ∀ j r, r ∈ indexSet j →
      a j r ∈ Finset.Icc (lo j) (hi j) ∧
        b j r ∈ Finset.Icc (lo j) (hi j)
  prob_some_pair_success :
    ∀ j,
      1 - fail j ≤
        mu.real
          {omega |
            ∃ r, r ∈ indexSet j ∧
              omega ∈
                endpointAbsPairSuccessEvent
                  (fun N omega => normSum omega N) (M j) (a j r) (b j r)}



noncomputable def endpointSeparationAbsPiercedScreenCertificate_of_realSummable
    (h : EndpointSeparationAbsPiercedScreenRealSummableCertificate) :
    EndpointSeparationAbsPiercedScreenCertificate where
  lo := h.lo
  hi := h.hi
  M := h.M
  indexSet := h.indexSet
  a := h.a
  b := h.b
  fail := h.fail
  lo_tendsto_atTop := h.lo_tendsto_atTop
  M_tendsto_atTop := h.M_tendsto_atTop
  fail_summable := h.fail_summable.tsum_ofReal_ne_top
  endpoints_in_block := h.endpoints_in_block
  prob_some_pair_success := h.prob_some_pair_success





structure EndpointSeparationPositiveScreenCertificate where
  screen : EndpointSeparationAbsScreenCertificate
  positive_zero_one :
    (∀ᵐ omega ∂mu, positiveErdos1144Point omega) ∨
      (∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega)
  negative_null_of_positive_null :
    (∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega) →
      (∀ᵐ omega ∂mu, ¬ negativeErdos1144Point omega)


noncomputable def absToPositiveSignAdapter_of_endpointSeparationPositiveScreenCertificate
    (h : EndpointSeparationPositiveScreenCertificate) :
    AbsToPositiveSignAdapter where
  abs := absErdos1144_of_endpointSeparationAbsScreenCertificate h.screen
  positive_zero_one := h.positive_zero_one
  negative_null_of_positive_null := h.negative_null_of_positive_null





noncomputable def endpointSeparationPositiveScreenCertificate_of_measureZeroOneSignSymmetry
    (screen : EndpointSeparationAbsScreenCertificate)
    (hzero : PositiveErdos1144MeasureZeroOne)
    (hsym : PositiveNegativeSignSymmetry) :
    EndpointSeparationPositiveScreenCertificate where
  screen := screen
  positive_zero_one := positive_zero_one_of_measure_zero_or_one hzero
  negative_null_of_positive_null :=
    negative_null_of_positive_null_of_signSymmetry hsym





theorem erdos1144_of_endpointSeparationAbsScreenCertificate_of_measureZeroOneMeasureDomination
    (screen : EndpointSeparationAbsScreenCertificate)
    (hzero : PositiveErdos1144MeasureZeroOne)
    (hdom : PositiveNegativeMeasureDomination) :
    Erdos1144 :=
  erdos1144_of_absErdos1144_of_measureZeroOneMeasureDomination
    (absErdos1144_of_endpointSeparationAbsScreenCertificate screen)
    hzero
    hdom






structure EndpointSeparationMeasureDominationScreenCertificate where
  screen : EndpointSeparationAbsScreenCertificate
  positive_zero_one : PositiveErdos1144MeasureZeroOne
  sign_domination : PositiveNegativeMeasureDomination






structure EndpointSeparationMeasureSymmetryScreenCertificate where
  screen : EndpointSeparationAbsScreenCertificate
  positive_zero_one : PositiveErdos1144MeasureZeroOne
  sign_symmetry : PositiveNegativeMeasureSymmetry






structure EndpointSeparationCoordinateTailMeasureDominationScreenCertificate where
  screen : EndpointSeparationAbsScreenCertificate
  positive_tail_measurable :
    MeasurableSet[coordinateTailMeasurableSpace] positiveErdos1144Event
  sign_domination : PositiveNegativeMeasureDomination






structure EndpointSeparationCoordinateTailMeasureSymmetryScreenCertificate where
  screen : EndpointSeparationAbsScreenCertificate
  positive_tail_measurable :
    MeasurableSet[coordinateTailMeasurableSpace] positiveErdos1144Event
  sign_symmetry : PositiveNegativeMeasureSymmetry






structure EndpointSeparationCoordinateTailSignSymmetryScreenCertificate where
  screen : EndpointSeparationAbsScreenCertificate
  positive_tail_measurable :
    MeasurableSet[coordinateTailMeasurableSpace] positiveErdos1144Event
  signSymmetry : PositiveNegativeSignSymmetry





structure EndpointSeparationCoordinateTailFromMeasureDominationScreenCertificate where
  screen : EndpointSeparationAbsScreenCertificate
  positive_tail_measurable :
    ∀ n, MeasurableSet[coordinateTailFromMeasurableSpace n] positiveErdos1144Event
  sign_domination : PositiveNegativeMeasureDomination






structure EndpointSeparationTailFromMeasureSymmetryScreenCertificate where
  screen : EndpointSeparationAbsScreenCertificate
  positive_tail_measurable :
    ∀ n, MeasurableSet[coordinateTailFromMeasurableSpace n] positiveErdos1144Event
  sign_symmetry : PositiveNegativeMeasureSymmetry






structure EndpointSeparationTailFromSignSymmetryScreenCertificate where
  screen : EndpointSeparationAbsScreenCertificate
  positive_tail_measurable :
    ∀ n, MeasurableSet[coordinateTailFromMeasurableSpace n] positiveErdos1144Event
  signSymmetry : PositiveNegativeSignSymmetry






structure EndpointSeparationMeasureDominationPiercedScreenRealSummableCertificate where
  screen : EndpointSeparationAbsPiercedScreenRealSummableCertificate
  positive_zero_one : PositiveErdos1144MeasureZeroOne
  sign_domination : PositiveNegativeMeasureDomination






structure EndpointSeparationMeasureDominationScreenCountRealBudgetCertificate where
  screen : EndpointSeparationAbsScreenCountRealBudgetCertificate
  positive_zero_one : PositiveErdos1144MeasureZeroOne
  sign_domination : PositiveNegativeMeasureDomination





structure EndpointSeparationMeasureDominationScreenCardinalityRealBudgetCertificate where
  screen : EndpointSeparationAbsScreenCardinalityRealBudgetCertificate
  positive_zero_one : PositiveErdos1144MeasureZeroOne
  sign_domination : PositiveNegativeMeasureDomination





structure EndpointSeparationMeasureDominationFiniteFreshWalkCardinalityCertificate where
  screen : EndpointSeparationAbsScreenCardinalityFiniteFreshWalkRealBudgetCertificate
  positive_zero_one : PositiveErdos1144MeasureZeroOne
  sign_domination : PositiveNegativeMeasureDomination





structure EndpointSeparationMeasureDominationFiniteFreshWalkZeroRemainderCardinalityCertificate
    where
  screen :
    EndpointSeparationAbsScreenCardinalityFiniteFreshWalkZeroRemainderRealBudgetCertificate
  positive_zero_one : PositiveErdos1144MeasureZeroOne
  sign_domination : PositiveNegativeMeasureDomination



theorem erdos1144_of_measureDominationFiniteFreshWalkZeroRemainderCardinality
    (h :
      EndpointSeparationMeasureDominationFiniteFreshWalkZeroRemainderCardinalityCertificate) :
    Erdos1144 :=
  erdos1144_of_endpointSeparationAbsScreenCertificate_of_measureZeroOneMeasureDomination
    (endpointSeparationAbsScreenCertificate_of_finiteFreshWalkZeroRemainderCardinalityRealBudget
      h.screen)
    h.positive_zero_one
    h.sign_domination





theorem erdos1144_of_endpointSeparationMeasureDominationFiniteFreshWalkZeroRemainderCardinalityCertificate
    (h :
      EndpointSeparationMeasureDominationFiniteFreshWalkZeroRemainderCardinalityCertificate) :
    Erdos1144 :=
  erdos1144_of_measureDominationFiniteFreshWalkZeroRemainderCardinality h



structure EndpointSeparationCoordinateTailFromMeasureDominationPiercedScreenRealSummableCertificate
    where
  screen : EndpointSeparationAbsPiercedScreenRealSummableCertificate
  positive_tail_measurable :
    ∀ n, MeasurableSet[coordinateTailFromMeasurableSpace n] positiveErdos1144Event
  sign_domination : PositiveNegativeMeasureDomination




structure EndpointSeparationCoordinateTailFromMeasureDominationScreenCountRealBudgetCertificate
    where
  screen : EndpointSeparationAbsScreenCountRealBudgetCertificate
  positive_tail_measurable :
    ∀ n, MeasurableSet[coordinateTailFromMeasurableSpace n] positiveErdos1144Event
  sign_domination : PositiveNegativeMeasureDomination




structure
    EndpointSeparationCoordinateTailFromMeasureDominationScreenCardinalityRealBudgetCertificate
    where
  screen : EndpointSeparationAbsScreenCardinalityRealBudgetCertificate
  positive_tail_measurable :
    ∀ n, MeasurableSet[coordinateTailFromMeasurableSpace n] positiveErdos1144Event
  sign_domination : PositiveNegativeMeasureDomination




structure
    EndpointSeparationCoordinateTailFromMeasureDominationFiniteFreshWalkCardinalityCertificate
    where
  screen : EndpointSeparationAbsScreenCardinalityFiniteFreshWalkRealBudgetCertificate
  positive_tail_measurable :
    ∀ n, MeasurableSet[coordinateTailFromMeasurableSpace n] positiveErdos1144Event
  sign_domination : PositiveNegativeMeasureDomination




structure EndpointSeparationTailFromZeroRemainderFreshWalkCertificate where
  screen :
    EndpointSeparationAbsScreenCardinalityFiniteFreshWalkZeroRemainderRealBudgetCertificate
  positive_tail_measurable :
    ∀ n, MeasurableSet[coordinateTailFromMeasurableSpace n] positiveErdos1144Event
  sign_domination : PositiveNegativeMeasureDomination





structure EndpointSeparationPositiveScreenCountRealBudgetCertificate where
  screen : EndpointSeparationAbsScreenCountRealBudgetCertificate
  positive_zero_one :
    (∀ᵐ omega ∂mu, positiveErdos1144Point omega) ∨
      (∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega)
  negative_null_of_positive_null :
    (∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega) →
      (∀ᵐ omega ∂mu, ¬ negativeErdos1144Point omega)



noncomputable def endpointSeparationPositiveScreenCertificate_of_countRealBudget
    (h : EndpointSeparationPositiveScreenCountRealBudgetCertificate) :
    EndpointSeparationPositiveScreenCertificate where
  screen := endpointSeparationAbsScreenCertificate_of_countRealBudget h.screen
  positive_zero_one := h.positive_zero_one
  negative_null_of_positive_null := h.negative_null_of_positive_null





structure EndpointSeparationPositiveScreenTailProbabilityCertificate where
  screen : EndpointSeparationAbsScreenTailProbabilityCertificate
  positive_zero_one :
    (∀ᵐ omega ∂mu, positiveErdos1144Point omega) ∨
      (∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega)
  negative_null_of_positive_null :
    (∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega) →
      (∀ᵐ omega ∂mu, ¬ negativeErdos1144Point omega)



noncomputable def endpointSeparationPositiveScreenCertificate_of_tailProbability
    (h : EndpointSeparationPositiveScreenTailProbabilityCertificate) :
    EndpointSeparationPositiveScreenCertificate where
  screen := endpointSeparationAbsScreenCertificate_of_tailProbability h.screen
  positive_zero_one := h.positive_zero_one
  negative_null_of_positive_null := h.negative_null_of_positive_null




structure EndpointSeparationPositiveFiniteFreshWalkTailRealBudgetCertificate where
  screen : EndpointSeparationAbsScreenTailProbabilityFiniteFreshWalkRealBudgetCertificate
  positive_zero_one :
    (∀ᵐ omega ∂mu, positiveErdos1144Point omega) ∨
      (∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega)
  negative_null_of_positive_null :
    (∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega) →
      (∀ᵐ omega ∂mu, ¬ negativeErdos1144Point omega)



noncomputable def positiveScreenTailProbabilityCertificate_of_finiteFreshWalkRealBudget
    (h : EndpointSeparationPositiveFiniteFreshWalkTailRealBudgetCertificate) :
    EndpointSeparationPositiveScreenTailProbabilityCertificate where
  screen :=
    endpointSeparationAbsScreenTailProbabilityCertificate_of_finiteFreshWalkRealBudget
      h.screen
  positive_zero_one := h.positive_zero_one
  negative_null_of_positive_null := h.negative_null_of_positive_null




structure EndpointSeparationPositiveFiniteFreshWalkZeroRemainderTailCertificate where
  screen :
    EndpointSeparationAbsScreenTailProbabilityFiniteFreshWalkZeroRemainderRealBudgetCertificate
  positive_zero_one :
    (∀ᵐ omega ∂mu, positiveErdos1144Point omega) ∨
      (∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega)
  negative_null_of_positive_null :
    (∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega) →
      (∀ᵐ omega ∂mu, ¬ negativeErdos1144Point omega)



noncomputable def positiveScreenTailProbabilityCertificate_of_finiteWalkZeroRemainder
    (h : EndpointSeparationPositiveFiniteFreshWalkZeroRemainderTailCertificate) :
    EndpointSeparationPositiveScreenTailProbabilityCertificate where
  screen :=
    endpointSeparationAbsScreenTailProbabilityCertificate_of_finiteWalkZeroRemainder
      h.screen
  positive_zero_one := h.positive_zero_one
  negative_null_of_positive_null := h.negative_null_of_positive_null





structure EndpointSeparationPositiveScreenUniformTailProbabilityCertificate where
  screen : EndpointSeparationAbsScreenUniformTailProbabilityCertificate
  positive_zero_one :
    (∀ᵐ omega ∂mu, positiveErdos1144Point omega) ∨
      (∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega)
  negative_null_of_positive_null :
    (∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega) →
      (∀ᵐ omega ∂mu, ¬ negativeErdos1144Point omega)



noncomputable def endpointSeparationPositiveScreenCertificate_of_uniformTailProbability
    (h : EndpointSeparationPositiveScreenUniformTailProbabilityCertificate) :
    EndpointSeparationPositiveScreenCertificate where
  screen := endpointSeparationAbsScreenCertificate_of_uniformTailProbability h.screen
  positive_zero_one := h.positive_zero_one
  negative_null_of_positive_null := h.negative_null_of_positive_null





structure EndpointSeparationPositiveScreenUniformRealBudgetCertificate where
  screen : EndpointSeparationAbsScreenUniformRealBudgetCertificate
  positive_zero_one :
    (∀ᵐ omega ∂mu, positiveErdos1144Point omega) ∨
      (∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega)
  negative_null_of_positive_null :
    (∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega) →
      (∀ᵐ omega ∂mu, ¬ negativeErdos1144Point omega)



noncomputable def endpointSeparationPositiveScreenCertificate_of_uniformRealBudget
    (h : EndpointSeparationPositiveScreenUniformRealBudgetCertificate) :
    EndpointSeparationPositiveScreenCertificate where
  screen := endpointSeparationAbsScreenCertificate_of_uniformRealBudget h.screen
  positive_zero_one := h.positive_zero_one
  negative_null_of_positive_null := h.negative_null_of_positive_null





structure EndpointSeparationPositiveScreenCardinalityTailProbabilityCertificate where
  screen : EndpointSeparationAbsScreenCardinalityTailProbabilityCertificate
  positive_zero_one :
    (∀ᵐ omega ∂mu, positiveErdos1144Point omega) ∨
      (∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega)
  negative_null_of_positive_null :
    (∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega) →
      (∀ᵐ omega ∂mu, ¬ negativeErdos1144Point omega)



noncomputable def endpointSeparationPositiveScreenCertificate_of_cardinalityTailProbability
    (h : EndpointSeparationPositiveScreenCardinalityTailProbabilityCertificate) :
    EndpointSeparationPositiveScreenCertificate where
  screen := endpointSeparationAbsScreenCertificate_of_cardinalityTailProbability h.screen
  positive_zero_one := h.positive_zero_one
  negative_null_of_positive_null := h.negative_null_of_positive_null





structure EndpointSeparationPositiveScreenCardinalityRealBudgetCertificate where
  screen : EndpointSeparationAbsScreenCardinalityRealBudgetCertificate
  positive_zero_one :
    (∀ᵐ omega ∂mu, positiveErdos1144Point omega) ∨
      (∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega)
  negative_null_of_positive_null :
    (∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega) →
      (∀ᵐ omega ∂mu, ¬ negativeErdos1144Point omega)



noncomputable def endpointSeparationPositiveScreenCertificate_of_cardinalityRealBudget
    (h : EndpointSeparationPositiveScreenCardinalityRealBudgetCertificate) :
    EndpointSeparationPositiveScreenCertificate where
  screen := endpointSeparationAbsScreenCertificate_of_cardinalityRealBudget h.screen
  positive_zero_one := h.positive_zero_one
  negative_null_of_positive_null := h.negative_null_of_positive_null




structure EndpointSeparationPositiveScreenFiniteFreshWalkCardinalityRealBudgetCertificate
    where
  screen : EndpointSeparationAbsScreenCardinalityFiniteFreshWalkRealBudgetCertificate
  positive_zero_one :
    (∀ᵐ omega ∂mu, positiveErdos1144Point omega) ∨
      (∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega)
  negative_null_of_positive_null :
    (∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega) →
      (∀ᵐ omega ∂mu, ¬ negativeErdos1144Point omega)



noncomputable def
    endpointSeparationPositiveScreenCardinalityRealBudgetCertificate_of_finiteFreshWalk
    (h : EndpointSeparationPositiveScreenFiniteFreshWalkCardinalityRealBudgetCertificate) :
    EndpointSeparationPositiveScreenCardinalityRealBudgetCertificate where
  screen :=
    endpointSeparationAbsScreenCardinalityRealBudgetCertificate_of_finiteFreshWalk h.screen
  positive_zero_one := h.positive_zero_one
  negative_null_of_positive_null := h.negative_null_of_positive_null




structure EndpointSeparationPositiveFiniteFreshWalkZeroRemainderCardinalityCertificate where
  screen :
    EndpointSeparationAbsScreenCardinalityFiniteFreshWalkZeroRemainderRealBudgetCertificate
  positive_zero_one :
    (∀ᵐ omega ∂mu, positiveErdos1144Point omega) ∨
      (∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega)
  negative_null_of_positive_null :
    (∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega) →
      (∀ᵐ omega ∂mu, ¬ negativeErdos1144Point omega)



noncomputable def positiveScreenCardinalityRealBudgetCertificate_of_finiteFreshWalkZeroRemainder
    (h : EndpointSeparationPositiveFiniteFreshWalkZeroRemainderCardinalityCertificate) :
    EndpointSeparationPositiveScreenCardinalityRealBudgetCertificate where
  screen :=
    endpointSeparationAbsScreenCardinalityRealBudgetCertificate_of_finiteFreshWalkZeroRemainder
      h.screen
  positive_zero_one := h.positive_zero_one
  negative_null_of_positive_null := h.negative_null_of_positive_null




structure EndpointSeparationPositiveFiniteFreshWalkUniformRealBudgetCertificate where
  screen : EndpointSeparationAbsScreenUniformFiniteFreshWalkRealBudgetCertificate
  positive_zero_one :
    (∀ᵐ omega ∂mu, positiveErdos1144Point omega) ∨
      (∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega)
  negative_null_of_positive_null :
    (∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega) →
      (∀ᵐ omega ∂mu, ¬ negativeErdos1144Point omega)



noncomputable def positiveScreenUniformRealBudgetCertificate_of_finiteFreshWalk
    (h : EndpointSeparationPositiveFiniteFreshWalkUniformRealBudgetCertificate) :
    EndpointSeparationPositiveScreenUniformRealBudgetCertificate where
  screen :=
    endpointSeparationAbsScreenUniformRealBudgetCertificate_of_finiteFreshWalk h.screen
  positive_zero_one := h.positive_zero_one
  negative_null_of_positive_null := h.negative_null_of_positive_null




structure EndpointSeparationPositiveFiniteFreshWalkZeroRemainderUniformCertificate where
  screen :
    EndpointSeparationAbsScreenUniformFiniteFreshWalkZeroRemainderRealBudgetCertificate
  positive_zero_one :
    (∀ᵐ omega ∂mu, positiveErdos1144Point omega) ∨
      (∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega)
  negative_null_of_positive_null :
    (∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega) →
      (∀ᵐ omega ∂mu, ¬ negativeErdos1144Point omega)



noncomputable def positiveScreenUniformRealBudgetCertificate_of_finiteFreshWalkZeroRemainder
    (h : EndpointSeparationPositiveFiniteFreshWalkZeroRemainderUniformCertificate) :
    EndpointSeparationPositiveScreenUniformRealBudgetCertificate where
  screen :=
    endpointSeparationAbsScreenUniformRealBudgetCertificate_of_finiteFreshWalkZeroRemainder
      h.screen
  positive_zero_one := h.positive_zero_one
  negative_null_of_positive_null := h.negative_null_of_positive_null




structure EndpointSeparationPositivePiercedScreenCertificate where
  screen : EndpointSeparationAbsPiercedScreenCertificate
  positive_zero_one :
    (∀ᵐ omega ∂mu, positiveErdos1144Point omega) ∨
      (∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega)
  negative_null_of_positive_null :
    (∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega) →
      (∀ᵐ omega ∂mu, ¬ negativeErdos1144Point omega)



noncomputable def endpointSeparationPositiveScreenCertificate_of_pierced
    (h : EndpointSeparationPositivePiercedScreenCertificate) :
    EndpointSeparationPositiveScreenCertificate where
  screen := endpointSeparationAbsScreenCertificate_of_pierced h.screen
  positive_zero_one := h.positive_zero_one
  negative_null_of_positive_null := h.negative_null_of_positive_null




structure EndpointSeparationPositivePiercedScreenRealSummableCertificate where
  screen : EndpointSeparationAbsPiercedScreenRealSummableCertificate
  positive_zero_one :
    (∀ᵐ omega ∂mu, positiveErdos1144Point omega) ∨
      (∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega)
  negative_null_of_positive_null :
    (∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega) →
      (∀ᵐ omega ∂mu, ¬ negativeErdos1144Point omega)



noncomputable def endpointSeparationPositivePiercedScreenCertificate_of_realSummable
    (h : EndpointSeparationPositivePiercedScreenRealSummableCertificate) :
    EndpointSeparationPositivePiercedScreenCertificate where
  screen := endpointSeparationAbsPiercedScreenCertificate_of_realSummable h.screen
  positive_zero_one := h.positive_zero_one
  negative_null_of_positive_null := h.negative_null_of_positive_null




structure EndpointSeparationSignSymmetryPiercedScreenCertificate where
  screen : EndpointSeparationAbsPiercedScreenCertificate
  positive_zero_one :
    (∀ᵐ omega ∂mu, positiveErdos1144Point omega) ∨
      (∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega)
  signSymmetry : PositiveNegativeSignSymmetry



noncomputable def endpointSeparationPositivePiercedScreenCertificate_of_signSymmetry
    (h : EndpointSeparationSignSymmetryPiercedScreenCertificate) :
    EndpointSeparationPositivePiercedScreenCertificate where
  screen := h.screen
  positive_zero_one := h.positive_zero_one
  negative_null_of_positive_null :=
    negative_null_of_positive_null_of_signSymmetry h.signSymmetry




structure EndpointSeparationSignSymmetryPiercedScreenRealSummableCertificate where
  screen : EndpointSeparationAbsPiercedScreenRealSummableCertificate
  positive_zero_one :
    (∀ᵐ omega ∂mu, positiveErdos1144Point omega) ∨
      (∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega)
  signSymmetry : PositiveNegativeSignSymmetry



noncomputable def
    endpointSeparationPositivePiercedScreenRealSummableCertificate_of_signSymmetry
    (h : EndpointSeparationSignSymmetryPiercedScreenRealSummableCertificate) :
    EndpointSeparationPositivePiercedScreenRealSummableCertificate where
  screen := h.screen
  positive_zero_one := h.positive_zero_one
  negative_null_of_positive_null :=
    negative_null_of_positive_null_of_signSymmetry h.signSymmetry




structure EndpointSeparationSignSymmetryScreenCertificate where
  screen : EndpointSeparationAbsScreenCertificate
  positive_zero_one :
    (∀ᵐ omega ∂mu, positiveErdos1144Point omega) ∨
      (∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega)
  signSymmetry : PositiveNegativeSignSymmetry



noncomputable def endpointSeparationPositiveScreenCertificate_of_signSymmetry
    (h : EndpointSeparationSignSymmetryScreenCertificate) :
    EndpointSeparationPositiveScreenCertificate where
  screen := h.screen
  positive_zero_one := h.positive_zero_one
  negative_null_of_positive_null :=
    negative_null_of_positive_null_of_signSymmetry h.signSymmetry




structure EndpointSeparationSignSymmetryScreenCountRealBudgetCertificate where
  screen : EndpointSeparationAbsScreenCountRealBudgetCertificate
  positive_zero_one :
    (∀ᵐ omega ∂mu, positiveErdos1144Point omega) ∨
      (∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega)
  signSymmetry : PositiveNegativeSignSymmetry



noncomputable def
    endpointSeparationPositiveScreenCountRealBudgetCertificate_of_signSymmetry
    (h : EndpointSeparationSignSymmetryScreenCountRealBudgetCertificate) :
    EndpointSeparationPositiveScreenCountRealBudgetCertificate where
  screen := h.screen
  positive_zero_one := h.positive_zero_one
  negative_null_of_positive_null :=
    negative_null_of_positive_null_of_signSymmetry h.signSymmetry




structure EndpointSeparationSignSymmetryScreenTailProbabilityCertificate where
  screen : EndpointSeparationAbsScreenTailProbabilityCertificate
  positive_zero_one :
    (∀ᵐ omega ∂mu, positiveErdos1144Point omega) ∨
      (∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega)
  signSymmetry : PositiveNegativeSignSymmetry



noncomputable def
    endpointSeparationPositiveScreenTailProbabilityCertificate_of_signSymmetry
    (h : EndpointSeparationSignSymmetryScreenTailProbabilityCertificate) :
    EndpointSeparationPositiveScreenTailProbabilityCertificate where
  screen := h.screen
  positive_zero_one := h.positive_zero_one
  negative_null_of_positive_null :=
    negative_null_of_positive_null_of_signSymmetry h.signSymmetry




structure EndpointSeparationSignSymmetryFiniteFreshWalkTailCertificate where
  screen : EndpointSeparationAbsScreenTailProbabilityFiniteFreshWalkRealBudgetCertificate
  positive_zero_one :
    (∀ᵐ omega ∂mu, positiveErdos1144Point omega) ∨
      (∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega)
  signSymmetry : PositiveNegativeSignSymmetry



noncomputable def signSymmetryScreenTailProbabilityCertificate_of_finiteFreshWalk
    (h : EndpointSeparationSignSymmetryFiniteFreshWalkTailCertificate) :
    EndpointSeparationSignSymmetryScreenTailProbabilityCertificate where
  screen :=
    endpointSeparationAbsScreenTailProbabilityCertificate_of_finiteFreshWalkRealBudget
      h.screen
  positive_zero_one := h.positive_zero_one
  signSymmetry := h.signSymmetry





structure EndpointSeparationSignSymmetryFiniteFreshWalkZeroRemainderTailCertificate where
  screen :
    EndpointSeparationAbsScreenTailProbabilityFiniteFreshWalkZeroRemainderRealBudgetCertificate
  positive_zero_one :
    (∀ᵐ omega ∂mu, positiveErdos1144Point omega) ∨
      (∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega)
  signSymmetry : PositiveNegativeSignSymmetry



noncomputable def signSymmetryScreenTailProbabilityCertificate_of_finiteWalkZeroRemainder
    (h : EndpointSeparationSignSymmetryFiniteFreshWalkZeroRemainderTailCertificate) :
    EndpointSeparationSignSymmetryScreenTailProbabilityCertificate where
  screen :=
    endpointSeparationAbsScreenTailProbabilityCertificate_of_finiteWalkZeroRemainder
      h.screen
  positive_zero_one := h.positive_zero_one
  signSymmetry := h.signSymmetry




structure EndpointSeparationSignSymmetryScreenUniformTailProbabilityCertificate where
  screen : EndpointSeparationAbsScreenUniformTailProbabilityCertificate
  positive_zero_one :
    (∀ᵐ omega ∂mu, positiveErdos1144Point omega) ∨
      (∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega)
  signSymmetry : PositiveNegativeSignSymmetry



noncomputable def
    endpointSeparationPositiveScreenUniformTailProbabilityCertificate_of_signSymmetry
    (h : EndpointSeparationSignSymmetryScreenUniformTailProbabilityCertificate) :
    EndpointSeparationPositiveScreenUniformTailProbabilityCertificate where
  screen := h.screen
  positive_zero_one := h.positive_zero_one
  negative_null_of_positive_null :=
    negative_null_of_positive_null_of_signSymmetry h.signSymmetry




structure EndpointSeparationSignSymmetryScreenUniformRealBudgetCertificate where
  screen : EndpointSeparationAbsScreenUniformRealBudgetCertificate
  positive_zero_one :
    (∀ᵐ omega ∂mu, positiveErdos1144Point omega) ∨
      (∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega)
  signSymmetry : PositiveNegativeSignSymmetry



noncomputable def
    endpointSeparationPositiveScreenUniformRealBudgetCertificate_of_signSymmetry
    (h : EndpointSeparationSignSymmetryScreenUniformRealBudgetCertificate) :
    EndpointSeparationPositiveScreenUniformRealBudgetCertificate where
  screen := h.screen
  positive_zero_one := h.positive_zero_one
  negative_null_of_positive_null :=
    negative_null_of_positive_null_of_signSymmetry h.signSymmetry




structure EndpointSeparationSignSymmetryFiniteFreshWalkUniformCertificate where
  screen : EndpointSeparationAbsScreenUniformFiniteFreshWalkRealBudgetCertificate
  positive_zero_one :
    (∀ᵐ omega ∂mu, positiveErdos1144Point omega) ∨
      (∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega)
  signSymmetry : PositiveNegativeSignSymmetry



noncomputable def signSymmetryScreenUniformRealBudgetCertificate_of_finiteFreshWalk
    (h : EndpointSeparationSignSymmetryFiniteFreshWalkUniformCertificate) :
    EndpointSeparationSignSymmetryScreenUniformRealBudgetCertificate where
  screen :=
    endpointSeparationAbsScreenUniformRealBudgetCertificate_of_finiteFreshWalk h.screen
  positive_zero_one := h.positive_zero_one
  signSymmetry := h.signSymmetry





structure EndpointSeparationSignSymmetryFiniteFreshWalkZeroRemainderUniformCertificate where
  screen :
    EndpointSeparationAbsScreenUniformFiniteFreshWalkZeroRemainderRealBudgetCertificate
  positive_zero_one :
    (∀ᵐ omega ∂mu, positiveErdos1144Point omega) ∨
      (∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega)
  signSymmetry : PositiveNegativeSignSymmetry



noncomputable def signSymmetryScreenUniformRealBudgetCertificate_of_finiteWalkZeroRemainder
    (h : EndpointSeparationSignSymmetryFiniteFreshWalkZeroRemainderUniformCertificate) :
    EndpointSeparationSignSymmetryScreenUniformRealBudgetCertificate where
  screen :=
    endpointSeparationAbsScreenUniformRealBudgetCertificate_of_finiteFreshWalkZeroRemainder
      h.screen
  positive_zero_one := h.positive_zero_one
  signSymmetry := h.signSymmetry




structure EndpointSeparationSignSymmetryScreenCardinalityTailProbabilityCertificate where
  screen : EndpointSeparationAbsScreenCardinalityTailProbabilityCertificate
  positive_zero_one :
    (∀ᵐ omega ∂mu, positiveErdos1144Point omega) ∨
      (∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega)
  signSymmetry : PositiveNegativeSignSymmetry



noncomputable def
    endpointSeparationPositiveScreenCardinalityTailProbabilityCertificate_of_signSymmetry
    (h : EndpointSeparationSignSymmetryScreenCardinalityTailProbabilityCertificate) :
    EndpointSeparationPositiveScreenCardinalityTailProbabilityCertificate where
  screen := h.screen
  positive_zero_one := h.positive_zero_one
  negative_null_of_positive_null :=
    negative_null_of_positive_null_of_signSymmetry h.signSymmetry




structure EndpointSeparationSignSymmetryScreenCardinalityRealBudgetCertificate where
  screen : EndpointSeparationAbsScreenCardinalityRealBudgetCertificate
  positive_zero_one :
    (∀ᵐ omega ∂mu, positiveErdos1144Point omega) ∨
      (∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega)
  signSymmetry : PositiveNegativeSignSymmetry



noncomputable def
    endpointSeparationPositiveScreenCardinalityRealBudgetCertificate_of_signSymmetry
    (h : EndpointSeparationSignSymmetryScreenCardinalityRealBudgetCertificate) :
    EndpointSeparationPositiveScreenCardinalityRealBudgetCertificate where
  screen := h.screen
  positive_zero_one := h.positive_zero_one
  negative_null_of_positive_null :=
    negative_null_of_positive_null_of_signSymmetry h.signSymmetry




structure EndpointSeparationSignSymmetryScreenCardinalityFiniteFreshWalkRealBudgetCertificate where
  screen : EndpointSeparationAbsScreenCardinalityFiniteFreshWalkRealBudgetCertificate
  positive_zero_one :
    (∀ᵐ omega ∂mu, positiveErdos1144Point omega) ∨
      (∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega)
  signSymmetry : PositiveNegativeSignSymmetry



noncomputable def
    endpointSeparationSignSymmetryScreenCardinalityRealBudgetCertificate_of_finiteFreshWalk
    (h : EndpointSeparationSignSymmetryScreenCardinalityFiniteFreshWalkRealBudgetCertificate) :
    EndpointSeparationSignSymmetryScreenCardinalityRealBudgetCertificate where
  screen :=
    endpointSeparationAbsScreenCardinalityRealBudgetCertificate_of_finiteFreshWalk h.screen
  positive_zero_one := h.positive_zero_one
  signSymmetry := h.signSymmetry





structure EndpointSeparationSignSymmetryFiniteFreshWalkZeroRemainderCardinalityCertificate
    where
  screen :
    EndpointSeparationAbsScreenCardinalityFiniteFreshWalkZeroRemainderRealBudgetCertificate
  positive_zero_one :
    (∀ᵐ omega ∂mu, positiveErdos1144Point omega) ∨
      (∀ᵐ omega ∂mu, ¬ positiveErdos1144Point omega)
  signSymmetry : PositiveNegativeSignSymmetry



noncomputable def signSymmetryCardinalityRealBudgetCertificate_of_finiteFreshWalkZeroRemainder
    (h :
      EndpointSeparationSignSymmetryFiniteFreshWalkZeroRemainderCardinalityCertificate) :
    EndpointSeparationSignSymmetryScreenCardinalityRealBudgetCertificate where
  screen :=
    endpointSeparationAbsScreenCardinalityRealBudgetCertificate_of_finiteFreshWalkZeroRemainder
      h.screen
  positive_zero_one := h.positive_zero_one
  signSymmetry := h.signSymmetry





structure EndpointSeparationTailFromSignSymmetryPiercedScreenRealSummableCertificate where
  screen : EndpointSeparationAbsPiercedScreenRealSummableCertificate
  positive_tail_measurable :
    ∀ n, MeasurableSet[coordinateTailFromMeasurableSpace n] positiveErdos1144Event
  signSymmetry : PositiveNegativeSignSymmetry





structure EndpointSeparationTailFromSignSymmetryScreenCountRealBudgetCertificate where
  screen : EndpointSeparationAbsScreenCountRealBudgetCertificate
  positive_tail_measurable :
    ∀ n, MeasurableSet[coordinateTailFromMeasurableSpace n] positiveErdos1144Event
  signSymmetry : PositiveNegativeSignSymmetry





structure EndpointSeparationTailFromSignSymmetryScreenCardinalityRealBudgetCertificate
    where
  screen : EndpointSeparationAbsScreenCardinalityRealBudgetCertificate
  positive_tail_measurable :
    ∀ n, MeasurableSet[coordinateTailFromMeasurableSpace n] positiveErdos1144Event
  signSymmetry : PositiveNegativeSignSymmetry





structure EndpointSeparationTailFromSignSymmetryFiniteFreshWalkCardinalityCertificate where
  screen : EndpointSeparationAbsScreenCardinalityFiniteFreshWalkRealBudgetCertificate
  positive_tail_measurable :
    ∀ n, MeasurableSet[coordinateTailFromMeasurableSpace n] positiveErdos1144Event
  signSymmetry : PositiveNegativeSignSymmetry




structure EndpointSeparationTailFromSignSymmetryZeroRemainderFreshWalkCertificate where
  screen :
    EndpointSeparationAbsScreenCardinalityFiniteFreshWalkZeroRemainderRealBudgetCertificate
  positive_tail_measurable :
    ∀ n, MeasurableSet[coordinateTailFromMeasurableSpace n] positiveErdos1144Event
  signSymmetry : PositiveNegativeSignSymmetry


end Problem1144
end Erdos

end
