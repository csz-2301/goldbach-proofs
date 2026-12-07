import Conjectures.Erdos.P1144.Part21
import Conjectures.Erdos.P1144.Part13
import Conjectures.Erdos.P1144.Part09

-- Adapted from Sigurd William Rachlew Høystad's Erdős #1144 proof.
-- https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6
-- Apache-2.0, see the original project license and third-party notices.

-- Adapted from Erdos/Problem1144/HarperTrackBLinearPrime.lean.
section

open MeasureTheory Filter
open scoped BigOperators ENNReal Topology

namespace Erdos
namespace Problem1144

























noncomputable def trackBLinearPrimeCoeffOn
    (freshSet : ℕ → ℕ → Finset ℕ)
    (coeff : Omega → ℕ → ℕ → ℕ → ℝ)
    (omega : Omega) (j N p : ℕ) : ℝ :=
  if p ∈ freshSet j N then coeff omega j N p else 0


noncomputable def trackBLinearPrimeCoreRaw
    (freshSet : ℕ → ℕ → Finset ℕ)
    (coeff : Omega → ℕ → ℕ → ℕ → ℝ)
    (omega : Omega) (j N : ℕ) : ℝ :=
  ∑ p ∈ freshSet j N, eps omega p * coeff omega j N p




noncomputable def trackBLinearPrimeCore
    (freshSet : ℕ → ℕ → Finset ℕ)
    (coeff : Omega → ℕ → ℕ → ℕ → ℝ)
    (good : ℕ → Set Omega)
    (omega : Omega) (j N : ℕ) : ℝ := by
  classical
  exact
    if omega ∈ good j then
      trackBLinearPrimeCoreRaw freshSet coeff omega j N
    else
      0

@[simp] theorem trackBLinearPrimeCore_of_mem
    (freshSet : ℕ → ℕ → Finset ℕ)
    (coeff : Omega → ℕ → ℕ → ℕ → ℝ)
    (good : ℕ → Set Omega)
    (omega : Omega) (j N : ℕ)
    (hgood : omega ∈ good j) :
    trackBLinearPrimeCore freshSet coeff good omega j N =
      trackBLinearPrimeCoreRaw freshSet coeff omega j N := by
  simp [trackBLinearPrimeCore, hgood]

@[simp] theorem trackBLinearPrimeCore_of_not_mem
    (freshSet : ℕ → ℕ → Finset ℕ)
    (coeff : Omega → ℕ → ℕ → ℕ → ℝ)
    (good : ℕ → Set Omega)
    (omega : Omega) (j N : ℕ)
    (hgood : omega ∉ good j) :
    trackBLinearPrimeCore freshSet coeff good omega j N = 0 := by
  simp [trackBLinearPrimeCore, hgood]



noncomputable def trackBLinearPrimeRemainder
    (freshSet : ℕ → ℕ → Finset ℕ)
    (coeff : Omega → ℕ → ℕ → ℕ → ℝ)
    (good : ℕ → Set Omega)
    (omega : Omega) (j N : ℕ) : ℝ :=
  normSum omega N - trackBLinearPrimeCore freshSet coeff good omega j N




noncomputable def trackBLinearPrimeRawRemainder
    (freshSet : ℕ → ℕ → Finset ℕ)
    (coeff : Omega → ℕ → ℕ → ℕ → ℝ)
    (omega : Omega) (j N : ℕ) : ℝ :=
  normSum omega N - trackBLinearPrimeCoreRaw freshSet coeff omega j N





noncomputable def trackBLinearPrimeVariance
    (freshSet : ℕ → ℕ → Finset ℕ)
    (coeff : Omega → ℕ → ℕ → ℕ → ℝ)
    (omega : Omega) (j N : ℕ) : ℝ :=
  ∑ p ∈ freshSet j N, (coeff omega j N p) ^ 2



noncomputable def trackBLinearPrimeCovariance
    (freshSet : ℕ → ℕ → Finset ℕ)
    (coeff : Omega → ℕ → ℕ → ℕ → ℝ)
    (omega : Omega) (j N N' : ℕ) : ℝ :=
  ∑ p ∈ freshSet j N ∪ freshSet j N',
    trackBLinearPrimeCoeffOn freshSet coeff omega j N p *
      trackBLinearPrimeCoeffOn freshSet coeff omega j N' p




theorem measurable_trackBLinearPrimeVariance
    (freshSet : ℕ → ℕ → Finset ℕ)
    (coeff : Omega → ℕ → ℕ → ℕ → ℝ)
    (hcoeff : ∀ j N p, Measurable fun omega : Omega => coeff omega j N p)
    (j N : ℕ) :
    Measurable fun omega : Omega =>
      trackBLinearPrimeVariance freshSet coeff omega j N := by
  classical
  unfold trackBLinearPrimeVariance
  exact Finset.measurable_sum _ fun p _hp =>
    (hcoeff j N p).pow_const 2

theorem trackBLinearPrimeCovariance_eq_zero_of_disjoint
    (freshSet : ℕ → ℕ → Finset ℕ)
    (coeff : Omega → ℕ → ℕ → ℕ → ℝ)
    (omega : Omega) (j N N' : ℕ)
    (hdisj : Disjoint (freshSet j N) (freshSet j N')) :
    trackBLinearPrimeCovariance freshSet coeff omega j N N' = 0 := by
  classical
  unfold trackBLinearPrimeCovariance
  refine Finset.sum_eq_zero ?_
  intro p hp
  by_cases hpN : p ∈ freshSet j N
  · have hpN' : p ∉ freshSet j N' := fun hpN' =>
      (Finset.disjoint_left.mp hdisj hpN hpN').elim
    simp [trackBLinearPrimeCoeffOn, hpN, hpN']
  · simp [trackBLinearPrimeCoeffOn, hpN]

theorem trackBLinearPrimeCovariance_abs_le_of_disjoint
    (freshSet : ℕ → ℕ → Finset ℕ)
    (coeff : Omega → ℕ → ℕ → ℕ → ℝ)
    (omega : Omega) (j N N' : ℕ)
    (rho V : ℕ → ℝ)
    (hdisj : Disjoint (freshSet j N) (freshSet j N'))
    (hbudget_nonneg : 0 ≤ rho j * V j) :
    |trackBLinearPrimeCovariance freshSet coeff omega j N N'| ≤ rho j * V j := by
  rw [trackBLinearPrimeCovariance_eq_zero_of_disjoint freshSet coeff omega j N N' hdisj]
  simpa using hbudget_nonneg

@[simp] theorem trackBLinearPrimeCoeffOn_of_mem
    (freshSet : ℕ → ℕ → Finset ℕ)
    (coeff : Omega → ℕ → ℕ → ℕ → ℝ)
    (omega : Omega) (j N p : ℕ)
    (hp : p ∈ freshSet j N) :
    trackBLinearPrimeCoeffOn freshSet coeff omega j N p =
      coeff omega j N p := by
  simp [trackBLinearPrimeCoeffOn, hp]

@[simp] theorem trackBLinearPrimeCoeffOn_of_not_mem
    (freshSet : ℕ → ℕ → Finset ℕ)
    (coeff : Omega → ℕ → ℕ → ℕ → ℝ)
    (omega : Omega) (j N p : ℕ)
    (hp : p ∉ freshSet j N) :
    trackBLinearPrimeCoeffOn freshSet coeff omega j N p = 0 := by
  simp [trackBLinearPrimeCoeffOn, hp]




theorem measurable_trackBLinearPrimeCoreRaw
    (freshSet : ℕ → ℕ → Finset ℕ)
    (coeff : Omega → ℕ → ℕ → ℕ → ℝ)
    (hcoeff : ∀ j N p, Measurable fun omega : Omega => coeff omega j N p)
    (j N : ℕ) :
    Measurable fun omega : Omega =>
      trackBLinearPrimeCoreRaw freshSet coeff omega j N := by
  classical
  unfold trackBLinearPrimeCoreRaw
  exact Finset.measurable_sum _ fun p _ =>
    (measurable_eps p).mul (hcoeff j N p)

theorem measurable_trackBLinearPrimeCore
    (freshSet : ℕ → ℕ → Finset ℕ)
    (coeff : Omega → ℕ → ℕ → ℕ → ℝ)
    (good : ℕ → Set Omega)
    (j N : ℕ)
    (hgood : MeasurableSet (good j))
    (hraw :
      Measurable fun omega : Omega =>
        trackBLinearPrimeCoreRaw freshSet coeff omega j N) :
    Measurable fun omega : Omega =>
      trackBLinearPrimeCore freshSet coeff good omega j N := by
  unfold trackBLinearPrimeCore
  exact Measurable.ite hgood hraw measurable_const

theorem measurableSet_trackBLinearPrimeThresholdExceedanceEvent
    (freshSet : ℕ → ℕ → Finset ℕ)
    (coeff : Omega → ℕ → ℕ → ℕ → ℝ)
    (good : ℕ → Set Omega)
    (M buffer : ℕ → ℝ)
    (j N : ℕ)
    (hgood : MeasurableSet (good j))
    (hraw :
      Measurable fun omega : Omega =>
        trackBLinearPrimeCoreRaw freshSet coeff omega j N) :
    MeasurableSet
      (trackBThresholdExceedanceEvent
        (trackBLinearPrimeCore freshSet coeff good) M buffer j N) := by
  unfold trackBThresholdExceedanceEvent
  exact measurableSet_le measurable_const
    (measurable_trackBLinearPrimeCore freshSet coeff good j N hgood hraw)




















noncomputable def trackBFreshPrimeLayer (lo hi : ℕ) : Finset ℕ :=
  (Finset.Icc lo hi).filter Nat.Prime

theorem mem_trackBFreshPrimeLayer {lo hi p : ℕ} :
    p ∈ trackBFreshPrimeLayer lo hi ↔ lo ≤ p ∧ p ≤ hi ∧ Nat.Prime p := by
  simp [trackBFreshPrimeLayer, and_assoc]


theorem trackBFreshPrimeLayer_disjoint_of_lt
    {lo₁ hi₁ lo₂ hi₂ : ℕ} (hsep : hi₁ < lo₂) :
    Disjoint (trackBFreshPrimeLayer lo₁ hi₁) (trackBFreshPrimeLayer lo₂ hi₂) := by
  classical
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  have hp_hi₁ : p ≤ hi₁ := (mem_trackBFreshPrimeLayer.mp hp₁).2.1
  have hlo₂_p : lo₂ ≤ p := (mem_trackBFreshPrimeLayer.mp hp₂).1
  omega

theorem trackBFreshPrimeLayer_disjoint_of_separated
    {lo₁ hi₁ lo₂ hi₂ : ℕ} (hsep : hi₁ < lo₂ ∨ hi₂ < lo₁) :
    Disjoint (trackBFreshPrimeLayer lo₁ hi₁) (trackBFreshPrimeLayer lo₂ hi₂) := by
  rcases hsep with hsep | hsep
  · exact trackBFreshPrimeLayer_disjoint_of_lt hsep
  · exact (trackBFreshPrimeLayer_disjoint_of_lt hsep).symm


def trackBNoFreshFactor (fresh : Finset ℕ) (m : ℕ) : Prop :=
  Disjoint (sfKernel m) fresh




noncomputable def trackBSquarefreeFreshCoeffSupport
    (fresh : Finset ℕ) (N p : ℕ) : Finset ℕ := by
  classical
  exact
    (Finset.Icc 1 (N / p)).filter fun m =>
      Squarefree m ∧ ¬ (p ∣ m) ∧ trackBNoFreshFactor fresh m ∧ p * m ≤ N

theorem mem_trackBSquarefreeFreshCoeffSupport
    {fresh : Finset ℕ} {N p m : ℕ} :
    m ∈ trackBSquarefreeFreshCoeffSupport fresh N p ↔
      1 ≤ m ∧ m ≤ N / p ∧ Squarefree m ∧ ¬ (p ∣ m) ∧
        trackBNoFreshFactor fresh m ∧ p * m ≤ N := by
  simp [trackBSquarefreeFreshCoeffSupport, and_assoc]

theorem trackBSquarefreeFreshCoeffSupport_pos
    {fresh : Finset ℕ} {N p m : ℕ}
    (hm : m ∈ trackBSquarefreeFreshCoeffSupport fresh N p) :
    0 < m := by
  exact lt_of_lt_of_le zero_lt_one (mem_trackBSquarefreeFreshCoeffSupport.mp hm).1

theorem trackBSquarefreeFreshCoeffSupport_squarefree
    {fresh : Finset ℕ} {N p m : ℕ}
    (hm : m ∈ trackBSquarefreeFreshCoeffSupport fresh N p) :
    Squarefree m :=
  (mem_trackBSquarefreeFreshCoeffSupport.mp hm).2.2.1

theorem trackBSquarefreeFreshCoeffSupport_not_dvd
    {fresh : Finset ℕ} {N p m : ℕ}
    (hm : m ∈ trackBSquarefreeFreshCoeffSupport fresh N p) :
    ¬ (p ∣ m) :=
  (mem_trackBSquarefreeFreshCoeffSupport.mp hm).2.2.2.1

theorem trackBSquarefreeFreshCoeffSupport_noFresh
    {fresh : Finset ℕ} {N p m : ℕ}
    (hm : m ∈ trackBSquarefreeFreshCoeffSupport fresh N p) :
    trackBNoFreshFactor fresh m :=
  (mem_trackBSquarefreeFreshCoeffSupport.mp hm).2.2.2.2.1




theorem trackBSquarefreeFreshCoeffSupport_card_le_div
    (fresh : Finset ℕ) (N p : ℕ) :
    (trackBSquarefreeFreshCoeffSupport fresh N p).card ≤ N / p := by
  classical
  calc
    (trackBSquarefreeFreshCoeffSupport fresh N p).card
        ≤ (Finset.Icc 1 (N / p)).card := by
      unfold trackBSquarefreeFreshCoeffSupport
      exact Finset.card_filter_le _ _
    _ = N / p := by
      simp








noncomputable def trackBSquarefreeFreshCoeff
    (fresh : Finset ℕ) (omega : Omega) (N p : ℕ) : ℝ :=
  ∑ m ∈ trackBSquarefreeFreshCoeffSupport fresh N p,
    f omega m / Real.sqrt (((p * m : ℕ) : ℝ))






theorem abs_trackBSquarefreeFreshCoeff_le_reciprocal_sum
    (fresh : Finset ℕ) (omega : Omega) (N p : ℕ) :
    |trackBSquarefreeFreshCoeff fresh omega N p| ≤
      ∑ m ∈ trackBSquarefreeFreshCoeffSupport fresh N p,
        (Real.sqrt (((p * m : ℕ) : ℝ)))⁻¹ := by
  classical
  unfold trackBSquarefreeFreshCoeff
  calc
    |∑ m ∈ trackBSquarefreeFreshCoeffSupport fresh N p,
        f omega m / Real.sqrt (((p * m : ℕ) : ℝ))|
        ≤
          ∑ m ∈ trackBSquarefreeFreshCoeffSupport fresh N p,
            |f omega m / Real.sqrt (((p * m : ℕ) : ℝ))| := by
      exact Finset.abs_sum_le_sum_abs _ _
    _ =
          ∑ m ∈ trackBSquarefreeFreshCoeffSupport fresh N p,
            (Real.sqrt (((p * m : ℕ) : ℝ)))⁻¹ := by
      refine Finset.sum_congr rfl ?_
      intro m _hm
      rw [abs_div, abs_f, abs_of_nonneg (Real.sqrt_nonneg _), one_div]



theorem trackBSquarefreeFreshCoeff_reciprocal_sum_le_card_mul_inv_sqrt
    (fresh : Finset ℕ) (N p : ℕ) (hp_pos : 0 < p) :
    (∑ m ∈ trackBSquarefreeFreshCoeffSupport fresh N p,
        (Real.sqrt (((p * m : ℕ) : ℝ)))⁻¹) ≤
      ((trackBSquarefreeFreshCoeffSupport fresh N p).card : ℝ) *
        (Real.sqrt ((p : ℕ) : ℝ))⁻¹ := by
  classical
  calc
    (∑ m ∈ trackBSquarefreeFreshCoeffSupport fresh N p,
        (Real.sqrt (((p * m : ℕ) : ℝ)))⁻¹)
        ≤
          ∑ m ∈ trackBSquarefreeFreshCoeffSupport fresh N p,
            (Real.sqrt ((p : ℕ) : ℝ))⁻¹ := by
      refine Finset.sum_le_sum ?_
      intro m hm
      have hm_one : 1 ≤ m := (mem_trackBSquarefreeFreshCoeffSupport.mp hm).1
      have hpm_nat : p ≤ p * m := by
        have hmul := Nat.mul_le_mul_left p hm_one
        simpa using hmul
      have hpm_real : ((p : ℕ) : ℝ) ≤ ((p * m : ℕ) : ℝ) := by
        exact_mod_cast hpm_nat
      have hsqrt :
          Real.sqrt ((p : ℕ) : ℝ) ≤ Real.sqrt (((p * m : ℕ) : ℝ)) :=
        Real.sqrt_le_sqrt hpm_real
      have hsqrt_pos : 0 < Real.sqrt ((p : ℕ) : ℝ) :=
        Real.sqrt_pos.2 (by exact_mod_cast hp_pos)
      simpa [one_div] using one_div_le_one_div_of_le hsqrt_pos hsqrt
    _ =
        ((trackBSquarefreeFreshCoeffSupport fresh N p).card : ℝ) *
          (Real.sqrt ((p : ℕ) : ℝ))⁻¹ := by
      simp [nsmul_eq_mul]



theorem trackBSquarefreeFreshCoeff_card_mul_inv_sqrt_le_div_mul_inv_sqrt
    (fresh : Finset ℕ) (N p : ℕ) :
    ((trackBSquarefreeFreshCoeffSupport fresh N p).card : ℝ) *
        (Real.sqrt ((p : ℕ) : ℝ))⁻¹ ≤
      ((N / p : ℕ) : ℝ) * (Real.sqrt ((p : ℕ) : ℝ))⁻¹ := by
  have hcard :
      ((trackBSquarefreeFreshCoeffSupport fresh N p).card : ℝ) ≤
        ((N / p : ℕ) : ℝ) := by
    exact_mod_cast trackBSquarefreeFreshCoeffSupport_card_le_div fresh N p
  exact mul_le_mul_of_nonneg_right hcard (inv_nonneg.mpr (Real.sqrt_nonneg _))



noncomputable def trackBSquarefreeFreshLinearCoeff
    (freshSet : ℕ → ℕ → Finset ℕ)
    (omega : Omega) (j N p : ℕ) : ℝ :=
  trackBSquarefreeFreshCoeff (freshSet j N) omega N p




theorem eps_mul_squarefreeFreshCoeff_term
    (omega : Omega) {fresh : Finset ℕ} {N p m : ℕ}
    (hp : Nat.Prime p)
    (hm : m ∈ trackBSquarefreeFreshCoeffSupport fresh N p) :
    eps omega p * (f omega m / Real.sqrt (((p * m : ℕ) : ℝ))) =
      f omega (p * m) / Real.sqrt (((p * m : ℕ) : ℝ)) := by
  have hm_pos : 0 < m := trackBSquarefreeFreshCoeffSupport_pos hm
  have hpm : ¬ p ∣ m := trackBSquarefreeFreshCoeffSupport_not_dvd hm
  rw [f_prime_mul_of_not_dvd omega hp hm_pos hpm]
  ring




noncomputable def trackBSquarefreeFreshPairContribution
    (fresh : Finset ℕ) (omega : Omega) (N : ℕ) : ℝ :=
  ∑ p ∈ fresh, ∑ m ∈ trackBSquarefreeFreshCoeffSupport fresh N p,
    f omega (p * m) / Real.sqrt (((p * m : ℕ) : ℝ))


noncomputable def trackBSquarefreeFreshPairs
    (fresh : Finset ℕ) (N : ℕ) : Finset (Sigma fun _p : ℕ => ℕ) :=
  fresh.sigma fun p => trackBSquarefreeFreshCoeffSupport fresh N p

theorem mem_trackBSquarefreeFreshPairs
    {fresh : Finset ℕ} {N : ℕ} {a : Sigma fun _p : ℕ => ℕ} :
    a ∈ trackBSquarefreeFreshPairs fresh N ↔
      a.1 ∈ fresh ∧ a.2 ∈ trackBSquarefreeFreshCoeffSupport fresh N a.1 := by
  simp [trackBSquarefreeFreshPairs]


theorem trackBSquarefreeFreshPairContribution_eq_sum_pairs
    (fresh : Finset ℕ) (omega : Omega) (N : ℕ) :
    trackBSquarefreeFreshPairContribution fresh omega N =
      ∑ a ∈ trackBSquarefreeFreshPairs fresh N,
        f omega (a.1 * a.2) / Real.sqrt (((a.1 * a.2 : ℕ) : ℝ)) := by
  classical
  unfold trackBSquarefreeFreshPairContribution trackBSquarefreeFreshPairs
  rw [Finset.sum_sigma']


noncomputable def trackBSquarefreeFreshProductSet
    (fresh : Finset ℕ) (N : ℕ) : Finset ℕ :=
  (trackBSquarefreeFreshPairs fresh N).image fun a => a.1 * a.2


noncomputable def trackBSquarefreeFreshProductContribution
    (fresh : Finset ℕ) (omega : Omega) (N : ℕ) : ℝ :=
  ∑ n ∈ trackBSquarefreeFreshProductSet fresh N,
    f omega n / Real.sqrt ((n : ℕ) : ℝ)


theorem trackBSquarefreeFreshPair_product_injective
    {fresh : Finset ℕ} {N : ℕ}
    (hprime : ∀ p, p ∈ fresh → Nat.Prime p) :
    Set.InjOn
      (fun a : Sigma fun _p : ℕ => ℕ => a.1 * a.2)
      (trackBSquarefreeFreshPairs fresh N) := by
  intro a ha b hb hab
  rcases a with ⟨p, m⟩
  rcases b with ⟨q, k⟩
  simp only at hab ⊢
  rcases (mem_trackBSquarefreeFreshPairs.mp ha) with ⟨hp_mem, hm_mem⟩
  rcases (mem_trackBSquarefreeFreshPairs.mp hb) with ⟨hq_mem, hk_mem⟩
  have hp_prime : Nat.Prime p := hprime p hp_mem
  have hq_prime : Nat.Prime q := hprime q hq_mem
  have hpq : p = q := by
    have hp_dvd_qk : p ∣ q * k := by
      rw [← hab]
      exact dvd_mul_right p m
    rcases hp_prime.dvd_mul.mp hp_dvd_qk with hp_dvd_q | hp_dvd_k
    · have hqp : q = p :=
        (hq_prime.dvd_iff_eq hp_prime.ne_one).mp hp_dvd_q
      exact hqp.symm
    · have hk_sf : Squarefree k :=
        trackBSquarefreeFreshCoeffSupport_squarefree hk_mem
      have hno : trackBNoFreshFactor fresh k :=
        trackBSquarefreeFreshCoeffSupport_noFresh hk_mem
      have hp_kernel : p ∈ sfKernel k :=
        (mem_sfKernel_iff_dvd_of_squarefree hk_sf hp_prime).mpr hp_dvd_k
      exact (Finset.disjoint_left.mp hno hp_kernel hp_mem).elim
  subst q
  have hmk : m = k := Nat.mul_left_cancel hp_prime.pos hab
  subst k
  rfl



theorem trackBSquarefreeFreshProductContribution_eq_pairContribution
    (fresh : Finset ℕ) (omega : Omega) (N : ℕ)
    (hprime : ∀ p, p ∈ fresh → Nat.Prime p) :
    trackBSquarefreeFreshProductContribution fresh omega N =
      trackBSquarefreeFreshPairContribution fresh omega N := by
  classical
  unfold trackBSquarefreeFreshProductContribution trackBSquarefreeFreshProductSet
  rw [Finset.sum_image (trackBSquarefreeFreshPair_product_injective hprime)]
  rw [← trackBSquarefreeFreshPairContribution_eq_sum_pairs]

theorem mem_trackBSquarefreeFreshProductSet
    {fresh : Finset ℕ} {N n : ℕ} :
    n ∈ trackBSquarefreeFreshProductSet fresh N ↔
      ∃ a ∈ trackBSquarefreeFreshPairs fresh N, a.1 * a.2 = n := by
  classical
  simp [trackBSquarefreeFreshProductSet]


theorem trackBSquarefreeFreshProductSet_squarefree
    {fresh : Finset ℕ} {N n : ℕ}
    (hprime : ∀ p, p ∈ fresh → Nat.Prime p)
    (hn : n ∈ trackBSquarefreeFreshProductSet fresh N) :
    Squarefree n := by
  rcases mem_trackBSquarefreeFreshProductSet.mp hn with ⟨a, ha, rfl⟩
  rcases a with ⟨p, m⟩
  rcases mem_trackBSquarefreeFreshPairs.mp ha with ⟨hp_mem, hm_mem⟩
  have hp_prime : Nat.Prime p := hprime p hp_mem
  have hm_sq : Squarefree m := trackBSquarefreeFreshCoeffSupport_squarefree hm_mem
  have hpm : ¬ p ∣ m := trackBSquarefreeFreshCoeffSupport_not_dvd hm_mem
  have hcop : Nat.Coprime p m := hp_prime.coprime_iff_not_dvd.mpr hpm
  exact (Nat.squarefree_mul hcop).mpr ⟨hp_prime.squarefree, hm_sq⟩

theorem trackBSquarefreeFreshProductContribution_eq_squarefreeWeightedSum
    (fresh : Finset ℕ) (omega : Omega) (N : ℕ)
    (hprime : ∀ p, p ∈ fresh → Nat.Prime p) :
    trackBSquarefreeFreshProductContribution fresh omega N =
      squarefreeWeightedSum (trackBSquarefreeFreshProductSet fresh N)
        (fun n => (Real.sqrt ((n : ℕ) : ℝ))⁻¹) omega := by
  classical
  unfold trackBSquarefreeFreshProductContribution squarefreeWeightedSum
  refine Finset.sum_congr rfl ?_
  intro n hn
  have hn_sq : Squarefree n :=
    trackBSquarefreeFreshProductSet_squarefree hprime hn
  rw [gSquarefree_of_squarefree omega hn_sq, div_eq_mul_inv, mul_comm]




theorem trackBLinearPrimeCoreRaw_sqfreeFreshCoeff_eq_pairContribution
    (freshSet : ℕ → ℕ → Finset ℕ) (omega : Omega) (j N : ℕ)
    (hprime : ∀ p, p ∈ freshSet j N → Nat.Prime p) :
    trackBLinearPrimeCoreRaw freshSet
        (trackBSquarefreeFreshLinearCoeff freshSet) omega j N =
      trackBSquarefreeFreshPairContribution (freshSet j N) omega N := by
  classical
  calc
    trackBLinearPrimeCoreRaw freshSet
        (trackBSquarefreeFreshLinearCoeff freshSet) omega j N
        =
      ∑ p ∈ freshSet j N,
        eps omega p *
          trackBSquarefreeFreshCoeff (freshSet j N) omega N p := by
        rfl
    _ =
      ∑ p ∈ freshSet j N,
        ∑ m ∈ trackBSquarefreeFreshCoeffSupport (freshSet j N) N p,
          eps omega p *
            (f omega m / Real.sqrt (((p * m : ℕ) : ℝ))) := by
        refine Finset.sum_congr rfl ?_
        intro p _hp
        unfold trackBSquarefreeFreshCoeff
        rw [Finset.mul_sum]
    _ =
      trackBSquarefreeFreshPairContribution (freshSet j N) omega N := by
        unfold trackBSquarefreeFreshPairContribution
        refine Finset.sum_congr rfl ?_
        intro p hp
        refine Finset.sum_congr rfl ?_
        intro m hm
        exact eps_mul_squarefreeFreshCoeff_term omega (hprime p hp) hm




theorem trackBLinearPrimeCoreRaw_sqfreeFreshCoeff_eq_productContribution
    (freshSet : ℕ → ℕ → Finset ℕ) (omega : Omega) (j N : ℕ)
    (hprime : ∀ p, p ∈ freshSet j N → Nat.Prime p) :
    trackBLinearPrimeCoreRaw freshSet
        (trackBSquarefreeFreshLinearCoeff freshSet) omega j N =
      trackBSquarefreeFreshProductContribution (freshSet j N) omega N := by
  rw [trackBLinearPrimeCoreRaw_sqfreeFreshCoeff_eq_pairContribution
    freshSet omega j N hprime]
  exact (trackBSquarefreeFreshProductContribution_eq_pairContribution
    (freshSet j N) omega N hprime).symm



theorem trackBLinearPrimeCoreRaw_sqfreeFreshCoeff_eq_squarefreeWeightedSum
    (freshSet : ℕ → ℕ → Finset ℕ) (omega : Omega) (j N : ℕ)
    (hprime : ∀ p, p ∈ freshSet j N → Nat.Prime p) :
    trackBLinearPrimeCoreRaw freshSet
        (trackBSquarefreeFreshLinearCoeff freshSet) omega j N =
      squarefreeWeightedSum (trackBSquarefreeFreshProductSet (freshSet j N) N)
        (fun n => (Real.sqrt ((n : ℕ) : ℝ))⁻¹) omega := by
  rw [trackBLinearPrimeCoreRaw_sqfreeFreshCoeff_eq_productContribution
    freshSet omega j N hprime]
  exact trackBSquarefreeFreshProductContribution_eq_squarefreeWeightedSum
    (freshSet j N) omega N hprime


@[simp] theorem trackBLinearPrimeCore_sqfreeFreshCoeff_eq_zero_of_not_mem
    (freshSet : ℕ → ℕ → Finset ℕ) (good : ℕ → Set Omega)
    (omega : Omega) (j N : ℕ)
    (hgood : omega ∉ good j) :
    trackBLinearPrimeCore freshSet
        (trackBSquarefreeFreshLinearCoeff freshSet) good omega j N = 0 := by
  simp [trackBLinearPrimeCore, hgood]



theorem measurable_trackBSquarefreeFreshLinearCoeff
    (freshSet : ℕ → ℕ → Finset ℕ) (j N p : ℕ) :
    Measurable fun omega : Omega =>
      trackBSquarefreeFreshLinearCoeff freshSet omega j N p := by
  classical
  unfold trackBSquarefreeFreshLinearCoeff trackBSquarefreeFreshCoeff
  exact Finset.measurable_sum _ fun m _ =>
    (measurable_f m).div_const _



theorem measurable_trackBLinearPrimeCoreRaw_sqfreeFreshCoeff
    (freshSet : ℕ → ℕ → Finset ℕ) (j N : ℕ) :
    Measurable fun omega : Omega =>
      trackBLinearPrimeCoreRaw freshSet
        (trackBSquarefreeFreshLinearCoeff freshSet) omega j N :=
  measurable_trackBLinearPrimeCoreRaw freshSet
    (trackBSquarefreeFreshLinearCoeff freshSet)
    (measurable_trackBSquarefreeFreshLinearCoeff freshSet) j N


theorem measurableSet_trackBThresholdExceedanceEvent_sqfreeFreshCoeff
    (freshSet : ℕ → ℕ → Finset ℕ) (good : ℕ → Set Omega)
    (M buffer : ℕ → ℝ) (j N : ℕ)
    (hgood : MeasurableSet (good j)) :
    MeasurableSet
      (trackBThresholdExceedanceEvent
        (trackBLinearPrimeCore freshSet
          (trackBSquarefreeFreshLinearCoeff freshSet) good)
        M buffer j N) :=
  measurableSet_trackBLinearPrimeThresholdExceedanceEvent freshSet
    (trackBSquarefreeFreshLinearCoeff freshSet) good M buffer j N hgood
    (measurable_trackBLinearPrimeCoreRaw_sqfreeFreshCoeff freshSet j N)













noncomputable def trackBLinearPrimeMeshIndexSet (Q : ℕ → ℕ) (j : ℕ) : Finset ℕ :=
  Finset.Icc 1 (Q j)


theorem trackBLinearPrimeMeshIndexSet_card (Q : ℕ → ℕ) (j : ℕ) :
    (trackBLinearPrimeMeshIndexSet Q j).card = Q j := by
  simp [trackBLinearPrimeMeshIndexSet]


noncomputable def trackBLinearPrimeMeshTestSet
    (Q : ℕ → ℕ) (point : ℕ → ℕ → ℕ) (j : ℕ) : Finset ℕ :=
  (trackBLinearPrimeMeshIndexSet Q j).image (point j)

theorem mem_trackBLinearPrimeMeshTestSet
    {Q : ℕ → ℕ} {point : ℕ → ℕ → ℕ} {j N : ℕ} :
    N ∈ trackBLinearPrimeMeshTestSet Q point j ↔
      ∃ r ∈ trackBLinearPrimeMeshIndexSet Q j, point j r = N := by
  simp [trackBLinearPrimeMeshTestSet]

theorem trackBLinearPrimeMeshTestSet_card_of_injOn
    (Q : ℕ → ℕ) (point : ℕ → ℕ → ℕ) (j : ℕ)
    (hinj : Set.InjOn (point j) (trackBLinearPrimeMeshIndexSet Q j : Set ℕ)) :
    (trackBLinearPrimeMeshTestSet Q point j).card = Q j := by
  rw [trackBLinearPrimeMeshTestSet]
  rw [Finset.card_image_of_injOn]
  · exact trackBLinearPrimeMeshIndexSet_card Q j
  · simpa using hinj

theorem trackBLinearPrimeMesh_injOn_of_strict
    (Q : ℕ → ℕ) (point : ℕ → ℕ → ℕ) (j : ℕ)
    (hstrict :
      ∀ ⦃r s⦄, r ∈ trackBLinearPrimeMeshIndexSet Q j →
        s ∈ trackBLinearPrimeMeshIndexSet Q j → r < s → point j r < point j s) :
    Set.InjOn (point j) (trackBLinearPrimeMeshIndexSet Q j : Set ℕ) := by
  intro r hr s hs hEq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hp : point j r < point j s := hstrict (by simpa using hr) (by simpa using hs) hlt
    rw [hEq] at hp
    exact (lt_irrefl _ hp).elim
  · have hp : point j s < point j r := hstrict (by simpa using hs) (by simpa using hr) hgt
    rw [hEq] at hp
    exact (lt_irrefl _ hp).elim

theorem trackBLinearPrimeMeshTestSet_in_block_of_point_in_block
    (lo hi Q : ℕ → ℕ) (point : ℕ → ℕ → ℕ) (j : ℕ)
    (hpoint :
      ∀ r, r ∈ trackBLinearPrimeMeshIndexSet Q j →
        point j r ∈ Finset.Icc (lo j) (hi j)) :
    ∀ N, N ∈ trackBLinearPrimeMeshTestSet Q point j → N ∈ Finset.Icc (lo j) (hi j) := by
  intro N hN
  rcases mem_trackBLinearPrimeMeshTestSet.mp hN with ⟨r, hr, rfl⟩
  exact hpoint r hr






noncomputable def trackBLinearPrimeScheduledFreshSet
    (Q : ℕ → ℕ) (point freshLo freshHi : ℕ → ℕ → ℕ)
    (j N : ℕ) : Finset ℕ :=
  ((trackBLinearPrimeMeshIndexSet Q j).filter fun r => point j r = N).biUnion
    fun r => trackBFreshPrimeLayer (freshLo j r) (freshHi j r)

theorem mem_trackBLinearPrimeScheduledFreshSet
    {Q : ℕ → ℕ} {point freshLo freshHi : ℕ → ℕ → ℕ}
    {j N p : ℕ} :
    p ∈ trackBLinearPrimeScheduledFreshSet Q point freshLo freshHi j N ↔
      ∃ r ∈ trackBLinearPrimeMeshIndexSet Q j,
        point j r = N ∧ p ∈ trackBFreshPrimeLayer (freshLo j r) (freshHi j r) := by
  classical
  simp [trackBLinearPrimeScheduledFreshSet, and_assoc]

theorem trackBLinearPrimeScheduledFreshSet_prime
    {Q : ℕ → ℕ} {point freshLo freshHi : ℕ → ℕ → ℕ}
    {j N p : ℕ}
    (hp : p ∈ trackBLinearPrimeScheduledFreshSet Q point freshLo freshHi j N) :
    Nat.Prime p := by
  rcases mem_trackBLinearPrimeScheduledFreshSet.mp hp with ⟨r, _hr, _hpoint, hp_layer⟩
  exact (mem_trackBFreshPrimeLayer.mp hp_layer).2.2



theorem trackBLinearPrimeScheduledFreshSet_disjoint_of_interval_disjoint
    {Q : ℕ → ℕ} {point freshLo freshHi : ℕ → ℕ → ℕ}
    {j N N' : ℕ}
    (_hN : N ∈ trackBLinearPrimeMeshTestSet Q point j)
    (_hN' : N' ∈ trackBLinearPrimeMeshTestSet Q point j)
    (hne : N ≠ N')
    (hsep :
      ∀ r s, r ∈ trackBLinearPrimeMeshIndexSet Q j →
        s ∈ trackBLinearPrimeMeshIndexSet Q j → r ≠ s →
          freshHi j r < freshLo j s ∨ freshHi j s < freshLo j r) :
    Disjoint
      (trackBLinearPrimeScheduledFreshSet Q point freshLo freshHi j N)
      (trackBLinearPrimeScheduledFreshSet Q point freshLo freshHi j N') := by
  classical
  rw [Finset.disjoint_left]
  intro p hp hp'
  rcases mem_trackBLinearPrimeScheduledFreshSet.mp hp with
    ⟨r, hr, hpoint, hp_layer⟩
  rcases mem_trackBLinearPrimeScheduledFreshSet.mp hp' with
    ⟨s, hs, hpoint', hp_layer'⟩
  have hrs : r ≠ s := by
    intro hrs
    apply hne
    rw [← hpoint, ← hpoint', hrs]
  have hdisj :
      Disjoint
        (trackBFreshPrimeLayer (freshLo j r) (freshHi j r))
        (trackBFreshPrimeLayer (freshLo j s) (freshHi j s)) :=
    trackBFreshPrimeLayer_disjoint_of_separated (hsep r s hr hs hrs)
  exact (Finset.disjoint_left.mp hdisj hp_layer hp_layer').elim


noncomputable def trackBLinearPrimeScheduledFreshCoeff
    (Q : ℕ → ℕ) (point freshLo freshHi : ℕ → ℕ → ℕ)
    (omega : Omega) (j N p : ℕ) : ℝ :=
  trackBSquarefreeFreshLinearCoeff
    (trackBLinearPrimeScheduledFreshSet Q point freshLo freshHi) omega j N p


noncomputable def trackBLinearPrimeScheduledCoreRaw
    (Q : ℕ → ℕ) (point freshLo freshHi : ℕ → ℕ → ℕ)
    (omega : Omega) (j N : ℕ) : ℝ :=
  trackBLinearPrimeCoreRaw
    (trackBLinearPrimeScheduledFreshSet Q point freshLo freshHi)
    (trackBLinearPrimeScheduledFreshCoeff Q point freshLo freshHi) omega j N


noncomputable def trackBLinearPrimeScheduledCore
    (Q : ℕ → ℕ) (point freshLo freshHi : ℕ → ℕ → ℕ)
    (good : ℕ → Set Omega) (omega : Omega) (j N : ℕ) : ℝ :=
  trackBLinearPrimeCore
    (trackBLinearPrimeScheduledFreshSet Q point freshLo freshHi)
    (trackBLinearPrimeScheduledFreshCoeff Q point freshLo freshHi) good omega j N


noncomputable def trackBLinearPrimeScheduledRemainder
    (Q : ℕ → ℕ) (point freshLo freshHi : ℕ → ℕ → ℕ)
    (good : ℕ → Set Omega) (omega : Omega) (j N : ℕ) : ℝ :=
  trackBLinearPrimeRemainder
    (trackBLinearPrimeScheduledFreshSet Q point freshLo freshHi)
    (trackBLinearPrimeScheduledFreshCoeff Q point freshLo freshHi) good omega j N


noncomputable def trackBLinearPrimeScheduledVariance
    (Q : ℕ → ℕ) (point freshLo freshHi : ℕ → ℕ → ℕ)
    (omega : Omega) (j N : ℕ) : ℝ :=
  trackBLinearPrimeVariance
    (trackBLinearPrimeScheduledFreshSet Q point freshLo freshHi)
    (trackBLinearPrimeScheduledFreshCoeff Q point freshLo freshHi) omega j N


noncomputable def trackBLinearPrimeScheduledCovariance
    (Q : ℕ → ℕ) (point freshLo freshHi : ℕ → ℕ → ℕ)
    (omega : Omega) (j N N' : ℕ) : ℝ :=
  trackBLinearPrimeCovariance
    (trackBLinearPrimeScheduledFreshSet Q point freshLo freshHi)
    (trackBLinearPrimeScheduledFreshCoeff Q point freshLo freshHi) omega j N N'






theorem trackBLinearPrimeScheduledCovariance_abs_le_of_disjoint
    (Q : ℕ → ℕ) (point freshLo freshHi : ℕ → ℕ → ℕ)
    (omega : Omega) (j N N' : ℕ)
    (rho V : ℕ → ℝ)
    (hdisj :
      Disjoint
        (trackBLinearPrimeScheduledFreshSet Q point freshLo freshHi j N)
        (trackBLinearPrimeScheduledFreshSet Q point freshLo freshHi j N'))
    (hbudget_nonneg : 0 ≤ rho j * V j) :
    |trackBLinearPrimeScheduledCovariance Q point freshLo freshHi omega j N N'|
      ≤ rho j * V j :=
  trackBLinearPrimeCovariance_abs_le_of_disjoint
    (trackBLinearPrimeScheduledFreshSet Q point freshLo freshHi)
    (trackBLinearPrimeScheduledFreshCoeff Q point freshLo freshHi)
    omega j N N' rho V hdisj hbudget_nonneg





theorem measurableSet_trackBThresholdExceedanceEvent_scheduledCore
    (Q : ℕ → ℕ) (point freshLo freshHi : ℕ → ℕ → ℕ)
    (good : ℕ → Set Omega) (M buffer : ℕ → ℝ)
    (j N : ℕ)
    (hgood : MeasurableSet (good j)) :
    MeasurableSet
      (trackBThresholdExceedanceEvent
        (trackBLinearPrimeScheduledCore Q point freshLo freshHi good)
        M buffer j N) := by
  unfold trackBLinearPrimeScheduledCore trackBLinearPrimeScheduledFreshCoeff
  exact
    measurableSet_trackBThresholdExceedanceEvent_sqfreeFreshCoeff
      (trackBLinearPrimeScheduledFreshSet Q point freshLo freshHi)
      good M buffer j N hgood






theorem trackBLinearPrimeScheduledOverlapMany_subset_remainderBadMany
    (Q : ℕ → ℕ) (point freshLo freshHi : ℕ → ℕ → ℕ)
    (good : ℕ → Set Omega) (M buffer : ℕ → ℝ) (r : ℕ → ℕ) (j : ℕ) :
    trackBThresholdOverlapMany
        (trackBLinearPrimeMeshTestSet Q point)
        (trackBLinearPrimeScheduledCore Q point freshLo freshHi good)
        (trackBLinearPrimeScheduledRemainder Q point freshLo freshHi good)
        M buffer r j ⊆
      {omega |
        r j ≤
          (trackBThresholdRemainderBadSet
            (trackBLinearPrimeMeshTestSet Q point)
            (trackBLinearPrimeScheduledRemainder Q point freshLo freshHi good)
            buffer omega j).card} :=
  trackBThresholdOverlapMany_subset_remainderBadMany
    (trackBLinearPrimeMeshTestSet Q point)
    (trackBLinearPrimeScheduledCore Q point freshLo freshHi good)
    (trackBLinearPrimeScheduledRemainder Q point freshLo freshHi good)
    M buffer r j



theorem measure_trackBLinearPrimeScheduledOverlapMany_le_remainderBadMany
    (Q : ℕ → ℕ) (point freshLo freshHi : ℕ → ℕ → ℕ)
    (good : ℕ → Set Omega) (M buffer : ℕ → ℝ) (r : ℕ → ℕ) (j : ℕ) :
    mu
        (trackBThresholdOverlapMany
          (trackBLinearPrimeMeshTestSet Q point)
          (trackBLinearPrimeScheduledCore Q point freshLo freshHi good)
          (trackBLinearPrimeScheduledRemainder Q point freshLo freshHi good)
          M buffer r j) ≤
      mu
        {omega |
          r j ≤
            (trackBThresholdRemainderBadSet
              (trackBLinearPrimeMeshTestSet Q point)
              (trackBLinearPrimeScheduledRemainder Q point freshLo freshHi good)
              buffer omega j).card} :=
  measure_mono
    (trackBLinearPrimeScheduledOverlapMany_subset_remainderBadMany
      Q point freshLo freshHi good M buffer r j)






noncomputable def trackBLinearPrimeRawRemainderSecondMomentBudget
    (testSet : ℕ → Finset ℕ)
    (buffer : ℕ → ℝ) (rawSecond : ℕ → ℕ → ℝ) (j : ℕ) : ℝ≥0∞ :=
  ∑ N ∈ testSet j, ENNReal.ofReal (rawSecond j N / (buffer j) ^ 2)





structure TrackBLinearPrimeScheduledRemainderBadManyCertificate
    (Q : ℕ → ℕ) (point freshLo freshHi : ℕ → ℕ → ℕ)
    (good : ℕ → Set Omega) (buffer : ℕ → ℝ)
    (r : ℕ → ℕ) (failOverlap : ℕ → ℝ≥0∞) : Prop where
  prob_remainder_bad_many :
    ∀ j,
      mu
          {omega |
            r j ≤
              (trackBThresholdRemainderBadSet
                (trackBLinearPrimeMeshTestSet Q point)
                (trackBLinearPrimeScheduledRemainder Q point freshLo freshHi good)
                buffer omega j).card} ≤
        failOverlap j



theorem prob_scheduledOverlapMany_le_of_remainderBadManyCertificate
    (Q : ℕ → ℕ) (point freshLo freshHi : ℕ → ℕ → ℕ)
    (good : ℕ → Set Omega) (M buffer : ℕ → ℝ)
    (r : ℕ → ℕ) (failOverlap : ℕ → ℝ≥0∞)
    (h :
      TrackBLinearPrimeScheduledRemainderBadManyCertificate
        Q point freshLo freshHi good buffer r failOverlap) :
    ∀ j,
      mu
          (trackBThresholdOverlapMany
            (trackBLinearPrimeMeshTestSet Q point)
            (trackBLinearPrimeScheduledCore Q point freshLo freshHi good)
            (trackBLinearPrimeScheduledRemainder Q point freshLo freshHi good)
            M buffer r j) ≤
        failOverlap j := by
  intro j
  exact le_trans
    (measure_trackBLinearPrimeScheduledOverlapMany_le_remainderBadMany
      Q point freshLo freshHi good M buffer r j)
    (h.prob_remainder_bad_many j)



noncomputable def trackBLinearPrimeScheduledRemainderBadManyCertificate_of_single
    (Q : ℕ → ℕ) (point freshLo freshHi : ℕ → ℕ → ℕ)
    (good : ℕ → Set Omega) (buffer : ℕ → ℝ)
    (r : ℕ → ℕ) (singleFail failOverlap : ℕ → ℝ≥0∞)
    (r_pos : ∀ j, 0 < r j)
    (one_point_remainder_bad :
      ∀ j N, N ∈ trackBLinearPrimeMeshTestSet Q point j →
        mu
            {omega |
              trackBLinearPrimeScheduledRemainder
                  Q point freshLo freshHi good omega j N < -buffer j}
          ≤ singleFail j)
    (union_budget :
      ∀ j,
        (∑ _N ∈ trackBLinearPrimeMeshTestSet Q point j, singleFail j) ≤
          failOverlap j) :
    TrackBLinearPrimeScheduledRemainderBadManyCertificate
      Q point freshLo freshHi good buffer r failOverlap where
  prob_remainder_bad_many := by
    intro j
    calc
      mu
          {omega |
            r j ≤
              (trackBThresholdRemainderBadSet
                (trackBLinearPrimeMeshTestSet Q point)
                (trackBLinearPrimeScheduledRemainder Q point freshLo freshHi good)
                buffer omega j).card}
          ≤
            ∑ N ∈ trackBLinearPrimeMeshTestSet Q point j,
              mu
                {omega |
                  trackBLinearPrimeScheduledRemainder
                      Q point freshLo freshHi good omega j N < -buffer j} := by
        exact
          measure_trackBThresholdRemainderBadMany_le_sum_single
            (trackBLinearPrimeMeshTestSet Q point)
            (trackBLinearPrimeScheduledRemainder Q point freshLo freshHi good)
            buffer r j (r_pos j)
      _ ≤ ∑ N ∈ trackBLinearPrimeMeshTestSet Q point j, singleFail j := by
        refine Finset.sum_le_sum ?_
        intro N hN
        exact one_point_remainder_bad j N hN
      _ ≤ failOverlap j := union_budget j





noncomputable def trackBLinearPrimeScheduledRemainderBadManyCertificate_of_single_injOn
    (Q : ℕ → ℕ) (point freshLo freshHi : ℕ → ℕ → ℕ)
    (good : ℕ → Set Omega) (buffer : ℕ → ℝ)
    (r : ℕ → ℕ) (singleFail failOverlap : ℕ → ℝ≥0∞)
    (r_pos : ∀ j, 0 < r j)
    (mesh_inj :
      ∀ j, Set.InjOn (point j) (trackBLinearPrimeMeshIndexSet Q j : Set ℕ))
    (one_point_remainder_bad :
      ∀ j N, N ∈ trackBLinearPrimeMeshTestSet Q point j →
        mu
            {omega |
              trackBLinearPrimeScheduledRemainder
                  Q point freshLo freshHi good omega j N < -buffer j}
          ≤ singleFail j)
    (union_budget :
      ∀ j, (Q j) • singleFail j ≤ failOverlap j) :
    TrackBLinearPrimeScheduledRemainderBadManyCertificate
      Q point freshLo freshHi good buffer r failOverlap :=
  trackBLinearPrimeScheduledRemainderBadManyCertificate_of_single
    Q point freshLo freshHi good buffer r singleFail failOverlap r_pos
    one_point_remainder_bad
    (fun j => by
      have hcard :
          (trackBLinearPrimeMeshTestSet Q point j).card = Q j :=
        trackBLinearPrimeMeshTestSet_card_of_injOn Q point j (mesh_inj j)
      simpa [hcard] using union_budget j)




noncomputable def trackBLinearPrimeScheduledRemainderBadManyCertificate_of_single_strict
    (Q : ℕ → ℕ) (point freshLo freshHi : ℕ → ℕ → ℕ)
    (good : ℕ → Set Omega) (buffer : ℕ → ℝ)
    (r : ℕ → ℕ) (singleFail failOverlap : ℕ → ℝ≥0∞)
    (r_pos : ∀ j, 0 < r j)
    (point_strict :
      ∀ j ⦃r s⦄, r ∈ trackBLinearPrimeMeshIndexSet Q j →
        s ∈ trackBLinearPrimeMeshIndexSet Q j → r < s → point j r < point j s)
    (one_point_remainder_bad :
      ∀ j N, N ∈ trackBLinearPrimeMeshTestSet Q point j →
        mu
            {omega |
              trackBLinearPrimeScheduledRemainder
                  Q point freshLo freshHi good omega j N < -buffer j}
          ≤ singleFail j)
    (union_budget :
      ∀ j, (Q j) • singleFail j ≤ failOverlap j) :
    TrackBLinearPrimeScheduledRemainderBadManyCertificate
      Q point freshLo freshHi good buffer r failOverlap :=
  trackBLinearPrimeScheduledRemainderBadManyCertificate_of_single_injOn
    Q point freshLo freshHi good buffer r singleFail failOverlap r_pos
    (fun j => trackBLinearPrimeMesh_injOn_of_strict Q point j (point_strict j))
    one_point_remainder_bad union_budget


theorem normSum_ge_of_trackBLinearPrimeCore_ge_of_remainder_ge
    (freshSet : ℕ → ℕ → Finset ℕ)
    (coeff : Omega → ℕ → ℕ → ℕ → ℝ)
    (good : ℕ → Set Omega)
    (M buffer : ℕ → ℝ)
    (omega : Omega) (j N : ℕ)
    (hcore :
      M j + buffer j ≤
        trackBLinearPrimeCore freshSet coeff good omega j N)
    (hrem :
      -buffer j ≤
        trackBLinearPrimeRemainder freshSet coeff good omega j N) :
    M j ≤ normSum omega N := by
  unfold trackBLinearPrimeRemainder at hrem
  linarith






structure TrackBLinearPrimeThresholdCertificate where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  M : ℕ → ℝ
  buffer : ℕ → ℝ
  testSet : ℕ → Finset ℕ
  freshSet : ℕ → ℕ → Finset ℕ
  coeff : Omega → ℕ → ℕ → ℕ → ℝ
  good : ℕ → Set Omega
  r : ℕ → ℕ
  failGood : ℕ → ℝ≥0∞
  failOverlap : ℕ → ℝ≥0∞
  countMean : ℕ → ℝ
  countSecond : ℕ → ℝ
  V : ℕ → ℝ
  flat : ℕ → ℝ
  rho : ℕ → ℝ
  r_pos : ∀ j, 0 < r j
  countMean_pos : ∀ j, 0 < countMean j
  r_le_half_countMean : ∀ j, (r j : ℝ) ≤ countMean j / 2
  testSet_in_block :
    ∀ j N, N ∈ testSet j → N ∈ Finset.Icc (lo j) (hi j)
  variance_floor :
    ∀ omega j N, omega ∈ good j → N ∈ testSet j →
      V j ≤ trackBLinearPrimeVariance freshSet coeff omega j N
  coeff_flat :
    ∀ omega j N p, omega ∈ good j → N ∈ testSet j →
      p ∈ freshSet j N → |coeff omega j N p| ≤ flat j
  covariance_bound :
    ∀ omega j N N', omega ∈ good j → N ∈ testSet j → N' ∈ testSet j →
      N ≠ N' →
        |trackBLinearPrimeCovariance freshSet coeff omega j N N'|
          ≤ rho j * V j
  lo_tendsto_atTop : Tendsto lo atTop atTop
  M_tendsto_atTop : Tendsto M atTop atTop
  count_centered_second_integrable :
    ∀ j,
      Integrable
        (fun omega =>
          (trackBThresholdExceedanceCountReal testSet
              (trackBLinearPrimeCore freshSet coeff good) M buffer j omega -
            ∫ omega',
              trackBThresholdExceedanceCountReal testSet
                (trackBLinearPrimeCore freshSet coeff good) M buffer j omega'
                ∂mu) ^ 2)
        mu
  count_mean_lower :
    ∀ j,
      countMean j ≤
        ∫ omega,
          trackBThresholdExceedanceCountReal testSet
            (trackBLinearPrimeCore freshSet coeff good) M buffer j omega ∂mu
  count_centered_second_upper :
    ∀ j,
      (∫ omega,
          (trackBThresholdExceedanceCountReal testSet
              (trackBLinearPrimeCore freshSet coeff good) M buffer j omega -
            ∫ omega',
              trackBThresholdExceedanceCountReal testSet
                (trackBLinearPrimeCore freshSet coeff good) M buffer j omega'
                ∂mu) ^ 2 ∂mu)
        ≤ countSecond j
  fail_summable :
    (∑' j,
      (failGood j +
        ENNReal.ofReal (4 * countSecond j / countMean j ^ 2) +
        failOverlap j)) ≠ ⊤
  prob_good_compl :
    ∀ j, mu (good j)ᶜ ≤ failGood j
  prob_overlap_many :
    ∀ j,
      mu
          (trackBThresholdOverlapMany testSet
            (trackBLinearPrimeCore freshSet coeff good)
            (trackBLinearPrimeRemainder freshSet coeff good)
            M buffer r j) ≤
        failOverlap j



noncomputable def trackBThresholdAbundanceCertificate_of_linearPrime
    (h : TrackBLinearPrimeThresholdCertificate) :
    TrackBThresholdAbundanceCertificate where
  lo := h.lo
  hi := h.hi
  M := h.M
  buffer := h.buffer
  testSet := h.testSet
  core := trackBLinearPrimeCore h.freshSet h.coeff h.good
  remainder := trackBLinearPrimeRemainder h.freshSet h.coeff h.good
  good := h.good
  r := h.r
  failGood := h.failGood
  failOverlap := h.failOverlap
  countMean := h.countMean
  countSecond := h.countSecond
  r_pos := h.r_pos
  countMean_pos := h.countMean_pos
  r_le_half_countMean := h.r_le_half_countMean
  testSet_in_block := h.testSet_in_block
  absorb := by
    intro omega j N _hN hcore hrem
    exact
      normSum_ge_of_trackBLinearPrimeCore_ge_of_remainder_ge
        h.freshSet h.coeff h.good h.M h.buffer omega j N hcore hrem
  lo_tendsto_atTop := h.lo_tendsto_atTop
  M_tendsto_atTop := h.M_tendsto_atTop
  count_centered_second_integrable := h.count_centered_second_integrable
  count_mean_lower := h.count_mean_lower
  count_centered_second_upper := h.count_centered_second_upper
  fail_summable := h.fail_summable
  prob_good_compl := h.prob_good_compl
  prob_overlap_many := h.prob_overlap_many






structure TrackBLinearPrimeUniformTailProbabilityCertificate where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  M : ℕ → ℝ
  buffer : ℕ → ℝ
  testSet : ℕ → Finset ℕ
  freshSet : ℕ → ℕ → Finset ℕ
  coeff : Omega → ℕ → ℕ → ℕ → ℝ
  good : ℕ → Set Omega
  r : ℕ → ℕ
  failGood : ℕ → ℝ≥0∞
  failOverlap : ℕ → ℝ≥0∞
  beta : ℕ → ℝ
  tailUpper : ℕ → ℝ
  pairUpper : ℕ → ℝ
  countMean : ℕ → ℝ
  countRawSecond : ℕ → ℝ
  V : ℕ → ℝ
  flat : ℕ → ℝ
  rho : ℕ → ℝ
  r_pos : ∀ j, 0 < r j
  countMean_pos : ∀ j, 0 < countMean j
  r_le_half_countMean : ∀ j, (r j : ℝ) ≤ countMean j / 2
  testSet_in_block :
    ∀ j N, N ∈ testSet j → N ∈ Finset.Icc (lo j) (hi j)
  variance_floor :
    ∀ omega j N, omega ∈ good j → N ∈ testSet j →
      V j ≤ trackBLinearPrimeVariance freshSet coeff omega j N
  coeff_flat :
    ∀ omega j N p, omega ∈ good j → N ∈ testSet j →
      p ∈ freshSet j N → |coeff omega j N p| ≤ flat j
  covariance_bound :
    ∀ omega j N N', omega ∈ good j → N ∈ testSet j → N' ∈ testSet j →
      N ≠ N' →
        |trackBLinearPrimeCovariance freshSet coeff omega j N N'|
          ≤ rho j * V j
  lo_tendsto_atTop : Tendsto lo atTop atTop
  M_tendsto_atTop : Tendsto M atTop atTop
  exceedance_measurable :
    ∀ j N, MeasurableSet
      (trackBThresholdExceedanceEvent
        (trackBLinearPrimeCore freshSet coeff good) M buffer j N)
  countMean_le_beta_sum :
    ∀ j,
      countMean j ≤
        ∑ _N ∈ testSet j, beta j
  pairBudget_le_countRawSecond :
    ∀ j,
      (∑ N ∈ testSet j, ∑ N' ∈ testSet j,
        if N = N' then tailUpper j else pairUpper j)
        ≤ countRawSecond j
  beta_le_tail_prob :
    ∀ (j N : ℕ), N ∈ testSet j →
      beta j ≤
        mu.real
          (trackBThresholdExceedanceEvent
            (trackBLinearPrimeCore freshSet coeff good) M buffer j N)
  tail_prob_le_tailUpper :
    ∀ (j N : ℕ), N ∈ testSet j →
      mu.real
          (trackBThresholdExceedanceEvent
            (trackBLinearPrimeCore freshSet coeff good) M buffer j N)
        ≤ tailUpper j
  offdiag_pair_prob_le_pairUpper :
    ∀ (j N N' : ℕ), N ∈ testSet j → N' ∈ testSet j → N ≠ N' →
      mu.real
          (trackBThresholdPairExceedanceEvent
            (trackBLinearPrimeCore freshSet coeff good) M buffer j N N')
        ≤ pairUpper j
  fail_summable :
    (∑' j,
      (failGood j +
        ENNReal.ofReal (4 * (4 * countRawSecond j) / countMean j ^ 2) +
        failOverlap j)) ≠ ⊤
  prob_good_compl :
    ∀ j, mu (good j)ᶜ ≤ failGood j
  prob_overlap_many :
    ∀ j,
      mu
          (trackBThresholdOverlapMany testSet
            (trackBLinearPrimeCore freshSet coeff good)
            (trackBLinearPrimeRemainder freshSet coeff good)
            M buffer r j) ≤
        failOverlap j



noncomputable def trackBThresholdUniformTailProbabilityCertificate_of_linearPrime
    (h : TrackBLinearPrimeUniformTailProbabilityCertificate) :
    TrackBThresholdUniformTailProbabilityCertificate where
  lo := h.lo
  hi := h.hi
  M := h.M
  buffer := h.buffer
  testSet := h.testSet
  core := trackBLinearPrimeCore h.freshSet h.coeff h.good
  remainder := trackBLinearPrimeRemainder h.freshSet h.coeff h.good
  good := h.good
  r := h.r
  failGood := h.failGood
  failOverlap := h.failOverlap
  beta := h.beta
  tailUpper := h.tailUpper
  pairUpper := h.pairUpper
  countMean := h.countMean
  countRawSecond := h.countRawSecond
  r_pos := h.r_pos
  countMean_pos := h.countMean_pos
  r_le_half_countMean := h.r_le_half_countMean
  testSet_in_block := h.testSet_in_block
  absorb := by
    intro omega j N _hN hcore hrem
    exact
      normSum_ge_of_trackBLinearPrimeCore_ge_of_remainder_ge
        h.freshSet h.coeff h.good h.M h.buffer omega j N hcore hrem
  lo_tendsto_atTop := h.lo_tendsto_atTop
  M_tendsto_atTop := h.M_tendsto_atTop
  exceedance_measurable := h.exceedance_measurable
  countMean_le_beta_sum := h.countMean_le_beta_sum
  pairBudget_le_countRawSecond := h.pairBudget_le_countRawSecond
  beta_le_tail_prob := h.beta_le_tail_prob
  tail_prob_le_tailUpper := h.tail_prob_le_tailUpper
  offdiag_pair_prob_le_pairUpper := h.offdiag_pair_prob_le_pairUpper
  fail_summable := h.fail_summable
  prob_good_compl := h.prob_good_compl
  prob_overlap_many := h.prob_overlap_many







structure TrackBLinearPrimeCovarianceTailCertificate where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  M : ℕ → ℝ
  buffer : ℕ → ℝ
  testSet : ℕ → Finset ℕ
  freshSet : ℕ → ℕ → Finset ℕ
  coeff : Omega → ℕ → ℕ → ℕ → ℝ
  good : ℕ → Set Omega
  r : ℕ → ℕ
  failGood : ℕ → ℝ≥0∞
  failOverlap : ℕ → ℝ≥0∞
  beta : ℕ → ℝ
  tailUpper : ℕ → ℝ
  pairCovUpper : ℕ → ℝ
  countMean : ℕ → ℝ
  countSecond : ℕ → ℝ
  V : ℕ → ℝ
  flat : ℕ → ℝ
  rho : ℕ → ℝ
  r_pos : ∀ j, 0 < r j
  countMean_pos : ∀ j, 0 < countMean j
  r_le_half_countMean : ∀ j, (r j : ℝ) ≤ countMean j / 2
  testSet_in_block :
    ∀ j N, N ∈ testSet j → N ∈ Finset.Icc (lo j) (hi j)
  variance_floor :
    ∀ omega j N, omega ∈ good j → N ∈ testSet j →
      V j ≤ trackBLinearPrimeVariance freshSet coeff omega j N
  coeff_flat :
    ∀ omega j N p, omega ∈ good j → N ∈ testSet j →
      p ∈ freshSet j N → |coeff omega j N p| ≤ flat j
  covariance_bound :
    ∀ omega j N N', omega ∈ good j → N ∈ testSet j → N' ∈ testSet j →
      N ≠ N' →
        |trackBLinearPrimeCovariance freshSet coeff omega j N N'|
          ≤ rho j * V j
  lo_tendsto_atTop : Tendsto lo atTop atTop
  M_tendsto_atTop : Tendsto M atTop atTop
  exceedance_measurable :
    ∀ j N, MeasurableSet
      (trackBThresholdExceedanceEvent
        (trackBLinearPrimeCore freshSet coeff good) M buffer j N)
  countMean_le_beta_sum :
    ∀ j,
      countMean j ≤
        ∑ _N ∈ testSet j, beta j
  covarianceBudget_le_countSecond :
    ∀ j,
      (∑ N ∈ testSet j, ∑ N' ∈ testSet j,
        if N = N' then tailUpper j else pairCovUpper j)
        ≤ countSecond j
  beta_le_tail_prob :
    ∀ (j N : ℕ), N ∈ testSet j →
      beta j ≤
        mu.real
          (trackBThresholdExceedanceEvent
            (trackBLinearPrimeCore freshSet coeff good) M buffer j N)
  tail_prob_le_tailUpper :
    ∀ (j N : ℕ), N ∈ testSet j →
      mu.real
          (trackBThresholdExceedanceEvent
            (trackBLinearPrimeCore freshSet coeff good) M buffer j N)
        ≤ tailUpper j
  offdiag_pair_cov_le_pairCovUpper :
    ∀ (j N N' : ℕ), N ∈ testSet j → N' ∈ testSet j → N ≠ N' →
      mu.real
          (trackBThresholdPairExceedanceEvent
            (trackBLinearPrimeCore freshSet coeff good) M buffer j N N') -
          mu.real
            (trackBThresholdExceedanceEvent
              (trackBLinearPrimeCore freshSet coeff good) M buffer j N) *
            mu.real
              (trackBThresholdExceedanceEvent
                (trackBLinearPrimeCore freshSet coeff good) M buffer j N')
        ≤ pairCovUpper j
  fail_summable :
    (∑' j,
      (failGood j +
        ENNReal.ofReal (4 * countSecond j / countMean j ^ 2) +
        failOverlap j)) ≠ ⊤
  prob_good_compl :
    ∀ j, mu (good j)ᶜ ≤ failGood j
  prob_overlap_many :
    ∀ j,
      mu
          (trackBThresholdOverlapMany testSet
            (trackBLinearPrimeCore freshSet coeff good)
            (trackBLinearPrimeRemainder freshSet coeff good)
            M buffer r j) ≤
        failOverlap j



noncomputable def trackBThresholdUniformCovarianceTailCertificate_of_linearPrime
    (h : TrackBLinearPrimeCovarianceTailCertificate) :
    TrackBThresholdUniformCovarianceTailCertificate where
  lo := h.lo
  hi := h.hi
  M := h.M
  buffer := h.buffer
  testSet := h.testSet
  core := trackBLinearPrimeCore h.freshSet h.coeff h.good
  remainder := trackBLinearPrimeRemainder h.freshSet h.coeff h.good
  good := h.good
  r := h.r
  failGood := h.failGood
  failOverlap := h.failOverlap
  beta := h.beta
  tailUpper := h.tailUpper
  pairCovUpper := h.pairCovUpper
  countMean := h.countMean
  countSecond := h.countSecond
  r_pos := h.r_pos
  countMean_pos := h.countMean_pos
  r_le_half_countMean := h.r_le_half_countMean
  testSet_in_block := h.testSet_in_block
  absorb := by
    intro omega j N _hN hcore hrem
    exact
      normSum_ge_of_trackBLinearPrimeCore_ge_of_remainder_ge
        h.freshSet h.coeff h.good h.M h.buffer omega j N hcore hrem
  lo_tendsto_atTop := h.lo_tendsto_atTop
  M_tendsto_atTop := h.M_tendsto_atTop
  exceedance_measurable := h.exceedance_measurable
  countMean_le_beta_sum := h.countMean_le_beta_sum
  covarianceBudget_le_countSecond := h.covarianceBudget_le_countSecond
  beta_le_tail_prob := h.beta_le_tail_prob
  tail_prob_le_tailUpper := h.tail_prob_le_tailUpper
  offdiag_pair_cov_le_pairCovUpper := h.offdiag_pair_cov_le_pairCovUpper
  fail_summable := h.fail_summable
  prob_good_compl := h.prob_good_compl
  prob_overlap_many := h.prob_overlap_many


















structure TrackBLinearPrimeGaussianComparisonCertificate where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  M : ℕ → ℝ
  buffer : ℕ → ℝ
  testSet : ℕ → Finset ℕ
  freshSet : ℕ → ℕ → Finset ℕ
  coeff : Omega → ℕ → ℕ → ℕ → ℝ
  good : ℕ → Set Omega
  r : ℕ → ℕ
  failGood : ℕ → ℝ≥0∞
  failOverlap : ℕ → ℝ≥0∞
  beta : ℕ → ℝ
  tailUpper : ℕ → ℝ
  pairCovUpper : ℕ → ℝ
  countMean : ℕ → ℝ
  countSecond : ℕ → ℝ
  V : ℕ → ℝ
  flat : ℕ → ℝ
  rho : ℕ → ℝ
  gaussianTail : ℕ → ℕ → ℝ
  gaussianPair : ℕ → ℕ → ℕ → ℝ
  onePointSlack : ℕ → ℝ
  twoPointSlack : ℕ → ℝ
  productSlack : ℕ → ℝ
  gaussianPairCovUpper : ℕ → ℝ
  r_pos : ∀ j, 0 < r j
  countMean_pos : ∀ j, 0 < countMean j
  r_le_half_countMean : ∀ j, (r j : ℝ) ≤ countMean j / 2
  testSet_in_block :
    ∀ j N, N ∈ testSet j → N ∈ Finset.Icc (lo j) (hi j)
  variance_floor :
    ∀ omega j N, omega ∈ good j → N ∈ testSet j →
      V j ≤ trackBLinearPrimeVariance freshSet coeff omega j N
  coeff_flat :
    ∀ omega j N p, omega ∈ good j → N ∈ testSet j →
      p ∈ freshSet j N → |coeff omega j N p| ≤ flat j
  covariance_bound :
    ∀ omega j N N', omega ∈ good j → N ∈ testSet j → N' ∈ testSet j →
      N ≠ N' →
        |trackBLinearPrimeCovariance freshSet coeff omega j N N'|
          ≤ rho j * V j
  lo_tendsto_atTop : Tendsto lo atTop atTop
  M_tendsto_atTop : Tendsto M atTop atTop
  exceedance_measurable :
    ∀ j N, MeasurableSet
      (trackBThresholdExceedanceEvent
        (trackBLinearPrimeCore freshSet coeff good) M buffer j N)
  countMean_le_beta_sum :
    ∀ j,
      countMean j ≤
        ∑ _N ∈ testSet j, beta j
  covarianceBudget_le_countSecond :
    ∀ j,
      (∑ N ∈ testSet j, ∑ N' ∈ testSet j,
        if N = N' then tailUpper j else pairCovUpper j)
        ≤ countSecond j
  gaussian_one_point_lower :
    ∀ j N, N ∈ testSet j →
      beta j + onePointSlack j ≤ gaussianTail j N
  one_point_compare_lower :
    ∀ j N, N ∈ testSet j →
      gaussianTail j N - onePointSlack j ≤
        mu.real
          (trackBThresholdExceedanceEvent
            (trackBLinearPrimeCore freshSet coeff good) M buffer j N)
  tail_prob_le_tailUpper :
    ∀ (j N : ℕ), N ∈ testSet j →
      mu.real
          (trackBThresholdExceedanceEvent
            (trackBLinearPrimeCore freshSet coeff good) M buffer j N)
        ≤ tailUpper j
  pair_compare_upper :
    ∀ (j N N' : ℕ), N ∈ testSet j → N' ∈ testSet j → N ≠ N' →
      mu.real
          (trackBThresholdPairExceedanceEvent
            (trackBLinearPrimeCore freshSet coeff good) M buffer j N N')
        ≤ gaussianPair j N N' + twoPointSlack j
  gaussian_pair_cov_upper :
    ∀ (j N N' : ℕ), N ∈ testSet j → N' ∈ testSet j → N ≠ N' →
      gaussianPair j N N' -
          gaussianTail j N * gaussianTail j N'
        ≤ gaussianPairCovUpper j
  tail_product_compare_lower :
    ∀ (j N N' : ℕ), N ∈ testSet j → N' ∈ testSet j → N ≠ N' →
      gaussianTail j N * gaussianTail j N'
        ≤
          mu.real
            (trackBThresholdExceedanceEvent
              (trackBLinearPrimeCore freshSet coeff good) M buffer j N) *
          mu.real
            (trackBThresholdExceedanceEvent
              (trackBLinearPrimeCore freshSet coeff good) M buffer j N') +
            productSlack j
  pairCovBudget_le_pairCovUpper :
    ∀ j,
      gaussianPairCovUpper j + twoPointSlack j + productSlack j
        ≤ pairCovUpper j
  fail_summable :
    (∑' j,
      (failGood j +
        ENNReal.ofReal (4 * countSecond j / countMean j ^ 2) +
        failOverlap j)) ≠ ⊤
  prob_good_compl :
    ∀ j, mu (good j)ᶜ ≤ failGood j
  prob_overlap_many :
    ∀ j,
      mu
          (trackBThresholdOverlapMany testSet
            (trackBLinearPrimeCore freshSet coeff good)
            (trackBLinearPrimeRemainder freshSet coeff good)
            M buffer r j) ≤
        failOverlap j



noncomputable def trackBLinearPrimeCovarianceTailCertificate_of_gaussianComparison
    (h : TrackBLinearPrimeGaussianComparisonCertificate) :
    TrackBLinearPrimeCovarianceTailCertificate where
  lo := h.lo
  hi := h.hi
  M := h.M
  buffer := h.buffer
  testSet := h.testSet
  freshSet := h.freshSet
  coeff := h.coeff
  good := h.good
  r := h.r
  failGood := h.failGood
  failOverlap := h.failOverlap
  beta := h.beta
  tailUpper := h.tailUpper
  pairCovUpper := h.pairCovUpper
  countMean := h.countMean
  countSecond := h.countSecond
  V := h.V
  flat := h.flat
  rho := h.rho
  r_pos := h.r_pos
  countMean_pos := h.countMean_pos
  r_le_half_countMean := h.r_le_half_countMean
  testSet_in_block := h.testSet_in_block
  variance_floor := h.variance_floor
  coeff_flat := h.coeff_flat
  covariance_bound := h.covariance_bound
  lo_tendsto_atTop := h.lo_tendsto_atTop
  M_tendsto_atTop := h.M_tendsto_atTop
  exceedance_measurable := h.exceedance_measurable
  countMean_le_beta_sum := h.countMean_le_beta_sum
  covarianceBudget_le_countSecond := h.covarianceBudget_le_countSecond
  beta_le_tail_prob := by
    intro j N hN
    have hgauss := h.gaussian_one_point_lower j N hN
    have hcomp := h.one_point_compare_lower j N hN
    linarith
  tail_prob_le_tailUpper := h.tail_prob_le_tailUpper
  offdiag_pair_cov_le_pairCovUpper := by
    intro j N N' hN hN' hne
    set actualPair : ℝ :=
      mu.real
        (trackBThresholdPairExceedanceEvent
          (trackBLinearPrimeCore h.freshSet h.coeff h.good)
          h.M h.buffer j N N')
    set actualTail : ℝ :=
      mu.real
        (trackBThresholdExceedanceEvent
          (trackBLinearPrimeCore h.freshSet h.coeff h.good)
          h.M h.buffer j N)
    set actualTail' : ℝ :=
      mu.real
        (trackBThresholdExceedanceEvent
          (trackBLinearPrimeCore h.freshSet h.coeff h.good)
          h.M h.buffer j N')
    set gaussPair : ℝ := h.gaussianPair j N N'
    set gaussTail : ℝ := h.gaussianTail j N
    set gaussTail' : ℝ := h.gaussianTail j N'
    have hpair :
        actualPair ≤ gaussPair + h.twoPointSlack j := by
      simpa [actualPair, gaussPair] using
        h.pair_compare_upper j N N' hN hN' hne
    have hgauss :
        gaussPair - gaussTail * gaussTail' ≤
          h.gaussianPairCovUpper j := by
      simpa [gaussPair, gaussTail, gaussTail'] using
        h.gaussian_pair_cov_upper j N N' hN hN' hne
    have hprod :
        gaussTail * gaussTail' ≤
          actualTail * actualTail' + h.productSlack j := by
      simpa [gaussTail, gaussTail', actualTail, actualTail'] using
        h.tail_product_compare_lower j N N' hN hN' hne
    have hbudget :
        h.gaussianPairCovUpper j + h.twoPointSlack j +
            h.productSlack j ≤ h.pairCovUpper j :=
      h.pairCovBudget_le_pairCovUpper j
    linarith
  fail_summable := h.fail_summable
  prob_good_compl := h.prob_good_compl
  prob_overlap_many := h.prob_overlap_many












structure TrackBLinearPrimeScheduledGaussianComparisonCertificate where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  M : ℕ → ℝ
  buffer : ℕ → ℝ
  Q : ℕ → ℕ
  point : ℕ → ℕ → ℕ
  freshLo : ℕ → ℕ → ℕ
  freshHi : ℕ → ℕ → ℕ
  good : ℕ → Set Omega
  r : ℕ → ℕ
  failGood : ℕ → ℝ≥0∞
  failOverlap : ℕ → ℝ≥0∞
  beta : ℕ → ℝ
  tailUpper : ℕ → ℝ
  pairCovUpper : ℕ → ℝ
  countMean : ℕ → ℝ
  countSecond : ℕ → ℝ
  V : ℕ → ℝ
  flat : ℕ → ℝ
  rho : ℕ → ℝ
  gaussianTail : ℕ → ℕ → ℝ
  gaussianPair : ℕ → ℕ → ℕ → ℝ
  onePointSlack : ℕ → ℝ
  twoPointSlack : ℕ → ℝ
  productSlack : ℕ → ℝ
  gaussianPairCovUpper : ℕ → ℝ
  r_pos : ∀ j, 0 < r j
  countMean_pos : ∀ j, 0 < countMean j
  r_le_half_countMean : ∀ j, (r j : ℝ) ≤ countMean j / 2
  testSet_in_block :
    ∀ j N, N ∈ trackBLinearPrimeMeshTestSet Q point j → N ∈ Finset.Icc (lo j) (hi j)
  variance_floor :
    ∀ omega j N, omega ∈ good j → N ∈ trackBLinearPrimeMeshTestSet Q point j →
      V j ≤ trackBLinearPrimeScheduledVariance Q point freshLo freshHi omega j N
  coeff_flat :
    ∀ omega j N p, omega ∈ good j → N ∈ trackBLinearPrimeMeshTestSet Q point j →
      p ∈ trackBLinearPrimeScheduledFreshSet Q point freshLo freshHi j N →
        |trackBLinearPrimeScheduledFreshCoeff Q point freshLo freshHi omega j N p|
          ≤ flat j
  covariance_bound :
    ∀ omega j N N',
      omega ∈ good j → N ∈ trackBLinearPrimeMeshTestSet Q point j →
        N' ∈ trackBLinearPrimeMeshTestSet Q point j → N ≠ N' →
          (|trackBLinearPrimeScheduledCovariance Q point freshLo freshHi omega j N N'|
            ≤ rho j * V j)
  lo_tendsto_atTop : Tendsto lo atTop atTop
  M_tendsto_atTop : Tendsto M atTop atTop
  good_measurable : ∀ j, MeasurableSet (good j)
  countMean_le_beta_sum :
    ∀ j,
      countMean j ≤
        ∑ _N ∈ trackBLinearPrimeMeshTestSet Q point j, beta j
  covarianceBudget_le_countSecond :
    ∀ j,
      (∑ N ∈ trackBLinearPrimeMeshTestSet Q point j,
        ∑ N' ∈ trackBLinearPrimeMeshTestSet Q point j,
          if N = N' then tailUpper j else pairCovUpper j)
        ≤ countSecond j
  gaussian_one_point_lower :
    ∀ j N, N ∈ trackBLinearPrimeMeshTestSet Q point j →
      beta j + onePointSlack j ≤ gaussianTail j N
  one_point_compare_lower :
    ∀ j N, N ∈ trackBLinearPrimeMeshTestSet Q point j →
      gaussianTail j N - onePointSlack j ≤
        mu.real
          (trackBThresholdExceedanceEvent
            (trackBLinearPrimeScheduledCore Q point freshLo freshHi good)
            M buffer j N)
  tail_prob_le_tailUpper :
    ∀ (j N : ℕ), N ∈ trackBLinearPrimeMeshTestSet Q point j →
      mu.real
          (trackBThresholdExceedanceEvent
            (trackBLinearPrimeScheduledCore Q point freshLo freshHi good)
            M buffer j N)
        ≤ tailUpper j
  pair_compare_upper :
    ∀ (j N N' : ℕ), N ∈ trackBLinearPrimeMeshTestSet Q point j →
      N' ∈ trackBLinearPrimeMeshTestSet Q point j → N ≠ N' →
        mu.real
            (trackBThresholdPairExceedanceEvent
              (trackBLinearPrimeScheduledCore Q point freshLo freshHi good)
              M buffer j N N')
          ≤ gaussianPair j N N' + twoPointSlack j
  gaussian_pair_cov_upper :
    ∀ (j N N' : ℕ), N ∈ trackBLinearPrimeMeshTestSet Q point j →
      N' ∈ trackBLinearPrimeMeshTestSet Q point j → N ≠ N' →
        gaussianPair j N N' - gaussianTail j N * gaussianTail j N'
          ≤ gaussianPairCovUpper j
  tail_product_compare_lower :
    ∀ (j N N' : ℕ), N ∈ trackBLinearPrimeMeshTestSet Q point j →
      N' ∈ trackBLinearPrimeMeshTestSet Q point j → N ≠ N' →
        gaussianTail j N * gaussianTail j N'
          ≤
            mu.real
              (trackBThresholdExceedanceEvent
                (trackBLinearPrimeScheduledCore Q point freshLo freshHi good)
                M buffer j N) *
            mu.real
              (trackBThresholdExceedanceEvent
                (trackBLinearPrimeScheduledCore Q point freshLo freshHi good)
                M buffer j N') +
              productSlack j
  pairCovBudget_le_pairCovUpper :
    ∀ j,
      gaussianPairCovUpper j + twoPointSlack j + productSlack j
        ≤ pairCovUpper j
  fail_summable :
    (∑' j,
      (failGood j +
        ENNReal.ofReal (4 * countSecond j / countMean j ^ 2) +
        failOverlap j)) ≠ ⊤
  prob_good_compl :
    ∀ j, mu (good j)ᶜ ≤ failGood j
  prob_overlap_many :
    ∀ j,
      mu
          (trackBThresholdOverlapMany
            (trackBLinearPrimeMeshTestSet Q point)
            (trackBLinearPrimeScheduledCore Q point freshLo freshHi good)
            (trackBLinearPrimeScheduledRemainder Q point freshLo freshHi good)
            M buffer r j) ≤
        failOverlap j



structure TrackBLinearPrimeScheduledStageCertificate
    (lo hi Q : ℕ → ℕ) (point : ℕ → ℕ → ℕ) (M : ℕ → ℝ)
    (r : ℕ → ℕ) (failGood failOverlap : ℕ → ℝ≥0∞)
    (countMean countSecond : ℕ → ℝ) where
  r_pos : ∀ j, 0 < r j
  countMean_pos : ∀ j, 0 < countMean j
  r_le_half_countMean : ∀ j, (r j : ℝ) ≤ countMean j / 2
  testSet_in_block :
    ∀ j N, N ∈ trackBLinearPrimeMeshTestSet Q point j → N ∈ Finset.Icc (lo j) (hi j)
  lo_tendsto_atTop : Tendsto lo atTop atTop
  M_tendsto_atTop : Tendsto M atTop atTop
  fail_summable :
    (∑' j,
      (failGood j +
        ENNReal.ofReal (4 * countSecond j / countMean j ^ 2) +
        failOverlap j)) ≠ ⊤




noncomputable def trackBLinearPrimeScheduledStageCertificate_of_pointwise
    {lo hi Q : ℕ → ℕ} {point : ℕ → ℕ → ℕ} {M : ℕ → ℝ}
    {r : ℕ → ℕ} {failGood failOverlap : ℕ → ℝ≥0∞}
    {countMean countSecond : ℕ → ℝ}
    (r_pos : ∀ j, 0 < r j)
    (countMean_pos : ∀ j, 0 < countMean j)
    (r_le_half_countMean : ∀ j, (r j : ℝ) ≤ countMean j / 2)
    (point_in_block :
      ∀ j r, r ∈ trackBLinearPrimeMeshIndexSet Q j →
        point j r ∈ Finset.Icc (lo j) (hi j))
    (lo_tendsto_atTop : Tendsto lo atTop atTop)
    (M_tendsto_atTop : Tendsto M atTop atTop)
    (fail_summable :
      (∑' j,
        (failGood j +
          ENNReal.ofReal (4 * countSecond j / countMean j ^ 2) +
          failOverlap j)) ≠ ⊤) :
    TrackBLinearPrimeScheduledStageCertificate
      lo hi Q point M r failGood failOverlap countMean countSecond where
  r_pos := r_pos
  countMean_pos := countMean_pos
  r_le_half_countMean := r_le_half_countMean
  testSet_in_block := fun j =>
    trackBLinearPrimeMeshTestSet_in_block_of_point_in_block lo hi Q point j
      (point_in_block j)
  lo_tendsto_atTop := lo_tendsto_atTop
  M_tendsto_atTop := M_tendsto_atTop
  fail_summable := fail_summable



structure TrackBLinearPrimeScheduledGoodEventCertificate
    (good : ℕ → Set Omega) (failGood : ℕ → ℝ≥0∞) where
  good_measurable : ∀ j, MeasurableSet (good j)
  prob_good_compl : ∀ j, mu (good j)ᶜ ≤ failGood j




noncomputable def trackBLinearPrimeScheduledGoodEventCertificate_univ :
    TrackBLinearPrimeScheduledGoodEventCertificate
      (fun _j => Set.univ) (fun _j => 0) where
  good_measurable := fun _j => MeasurableSet.univ
  prob_good_compl := by
    intro j
    simp


structure TrackBLinearPrimeScheduledGeometryCertificate
    (Q : ℕ → ℕ) (point freshLo freshHi : ℕ → ℕ → ℕ)
    (good : ℕ → Set Omega) (V flat rho : ℕ → ℝ) where
  variance_floor :
    ∀ omega j N, omega ∈ good j → N ∈ trackBLinearPrimeMeshTestSet Q point j →
      V j ≤ trackBLinearPrimeScheduledVariance Q point freshLo freshHi omega j N
  coeff_flat :
    ∀ omega j N p, omega ∈ good j → N ∈ trackBLinearPrimeMeshTestSet Q point j →
      p ∈ trackBLinearPrimeScheduledFreshSet Q point freshLo freshHi j N →
        |trackBLinearPrimeScheduledFreshCoeff Q point freshLo freshHi omega j N p|
          ≤ flat j
  covariance_bound :
    ∀ omega j N N',
      omega ∈ good j → N ∈ trackBLinearPrimeMeshTestSet Q point j →
        N' ∈ trackBLinearPrimeMeshTestSet Q point j → N ≠ N' →
          |trackBLinearPrimeScheduledCovariance Q point freshLo freshHi omega j N N'|
            ≤ rho j * V j




noncomputable def trackBLinearPrimeScheduledGeometryCertificate_of_disjoint
    {Q : ℕ → ℕ} {point freshLo freshHi : ℕ → ℕ → ℕ}
    {good : ℕ → Set Omega} {V flat rho : ℕ → ℝ}
    (variance_floor :
      ∀ omega j N, omega ∈ good j → N ∈ trackBLinearPrimeMeshTestSet Q point j →
        V j ≤ trackBLinearPrimeScheduledVariance Q point freshLo freshHi omega j N)
    (coeff_flat :
      ∀ omega j N p, omega ∈ good j → N ∈ trackBLinearPrimeMeshTestSet Q point j →
        p ∈ trackBLinearPrimeScheduledFreshSet Q point freshLo freshHi j N →
          |trackBLinearPrimeScheduledFreshCoeff Q point freshLo freshHi omega j N p|
            ≤ flat j)
    (fresh_disjoint :
      ∀ j N N', N ∈ trackBLinearPrimeMeshTestSet Q point j →
        N' ∈ trackBLinearPrimeMeshTestSet Q point j → N ≠ N' →
          Disjoint
            (trackBLinearPrimeScheduledFreshSet Q point freshLo freshHi j N)
            (trackBLinearPrimeScheduledFreshSet Q point freshLo freshHi j N'))
    (budget_nonneg : ∀ j, 0 ≤ rho j * V j) :
    TrackBLinearPrimeScheduledGeometryCertificate Q point freshLo freshHi good V flat rho where
  variance_floor := variance_floor
  coeff_flat := coeff_flat
  covariance_bound := by
    intro omega j N N' _hgood hN hN' hne
    exact
      trackBLinearPrimeScheduledCovariance_abs_le_of_disjoint
        Q point freshLo freshHi omega j N N' rho V
        (fresh_disjoint j N N' hN hN' hne)
        (budget_nonneg j)



noncomputable def trackBLinearPrimeScheduledGeometryCertificate_of_interval_disjoint
    {Q : ℕ → ℕ} {point freshLo freshHi : ℕ → ℕ → ℕ}
    {good : ℕ → Set Omega} {V flat rho : ℕ → ℝ}
    (variance_floor :
      ∀ omega j N, omega ∈ good j → N ∈ trackBLinearPrimeMeshTestSet Q point j →
        V j ≤ trackBLinearPrimeScheduledVariance Q point freshLo freshHi omega j N)
    (coeff_flat :
      ∀ omega j N p, omega ∈ good j → N ∈ trackBLinearPrimeMeshTestSet Q point j →
        p ∈ trackBLinearPrimeScheduledFreshSet Q point freshLo freshHi j N →
          |trackBLinearPrimeScheduledFreshCoeff Q point freshLo freshHi omega j N p|
            ≤ flat j)
    (fresh_interval_disjoint :
      ∀ j r s, r ∈ trackBLinearPrimeMeshIndexSet Q j →
        s ∈ trackBLinearPrimeMeshIndexSet Q j → r ≠ s →
          freshHi j r < freshLo j s ∨ freshHi j s < freshLo j r)
    (budget_nonneg : ∀ j, 0 ≤ rho j * V j) :
    TrackBLinearPrimeScheduledGeometryCertificate Q point freshLo freshHi good V flat rho :=
  trackBLinearPrimeScheduledGeometryCertificate_of_disjoint
    variance_floor coeff_flat
    (fun j _N _N' hN hN' hne =>
      trackBLinearPrimeScheduledFreshSet_disjoint_of_interval_disjoint
        hN hN' hne (fresh_interval_disjoint j))
    budget_nonneg





noncomputable def trackBLinearPrimeScheduledGeometryCertificate_of_interval_disjoint_and_reciprocal
    {Q : ℕ → ℕ} {point freshLo freshHi : ℕ → ℕ → ℕ}
    {good : ℕ → Set Omega} {V flat rho : ℕ → ℝ}
    (variance_floor :
      ∀ omega j N, omega ∈ good j → N ∈ trackBLinearPrimeMeshTestSet Q point j →
        V j ≤ trackBLinearPrimeScheduledVariance Q point freshLo freshHi omega j N)
    (coeff_reciprocal_bound :
      ∀ j N p, N ∈ trackBLinearPrimeMeshTestSet Q point j →
        p ∈ trackBLinearPrimeScheduledFreshSet Q point freshLo freshHi j N →
          (∑ m ∈
            trackBSquarefreeFreshCoeffSupport
              (trackBLinearPrimeScheduledFreshSet Q point freshLo freshHi j N) N p,
              (Real.sqrt (((p * m : ℕ) : ℝ)))⁻¹) ≤ flat j)
    (fresh_interval_disjoint :
      ∀ j r s, r ∈ trackBLinearPrimeMeshIndexSet Q j →
        s ∈ trackBLinearPrimeMeshIndexSet Q j → r ≠ s →
          freshHi j r < freshLo j s ∨ freshHi j s < freshLo j r)
    (budget_nonneg : ∀ j, 0 ≤ rho j * V j) :
    TrackBLinearPrimeScheduledGeometryCertificate Q point freshLo freshHi good V flat rho :=
  trackBLinearPrimeScheduledGeometryCertificate_of_interval_disjoint
    variance_floor
    (fun omega j N p _hgood hN hp => by
      unfold trackBLinearPrimeScheduledFreshCoeff trackBSquarefreeFreshLinearCoeff
      exact le_trans
        (abs_trackBSquarefreeFreshCoeff_le_reciprocal_sum
          (trackBLinearPrimeScheduledFreshSet Q point freshLo freshHi j N)
          omega N p)
        (coeff_reciprocal_bound j N p hN hp))
    fresh_interval_disjoint budget_nonneg




noncomputable def trackBLinearPrimeScheduledGeometryCertificate_of_interval_disjoint_and_card
    {Q : ℕ → ℕ} {point freshLo freshHi : ℕ → ℕ → ℕ}
    {good : ℕ → Set Omega} {V flat rho : ℕ → ℝ}
    (variance_floor :
      ∀ omega j N, omega ∈ good j → N ∈ trackBLinearPrimeMeshTestSet Q point j →
        V j ≤ trackBLinearPrimeScheduledVariance Q point freshLo freshHi omega j N)
    (coeff_support_card_bound :
      ∀ j N p, N ∈ trackBLinearPrimeMeshTestSet Q point j →
        p ∈ trackBLinearPrimeScheduledFreshSet Q point freshLo freshHi j N →
          ((trackBSquarefreeFreshCoeffSupport
              (trackBLinearPrimeScheduledFreshSet Q point freshLo freshHi j N) N p).card :
              ℝ) *
              (Real.sqrt ((p : ℕ) : ℝ))⁻¹ ≤ flat j)
    (fresh_interval_disjoint :
      ∀ j r s, r ∈ trackBLinearPrimeMeshIndexSet Q j →
        s ∈ trackBLinearPrimeMeshIndexSet Q j → r ≠ s →
          freshHi j r < freshLo j s ∨ freshHi j s < freshLo j r)
    (budget_nonneg : ∀ j, 0 ≤ rho j * V j) :
    TrackBLinearPrimeScheduledGeometryCertificate Q point freshLo freshHi good V flat rho :=
  trackBLinearPrimeScheduledGeometryCertificate_of_interval_disjoint_and_reciprocal
    variance_floor
    (fun j N p hN hp => by
      exact le_trans
        (trackBSquarefreeFreshCoeff_reciprocal_sum_le_card_mul_inv_sqrt
          (trackBLinearPrimeScheduledFreshSet Q point freshLo freshHi j N) N p
          (trackBLinearPrimeScheduledFreshSet_prime hp).pos)
        (coeff_support_card_bound j N p hN hp))
    fresh_interval_disjoint budget_nonneg



noncomputable def trackBLinearPrimeScheduledGeometryCertificate_of_interval_disjoint_and_div
    {Q : ℕ → ℕ} {point freshLo freshHi : ℕ → ℕ → ℕ}
    {good : ℕ → Set Omega} {V flat rho : ℕ → ℝ}
    (variance_floor :
      ∀ omega j N, omega ∈ good j → N ∈ trackBLinearPrimeMeshTestSet Q point j →
        V j ≤ trackBLinearPrimeScheduledVariance Q point freshLo freshHi omega j N)
    (coeff_div_bound :
      ∀ j N p, N ∈ trackBLinearPrimeMeshTestSet Q point j →
        p ∈ trackBLinearPrimeScheduledFreshSet Q point freshLo freshHi j N →
          ((N / p : ℕ) : ℝ) * (Real.sqrt ((p : ℕ) : ℝ))⁻¹ ≤ flat j)
    (fresh_interval_disjoint :
      ∀ j r s, r ∈ trackBLinearPrimeMeshIndexSet Q j →
        s ∈ trackBLinearPrimeMeshIndexSet Q j → r ≠ s →
          freshHi j r < freshLo j s ∨ freshHi j s < freshLo j r)
    (budget_nonneg : ∀ j, 0 ≤ rho j * V j) :
    TrackBLinearPrimeScheduledGeometryCertificate Q point freshLo freshHi good V flat rho :=
  trackBLinearPrimeScheduledGeometryCertificate_of_interval_disjoint_and_card
    variance_floor
    (fun j N p hN hp => by
      exact le_trans
        (trackBSquarefreeFreshCoeff_card_mul_inv_sqrt_le_div_mul_inv_sqrt
          (trackBLinearPrimeScheduledFreshSet Q point freshLo freshHi j N) N p)
        (coeff_div_bound j N p hN hp))
    fresh_interval_disjoint budget_nonneg



structure TrackBLinearPrimeScheduledGaussianTailCertificate
    (Q : ℕ → ℕ) (point freshLo freshHi : ℕ → ℕ → ℕ)
    (good : ℕ → Set Omega) (M buffer : ℕ → ℝ)
    (beta tailUpper pairCovUpper countMean countSecond : ℕ → ℝ)
    (gaussianTail : ℕ → ℕ → ℝ) (gaussianPair : ℕ → ℕ → ℕ → ℝ)
    (onePointSlack twoPointSlack productSlack gaussianPairCovUpper : ℕ → ℝ) where
  countMean_le_beta_sum :
    ∀ j,
      countMean j ≤
        ∑ _N ∈ trackBLinearPrimeMeshTestSet Q point j, beta j
  covarianceBudget_le_countSecond :
    ∀ j,
      (∑ N ∈ trackBLinearPrimeMeshTestSet Q point j,
        ∑ N' ∈ trackBLinearPrimeMeshTestSet Q point j,
          if N = N' then tailUpper j else pairCovUpper j)
        ≤ countSecond j
  gaussian_one_point_lower :
    ∀ j N, N ∈ trackBLinearPrimeMeshTestSet Q point j →
      beta j + onePointSlack j ≤ gaussianTail j N
  one_point_compare_lower :
    ∀ j N, N ∈ trackBLinearPrimeMeshTestSet Q point j →
      gaussianTail j N - onePointSlack j ≤
        mu.real
          (trackBThresholdExceedanceEvent
            (trackBLinearPrimeScheduledCore Q point freshLo freshHi good)
            M buffer j N)
  tail_prob_le_tailUpper :
    ∀ (j N : ℕ), N ∈ trackBLinearPrimeMeshTestSet Q point j →
      mu.real
          (trackBThresholdExceedanceEvent
            (trackBLinearPrimeScheduledCore Q point freshLo freshHi good)
            M buffer j N)
        ≤ tailUpper j
  pair_compare_upper :
    ∀ (j N N' : ℕ), N ∈ trackBLinearPrimeMeshTestSet Q point j →
      N' ∈ trackBLinearPrimeMeshTestSet Q point j → N ≠ N' →
        mu.real
            (trackBThresholdPairExceedanceEvent
              (trackBLinearPrimeScheduledCore Q point freshLo freshHi good)
              M buffer j N N')
          ≤ gaussianPair j N N' + twoPointSlack j
  gaussian_pair_cov_upper :
    ∀ (j N N' : ℕ), N ∈ trackBLinearPrimeMeshTestSet Q point j →
      N' ∈ trackBLinearPrimeMeshTestSet Q point j → N ≠ N' →
        gaussianPair j N N' - gaussianTail j N * gaussianTail j N'
          ≤ gaussianPairCovUpper j
  tail_product_compare_lower :
    ∀ (j N N' : ℕ), N ∈ trackBLinearPrimeMeshTestSet Q point j →
      N' ∈ trackBLinearPrimeMeshTestSet Q point j → N ≠ N' →
        gaussianTail j N * gaussianTail j N'
          ≤
            mu.real
              (trackBThresholdExceedanceEvent
                (trackBLinearPrimeScheduledCore Q point freshLo freshHi good)
                M buffer j N) *
            mu.real
              (trackBThresholdExceedanceEvent
                (trackBLinearPrimeScheduledCore Q point freshLo freshHi good)
                M buffer j N') +
              productSlack j
  pairCovBudget_le_pairCovUpper :
    ∀ j,
      gaussianPairCovUpper j + twoPointSlack j + productSlack j
        ≤ pairCovUpper j

theorem trackBLinearPrimeScheduled_countMean_le_beta_sum_of_card
    (Q : ℕ → ℕ) (point : ℕ → ℕ → ℕ)
    (beta countMean : ℕ → ℝ)
    (j : ℕ)
    (hcard : (trackBLinearPrimeMeshTestSet Q point j).card = Q j)
    (hmean : countMean j ≤ (Q j : ℝ) * beta j) :
    countMean j ≤
      ∑ _N ∈ trackBLinearPrimeMeshTestSet Q point j, beta j := by
  rw [Finset.sum_const]
  simpa [hcard] using hmean

theorem trackBLinearPrimeScheduled_countMean_le_beta_sum_of_injOn
    (Q : ℕ → ℕ) (point : ℕ → ℕ → ℕ)
    (beta countMean : ℕ → ℝ)
    (j : ℕ)
    (hinj : Set.InjOn (point j) (trackBLinearPrimeMeshIndexSet Q j : Set ℕ))
    (hmean : countMean j ≤ (Q j : ℝ) * beta j) :
    countMean j ≤
      ∑ _N ∈ trackBLinearPrimeMeshTestSet Q point j, beta j :=
  trackBLinearPrimeScheduled_countMean_le_beta_sum_of_card
    Q point beta countMean j
    (trackBLinearPrimeMeshTestSet_card_of_injOn Q point j hinj)
    hmean

theorem trackBLinearPrimeScheduled_covarianceBudget_le_countSecond_of_card
    (Q : ℕ → ℕ) (point : ℕ → ℕ → ℕ)
    (tailUpper pairCovUpper countSecond : ℕ → ℝ)
    (j : ℕ)
    (hcard : (trackBLinearPrimeMeshTestSet Q point j).card = Q j)
    (_htail_nonneg : 0 ≤ tailUpper j)
    (hpair_nonneg : 0 ≤ pairCovUpper j)
    (hbudget :
      (Q j : ℝ) * tailUpper j + (Q j : ℝ) ^ 2 * pairCovUpper j ≤ countSecond j) :
    (∑ N ∈ trackBLinearPrimeMeshTestSet Q point j,
      ∑ N' ∈ trackBLinearPrimeMeshTestSet Q point j,
        if N = N' then tailUpper j else pairCovUpper j)
      ≤ countSecond j := by
  classical
  set s := trackBLinearPrimeMeshTestSet Q point j with hs_def
  have hcardR : (s.card : ℝ) = (Q j : ℝ) := by
    rw [hs_def]; exact_mod_cast hcard
  have hterm : ∀ N N' : ℕ,
      (if N = N' then tailUpper j else pairCovUpper j)
        ≤ (if N = N' then tailUpper j else (0 : ℝ)) + pairCovUpper j := by
    intro N N'
    by_cases h : N = N'
    · simp [h, hpair_nonneg]
    · simp [h]
  have hinner : ∀ N : ℕ, N ∈ s →
      (∑ N' ∈ s, if N = N' then tailUpper j else pairCovUpper j)
        ≤ tailUpper j + (s.card : ℝ) * pairCovUpper j := by
    intro N hN
    calc
      (∑ N' ∈ s, if N = N' then tailUpper j else pairCovUpper j)
          ≤ ∑ N' ∈ s,
              ((if N = N' then tailUpper j else (0 : ℝ)) + pairCovUpper j) :=
            Finset.sum_le_sum (fun N' _ => hterm N N')
      _ = (∑ N' ∈ s, if N = N' then tailUpper j else (0 : ℝ)) +
            ∑ _N' ∈ s, pairCovUpper j := by
            rw [Finset.sum_add_distrib]
      _ = tailUpper j + (s.card : ℝ) * pairCovUpper j := by
            have hdiag :
                (∑ N' ∈ s, if N = N' then tailUpper j else (0 : ℝ)) =
                  tailUpper j := by
              rw [show
                (∑ N' ∈ s, if N = N' then tailUpper j else (0 : ℝ)) =
                  ∑ N' ∈ s, if N' = N then tailUpper j else (0 : ℝ) by
                refine Finset.sum_congr rfl ?_
                intro N' _hN'
                by_cases h : N = N'
                · simp [h]
                · simp [h, eq_comm]]
              rw [Finset.sum_ite_eq' s N (fun _ => tailUpper j), if_pos hN]
            rw [hdiag, Finset.sum_const, nsmul_eq_mul]
  calc
    (∑ N ∈ s, ∑ N' ∈ s, if N = N' then tailUpper j else pairCovUpper j)
        ≤ ∑ _N ∈ s, (tailUpper j + (s.card : ℝ) * pairCovUpper j) :=
          Finset.sum_le_sum (fun N hN => hinner N hN)
    _ = (s.card : ℝ) * tailUpper j + (s.card : ℝ) ^ 2 * pairCovUpper j := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ = (Q j : ℝ) * tailUpper j + (Q j : ℝ) ^ 2 * pairCovUpper j := by
          rw [hcardR]
    _ ≤ countSecond j := hbudget

theorem trackBLinearPrimeScheduled_covarianceBudget_le_countSecond_of_injOn
    (Q : ℕ → ℕ) (point : ℕ → ℕ → ℕ)
    (tailUpper pairCovUpper countSecond : ℕ → ℝ)
    (j : ℕ)
    (hinj : Set.InjOn (point j) (trackBLinearPrimeMeshIndexSet Q j : Set ℕ))
    (htail_nonneg : 0 ≤ tailUpper j)
    (hpair_nonneg : 0 ≤ pairCovUpper j)
    (hbudget :
      (Q j : ℝ) * tailUpper j + (Q j : ℝ) ^ 2 * pairCovUpper j ≤ countSecond j) :
    (∑ N ∈ trackBLinearPrimeMeshTestSet Q point j,
      ∑ N' ∈ trackBLinearPrimeMeshTestSet Q point j,
        if N = N' then tailUpper j else pairCovUpper j)
      ≤ countSecond j :=
  trackBLinearPrimeScheduled_covarianceBudget_le_countSecond_of_card
    Q point tailUpper pairCovUpper countSecond j
    (trackBLinearPrimeMeshTestSet_card_of_injOn Q point j hinj)
    htail_nonneg hpair_nonneg hbudget





noncomputable def trackBLinearPrimeScheduledGaussianTailCertificate_of_injOn
    {Q : ℕ → ℕ} {point freshLo freshHi : ℕ → ℕ → ℕ}
    {good : ℕ → Set Omega} {M buffer : ℕ → ℝ}
    {beta tailUpper pairCovUpper countMean countSecond : ℕ → ℝ}
    {gaussianTail : ℕ → ℕ → ℝ} {gaussianPair : ℕ → ℕ → ℕ → ℝ}
    {onePointSlack twoPointSlack productSlack gaussianPairCovUpper : ℕ → ℝ}
    (mesh_inj :
      ∀ j, Set.InjOn (point j) (trackBLinearPrimeMeshIndexSet Q j : Set ℕ))
    (countMean_le_Q_beta : ∀ j, countMean j ≤ (Q j : ℝ) * beta j)
    (tailUpper_nonneg : ∀ j, 0 ≤ tailUpper j)
    (pairCovUpper_nonneg : ∀ j, 0 ≤ pairCovUpper j)
    (countSecond_budget :
      ∀ j,
        (Q j : ℝ) * tailUpper j + (Q j : ℝ) ^ 2 * pairCovUpper j ≤ countSecond j)
    (gaussian_one_point_lower :
      ∀ j N, N ∈ trackBLinearPrimeMeshTestSet Q point j →
        beta j + onePointSlack j ≤ gaussianTail j N)
    (one_point_compare_lower :
      ∀ j N, N ∈ trackBLinearPrimeMeshTestSet Q point j →
        gaussianTail j N - onePointSlack j ≤
          mu.real
            (trackBThresholdExceedanceEvent
              (trackBLinearPrimeScheduledCore Q point freshLo freshHi good)
              M buffer j N))
    (tail_prob_le_tailUpper :
      ∀ (j N : ℕ), N ∈ trackBLinearPrimeMeshTestSet Q point j →
        mu.real
            (trackBThresholdExceedanceEvent
              (trackBLinearPrimeScheduledCore Q point freshLo freshHi good)
              M buffer j N)
          ≤ tailUpper j)
    (pair_compare_upper :
      ∀ (j N N' : ℕ), N ∈ trackBLinearPrimeMeshTestSet Q point j →
        N' ∈ trackBLinearPrimeMeshTestSet Q point j → N ≠ N' →
          mu.real
              (trackBThresholdPairExceedanceEvent
                (trackBLinearPrimeScheduledCore Q point freshLo freshHi good)
                M buffer j N N')
            ≤ gaussianPair j N N' + twoPointSlack j)
    (gaussian_pair_cov_upper :
      ∀ (j N N' : ℕ), N ∈ trackBLinearPrimeMeshTestSet Q point j →
        N' ∈ trackBLinearPrimeMeshTestSet Q point j → N ≠ N' →
          gaussianPair j N N' - gaussianTail j N * gaussianTail j N'
            ≤ gaussianPairCovUpper j)
    (tail_product_compare_lower :
      ∀ (j N N' : ℕ), N ∈ trackBLinearPrimeMeshTestSet Q point j →
        N' ∈ trackBLinearPrimeMeshTestSet Q point j → N ≠ N' →
          gaussianTail j N * gaussianTail j N'
            ≤
              mu.real
                (trackBThresholdExceedanceEvent
                  (trackBLinearPrimeScheduledCore Q point freshLo freshHi good)
                  M buffer j N) *
              mu.real
                (trackBThresholdExceedanceEvent
                  (trackBLinearPrimeScheduledCore Q point freshLo freshHi good)
                  M buffer j N') +
                productSlack j)
    (pairCovBudget_le_pairCovUpper :
      ∀ j,
        gaussianPairCovUpper j + twoPointSlack j + productSlack j
          ≤ pairCovUpper j) :
    TrackBLinearPrimeScheduledGaussianTailCertificate
      Q point freshLo freshHi good M buffer beta tailUpper pairCovUpper
      countMean countSecond gaussianTail gaussianPair onePointSlack
      twoPointSlack productSlack gaussianPairCovUpper where
  countMean_le_beta_sum := by
    intro j
    exact
      trackBLinearPrimeScheduled_countMean_le_beta_sum_of_injOn
        Q point beta countMean j (mesh_inj j) (countMean_le_Q_beta j)
  covarianceBudget_le_countSecond := by
    intro j
    exact
      trackBLinearPrimeScheduled_covarianceBudget_le_countSecond_of_injOn
        Q point tailUpper pairCovUpper countSecond j (mesh_inj j)
        (tailUpper_nonneg j) (pairCovUpper_nonneg j)
        (countSecond_budget j)
  gaussian_one_point_lower := gaussian_one_point_lower
  one_point_compare_lower := one_point_compare_lower
  tail_prob_le_tailUpper := tail_prob_le_tailUpper
  pair_compare_upper := pair_compare_upper
  gaussian_pair_cov_upper := gaussian_pair_cov_upper
  tail_product_compare_lower := tail_product_compare_lower
  pairCovBudget_le_pairCovUpper := pairCovBudget_le_pairCovUpper




noncomputable def trackBLinearPrimeScheduledGaussianTailCertificate_of_strict
    {Q : ℕ → ℕ} {point freshLo freshHi : ℕ → ℕ → ℕ}
    {good : ℕ → Set Omega} {M buffer : ℕ → ℝ}
    {beta tailUpper pairCovUpper countMean countSecond : ℕ → ℝ}
    {gaussianTail : ℕ → ℕ → ℝ} {gaussianPair : ℕ → ℕ → ℕ → ℝ}
    {onePointSlack twoPointSlack productSlack gaussianPairCovUpper : ℕ → ℝ}
    (point_strict :
      ∀ j ⦃r s⦄, r ∈ trackBLinearPrimeMeshIndexSet Q j →
        s ∈ trackBLinearPrimeMeshIndexSet Q j → r < s → point j r < point j s)
    (countMean_le_Q_beta : ∀ j, countMean j ≤ (Q j : ℝ) * beta j)
    (tailUpper_nonneg : ∀ j, 0 ≤ tailUpper j)
    (pairCovUpper_nonneg : ∀ j, 0 ≤ pairCovUpper j)
    (countSecond_budget :
      ∀ j,
        (Q j : ℝ) * tailUpper j + (Q j : ℝ) ^ 2 * pairCovUpper j ≤ countSecond j)
    (gaussian_one_point_lower :
      ∀ j N, N ∈ trackBLinearPrimeMeshTestSet Q point j →
        beta j + onePointSlack j ≤ gaussianTail j N)
    (one_point_compare_lower :
      ∀ j N, N ∈ trackBLinearPrimeMeshTestSet Q point j →
        gaussianTail j N - onePointSlack j ≤
          mu.real
            (trackBThresholdExceedanceEvent
              (trackBLinearPrimeScheduledCore Q point freshLo freshHi good)
              M buffer j N))
    (tail_prob_le_tailUpper :
      ∀ (j N : ℕ), N ∈ trackBLinearPrimeMeshTestSet Q point j →
        mu.real
            (trackBThresholdExceedanceEvent
              (trackBLinearPrimeScheduledCore Q point freshLo freshHi good)
              M buffer j N)
          ≤ tailUpper j)
    (pair_compare_upper :
      ∀ (j N N' : ℕ), N ∈ trackBLinearPrimeMeshTestSet Q point j →
        N' ∈ trackBLinearPrimeMeshTestSet Q point j → N ≠ N' →
          mu.real
              (trackBThresholdPairExceedanceEvent
                (trackBLinearPrimeScheduledCore Q point freshLo freshHi good)
                M buffer j N N')
            ≤ gaussianPair j N N' + twoPointSlack j)
    (gaussian_pair_cov_upper :
      ∀ (j N N' : ℕ), N ∈ trackBLinearPrimeMeshTestSet Q point j →
        N' ∈ trackBLinearPrimeMeshTestSet Q point j → N ≠ N' →
          gaussianPair j N N' - gaussianTail j N * gaussianTail j N'
            ≤ gaussianPairCovUpper j)
    (tail_product_compare_lower :
      ∀ (j N N' : ℕ), N ∈ trackBLinearPrimeMeshTestSet Q point j →
        N' ∈ trackBLinearPrimeMeshTestSet Q point j → N ≠ N' →
          gaussianTail j N * gaussianTail j N'
            ≤
              mu.real
                (trackBThresholdExceedanceEvent
                  (trackBLinearPrimeScheduledCore Q point freshLo freshHi good)
                  M buffer j N) *
              mu.real
                (trackBThresholdExceedanceEvent
                  (trackBLinearPrimeScheduledCore Q point freshLo freshHi good)
                  M buffer j N') +
                productSlack j)
    (pairCovBudget_le_pairCovUpper :
      ∀ j,
        gaussianPairCovUpper j + twoPointSlack j + productSlack j
          ≤ pairCovUpper j) :
    TrackBLinearPrimeScheduledGaussianTailCertificate
      Q point freshLo freshHi good M buffer beta tailUpper pairCovUpper
      countMean countSecond gaussianTail gaussianPair onePointSlack
      twoPointSlack productSlack gaussianPairCovUpper :=
  trackBLinearPrimeScheduledGaussianTailCertificate_of_injOn
    (fun j => trackBLinearPrimeMesh_injOn_of_strict Q point j (point_strict j))
    countMean_le_Q_beta tailUpper_nonneg pairCovUpper_nonneg countSecond_budget
    gaussian_one_point_lower one_point_compare_lower tail_prob_le_tailUpper
    pair_compare_upper gaussian_pair_cov_upper tail_product_compare_lower
    pairCovBudget_le_pairCovUpper




noncomputable def trackBLinearPrimeScheduledGaussianComparisonCertificate_of_parts
    {lo hi Q : ℕ → ℕ} {point freshLo freshHi : ℕ → ℕ → ℕ}
    {M buffer : ℕ → ℝ} {good : ℕ → Set Omega} {r : ℕ → ℕ}
    {failGood failOverlap : ℕ → ℝ≥0∞}
    {beta tailUpper pairCovUpper countMean countSecond V flat rho : ℕ → ℝ}
    {gaussianTail : ℕ → ℕ → ℝ} {gaussianPair : ℕ → ℕ → ℕ → ℝ}
    {onePointSlack twoPointSlack productSlack gaussianPairCovUpper : ℕ → ℝ}
    (stage :
      TrackBLinearPrimeScheduledStageCertificate
        lo hi Q point M r failGood failOverlap countMean countSecond)
    (goodCert : TrackBLinearPrimeScheduledGoodEventCertificate good failGood)
    (geom :
      TrackBLinearPrimeScheduledGeometryCertificate
        Q point freshLo freshHi good V flat rho)
    (tails :
      TrackBLinearPrimeScheduledGaussianTailCertificate
        Q point freshLo freshHi good M buffer beta tailUpper pairCovUpper
        countMean countSecond gaussianTail gaussianPair onePointSlack
        twoPointSlack productSlack gaussianPairCovUpper)
    (rem :
      TrackBLinearPrimeScheduledRemainderBadManyCertificate
        Q point freshLo freshHi good buffer r failOverlap) :
    TrackBLinearPrimeScheduledGaussianComparisonCertificate where
  lo := lo
  hi := hi
  M := M
  buffer := buffer
  Q := Q
  point := point
  freshLo := freshLo
  freshHi := freshHi
  good := good
  r := r
  failGood := failGood
  failOverlap := failOverlap
  beta := beta
  tailUpper := tailUpper
  pairCovUpper := pairCovUpper
  countMean := countMean
  countSecond := countSecond
  V := V
  flat := flat
  rho := rho
  gaussianTail := gaussianTail
  gaussianPair := gaussianPair
  onePointSlack := onePointSlack
  twoPointSlack := twoPointSlack
  productSlack := productSlack
  gaussianPairCovUpper := gaussianPairCovUpper
  r_pos := stage.r_pos
  countMean_pos := stage.countMean_pos
  r_le_half_countMean := stage.r_le_half_countMean
  testSet_in_block := stage.testSet_in_block
  variance_floor := geom.variance_floor
  coeff_flat := geom.coeff_flat
  covariance_bound := geom.covariance_bound
  lo_tendsto_atTop := stage.lo_tendsto_atTop
  M_tendsto_atTop := stage.M_tendsto_atTop
  good_measurable := goodCert.good_measurable
  countMean_le_beta_sum := tails.countMean_le_beta_sum
  covarianceBudget_le_countSecond := tails.covarianceBudget_le_countSecond
  gaussian_one_point_lower := tails.gaussian_one_point_lower
  one_point_compare_lower := tails.one_point_compare_lower
  tail_prob_le_tailUpper := tails.tail_prob_le_tailUpper
  pair_compare_upper := tails.pair_compare_upper
  gaussian_pair_cov_upper := tails.gaussian_pair_cov_upper
  tail_product_compare_lower := tails.tail_product_compare_lower
  pairCovBudget_le_pairCovUpper := tails.pairCovBudget_le_pairCovUpper
  fail_summable := stage.fail_summable
  prob_good_compl := goodCert.prob_good_compl
  prob_overlap_many :=
    prob_scheduledOverlapMany_le_of_remainderBadManyCertificate
      Q point freshLo freshHi good M buffer r failOverlap rem



noncomputable def trackBLinearPrimeGaussianComparisonCertificate_of_scheduled
    (h : TrackBLinearPrimeScheduledGaussianComparisonCertificate) :
    TrackBLinearPrimeGaussianComparisonCertificate where
  lo := h.lo
  hi := h.hi
  M := h.M
  buffer := h.buffer
  testSet := trackBLinearPrimeMeshTestSet h.Q h.point
  freshSet := trackBLinearPrimeScheduledFreshSet h.Q h.point h.freshLo h.freshHi
  coeff := trackBLinearPrimeScheduledFreshCoeff h.Q h.point h.freshLo h.freshHi
  good := h.good
  r := h.r
  failGood := h.failGood
  failOverlap := h.failOverlap
  beta := h.beta
  tailUpper := h.tailUpper
  pairCovUpper := h.pairCovUpper
  countMean := h.countMean
  countSecond := h.countSecond
  V := h.V
  flat := h.flat
  rho := h.rho
  gaussianTail := h.gaussianTail
  gaussianPair := h.gaussianPair
  onePointSlack := h.onePointSlack
  twoPointSlack := h.twoPointSlack
  productSlack := h.productSlack
  gaussianPairCovUpper := h.gaussianPairCovUpper
  r_pos := h.r_pos
  countMean_pos := h.countMean_pos
  r_le_half_countMean := h.r_le_half_countMean
  testSet_in_block := h.testSet_in_block
  variance_floor := by
    intro omega j N hgood hN
    exact h.variance_floor omega j N hgood hN
  coeff_flat := by
    intro omega j N p hgood hN hp
    exact h.coeff_flat omega j N p hgood hN hp
  covariance_bound := by
    intro omega j N N' hgood hN hN' hne
    exact h.covariance_bound omega j N N' hgood hN hN' hne
  lo_tendsto_atTop := h.lo_tendsto_atTop
  M_tendsto_atTop := h.M_tendsto_atTop
  exceedance_measurable := by
    intro j N
    exact
      measurableSet_trackBThresholdExceedanceEvent_scheduledCore
        h.Q h.point h.freshLo h.freshHi h.good h.M h.buffer j N
        (h.good_measurable j)
  countMean_le_beta_sum := h.countMean_le_beta_sum
  covarianceBudget_le_countSecond := h.covarianceBudget_le_countSecond
  gaussian_one_point_lower := h.gaussian_one_point_lower
  one_point_compare_lower := by
    intro j N hN
    exact h.one_point_compare_lower j N hN
  tail_prob_le_tailUpper := by
    intro j N hN
    exact h.tail_prob_le_tailUpper j N hN
  pair_compare_upper := by
    intro j N N' hN hN' hne
    exact h.pair_compare_upper j N N' hN hN' hne
  gaussian_pair_cov_upper := h.gaussian_pair_cov_upper
  tail_product_compare_lower := by
    intro j N N' hN hN' hne
    exact h.tail_product_compare_lower j N N' hN hN' hne
  pairCovBudget_le_pairCovUpper := h.pairCovBudget_le_pairCovUpper
  fail_summable := h.fail_summable
  prob_good_compl := h.prob_good_compl
  prob_overlap_many := by
    intro j
    exact h.prob_overlap_many j


end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem520/HarperScheduledOffDiagonal.lean.
section

open Set Function Filter Finset MeasureTheory Topology
open scoped BigOperators

noncomputable section

namespace Erdos
namespace Problem520









theorem abs_cos_sq_sub_cos_sq_le_two_mul_abs_sub (x z : ℝ) :
    |Real.cos x ^ 2 - Real.cos z ^ 2| ≤ 2 * |x - z| := by
  have hdiff := Real.abs_cos_sub_cos_le x z
  have hsum : |Real.cos x + Real.cos z| ≤ 2 := by
    calc
      |Real.cos x + Real.cos z| ≤
          |Real.cos x| + |Real.cos z| := abs_add_le _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one x)
        (Real.abs_cos_le_one z)
      _ = 2 := by norm_num
  rw [show Real.cos x ^ 2 - Real.cos z ^ 2 =
      (Real.cos x - Real.cos z) * (Real.cos x + Real.cos z) by ring,
    abs_mul]
  calc
    |Real.cos x - Real.cos z| * |Real.cos x + Real.cos z| ≤
        |x - z| * 2 :=
      mul_le_mul hdiff hsum (abs_nonneg _) (abs_nonneg _)
    _ = 2 * |x - z| := by ring


theorem abs_harperLinearPrimeCenteredVariance_sub_diagonal_le
    {p : ℕ} (hp : 16 ≤ p) (t u : ℝ) :
    |harperLinearPrimeCenteredVariance p t u -
        harperLinearPrimeCenteredVariance p t t| ≤
      2 * |u - t| * Real.log (p : ℝ) / (p : ℝ) := by
  have hp0 : 0 < p := by omega
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
  have hlog : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
  let q : ℝ := 1 - harperTiltBias p t ^ 2
  have hq0 : 0 ≤ q :=
    (three_fourths_le_one_sub_harperTiltBias_sq hp t).trans' (by norm_num)
  have hq1 : q ≤ 1 := one_sub_harperTiltBias_sq_le_one p t
  have harg :
      |u * Real.log (p : ℝ) - t * Real.log (p : ℝ)| =
        |u - t| * Real.log (p : ℝ) := by
    rw [← sub_mul, abs_mul, abs_of_nonneg hlog]
  have hcos := abs_cos_sq_sub_cos_sq_le_two_mul_abs_sub
    (u * Real.log (p : ℝ)) (t * Real.log (p : ℝ))
  rw [harg] at hcos
  unfold harperLinearPrimeCenteredVariance
  rw [harperPrimeCoefficient_sq hp0, harperPrimeCoefficient_sq hp0,
    ← sub_mul, abs_mul, abs_of_nonneg hq0]
  have hcoeff :
      |Real.cos (u * Real.log (p : ℝ)) ^ 2 / (p : ℝ) -
          Real.cos (t * Real.log (p : ℝ)) ^ 2 / (p : ℝ)| ≤
        (2 * |u - t| * Real.log (p : ℝ)) / (p : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos hpR]
    exact div_le_div_of_nonneg_right (by
      simpa only [mul_assoc] using hcos) hpR.le
  calc
    |Real.cos (u * Real.log (p : ℝ)) ^ 2 / (p : ℝ) -
          Real.cos (t * Real.log (p : ℝ)) ^ 2 / (p : ℝ)| * q ≤
        ((2 * |u - t| * Real.log (p : ℝ)) / (p : ℝ)) * 1 :=
      mul_le_mul hcoeff hq1 hq0
        (by positivity)
    _ = 2 * |u - t| * Real.log (p : ℝ) / (p : ℝ) := by ring


theorem abs_harperLinearBlockVariance_sub_diagonal_le_sum
    (y : ℕ) (S : Finset (HarperPrimeIndex y))
    (h16 : ∀ p ∈ S, 16 ≤ p.1) (t u : ℝ) :
    |harperLinearBlockVariance y S t u -
        harperLinearBlockVariance y S t t| ≤
      ∑ p ∈ S, 2 * |u - t| * Real.log (p.1 : ℝ) / (p.1 : ℝ) := by
  unfold harperLinearBlockVariance
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ p ∈ S,
        (harperLinearPrimeCenteredVariance p.1 t u -
          harperLinearPrimeCenteredVariance p.1 t t)| ≤
        ∑ p ∈ S,
          |harperLinearPrimeCenteredVariance p.1 t u -
            harperLinearPrimeCenteredVariance p.1 t t| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ S,
        2 * |u - t| * Real.log (p.1 : ℝ) / (p.1 : ℝ) := by
      exact Finset.sum_le_sum fun p hp ↦
        abs_harperLinearPrimeCenteredVariance_sub_diagonal_le
          (h16 p hp) t u



theorem abs_harperScheduledLinearBlockVariance_sub_diagonal_le
    (y j : ℕ) (t u : ℝ) :
    |harperLinearBlockVariance y (harperScheduledPrimeBlock y j) t u -
        harperLinearBlockVariance y (harperScheduledPrimeBlock y j) t t| ≤
      (2 * |u - t| * Real.log (harperBlockEndpoint (j + 1) : ℝ)) *
        ∑ p ∈ harperScheduledPrimeBlock y j, (p.1 : ℝ)⁻¹ := by
  have hraw := abs_harperLinearBlockVariance_sub_diagonal_le_sum y
    (harperScheduledPrimeBlock y j)
    (fun p hp ↦ sixteen_le_prime_of_mem_harperScheduledPrimeBlock hp) t u
  calc
    |harperLinearBlockVariance y (harperScheduledPrimeBlock y j) t u -
        harperLinearBlockVariance y (harperScheduledPrimeBlock y j) t t| ≤
      ∑ p ∈ harperScheduledPrimeBlock y j,
        2 * |u - t| * Real.log (p.1 : ℝ) / (p.1 : ℝ) := hraw
    _ ≤ ∑ p ∈ harperScheduledPrimeBlock y j,
        (2 * |u - t| *
          Real.log (harperBlockEndpoint (j + 1) : ℝ)) *
            (p.1 : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro p hp
      have hp0 : 0 < p.1 := by
        have := sixteen_le_prime_of_mem_harperScheduledPrimeBlock hp
        omega
      have hpR : (0 : ℝ) < p.1 := by exact_mod_cast hp0
      have hpB : p.1 ≤ harperBlockEndpoint (j + 1) :=
        (mem_harperScheduledPrimeBlock p).mp hp |>.2
      have hpBR : (p.1 : ℝ) ≤ harperBlockEndpoint (j + 1) := by
        exact_mod_cast hpB
      have hlog : Real.log (p.1 : ℝ) ≤
          Real.log (harperBlockEndpoint (j + 1) : ℝ) :=
        Real.log_le_log hpR hpBR
      have hmul : 2 * |u - t| * Real.log (p.1 : ℝ) ≤
          2 * |u - t| *
            Real.log (harperBlockEndpoint (j + 1) : ℝ) := by
        exact mul_le_mul_of_nonneg_left hlog (by positivity)
      calc
        2 * |u - t| * Real.log (p.1 : ℝ) / (p.1 : ℝ) ≤
            (2 * |u - t| *
              Real.log (harperBlockEndpoint (j + 1) : ℝ)) /
                (p.1 : ℝ) :=
          div_le_div_of_nonneg_right hmul hpR.le
        _ = (2 * |u - t| *
              Real.log (harperBlockEndpoint (j + 1) : ℝ)) *
                (p.1 : ℝ)⁻¹ := by rw [div_eq_mul_inv]
    _ = (2 * |u - t| *
          Real.log (harperBlockEndpoint (j + 1) : ℝ)) *
        ∑ p ∈ harperScheduledPrimeBlock y j, (p.1 : ℝ)⁻¹ := by
      rw [Finset.mul_sum]

theorem abs_harperScheduledLinearBlockVariance_sub_diagonal_le_three_mul
    (y j : ℕ) (t u δ : ℝ)
    (hδ0 : 0 ≤ δ)
    (hmass : (∑ p ∈ harperScheduledPrimeBlock y j, (p.1 : ℝ)⁻¹) ≤
      (3 / 2 : ℝ))
    (hscale : |u - t| *
      Real.log (harperBlockEndpoint (j + 1) : ℝ) ≤ δ) :
    |harperLinearBlockVariance y (harperScheduledPrimeBlock y j) t u -
        harperLinearBlockVariance y (harperScheduledPrimeBlock y j) t t| ≤
      3 * δ := by
  have hmass0 : 0 ≤
      ∑ p ∈ harperScheduledPrimeBlock y j, (p.1 : ℝ)⁻¹ :=
    Finset.sum_nonneg fun p _hp ↦ by positivity
  have hscale2 :
      2 * |u - t| * Real.log (harperBlockEndpoint (j + 1) : ℝ) ≤
        2 * δ := by nlinarith
  calc
    |harperLinearBlockVariance y (harperScheduledPrimeBlock y j) t u -
        harperLinearBlockVariance y (harperScheduledPrimeBlock y j) t t| ≤
      (2 * |u - t| * Real.log (harperBlockEndpoint (j + 1) : ℝ)) *
        ∑ p ∈ harperScheduledPrimeBlock y j, (p.1 : ℝ)⁻¹ :=
      abs_harperScheduledLinearBlockVariance_sub_diagonal_le y j t u
    _ ≤ (2 * δ) *
        ∑ p ∈ harperScheduledPrimeBlock y j, (p.1 : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right hscale2 hmass0
    _ ≤ (2 * δ) * (3 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = 3 * δ := by ring




theorem abs_harperLinearPrimeMean_sub_diagonal_le
    {p : ℕ} (hp : 0 < p) (t u : ℝ) :
    |harperLinearPrimeMean p t u - harperLinearPrimeMean p t t| ≤
      2 * |u - t| * Real.log (p : ℝ) / (p : ℝ) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hsqrt : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.2 hpR
  have hsqrtSq : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) :=
    Real.sq_sqrt hpR.le
  have hlog : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
  have harg :
      |u * Real.log (p : ℝ) - t * Real.log (p : ℝ)| =
        |u - t| * Real.log (p : ℝ) := by
    rw [← sub_mul, abs_mul, abs_of_nonneg hlog]
  have hcos := Real.abs_cos_sub_cos_le
    (u * Real.log (p : ℝ)) (t * Real.log (p : ℝ))
  rw [harg] at hcos
  have hbias := abs_harperTiltBias_le hp t
  unfold harperLinearPrimeMean
  rw [← mul_sub, ← sub_div, abs_mul, abs_div, abs_of_pos hsqrt]
  calc
    |harperTiltBias p t| *
        (|Real.cos (u * Real.log (p : ℝ)) -
            Real.cos (t * Real.log (p : ℝ))| /
          Real.sqrt (p : ℝ)) ≤
      (2 * (Real.sqrt (p : ℝ))⁻¹) *
        ((|u - t| * Real.log (p : ℝ)) /
          Real.sqrt (p : ℝ)) := by
      apply mul_le_mul hbias
      · exact div_le_div_of_nonneg_right hcos hsqrt.le
      · positivity
      · positivity
    _ = 2 * |u - t| * Real.log (p : ℝ) / (p : ℝ) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      calc
        (2 * (Real.sqrt (p : ℝ))⁻¹) *
            (|u - t| * Real.log (p : ℝ) *
              (Real.sqrt (p : ℝ))⁻¹) =
          2 * |u - t| * Real.log (p : ℝ) *
            ((Real.sqrt (p : ℝ))⁻¹ ^ 2) := by ring
        _ = 2 * |u - t| * Real.log (p : ℝ) * (p : ℝ)⁻¹ := by
          rw [inv_pow, hsqrtSq]

theorem abs_harperPrimeSecondHarmonic_sub_diagonal_le
    {p : ℕ} (hp : 0 < p) (t u : ℝ) :
    |harperPrimeSecondHarmonic p u - harperPrimeSecondHarmonic p t| ≤
      |u - t| * Real.log (p : ℝ) / (p : ℝ) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hlog : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
  have harg :
      |2 * (u * Real.log (p : ℝ)) -
          2 * (t * Real.log (p : ℝ))| =
        2 * (|u - t| * Real.log (p : ℝ)) := by
    rw [show 2 * (u * Real.log (p : ℝ)) -
        2 * (t * Real.log (p : ℝ)) =
      2 * ((u - t) * Real.log (p : ℝ)) by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_mul, abs_of_nonneg hlog]
  have hcos := Real.abs_cos_sub_cos_le
    (2 * (u * Real.log (p : ℝ)))
    (2 * (t * Real.log (p : ℝ)))
  rw [harg] at hcos
  unfold harperPrimeSecondHarmonic
  rw [← sub_div, abs_div, abs_of_pos (by positivity :
    (0 : ℝ) < 2 * (p : ℝ))]
  calc
    |Real.cos (2 * (u * Real.log (p : ℝ))) -
        Real.cos (2 * (t * Real.log (p : ℝ)))| /
          (2 * (p : ℝ)) ≤
      (2 * (|u - t| * Real.log (p : ℝ))) /
          (2 * (p : ℝ)) :=
      div_le_div_of_nonneg_right hcos (by positivity)
    _ = |u - t| * Real.log (p : ℝ) / (p : ℝ) := by
      field_simp

theorem abs_harperPrimeMainMean_sub_diagonal_le
    {p : ℕ} (hp : 0 < p) (t u : ℝ) :
    |(harperLinearPrimeMean p t u - harperPrimeSecondHarmonic p u) -
        (harperLinearPrimeMean p t t - harperPrimeSecondHarmonic p t)| ≤
      3 * |u - t| * Real.log (p : ℝ) / (p : ℝ) := by
  have hlinear := abs_harperLinearPrimeMean_sub_diagonal_le hp t u
  have hsecond := abs_harperPrimeSecondHarmonic_sub_diagonal_le hp t u
  calc
    |(harperLinearPrimeMean p t u - harperPrimeSecondHarmonic p u) -
        (harperLinearPrimeMean p t t - harperPrimeSecondHarmonic p t)| =
      |(harperLinearPrimeMean p t u - harperLinearPrimeMean p t t) -
        (harperPrimeSecondHarmonic p u -
          harperPrimeSecondHarmonic p t)| := by
      congr 1
      ring
    _ ≤ |harperLinearPrimeMean p t u - harperLinearPrimeMean p t t| +
        |harperPrimeSecondHarmonic p u -
          harperPrimeSecondHarmonic p t| := abs_sub _ _
    _ ≤ (2 * |u - t| * Real.log (p : ℝ) / (p : ℝ)) +
        (|u - t| * Real.log (p : ℝ) / (p : ℝ)) :=
      (add_le_add) hlinear hsecond
    _ = 3 * |u - t| * Real.log (p : ℝ) / (p : ℝ) := by ring

theorem abs_harperLogMainBlockMean_sub_diagonal_le_sum
    (y : ℕ) (S : Finset (HarperPrimeIndex y))
    (hpos : ∀ p ∈ S, 0 < p.1) (t u : ℝ) :
    |harperLogMainBlockMean y S t u -
        harperLogMainBlockMean y S t t| ≤
      ∑ p ∈ S, 3 * |u - t| * Real.log (p.1 : ℝ) / (p.1 : ℝ) := by
  unfold harperLogMainBlockMean
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ p ∈ S,
        ((harperLinearPrimeMean p.1 t u - harperPrimeSecondHarmonic p.1 u) -
          (harperLinearPrimeMean p.1 t t -
            harperPrimeSecondHarmonic p.1 t))| ≤
      ∑ p ∈ S,
        |(harperLinearPrimeMean p.1 t u -
            harperPrimeSecondHarmonic p.1 u) -
          (harperLinearPrimeMean p.1 t t -
            harperPrimeSecondHarmonic p.1 t)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ S,
        3 * |u - t| * Real.log (p.1 : ℝ) / (p.1 : ℝ) := by
      exact Finset.sum_le_sum fun p hp ↦
        abs_harperPrimeMainMean_sub_diagonal_le (hpos p hp) t u

theorem abs_harperScheduledLogMainBlockMean_sub_diagonal_le
    (y j : ℕ) (t u : ℝ) :
    |harperLogMainBlockMean y (harperScheduledPrimeBlock y j) t u -
        harperLogMainBlockMean y (harperScheduledPrimeBlock y j) t t| ≤
      (3 * |u - t| * Real.log (harperBlockEndpoint (j + 1) : ℝ)) *
        ∑ p ∈ harperScheduledPrimeBlock y j, (p.1 : ℝ)⁻¹ := by
  have hraw := abs_harperLogMainBlockMean_sub_diagonal_le_sum y
    (harperScheduledPrimeBlock y j)
    (fun p hp ↦ by
      have := sixteen_le_prime_of_mem_harperScheduledPrimeBlock hp
      omega) t u
  calc
    |harperLogMainBlockMean y (harperScheduledPrimeBlock y j) t u -
        harperLogMainBlockMean y (harperScheduledPrimeBlock y j) t t| ≤
      ∑ p ∈ harperScheduledPrimeBlock y j,
        3 * |u - t| * Real.log (p.1 : ℝ) / (p.1 : ℝ) := hraw
    _ ≤ ∑ p ∈ harperScheduledPrimeBlock y j,
        (3 * |u - t| *
          Real.log (harperBlockEndpoint (j + 1) : ℝ)) *
            (p.1 : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro p hp
      have hp0 : 0 < p.1 := by
        have := sixteen_le_prime_of_mem_harperScheduledPrimeBlock hp
        omega
      have hpR : (0 : ℝ) < p.1 := by exact_mod_cast hp0
      have hpB : p.1 ≤ harperBlockEndpoint (j + 1) :=
        (mem_harperScheduledPrimeBlock p).mp hp |>.2
      have hpBR : (p.1 : ℝ) ≤ harperBlockEndpoint (j + 1) := by
        exact_mod_cast hpB
      have hlog : Real.log (p.1 : ℝ) ≤
          Real.log (harperBlockEndpoint (j + 1) : ℝ) :=
        Real.log_le_log hpR hpBR
      have hmul : 3 * |u - t| * Real.log (p.1 : ℝ) ≤
          3 * |u - t| *
            Real.log (harperBlockEndpoint (j + 1) : ℝ) := by
        exact mul_le_mul_of_nonneg_left hlog (by positivity)
      calc
        3 * |u - t| * Real.log (p.1 : ℝ) / (p.1 : ℝ) ≤
            (3 * |u - t| *
              Real.log (harperBlockEndpoint (j + 1) : ℝ)) /
                (p.1 : ℝ) :=
          div_le_div_of_nonneg_right hmul hpR.le
        _ = (3 * |u - t| *
              Real.log (harperBlockEndpoint (j + 1) : ℝ)) *
                (p.1 : ℝ)⁻¹ := by rw [div_eq_mul_inv]
    _ = (3 * |u - t| *
          Real.log (harperBlockEndpoint (j + 1) : ℝ)) *
        ∑ p ∈ harperScheduledPrimeBlock y j, (p.1 : ℝ)⁻¹ := by
      rw [Finset.mul_sum]

theorem abs_harperScheduledLogMainBlockMean_sub_diagonal_le_nine_halves_mul
    (y j : ℕ) (t u δ : ℝ)
    (hδ0 : 0 ≤ δ)
    (hmass : (∑ p ∈ harperScheduledPrimeBlock y j, (p.1 : ℝ)⁻¹) ≤
      (3 / 2 : ℝ))
    (hscale : |u - t| *
      Real.log (harperBlockEndpoint (j + 1) : ℝ) ≤ δ) :
    |harperLogMainBlockMean y (harperScheduledPrimeBlock y j) t u -
        harperLogMainBlockMean y (harperScheduledPrimeBlock y j) t t| ≤
      (9 / 2 : ℝ) * δ := by
  have hmass0 : 0 ≤
      ∑ p ∈ harperScheduledPrimeBlock y j, (p.1 : ℝ)⁻¹ :=
    Finset.sum_nonneg fun p _hp ↦ by positivity
  have hscale3 :
      3 * |u - t| * Real.log (harperBlockEndpoint (j + 1) : ℝ) ≤
        3 * δ := by nlinarith
  calc
    |harperLogMainBlockMean y (harperScheduledPrimeBlock y j) t u -
        harperLogMainBlockMean y (harperScheduledPrimeBlock y j) t t| ≤
      (3 * |u - t| * Real.log (harperBlockEndpoint (j + 1) : ℝ)) *
        ∑ p ∈ harperScheduledPrimeBlock y j, (p.1 : ℝ)⁻¹ :=
      abs_harperScheduledLogMainBlockMean_sub_diagonal_le y j t u
    _ ≤ (3 * δ) *
        ∑ p ∈ harperScheduledPrimeBlock y j, (p.1 : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right hscale3 hmass0
    _ ≤ (3 * δ) * (3 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = (9 / 2 : ℝ) * δ := by ring



end Problem520
end Erdos

end
