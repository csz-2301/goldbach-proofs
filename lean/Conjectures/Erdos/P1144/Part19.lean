import Conjectures.Erdos.P1144.Part17
import Conjectures.Erdos.P1144.Part15
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

-- Adapted from Sigurd William Rachlew Høystad's Erdős #1144 proof.
-- https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6
-- Apache-2.0, see the original project license and third-party notices.

-- Adapted from Erdos/Problem1144/FractionalMomentPositiveProbability.lean.
section

open MeasureTheory Set
open scoped ENNReal

namespace Erdos
namespace Problem1144













def halfMomentLargeEvent {Omega : Type*} (Z : Omega → ℝ) (a : ℝ) :
    Set Omega :=
  {omega | a / 2 ≤ Z omega ^ ((1 : ℝ) / 2)}



theorem halfMoment_le_half_add_largeEventHolder_of_largerMoment
    {Omega : Type*} [MeasurableSpace Omega] {nu : Measure Omega}
    [IsProbabilityMeasure nu] {Z : Omega → ℝ} {a b r : ℝ}
    (hlarge : MeasurableSet (halfMomentLargeEvent Z a))
    (hZnonneg : ∀ omega, 0 ≤ Z omega)
    (hhalfInt : Integrable (fun omega ↦ Z omega ^ ((1 : ℝ) / 2)) nu)
    (hhalfLp : MemLp (fun omega ↦ Z omega ^ ((1 : ℝ) / 2))
      (ENNReal.ofReal (r / ((1 : ℝ) / 2))) nu)
    (hr : (1 : ℝ) / 2 < r)
    (ha : 0 ≤ a)
    (hhalf : a ≤ ∫ omega, Z omega ^ ((1 : ℝ) / 2) ∂nu)
    (hlarger : (∫ omega, Z omega ^ r ∂nu) ≤ b) :
    a / 2 ≤
      (nu.real (halfMomentLargeEvent Z a)) ^
          (1 - ((1 : ℝ) / 2) / r) *
        b ^ (((1 : ℝ) / 2) / r) := by
  let G : Set Omega := halfMomentLargeEvent Z a
  let W : Omega → ℝ := fun omega ↦ Z omega ^ ((1 : ℝ) / 2)
  have hWnonneg : ∀ omega, 0 ≤ W omega :=
    fun omega ↦ Real.rpow_nonneg (hZnonneg omega) _
  have hsplit :
      ∫ omega, W omega ∂nu =
        (∫ omega in G, W omega ∂nu) +
          ∫ omega in Gᶜ, W omega ∂nu := by
    have hmeasure : nu.restrict G + nu.restrict Gᶜ = nu :=
      Measure.restrict_add_restrict_compl hlarge
    calc
      ∫ omega, W omega ∂nu =
          ∫ omega, W omega ∂(nu.restrict G + nu.restrict Gᶜ) := by
            rw [hmeasure]
      _ = (∫ omega in G, W omega ∂nu) +
          ∫ omega in Gᶜ, W omega ∂nu :=
        integral_add_measure hhalfInt.integrableOn hhalfInt.integrableOn
  have hcomplPoint : ∀ omega ∈ Gᶜ, W omega ≤ a / 2 := by
    intro omega homega
    have hnot : ¬ a / 2 ≤ W omega := by
      simpa only [G, W, halfMomentLargeEvent, Set.mem_compl_iff,
        Set.mem_setOf_eq] using homega
    exact (lt_of_not_ge hnot).le
  have hcompl : (∫ omega in Gᶜ, W omega ∂nu) ≤ a / 2 := by
    calc
      (∫ omega in Gᶜ, W omega ∂nu) ≤
          ∫ _omega in Gᶜ, a / 2 ∂nu := by
        exact setIntegral_mono_on hhalfInt.integrableOn
          (integrableOn_const (measure_ne_top nu Gᶜ)) hlarge.compl hcomplPoint
      _ = nu.real Gᶜ * (a / 2) := by simp
      _ ≤ 1 * (a / 2) := by
        exact mul_le_mul_of_nonneg_right
          (show nu.real Gᶜ ≤ 1 from measureReal_le_one)
          (div_nonneg ha (by norm_num))
      _ = a / 2 := one_mul _
  have hholder :=
    Erdos.Problem520.integralOn_rpow_le_measure_rpow_mul_integral_rpow
      (nu := nu) (Z := Z) (G := G)
      hlarge (q := (1 : ℝ) / 2) (r := r)
      (by norm_num) hr hZnonneg hhalfLp
  have hlargerNonneg : 0 ≤ ∫ omega, Z omega ^ r ∂nu :=
    integral_nonneg fun omega ↦ Real.rpow_nonneg (hZnonneg omega) _
  have hb : 0 ≤ b := hlargerNonneg.trans hlarger
  have hgood :
      (∫ omega in G, W omega ∂nu) ≤
        (nu.real G) ^ (1 - ((1 : ℝ) / 2) / r) *
          b ^ (((1 : ℝ) / 2) / r) := by
    have hmomentPow :
        (∫ omega, Z omega ^ r ∂nu) ^ (((1 : ℝ) / 2) / r) ≤
          b ^ (((1 : ℝ) / 2) / r) := by
      exact Real.rpow_le_rpow hlargerNonneg hlarger
        (div_nonneg (by norm_num) (by linarith [hr]))
    calc
      (∫ omega in G, W omega ∂nu) ≤
          (nu.real G) ^ (1 - ((1 : ℝ) / 2) / r) *
            (∫ omega, Z omega ^ r ∂nu) ^
              (((1 : ℝ) / 2) / r) := by
        simpa only [W] using hholder
      _ ≤ (nu.real G) ^ (1 - ((1 : ℝ) / 2) / r) *
          b ^ (((1 : ℝ) / 2) / r) :=
        mul_le_mul_of_nonneg_left hmomentPow
          (Real.rpow_nonneg (show 0 ≤ nu.real G from measureReal_nonneg) _)
  have htotal :
      a ≤ (nu.real G) ^ (1 - ((1 : ℝ) / 2) / r) *
          b ^ (((1 : ℝ) / 2) / r) + a / 2 := by
    calc
      a ≤ ∫ omega, W omega ∂nu := hhalf
      _ = (∫ omega in G, W omega ∂nu) +
          ∫ omega in Gᶜ, W omega ∂nu := hsplit
      _ ≤ (nu.real G) ^ (1 - ((1 : ℝ) / 2) / r) *
          b ^ (((1 : ℝ) / 2) / r) + a / 2 := add_le_add hgood hcompl
  change a / 2 ≤
    (nu.real G) ^ (1 - ((1 : ℝ) / 2) / r) *
      b ^ (((1 : ℝ) / 2) / r)
  linarith




theorem halfMoment_le_half_add_largeEventHolder_twoThird
    {Omega : Type*} [MeasurableSpace Omega] {nu : Measure Omega}
    [IsProbabilityMeasure nu] {Z : Omega → ℝ} {a b : ℝ}
    (hlarge : MeasurableSet (halfMomentLargeEvent Z a))
    (hZnonneg : ∀ omega, 0 ≤ Z omega)
    (hhalfInt : Integrable (fun omega ↦ Z omega ^ ((1 : ℝ) / 2)) nu)
    (hhalfLp : MemLp (fun omega ↦ Z omega ^ ((1 : ℝ) / 2))
      (ENNReal.ofReal ((4 : ℝ) / 3)) nu)
    (ha : 0 ≤ a)
    (hhalf : a ≤ ∫ omega, Z omega ^ ((1 : ℝ) / 2) ∂nu)
    (htwoThird :
      (∫ omega, Z omega ^ ((2 : ℝ) / 3) ∂nu) ≤ b) :
    a / 2 ≤
      (nu.real (halfMomentLargeEvent Z a)) ^ ((1 : ℝ) / 4) *
        b ^ ((3 : ℝ) / 4) := by
  have h := halfMoment_le_half_add_largeEventHolder_of_largerMoment
    (r := (2 : ℝ) / 3) hlarge hZnonneg hhalfInt
    (by norm_num; exact hhalfLp) (by norm_num) ha hhalf htwoThird
  norm_num at h ⊢
  exact h



theorem rpow_four_halfMoment_twoThird_ratio_le_measureReal_largeEvent
    {Omega : Type*} [MeasurableSpace Omega] {nu : Measure Omega}
    [IsProbabilityMeasure nu] {Z : Omega → ℝ} {a b : ℝ}
    (hlarge : MeasurableSet (halfMomentLargeEvent Z a))
    (hZnonneg : ∀ omega, 0 ≤ Z omega)
    (hhalfInt : Integrable (fun omega ↦ Z omega ^ ((1 : ℝ) / 2)) nu)
    (hhalfLp : MemLp (fun omega ↦ Z omega ^ ((1 : ℝ) / 2))
      (ENNReal.ofReal ((4 : ℝ) / 3)) nu)
    (ha : 0 < a) (hb : 0 < b)
    (hhalf : a ≤ ∫ omega, Z omega ^ ((1 : ℝ) / 2) ∂nu)
    (htwoThird :
      (∫ omega, Z omega ^ ((2 : ℝ) / 3) ∂nu) ≤ b) :
    ((a / 2) / b ^ ((3 : ℝ) / 4)) ^ (4 : ℝ) ≤
      nu.real (halfMomentLargeEvent Z a) := by
  have hroot := halfMoment_le_half_add_largeEventHolder_twoThird
    hlarge hZnonneg hhalfInt hhalfLp ha.le hhalf htwoThird
  have hbpow : 0 < b ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos hb _
  have hdiv :
      (a / 2) / b ^ ((3 : ℝ) / 4) ≤
        (nu.real (halfMomentLargeEvent Z a)) ^ ((1 : ℝ) / 4) := by
    exact (div_le_iff₀ hbpow).2 (by simpa [mul_comm] using hroot)
  have hpow := Real.rpow_le_rpow
    (div_nonneg (div_nonneg ha.le (by norm_num)) hbpow.le) hdiv
    (by norm_num : (0 : ℝ) ≤ 4)
  calc
    ((a / 2) / b ^ ((3 : ℝ) / 4)) ^ (4 : ℝ) ≤
        ((nu.real (halfMomentLargeEvent Z a)) ^ ((1 : ℝ) / 4)) ^
          (4 : ℝ) := hpow
    _ = nu.real (halfMomentLargeEvent Z a) := by
      rw [← Real.rpow_mul measureReal_nonneg]
      norm_num



theorem criticalScale_halfMoment_twoThird_probability_lower
    {Omega : Type*} [MeasurableSpace Omega] {nu : Measure Omega}
    [IsProbabilityMeasure nu] {Z : Omega → ℝ} {c C K : ℝ}
    (hlarge : MeasurableSet
      (halfMomentLargeEvent Z (c * K ^ ((1 : ℝ) / 2))))
    (hZnonneg : ∀ omega, 0 ≤ Z omega)
    (hhalfInt : Integrable (fun omega ↦ Z omega ^ ((1 : ℝ) / 2)) nu)
    (hhalfLp : MemLp (fun omega ↦ Z omega ^ ((1 : ℝ) / 2))
      (ENNReal.ofReal ((4 : ℝ) / 3)) nu)
    (hc : 0 < c) (hC : 0 < C) (hK : 0 < K)
    (hhalf :
      c * K ^ ((1 : ℝ) / 2) ≤
        ∫ omega, Z omega ^ ((1 : ℝ) / 2) ∂nu)
    (htwoThird :
      (∫ omega, Z omega ^ ((2 : ℝ) / 3) ∂nu) ≤
        C * K ^ ((2 : ℝ) / 3)) :
    (c / (2 * C ^ ((3 : ℝ) / 4))) ^ (4 : ℝ) ≤
      nu.real (halfMomentLargeEvent Z (c * K ^ ((1 : ℝ) / 2))) := by
  have ha : 0 < c * K ^ ((1 : ℝ) / 2) :=
    mul_pos hc (Real.rpow_pos_of_pos hK _)
  have hb : 0 < C * K ^ ((2 : ℝ) / 3) :=
    mul_pos hC (Real.rpow_pos_of_pos hK _)
  have hraw := rpow_four_halfMoment_twoThird_ratio_le_measureReal_largeEvent
    hlarge hZnonneg hhalfInt hhalfLp ha hb hhalf htwoThird
  have hKhalf : 0 < K ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hK _
  have hden :
      (C * K ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 4) =
        C ^ ((3 : ℝ) / 4) * K ^ ((1 : ℝ) / 2) := by
    rw [Real.mul_rpow hC.le (Real.rpow_nonneg hK.le _),
      ← Real.rpow_mul hK.le]
    congr 2
    norm_num
  have hCpow : 0 < C ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos hC _
  have hratio :
      (c * K ^ ((1 : ℝ) / 2) / 2) /
          (C * K ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 4) =
        c / (2 * C ^ ((3 : ℝ) / 4)) := by
    rw [hden]
    field_simp [hKhalf.ne', hCpow.ne']
  rw [hratio] at hraw
  exact hraw




end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem520/HarperWeightedRecursion.lean.
section

open scoped ENNReal NNReal

namespace Erdos
namespace Problem520




























theorem finite_weighted_fractional_contraction_recursion
    (M W theta bad : ℕ → ℝ) {L : ℕ} {A rho B : ℝ}
    (hA : 0 ≤ A) (hrho0 : 0 ≤ rho) (hrhoHalf : rho ≤ 1 / 2)
    (hW : ∀ m, m ≤ L → 0 < W m)
    (hM : ∀ m, m ≤ L → 0 ≤ M m)
    (htheta0 : ∀ m, m < L → 0 ≤ theta m)
    (htheta1 : ∀ m, m < L → theta m ≤ 1)
    (hbad0 : ∀ m, m < L → 0 ≤ bad m)
    (hrec : ∀ m, m < L →
      M m ≤ A * W m + bad m * (M (m + 1)) ^ (theta m))
    (htransfer : ∀ m, m < L →
      bad m * (W (m + 1)) ^ (theta m) ≤ rho * W m)
    (hbase : M L ≤ B * W L) (hB : 0 ≤ B) :
    M 0 ≤ W 0 * (2 * (A + rho) + B) := by
  let R : ℕ → ℝ := fun m ↦ M m / W m
  have hR0 : ∀ m, m ≤ L → 0 ≤ R m := by
    intro m hm
    exact div_nonneg (hM m hm) (hW m hm).le
  have hRrec : ∀ m, m < L →
      R m ≤ A + rho * (1 + R (m + 1)) := by
    intro m hm
    have hmL : m ≤ L := Nat.le_of_lt hm
    have hmsL : m + 1 ≤ L := by omega
    have hWm := hW m hmL
    have hWms := hW (m + 1) hmsL
    have hRms0 := hR0 (m + 1) hmsL
    have hfactor : W (m + 1) * R (m + 1) = M (m + 1) := by
      dsimp only [R]
      field_simp
    have hpower :
        (M (m + 1)) ^ (theta m) =
          (W (m + 1)) ^ (theta m) * (R (m + 1)) ^ (theta m) := by
      rw [← hfactor, Real.mul_rpow hWms.le hRms0]
    have hlinear :
        (R (m + 1)) ^ (theta m) ≤ 1 + R (m + 1) :=
      rpow_le_one_add_self hRms0 (htheta0 m hm) (htheta1 m hm)
    have hbadWeight0 :
        0 ≤ bad m * (W (m + 1)) ^ (theta m) :=
      mul_nonneg (hbad0 m hm) (Real.rpow_nonneg hWms.le _)
    have hbadPower :
        bad m * (M (m + 1)) ^ (theta m) ≤
          (rho * W m) * (1 + R (m + 1)) := by
      rw [hpower, ← mul_assoc]
      calc
        bad m * (W (m + 1)) ^ (theta m) *
              (R (m + 1)) ^ (theta m) ≤
            (bad m * (W (m + 1)) ^ (theta m)) *
              (1 + R (m + 1)) :=
          mul_le_mul_of_nonneg_left hlinear hbadWeight0
        _ ≤ (rho * W m) * (1 + R (m + 1)) :=
          mul_le_mul_of_nonneg_right (htransfer m hm) (by linarith)
    apply (div_le_iff₀ hWm).2
    calc
      M m ≤ A * W m + bad m * (M (m + 1)) ^ (theta m) :=
        hrec m hm
      _ ≤ A * W m + (rho * W m) * (1 + R (m + 1)) :=
        (add_le_add_right) hbadPower _
      _ = (A + rho * (1 + R (m + 1))) * W m := by ring
  have hRbase : R L ≤ B := by
    exact (div_le_iff₀ (hW L le_rfl)).2 (by
      simpa [mul_comm] using hbase)
  have hRbound := finite_half_contraction_recursion R
    hA hrho0 hrhoHalf hRrec hRbase hB
  have hWzero := hW 0 (Nat.zero_le L)
  calc
    M 0 = W 0 * R 0 := by
      dsimp only [R]
      field_simp
    _ ≤ W 0 * (2 * (A + rho) + B) :=
      mul_le_mul_of_nonneg_left hRbound hWzero.le




noncomputable def harperDyadicMomentGap (m : ℕ) : ℝ :=
  1 - harperDyadicMomentExponent m

theorem harperDyadicMomentGap_eq (m : ℕ) :
    harperDyadicMomentGap m = 1 / (3 * (2 : ℝ) ^ m) := by
  unfold harperDyadicMomentGap harperDyadicMomentExponent
  ring

@[simp] theorem harperDyadicMomentGap_zero :
    harperDyadicMomentGap 0 = 1 / 3 := by
  norm_num [harperDyadicMomentGap_eq]

theorem harperDyadicMomentGap_pos (m : ℕ) :
    0 < harperDyadicMomentGap m := by
  rw [harperDyadicMomentGap_eq]
  positivity

theorem harperDyadicMomentGap_succ (m : ℕ) :
    harperDyadicMomentGap (m + 1) = harperDyadicMomentGap m / 2 := by
  rw [harperDyadicMomentGap_eq, harperDyadicMomentGap_eq, pow_succ]
  field_simp


noncomputable def harperDyadicBadHolderExponent (m : ℕ) : ℝ :=
  1 - harperDyadicMomentExponent m /
    harperDyadicMomentExponent (m + 1)

theorem harperDyadicBadHolderExponent_eq (m : ℕ) :
    harperDyadicBadHolderExponent m =
      harperDyadicMomentGap m /
        (1 + harperDyadicMomentExponent m) := by
  rw [harperDyadicBadHolderExponent,
    harperDyadicMomentExponent_succ]
  have hqpos := harperDyadicMomentExponent_pos m
  have hqone := harperDyadicMomentExponent_lt_one m
  unfold harperDyadicMomentGap
  field_simp
  ring

theorem harperDyadicBadHolderExponent_nonneg (m : ℕ) :
    0 ≤ harperDyadicBadHolderExponent m := by
  rw [harperDyadicBadHolderExponent_eq]
  exact div_nonneg (harperDyadicMomentGap_pos m).le (by
    linarith [harperDyadicMomentExponent_pos m])

theorem harperDyadicBadHolderExponent_le_one (m : ℕ) :
    harperDyadicBadHolderExponent m ≤ 1 := by
  rw [harperDyadicBadHolderExponent_eq]
  have hqpos := harperDyadicMomentExponent_pos m
  have hgap : harperDyadicMomentGap m =
      1 - harperDyadicMomentExponent m := rfl
  rw [div_le_one (by positivity)]
  rw [hgap]
  linarith



noncomputable def harperDyadicMomentWeight (N : ℝ) (m : ℕ) : ℝ :=
  (((harperDyadicMomentGap m) * N)⁻¹) ^
    (harperDyadicMomentExponent m)

theorem harperDyadicMomentWeight_pos {N : ℝ} (hN : 0 < N) (m : ℕ) :
    0 < harperDyadicMomentWeight N m := by
  unfold harperDyadicMomentWeight
  exact Real.rpow_pos_of_pos
    (inv_pos.mpr (mul_pos (harperDyadicMomentGap_pos m) hN)) _

@[simp] theorem harperDyadicMomentWeight_zero (N : ℝ) :
    harperDyadicMomentWeight N 0 =
      ((N / 3)⁻¹) ^ harperTwoThird := by
  simp only [harperDyadicMomentWeight, harperDyadicMomentGap_zero,
    harperDyadicMomentExponent_zero]
  congr 2
  ring



theorem harperDyadicMomentWeight_holder_exact
    {N : ℝ} (hN : 0 < N) (m : ℕ) :
    (harperDyadicMomentWeight N (m + 1)) ^
        (harperDyadicMomentExponent m /
          harperDyadicMomentExponent (m + 1)) =
      (2 : ℝ) ^ (harperDyadicMomentExponent m) *
        harperDyadicMomentWeight N m := by
  let q : ℝ := harperDyadicMomentExponent m
  let q' : ℝ := harperDyadicMomentExponent (m + 1)
  let s : ℝ := harperDyadicMomentGap m * N
  have hq' : 0 < q' := harperDyadicMomentExponent_pos (m + 1)
  have hs : 0 < s := mul_pos (harperDyadicMomentGap_pos m) hN
  have hscale : harperDyadicMomentGap (m + 1) * N = s / 2 := by
    dsimp only [s]
    rw [harperDyadicMomentGap_succ]
    ring
  have hqmul : q' * (q / q') = q := by
    field_simp
  change ((((harperDyadicMomentGap (m + 1) * N)⁻¹) ^ q') ^
      (q / q')) = (2 : ℝ) ^ q * ((s⁻¹) ^ q)
  rw [← Real.rpow_mul (inv_nonneg.mpr (mul_nonneg
    (harperDyadicMomentGap_pos (m + 1)).le hN.le))]
  rw [hqmul, hscale]
  have hinvScale : (s / 2)⁻¹ = 2 * s⁻¹ := by
    field_simp
  rw [hinvScale, Real.mul_rpow (by norm_num) (inv_nonneg.mpr hs.le)]





theorem harperDyadicBarrierHolder_cancel (C : ℝ) (m : ℕ) :
    (-2 * C / harperDyadicMomentGap m) *
        harperDyadicBadHolderExponent m =
      -2 * C / (1 + harperDyadicMomentExponent m) := by
  rw [harperDyadicBadHolderExponent_eq]
  have hgap := ne_of_gt (harperDyadicMomentGap_pos m)
  have hden : 1 + harperDyadicMomentExponent m ≠ 0 :=
    ne_of_gt (by linarith [harperDyadicMomentExponent_pos m])
  field_simp



theorem harperDyadicBadHolderCoefficient_le
    {C : ℝ} (hC : 0 ≤ C) (m : ℕ) :
    (Real.exp (-2 * C / harperDyadicMomentGap m)) ^
        (harperDyadicBadHolderExponent m) ≤
      Real.exp (-C) := by
  rw [← Real.exp_mul, harperDyadicBarrierHolder_cancel]
  rw [Real.exp_le_exp]
  have hqpos := harperDyadicMomentExponent_pos m
  have hqone := harperDyadicMomentExponent_lt_one m
  have hden : 0 < 1 + harperDyadicMomentExponent m := by linarith
  apply (div_le_iff₀ hden).2
  nlinarith



theorem harperDyadicBadWeight_transfer
    {N C : ℝ} (hN : 0 < N) (hC : 0 ≤ C) (m : ℕ) :
    (Real.exp (-2 * C / harperDyadicMomentGap m)) ^
          (harperDyadicBadHolderExponent m) *
        (harperDyadicMomentWeight N (m + 1)) ^
          (harperDyadicMomentExponent m /
            harperDyadicMomentExponent (m + 1)) ≤
      (2 * Real.exp (-C)) * harperDyadicMomentWeight N m := by
  rw [harperDyadicMomentWeight_holder_exact hN]
  have hbad := harperDyadicBadHolderCoefficient_le hC m
  have hpow : (2 : ℝ) ^ harperDyadicMomentExponent m ≤ 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (harperDyadicMomentExponent_lt_one m).le
  have hweight0 := (harperDyadicMomentWeight_pos hN m).le
  have hbad0 : 0 ≤
      (Real.exp (-2 * C / harperDyadicMomentGap m)) ^
        (harperDyadicBadHolderExponent m) :=
    Real.rpow_nonneg (Real.exp_pos _).le _
  have hexp0 := (Real.exp_pos (-C)).le
  calc
    (Real.exp (-2 * C / harperDyadicMomentGap m)) ^
          (harperDyadicBadHolderExponent m) *
        ((2 : ℝ) ^ harperDyadicMomentExponent m *
          harperDyadicMomentWeight N m) =
        ((Real.exp (-2 * C / harperDyadicMomentGap m)) ^
          (harperDyadicBadHolderExponent m) *
            (2 : ℝ) ^ harperDyadicMomentExponent m) *
          harperDyadicMomentWeight N m := by ring
    _ ≤ (Real.exp (-C) * 2) * harperDyadicMomentWeight N m := by
      apply mul_le_mul_of_nonneg_right _ hweight0
      exact mul_le_mul hbad hpow
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) hexp0
    _ = (2 * Real.exp (-C)) * harperDyadicMomentWeight N m := by ring







theorem harperDyadicMomentWeight_initial (N : ℝ) :
    harperDyadicMomentWeight N 0 = ((N / 3)⁻¹) ^ (2 / 3 : ℝ) := by
  rw [harperDyadicMomentWeight_zero]
  rfl



theorem harperDyadicMomentWeight_sqrt_initial
    {n : ℝ} (hn : 0 < n) :
    harperDyadicMomentWeight (Real.sqrt n) 0 =
      (3 : ℝ) ^ (2 / 3 : ℝ) * n ^ (-1 / 3 : ℝ) := by
  rw [harperDyadicMomentWeight_initial]
  have hsqrt := Real.sqrt_pos.2 hn
  have hinv : (Real.sqrt n / 3)⁻¹ = 3 * (Real.sqrt n)⁻¹ := by
    field_simp
  rw [hinv, Real.mul_rpow (by norm_num) (inv_nonneg.mpr hsqrt.le)]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn.le,
    ← Real.rpow_mul hn.le]
  congr 2
  ring





theorem one_le_two_mul_harperDyadicMomentWeight_of_paper_stop
    {N : ℝ} (hN : 0 < N) {L : ℕ}
    (hstop : harperDyadicMomentGap L * N ≤ 2) :
    1 ≤ 2 * harperDyadicMomentWeight N L := by
  let s : ℝ := harperDyadicMomentGap L * N
  have hs : 0 < s := mul_pos (harperDyadicMomentGap_pos L) hN
  have hhalfInv : (1 / 2 : ℝ) ≤ s⁻¹ := by
    rw [inv_eq_one_div]
    exact (le_div_iff₀ hs).2 (by dsimp only [s]; nlinarith)
  have hq0 := (harperDyadicMomentExponent_pos L).le
  have hbase :
      (1 / 2 : ℝ) ^ harperDyadicMomentExponent L ≤
        s⁻¹ ^ harperDyadicMomentExponent L :=
    Real.rpow_le_rpow (by norm_num) hhalfInv hq0
  have hhalf : (1 / 2 : ℝ) ≤
      (1 / 2 : ℝ) ^ harperDyadicMomentExponent L := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge
        (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1)
        (harperDyadicMomentExponent_lt_one L).le
  change 1 ≤ 2 * (s⁻¹ ^ harperDyadicMomentExponent L)
  nlinarith




theorem harperDyadic_paper_stop_iff {N : ℝ} (L : ℕ) :
    harperDyadicMomentGap L * N ≤ 2 ↔
      N / 6 ≤ (2 : ℝ) ^ L := by
  rw [harperDyadicMomentGap_eq]
  have hden : 0 < 3 * (2 : ℝ) ^ L := by positivity
  rw [one_div_mul_eq_div, div_le_iff₀ hden,
    div_le_iff₀ (by norm_num : (0 : ℝ) < 6)]
  constructor <;> intro h <;> nlinarith

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateGaussianCoupling.lean.
section

open MeasureTheory ProbabilityTheory Set Matrix WithLp
open scoped BigOperators RealInnerProductSpace

namespace Erdos.Problem1144









noncomputable def candidateGaussianCoordinates {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ → ι) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ where
  toFun x := toLp 2 (fun j => x (e j))
  map_add' x y := by ext j; simp
  map_smul' a x := by ext j; simp
  cont := Continuous.comp' (by fun_prop) (continuous_pi (by dsimp; fun_prop))

@[simp] theorem candidateGaussianCoordinates_apply
    {ι κ : Type*} [Fintype ι] [Fintype κ] (e : κ → ι)
    (x : EuclideanSpace ℝ ι) (j : κ) : candidateGaussianCoordinates e x j = x (e j) := rfl



theorem candidate_measurePreserving_gaussian_coordinates
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (e : κ → ι) :
    MeasurePreserving (candidateGaussianCoordinates e) (multivariateGaussian 0 A)
      (multivariateGaussian 0 (A.submatrix e e)) where
  measurable := by fun_prop
  map_eq := by
    apply IsGaussian.ext
    · simp only [id_eq, integral_id_multivariateGaussian]
      rw [ContinuousLinearMap.integral_id_map, integral_id_multivariateGaussian]
      · simp
      · exact IsGaussian.integrable_id
    rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun κ ℝ).toBasis fun i j => ?_
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_apply_eq_cov, covariance_map]
    · have he (i : κ) : (fun x => ⟪(EuclideanSpace.basisFun κ ℝ).toBasis i, x⟫) ∘
          candidateGaussianCoordinates e = fun x => x (e i) := by
        ext x
        change ⟪EuclideanSpace.basisFun κ ℝ i, candidateGaussianCoordinates e x⟫ = x (e i)
        exact EuclideanSpace.basisFun_inner (𝕜 := ℝ) (ι := κ)
          (candidateGaussianCoordinates e x) i
      simp_rw [he, covariance_eval_multivariateGaussian hA,
        covarianceBilin_multivariateGaussian (hA.submatrix e)]
      simp
    any_goals exact Measurable.aestronglyMeasurable (by fun_prop)
    · fun_prop
    · exact IsGaussian.memLp_two_id

theorem candidate_gaussian_eval_mean_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (i : ι) :
    (∫ x, x i ∂multivariateGaussian (0 : EuclideanSpace ℝ ι) A) = 0 := by
  change (∫ x, (EuclideanSpace.proj i) x ∂multivariateGaussian (0 : EuclideanSpace ℝ ι) A) = 0
  rw [ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id,
    integral_id_multivariateGaussian]
  simp

theorem candidate_gaussian_eval_memLp_two
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (i : ι) :
    MemLp (fun x => x i) 2 (multivariateGaussian (0 : EuclideanSpace ℝ ι) A) := by
  have h := (IsGaussian.memLp_two_id (μ := gaussianReal 0 (A i i).toNNReal)).comp_measurePreserving
    (measurePreserving_eval_multivariateGaussian (μ := 0) hA (i := i))
  simpa using h



theorem candidate_gaussian_coordinate_difference_secondMoment
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (i j : ι) :
    (∫ x, (x i - x j) ^ 2 ∂multivariateGaussian (0 : EuclideanSpace ℝ ι) A) =
      A i i - 2 * A i j + A j j := by
  have hi := candidate_gaussian_eval_memLp_two hA i
  have hj := candidate_gaussian_eval_memLp_two hA j
  have hm : (∫ x, (x i - x j) ∂multivariateGaussian (0 : EuclideanSpace ℝ ι) A) = 0 := by
    rw [integral_sub (hi.integrable (by norm_num)) (hj.integrable (by norm_num)),
      candidate_gaussian_eval_mean_zero, candidate_gaussian_eval_mean_zero, sub_self]
  have hv := variance_fun_sub hi hj
  have hmeas : AEMeasurable (fun x : EuclideanSpace ℝ ι => x i - x j)
      (multivariateGaussian 0 A) := by fun_prop
  rw [variance_eq_integral hmeas, hm] at hv
  simp only [sub_zero] at hv
  rw [variance_eval_multivariateGaussian hA, variance_eval_multivariateGaussian hA,
    covariance_eval_multivariateGaussian hA] at hv
  exact hv



theorem candidate_gaussian_gram_difference_secondMoment
    {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    (ν : Measure Ω) (f : ι → Ω → ℝ) (hf : ∀ i, MemLp (f i) 2 ν) (i j : ι) :
    (∫ x, (x i - x j) ^ 2 ∂multivariateGaussian (0 : EuclideanSpace ℝ ι)
      (candidateWeightedGram ν f (fun _ => 1))) = ∫ v, (f i v - f j v) ^ 2 ∂ν := by
  have hA : (candidateWeightedGram ν f (fun _ => 1)).PosSemidef :=
    candidateWeightedGram_posSemidef ν f (fun _ => 1)
      (fun i j => by simp only [one_mul]; exact (hf i).integrable_mul (hf j))
      (ae_of_all _ fun _ => Or.inl zero_le_one)
  rw [candidate_gaussian_coordinate_difference_secondMoment hA]
  simp only [candidateWeightedGram, one_mul]
  have hi : Integrable (fun v => f i v * f i v) ν := (hf i).integrable_mul (hf i)
  have hj : Integrable (fun v => f j v * f j v) ν := (hf j).integrable_mul (hf j)
  have hij : Integrable (fun v => 2 * (f i v * f j v)) ν :=
    ((hf i).integrable_mul (hf j)).const_mul 2
  have he : (fun v => (f i v - f j v) ^ 2) =
      (fun v => (f i v * f i v - 2 * (f i v * f j v)) + f j v * f j v) := by
    funext v
    ring
  have hsub : Integrable (fun v => f i v * f i v - 2 * (f i v * f j v)) ν := hi.sub hij
  rw [he, integral_add hsub hj, integral_sub hi hij, integral_const_mul]



theorem candidate_gaussian_gram_coupling_failure_le
    {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    (ν : Measure Ω) (f g : ι → Ω → ℝ)
    (hf : ∀ i, MemLp (f i) 2 ν) (hg : ∀ i, MemLp (g i) 2 ν)
    {ε : ℝ} (hε : 0 < ε) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ ι))
      (candidateWeightedGram ν (Sum.elim f g) (fun _ => 1))).real
        {x | ∃ i, ε ≤ |x (Sum.inl i) - x (Sum.inr i)|} ≤
      (∑ i, ∫ v, (f i v - g i v) ^ 2 ∂ν) / ε ^ 2 := by
  classical
  let F := Sum.elim f g
  have hF (i : ι ⊕ ι) : MemLp (F i) 2 ν := by
    cases i with
    | inl i => exact hf i
    | inr i => exact hg i
  let A := candidateWeightedGram ν F (fun _ => 1)
  have hA : A.PosSemidef := candidateWeightedGram_posSemidef ν F (fun _ => 1)
    (fun i j => by simp only [one_mul]; exact (hF i).integrable_mul (hF j))
    (ae_of_all _ fun _ => Or.inl zero_le_one)
  let Γ := multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ ι)) A
  change Γ.real {x | ∃ i, ε ≤ |x (Sum.inl i) - x (Sum.inr i)|} ≤ _
  rw [show {x : EuclideanSpace ℝ (ι ⊕ ι) | ∃ i, ε ≤ |x (Sum.inl i) - x (Sum.inr i)|} =
    ⋃ i, {x | ε ≤ |x (Sum.inl i) - x (Sum.inr i)|} by ext; simp]
  calc
    _ ≤ ∑ i, Γ.real {x | ε ≤ |x (Sum.inl i) - x (Sum.inr i)|} :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ i, (∫ v, (f i v - g i v) ^ 2 ∂ν) / ε ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have hi := (candidate_gaussian_eval_memLp_two hA (Sum.inl i)).sub
        (candidate_gaussian_eval_memLp_two hA (Sum.inr i))
      have hm := mul_meas_ge_le_integral_of_nonneg (μ := Γ)
        (f := fun x : EuclideanSpace ℝ (ι ⊕ ι) => (x (Sum.inl i) - x (Sum.inr i)) ^ 2)
        (ae_of_all _ fun x => sq_nonneg (x (Sum.inl i) - x (Sum.inr i))) hi.integrable_sq (ε ^ 2)
      have hevent : {x : EuclideanSpace ℝ (ι ⊕ ι) | ε ^ 2 ≤ (x (Sum.inl i) - x (Sum.inr i)) ^ 2} =
          {x | ε ≤ |x (Sum.inl i) - x (Sum.inr i)|} := by
        ext x
        simpa only [Set.mem_setOf_eq, sq_abs] using
          (sq_le_sq₀ hε.le (abs_nonneg (x (Sum.inl i) - x (Sum.inr i))))
      rw [hevent] at hm
      have he := candidate_gaussian_gram_difference_secondMoment ν F hF (Sum.inl i) (Sum.inr i)
      change (∫ x, (x (Sum.inl i) - x (Sum.inr i)) ^ 2 ∂Γ) = _ at he
      rw [he] at hm
      exact (le_div_iff₀ (sq_pos_of_pos hε)).mpr
        (by simpa only [mul_comm, F, Sum.elim_inl, Sum.elim_inr] using hm)
    _ = _ := (Finset.sum_div _ _ _).symm




theorem candidate_gaussian_gram_selected_crossing_le
    {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    (ν : Measure Ω) (f g : ι → Ω → ℝ)
    (hf : ∀ i, MemLp (f i) 2 ν) (hg : ∀ i, MemLp (g i) 2 ν)
    (J : Finset ι) (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (multivariateGaussian (0 : EuclideanSpace ℝ ι)
      (candidateWeightedGram ν g (fun _ => 1))).real {x | ∃ i ∈ J, K + ε < |x i|} ≤
    (multivariateGaussian (0 : EuclideanSpace ℝ ι)
      (candidateWeightedGram ν f (fun _ => 1))).real {x | ∃ i ∈ J, K < |x i|} +
      (∑ i, ∫ v, (f i v - g i v) ^ 2 ∂ν) / ε ^ 2 := by
  let F := Sum.elim f g
  have hF (i : ι ⊕ ι) : MemLp (F i) 2 ν := by
    cases i with
    | inl i => exact hf i
    | inr i => exact hg i
  let A := candidateWeightedGram ν F (fun _ => 1)
  have hA : A.PosSemidef := candidateWeightedGram_posSemidef ν F (fun _ => 1)
    (fun i j => by simp only [one_mul]; exact (hF i).integrable_mul (hF j))
    (ae_of_all _ fun _ => Or.inl zero_le_one)
  let Γ := multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ ι)) A
  have hmeas (c : ℝ) : MeasurableSet {x : EuclideanSpace ℝ ι | ∃ i ∈ J, c < |x i|} := by
    rw [show {x : EuclideanSpace ℝ ι | ∃ i ∈ J, c < |x i|} =
      ⋃ i ∈ J, {x | c < |x i|} by ext; simp]
    exact Finset.measurableSet_biUnion J fun i _ =>
      measurableSet_lt measurable_const (by fun_prop)
  have hprob (e : ι → ι ⊕ ι) (c : ℝ) :
      Γ.real {x | ∃ i ∈ J, c < |x (e i)|} =
        (multivariateGaussian (0 : EuclideanSpace ℝ ι) (A.submatrix e e)).real
          {x | ∃ i ∈ J, c < |x i|} := by
    have hmap := candidate_measurePreserving_gaussian_coordinates hA e
    change _ = ((multivariateGaussian (0 : EuclideanSpace ℝ ι)
      (A.submatrix e e)) {x | ∃ i ∈ J, c < |x i|}).toReal
    rw [← hmap.map_eq, Measure.map_apply hmap.measurable (hmeas c)]
    rfl
  have hcover : {x : EuclideanSpace ℝ (ι ⊕ ι) | ∃ i ∈ J, K + ε < |x (Sum.inr i)|} ⊆
      {x | ∃ i ∈ J, K < |x (Sum.inl i)|} ∪
        {x | ∃ i, ε ≤ |x (Sum.inl i) - x (Sum.inr i)|} := by
    rintro x ⟨i, hi, hx⟩
    by_cases he : ε ≤ |x (Sum.inl i) - x (Sum.inr i)|
    · exact Or.inr ⟨i, he⟩
    · left
      refine ⟨i, hi, ?_⟩
      have htri := abs_sub_le (x (Sum.inr i)) (x (Sum.inl i)) 0
      rw [sub_zero, sub_zero, abs_sub_comm (x (Sum.inr i))] at htri
      linarith
  have h := (measureReal_mono (μ := Γ) hcover).trans (measureReal_union_le _ _)
  rw [hprob Sum.inr (K + ε), hprob Sum.inl K] at h
  have herr := candidate_gaussian_gram_coupling_failure_le ν f g hf hg hε
  change Γ.real {x | ∃ i, ε ≤ |x (Sum.inl i) - x (Sum.inr i)|} ≤ _ at herr
  exact h.trans (add_le_add (le_refl _) herr)

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceVarianceTransfer.lean.
section

open MeasureTheory

namespace Erdos.Problem1144



theorem candidate_integral_square_le_two_add_two_distance
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, g x ^ 2 ∂μ) ≤
      2 * (∫ x, f x ^ 2 ∂μ) + 2 * ∫ x, (f x - g x) ^ 2 ∂μ := by
  have hi := integral_mono hg.integrable_sq
    ((hf.integrable_sq.const_mul 2).add ((hf.sub hg).integrable_sq.const_mul 2))
    (fun x => by
      change g x ^ 2 ≤ 2 * f x ^ 2 + 2 * (f x - g x) ^ 2
      nlinarith [sq_nonneg (2 * f x - g x)])
  simp only [Pi.add_apply] at hi
  rw [integral_add (hf.integrable_sq.const_mul 2)
    ((hf.sub hg).integrable_sq.const_mul 2), integral_const_mul, integral_const_mul] at hi
  exact hi


theorem candidate_gram_diagonal_le_two_add_two_distance
    {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f g : ι → Ω → ℝ) (i : ι) (hf : MemLp (f i) 2 μ) (hg : MemLp (g i) 2 μ) :
    candidateWeightedGram μ g (fun _ => 1) i i ≤
      2 * candidateWeightedGram μ f (fun _ => 1) i i +
        2 * ∫ x, (f i x - g i x) ^ 2 ∂μ := by
  simpa only [candidateWeightedGram, one_mul, ← pow_two] using
    candidate_integral_square_le_two_add_two_distance μ hf hg



theorem candidate_gram_diagonal_ge_quarter_of_squared_distance
    {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f g : ι → Ω → ℝ) (i : ι) (hf : MemLp (f i) 2 μ) (hg : MemLp (g i) 2 μ)
    {v E : ℝ} (hv : v ≤ candidateWeightedGram μ g (fun _ => 1) i i)
    (hd : (∫ x, (f i x - g i x) ^ 2 ∂μ) ≤ E) (hE : E ≤ v / 4) :
    v / 4 ≤ candidateWeightedGram μ f (fun _ => 1) i i := by
  have h := candidate_gram_diagonal_le_two_add_two_distance μ f g i hf hg
  linarith

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateSchedule.lean.
section

open MeasureTheory Filter Set
open scoped BigOperators Topology

namespace Erdos.Problem1144


noncomputable def candidateScheduleW (κ T : ℝ) : ℝ := κ * Real.log (Real.log T)
noncomputable def candidateScheduleD (κ T : ℝ) : ℝ := T / candidateScheduleW κ T ^ 2
noncomputable def candidateScheduleM (κ T : ℝ) : ℕ := ⌊candidateScheduleD κ T / (2 * Real.pi)⌋₊
noncomputable def candidateScheduleL (κ T : ℝ) : ℝ := candidateScheduleM κ T * (2 * Real.pi)
noncomputable def candidateScheduleN (α β κ T : ℝ) : ℕ :=
  ⌊(β - α) * T / candidateScheduleL κ T⌋₊
noncomputable def candidateScheduleX (T : ℝ) : ℕ := ⌊Real.exp T⌋₊
noncomputable def candidateSchedulePoint (α κ T : ℝ) (k i : ℕ) (s : ℝ) : ℝ :=
  α * T + k * candidateScheduleL κ T + i * (2 * Real.pi) + s

theorem candidateScheduleW_tendsto {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (candidateScheduleW κ) atTop atTop :=
  (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).const_mul_atTop hκ

theorem candidateScheduleW_sq_div_tendsto {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun T => candidateScheduleW κ T ^ 2 / T) atTop (𝓝 0) := by
  have hl : Tendsto (fun T : ℝ => κ ^ 2 * (Real.log T ^ 2 / T)) atTop (𝓝 0) := by
    simpa using (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.const_mul (κ ^ 2)
  apply squeeze_zero' _ _ hl
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    positivity
  · filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1,
      eventually_gt_atTop (0 : ℝ)] with T hlog hT
    have hll : 0 ≤ Real.log (Real.log T) := Real.log_nonneg hlog
    have hle : Real.log (Real.log T) ≤ Real.log T := Real.log_le_self (by linarith)
    dsimp [candidateScheduleW]
    rw [mul_pow, ← mul_div_assoc]
    gcongr

theorem candidateScheduleD_tendsto {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (candidateScheduleD κ) atTop atTop := by
  have hz : Tendsto (fun T => candidateScheduleW κ T ^ 2 / T) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨candidateScheduleW_sq_div_tendsto hκ, ?_⟩
    filter_upwards [(candidateScheduleW_tendsto hκ).eventually_gt_atTop 0,
      eventually_gt_atTop (0 : ℝ)] with T hw hT
    exact div_pos (sq_pos_of_pos hw) hT
  have hinv := tendsto_inv_nhdsGT_zero.comp hz
  simp only [Function.comp_def, inv_div] at hinv
  exact hinv

theorem candidateScheduleM_tendsto {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (candidateScheduleM κ) atTop atTop :=
  tendsto_nat_floor_atTop.comp
    ((candidateScheduleD_tendsto hκ).atTop_div_const (by positivity))

theorem candidateScheduleL_tendsto {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (candidateScheduleL κ) atTop atTop :=
  (tendsto_natCast_atTop_atTop.comp (candidateScheduleM_tendsto hκ)).atTop_mul_const
    (by positivity)

theorem candidateScheduleL_div_tendsto {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun T => candidateScheduleL κ T / T) atTop (𝓝 0) := by
  have hw : Tendsto (fun T => (candidateScheduleW κ T ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (by simpa [pow_two] using
      (candidateScheduleW_tendsto hκ).atTop_mul_atTop₀ (candidateScheduleW_tendsto hκ))
  apply squeeze_zero' _ _ hw
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    dsimp [candidateScheduleL]
    positivity
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hD : 0 ≤ candidateScheduleD κ T := by unfold candidateScheduleD; positivity
    have hf := Nat.floor_le (div_nonneg hD (by positivity : 0 ≤ 2 * Real.pi))
    have hp : 0 < 2 * Real.pi := by positivity
    have hm : candidateScheduleL κ T ≤ candidateScheduleD κ T := by
      apply (le_div_iff₀ hp).mp
      exact hf
    calc
      candidateScheduleL κ T / T ≤ candidateScheduleD κ T / T :=
        div_le_div_of_nonneg_right hm hT.le
      _ = (candidateScheduleW κ T ^ 2)⁻¹ := by
        unfold candidateScheduleD
        field_simp

theorem candidateSchedule_blockQuotient_tendsto
    {α β κ : ℝ} (hαβ : α < β) (hκ : 0 < κ) :
    Tendsto (fun T => (β - α) * T / candidateScheduleL κ T) atTop atTop := by
  have hz : Tendsto (fun T => candidateScheduleL κ T / T) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨candidateScheduleL_div_tendsto hκ, ?_⟩
    filter_upwards [(candidateScheduleL_tendsto hκ).eventually_gt_atTop 0,
      eventually_gt_atTop (0 : ℝ)] with T hL hT
    exact div_pos hL hT
  have hi := (tendsto_inv_nhdsGT_zero.comp hz).const_mul_atTop (sub_pos.mpr hαβ)
  simpa only [Function.comp_def, inv_div, mul_div_assoc] using hi

theorem candidateScheduleN_tendsto {α β κ : ℝ} (hαβ : α < β) (hκ : 0 < κ) :
    Tendsto (candidateScheduleN α β κ) atTop atTop :=
  tendsto_nat_floor_atTop.comp (candidateSchedule_blockQuotient_tendsto hαβ hκ)


theorem candidateSchedule_covered_div_tendsto
    {α β κ : ℝ} (hαβ : α < β) (hκ : 0 < κ) :
    Tendsto (fun T => candidateScheduleN α β κ T * candidateScheduleL κ T / T)
      atTop (𝓝 (β - α)) := by
  have hf := (tendsto_nat_floor_div_atTop.comp
    (candidateSchedule_blockQuotient_tendsto hαβ hκ)).mul_const (β - α)
  simp only [one_mul] at hf
  apply hf.congr'
  filter_upwards [(candidateScheduleL_tendsto hκ).eventually_gt_atTop 0,
    eventually_gt_atTop (0 : ℝ)] with T hL hT
  dsimp [candidateScheduleN]
  field_simp [sub_ne_zero.mpr (ne_of_gt hαβ)]


theorem candidateSchedule_cover {α β κ T : ℝ}
    (hαβ : α ≤ β) (hT : 0 ≤ T) :
    α * T + candidateScheduleN α β κ T * candidateScheduleL κ T ≤ β * T := by
  have hL : 0 ≤ candidateScheduleL κ T := by unfold candidateScheduleL; positivity
  have hf := Nat.floor_le (div_nonneg (mul_nonneg (sub_nonneg.mpr hαβ) hT) hL)
  by_cases hL0 : candidateScheduleL κ T = 0
  · simp only [hL0, mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_right hαβ hT
  · have hh := (le_div_iff₀ (lt_of_le_of_ne hL (Ne.symm hL0))).mp hf
    dsimp [candidateScheduleN]
    linarith



theorem candidateSchedule_covered_ratio_tendsto
    {α β κ : ℝ} (hαβ : α < β) (hκ : 0 < κ) :
    Tendsto (fun T => candidateScheduleN α β κ T * candidateScheduleL κ T /
      ((β - α) * T)) atTop (𝓝 1) := by
  have h := (candidateSchedule_covered_div_tendsto hαβ hκ).div_const (β - α)
  simpa only [div_div, mul_comm _ (β - α),
    div_self (sub_pos.mpr hαβ).ne'] using h



theorem candidateSchedule_eventually_cutoff_square {β : ℝ} (hβ : β < 2) :
    ∀ᶠ T : ℝ in atTop, ∀ t ≤ β * T, ⌊Real.exp t⌋₊ < candidateScheduleX T ^ 2 := by
  have hf := tendsto_nat_floor_div_atTop.comp Real.tendsto_exp_atTop
  have he := Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (sub_pos.mpr hβ))
  filter_upwards [hf.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    he.eventually_gt_atTop 4] with T hfloor hgap
  intro t ht
  have hexp := Real.exp_pos T
  have hhalf : Real.exp T / 2 < (candidateScheduleX T : ℝ) := by
    dsimp [Function.comp_def] at hfloor
    have hh := (lt_div_iff₀ hexp).mp hfloor
    change Real.exp T / 2 < (⌊Real.exp T⌋₊ : ℝ)
    linarith
  have hprod : Real.exp ((2 - β) * T) * Real.exp (β * T) = Real.exp T ^ 2 := by
    rw [← Real.exp_add, pow_two, ← Real.exp_add]
    congr 1
    ring
  have hsmall : 4 * Real.exp (β * T) < Real.exp T ^ 2 := by
    rw [← hprod]
    exact mul_lt_mul_of_pos_right hgap (Real.exp_pos _)
  have hbig : Real.exp T ^ 2 < 4 * (candidateScheduleX T : ℝ) ^ 2 := by
    nlinarith [show (0 : ℝ) ≤ candidateScheduleX T from Nat.cast_nonneg _]
  have htbound : (⌊Real.exp t⌋₊ : ℝ) ≤ Real.exp (β * T) :=
    (Nat.floor_le (Real.exp_pos t).le).trans (Real.exp_le_exp.mpr ht)
  have hfinal : (⌊Real.exp t⌋₊ : ℝ) < (candidateScheduleX T : ℝ) ^ 2 := by
    nlinarith
  exact_mod_cast hfinal

theorem candidateSchedule_eventually_prefix (s : Finset ℕ) :
    ∀ᶠ T : ℝ in atTop, ∀ p ∈ s, p ≤ candidateScheduleX T := by
  have hf := tendsto_nat_floor_atTop.comp Real.tendsto_exp_atTop
  filter_upwards [hf.eventually_ge_atTop (s.sup id)] with T hT
  intro p hp
  exact (Finset.le_sup (f := id) hp).trans hT



theorem candidateSchedule_exists_threshold_tailBudget
    {α β κ : ℝ} (hαβ : α < β) (hκ : 0 < κ) (q M : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ T : ℝ in atTop,
      2 * ((1 - q) * (β - α) * T + Real.exp β * M * T / b) /
        (candidateScheduleN α β κ T * candidateScheduleL κ T) ≤
      2 * (1 - q) + ε := by
  let c : ℝ := β - α
  have hc : c ≠ 0 := (sub_pos.mpr hαβ).ne'
  have hbLimit : Tendsto (fun b : ℝ =>
      2 * ((1 - q) * c + Real.exp β * M / b) / c) atTop (𝓝 (2 * (1 - q))) := by
    have hz := (tendsto_id.const_div_atTop (Real.exp β * M)).const_add ((1 - q) * c)
    have hh := (hz.const_mul 2).div_const c
    simpa [hc, ← mul_assoc] using hh
  obtain ⟨b, hb, hblt⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hbLimit.eventually (gt_mem_nhds (show 2 * (1 - q) < 2 * (1 - q) + ε by linarith)))).exists
  refine ⟨b, hb, ?_⟩
  have htLimit : Tendsto (fun T =>
      2 * ((1 - q) * c + Real.exp β * M / b) /
        (candidateScheduleN α β κ T * candidateScheduleL κ T / T))
      atTop (𝓝 (2 * ((1 - q) * c + Real.exp β * M / b) / c)) :=
    tendsto_const_nhds.div (candidateSchedule_covered_div_tendsto hαβ hκ) hc
  filter_upwards [htLimit.eventually (gt_mem_nhds hblt),
    eventually_gt_atTop (0 : ℝ)] with T hbound hT
  have heq : 2 * ((1 - q) * (β - α) * T + Real.exp β * M * T / b) /
      (candidateScheduleN α β κ T * candidateScheduleL κ T) =
      2 * ((1 - q) * c + Real.exp β * M / b) /
        (candidateScheduleN α β κ T * candidateScheduleL κ T / T) := by
    dsimp [c]
    field_simp
  rw [heq]
  exact hbound.le

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateGaussianConditional.lean.
section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace Erdos.Problem1144

private theorem candidate_measurable_selected_linear_crossing {n m : ℕ}
    (a : Omega → Fin n → Fin m → ℝ) (J : Omega → Finset (Fin m))
    (ha : ∀ p i, Measurable fun omega => a omega p i)
    (hJ : ∀ i, MeasurableSet {omega | i ∈ J omega}) (K : ℝ) :
    MeasurableSet {z : Omega × (Fin n → ℝ) |
      ∃ i ∈ J z.1, K ≤ |∑ p, a z.1 p i * z.2 p|} ∧
    MeasurableSet {z : Omega × (Fin n → ℝ) |
      ∃ i ∈ J z.1, K < |∑ p, a z.1 p i * z.2 p|} := by
  have hf (i : Fin m) : Measurable fun z : Omega × (Fin n → ℝ) =>
      |∑ p, a z.1 p i * z.2 p| := by
    apply Measurable.abs
    apply Finset.measurable_sum
    intro p _
    exact ((ha p i).comp measurable_fst).mul ((measurable_pi_apply p).comp measurable_snd)
  constructor <;> simp only [Set.setOf_exists] <;> apply MeasurableSet.iUnion <;> intro i
  · exact ((hJ i).preimage measurable_fst).inter (measurableSet_le measurable_const (hf i))
  · exact ((hJ i).preimage measurable_fst).inter (measurableSet_lt measurable_const (hf i))




theorem candidate_conditional_selected_fresh_max_comparison
    {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n m : ℕ) (s : Finset ℕ) (eta : s → Bool)
      (u : Fin m → ℝ) (q : Fin n → ℕ) (T β b ρ : ℝ),
      Function.Injective q → Real.log 2 ≤ T →
      (∀ p ∈ s, p ≤ ⌊Real.exp T⌋₊) → (∀ p, ⌊Real.exp T⌋₊ < q p) →
      (∀ i, ⌊Real.exp (u i)⌋₊ < ⌊Real.exp T⌋₊ ^ 2) →
      (∀ i, u i ≤ β * T) →
      let J := candidateRetainedIndices
        (fun omega i => harperCandidateLogOld omega ⌊Real.exp T⌋₊ (u i)) b ρ
      let a : Omega → Fin n → Fin m → ℝ := fun omega p i =>
        S omega (⌊Real.exp (u i)⌋₊ / q p) / Real.exp (u i / 2)
      (∫ omega, (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).real
        {v | ∃ i ∈ J omega, K + δ ≤ |∑ p, a omega p i * v p|}
          ∂candidateCylinderLaw s eta) ≤
        (candidateCylinderLaw s eta).real
          {omega | ∃ i ∈ J omega, K < |∑ p, a omega p i * eps omega (q p)|} +
        C * (m : ℝ) ^ 3 * Real.exp ((3 * β / 2 - 2) * T) := by
  classical
  obtain ⟨C, hC, hcomp⟩ := candidate_selected_fresh_max_rademacher_comparison hK hδ
  refine ⟨C, hC, ?_⟩
  intro n m s eta u q T β b ρ hq hT hs hqT hcut hu
  dsimp only
  let P := candidateCylinderLaw s eta
  let G := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
  let R := Measure.pi (fun _ : Fin n => candidateRademacherLaw)
  let J := candidateRetainedIndices
    (fun omega i => harperCandidateLogOld omega ⌊Real.exp T⌋₊ (u i)) b ρ
  let a : Omega → Fin n → Fin m → ℝ := fun omega p i =>
    S omega (⌊Real.exp (u i)⌋₊ / q p) / Real.exp (u i / 2)
  have ha (p : Fin n) (i : Fin m) : Measurable fun omega => a omega p i :=
    (measurable_S _).div_const _
  have hJ (i : Fin m) : MeasurableSet {omega | i ∈ J omega} :=
    measurableSet_mem_candidateRetainedIndices _
      (fun i => measurable_harperCandidateLogOld _ (u i)) b ρ i
  have hGint : Integrable (fun omega => G.real
      {v | ∃ i ∈ J omega, K + δ ≤ |∑ p, a omega p i * v p|}) P := by
    exact Measure.integrable_measure_prodMk_left
      (candidate_measurable_selected_linear_crossing a J ha hJ (K + δ)).1 (by finiteness)
  have hRint : Integrable (fun omega => R.real
      {v | ∃ i ∈ J omega, K < |∑ p, a omega p i * v p|}) P := by
    exact Measure.integrable_measure_prodMk_left
      (candidate_measurable_selected_linear_crossing a J ha hJ K).2 (by finiteness)
  have hE : MeasurableSet {omega | ∃ i ∈ J omega,
      K < |∑ p, a omega p i * eps omega (q p)|} := by
    simp only [Set.setOf_exists]
    apply MeasurableSet.iUnion
    intro i
    have hsum : Measurable (fun omega => ∑ p, a omega p i * eps omega (q p)) :=
      Finset.measurable_fun_sum Finset.univ fun p _ =>
        (ha p i).mul (measurable_eps (q p))
    exact (hJ i).inter (measurableSet_lt measurable_const hsum.abs)
  have hR : (∫ omega, R.real
      {v | ∃ i ∈ J omega, K < |∑ p, a omega p i * v p|} ∂P) =
      P.real {omega | ∃ i ∈ J omega, K < |∑ p, a omega p i * eps omega (q p)|} := by
    apply candidate_selected_fresh_sign_fiber_average q hq a J _ _ P _ K hE
    · intro omega v
      funext p i
      exact candidate_log_fresh_coefficient_freshFlipSet q u _ hqT hcut omega v p i
    · intro omega v
      exact candidate_log_retained_freshFlipSet q u _ hqT b ρ omega v
    · intro v
      apply candidateCylinderLaw_freshFlipSet
      intro p hp
      exact (not_lt_of_ge (hs _ hp)) (hqT p)
  have hi := integral_mono hGint (hRint.add
    (integrable_const (C * (m : ℝ) ^ 3 * Real.exp ((3 * β / 2 - 2) * T))))
    (fun omega => hcomp n m omega u q hq (J omega) T β hT hqT hu)
  simp only [Pi.add_apply] at hi
  rw [integral_add hRint (integrable_const _), hR] at hi
  simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using hi



theorem candidate_fresh_linear_sum_eq_logFresh {n m : ℕ}
    (q : Fin n → ℕ) (hq : Function.Injective q) (u : Fin m → ℝ) (X : ℕ)
    (himage : Finset.univ.image q =
      candidateGridFreshPrimes X (fun i => ⌊Real.exp (u i)⌋₊))
    (omega : Omega) (i : Fin m) (hui : 0 ≤ u i) :
    (∑ p, (S omega (⌊Real.exp (u i)⌋₊ / q p) / Real.exp (u i / 2)) *
      eps omega (q p)) = harperCandidateLogFresh omega X (u i) := by
  classical
  let P := candidateGridFreshPrimes X (fun i => ⌊Real.exp (u i)⌋₊)
  have hsum : (∑ p ∈ P, eps omega p * S omega (⌊Real.exp (u i)⌋₊ / p)) =
      largePrimeContribution omega X ⌊Real.exp (u i)⌋₊ := by
    symm
    apply Finset.sum_subset (largePrimeInterval_subset_candidateGridFreshPrimes X _ i)
    intro p hp hpi
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hp
    have hprime := (mem_largePrimeInterval.mp hj).1
    have hXp := (mem_largePrimeInterval.mp hj).2.1
    have hNp : ⌊Real.exp (u i)⌋₊ < p := by
      by_contra h
      exact hpi (mem_largePrimeInterval.mpr ⟨hprime, hXp, Nat.le_of_not_gt h⟩)
    simp [Nat.div_eq_of_lt hNp, S]
  have hN : 0 < ⌊Real.exp (u i)⌋₊ := by
    apply Nat.floor_pos.mpr
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hui
  have hsqrt : Real.sqrt (⌊Real.exp (u i)⌋₊ : ℝ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN))
  calc
    _ = (∑ p ∈ P, eps omega p * S omega (⌊Real.exp (u i)⌋₊ / p)) /
        Real.exp (u i / 2) := by
      dsimp only [P]
      rw [Finset.sum_div, ← himage, Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro p _
        ring
      · exact fun _ _ _ _ h => hq h
    _ = largePrimeContribution omega X ⌊Real.exp (u i)⌋₊ / Real.exp (u i / 2) := by
      rw [hsum]
    _ = _ := by
      unfold harperCandidateLogFresh largePrimeProcess harperCandidateLogNormalization
      field_simp



theorem candidate_conditional_logFresh_max_comparison
    {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n m : ℕ) (s : Finset ℕ) (eta : s → Bool)
      (u : Fin m → ℝ) (q : Fin n → ℕ) (T β b ρ : ℝ),
      Function.Injective q → Real.log 2 ≤ T →
      (∀ p ∈ s, p ≤ ⌊Real.exp T⌋₊) →
      Finset.univ.image q = candidateGridFreshPrimes ⌊Real.exp T⌋₊
        (fun i => ⌊Real.exp (u i)⌋₊) →
      (∀ i, 0 ≤ u i ∧ ⌊Real.exp (u i)⌋₊ < ⌊Real.exp T⌋₊ ^ 2) →
      (∀ i, u i ≤ β * T) →
      let J := candidateRetainedIndices
        (fun omega i => harperCandidateLogOld omega ⌊Real.exp T⌋₊ (u i)) b ρ
      (∫ omega, (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).real
        {v | ∃ i ∈ J omega, K + δ ≤ |∑ p,
          (S omega (⌊Real.exp (u i)⌋₊ / q p) / Real.exp (u i / 2)) * v p|}
          ∂candidateCylinderLaw s eta) ≤
        (candidateCylinderLaw s eta).real {omega | ∃ i ∈ J omega,
          K < |harperCandidateLogFresh omega ⌊Real.exp T⌋₊ (u i)|} +
        C * (m : ℝ) ^ 3 * Real.exp ((3 * β / 2 - 2) * T) := by
  obtain ⟨C, hC, hcomp⟩ := candidate_conditional_selected_fresh_max_comparison hK hδ
  refine ⟨C, hC, ?_⟩
  intro n m s eta u q T β b ρ hq hT hs himage hcut hu
  have hqT (p : Fin n) : ⌊Real.exp T⌋₊ < q p := by
    apply candidateGridFreshPrimes_above _ (fun i => ⌊Real.exp (u i)⌋₊)
    rw [← himage]
    exact Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩
  have h := hcomp n m s eta u q T β b ρ hq hT hs hqT (fun i => (hcut i).2) hu
  have hsum (omega : Omega) (i : Fin m) :=
    candidate_fresh_linear_sum_eq_logFresh q hq u _ himage omega i (hcut i).1
  dsimp only at h ⊢
  simpa only [hsum] using h

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateTranslationPrimeCoefficients.lean.
section

open MeasureTheory Set
open scoped BigOperators

namespace Erdos.Problem1144









theorem candidate_inv_sqrt_sub_sq_le {T x y : ℝ}
    (hT : 0 < T) (hTx : T ≤ x) (hxy : x ≤ y) :
    (1 / Real.sqrt x - 1 / Real.sqrt y) ^ 2 ≤ (y - x) ^ 2 / T ^ 3 := by
  have hx : 0 < x := hT.trans_le hTx
  have hy : 0 < y := hx.trans_le hxy
  have hsT := Real.sqrt_pos.mpr hT
  have hsx := Real.sqrt_pos.mpr hx
  have hsy := Real.sqrt_pos.mpr hy
  have hT2 := Real.sq_sqrt hT.le
  have hx2 := Real.sq_sqrt hx.le
  have hy2 := Real.sq_sqrt hy.le
  have hTsx := Real.sqrt_le_sqrt hTx
  have hTsy := Real.sqrt_le_sqrt (hTx.trans hxy)
  have hprod : T ≤ Real.sqrt x * Real.sqrt y := by
    have hm := mul_le_mul hTsx hTsy hsT.le hsx.le
    nlinarith
  have hden : T * Real.sqrt T ≤
      Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y) := by
    exact mul_le_mul hprod (by linarith) hsT.le (mul_nonneg hsx.le hsy.le)
  have heq : 1 / Real.sqrt x - 1 / Real.sqrt y =
      (y - x) / (Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y)) := by
    have hnum : y - x = (Real.sqrt y - Real.sqrt x) * (Real.sqrt x + Real.sqrt y) := by
      nlinarith
    rw [hnum]
    field_simp
  have hbound : 1 / Real.sqrt x - 1 / Real.sqrt y ≤ (y - x) / (T * Real.sqrt T) := by
    rw [heq]
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) (mul_pos hT hsT) hden
  have hnonneg : 0 ≤ 1 / Real.sqrt x - 1 / Real.sqrt y := by
    rw [heq]
    exact div_nonneg (sub_nonneg.mpr hxy) (by positivity)
  have hsq := pow_le_pow_left₀ hnonneg hbound 2
  apply hsq.trans_eq
  rw [div_pow, mul_pow, Real.sq_sqrt hT.le]
  congr 1

theorem candidate_integrable_logCoefficient_difference_sq (x y u v : ℝ) :
    Integrable (fun ω ↦ (harperCandidateLogProcess ω u / Real.sqrt x -
      harperCandidateLogProcess ω v / Real.sqrt y) ^ 2) mu := by
  have hu := (memLp_two_iff_integrable_sq
    (candidate_integrable_logProcess u).aestronglyMeasurable).mpr
    (candidate_integrable_logProcess_sq u)
  have hv := (memLp_two_iff_integrable_sq
    (candidate_integrable_logProcess v).aestronglyMeasurable).mpr
    (candidate_integrable_logProcess_sq v)
  simp only [div_eq_mul_inv]
  exact ((hu.mul_const (Real.sqrt x)⁻¹).sub (hv.mul_const (Real.sqrt y)⁻¹)).integrable_sq



theorem candidate_integral_logCoefficient_difference_sq_le
    {T x y : ℝ} (hT : 0 < T) (hTx : T ≤ x) (hxy : x ≤ y) (u v : ℝ) :
    (∫ ω, (harperCandidateLogProcess ω u / Real.sqrt x -
      harperCandidateLogProcess ω v / Real.sqrt y) ^ 2 ∂mu) ≤
      (2 / T) * (∫ ω, (harperCandidateLogProcess ω u -
        harperCandidateLogProcess ω v) ^ 2 ∂mu) +
          (2 * (y - x) ^ 2 / T ^ 3) * candidateLogSecondMoment v := by
  have hx : 0 < x := hT.trans_le hTx
  have hy : 0 < y := hx.trans_le hxy
  have hb := candidate_inv_sqrt_sub_sq_le hT hTx hxy
  have hi : 1 / x ≤ 1 / T := one_div_le_one_div_of_le hT hTx
  have hp (ω : Omega) :
      (harperCandidateLogProcess ω u / Real.sqrt x -
        harperCandidateLogProcess ω v / Real.sqrt y) ^ 2 ≤
      (2 / T) * (harperCandidateLogProcess ω u - harperCandidateLogProcess ω v) ^ 2 +
        (2 * (y - x) ^ 2 / T ^ 3) * harperCandidateLogProcess ω v ^ 2 := by
    let A := harperCandidateLogProcess ω u - harperCandidateLogProcess ω v
    let B := harperCandidateLogProcess ω v
    have hid : harperCandidateLogProcess ω u / Real.sqrt x -
        harperCandidateLogProcess ω v / Real.sqrt y =
          A / Real.sqrt x + B * (1 / Real.sqrt x - 1 / Real.sqrt y) := by
      dsimp only [A, B]
      ring
    rw [hid]
    have hAB := sq_nonneg (A / Real.sqrt x - B * (1 / Real.sqrt x - 1 / Real.sqrt y))
    have hA := mul_le_mul_of_nonneg_right hi (sq_nonneg A)
    have hB := mul_le_mul_of_nonneg_right hb (sq_nonneg B)
    have hAsq : (A / Real.sqrt x) ^ 2 = (1 / x) * A ^ 2 := by
      rw [div_pow, Real.sq_sqrt hx.le]
      ring
    have hpre : (A / Real.sqrt x + B * (1 / Real.sqrt x - 1 / Real.sqrt y)) ^ 2 ≤
        2 * (A / Real.sqrt x) ^ 2 + 2 * (1 / Real.sqrt x - 1 / Real.sqrt y) ^ 2 * B ^ 2 := by
      nlinarith
    rw [hAsq] at hpre
    change _ ≤ (2 / T) * A ^ 2 + (2 * (y - x) ^ 2 / T ^ 3) * B ^ 2
    simp only [div_eq_mul_inv] at hA hB hpre ⊢
    nlinarith
  have hD : Integrable (fun ω ↦
      (harperCandidateLogProcess ω u - harperCandidateLogProcess ω v) ^ 2) mu := by
    simpa only [show v + (u - v) = u by ring] using
      candidate_integrable_logProcess_translation_sq (u - v) v
  have hV := candidate_integrable_logProcess_sq v
  have hcoeff := candidate_integrable_logCoefficient_difference_sq x y u v
  have hint := integral_mono hcoeff
    ((hD.const_mul (2 / T)).add (hV.const_mul (2 * (y - x) ^ 2 / T ^ 3))) hp
  change _ ≤ ∫ ω, (2 / T) * (harperCandidateLogProcess ω u - harperCandidateLogProcess ω v) ^ 2 +
    (2 * (y - x) ^ 2 / T ^ 3) * harperCandidateLogProcess ω v ^ 2 ∂mu at hint
  rw [integral_add (hD.const_mul (2 / T)) (hV.const_mul (2 * (y - x) ^ 2 / T ^ 3)),
    integral_const_mul, integral_const_mul] at hint
  exact hint



theorem candidate_logCoefficient_difference_sq_le_window
    {T x y d a u v b L : ℝ} (hT : 0 < T) (hTx : T ≤ x) (hxy : x ≤ y)
    (hd : y - x ≤ d) (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b)
    (hbL : b ≤ L) (hL : 0 ≤ L) :
    (∫ ω, (harperCandidateLogProcess ω v / Real.sqrt x -
      harperCandidateLogProcess ω u / Real.sqrt y) ^ 2 ∂mu) ≤
      (4 / T) * candidateLogWindowSecondMoment a b +
        ((b - a) ^ 2 / T + 2 * d ^ 2 / T ^ 3) * (1 + L) := by
  have hcoeff := candidate_integral_logCoefficient_difference_sq_le hT hTx hxy v u
  have hdiff := candidate_logProcess_difference_sq_le_window hau huv hvb
  have hV := candidateLogSecondMoment_le_of_le hL (huv.trans (hvb.trans hbL))
  have hlen2 : (y - x) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (sub_nonneg.mpr hxy) hd 2
  have hpos : 0 ≤ (b - a) ^ 2 / T + 2 * d ^ 2 / T ^ 3 := by positivity
  have hdm := mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ 2 / T)
  have hVm := mul_le_mul_of_nonneg_left hV hpos
  have hV0 := candidateLogSecondMoment_nonneg u
  have hlenm := mul_le_mul_of_nonneg_right hlen2
    (by positivity : 0 ≤ 2 / T ^ 3 * candidateLogSecondMoment u)
  simp only [div_eq_mul_inv] at hcoeff hdm hVm hlenm ⊢
  nlinarith





theorem candidate_sum_weighted_logCoefficient_difference_sq_le
    {ι : Type*} (s : ℕ → Finset ι) (weight x y u v : ℕ → ι → ℝ)
    {a L h C T d : ℝ} {n k : ℕ} (hh : 0 ≤ h) (hL : 0 ≤ L)
    (hT : 0 < T) (hC : 0 ≤ C)
    (hcover : a + ((n + k : ℕ) : ℝ) * h ≤ L)
    (hw : ∀ j ∈ Finset.range n, ∀ i ∈ s j, 0 ≤ weight j i)
    (hmass : ∀ j ∈ Finset.range n, (∑ i ∈ s j, weight j i) ≤ C * h)
    (hTx : ∀ j ∈ Finset.range n, ∀ i ∈ s j, T ≤ x j i)
    (hxy : ∀ j ∈ Finset.range n, ∀ i ∈ s j, x j i ≤ y j i)
    (hd : ∀ j ∈ Finset.range n, ∀ i ∈ s j, y j i - x j i ≤ d)
    (hleft : ∀ j ∈ Finset.range n, ∀ i ∈ s j, a + (j : ℝ) * h ≤ u j i)
    (hordered : ∀ j ∈ Finset.range n, ∀ i ∈ s j, u j i ≤ v j i)
    (hright : ∀ j ∈ Finset.range n, ∀ i ∈ s j,
      v j i ≤ a + ((j + k : ℕ) : ℝ) * h) :
    (∑ j ∈ Finset.range n, ∑ i ∈ s j, weight j i *
      (∫ ω, (harperCandidateLogProcess ω (v j i) / Real.sqrt (x j i) -
        harperCandidateLogProcess ω (u j i) / Real.sqrt (y j i)) ^ 2 ∂mu)) ≤
      C * ((4 / T) * (k : ℝ) * h *
        (1 + (n : ℝ) * h * Real.exp ((k : ℝ) * h)) * (1 + L) +
          (((k : ℝ) * h) ^ 2 / T + 2 * d ^ 2 / T ^ 3) * ((n : ℝ) * h) * (1 + L)) := by
  let I : ℕ → ℝ := fun j ↦ candidateLogWindowSecondMoment
    (a + (j : ℝ) * h) (a + ((j + k : ℕ) : ℝ) * h)
  let R := (((k : ℝ) * h) ^ 2 / T + 2 * d ^ 2 / T ^ 3) * (1 + L)
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hpoint (j : ℕ) (hj : j ∈ Finset.range n) (i : ι) (hi : i ∈ s j) :
      (∫ ω, (harperCandidateLogProcess ω (v j i) / Real.sqrt (x j i) -
        harperCandidateLogProcess ω (u j i) / Real.sqrt (y j i)) ^ 2 ∂mu) ≤
          (4 / T) * I j + R := by
    have hbL : a + ((j + k : ℕ) : ℝ) * h ≤ L := by
      have hjn : j + k ≤ n + k := by have := Finset.mem_range.mp hj; omega
      have hjnR : ((j + k : ℕ) : ℝ) ≤ (n + k : ℕ) := by exact_mod_cast hjn
      have hm := mul_le_mul_of_nonneg_right hjnR hh
      linarith
    have hp := candidate_logCoefficient_difference_sq_le_window hT
      (hTx j hj i hi) (hxy j hj i hi) (hd j hj i hi)
      (hleft j hj i hi) (hordered j hj i hi) (hright j hj i hi) hbL hL
    have hlen : (a + ((j + k : ℕ) : ℝ) * h) - (a + (j : ℝ) * h) =
        (k : ℝ) * h := by push_cast; ring
    simpa only [hlen] using hp
  have hbin (j : ℕ) (hj : j ∈ Finset.range n) :
      (∑ i ∈ s j, weight j i * (∫ ω,
        (harperCandidateLogProcess ω (v j i) / Real.sqrt (x j i) -
          harperCandidateLogProcess ω (u j i) / Real.sqrt (y j i)) ^ 2 ∂mu)) ≤
            C * h * ((4 / T) * I j + R) := by
    calc
      _ ≤ ∑ i ∈ s j, weight j i * ((4 / T) * I j + R) := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left (hpoint j hj i hi) (hw j hj i hi)
      _ = (∑ i ∈ s j, weight j i) * ((4 / T) * I j + R) := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (hmass j hj)
        (add_nonneg (mul_nonneg (by positivity) (candidateLogWindowSecondMoment_nonneg _ _)) hR)
  have hsum := Finset.sum_le_sum (s := Finset.range n) hbin
  have heq : (∑ j ∈ Finset.range n, C * h * ((4 / T) * I j + R)) =
      C * ((4 / T) * (h * ∑ j ∈ Finset.range n, I j) + R * ((n : ℝ) * h)) := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [heq] at hsum
  have hdisc := candidate_sum_logWindowSecondMoment_le_mesh hh hL hcover
  change h * (∑ j ∈ Finset.range n, I j) ≤ _ at hdisc
  have hm := mul_le_mul_of_nonneg_left hdisc (by positivity : 0 ≤ C * (4 / T))
  dsimp only [R] at hsum
  nlinarith

end Erdos.Problem1144

end
