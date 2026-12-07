import Conjectures.Erdos.P1144.Part37
import Conjectures.Erdos.P1144.Part17
import Conjectures.Erdos.P1144.Part35
import Conjectures.Erdos.P1144.MathlibCompat
import Conjectures.Erdos.P1144.Part27
import Conjectures.Erdos.P1144.Part28
import Conjectures.Erdos.P1144.Part01
import Conjectures.Erdos.P1144.Part11
import Conjectures.Erdos.P1144.Part26

-- Adapted from Sigurd William Rachlew Høystad's Erdős #1144 proof.
-- https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6
-- Apache-2.0, see the original project license and third-party notices.

-- Adapted from Erdos/Problem1144/HarperGaussianDecorrelation.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section











noncomputable def harperTwoHeightCoordinateVarianceNNReal
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s u : Real) : NNReal :=
  ⟨harperTwoHeightBlockCoordinateCovariance y S t s u u,
    harperTwoHeightBlockCoordinateVariance_nonneg y S t s u⟩

@[simp] theorem coe_harperTwoHeightCoordinateVarianceNNReal
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s u : Real) :
    (harperTwoHeightCoordinateVarianceNNReal y S t s u : Real) =
      harperTwoHeightBlockCoordinateCovariance y S t s u u := rfl


noncomputable def harperTwoHeightIndependentGaussianBlockLaw
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s : Real) : Measure (Real × Real) :=
  (gaussianReal 0
      (harperTwoHeightCoordinateVarianceNNReal y S t s t)).prod
    (gaussianReal 0
      (harperTwoHeightCoordinateVarianceNNReal y S t s s))

instance harperTwoHeightIndependentGaussianBlockLaw_isProbabilityMeasure
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s : Real) :
    IsProbabilityMeasure
      (harperTwoHeightIndependentGaussianBlockLaw y S t s) := by
  unfold harperTwoHeightIndependentGaussianBlockLaw
  infer_instance

theorem harperBivariateCharacteristic_independentGaussianBlockLaw
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s v w : Real) :
    harperBivariateCharacteristic
        (harperTwoHeightIndependentGaussianBlockLaw y S t s) (v, w) =
      Complex.exp
        (-(((v ^ (2 : Nat) *
              harperTwoHeightBlockCoordinateCovariance y S t s t t +
            w ^ (2 : Nat) *
              harperTwoHeightBlockCoordinateCovariance y S t s s s) / 2 :
                Real) : Complex)) := by
  rw [harperBivariateCharacteristic]
  unfold harperTwoHeightIndependentGaussianBlockLaw
  rw [charFunDual_prod]
  have hvcomp :
      (harperTwoHeightProjection v w).comp
          (ContinuousLinearMap.inl Real Real Real) =
        InnerProductSpace.toDualMap Real Real v := by
    ext
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      harperTwoHeightProjection_apply, mul_zero, add_zero,
      InnerProductSpace.toDualMap_apply_apply]
    rw [real_inner_eq_re_inner Real]
    simp [RCLike.inner_apply]
  have hwcomp :
      (harperTwoHeightProjection v w).comp
          (ContinuousLinearMap.inr Real Real Real) =
        InnerProductSpace.toDualMap Real Real w := by
    ext
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      harperTwoHeightProjection_apply, InnerProductSpace.toDualMap_apply_apply]
    rw [real_inner_eq_re_inner Real]
    simp [RCLike.inner_apply]
  rw [hvcomp, hwcomp, ← charFun_eq_charFunDual_toDualMap,
    ← charFun_eq_charFunDual_toDualMap]
  change
    charFun (gaussianReal 0
        (harperTwoHeightCoordinateVarianceNNReal y S t s t)) v *
      charFun (gaussianReal 0
        (harperTwoHeightCoordinateVarianceNNReal y S t s s)) w = _
  rw [charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
  simp only [coe_harperTwoHeightCoordinateVarianceNNReal]
  congr 1
  push_cast
  ring


theorem abs_exp_neg_sub_exp_neg_le_abs_sub
    {A B : Real} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    |Real.exp (-A) - Real.exp (-B)| ≤ |A - B| := by
  wlog hAB : A ≤ B generalizing A B with hsymm
  · have hBA : B ≤ A := le_of_not_ge hAB
    have h := hsymm hB hA hBA
    simpa only [abs_sub_comm] using h
  have hExpOrder : Real.exp (-B) ≤ Real.exp (-A) := by
    exact Real.exp_le_exp.mpr (by linarith)
  have hAexp : Real.exp (-A) ≤ 1 := by
    simpa only [← Real.exp_zero] using Real.exp_le_exp.mpr (by linarith)
  have hgap0 : 0 ≤ B - A := sub_nonneg.mpr hAB
  have hgapExp0 : 0 ≤ 1 - Real.exp (-(B - A)) := by
    have : Real.exp (-(B - A)) ≤ 1 := by
      simpa only [← Real.exp_zero] using Real.exp_le_exp.mpr (by linarith)
    linarith
  have hgap : 1 - Real.exp (-(B - A)) ≤ B - A := by
    have h := Real.add_one_le_exp (-(B - A))
    linarith
  rw [abs_of_nonneg (sub_nonneg.mpr hExpOrder),
    abs_of_nonpos (sub_nonpos.mpr hAB)]
  have hfactor :
      Real.exp (-A) - Real.exp (-B) =
        Real.exp (-A) * (1 - Real.exp (-(B - A))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    congr 2
    ring
  rw [hfactor]
  calc
    Real.exp (-A) * (1 - Real.exp (-(B - A))) ≤
        1 * (1 - Real.exp (-(B - A))) :=
      mul_le_mul_of_nonneg_right hAexp hgapExp0
    _ ≤ B - A := by simpa using hgap
    _ = -(A - B) := by ring




theorem norm_harperBivariateCharacteristic_gaussianLaw_sub_independent_le
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s v w : Real) :
    ‖harperBivariateCharacteristic (harperTwoHeightGaussianLaw y S t s) (v, w) -
        harperBivariateCharacteristic
          (harperTwoHeightIndependentGaussianBlockLaw y S t s) (v, w)‖ ≤
      |harperTwoHeightBlockCoordinateCovariance y S t s t s| * |v| * |w| := by
  let a := harperTwoHeightBlockCoordinateCovariance y S t s t t
  let b := harperTwoHeightBlockCoordinateCovariance y S t s s s
  let q := harperTwoHeightBlockCoordinateCovariance y S t s t s
  let A : Real := (v ^ (2 : Nat) * a + 2 * v * w * q + w ^ (2 : Nat) * b) / 2
  let B : Real := (v ^ (2 : Nat) * a + w ^ (2 : Nat) * b) / 2
  have hA : 0 ≤ A := by
    dsimp only [A, a, b, q]
    rw [← harperTwoHeightProjectedBlockVariance_eq_coordinateCovariance]
    exact div_nonneg (harperTwoHeightProjectedBlockVariance_nonneg
      y S t s v w) (by norm_num)
  have hB : 0 ≤ B := by
    dsimp only [B, a, b]
    exact div_nonneg (add_nonneg
      (mul_nonneg (sq_nonneg _)
        (harperTwoHeightBlockCoordinateVariance_nonneg y S t s t))
      (mul_nonneg (sq_nonneg _)
        (harperTwoHeightBlockCoordinateVariance_nonneg y S t s s)))
      (by norm_num)
  rw [harperBivariateCharacteristic_harperTwoHeightGaussianLaw,
    harperBivariateCharacteristic_independentGaussianBlockLaw,
    harperTwoHeightProjectedBlockVariance_eq_coordinateCovariance]
  change ‖Complex.exp (-(A : Complex)) - Complex.exp (-(B : Complex))‖ ≤ _
  rw [← Complex.ofReal_neg, ← Complex.ofReal_neg,
    ← Complex.ofReal_exp, ← Complex.ofReal_exp,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hbase := abs_exp_neg_sub_exp_neg_le_abs_sub hA hB
  calc
    |Real.exp (-A) - Real.exp (-B)| ≤ |A - B| := hbase
    _ = |q| * |v| * |w| := by
      dsimp only [A, B]
      rw [show
        (v ^ (2 : Nat) * a + 2 * v * w * q + w ^ (2 : Nat) * b) / 2 -
            (v ^ (2 : Nat) * a + w ^ (2 : Nat) * b) / 2 =
          v * w * q by ring,
        abs_mul, abs_mul]
      ring
    _ = _ := by rfl



theorem abs_harperBivariateSmoothRectangle_sub_le_of_identity_quadratic
    (mu nu : Measure (Real × Real))
    (T A a b c d : Real)
    (hT : 0 ≤ T) (hA : 0 ≤ A)
    (hidentity : HarperBivariateFejerRectangleIdentity mu nu T)
    (hchar : ∀ z ∈ Icc (-T) T ×ˢ Icc (-T) T,
      ‖harperBivariateCharacteristic mu z -
          harperBivariateCharacteristic nu z‖ ≤
        A * (|z.1| + |z.2|) ^ (2 : Nat)) :
    |harperBivariateSmoothRectangle
          (Problem520.harperFejerMeasureScaled T) mu a b c d -
        harperBivariateSmoothRectangle
          (Problem520.harperFejerMeasureScaled T) nu a b c d| ≤
      (2 * Real.pi)⁻¹ ^ (2 : Nat) * |b - a| * |d - c| *
        (16 * A * T ^ (4 : Nat)) := by
  let box : Set (Real × Real) := Icc (-T) T ×ˢ Icc (-T) T
  let phi := harperBivariateCharacteristic mu
  let psi := harperBivariateCharacteristic nu
  let f := harperBivariateFejerRectangleIntegrand phi psi T a b c d
  let lambda : Measure (Real × Real) := volume
  let M : Real := |b - a| * |d - c| * (A * (2 * T) ^ (2 : Nat))
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hfBound : ∀ z ∈ box, ‖f z‖ ≤ M := by
    intro z hz
    have hz1 : |z.1| ≤ T := by
      rw [abs_le]
      exact ⟨by linarith [hz.1.1], hz.1.2⟩
    have hz2 : |z.2| ≤ T := by
      rw [abs_le]
      exact ⟨by linarith [hz.2.1], hz.2.2⟩
    have hradius : |z.1| + |z.2| ≤ 2 * T := by linarith
    calc
      ‖f z‖ ≤ ‖phi z - psi z‖ * |b - a| * |d - c| :=
        norm_harperBivariateFejerRectangleIntegrand_le
          phi psi T a b c d z
      _ ≤ (A * (|z.1| + |z.2|) ^ (2 : Nat)) *
          |b - a| * |d - c| := by
        gcongr
        exact hchar z hz
      _ ≤ (A * (2 * T) ^ (2 : Nat)) *
          |b - a| * |d - c| := by gcongr
      _ = M := by dsimp only [M]; ring
  have hboxFinite : lambda box < ∞ :=
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  have hnorm : ‖∫ z in box, f z ∂lambda‖ ≤ M * lambda.real box := by
    apply norm_setIntegral_le_of_norm_le_const_ae' hboxFinite
    filter_upwards with z
    intro hz
    exact hfBound z hz
  have hboxVolume : lambda.real box = (2 * T) ^ (2 : Nat) := by
    dsimp only [lambda, box]
    rw [Measure.volume_eq_prod, Measure.real, Measure.prod_prod,
      Real.volume_Icc, ENNReal.toReal_mul]
    simp only [sub_neg_eq_add,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ T + T)]
    ring
  have hid := hidentity a b c d
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hid,
    norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (2 * Real.pi)⁻¹)]
  change
    (2 * Real.pi)⁻¹ ^ (2 : Nat) * ‖∫ z in box, f z ∂lambda‖ ≤ _
  calc
    _ ≤ (2 * Real.pi)⁻¹ ^ (2 : Nat) * (M * lambda.real box) := by
      gcongr
    _ = (2 * Real.pi)⁻¹ ^ (2 : Nat) * |b - a| * |d - c| *
        (16 * A * T ^ (4 : Nat)) := by
      rw [hboxVolume]
      dsimp only [M]
      ring


theorem abs_harperTwoHeightGaussianSmoothRectangle_sub_independent_le
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s T a b c d : Real) (hT : 0 < T) :
    |harperBivariateSmoothRectangle
          (Problem520.harperFejerMeasureScaled T)
          (harperTwoHeightGaussianLaw y S t s) a b c d -
        harperBivariateSmoothRectangle
          (Problem520.harperFejerMeasureScaled T)
          (harperTwoHeightIndependentGaussianBlockLaw y S t s) a b c d| ≤
      (2 * Real.pi)⁻¹ ^ (2 : Nat) * |b - a| * |d - c| *
        (16 * |harperTwoHeightBlockCoordinateCovariance y S t s t s| *
          T ^ (4 : Nat)) := by
  apply abs_harperBivariateSmoothRectangle_sub_le_of_identity_quadratic
    (harperTwoHeightGaussianLaw y S t s)
    (harperTwoHeightIndependentGaussianBlockLaw y S t s)
    T |harperTwoHeightBlockCoordinateCovariance y S t s t s|
    a b c d hT.le (abs_nonneg _)
    (harperBivariateFejerRectangleIdentity_of_pos _ _ hT)
  intro z hz
  have hbase :=
    norm_harperBivariateCharacteristic_gaussianLaw_sub_independent_le
      y S t s z.1 z.2
  calc
    _ ≤ |harperTwoHeightBlockCoordinateCovariance y S t s t s| *
        |z.1| * |z.2| := hbase
    _ ≤ |harperTwoHeightBlockCoordinateCovariance y S t s t s| *
        (|z.1| + |z.2|) ^ (2 : Nat) := by
      have hnonneg1 : 0 ≤ |z.1| := abs_nonneg _
      have hnonneg2 : 0 ≤ |z.2| := abs_nonneg _
      have hprod : |z.1| * |z.2| ≤
          (|z.1| + |z.2|) ^ (2 : Nat) := by nlinarith
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left hprod
          (abs_nonneg (harperTwoHeightBlockCoordinateCovariance y S t s t s))




theorem harperTwoHeightGaussianRectangleMass_le_independentExpanded
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s T : Real) {a b c d delta alpha : Real}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hT : 0 < T) (hdelta : 0 ≤ delta) (halpha0 : 0 ≤ alpha)
    (halpha1 : alpha ≤ 1)
    (htail : (Problem520.harperFejerMeasureScaled T).real
      {u : Real | delta < |u|} ≤ alpha) :
    (1 - alpha) ^ (2 : Nat) *
        (harperTwoHeightGaussianLaw y S t s).real
          (Ioc a b ×ˢ Ioc c d) ≤
      (harperTwoHeightIndependentGaussianBlockLaw y S t s).real
          (Ioc (a - 2 * delta) (b + 2 * delta) ×ˢ
            Ioc (c - 2 * delta) (d + 2 * delta)) +
        alpha +
        (2 * Real.pi)⁻¹ ^ (2 : Nat) *
          |(b + delta) - (a - delta)| *
          |(d + delta) - (c - delta)| *
          (16 * |harperTwoHeightBlockCoordinateCovariance y S t s t s| *
            T ^ (4 : Nat)) := by
  let kappa := Problem520.harperFejerMeasureScaled T
  let mu := harperTwoHeightGaussianLaw y S t s
  let nu := harperTwoHeightIndependentGaussianBlockLaw y S t s
  let E : Real :=
    (2 * Real.pi)⁻¹ ^ (2 : Nat) *
      |(b + delta) - (a - delta)| *
      |(d + delta) - (c - delta)| *
      (16 * |harperTwoHeightBlockCoordinateCovariance y S t s t s| *
        T ^ (4 : Nat))
  have hlower := one_sub_sq_mul_rectangleMass_le_smoothExpanded
    kappa mu hab hcd hdelta halpha1 htail
  have hsmooth := abs_harperTwoHeightGaussianSmoothRectangle_sub_independent_le
    y S t s T (a - delta) (b + delta) (c - delta) (d + delta) hT
  have hsmoothOne :
      harperBivariateSmoothRectangle kappa mu
          (a - delta) (b + delta) (c - delta) (d + delta) ≤
        harperBivariateSmoothRectangle kappa nu
          (a - delta) (b + delta) (c - delta) (d + delta) + E := by
    have habs := le_abs_self
      (harperBivariateSmoothRectangle kappa mu
          (a - delta) (b + delta) (c - delta) (d + delta) -
        harperBivariateSmoothRectangle kappa nu
          (a - delta) (b + delta) (c - delta) (d + delta))
    have hle := habs.trans (by simpa only [kappa, mu, nu, E] using hsmooth)
    linarith
  have hupper := smoothRectangle_le_expandedRectangleMass_add_tail
    kappa nu
      (a := a - delta) (b := b + delta)
      (c := c - delta) (d := d + delta)
      (delta := delta) (alpha := alpha)
      (by linarith) (by linarith) hdelta halpha0 htail
  change (1 - alpha) ^ (2 : Nat) * mu.real (Ioc a b ×ˢ Ioc c d) ≤ _
  calc
    _ ≤ harperBivariateSmoothRectangle kappa mu
        (a - delta) (b + delta) (c - delta) (d + delta) := hlower
    _ ≤ harperBivariateSmoothRectangle kappa nu
        (a - delta) (b + delta) (c - delta) (d + delta) + E := hsmoothOne
    _ ≤ nu.real
          (Ioc ((a - delta) - delta) ((b + delta) + delta) ×ˢ
            Ioc ((c - delta) - delta) ((d + delta) + delta)) +
          alpha + E := by
      simpa only [add_comm, add_left_comm, add_assoc] using
        (add_le_add_right) hupper E
    _ = nu.real
          (Ioc (a - 2 * delta) (b + 2 * delta) ×ˢ
            Ioc (c - 2 * delta) (d + 2 * delta)) + alpha + E := by
      ring_nf
    _ = _ := by rfl

theorem harperTwoHeightGaussianRectangleMass_le_independentExpanded_explicit
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s T r : Real) {a b c d : Real}
    (hab : a ≤ b) (hcd : c ≤ d) (hT : 0 < T) (hr : 2 ≤ r) :
    (1 - 2 / r) ^ (2 : Nat) *
        (harperTwoHeightGaussianLaw y S t s).real
          (Ioc a b ×ˢ Ioc c d) ≤
      (harperTwoHeightIndependentGaussianBlockLaw y S t s).real
          (Ioc (a - 2 * (r / T)) (b + 2 * (r / T)) ×ˢ
            Ioc (c - 2 * (r / T)) (d + 2 * (r / T))) +
        2 / r +
        (2 * Real.pi)⁻¹ ^ (2 : Nat) *
          |(b + r / T) - (a - r / T)| *
          |(d + r / T) - (c - r / T)| *
          (16 * |harperTwoHeightBlockCoordinateCovariance y S t s t s| *
            T ^ (4 : Nat)) := by
  apply harperTwoHeightGaussianRectangleMass_le_independentExpanded
    y S t s T hab hcd hT
  · positivity
  · positivity
  · rw [div_le_one (by positivity : (0 : Real) < r)]
    linarith
  · simpa only using harperFejerMeasureScaled_tail_le_two_div hT hr





theorem harperScheduledTwoHeightRectangleMass_le_independentGaussian_explicit
    (y j : Nat) (t s T r : Real) {a b c d : Real}
    (hab : a ≤ b) (hcd : c ≤ d) (hT : 0 < T) (hr : 2 ≤ r)
    (hfrequency :
      4 * T ≤ Real.sqrt (Problem520.harperBlockEndpoint j : Real)) :
    ((1 - 2 / r) ^ (2 : Nat)) ^ (2 : Nat) *
        (harperTwoHeightPrimeBlockVectorLaw y
          (Problem520.harperScheduledPrimeBlock y j) t s).real
            (Ioc a b ×ˢ Ioc c d) ≤
      (harperTwoHeightIndependentGaussianBlockLaw y
        (Problem520.harperScheduledPrimeBlock y j) t s).real
          (Ioc (a - 4 * (r / T)) (b + 4 * (r / T)) ×ˢ
            Ioc (c - 4 * (r / T)) (d + 4 * (r / T))) +
        2 / r +
        (2 * Real.pi)⁻¹ ^ (2 : Nat) *
          |(b + 3 * (r / T)) - (a - 3 * (r / T))| *
          |(d + 3 * (r / T)) - (c - 3 * (r / T))| *
          (16 *
            |harperTwoHeightBlockCoordinateCovariance y
              (Problem520.harperScheduledPrimeBlock y j) t s t s| *
            T ^ (4 : Nat)) +
        (1 - 2 / r) ^ (2 : Nat) *
          (2 / r +
            (2 * Real.pi)⁻¹ ^ (2 : Nat) *
              |(b + r / T) - (a - r / T)| *
              |(d + r / T) - (c - r / T)| *
              (Real.sqrt (Problem520.harperBlockEndpoint j : Real))⁻¹ *
                (512 * T ^ (5 : Nat) + 128 * T ^ (6 : Nat))) := by
  let beta : Real := (1 - 2 / r) ^ (2 : Nat)
  let ER : Real :=
    (2 * Real.pi)⁻¹ ^ (2 : Nat) *
      |(b + r / T) - (a - r / T)| *
      |(d + r / T) - (c - r / T)| *
      (Real.sqrt (Problem520.harperBlockEndpoint j : Real))⁻¹ *
        (512 * T ^ (5 : Nat) + 128 * T ^ (6 : Nat))
  let EG : Real :=
    (2 * Real.pi)⁻¹ ^ (2 : Nat) *
      |(b + 3 * (r / T)) - (a - 3 * (r / T))| *
      |(d + 3 * (r / T)) - (c - 3 * (r / T))| *
      (16 * |harperTwoHeightBlockCoordinateCovariance y
          (Problem520.harperScheduledPrimeBlock y j) t s t s| *
        T ^ (4 : Nat))
  let actual : Real :=
    (harperTwoHeightPrimeBlockVectorLaw y
      (Problem520.harperScheduledPrimeBlock y j) t s).real
      (Ioc a b ×ˢ Ioc c d)
  let gaussian : Real :=
    (harperTwoHeightGaussianLaw y
      (Problem520.harperScheduledPrimeBlock y j) t s).real
      (Ioc (a - 2 * (r / T)) (b + 2 * (r / T)) ×ˢ
        Ioc (c - 2 * (r / T)) (d + 2 * (r / T)))
  let independent : Real :=
    (harperTwoHeightIndependentGaussianBlockLaw y
      (Problem520.harperScheduledPrimeBlock y j) t s).real
      (Ioc (a - 4 * (r / T)) (b + 4 * (r / T)) ×ˢ
        Ioc (c - 4 * (r / T)) (d + 4 * (r / T)))
  have hbeta : 0 ≤ beta := by dsimp only [beta]; positivity
  have hdelta : 0 ≤ r / T := div_nonneg (by linarith) hT.le
  have hactual : beta * actual ≤ gaussian + 2 / r + ER := by
    simpa only [beta, actual, gaussian, ER] using
      harperScheduledTwoHeightRectangleMass_le_gaussianExpanded_explicit
        y j t s T r hab hcd hT hr hfrequency
  have hgaussian : beta * gaussian ≤ independent + 2 / r + EG := by
    have h :=
      harperTwoHeightGaussianRectangleMass_le_independentExpanded_explicit
        y (Problem520.harperScheduledPrimeBlock y j) t s T r
          (a := a - 2 * (r / T)) (b := b + 2 * (r / T))
          (c := c - 2 * (r / T)) (d := d + 2 * (r / T))
          (by linarith) (by linarith) hT hr
    dsimp only [beta, gaussian, independent, EG]
    convert h using 1 <;> ring_nf
  have hmul := mul_le_mul_of_nonneg_left hactual hbeta
  change beta ^ (2 : Nat) * actual ≤
    independent + 2 / r + EG + beta * (2 / r + ER)
  calc
    beta ^ (2 : Nat) * actual = beta * (beta * actual) := by ring
    _ ≤ beta * (gaussian + 2 / r + ER) := hmul
    _ = beta * gaussian + beta * (2 / r + ER) := by ring
    _ ≤ (independent + 2 / r + EG) + beta * (2 / r + ER) :=
      (add_le_add) hgaussian le_rfl
    _ = _ := by ring


end

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceScreen.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace Erdos.Problem1144

noncomputable section














def candidateCovarianceDStarEvent (start N : ℕ) (t W : ℝ) : Set Problem520.Omega :=
  {ω | ∀ j : Fin (N + 1), W⁻¹ ≤ Real.sqrt
      (Problem520.harperEulerDensity (Problem520.harperBlockEndpoint (start + j.val)) ω t) ∧
    Real.sqrt (Problem520.harperEulerDensity
      (Problem520.harperBlockEndpoint (start + j.val)) ω t) ≤
      Real.log (Problem520.harperBlockEndpoint (start + j.val) : ℝ) * W ^ 6}



def candidateCovarianceStrongScreenEvent (start : ℕ) (t W : ℝ)
    (s : Finset ℕ) : Set Problem520.Omega :=
  {ω | ∀ j ∈ s, Real.sqrt
    (Problem520.harperEulerDensity (Problem520.harperBlockEndpoint (start + j)) ω t) ≤
    Real.log (Problem520.harperBlockEndpoint (start + j) : ℝ) / W ^ 1000}


theorem candidate_log_log_blockEndpoint_add (start j : ℕ) :
    Real.log (Real.log (Problem520.harperBlockEndpoint (start + j) : ℝ)) =
      Real.log (Real.log (Problem520.harperBlockEndpoint start : ℝ)) + (j : ℝ) * Real.log 2 := by
  have heq : Real.log (Problem520.harperBlockEndpoint (start + j) : ℝ) =
      Real.log (Problem520.harperBlockEndpoint start : ℝ) * (2 : ℝ) ^ j := by
    rw [Problem520.log_harperBlockEndpoint_eq, Problem520.log_harperBlockEndpoint_eq, pow_add]
    ring
  rw [heq, Real.log_mul (by
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one (Problem520.one_le_log_harperBlockEndpoint start)))
    (by positivity), Real.log_pow]




set_option maxRecDepth 8192 in
theorem candidate_covariance_DStar_deletion_subset_full
    (start N : ℕ) (t W : ℝ) (hW : 1 ≤ W) (s : Finset ℕ) :
    candidateCovarianceDStarEvent start N t W \ candidateCovarianceStrongScreenEvent start t W s ⊆
      candidateFullEulerStrongBarrierDeletionEvent start N t
        (Real.log (Real.log (Problem520.harperBlockEndpoint start : ℝ)) + 6 * Real.log W)
        (Real.log (Real.log (Problem520.harperBlockEndpoint start : ℝ)) - 1000 * Real.log W)
        (-Real.log W)
        (Real.log (Real.log (Problem520.harperBlockEndpoint start : ℝ)) + 6 * Real.log W) s := by
  intro ω hω
  have hWpos : 0 < W := lt_of_lt_of_le zero_lt_one hW
  have hlogB (j : ℕ) : 0 < Real.log (Problem520.harperBlockEndpoint (start + j) : ℝ) :=
    lt_of_lt_of_le zero_lt_one (Problem520.one_le_log_harperBlockEndpoint (start + j))
  have hupper (j : ℕ) (hj : j ≤ N) :
      (1 / 2 : ℝ) * Real.log (Problem520.harperEulerDensity
        (Problem520.harperBlockEndpoint (start + j)) ω t) - (j : ℝ) * Real.log 2 ≤
      Real.log (Real.log (Problem520.harperBlockEndpoint start : ℝ)) + 6 * Real.log W := by
    have hjbound := (hω.1 (⟨j, by omega⟩ : Fin (N + 1))).2
    have hl := Real.log_le_log
      (Real.sqrt_pos.mpr (Problem520.harperEulerDensity_pos _ ω t)) hjbound
    rw [Real.log_sqrt (Problem520.harperEulerDensity_pos _ ω t).le,
      Real.log_mul (hlogB j).ne' (pow_ne_zero 6 hWpos.ne'), Real.log_pow,
      candidate_log_log_blockEndpoint_add] at hl
    norm_num only [Nat.cast_ofNat] at hl
    linarith
  have hzero := (hω.1 (⟨0, by omega⟩ : Fin (N + 1))).1
  have hlo := Real.log_le_log (inv_pos.mpr hWpos) hzero
  rw [Real.log_inv, Real.log_sqrt (Problem520.harperEulerDensity_pos _ ω t).le] at hlo
  simp only [Fin.val_zero, add_zero] at hlo
  have hbad := hω.2
  simp only [candidateCovarianceStrongScreenEvent, Set.mem_setOf_eq,
    not_forall, not_le] at hbad
  obtain ⟨j, hj, hjbad⟩ := hbad
  have hpowpos : 0 < W ^ (1000 : ℕ) := pow_pos hWpos 1000
  have hleftPos : 0 < Real.log
      (Problem520.harperBlockEndpoint (start + j) : ℝ) / W ^ (1000 : ℕ) :=
    div_pos (hlogB j) hpowpos
  have hl := Real.log_le_log hleftPos hjbad.le
  rw [Real.log_div (hlogB j).ne' (pow_ne_zero 1000 hWpos.ne'), Real.log_pow,
    Real.log_sqrt (Problem520.harperEulerDensity_pos _ ω t).le,
    candidate_log_log_blockEndpoint_add] at hl
  norm_num only [Nat.cast_ofNat] at hl
  refine ⟨by linarith, ?_, ?_, j, hj, by linarith⟩
  · have h := hupper 0 (by omega)
    simpa only [add_zero, Nat.cast_zero, zero_mul, sub_zero] using h
  · intro k
    exact hupper (k.val + 1) (by omega)

private theorem screen_mass_le_range
    (y start N : ℕ) (hy : Problem520.harperBlockEndpoint (start + N) ≤ y)
    (t W : ℝ) (hW : 1 ≤ W) (s : Finset ℕ) (hs : ∀ j ∈ s, j ≤ N) :
    (∫ ω in candidateCovarianceDStarEvent start N t W \ candidateCovarianceStrongScreenEvent start t W s,
      Problem520.harperEulerDensity y ω t ∂Problem520.μ) ≤
    (∫ ω in Problem520.harperPrimeRestriction y ⁻¹'
      candidateEulerStrongBarrierDeletionEvent y start N t
        (Real.log (Real.log (Problem520.harperBlockEndpoint start : ℝ)) + 7 * Real.log W)
        (Real.log (Real.log (Problem520.harperBlockEndpoint start : ℝ)) + 1013 * Real.log W) s,
      Problem520.harperEulerDensity y ω t ∂Problem520.μ) := by
  have hsub := candidate_covariance_DStar_deletion_subset_full start N t W hW s
  have hfirst := setIntegral_mono_set (Problem520.integrable_harperEulerDensity y t).integrableOn
    (Filter.Eventually.of_forall fun ω => (Problem520.harperEulerDensity_pos y ω t).le)
    (Filter.Eventually.of_forall hsub)
  have hsecond := candidate_fullEuler_deletion_mass_le_range y start N hy t
    (Real.log (Real.log (Problem520.harperBlockEndpoint start : ℝ)) + 6 * Real.log W)
    (Real.log (Real.log (Problem520.harperBlockEndpoint start : ℝ)) - 1000 * Real.log W)
    (-Real.log W)
    (Real.log (Real.log (Problem520.harperBlockEndpoint start : ℝ)) + 6 * Real.log W) s hs
  convert hfirst.trans hsecond using 1 <;> congr 2 <;> ring



theorem candidate_exists_growingHeight_DStar_deletion_le :
    ∃ C ≥ 0, ∃ J : ℕ, ∀ start M : ℕ, J ≤ start →
      (M : ℝ) ≤ candidateCovarianceHeightWindow start →
      ∀ N a : ℕ, 3 ≤ a → ∀ s : Finset ℕ,
      (∀ j ∈ s, a ≤ j ∧ j < N) → ∀ y : ℕ,
      Problem520.harperBlockEndpoint (start + N) ≤ y →
      ∀ t : ℝ, 1 ≤ |t| → |t| ≤ M → ∀ W : ℝ, 1 ≤ W →
      (∫ ω in candidateCovarianceDStarEvent start N t W \ candidateCovarianceStrongScreenEvent start t W s,
        Problem520.harperEulerDensity y ω t ∂Problem520.μ) ≤
      Problem520.primeEnergyNormalizer y *
        (candidateEulerDeletionPrefactor C
          (Real.log (Real.log (Problem520.harperBlockEndpoint start : ℝ)) + 7 * Real.log W)
          (Real.log (Real.log (Problem520.harperBlockEndpoint start : ℝ)) + 1013 * Real.log W) *
          (2 * Real.sqrt (N : ℝ) / (Real.sqrt ((a / 3 : ℕ) : ℝ)) ^ 3) +
          (s.card : ℝ) * (64 * (1 / 2 : ℝ) ^ start)) := by
  obtain ⟨C, hC, J, hJ⟩ := candidate_exists_growingHeight_eulerWeighted_strongBarrier_deletion_le
  refine ⟨C, hC, J, ?_⟩
  intro start M hstart hM N a ha s hs y hy t htlo hthi W hW
  have hlogW := Real.log_nonneg hW
  have hlogB := Real.log_nonneg (Problem520.one_le_log_harperBlockEndpoint start)
  exact (screen_mass_le_range y start N hy t W hW s (fun j hj => (hs j hj).2.le)).trans
    (hJ start M hstart hM N a ha s hs y hy t htlo hthi _ _ (by positivity) (by positivity))



theorem candidate_exists_centralBand_DStar_deletion_le :
    ∃ C ≥ 0, ∃ J : ℕ, ∀ d start : ℕ, J + d ≤ start →
      ∀ N a : ℕ, 3 ≤ a → ∀ s : Finset ℕ,
      (∀ j ∈ s, a ≤ j ∧ j < N) → ∀ y : ℕ,
      Problem520.harperBlockEndpoint (start + N) ≤ y →
      ∀ t : ℝ, (1 / 2 : ℝ) ^ (d + 1) < |t| → |t| ≤ (1 / 2 : ℝ) ^ d →
      ∀ W : ℝ, 1 ≤ W →
      (∫ ω in candidateCovarianceDStarEvent start N t W \ candidateCovarianceStrongScreenEvent start t W s,
        Problem520.harperEulerDensity y ω t ∂Problem520.μ) ≤
      Problem520.primeEnergyNormalizer y *
        (candidateEulerDeletionPrefactor C
          (Real.log (Real.log (Problem520.harperBlockEndpoint start : ℝ)) + 7 * Real.log W)
          (Real.log (Real.log (Problem520.harperBlockEndpoint start : ℝ)) + 1013 * Real.log W) *
          (2 * Real.sqrt (N : ℝ) / (Real.sqrt ((a / 3 : ℕ) : ℝ)) ^ 3) +
          (s.card : ℝ) * (64 * (1 / 2 : ℝ) ^ start)) := by
  obtain ⟨C, hC, J, hJ⟩ := candidate_exists_centralBand_eulerWeighted_strongBarrier_deletion_le
  refine ⟨C, hC, J, ?_⟩
  intro d start hstart N a ha s hs y hy t htlo hthi W hW
  have hlogW := Real.log_nonneg hW
  have hlogB := Real.log_nonneg (Problem520.one_le_log_harperBlockEndpoint start)
  exact (screen_mass_le_range y start N hy t W hW s (fun j hj => (hs j hj).2.le)).trans
    (hJ d start hstart N a ha s hs y hy t htlo hthi _ _ (by positivity) (by positivity))




theorem candidate_measurableSet_covarianceDStar_joint (start N : ℕ) (W : ℝ) :
    MeasurableSet {z : ℝ × Problem520.Omega | z.2 ∈ candidateCovarianceDStarEvent start N z.1 W} := by
  have heq : {z : ℝ × Problem520.Omega | z.2 ∈ candidateCovarianceDStarEvent start N z.1 W} =
      ⋂ j : Fin (N + 1), {z : ℝ × Problem520.Omega |
        W⁻¹ ≤ Real.sqrt (Problem520.harperEulerDensity
          (Problem520.harperBlockEndpoint (start + j.val)) z.2 z.1) ∧
        Real.sqrt (Problem520.harperEulerDensity
          (Problem520.harperBlockEndpoint (start + j.val)) z.2 z.1) ≤
        Real.log (Problem520.harperBlockEndpoint (start + j.val) : ℝ) * W ^ 6} := by
    ext z
    simp [candidateCovarianceDStarEvent]
  rw [heq]
  apply MeasurableSet.iInter
  intro j
  have hm := (Problem520.measurable_harperEulerDensity_joint
    (Problem520.harperBlockEndpoint (start + j.val))).sqrt
  exact (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)



theorem candidate_measurableSet_covarianceStrongScreen_joint
    (start : ℕ) (W : ℝ) (s : Finset ℕ) :
    MeasurableSet {z : ℝ × Problem520.Omega |
      z.2 ∈ candidateCovarianceStrongScreenEvent start z.1 W s} := by
  have heq : {z : ℝ × Problem520.Omega |
      z.2 ∈ candidateCovarianceStrongScreenEvent start z.1 W s} =
      ⋂ j ∈ s, {z : ℝ × Problem520.Omega |
        Real.sqrt (Problem520.harperEulerDensity
          (Problem520.harperBlockEndpoint (start + j)) z.2 z.1) ≤
        Real.log (Problem520.harperBlockEndpoint (start + j) : ℝ) / W ^ 1000} := by
    ext z
    simp [candidateCovarianceStrongScreenEvent]
  rw [heq]
  apply MeasurableSet.iInter
  intro j
  apply MeasurableSet.iInter
  intro hj
  exact measurableSet_le
    ((Problem520.measurable_harperEulerDensity_joint
      (Problem520.harperBlockEndpoint (start + j))).sqrt) measurable_const

end

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceTerminalTilted.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace Erdos.Problem1144

noncomputable section



theorem candidate_gaussianExpanded_terminalBarrier_probability_le_all_lengths
    (start n : ℕ) (hn : 3 ≤ n) (v : Fin n → ℝ≥0)
    (x r : ℝ) (hx : 0 ≤ x) (hr : 0 ≤ r)
    (lower upper : Fin n → ℝ) (hupper : ∀ i, upper i ≤ x)
    (hterminal : ∀ i, i.val + 1 = n → x - r ≤ lower i)
    (hlo : ∀ i, (1 / 4 : ℝ≥0) ≤ v i) (hhi : ∀ i, v i ≤ (1 / 2 : ℝ≥0)) :
    (Measure.pi (fun i : Fin n => gaussianReal 0 (v i))).real
      (Problem520.harperExpandedPartialSumBarrierSet lower upper
        (Problem520.harperScheduledRelativeCellWidth start n)) ≤
      8192 * (x + 4) * (r + 6) * (r + 4) / (Real.sqrt ((n / 3 : ℕ) : ℝ)) ^ 3 := by
  have hsub : Problem520.harperExpandedPartialSumBarrierSet lower upper
      (Problem520.harperScheduledRelativeCellWidth start n) ⊆
        gaussianWalkTerminalNearSet n (x + 2) (r + 4) := by
    intro ω hω
    have hwidth := Problem520.harperCumulativeScheduledRelativeCellWidth_le_two start n
    refine ⟨?_, ?_⟩
    · apply (gaussianWalkSurvives_iff_harperPathPartialSum_le n (x + 2) ω).2
      intro i
      have hi := (Problem520.mem_harperPartialSumBarrierSet.mp hω i).2
      linarith [hupper i, hwidth i]
    · let last : Fin n := ⟨n - 1, by omega⟩
      have hlast : last.val + 1 = n := by dsimp [last]; omega
      have hi := (Problem520.mem_harperPartialSumBarrierSet.mp hω last).1
      rw [harperPathPartialSum_eq_terminal_sum ω last hlast] at hi
      change x + 2 - (∑ i, ω i) ≤ r + 4
      linarith [hterminal last hlast, hwidth last]
  have h := candidate_gaussianWalkTerminalNear_probability_le_all_lengths n hn v
    (x + 2) (r + 4) (by linarith) (by linarith) hlo hhi
  convert (measureReal_mono hsub).trans h using 1 <;> congr 1 <;> ring

theorem candidate_exists_growingHeight_tilted_terminalBarrier_probability_le_all_lengths :
    ∃ J : ℕ, ∀ start M : ℕ, J ≤ start →
      (M : ℝ) ≤ candidateCovarianceHeightWindow start → ∀ n : ℕ, 3 ≤ n → ∀ y : ℕ,
      Problem520.harperBlockEndpoint (start + n) ≤ y →
      ∀ t : ℝ, 1 ≤ |t| → |t| ≤ M →
      ∀ u : Fin n → ℝ,
      (∀ i, |u i - t| * Real.log
        (Problem520.harperBlockEndpoint (start + i.val + 1) : ℝ) ≤ (1 / 64 : ℝ)) →
      ∀ x r : ℝ, 0 ≤ x → 0 ≤ r → ∀ lower upper : Fin n → ℝ,
      (∀ i, upper i ≤ x) →
      (∀ i, i.val + 1 = n → x - r ≤ lower i) →
      (Problem520.harperTiltedCubeLaw y t).real
        ((Problem520.harperScheduledCenteredBlockVectorVarying y start n t u) ⁻¹'
          Problem520.harperPartialSumBarrierSet lower upper) ≤
        Real.exp 2 * (8192 * (x + 4) * (r + 6) * (r + 4) /
          (Real.sqrt ((n / 3 : ℕ) : ℝ)) ^ 3) + 64 * (1 / 2 : ℝ) ^ start := by
  obtain ⟨Jc, hJc⟩ := Filter.eventually_atTop.mp
    Problem520.eventually_harperScheduledOffDiagonalModerateBoxBarrierProbability_le_exp_two_mul_gaussian_of_variance
  obtain ⟨Jv, hJv⟩ := candidate_exists_growingHeight_variance_quarter_half
  refine ⟨max 8 (max Jc Jv), ?_⟩
  intro start M hstart hM n hn y hy t htlo hthi u hu x r hx hr lower upper hupper hterminal
  have hc : Jc ≤ start := by omega
  have hv : Jv ≤ start := by omega
  have h8 : 8 ≤ start := by omega
  let N := n
  let path := Problem520.harperScheduledCenteredBlockVectorVarying y start N t u
  let barrier := Problem520.harperPartialSumBarrierSet lower upper
  let box := Problem520.harperCoordinateBox (Problem520.harperScheduledModerateRadius start N)
  let V := Problem520.harperScheduledOffDiagonalGaussianVariance y start N t u
  let b := (8192 * (x + 4) * (r + 6) * (r + 4) / (Real.sqrt ((n / 3 : ℕ) : ℝ)) ^ 3)
  have hvar (i : Fin N) := hJv start (start + i.val) M y hv (by omega) hM
    ((Problem520.monotone_harperBlockEndpoint (by dsimp [N] at *; omega)).trans hy)
    t htlo hthi (u i) (hu i)
  have hgauss :
      (Measure.pi (fun i : Fin N => Problem520.harperGaussianBlockLaw y
        (Problem520.harperScheduledPrimeBlock y (start + i.val)) t (u i))).real
        (Problem520.harperExpandedPartialSumBarrierSet lower upper
          (Problem520.harperScheduledRelativeCellWidth start N)) ≤ b := by
    apply candidate_gaussianExpanded_terminalBarrier_probability_le_all_lengths start n hn V x r hx hr
      lower upper hupper hterminal
    · intro i
      exact_mod_cast (hvar i).1.le
    · intro i
      exact_mod_cast (hvar i).2.le
  have hmod : (Problem520.harperTiltedCubeLaw y t).real
      (path ⁻¹' (barrier ∩ box)) ≤ Real.exp 2 * b := by
    rw [Problem520.harperTiltedCubeLaw_real_preimage_centeredBlockVectorVarying_eq_pi
      y start N t u (barrier ∩ box)
      ((Problem520.measurableSet_harperPartialSumBarrierSet lower upper).inter
        (Problem520.measurableSet_harperCoordinateBox _))]
    exact (hJc start hc N y t u hvar lower upper).trans
      (mul_le_mul_of_nonneg_left hgauss (Real.exp_pos 2).le)
  have htail := Problem520.harperTiltedCubeLaw_real_preimage_moderateBox_compl_le
    t u h8 (fun i => (hvar i).2.le)
  have hsubset : path ⁻¹' barrier ⊆ path ⁻¹' (barrier ∩ box) ∪ path ⁻¹' boxᶜ := by
    intro η hη
    by_cases hbox : path η ∈ box
    · exact Or.inl ⟨hη, hbox⟩
    · exact Or.inr hbox
  calc
    _ ≤ (Problem520.harperTiltedCubeLaw y t).real
        (path ⁻¹' (barrier ∩ box) ∪ path ⁻¹' boxᶜ) := measureReal_mono hsubset
    _ ≤ (Problem520.harperTiltedCubeLaw y t).real (path ⁻¹' (barrier ∩ box)) +
        (Problem520.harperTiltedCubeLaw y t).real (path ⁻¹' boxᶜ) := measureReal_union_le _ _
    _ ≤ _ := add_le_add hmod htail


theorem candidate_exists_centralBand_tilted_terminalBarrier_probability_le_all_lengths :
    ∃ J : ℕ, ∀ d start : ℕ, J + d ≤ start → ∀ n : ℕ, 3 ≤ n → ∀ y : ℕ,
      Problem520.harperBlockEndpoint (start + n) ≤ y →
      ∀ t : ℝ, (1 / 2 : ℝ) ^ (d + 1) < |t| → |t| ≤ (1 / 2 : ℝ) ^ d →
      ∀ u : Fin n → ℝ,
      (∀ i, |u i - t| * Real.log
        (Problem520.harperBlockEndpoint (start + i.val + 1) : ℝ) ≤ (1 / 64 : ℝ)) →
      ∀ x r : ℝ, 0 ≤ x → 0 ≤ r → ∀ lower upper : Fin n → ℝ,
      (∀ i, upper i ≤ x) →
      (∀ i, i.val + 1 = n → x - r ≤ lower i) →
      (Problem520.harperTiltedCubeLaw y t).real
        ((Problem520.harperScheduledCenteredBlockVectorVarying y start n t u) ⁻¹'
          Problem520.harperPartialSumBarrierSet lower upper) ≤
        Real.exp 2 * (8192 * (x + 4) * (r + 6) * (r + 4) /
          (Real.sqrt ((n / 3 : ℕ) : ℝ)) ^ 3) + 64 * (1 / 2 : ℝ) ^ start := by
  obtain ⟨Jc, hJc⟩ :=
    Problem520.exists_harperScheduledCentralBandModerateBoxBarrierProbability_le_exp_two_mul_gaussian
  obtain ⟨Jv, hJv⟩ := Problem520.exists_harperScheduledCentralBandVarianceVector_quarter_half
  refine ⟨max 8 (max Jc Jv), ?_⟩
  intro d start hstart n hn y hy t htlo hthi u hu x r hx hr lower upper hupper hterminal
  have hc : Jc + d ≤ start := by omega
  have hv : Jv + d ≤ start := by omega
  have h8 : 8 ≤ start := by omega
  let N := n
  let path := Problem520.harperScheduledCenteredBlockVectorVarying y start N t u
  let barrier := Problem520.harperPartialSumBarrierSet lower upper
  let box := Problem520.harperCoordinateBox (Problem520.harperScheduledModerateRadius start N)
  let V := Problem520.harperScheduledOffDiagonalGaussianVariance y start N t u
  let b := (8192 * (x + 4) * (r + 6) * (r + 4) / (Real.sqrt ((n / 3 : ℕ) : ℝ)) ^ 3)
  have hvar := hJv d start hv N y hy t htlo hthi u hu
  have hgauss :
      (Measure.pi (fun i : Fin N => Problem520.harperGaussianBlockLaw y
        (Problem520.harperScheduledPrimeBlock y (start + i.val)) t (u i))).real
        (Problem520.harperExpandedPartialSumBarrierSet lower upper
          (Problem520.harperScheduledRelativeCellWidth start N)) ≤ b := by
    apply candidate_gaussianExpanded_terminalBarrier_probability_le_all_lengths start n hn V x r hx hr
      lower upper hupper hterminal
    · intro i
      exact_mod_cast (hvar i).1.le
    · intro i
      exact_mod_cast (hvar i).2.le
  have hmod : (Problem520.harperTiltedCubeLaw y t).real
      (path ⁻¹' (barrier ∩ box)) ≤ Real.exp 2 * b := by
    rw [Problem520.harperTiltedCubeLaw_real_preimage_centeredBlockVectorVarying_eq_pi
      y start N t u (barrier ∩ box)
      ((Problem520.measurableSet_harperPartialSumBarrierSet lower upper).inter
        (Problem520.measurableSet_harperCoordinateBox _))]
    exact (hJc d start hc N y hy t htlo hthi u hu lower upper).trans
      (mul_le_mul_of_nonneg_left hgauss (Real.exp_pos 2).le)
  have htail := Problem520.harperTiltedCubeLaw_real_preimage_moderateBox_compl_le
    t u h8 (fun i => (hvar i).2.le)
  have hsubset : path ⁻¹' barrier ⊆ path ⁻¹' (barrier ∩ box) ∪ path ⁻¹' boxᶜ := by
    intro η hη
    by_cases hbox : path η ∈ box
    · exact Or.inl ⟨hη, hbox⟩
    · exact Or.inr hbox
  calc
    _ ≤ (Problem520.harperTiltedCubeLaw y t).real
        (path ⁻¹' (barrier ∩ box) ∪ path ⁻¹' boxᶜ) := measureReal_mono hsubset
    _ ≤ (Problem520.harperTiltedCubeLaw y t).real (path ⁻¹' (barrier ∩ box)) +
        (Problem520.harperTiltedCubeLaw y t).real (path ⁻¹' boxᶜ) := measureReal_union_le _ _
    _ ≤ _ := add_le_add hmod htail


end

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperGaussianRegressionIdentification.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section



















noncomputable def harperGaussianRegressionBlockMap (lambda : Real) :
    (Real × Real) →L[Real] (Real × Real) :=
  (ContinuousLinearMap.fst Real Real Real).prod
    (lambda • ContinuousLinearMap.fst Real Real Real +
      ContinuousLinearMap.snd Real Real Real)

@[simp] theorem harperGaussianRegressionBlockMap_apply
    (lambda : Real) (z : Real × Real) :
    harperGaussianRegressionBlockMap lambda z =
      (z.1, lambda * z.1 + z.2) := by
  simp [harperGaussianRegressionBlockMap]


noncomputable def harperGaussianRegressionBlockLaw
    (variance residualVariance : NNReal) (lambda : Real) :
    Measure (Real × Real) :=
  Measure.map (harperGaussianRegressionBlockMap lambda)
    ((gaussianReal 0 variance).prod (gaussianReal 0 residualVariance))

instance harperGaussianRegressionBlockLaw_isProbabilityMeasure
    (variance residualVariance : NNReal) (lambda : Real) :
    IsProbabilityMeasure
      (harperGaussianRegressionBlockLaw variance residualVariance lambda) := by
  unfold harperGaussianRegressionBlockLaw
  exact Measure.isProbabilityMeasure_map
    (harperGaussianRegressionBlockMap lambda).measurable.aemeasurable




noncomputable def harperPairPathZipCLM (n : Nat) :
    ((Fin n → Real) × (Fin n → Real)) →L[Real] (Fin n → Real × Real) :=
  ContinuousLinearMap.pi fun i ↦
    ((ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.fst Real (Fin n → Real) (Fin n → Real))).prod
      ((ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.snd Real (Fin n → Real) (Fin n → Real)))

@[simp] theorem harperPairPathZipCLM_apply
    {n : Nat} (z : (Fin n → Real) × (Fin n → Real)) :
    harperPairPathZipCLM n z = fun i ↦ (z.1 i, z.2 i) := by
  rfl


noncomputable def harperPairPathUnzipCLM (n : Nat) :
    (Fin n → Real × Real) →L[Real]
      ((Fin n → Real) × (Fin n → Real)) :=
  (ContinuousLinearMap.pi fun i ↦
      (ContinuousLinearMap.fst Real Real Real).comp
        (ContinuousLinearMap.proj i)).prod
    (ContinuousLinearMap.pi fun i ↦
      (ContinuousLinearMap.snd Real Real Real).comp
        (ContinuousLinearMap.proj i))

@[simp] theorem harperPairPathUnzipCLM_apply
    {n : Nat} (z : Fin n → Real × Real) :
    harperPairPathUnzipCLM n z =
      ((fun i ↦ (z i).1), fun i ↦ (z i).2) := by
  rfl

@[simp] theorem harperPairPathUnzipCLM_zip
    {n : Nat} (z : (Fin n → Real) × (Fin n → Real)) :
    harperPairPathUnzipCLM n (harperPairPathZipCLM n z) = z := by
  ext <;> rfl

@[simp] theorem harperPairPathZipCLM_unzip
    {n : Nat} (z : Fin n → Real × Real) :
    harperPairPathZipCLM n (harperPairPathUnzipCLM n z) = z := by
  ext <;> rfl



set_option maxHeartbeats 600000 in
theorem map_harperPairPathZipCLM_gaussianSource_eq_pi_prod
    {n : Nat} (variance residualVariance : Fin n → NNReal) :
    Measure.map (harperPairPathZipCLM n)
        ((Measure.pi (fun i ↦ gaussianReal 0 (variance i))).prod
          (Measure.pi (fun i ↦ gaussianReal 0 (residualVariance i)))) =
      Measure.pi (fun i ↦
        (gaussianReal 0 (variance i)).prod
          (gaussianReal 0 (residualVariance i))) := by
  have h := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
    (fun i => gaussianReal 0 (variance i))
    (fun i => gaussianReal 0 (residualVariance i))).symm
  exact h.map_eq


noncomputable def harperGaussianRegressionPairPathCLM
    {n : Nat} (lambda : Fin n → Real) :
    (Fin n → Real × Real) →L[Real] (Fin n → Real × Real) :=
  ContinuousLinearMap.pi fun i ↦
    (harperGaussianRegressionBlockMap (lambda i)).comp
      (ContinuousLinearMap.proj i)

@[simp] theorem harperGaussianRegressionPairPathCLM_apply
    {n : Nat} (lambda : Fin n → Real) (z : Fin n → Real × Real) :
    harperGaussianRegressionPairPathCLM lambda z =
      fun i ↦ ((z i).1, lambda i * (z i).1 + (z i).2) := by
  rfl



theorem map_harperPairPathZipCLM_regressedGaussian_eq_pi
    {n : Nat} (variance residualVariance : Fin n → NNReal)
    (lambda : Fin n → Real) :
    Measure.map (harperPairPathZipCLM n)
        (harperRegressedGaussianTwoWalkMeasure
          variance residualVariance lambda) =
      Measure.pi (fun i ↦
        harperGaussianRegressionBlockLaw
          (variance i) (residualVariance i) (lambda i)) := by
  let source := harperGaussianRegressionSource variance residualVariance
  let coordinateMap := harperGaussianRegressionPairPathCLM lambda
  have hsource :
      Measure.map (harperPairPathZipCLM n) source =
        Measure.pi (fun i ↦
          (gaussianReal 0 (variance i)).prod
            (gaussianReal 0 (residualVariance i))) := by
    simpa only [source, harperGaussianRegressionSource] using
      map_harperPairPathZipCLM_gaussianSource_eq_pi_prod
        variance residualVariance
  have hcommute :
      (fun z ↦ harperPairPathZipCLM n
          (harperGaussianRegressionMap lambda z)) =
        fun z ↦ coordinateMap (harperPairPathZipCLM n z) := by
    funext z
    ext i <;> rfl
  unfold harperRegressedGaussianTwoWalkMeasure
  calc
    Measure.map (harperPairPathZipCLM n)
        (Measure.map (harperGaussianRegressionMap lambda) source) =
      Measure.map
        (fun z ↦ harperPairPathZipCLM n
          (harperGaussianRegressionMap lambda z)) source := by
        rw [Measure.map_map]
        · rfl
        · exact (harperPairPathZipCLM n).measurable
        · exact measurable_harperGaussianRegressionMap lambda
    _ = Measure.map (fun z ↦ coordinateMap (harperPairPathZipCLM n z))
          source := by rw [hcommute]
    _ = Measure.map coordinateMap
          (Measure.map (harperPairPathZipCLM n) source) := by
        rw [Measure.map_map]
        · rfl
        · exact coordinateMap.measurable
        · exact (harperPairPathZipCLM n).measurable
    _ = Measure.map coordinateMap
          (Measure.pi (fun i ↦
            (gaussianReal 0 (variance i)).prod
              (gaussianReal 0 (residualVariance i)))) := by rw [hsource]
    _ = Measure.pi (fun i ↦
          Measure.map (harperGaussianRegressionBlockMap (lambda i))
            ((gaussianReal 0 (variance i)).prod
              (gaussianReal 0 (residualVariance i)))) := by
        exact (Measure.pi_map_pi
            (μ := fun i ↦
              (gaussianReal 0 (variance i)).prod
                (gaussianReal 0 (residualVariance i)))
            (f := fun i ↦ harperGaussianRegressionBlockMap (lambda i))
            (fun i ↦
              (harperGaussianRegressionBlockMap
                (lambda i)).measurable.aemeasurable))
    _ = _ := by rfl


theorem harperBivariateCharacteristic_gaussianRegressionBlockLaw
    (variance residualVariance : NNReal) (lambda v w : Real) :
    harperBivariateCharacteristic
        (harperGaussianRegressionBlockLaw
          variance residualVariance lambda) (v, w) =
      Complex.exp
        (-((((v + w * lambda) ^ (2 : Nat) * (variance : Real) +
              w ^ (2 : Nat) * (residualVariance : Real)) / 2 :
                Real) : Complex)) := by
  rw [harperBivariateCharacteristic]
  unfold harperGaussianRegressionBlockLaw
  rw [charFunDual_map, charFunDual_prod]
  have hfirst :
      ((harperTwoHeightProjection v w).comp
          (harperGaussianRegressionBlockMap lambda)).comp
            (ContinuousLinearMap.inl Real Real Real) =
        InnerProductSpace.toDualMap Real Real (v + w * lambda) := by
    ext
    simp [harperTwoHeightProjection_apply, real_inner_eq_re_inner,
      RCLike.inner_apply]
  have hsecond :
      ((harperTwoHeightProjection v w).comp
          (harperGaussianRegressionBlockMap lambda)).comp
            (ContinuousLinearMap.inr Real Real Real) =
        InnerProductSpace.toDualMap Real Real w := by
    ext
    simp [harperTwoHeightProjection_apply, real_inner_eq_re_inner,
      RCLike.inner_apply]
  rw [hfirst, hsecond, ← charFun_eq_charFunDual_toDualMap,
    ← charFun_eq_charFunDual_toDualMap]
  change
    charFun (gaussianReal 0 variance) (v + w * lambda) *
      charFun (gaussianReal 0 residualVariance) w = _
  rw [charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
  congr 1
  push_cast
  ring




theorem harperTwoHeightRegressionResidualVariance_nonneg
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s : Real)
    (ha : 0 < harperTwoHeightBlockCoordinateCovariance y S t s t t) :
    0 ≤ harperTwoHeightBlockCoordinateCovariance y S t s s s -
      harperTwoHeightBlockCoordinateCovariance y S t s t s ^ (2 : Nat) /
        harperTwoHeightBlockCoordinateCovariance y S t s t t := by
  let a := harperTwoHeightBlockCoordinateCovariance y S t s t t
  let b := harperTwoHeightBlockCoordinateCovariance y S t s s s
  let q := harperTwoHeightBlockCoordinateCovariance y S t s t s
  have hproj := harperTwoHeightProjectedBlockVariance_nonneg
    y S t s q (-a)
  rw [harperTwoHeightProjectedBlockVariance_eq_coordinateCovariance] at hproj
  have hdet : 0 ≤ a * b - q ^ (2 : Nat) := by
    have hmul : 0 ≤ a * (a * b - q ^ (2 : Nat)) := by
      dsimp only [a, b, q] at hproj ⊢
      nlinarith
    nlinarith [hmul, show 0 < a by simpa only [a] using ha]
  have ha0 : harperTwoHeightBlockCoordinateCovariance y S t s t t ≠ 0 :=
    ne_of_gt ha
  have heq :
      harperTwoHeightBlockCoordinateCovariance y S t s s s -
          harperTwoHeightBlockCoordinateCovariance y S t s t s ^ (2 : Nat) /
            harperTwoHeightBlockCoordinateCovariance y S t s t t =
        (harperTwoHeightBlockCoordinateCovariance y S t s t t *
              harperTwoHeightBlockCoordinateCovariance y S t s s s -
            harperTwoHeightBlockCoordinateCovariance y S t s t s ^ (2 : Nat)) /
          harperTwoHeightBlockCoordinateCovariance y S t s t t := by
    field_simp [ha0]
  rw [heq]
  exact div_nonneg hdet ha.le


noncomputable def harperTwoHeightRegressionResidualVarianceNNReal
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s : Real)
    (ha : 0 < harperTwoHeightBlockCoordinateCovariance y S t s t t) :
    NNReal :=
  ⟨harperTwoHeightBlockCoordinateCovariance y S t s s s -
      harperTwoHeightBlockCoordinateCovariance y S t s t s ^ (2 : Nat) /
        harperTwoHeightBlockCoordinateCovariance y S t s t t,
    harperTwoHeightRegressionResidualVariance_nonneg y S t s ha⟩

@[simp] theorem coe_harperTwoHeightRegressionResidualVarianceNNReal
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s : Real)
    (ha : 0 < harperTwoHeightBlockCoordinateCovariance y S t s t t) :
    (harperTwoHeightRegressionResidualVarianceNNReal y S t s ha : Real) =
      harperTwoHeightBlockCoordinateCovariance y S t s s s -
        harperTwoHeightBlockCoordinateCovariance y S t s t s ^ (2 : Nat) /
          harperTwoHeightBlockCoordinateCovariance y S t s t t := rfl


noncomputable def harperTwoHeightRegressionCoefficient
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s : Real) : Real :=
  harperTwoHeightBlockCoordinateCovariance y S t s t s /
    harperTwoHeightBlockCoordinateCovariance y S t s t t



theorem strongDual_real_prod_eq_harperTwoHeightProjection
    (L : StrongDual Real (Real × Real)) :
    L = harperTwoHeightProjection (L (1, 0)) (L (0, 1)) := by
  apply ContinuousLinearMap.ext
  intro z
  calc
    L z = L (z.1 • ((1 : Real), (0 : Real)) +
        z.2 • ((0 : Real), (1 : Real))) := by
      congr 1
      ext <;> simp
    _ = z.1 * L (1, 0) + z.2 * L (0, 1) := by
      rw [map_add, map_smul, map_smul]
      rfl
    _ = harperTwoHeightProjection (L (1, 0)) (L (0, 1)) z := by
      rw [harperTwoHeightProjection_apply]
      ring



theorem harperTwoHeightGaussianLaw_eq_regression
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s : Real)
    (ha : 0 < harperTwoHeightBlockCoordinateCovariance y S t s t t) :
    harperTwoHeightGaussianLaw y S t s =
      harperGaussianRegressionBlockLaw
        (harperTwoHeightCoordinateVarianceNNReal y S t s t)
        (harperTwoHeightRegressionResidualVarianceNNReal y S t s ha)
        (harperTwoHeightRegressionCoefficient y S t s) := by
  apply Measure.ext_of_charFunDual
  funext L
  rw [strongDual_real_prod_eq_harperTwoHeightProjection L]
  let v := L (1, 0)
  let w := L (0, 1)
  change harperBivariateCharacteristic
      (harperTwoHeightGaussianLaw y S t s) (v, w) =
    harperBivariateCharacteristic
      (harperGaussianRegressionBlockLaw
        (harperTwoHeightCoordinateVarianceNNReal y S t s t)
        (harperTwoHeightRegressionResidualVarianceNNReal y S t s ha)
        (harperTwoHeightRegressionCoefficient y S t s)) (v, w)
  rw [harperBivariateCharacteristic_harperTwoHeightGaussianLaw,
    harperBivariateCharacteristic_gaussianRegressionBlockLaw,
    harperTwoHeightProjectedBlockVariance_eq_coordinateCovariance]
  congr 2
  simp only [coe_harperTwoHeightCoordinateVarianceNNReal,
    coe_harperTwoHeightRegressionResidualVarianceNNReal,
    harperTwoHeightRegressionCoefficient]
  have ha0 : harperTwoHeightBlockCoordinateCovariance y S t s t t ≠ 0 :=
    ne_of_gt ha
  push_cast
  field_simp [ha0]
  ring





theorem pi_harperTwoHeightGaussianLaw_eq_map_regressed
    {n y : Nat} (S : Fin n → Finset (Problem520.HarperPrimeIndex y))
    (t s : Real)
    (ha : ∀ i,
      0 < harperTwoHeightBlockCoordinateCovariance y (S i) t s t t) :
    Measure.pi (fun i ↦ harperTwoHeightGaussianLaw y (S i) t s) =
      Measure.map (harperPairPathZipCLM n)
        (harperRegressedGaussianTwoWalkMeasure
          (fun i ↦ harperTwoHeightCoordinateVarianceNNReal y (S i) t s t)
          (fun i ↦ harperTwoHeightRegressionResidualVarianceNNReal
            y (S i) t s (ha i))
          (fun i ↦ harperTwoHeightRegressionCoefficient y (S i) t s)) := by
  calc
    Measure.pi (fun i ↦ harperTwoHeightGaussianLaw y (S i) t s) =
      Measure.pi (fun i ↦
        harperGaussianRegressionBlockLaw
          (harperTwoHeightCoordinateVarianceNNReal y (S i) t s t)
          (harperTwoHeightRegressionResidualVarianceNNReal
            y (S i) t s (ha i))
          (harperTwoHeightRegressionCoefficient y (S i) t s)) := by
        congr 1
        funext i
        exact harperTwoHeightGaussianLaw_eq_regression
          y (S i) t s (ha i)
    _ = _ := (map_harperPairPathZipCLM_regressedGaussian_eq_pi
      (fun i ↦ harperTwoHeightCoordinateVarianceNNReal y (S i) t s t)
      (fun i ↦ harperTwoHeightRegressionResidualVarianceNNReal
        y (S i) t s (ha i))
      (fun i ↦ harperTwoHeightRegressionCoefficient y (S i) t s)).symm



def harperPairedLinearGuardPathEvent (n : Nat) :
    Set (Fin n → Real × Real) :=
  harperPairPathUnzipCLM n ⁻¹'
    (harperLinearGuardPathEvent n ×ˢ harperLinearGuardPathEvent n)

theorem measurableSet_harperPairedLinearGuardPathEvent (n : Nat) :
    MeasurableSet (harperPairedLinearGuardPathEvent n) := by
  exact ((measurableSet_harperLinearGuardPathEvent n).prod
    (measurableSet_harperLinearGuardPathEvent n)).preimage
      (harperPairPathUnzipCLM n).measurable




theorem pi_harperTwoHeightGaussianLaw_linearGuard_probability_le
    {n y : Nat} (hn : 0 < n)
    (S : Fin n → Finset (Problem520.HarperPrimeIndex y))
    (t s : Real)
    (ha : ∀ i,
      0 < harperTwoHeightBlockCoordinateCovariance y (S i) t s t t)
    (L : Real) (hL : 0 ≤ L)
    (hlambda : ∀ i : Fin n,
      |harperTwoHeightRegressionCoefficient y (S i) t s| ≤
        L * (1 / 2 : Real) ^ i.val)
    (hvarianceLower : ∀ i,
      (1 / 4 : NNReal) ≤
        harperTwoHeightCoordinateVarianceNNReal y (S i) t s t)
    (hvarianceUpper : ∀ i,
      harperTwoHeightCoordinateVarianceNNReal y (S i) t s t ≤
        (1 / 2 : NNReal))
    (hresidualLower : ∀ i,
      (1 / 4 : NNReal) ≤
        harperTwoHeightRegressionResidualVarianceNNReal
          y (S i) t s (ha i))
    (hresidualUpper : ∀ i,
      harperTwoHeightRegressionResidualVarianceNNReal
          y (S i) t s (ha i) ≤ (1 / 2 : NNReal)) :
    (Measure.pi (fun i ↦ harperTwoHeightGaussianLaw y (S i) t s)).real
        (harperPairedLinearGuardPathEvent n) ≤
      (12288 * (512 * L + 3)) * (n : Real)⁻¹ := by
  rw [pi_harperTwoHeightGaussianLaw_eq_map_regressed S t s ha]
  rw [map_measureReal_apply (harperPairPathZipCLM n).measurable
    (measurableSet_harperPairedLinearGuardPathEvent n)]
  have hpre :
      harperPairPathZipCLM n ⁻¹' harperPairedLinearGuardPathEvent n =
        harperLinearGuardPathEvent n ×ˢ harperLinearGuardPathEvent n := by
    ext z
    simp [harperPairedLinearGuardPathEvent]
  rw [hpre]
  exact harperRegressedGaussianTwoWalk_linearGuard_probability_le
    hn
    (fun i ↦ harperTwoHeightCoordinateVarianceNNReal y (S i) t s t)
    (fun i ↦ harperTwoHeightRegressionResidualVarianceNNReal
      y (S i) t s (ha i))
    (fun i ↦ harperTwoHeightRegressionCoefficient y (S i) t s)
    L hL hlambda hvarianceLower hvarianceUpper
      hresidualLower hresidualUpper





theorem regressionResidualVariance_quarter_half
    {a b q : Real}
    (haLower : (1 / 3 : Real) ≤ a) (haUpper : a ≤ 3 / 8)
    (hbLower : (1 / 3 : Real) ≤ b) (hbUpper : b ≤ 3 / 8)
    (hq : |q| ≤ (1 / 8 : Real)) :
    (1 / 4 : Real) ≤ b - q ^ (2 : Nat) / a ∧
      b - q ^ (2 : Nat) / a ≤ (1 / 2 : Real) := by
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) haLower
  have hq2 : q ^ (2 : Nat) ≤ (1 / 8 : Real) ^ (2 : Nat) := by
    rw [sq_le_sq]
    simpa using hq
  have hdivNonneg : 0 ≤ q ^ (2 : Nat) / a :=
    div_nonneg (sq_nonneg q) ha.le
  have hdivUpper : q ^ (2 : Nat) / a ≤ (3 / 64 : Real) := by
    rw [div_le_iff₀ ha]
    nlinarith
  constructor <;> nlinarith



theorem abs_regressionCoefficient_le_three_mul
    {a q B : Real} (ha : (1 / 3 : Real) ≤ a)
    (hB : 0 ≤ B) (hq : |q| ≤ B) :
    |q / a| ≤ 3 * B := by
  have haPos : 0 < a := lt_of_lt_of_le (by norm_num) ha
  rw [abs_div, abs_of_pos haPos, div_le_iff₀ haPos]
  nlinarith



theorem harperScheduledSquareEnvelope_le_threeHalves_geometric (j : Nat) :
    Problem520.harperScheduledSquareEnvelope j ≤
      (3 / 2 : Real) * (1 / 2 : Real) ^ j := by
  have hendpointPos :
      (0 : Real) < Problem520.harperBlockEndpoint j := by
    exact_mod_cast Problem520.harperBlockEndpoint_pos j
  have hlogPos :
      0 < Real.log (Problem520.harperBlockEndpoint j : Real) :=
    Real.log_pos (by
      exact_mod_cast lt_of_lt_of_le (by norm_num : 1 < 16)
        (Problem520.harperBlockEndpoint_ge_sixteen j))
  have hlogLe :
      Real.log (Problem520.harperBlockEndpoint j : Real) ≤
        (Problem520.harperBlockEndpoint j : Real) := by
    have h := Real.log_le_sub_one_of_pos hendpointPos
    linarith
  have hinv :
      (Problem520.harperBlockEndpoint j : Real)⁻¹ ≤
        Problem520.invLog (Problem520.harperBlockEndpoint j) := by
    unfold Problem520.invLog
    exact (inv_le_inv₀ hendpointPos hlogPos).2 hlogLe
  unfold Problem520.harperScheduledSquareEnvelope
  calc
    (3 / 2 : Real) *
        (Problem520.harperBlockEndpoint j : Real)⁻¹ ≤
      (3 / 2 : Real) *
        Problem520.invLog (Problem520.harperBlockEndpoint j) := by
          gcongr
    _ ≤ (3 / 2 : Real) * (1 / 2 : Real) ^ j := by
      gcongr
      exact Problem520.invLog_harperBlockEndpoint_le_geometric j



theorem eventually_harperScheduledThetaEnvelope_le_geometric
    {c C : Real} (hc : 0 < c) (hC : 0 ≤ C) :
    ∀ᶠ j : Nat in atTop,
      Problem520.harperScheduledThetaEnvelope c C j ≤
        (C + 1) * (1 / 2 : Real) ^ j := by
  filter_upwards
    [Problem520.eventually_harperScheduledThetaEnvelope_le_invLog_sq hc hC]
      with j hj
  have hinv := Problem520.invLog_harperBlockEndpoint_le_geometric j
  have hinv0 : 0 ≤ Problem520.invLog
      (Problem520.harperBlockEndpoint j) :=
    (Problem520.invLog_harperBlockEndpoint_pos j).le
  have hpow0 : 0 ≤ (1 / 2 : Real) ^ j := by positivity
  have hpow1 : (1 / 2 : Real) ^ j ≤ 1 := by
    exact pow_le_one₀ (by norm_num) (by norm_num)
  calc
    Problem520.harperScheduledThetaEnvelope c C j ≤
        (C + 1) * Problem520.invLog
          (Problem520.harperBlockEndpoint j) ^ (2 : Nat) := hj
    _ ≤ (C + 1) * ((1 / 2 : Real) ^ j) ^ (2 : Nat) := by
      gcongr
    _ ≤ (C + 1) * (1 / 2 : Real) ^ j := by
      have hC1 : 0 ≤ C + 1 := by linarith
      apply mul_le_mul_of_nonneg_left _ hC1
      nlinarith [sq_nonneg ((1 / 2 : Real) ^ j)]







theorem exists_harperScheduledCorrelatedGaussian_linearGuard_probability_le :
    ∃ L > 0, ∃ J : Nat,
      ∀ r n y : Nat, 0 < n →
        Problem520.harperBlockEndpoint (J + (r + 1) + n) ≤ y →
          ∀ t ∈ harperLowerVerticalBand,
            ∀ s ∈ harperLowerVerticalBand,
              (1 / 2 : Real) ^ (r + 1) < |t - s| →
                (Measure.pi (fun i : Fin n ↦
                  harperTwoHeightGaussianLaw y
                    (Problem520.harperScheduledPrimeBlock y
                      (J + (r + 1) + i.val)) t s)).real
                    (harperPairedLinearGuardPathEvent n) ≤
                  (12288 * (512 * L + 3)) * (n : Real)⁻¹ := by
  obtain ⟨c, hc, C, hC, Jcov, hcov⟩ :=
    exists_harperTwoHeightScheduledCovariance_postCoherence_geometric
  obtain ⟨Jsmall, hsmall⟩ :=
    exists_eventually_harperTwoHeightScheduledCovariance_postCoherence_small
      (by norm_num : (0 : Real) < 1 / 8)
  obtain ⟨Jvar, hvar⟩ :=
    exists_eventually_harperTwoHeightScheduledCoordinateVariance_third_threeEighths
  obtain ⟨c', hc', C', hC', Jerr, herr⟩ :=
    Problem520.exists_harperScheduledSummableBlockErrorBounds 1
  obtain ⟨Jtheta, htheta⟩ := Filter.eventually_atTop.1
    (eventually_harperScheduledThetaEnvelope_le_geometric hc hC.le)
  let J := max Jsmall (max Jcov (max Jvar (max Jerr Jtheta)))
  let K : Real := 395 + 7 * C
  let L : Real := 3 * K
  have hK : 0 < K := by
    dsimp only [K]
    nlinarith
  have hL : 0 < L := by
    dsimp only [L]
    positivity
  refine ⟨L, hL, J, ?_⟩
  intro r n y hn hy t ht s hs hsep
  let S : Fin n → Finset (Problem520.HarperPrimeIndex y) :=
    fun i ↦ Problem520.harperScheduledPrimeBlock y
      (J + (r + 1) + i.val)
  have hblock (i : Fin n) :
      let j := J + (r + 1) + i.val
      let a := harperTwoHeightBlockCoordinateCovariance y
        (Problem520.harperScheduledPrimeBlock y j) t s t t
      let b := harperTwoHeightBlockCoordinateCovariance y
        (Problem520.harperScheduledPrimeBlock y j) t s s s
      let q := harperTwoHeightBlockCoordinateCovariance y
        (Problem520.harperScheduledPrimeBlock y j) t s t s
      (1 / 3 : Real) < a ∧ a < 3 / 8 ∧
        (1 / 3 : Real) < b ∧ b < 3 / 8 ∧
          |q| ≤ K * (1 / 2 : Real) ^ i.val ∧
            |q| ≤ (1 / 8 : Real) := by
    dsimp only
    let j := J + (r + 1) + i.val
    have hjEnd : j + 1 ≤ J + (r + 1) + n := by
      dsimp only [j]
      omega
    have hyj : Problem520.harperBlockEndpoint (j + 1) ≤ y :=
      (Problem520.monotone_harperBlockEndpoint hjEnd).trans hy
    have hJcov : Jcov + (r + 1) ≤ j := by
      dsimp only [j, J]
      have : Jcov ≤ max Jsmall (max Jcov (max Jvar (max Jerr Jtheta))) :=
        (le_max_left Jcov _).trans (le_max_right Jsmall _)
      omega
    have hJsmall : Jsmall + (r + 1) ≤ j := by
      dsimp only [j, J]
      have : Jsmall ≤ max Jsmall (max Jcov (max Jvar (max Jerr Jtheta))) :=
        le_max_left _ _
      omega
    have hJvar : Jvar ≤ j := by
      dsimp only [j, J]
      have : Jvar ≤ max Jsmall (max Jcov (max Jvar (max Jerr Jtheta))) :=
        ((le_max_left Jvar _).trans (le_max_right Jcov _)).trans
          (le_max_right Jsmall _)
      omega
    have hJerr : Jerr ≤ j := by
      dsimp only [j, J]
      have : Jerr ≤ max Jsmall (max Jcov (max Jvar (max Jerr Jtheta))) :=
        (((le_max_left Jerr Jtheta).trans (le_max_right Jvar _)).trans
          (le_max_right Jcov _)).trans (le_max_right Jsmall _)
      omega
    have hJtheta : Jtheta ≤ j := by
      dsimp only [j, J]
      have : Jtheta ≤ max Jsmall (max Jcov (max Jvar (max Jerr Jtheta))) :=
        (((le_max_right Jerr Jtheta).trans (le_max_right Jvar _)).trans
          (le_max_right Jcov _)).trans (le_max_right Jsmall _)
      omega
    have hvarj := hvar j hJvar y hyj t ht s hs
    have htt := hvarj t ht
    have hss := hvarj s hs
    have hcovj := hcov r j y hJcov hyj t ht s hs hsep
    have hsmallj := (hsmall r j y hJsmall hyj t ht s hs hsep).le
    have hthetaJ := htheta j hJtheta
    have hsquareMass : Problem520.harperScheduledSquareMass y j ≤
        Problem520.harperScheduledSquareEnvelope j :=
      (herr j hJerr y hyj).2.2
    have hpDiff :
        (1 / 2 : Real) ^ (j - (r + 1)) ≤
          (1 / 2 : Real) ^ i.val := by
      apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
      dsimp only [j]
      omega
    have hpSum :
        (1 / 2 : Real) ^ (j - 1) ≤
          (1 / 2 : Real) ^ i.val := by
      apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
      dsimp only [j]
      omega
    have hpJ :
        (1 / 2 : Real) ^ j ≤ (1 / 2 : Real) ^ i.val := by
      apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
      dsimp only [j]
      omega
    have hthetaI : Problem520.harperScheduledThetaEnvelope c C j ≤
        (C + 1) * (1 / 2 : Real) ^ i.val := by
      exact hthetaJ.trans (mul_le_mul_of_nonneg_left hpJ (by linarith))
    have hsquareI : Problem520.harperScheduledSquareMass y j ≤
        (3 / 2 : Real) * (1 / 2 : Real) ^ i.val := by
      calc
        Problem520.harperScheduledSquareMass y j ≤
            Problem520.harperScheduledSquareEnvelope j := hsquareMass
        _ ≤ (3 / 2 : Real) * (1 / 2 : Real) ^ j :=
          harperScheduledSquareEnvelope_le_threeHalves_geometric j
        _ ≤ (3 / 2 : Real) * (1 / 2 : Real) ^ i.val :=
          mul_le_mul_of_nonneg_left hpJ (by norm_num)
    have hq :
        |harperTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y j) t s t s| ≤
          K * (1 / 2 : Real) ^ i.val := by
      have hp0 : 0 ≤ (1 / 2 : Real) ^ i.val := by positivity
      calc
        |harperTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y j) t s t s| ≤
          2 * (1 / 2 : Real) ^ (j - (r + 1)) +
            2 * (1 / 2 : Real) ^ (j - 1) +
            7 * Problem520.harperScheduledThetaEnvelope c C j +
            256 * Problem520.harperScheduledSquareMass y j := hcovj
        _ ≤ 2 * (1 / 2 : Real) ^ i.val +
            2 * (1 / 2 : Real) ^ i.val +
            7 * ((C + 1) * (1 / 2 : Real) ^ i.val) +
            256 * ((3 / 2 : Real) * (1 / 2 : Real) ^ i.val) :=
          (add_le_add) (add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left hpDiff (by norm_num))
            (mul_le_mul_of_nonneg_left hpSum (by norm_num)))
            (mul_le_mul_of_nonneg_left hthetaI (by norm_num)))
            (mul_le_mul_of_nonneg_left hsquareI (by norm_num))
        _ = K * (1 / 2 : Real) ^ i.val := by
          dsimp only [K]
          ring
    exact ⟨htt.1, htt.2, hss.1, hss.2, hq, hsmallj⟩
  have ha : ∀ i,
      0 < harperTwoHeightBlockCoordinateCovariance y (S i) t s t t := by
    intro i
    exact lt_trans (by norm_num) (hblock i).1
  apply pi_harperTwoHeightGaussianLaw_linearGuard_probability_le
    hn S t s ha L hL.le
  · intro i
    have hb := hblock i
    unfold harperTwoHeightRegressionCoefficient
    have hraw := abs_regressionCoefficient_le_three_mul
      hb.1.le (mul_nonneg hK.le (by positivity)) hb.2.2.2.2.1
    dsimp only [S] at hraw ⊢
    calc
      |harperTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y
              (J + (r + 1) + i.val)) t s t s /
          harperTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y
              (J + (r + 1) + i.val)) t s t t| ≤
        3 * (K * (1 / 2 : Real) ^ i.val) := hraw
      _ = L * (1 / 2 : Real) ^ i.val := by
        dsimp only [L]
        ring
  · intro i
    exact_mod_cast (show (1 / 4 : Real) ≤
      harperTwoHeightBlockCoordinateCovariance y (S i) t s t t by
        linarith [(hblock i).1])
  · intro i
    exact_mod_cast (show
      harperTwoHeightBlockCoordinateCovariance y (S i) t s t t ≤
        (1 / 2 : Real) by linarith [(hblock i).2.1])
  · intro i
    have hb := hblock i
    have hres := regressionResidualVariance_quarter_half
      hb.1.le hb.2.1.le hb.2.2.1.le hb.2.2.2.1.le
      hb.2.2.2.2.2
    exact_mod_cast hres.1
  · intro i
    have hb := hblock i
    have hqSmall :
        |harperTwoHeightBlockCoordinateCovariance y (S i) t s t s| ≤
          (1 / 8 : Real) := by
      exact hb.2.2.2.2.2
    have hres := regressionResidualVariance_quarter_half
      hb.1.le hb.2.1.le hb.2.2.1.le hb.2.2.2.1.le hqSmall
    exact_mod_cast hres.2







theorem harperGaussianRegressionBlockLaw_rectangleMass_lower
    (variance residualVariance : NNReal) (lambda a b delta : Real)
    (hvarianceLower : (1 / 4 : Real) ≤ variance)
    (hvarianceUpper : (variance : Real) ≤ 1 / 2)
    (hresidualLower : (1 / 4 : Real) ≤ residualVariance)
    (hresidualUpper : (residualVariance : Real) ≤ 1 / 2)
    (hlambda : |lambda| ≤ (3 / 8 : Real))
    (hdelta0 : 0 < delta) (hdelta1 : delta ≤ 1) :
    (delta ^ (2 : Nat) / 64) *
        Real.exp (-2 *
          ((|a| + 1) ^ (2 : Nat) +
            (|b - lambda * a + delta / 4| + 1) ^ (2 : Nat))) ≤
      (harperGaussianRegressionBlockLaw
        variance residualVariance lambda).real
          (Ioc a (a + delta) ×ˢ Ioc b (b + delta)) := by
  let source : Measure (Real × Real) :=
    (gaussianReal 0 variance).prod (gaussianReal 0 residualVariance)
  let A : Set Real := Ioc a (a + delta / 4)
  let c : Real := b - lambda * a + delta / 4
  let B : Set Real := Ioc c (c + delta / 4)
  let R : Set (Real × Real) := Ioc a (a + delta) ×ˢ Ioc b (b + delta)
  have hRmeas : MeasurableSet R := measurableSet_Ioc.prod measurableSet_Ioc
  have hmap :
      (harperGaussianRegressionBlockLaw
          variance residualVariance lambda).real R =
        source.real (harperGaussianRegressionBlockMap lambda ⁻¹' R) := by
    unfold harperGaussianRegressionBlockLaw
    exact map_measureReal_apply
      (harperGaussianRegressionBlockMap lambda).measurable hRmeas
  have hsubset : A ×ˢ B ⊆
      harperGaussianRegressionBlockMap lambda ⁻¹' R := by
    intro z hz
    have hx := hz.1
    have hw := hz.2
    have hdeltaNonneg : 0 ≤ delta := hdelta0.le
    have hu0 : 0 < z.1 - a := by linarith [hx.1]
    have hu1 : z.1 - a ≤ delta / 4 := by linarith [hx.2]
    have hlambdaU : |lambda * (z.1 - a)| ≤ 3 * delta / 32 := by
      rw [abs_mul]
      have huAbs : |z.1 - a| = z.1 - a := abs_of_pos hu0
      rw [huAbs]
      calc
        |lambda| * (z.1 - a) ≤ (3 / 8 : Real) * (delta / 4) := by
          exact mul_le_mul hlambda hu1 hu0.le (by norm_num)
        _ = 3 * delta / 32 := by ring
    have hlambdaBounds := abs_le.mp hlambdaU
    have hv0 : delta / 4 < z.2 - (b - lambda * a) := by
      dsimp only [B, c] at hw
      linarith [hw.1]
    have hv1 : z.2 - (b - lambda * a) ≤ delta / 2 := by
      dsimp only [B, c] at hw
      linarith [hw.2]
    change harperGaussianRegressionBlockMap lambda z ∈ R
    rw [harperGaussianRegressionBlockMap_apply]
    constructor
    · dsimp only [R]
      constructor <;> linarith [hx.1, hx.2]
    · dsimp only [R]
      constructor <;> nlinarith
  have hmono : source.real (A ×ˢ B) ≤
      source.real (harperGaussianRegressionBlockMap lambda ⁻¹' R) :=
    measureReal_mono hsubset
  have hA :
      ((delta / 4) / 2) * Real.exp (-2 * (|a| + 1) ^ (2 : Nat)) ≤
        (gaussianReal 0 variance).real A := by
    dsimp only [A]
    exact Problem520.gaussianReal_real_Ioc_ge_of_variance_quarter_half
      hvarianceLower hvarianceUpper (by positivity) (by linarith)
  have hB :
      ((delta / 4) / 2) * Real.exp (-2 * (|c| + 1) ^ (2 : Nat)) ≤
        (gaussianReal 0 residualVariance).real B := by
    dsimp only [B]
    exact Problem520.gaussianReal_real_Ioc_ge_of_variance_quarter_half
      hresidualLower hresidualUpper (by positivity) (by linarith)
  have hprod : source.real (A ×ˢ B) =
      (gaussianReal 0 variance).real A *
        (gaussianReal 0 residualVariance).real B := by
    simp only [source, Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
  rw [hmap]
  calc
    (delta ^ (2 : Nat) / 64) *
        Real.exp (-2 *
          ((|a| + 1) ^ (2 : Nat) +
            (|b - lambda * a + delta / 4| + 1) ^ (2 : Nat))) =
      (((delta / 4) / 2) *
          Real.exp (-2 * (|a| + 1) ^ (2 : Nat))) *
        (((delta / 4) / 2) *
          Real.exp (-2 * (|c| + 1) ^ (2 : Nat))) := by
      dsimp only [c]
      rw [show
        -2 * ((|a| + 1) ^ (2 : Nat) +
            (|b - lambda * a + delta / 4| + 1) ^ (2 : Nat)) =
          -2 * (|a| + 1) ^ (2 : Nat) +
            -2 * (|b - lambda * a + delta / 4| + 1) ^ (2 : Nat) by ring,
        Real.exp_add]
      ring
    _ ≤ (gaussianReal 0 variance).real A *
        (gaussianReal 0 residualVariance).real B := by
      exact mul_le_mul hA hB (by positivity) measureReal_nonneg
    _ = source.real (A ×ˢ B) := hprod.symm
    _ ≤ source.real (harperGaussianRegressionBlockMap lambda ⁻¹' R) := hmono

end
end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperTwoHeightCutoffSchedule.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section
















set_option maxHeartbeats 800000 in




theorem harperScheduledTwoHeightCorridorRectangleMass_le_independentGaussian_cutoff
    (y j n : Nat) (t s : Real) {a b c d : Real}
    (hn : 4 ≤ n)
    (hab : a ≤ b) (hcd : c ≤ d)
    (habWidth : b - a ≤ 65 * (n : Real))
    (hcdWidth : d - c ≤ 65 * (n : Real))
    (hfrequency :
      4 * (n : Real) ^ (6 : Nat) ≤
        Real.sqrt (Problem520.harperBlockEndpoint j : Real))
    (hendpoint :
      1048576 * (n : Real) ^ (48 : Nat) ≤
        Real.sqrt (Problem520.harperBlockEndpoint j : Real))
    (hcovariance :
      |harperTwoHeightBlockCoordinateCovariance y
          (Problem520.harperScheduledPrimeBlock y j) t s t s| ≤
        1 / (n : Real) ^ (40 : Nat)) :
    ((1 - 2 / (n : Real) ^ (4 : Nat)) ^ (2 : Nat)) ^ (2 : Nat) *
        (harperTwoHeightPrimeBlockVectorLaw y
          (Problem520.harperScheduledPrimeBlock y j) t s).real
            (Ioc a b ×ˢ Ioc c d) ≤
      (harperTwoHeightIndependentGaussianBlockLaw y
        (Problem520.harperScheduledPrimeBlock y j) t s).real
          (Ioc (a - 4 * (1 / (n : Real) ^ (2 : Nat)))
              (b + 4 * (1 / (n : Real) ^ (2 : Nat))) ×ˢ
            Ioc (c - 4 * (1 / (n : Real) ^ (2 : Nat)))
              (d + 4 * (1 / (n : Real) ^ (2 : Nat)))) +
        6 / (n : Real) ^ (4 : Nat) := by
  let N : Real := n
  have hN : 4 ≤ N := by
    dsimp only [N]
    exact_mod_cast hn
  have hNpos : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hN2pos : 0 < N ^ (2 : Nat) := pow_pos hNpos _
  have hN4pos : 0 < N ^ (4 : Nat) := pow_pos hNpos _
  have hN8pos : 0 < N ^ (8 : Nat) := pow_pos hNpos _
  have hN40pos : 0 < N ^ (40 : Nat) := pow_pos hNpos _
  have hN48pos : 0 < N ^ (48 : Nat) := pow_pos hNpos _
  have hratio : N ^ (4 : Nat) / N ^ (6 : Nat) = 1 / N ^ (2 : Nat) := by
    field_simp
  have hdelta : 1 / N ^ (2 : Nat) ≤ 1 / 16 := by
    rw [div_le_div_iff₀ hN2pos (by norm_num : (0 : Real) < 16)]
    nlinarith [sq_nonneg (N - 4)]
  have hpiInv : (2 * Real.pi)⁻¹ ≤ (1 : Real) := by
    apply inv_le_one_of_one_le₀
    linarith [Real.pi_gt_three]
  have hpiInv0 : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
  have hpiFactor : (2 * Real.pi)⁻¹ ^ (2 : Nat) ≤ (1 : Real) := by
    nlinarith [sq_nonneg ((2 * Real.pi)⁻¹ - 1)]
  have hfactorG1 :
      |(b + 3 * (1 / N ^ (2 : Nat))) -
          (a - 3 * (1 / N ^ (2 : Nat)))| ≤ 66 * N := by
    rw [abs_of_nonneg]
    · nlinarith
    · nlinarith [div_nonneg (by norm_num : (0 : Real) ≤ 1) hN2pos.le]
  have hfactorG2 :
      |(d + 3 * (1 / N ^ (2 : Nat))) -
          (c - 3 * (1 / N ^ (2 : Nat)))| ≤ 66 * N := by
    rw [abs_of_nonneg]
    · nlinarith
    · nlinarith [div_nonneg (by norm_num : (0 : Real) ≤ 1) hN2pos.le]
  have hfactorR1 :
      |(b + 1 / N ^ (2 : Nat)) -
          (a - 1 / N ^ (2 : Nat))| ≤ 66 * N := by
    rw [abs_of_nonneg]
    · nlinarith
    · nlinarith [div_nonneg (by norm_num : (0 : Real) ≤ 1) hN2pos.le]
  have hfactorR2 :
      |(d + 1 / N ^ (2 : Nat)) -
          (c - 1 / N ^ (2 : Nat))| ≤ 66 * N := by
    rw [abs_of_nonneg]
    · nlinarith
    · nlinarith [div_nonneg (by norm_num : (0 : Real) ≤ 1) hN2pos.le]
  let covariance : Real :=
    |harperTwoHeightBlockCoordinateCovariance y
      (Problem520.harperScheduledPrimeBlock y j) t s t s|
  let EG : Real :=
    (2 * Real.pi)⁻¹ ^ (2 : Nat) *
      |(b + 3 * (1 / N ^ (2 : Nat))) -
        (a - 3 * (1 / N ^ (2 : Nat)))| *
      |(d + 3 * (1 / N ^ (2 : Nat))) -
        (c - 3 * (1 / N ^ (2 : Nat)))| *
      (16 * covariance * (N ^ (6 : Nat)) ^ (4 : Nat))
  have hEG : EG ≤ 1 / N ^ (4 : Nat) := by
    have hcov : covariance ≤ 1 / N ^ (40 : Nat) := by
      simpa only [covariance, N] using hcovariance
    calc
      EG ≤ 1 * (66 * N) * (66 * N) *
          (16 * (1 / N ^ (40 : Nat)) *
            (N ^ (6 : Nat)) ^ (4 : Nat)) := by
        dsimp only [EG]
        gcongr
      _ = 69696 / N ^ (14 : Nat) := by
        field_simp
        ring
      _ ≤ 1 / N ^ (4 : Nat) := by
        have hN14pos : 0 < N ^ (14 : Nat) := pow_pos hNpos _
        have hN10 : (69696 : Real) ≤ N ^ (10 : Nat) := by
          calc
            (69696 : Real) ≤ 4 ^ (10 : Nat) := by norm_num
            _ ≤ N ^ (10 : Nat) := by gcongr
        rw [div_le_div_iff₀ hN14pos hN4pos]
        calc
          (69696 : Real) * N ^ (4 : Nat) ≤
              N ^ (10 : Nat) * N ^ (4 : Nat) := by gcongr
          _ = 1 * N ^ (14 : Nat) := by ring
  have hbasePos : 0 < 1048576 * N ^ (48 : Nat) := by positivity
  have hsqrtPos :
      0 < Real.sqrt (Problem520.harperBlockEndpoint j : Real) :=
    hbasePos.trans_le (by simpa only [N] using hendpoint)
  have hinvEndpoint :
      (Real.sqrt (Problem520.harperBlockEndpoint j : Real))⁻¹ ≤
        (1048576 * N ^ (48 : Nat))⁻¹ := by
    rw [inv_le_inv₀ hsqrtPos hbasePos]
    simpa only [N] using hendpoint
  have hpow30 : N ^ (30 : Nat) ≤ N ^ (36 : Nat) := by
    calc
      N ^ (30 : Nat) = N ^ (30 : Nat) * 1 := by ring
      _ ≤ N ^ (30 : Nat) * N ^ (6 : Nat) := by
        gcongr
        exact one_le_pow₀ hN1
      _ = N ^ (36 : Nat) := by ring
  have hpoly :
      512 * (N ^ (6 : Nat)) ^ (5 : Nat) +
          128 * (N ^ (6 : Nat)) ^ (6 : Nat) ≤
        640 * N ^ (36 : Nat) := by
    calc
      _ = 512 * N ^ (30 : Nat) + 128 * N ^ (36 : Nat) := by ring
      _ ≤ 512 * N ^ (36 : Nat) + 128 * N ^ (36 : Nat) := by gcongr
      _ = 640 * N ^ (36 : Nat) := by ring
  let ER : Real :=
    (2 * Real.pi)⁻¹ ^ (2 : Nat) *
      |(b + 1 / N ^ (2 : Nat)) - (a - 1 / N ^ (2 : Nat))| *
      |(d + 1 / N ^ (2 : Nat)) - (c - 1 / N ^ (2 : Nat))| *
      (Real.sqrt (Problem520.harperBlockEndpoint j : Real))⁻¹ *
        (512 * (N ^ (6 : Nat)) ^ (5 : Nat) +
          128 * (N ^ (6 : Nat)) ^ (6 : Nat))
  have hER : ER ≤ 1 / N ^ (4 : Nat) := by
    calc
      ER ≤ 1 * (66 * N) * (66 * N) *
          (1048576 * N ^ (48 : Nat))⁻¹ *
          (640 * N ^ (36 : Nat)) := by
        dsimp only [ER]
        gcongr
      _ = (5445 / 2048 : Real) / N ^ (10 : Nat) := by
        field_simp
        ring
      _ ≤ 1 / N ^ (4 : Nat) := by
        have hN10pos : 0 < N ^ (10 : Nat) := pow_pos hNpos _
        rw [div_le_div_iff₀ hN10pos hN4pos]
        have hsmall : (5445 / 2048 : Real) ≤ N ^ (6 : Nat) := by
          calc
            (5445 / 2048 : Real) ≤ 4 ^ (6 : Nat) := by norm_num
            _ ≤ N ^ (6 : Nat) := by gcongr
        calc
          (5445 / 2048 : Real) * N ^ (4 : Nat) ≤
              N ^ (6 : Nat) * N ^ (4 : Nat) :=
            mul_le_mul_of_nonneg_right hsmall hN4pos.le
          _ = 1 * N ^ (10 : Nat) := by ring
  let beta : Real := (1 - 2 / N ^ (4 : Nat)) ^ (2 : Nat)
  have hN4geTwo : (2 : Real) ≤ N ^ (4 : Nat) := by
    calc
      (2 : Real) ≤ 4 := by norm_num
      _ ≤ N := hN
      _ = N * 1 := by ring
      _ ≤ N * N ^ (3 : Nat) := by
        gcongr
        exact one_le_pow₀ hN1
      _ = N ^ (4 : Nat) := by ring
  have hTwoDiv : 2 / N ^ (4 : Nat) ≤ 1 := by
    rw [div_le_one hN4pos]
    exact hN4geTwo
  have hbeta0 : 0 ≤ beta := by dsimp only [beta]; positivity
  have hbeta1 : beta ≤ 1 := by
    dsimp only [beta]
    apply pow_le_one₀
    · exact sub_nonneg.mpr hTwoDiv
    · exact sub_le_self 1 (by positivity)
  have hlocal :=
    harperScheduledTwoHeightRectangleMass_le_independentGaussian_explicit
      y j t s (N ^ (6 : Nat)) (N ^ (4 : Nat)) hab hcd
        (pow_pos hNpos _)
        hN4geTwo
        (by simpa only [N] using hfrequency)
  rw [hratio] at hlocal
  change beta ^ (2 : Nat) *
      (harperTwoHeightPrimeBlockVectorLaw y
        (Problem520.harperScheduledPrimeBlock y j) t s).real
          (Ioc a b ×ˢ Ioc c d) ≤ _
  calc
    _ ≤ (harperTwoHeightIndependentGaussianBlockLaw y
          (Problem520.harperScheduledPrimeBlock y j) t s).real
            (Ioc (a - 4 * (1 / N ^ (2 : Nat)))
                (b + 4 * (1 / N ^ (2 : Nat))) ×ˢ
              Ioc (c - 4 * (1 / N ^ (2 : Nat)))
                (d + 4 * (1 / N ^ (2 : Nat)))) +
          2 / N ^ (4 : Nat) + EG +
          beta * (2 / N ^ (4 : Nat) + ER) := by
      simpa only [beta, EG, ER, covariance] using hlocal
    _ ≤ (harperTwoHeightIndependentGaussianBlockLaw y
          (Problem520.harperScheduledPrimeBlock y j) t s).real
            (Ioc (a - 4 * (1 / N ^ (2 : Nat)))
                (b + 4 * (1 / N ^ (2 : Nat))) ×ˢ
              Ioc (c - 4 * (1 / N ^ (2 : Nat)))
                (d + 4 * (1 / N ^ (2 : Nat)))) +
          6 / N ^ (4 : Nat) := by
      have hinner :
          2 / N ^ (4 : Nat) + ER ≤ 3 / N ^ (4 : Nat) := by
        calc
          2 / N ^ (4 : Nat) + ER ≤
              2 / N ^ (4 : Nat) + 1 / N ^ (4 : Nat) :=
            (add_le_add) le_rfl hER
          _ = 3 / N ^ (4 : Nat) := by ring
      have hbetaTerm :
          beta * (2 / N ^ (4 : Nat) + ER) ≤
            3 / N ^ (4 : Nat) := by
        calc
          beta * (2 / N ^ (4 : Nat) + ER) ≤
              beta * (3 / N ^ (4 : Nat)) :=
            mul_le_mul_of_nonneg_left hinner hbeta0
          _ ≤ 1 * (3 / N ^ (4 : Nat)) :=
            mul_le_mul_of_nonneg_right hbeta1 (by positivity)
          _ = 3 / N ^ (4 : Nat) := by ring
      have htotal :
          2 / N ^ (4 : Nat) + EG +
              beta * (2 / N ^ (4 : Nat) + ER) ≤
            6 / N ^ (4 : Nat) := by
        calc
          2 / N ^ (4 : Nat) + EG +
              beta * (2 / N ^ (4 : Nat) + ER) ≤
            2 / N ^ (4 : Nat) + 1 / N ^ (4 : Nat) +
              3 / N ^ (4 : Nat) := add_le_add (add_le_add le_rfl hEG)
                hbetaTerm
          _ = 6 / N ^ (4 : Nat) := by ring
      convert add_le_add le_rfl htotal using 1 <;> ring
    _ = _ := by rfl



theorem harperTwoHeightCutoff_totalExpansion_le
    {m n : Nat} (hn : 1 ≤ n) (hm : m ≤ n) :
    (m : Real) * (4 / (n : Real) ^ (2 : Nat)) ≤ 4 / (n : Real) := by
  have hNpos : 0 < (n : Real) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hmReal : (m : Real) ≤ (n : Real) := by exact_mod_cast hm
  calc
    (m : Real) * (4 / (n : Real) ^ (2 : Nat)) ≤
        (n : Real) * (4 / (n : Real) ^ (2 : Nat)) := by
      gcongr
    _ = 4 / (n : Real) := by
      field_simp



theorem harperTwoHeightCutoff_totalError_le
    {m n : Nat} (hn : 1 ≤ n) (hm : m ≤ n) :
    (m : Real) * (6 / (n : Real) ^ (4 : Nat)) ≤
      6 / (n : Real) ^ (3 : Nat) := by
  have hNpos : 0 < (n : Real) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hmReal : (m : Real) ≤ (n : Real) := by exact_mod_cast hm
  calc
    (m : Real) * (6 / (n : Real) ^ (4 : Nat)) ≤
        (n : Real) * (6 / (n : Real) ^ (4 : Nat)) := by
      gcongr
    _ = 6 / (n : Real) ^ (3 : Nat) := by
      field_simp



theorem one_sub_eight_div_cube_le_harperTwoHeightCutoff_retention
    {m n : Nat} (hn : 2 ≤ n) (hm : m ≤ n) :
    1 - 8 / (n : Real) ^ (3 : Nat) ≤
      (((1 - 2 / (n : Real) ^ (4 : Nat)) ^ (2 : Nat)) ^ (2 : Nat)) ^ m := by
  let N : Real := n
  have hN : 2 ≤ N := by
    dsimp only [N]
    exact_mod_cast hn
  have hNpos : 0 < N := by linarith
  have hmReal : (m : Real) ≤ N := by
    dsimp only [N]
    exact_mod_cast hm
  have hbudget :
      (m : Real) * (8 / N ^ (4 : Nat)) ≤ 8 / N ^ (3 : Nat) := by
    calc
      (m : Real) * (8 / N ^ (4 : Nat)) ≤
          N * (8 / N ^ (4 : Nat)) := by gcongr
      _ = 8 / N ^ (3 : Nat) := by
        field_simp
  have hq : 2 / N ^ (4 : Nat) ≤ 2 := by
    have hpow : (1 : Real) ≤ N ^ (4 : Nat) := one_le_pow₀ (by linarith)
    rw [div_le_iff₀ (pow_pos hNpos (4 : Nat))]
    nlinarith
  have hbern := one_add_mul_le_pow
    (a := -(2 / N ^ (4 : Nat))) (by linarith) (4 * m)
  calc
    1 - 8 / N ^ (3 : Nat) ≤
        1 - (m : Real) * (8 / N ^ (4 : Nat)) := by linarith
    _ = 1 + ((4 * m : Nat) : Real) * (-(2 / N ^ (4 : Nat))) := by
      push_cast
      ring
    _ ≤ (1 - 2 / N ^ (4 : Nat)) ^ (4 * m) := by
      rw [sub_eq_add_neg]
      exact hbern
    _ = (((1 - 2 / N ^ (4 : Nat)) ^ (2 : Nat)) ^ (2 : Nat)) ^ m := by
      rw [← pow_mul, ← pow_mul]
      congr 1
      omega





theorem exists_harperTwoHeightCorridorCutoffBlockHypotheses
    {n : Nat} (hn : 4 ≤ n) :
    ∃ J : Nat, ∀ r j y : Nat, J + (r + 1) ≤ j →
      Problem520.harperBlockEndpoint (j + 1) ≤ y →
        ∀ t ∈ harperLowerVerticalBand,
          ∀ s ∈ harperLowerVerticalBand,
            (1 / 2 : Real) ^ (r + 1) < |t - s| →
              4 * (n : Real) ^ (6 : Nat) ≤
                  Real.sqrt (Problem520.harperBlockEndpoint j : Real) ∧
                1048576 * (n : Real) ^ (48 : Nat) ≤
                  Real.sqrt (Problem520.harperBlockEndpoint j : Real) ∧
                |harperTwoHeightBlockCoordinateCovariance y
                    (Problem520.harperScheduledPrimeBlock y j) t s t s| ≤
                  1 / (n : Real) ^ (40 : Nat) := by
  have hN : (4 : Real) ≤ n := by exact_mod_cast hn
  have hNpos : (0 : Real) < n := by linarith
  have hsmall : 0 < 1 / (n : Real) ^ (40 : Nat) := by positivity
  obtain ⟨Jcov, hcov⟩ :=
    exists_eventually_harperTwoHeightScheduledCovariance_postCoherence_small
      hsmall
  have hend : Tendsto
      (fun j : Nat ↦ (Problem520.harperBlockEndpoint j : Real))
      atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      Problem520.strictMono_harperBlockEndpoint.tendsto_atTop
  have hsqrt : Tendsto
      (fun j : Nat ↦ Real.sqrt
        (Problem520.harperBlockEndpoint j : Real)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hend
  have hendEventually : ∀ᶠ j : Nat in atTop,
      1048576 * (n : Real) ^ (48 : Nat) ≤
        Real.sqrt (Problem520.harperBlockEndpoint j : Real) :=
    hsqrt.eventually_ge_atTop _
  obtain ⟨Jend, hJend⟩ := Filter.eventually_atTop.1 hendEventually
  let J := max Jcov Jend
  refine ⟨J, ?_⟩
  intro r j y hj hy t ht s hs hsep
  have hjCov : Jcov + (r + 1) ≤ j := by
    have : Jcov ≤ J := le_max_left _ _
    omega
  have hjEnd : Jend ≤ j := by
    have : Jend ≤ J := le_max_right _ _
    omega
  have hlarge := hJend j hjEnd
  have hN42 : (1 : Real) ≤ (n : Real) ^ (42 : Nat) :=
    one_le_pow₀ (by linarith)
  have hfrequencyToLarge :
      4 * (n : Real) ^ (6 : Nat) ≤
        1048576 * (n : Real) ^ (48 : Nat) := by
    calc
      4 * (n : Real) ^ (6 : Nat) ≤
          1048576 * (n : Real) ^ (6 : Nat) :=
            mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 1048576)
              (pow_nonneg hNpos.le 6)
      _ = 1048576 * ((n : Real) ^ (6 : Nat) * 1) := by ring
      _ ≤ 1048576 * ((n : Real) ^ (6 : Nat) *
          (n : Real) ^ (42 : Nat)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hN42 (pow_nonneg hNpos.le 6))
              (by norm_num)
      _ = 1048576 * (n : Real) ^ (48 : Nat) := by ring
  refine ⟨hfrequencyToLarge.trans hlarge, hlarge, ?_⟩
  exact (hcov r j y hjCov hy t ht s hs hsep).le



end

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceMixedCutoffs.lean.
section

open Finset Set MeasureTheory
open scoped BigOperators

namespace Erdos.Problem1144












end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceMesh.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace Erdos.Problem1144



noncomputable def candidateCovarianceMeshPoint (j : ℕ) (t : ℝ) : ℝ :=
  Problem520.harperVerticalMeshPoint
    (Real.log (Problem520.harperBlockEndpoint j : ℝ))⁻¹ 0 t


noncomputable def candidateCovarianceMeshGrid (j : ℕ) (M : ℝ) : Finset ℝ :=
  Problem520.harperVerticalMeshGridOn
    (Real.log (Problem520.harperBlockEndpoint j : ℝ))⁻¹ 0 M



def candidateCovarianceMeshEvent (start N : ℕ) (t W : ℝ) : Set Problem520.Omega :=
  {ω | ∀ j : Fin (N + 1), Real.sqrt (Problem520.harperEulerDensity
    (Problem520.harperBlockEndpoint (start + j.val)) ω
      (candidateCovarianceMeshPoint (start + j.val) t)) ≤
    Real.log (Problem520.harperBlockEndpoint (start + j.val) : ℝ) * W ^ 5}


def candidateCovarianceCommonMeshEvent (start N : ℕ) (M W : ℝ) : Set Problem520.Omega :=
  {ω | ∀ j : Fin (N + 1), ∀ u ∈ candidateCovarianceMeshGrid (start + j.val) M,
    Real.sqrt (Problem520.harperEulerDensity
      (Problem520.harperBlockEndpoint (start + j.val)) ω u) ≤
    Real.log (Problem520.harperBlockEndpoint (start + j.val) : ℝ) * W ^ 5}

theorem candidate_covarianceMeshPoint_close (j : ℕ) (t : ℝ) :
    |t - candidateCovarianceMeshPoint j t| ≤
      (Real.log (Problem520.harperBlockEndpoint j : ℝ))⁻¹ := by
  have hlog : 0 < Real.log (Problem520.harperBlockEndpoint j : ℝ) :=
    lt_of_lt_of_le zero_lt_one (Problem520.one_le_log_harperBlockEndpoint j)
  simpa only [candidateCovarianceMeshPoint, Problem520.harperVerticalMeshSpacing,
    pow_zero, Nat.cast_one, one_mul] using
    (Problem520.abs_sub_harperVerticalMeshPoint_lt_spacing (inv_pos.mpr hlog) 0 t).le

theorem candidate_covarianceCommonMesh_subset (start N : ℕ) (M W t : ℝ)
    (ht : |t| ≤ M) :
    candidateCovarianceCommonMeshEvent start N M W ⊆ candidateCovarianceMeshEvent start N t W := by
  intro ω hω j
  apply hω j
  exact Problem520.harperVerticalMeshPoint_mem_gridOn_of_abs_le
    (by have := Problem520.one_le_log_harperBlockEndpoint (start + j.val); positivity) 0 ht

theorem candidate_measurableSet_covarianceCommonMesh (start N : ℕ) (M W : ℝ) :
    MeasurableSet (candidateCovarianceCommonMeshEvent start N M W) := by
  rw [show candidateCovarianceCommonMeshEvent start N M W =
    ⋂ j : Fin (N + 1), ⋂ u : candidateCovarianceMeshGrid (start + j.val) M,
      {ω | Real.sqrt (Problem520.harperEulerDensity
        (Problem520.harperBlockEndpoint (start + j.val)) ω u.val) ≤
        Real.log (Problem520.harperBlockEndpoint (start + j.val) : ℝ) * W ^ 5} by
      ext ω
      simp [candidateCovarianceCommonMeshEvent]]
  refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun u => ?_
  exact measurableSet_le (Problem520.stronglyMeasurable_harperEulerDensity _ _).measurable.sqrt measurable_const

theorem candidate_measurable_covarianceMeshPoint (j : ℕ) : Measurable (candidateCovarianceMeshPoint j) := by
  unfold candidateCovarianceMeshPoint Problem520.harperVerticalMeshPoint Problem520.harperRoundDown
  fun_prop

theorem candidate_measurableSet_covarianceMesh_joint (start N : ℕ) (W : ℝ) :
    MeasurableSet {z : ℝ × Problem520.Omega | z.2 ∈ candidateCovarianceMeshEvent start N z.1 W} := by
  rw [show {z : ℝ × Problem520.Omega | z.2 ∈ candidateCovarianceMeshEvent start N z.1 W} =
      ⋂ j : Fin (N + 1), {z : ℝ × Problem520.Omega |
        Real.sqrt (Problem520.harperEulerDensity
          (Problem520.harperBlockEndpoint (start + j.val)) z.2
          (candidateCovarianceMeshPoint (start + j.val) z.1)) ≤
        Real.log (Problem520.harperBlockEndpoint (start + j.val) : ℝ) * W ^ 5} by
      ext z
      simp [candidateCovarianceMeshEvent]]
  apply MeasurableSet.iInter
  intro j
  have hp : Measurable (fun z : ℝ × Problem520.Omega =>
      (candidateCovarianceMeshPoint (start + j.val) z.1, z.2)) :=
    (((candidate_measurable_covarianceMeshPoint (start + j.val)).comp
      (measurable_fst : Measurable (Prod.fst : ℝ × Problem520.Omega → ℝ))).prodMk measurable_snd)
  have hm := (Problem520.measurable_harperEulerDensity_joint
    (Problem520.harperBlockEndpoint (start + j.val))).comp hp
  exact measurableSet_le hm.sqrt measurable_const

private theorem modulus_tail_le (y : ℕ) (t : ℝ) {U : ℝ} (hU : 0 < U) :
    Problem520.μ.real {ω | U < Real.sqrt (Problem520.harperEulerDensity y ω t)} ≤
      Problem520.primeEnergyNormalizer y / U ^ 2 := by
  have hsub : {ω | U < Real.sqrt (Problem520.harperEulerDensity y ω t)} ⊆
      {ω | U ^ 2 ≤ Problem520.harperEulerDensity y ω t} := by
    intro ω hω
    have hs := Real.sq_sqrt (Problem520.harperEulerDensity_nonneg y ω t)
    have hp := Real.sqrt_nonneg (Problem520.harperEulerDensity y ω t)
    change U < Real.sqrt (Problem520.harperEulerDensity y ω t) at hω
    change U ^ 2 ≤ Problem520.harperEulerDensity y ω t
    nlinarith
  have hm := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω => Problem520.harperEulerDensity_nonneg y ω t)
    (Problem520.integrable_harperEulerDensity y t) (U ^ 2)
  rw [Problem520.integral_harperEulerDensity] at hm
  exact (measureReal_mono hsub).trans ((le_div_iff₀ (by positivity)).mpr (by nlinarith [hm]))



theorem candidate_exists_covarianceCommonMesh_failure_le :
    ∃ C > 0, ∀ start N : ℕ, ∀ M W : ℝ, 0 ≤ M → 0 < W →
      Problem520.μ.real (candidateCovarianceCommonMeshEvent start N M W)ᶜ ≤
        C * (2 * M + 3) * (N + 1 : ℕ) / W ^ 10 := by
  let C := Real.exp (1 - Real.log (Real.log 2) + 2 * (Real.log 4 + 4) / Real.log 2)
  refine ⟨C, Real.exp_pos _, ?_⟩
  intro start N M W hM hW
  let B : Fin (N + 1) → ℕ := fun j => Problem520.harperBlockEndpoint (start + j.val)
  let bad : Fin (N + 1) → ℝ → Set Problem520.Omega := fun j u =>
    {ω | Real.log (B j : ℝ) * W ^ 5 < Real.sqrt (Problem520.harperEulerDensity (B j) ω u)}
  have heq : (candidateCovarianceCommonMeshEvent start N M W)ᶜ =
      ⋃ j : Fin (N + 1), ⋃ u ∈ candidateCovarianceMeshGrid (start + j.val) M, bad j u := by
    ext ω
    simp [candidateCovarianceCommonMeshEvent, bad, B, not_forall, not_le]
  rw [heq]
  have hlocal (j : Fin (N + 1)) :
      Problem520.μ.real (⋃ u ∈ candidateCovarianceMeshGrid (start + j.val) M, bad j u) ≤
        C * (2 * M + 3) / W ^ 10 := by
    let L := Real.log (B j : ℝ)
    have hL : 1 ≤ L := Problem520.one_le_log_harperBlockEndpoint _
    have hLp : 0 < L := by linarith
    have hB : 2 ≤ B j := by
      dsimp only [B]
      have := Problem520.harperBlockEndpoint_ge_sixteen (start + j.val)
      omega
    have hc := Problem520.card_harperVerticalMeshGridOn_le L⁻¹ 0 M
    have hceil := (Nat.ceil_lt_add_one (show 0 ≤ M * L by positivity)).le
    have hcard : (candidateCovarianceMeshGrid (start + j.val) M).card ≤ 2 * ⌈M * L⌉₊ + 1 := by
      simpa only [candidateCovarianceMeshGrid, Problem520.harperVerticalMeshSpacing,
        pow_zero, Nat.cast_one, one_mul, div_inv_eq_mul, L, B] using hc
    have hcardR : ((candidateCovarianceMeshGrid (start + j.val) M).card : ℝ) ≤ (2 * M + 3) * L := by
      have hh : ((candidateCovarianceMeshGrid (start + j.val) M).card : ℝ) ≤
          2 * (⌈M * L⌉₊ : ℝ) + 1 := by exact_mod_cast hcard
      nlinarith
    calc
      _ ≤ ∑ u ∈ candidateCovarianceMeshGrid (start + j.val) M, Problem520.μ.real (bad j u) :=
        measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _u ∈ candidateCovarianceMeshGrid (start + j.val) M, C / (L * W ^ 10) := by
        apply Finset.sum_le_sum
        intro u hu
        have ht := modulus_tail_le (B j) u (mul_pos hLp (pow_pos hW 5))
        have hnormal := Problem520.primeEnergyNormalizer_le_mertensConstant_mul_log hB
        change Problem520.μ.real (bad j u) ≤ _
        apply ht.trans
        calc
          _ ≤ (C * L) / (L * W ^ 5) ^ 2 := div_le_div_of_nonneg_right hnormal (by positivity)
          _ = _ := by field_simp
      _ = ((candidateCovarianceMeshGrid (start + j.val) M).card : ℝ) * (C / (L * W ^ 10)) := by simp
      _ ≤ ((2 * M + 3) * L) * (C / (L * W ^ 10)) :=
        mul_le_mul_of_nonneg_right hcardR (by dsimp only [C]; positivity)
      _ = _ := by field_simp
  calc
    _ ≤ ∑ j : Fin (N + 1), Problem520.μ.real
        (⋃ u ∈ candidateCovarianceMeshGrid (start + j.val) M, bad j u) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _j : Fin (N + 1), C * (2 * M + 3) / W ^ 10 := Finset.sum_le_sum fun j _ => hlocal j
    _ = _ := by simp; ring

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceTerminalEuler.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace Erdos.Problem1144

noncomputable section


def candidateEulerTerminalDeletionPrefactor (C x r : ℝ) : ℝ :=
  Real.exp 2 * 8192 * (x + C + 4) * (r + 2 * C + 6) * (r + 2 * C + 4)

theorem candidate_eulerTerminalDeletionPrefactor_nonneg {C x r : ℝ}
    (hC : 0 ≤ C) (hx : 0 ≤ x) (hr : 0 ≤ r) :
    0 ≤ candidateEulerTerminalDeletionPrefactor C x r := by
  unfold candidateEulerTerminalDeletionPrefactor
  positivity

theorem candidate_eulerTerminalDeletionPrefactor_mono {C D x r : ℝ}
    (hC : 0 ≤ C) (hCD : C ≤ D) (hx : 0 ≤ x) (hr : 0 ≤ r) :
    candidateEulerTerminalDeletionPrefactor C x r ≤ candidateEulerTerminalDeletionPrefactor D x r := by
  have hD : 0 ≤ D := hC.trans hCD
  unfold candidateEulerTerminalDeletionPrefactor
  gcongr

private theorem euler_internalBarrier_subset
    (y start N j : ℕ) (t x r C : ℝ)
    (hclose : ∀ η : Problem520.HarperPrimeCube y, ∀ k : Fin N,
      |candidateEulerPrefixLog y start (k.val + 1) t η -
        Problem520.harperPathPartialSum
          (Problem520.harperScheduledCenteredBlockVectorVarying y start N t (fun _ => t) η) k| ≤ C) :
    ∃ lower : Fin N → ℝ,
      (∀ k, k.val + 1 = j → (x + C) - (r + 2 * C) ≤ lower k) ∧
      candidateEulerInternalBarrierEvent y start N j t x r ⊆
        (Problem520.harperScheduledCenteredBlockVectorVarying y start N t (fun _ => t)) ⁻¹'
          Problem520.harperPartialSumBarrierSet lower (fun _ => x + C) := by
  classical
  let path := Problem520.harperScheduledCenteredBlockVectorVarying y start N t (fun _ => t)
  let L : Fin N → ℝ := fun k =>
    -∑ η : Problem520.HarperPrimeCube y, |Problem520.harperPathPartialSum (path η) k|
  let lower : Fin N → ℝ := fun k => if k.val + 1 = j then x - r - C else L k
  refine ⟨lower, ?_, ?_⟩
  · intro k hk
    dsimp [lower]
    rw [if_pos hk]
    linarith
  · intro η hη
    apply Problem520.mem_harperPartialSumBarrierSet.mpr
    intro k
    have hc := abs_le.mp (hclose η k)
    have hu := hη.1 k
    refine ⟨?_, by linarith [hc.1]⟩
    dsimp [lower]
    split_ifs with hk
    · have hl := hη.2
      rw [hk] at hc
      linarith [hc.2]
    · have habs : |Problem520.harperPathPartialSum (path η) k| ≤
          ∑ ζ : Problem520.HarperPrimeCube y, |Problem520.harperPathPartialSum (path ζ) k| :=
        Finset.single_le_sum (f := fun ζ : Problem520.HarperPrimeCube y =>
          |Problem520.harperPathPartialSum (path ζ) k|)
          (fun ζ _ => abs_nonneg _) (Finset.mem_univ η)
      dsimp [L]
      exact (neg_le_neg habs).trans (neg_abs_le _)


theorem candidate_exists_growingHeight_euler_terminalBarrier_probability_le :
    ∃ C ≥ 0, ∃ J : ℕ, ∀ start M : ℕ, J ≤ start →
      (M : ℝ) ≤ candidateCovarianceHeightWindow start →
      ∀ n : ℕ, 3 ≤ n → ∀ y : ℕ,
      Problem520.harperBlockEndpoint (start + n) ≤ y →
      ∀ t : ℝ, 1 ≤ |t| → |t| ≤ M → ∀ x r : ℝ, 0 ≤ x → 0 ≤ r →
      (Problem520.harperTiltedCubeLaw y t).real
        (candidateEulerInternalBarrierEvent y start n n t x r) ≤
      candidateEulerTerminalDeletionPrefactor C x r /
        (Real.sqrt ((n / 3 : ℕ) : ℝ)) ^ 3 +
          64 * (1 / 2 : ℝ) ^ start := by
  obtain ⟨C, hC, Jc, hc⟩ := candidate_exists_growingHeight_eulerPrefixLog_centered_close
  obtain ⟨Jp, hp⟩ := candidate_exists_growingHeight_tilted_terminalBarrier_probability_le_all_lengths
  refine ⟨C, hC, max Jc Jp, ?_⟩
  intro start M hstart hM n hn y hy t htlo hthi x r hx hr
  obtain ⟨lower, hlower, hsubset⟩ := euler_internalBarrier_subset y start n n t x r C
    (hc start n M y (by omega) hM hy t htlo hthi)
  have h := hp start M (by omega) hM n hn y hy t htlo hthi (fun _ => t)
    (by intro i; simp) (x + C) (r + 2 * C) (by positivity) (by positivity)
    lower (fun _ => x + C) (fun _ => le_rfl) hlower
  refine (measureReal_mono hsubset).trans ?_
  convert h using 1 <;> unfold candidateEulerTerminalDeletionPrefactor <;> ring


theorem candidate_exists_centralBand_euler_terminalBarrier_probability_le :
    ∃ C ≥ 0, ∃ J : ℕ, ∀ d start : ℕ, J + d ≤ start →
      ∀ n : ℕ, 3 ≤ n → ∀ y : ℕ,
      Problem520.harperBlockEndpoint (start + n) ≤ y →
      ∀ t : ℝ, (1 / 2 : ℝ) ^ (d + 1) < |t| → |t| ≤ (1 / 2 : ℝ) ^ d →
      ∀ x r : ℝ, 0 ≤ x → 0 ≤ r →
      (Problem520.harperTiltedCubeLaw y t).real
        (candidateEulerInternalBarrierEvent y start n n t x r) ≤
      candidateEulerTerminalDeletionPrefactor C x r /
        (Real.sqrt ((n / 3 : ℕ) : ℝ)) ^ 3 +
          64 * (1 / 2 : ℝ) ^ start := by
  obtain ⟨C, hC, Jc, _, hc⟩ := candidate_exists_eulerPrefixLog_centered_close
  obtain ⟨Jp, hp⟩ := candidate_exists_centralBand_tilted_terminalBarrier_probability_le_all_lengths
  refine ⟨C, hC, max Jc Jp, ?_⟩
  intro d start hstart n hn y hy t htlo hthi x r hx hr
  obtain ⟨lower, hlower, hsubset⟩ := euler_internalBarrier_subset
    y start n n t x r C (hc d start n y (by omega) hy t htlo hthi)
  have h := hp d start (by omega) n hn y hy t htlo hthi (fun _ => t)
    (by intro i; simp) (x + C) (r + 2 * C) (by positivity) (by positivity)
    lower (fun _ => x + C) (fun _ => le_rfl) hlower
  refine (measureReal_mono hsubset).trans ?_
  convert h using 1 <;> unfold candidateEulerTerminalDeletionPrefactor <;> ring




end

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperBivariateRelativeCell.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology

namespace Erdos
namespace Problem1144










private theorem eventually_const_mul_pow_le_exp_quarter_nat_bivariate
    (A : Real) (d : Nat) :
    ∀ᶠ j : Nat in atTop,
      A * (j : Real) ^ d ≤ Real.exp ((j : Real) / 4) := by
  have ht : Tendsto
      (fun x : Real ↦ Real.exp ((1 / 4 : Real) * x) / x ^ (d : Real))
      atTop atTop :=
    tendsto_exp_mul_div_rpow_atTop (d : Real) (1 / 4 : Real) (by norm_num)
  have htNat := ht.comp tendsto_natCast_atTop_atTop
  filter_upwards [htNat.eventually (eventually_ge_atTop A),
      eventually_ge_atTop (1 : Nat)] with j hj hjOne
  have hjPos : (0 : Real) < j := by positivity
  have hden : 0 < (j : Real) ^ d := by positivity
  change A ≤ Real.exp ((1 / 4 : Real) * (j : Real)) /
    (j : Real) ^ (d : Real) at hj
  rw [Real.rpow_natCast] at hj
  rw [le_div_iff₀ hden] at hj
  calc
    A * (j : Real) ^ d ≤ Real.exp ((1 / 4 : Real) * (j : Real)) := hj
    _ = Real.exp ((j : Real) / 4) := by
      congr 1
      ring




theorem eventually_harperScheduledBivariateFejerTail_le_relativeGaussianMass :
    ∀ᶠ j : Nat in atTop, ∀ lambda a b : Real,
      |lambda| ≤ (3 / 8 : Real) →
        |a| + |b| + 3 ≤
            (1 / 16 : Real) * Real.sqrt (((2 ^ j : Nat) : Real)) →
          2 / Real.sqrt
              (Problem520.harperScheduledStrongComparisonFrequency j) ≤
            Problem520.harperScheduledRelativeIntervalWidth j *
              ((Problem520.harperScheduledRelativeIntervalWidth j ^
                    (2 : Nat) / 64) *
                Real.exp (-2 *
                  ((|a| + 1) ^ (2 : Nat) +
                    (|b - lambda * a +
                        Problem520.harperScheduledRelativeIntervalWidth j / 4| + 1) ^
                      (2 : Nat)))) := by
  have hpoly :=
    eventually_const_mul_pow_le_exp_quarter_nat_bivariate (8192 : Real) 6
  filter_upwards [hpoly, eventually_ge_atTop (1 : Nat)] with j hpolyJ hjOne
  intro lambda a b hlambda hmoderate
  let n : Real := ((2 ^ j : Nat) : Real)
  let D : Real := (((j + 1 : Nat) : Real) ^ 2)
  let delta : Real := Problem520.harperScheduledRelativeIntervalWidth j
  let q : Real := 2 *
    ((|a| + 1) ^ (2 : Nat) +
      (|b - lambda * a + delta / 4| + 1) ^ (2 : Nat))
  let T : Real := Problem520.harperScheduledStrongComparisonFrequency j
  have hn0 : 0 ≤ n := by dsimp [n]; positivity
  have hnPos : 0 < n := by dsimp [n]; positivity
  have hDPos : 0 < D := by dsimp [D]; positivity
  have hdeltaPos : 0 < delta := by
    dsimp only [delta]
    exact Problem520.harperScheduledRelativeIntervalWidth_pos j
  have hdeltaOne : delta ≤ 1 := by
    dsimp only [delta]
    exact Problem520.harperScheduledRelativeIntervalWidth_le_one j
  have hTPos : 0 < T := by
    dsimp only [T]
    exact Problem520.harperScheduledStrongComparisonFrequency_pos j
  have hsecond :
      |b - lambda * a + delta / 4| + 1 ≤ |a| + |b| + 3 := by
    have habs :
        |b - lambda * a + delta / 4| ≤
          |b| + |lambda| * |a| + delta / 4 := by
      calc
        |b - lambda * a + delta / 4| ≤
            |b - lambda * a| + |delta / 4| := abs_add_le _ _
        _ ≤ (|b| + |lambda * a|) + |delta / 4| := by
          have hsub : |b - lambda * a| ≤ |b| + |lambda * a| := by
            rw [sub_eq_add_neg]
            simpa only [abs_neg] using (abs_add_le b (-(lambda * a)))
          linarith
        _ = |b| + |lambda| * |a| + delta / 4 := by
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ delta / 4)]
    calc
      |b - lambda * a + delta / 4| + 1 ≤
          |b| + |lambda| * |a| + delta / 4 + 1 := by linarith
      _ ≤ |b| + (3 / 8 : Real) * |a| + 1 / 4 + 1 := by
        gcongr
      _ ≤ |a| + |b| + 3 := by
        nlinarith [abs_nonneg a]
  have hfirst : |a| + 1 ≤ |a| + |b| + 3 := by
    nlinarith [abs_nonneg b]
  have hfirstMod :
      |a| + 1 ≤ (1 / 16 : Real) * Real.sqrt n :=
    hfirst.trans (by simpa only [n] using hmoderate)
  have hsecondMod :
      |b - lambda * a + delta / 4| + 1 ≤
        (1 / 16 : Real) * Real.sqrt n :=
    hsecond.trans (by simpa only [n] using hmoderate)
  have hsqrtSq : Real.sqrt n ^ (2 : Nat) = n := Real.sq_sqrt hn0
  have hfirst0 : 0 ≤ |a| + 1 := by positivity
  have hsecond0 : 0 ≤ |b - lambda * a + delta / 4| + 1 := by positivity
  have hright0 : 0 ≤ (1 / 16 : Real) * Real.sqrt n := by positivity
  have hfirstSq : (|a| + 1) ^ (2 : Nat) ≤ n / 256 := by
    have := (sq_le_sq₀ hfirst0 hright0).2 hfirstMod
    nlinarith
  have hsecondSq :
      (|b - lambda * a + delta / 4| + 1) ^ (2 : Nat) ≤ n / 256 := by
    have := (sq_le_sq₀ hsecond0 hright0).2 hsecondMod
    nlinarith
  have hq : q ≤ n / 64 := by
    dsimp only [q]
    linarith
  have hqExp : Real.exp q ≤ Real.exp (n / 64) :=
    Real.exp_le_exp.mpr hq
  have hjCast : ((j : Real) + 1) ≤ 2 * (j : Real) := by
    exact_mod_cast (show j + 1 ≤ 2 * j by omega)
  have hDcube : 128 * D ^ (3 : Nat) ≤ 8192 * (j : Real) ^ (6 : Nat) := by
    calc
      128 * D ^ (3 : Nat) = 128 * (((j : Real) + 1) ^ (6 : Nat)) := by
        dsimp only [D]
        push_cast
        ring
      _ ≤ 128 * (2 * (j : Real)) ^ (6 : Nat) := by gcongr
      _ = 8192 * (j : Real) ^ (6 : Nat) := by ring
  have hjNat : j ≤ 2 ^ j := (Nat.lt_two_pow_self (n := j)).le
  have hjn : (j : Real) ≤ n := by
    dsimp only [n]
    exact_mod_cast hjNat
  have hpolyN : 128 * D ^ (3 : Nat) ≤ Real.exp (n / 4) :=
    hDcube.trans (hpolyJ.trans (Real.exp_le_exp.mpr (by linarith)))
  have hcrossExp :
      128 * D ^ (3 : Nat) * Real.exp q ≤ Real.exp (17 * n / 64) := by
    calc
      128 * D ^ (3 : Nat) * Real.exp q ≤
          Real.exp (n / 4) * Real.exp (n / 64) := by gcongr
      _ = Real.exp (17 * n / 64) := by
        rw [← Real.exp_add]
        congr 1
        ring
  have hTexp : Real.exp (Real.log 2 * n) = T := by
    dsimp only [n, T, Problem520.harperScheduledStrongComparisonFrequency]
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hsqrtT : Real.sqrt T = Real.exp (Real.log 2 * n / 2) := by
    rw [← hTexp, ← Real.exp_half]
  have hrate : 17 * n / 64 ≤ Real.log 2 * n / 2 := by
    have hlog : (17 / 32 : Real) ≤ Real.log 2 := by
      exact le_of_lt ((by norm_num : (17 / 32 : Real) < 0.6931471803).trans
        Real.log_two_gt_d9)
    nlinarith
  have hcross : 128 * D ^ (3 : Nat) * Real.exp q ≤ Real.sqrt T := by
    rw [hsqrtT]
    exact hcrossExp.trans (Real.exp_le_exp.mpr hrate)
  have hsqrtTPos : 0 < Real.sqrt T := Real.sqrt_pos.2 hTPos
  have hdenPos : 0 < 64 * D ^ (3 : Nat) * Real.exp q := by positivity
  have hdiv :
      2 / Real.sqrt T ≤ 1 / (64 * D ^ (3 : Nat) * Real.exp q) := by
    rw [div_le_div_iff₀ hsqrtTPos hdenPos]
    nlinarith
  calc
    2 / Real.sqrt
        (Problem520.harperScheduledStrongComparisonFrequency j) =
        2 / Real.sqrt T := rfl
    _ ≤ 1 / (64 * D ^ (3 : Nat) * Real.exp q) := hdiv
    _ = delta * ((delta ^ (2 : Nat) / 64) * Real.exp (-q)) := by
      dsimp only [delta, D, Problem520.harperScheduledRelativeIntervalWidth]
      rw [Real.exp_neg]
      field_simp [Real.exp_ne_zero]
    _ = Problem520.harperScheduledRelativeIntervalWidth j *
        ((Problem520.harperScheduledRelativeIntervalWidth j ^ (2 : Nat) / 64) *
          Real.exp (-2 *
            ((|a| + 1) ^ (2 : Nat) +
              (|b - lambda * a +
                  Problem520.harperScheduledRelativeIntervalWidth j / 4| + 1) ^
                (2 : Nat)))) := by
      dsimp only [delta, q]
      rw [neg_mul]




theorem harperScheduledStrongComparisonFrequency_pow_eight_le_sqrt_endpoint
    (j : Nat) :
    Problem520.harperScheduledStrongComparisonFrequency j ^ (8 : Nat) ≤
      Real.sqrt (Problem520.harperBlockEndpoint j : Real) := by
  have hsq :
      (Problem520.harperScheduledStrongComparisonFrequency j ^ (8 : Nat)) ^
          (2 : Nat) ≤
        (Problem520.harperBlockEndpoint j : Real) := by
    have hexp : 2 ^ j * 8 * 2 = 16 * 2 ^ j := by omega
    simpa only [Problem520.harperScheduledStrongComparisonFrequency,
      Problem520.harperBlockEndpoint, Nat.cast_pow, Nat.cast_ofNat,
      ← pow_mul, hexp] using
        (le_refl ((2 : Real) ^ (16 * 2 ^ j)))
  exact Real.le_sqrt_of_sq_le hsq

private theorem bivariateFourierError_le_tail_of_large_frequency
    {F S delta : Real}
    (hF : 65536 ≤ F) (hFS : F ^ (8 : Nat) ≤ S)
    (hdelta0 : 0 ≤ delta) (hdelta1 : delta ≤ 1) :
    (2 * Real.pi)⁻¹ ^ (2 : Nat) *
          |delta + 2 * (Real.sqrt F / (F / 2))| ^ (2 : Nat) * S⁻¹ *
            (512 * (F / 2) ^ (5 : Nat) +
              128 * (F / 2) ^ (6 : Nat)) ≤
        2 / Real.sqrt F := by
  have hFPos : 0 < F := lt_of_lt_of_le (by norm_num) hF
  have hFOne : 1 ≤ F := by linarith
  have hsqrtPos : 0 < Real.sqrt F := Real.sqrt_pos.2 hFPos
  have hsqrtSq : Real.sqrt F ^ (2 : Nat) = F := Real.sq_sqrt hFPos.le
  have htwoSqrt : (2 : Real) ≤ Real.sqrt F := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have hsqrtLe : Real.sqrt F ≤ F := by
    rw [Real.sqrt_le_iff]
    constructor
    · exact hFPos.le
    · nlinarith [hFOne]
  have hratio : Real.sqrt F / (F / 2) = 2 / Real.sqrt F := by
    field_simp [hFPos.ne', hsqrtPos.ne']
    nlinarith
  have hwidth0 : 0 ≤ delta + 2 * (Real.sqrt F / (F / 2)) := by
    positivity
  have hwidth :
      |delta + 2 * (Real.sqrt F / (F / 2))| ≤ 3 := by
    rw [abs_of_nonneg hwidth0, hratio]
    have hdiv : 2 / Real.sqrt F ≤ 1 := by
      rw [div_le_one hsqrtPos]
      exact htwoSqrt
    nlinarith
  have htwoPiPos : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have htwoPiOne : (1 : Real) ≤ 2 * Real.pi := by
    nlinarith [Real.pi_gt_three]
  have hpiInv : (2 * Real.pi)⁻¹ ≤ (1 : Real) :=
    (inv_le_one₀ htwoPiPos).2 htwoPiOne
  have hpiInv0 : 0 ≤ (2 * Real.pi)⁻¹ := inv_nonneg.2 htwoPiPos.le
  have hpiSq : (2 * Real.pi)⁻¹ ^ (2 : Nat) ≤ (1 : Real) :=
    pow_le_one₀ hpiInv0 hpiInv
  have hT0 : 0 ≤ F / 2 := by positivity
  have hTle : F / 2 ≤ F := by linarith
  have hT5 : (F / 2) ^ (5 : Nat) ≤ F ^ (6 : Nat) := by
    calc
      (F / 2) ^ (5 : Nat) ≤ F ^ (5 : Nat) := by gcongr
      _ ≤ F ^ (6 : Nat) := by
        exact pow_le_pow_right₀ hFOne (by norm_num)
  have hT6 : (F / 2) ^ (6 : Nat) ≤ F ^ (6 : Nat) := by gcongr
  have hpoly :
      512 * (F / 2) ^ (5 : Nat) + 128 * (F / 2) ^ (6 : Nat) ≤
        640 * F ^ (6 : Nat) := by
    nlinarith
  have hSPos : 0 < S := (pow_pos hFPos 8).trans_le hFS
  have hSinv : S⁻¹ ≤ (F ^ (8 : Nat))⁻¹ :=
    (inv_le_inv₀ hSPos (pow_pos hFPos 8)).2 hFS
  have hmain :
      (2 * Real.pi)⁻¹ ^ (2 : Nat) *
            |delta + 2 * (Real.sqrt F / (F / 2))| ^ (2 : Nat) * S⁻¹ *
              (512 * (F / 2) ^ (5 : Nat) +
                128 * (F / 2) ^ (6 : Nat)) ≤
          5760 / F ^ (2 : Nat) := by
    calc
      _ ≤ 1 * 3 ^ (2 : Nat) * (F ^ (8 : Nat))⁻¹ *
          (640 * F ^ (6 : Nat)) := by
        gcongr
      _ = 5760 / F ^ (2 : Nat) := by
        field_simp [hFPos.ne']
        ring
  have hlarge : 5760 / F ^ (2 : Nat) ≤ 2 / F := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hFPos) hFPos]
    nlinarith
  have hlast : 2 / F ≤ 2 / Real.sqrt F := by
    exact div_le_div_of_nonneg_left (by norm_num) hsqrtPos hsqrtLe
  exact hmain.trans (hlarge.trans hlast)




theorem eventually_harperScheduledBivariateFourierError_le_fejerTail :
    ∀ᶠ j : Nat in atTop,
      (2 * Real.pi)⁻¹ ^ (2 : Nat) *
          |Problem520.harperScheduledRelativeIntervalWidth j +
              2 * (Real.sqrt
                (Problem520.harperScheduledStrongComparisonFrequency j) /
                  (Problem520.harperScheduledStrongComparisonFrequency j / 2))| ^
            (2 : Nat) *
          (Real.sqrt (Problem520.harperBlockEndpoint j : Real))⁻¹ *
          (512 *
                (Problem520.harperScheduledStrongComparisonFrequency j / 2) ^
                  (5 : Nat) +
            128 *
                (Problem520.harperScheduledStrongComparisonFrequency j / 2) ^
                  (6 : Nat)) ≤
        2 / Real.sqrt
          (Problem520.harperScheduledStrongComparisonFrequency j) := by
  filter_upwards [eventually_ge_atTop (4 : Nat)] with j hj
  have hpow : (16 : Nat) ≤ 2 ^ j := by
    simpa only [show (16 : Nat) = 2 ^ 4 by norm_num] using
      Nat.pow_le_pow_right (by norm_num : 0 < 2) hj
  have hF : (65536 : Real) ≤
      Problem520.harperScheduledStrongComparisonFrequency j := by
    calc
      (65536 : Real) = ((2 ^ 16 : Nat) : Real) := by norm_num
      _ ≤ ((2 ^ (2 ^ j) : Nat) : Real) := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < 2) hpow
      _ = Problem520.harperScheduledStrongComparisonFrequency j := by
        simp only [Problem520.harperScheduledStrongComparisonFrequency,
          Nat.cast_pow, Nat.cast_ofNat]
  exact bivariateFourierError_le_tail_of_large_frequency hF
    (harperScheduledStrongComparisonFrequency_pow_eight_le_sqrt_endpoint j)
    (Problem520.harperScheduledRelativeIntervalWidth_pos j).le
    (Problem520.harperScheduledRelativeIntervalWidth_le_one j)




theorem exists_harperScheduledTwoHeightGaussianRectangleMass_lower :
    ∃ J : Nat, ∀ shell j y : Nat, J + (shell + 1) ≤ j →
      Problem520.harperBlockEndpoint (j + 1) ≤ y →
        ∀ t ∈ harperLowerVerticalBand,
          ∀ s ∈ harperLowerVerticalBand,
            (1 / 2 : Real) ^ (shell + 1) < |t - s| →
              ∀ a b delta : Real, 0 < delta → delta ≤ 1 →
                (delta ^ (2 : Nat) / 64) *
                    Real.exp (-2 *
                      ((|a| + 1) ^ (2 : Nat) +
                        (|b -
                            harperTwoHeightRegressionCoefficient y
                              (Problem520.harperScheduledPrimeBlock y j) t s * a +
                            delta / 4| + 1) ^ (2 : Nat))) ≤
                  (harperTwoHeightGaussianLaw y
                    (Problem520.harperScheduledPrimeBlock y j) t s).real
                      (Ioc a (a + delta) ×ˢ Ioc b (b + delta)) := by
  obtain ⟨Jsmall, hsmall⟩ :=
    exists_eventually_harperTwoHeightScheduledCovariance_postCoherence_small
      (by norm_num : (0 : Real) < 1 / 8)
  obtain ⟨Jvar, hvar⟩ :=
    exists_eventually_harperTwoHeightScheduledCoordinateVariance_third_threeEighths
  refine ⟨max Jsmall Jvar, ?_⟩
  intro shell j y hj hy t ht s hs hsep a b delta hdelta0 hdelta1
  have hjSmall : Jsmall + (shell + 1) ≤ j := by
    omega
  have hjVar : Jvar ≤ j := by
    omega
  have hvarj := hvar j hjVar y hy t ht s hs
  have htt := hvarj t ht
  have hss := hvarj s hs
  have hq :
      |harperTwoHeightBlockCoordinateCovariance y
          (Problem520.harperScheduledPrimeBlock y j) t s t s| ≤
        (1 / 8 : Real) :=
    (hsmall shell j y hjSmall hy t ht s hs hsep).le
  have httPos : 0 < harperTwoHeightBlockCoordinateCovariance y
      (Problem520.harperScheduledPrimeBlock y j) t s t t := by
    linarith [htt.1]
  have hres := regressionResidualVariance_quarter_half
    htt.1.le htt.2.le hss.1.le hss.2.le hq
  have hlambda :
      |harperTwoHeightRegressionCoefficient y
          (Problem520.harperScheduledPrimeBlock y j) t s| ≤
        (3 / 8 : Real) := by
    unfold harperTwoHeightRegressionCoefficient
    have h := abs_regressionCoefficient_le_three_mul
      htt.1.le (by norm_num : (0 : Real) ≤ 1 / 8) hq
    norm_num at h ⊢
    exact h
  rw [harperTwoHeightGaussianLaw_eq_regression _ _ _ _ httPos]
  apply harperGaussianRegressionBlockLaw_rectangleMass_lower
  · simpa only [coe_harperTwoHeightCoordinateVarianceNNReal] using
      (show (1 / 4 : Real) ≤
          harperTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y j) t s t t by
        linarith [htt.1])
  · simpa only [coe_harperTwoHeightCoordinateVarianceNNReal] using
      (show harperTwoHeightBlockCoordinateCovariance y
            (Problem520.harperScheduledPrimeBlock y j) t s t t ≤
          (1 / 2 : Real) by
        linarith [htt.2])
  · simpa only [coe_harperTwoHeightRegressionResidualVarianceNNReal] using hres.1
  · simpa only [coe_harperTwoHeightRegressionResidualVarianceNNReal] using hres.2
  · exact hlambda
  · exact hdelta0
  · exact hdelta1





theorem exists_harperScheduledTwoHeightRelativeRectangleProbability_le :
    ∃ J : Nat, ∀ shell j y : Nat, J + (shell + 1) ≤ j →
      Problem520.harperBlockEndpoint (j + 1) ≤ y →
        ∀ t ∈ harperLowerVerticalBand,
          ∀ s ∈ harperLowerVerticalBand,
            (1 / 2 : Real) ^ (shell + 1) < |t - s| →
              ∀ a b : Real,
                |a| + |b| + 3 ≤
                    (1 / 16 : Real) *
                      Real.sqrt (((2 ^ j : Nat) : Real)) →
                  (1 - 2 / Real.sqrt
                      (Problem520.harperScheduledStrongComparisonFrequency j)) ^
                        (2 : Nat) *
                      (harperTwoHeightPrimeBlockVectorLaw y
                        (Problem520.harperScheduledPrimeBlock y j) t s).real
                          (Ioc a
                              (a + Problem520.harperScheduledRelativeIntervalWidth j) ×ˢ
                            Ioc b
                              (b + Problem520.harperScheduledRelativeIntervalWidth j)) ≤
                    (1 + 2 * Problem520.harperScheduledRelativeIntervalWidth j) *
                      (harperTwoHeightGaussianLaw y
                        (Problem520.harperScheduledPrimeBlock y j) t s).real
                        (Ioc
                            (a - 2 *
                              (Real.sqrt
                                  (Problem520.harperScheduledStrongComparisonFrequency j) /
                                (Problem520.harperScheduledStrongComparisonFrequency j / 2)))
                            ((a + Problem520.harperScheduledRelativeIntervalWidth j) +
                              2 *
                                (Real.sqrt
                                    (Problem520.harperScheduledStrongComparisonFrequency j) /
                                  (Problem520.harperScheduledStrongComparisonFrequency j / 2))) ×ˢ
                          Ioc
                            (b - 2 *
                              (Real.sqrt
                                  (Problem520.harperScheduledStrongComparisonFrequency j) /
                                (Problem520.harperScheduledStrongComparisonFrequency j / 2)))
                            ((b + Problem520.harperScheduledRelativeIntervalWidth j) +
                              2 *
                                (Real.sqrt
                                    (Problem520.harperScheduledStrongComparisonFrequency j) /
                                  (Problem520.harperScheduledStrongComparisonFrequency j / 2)))) := by
  obtain ⟨Jtail, htail⟩ := Filter.eventually_atTop.1
    eventually_harperScheduledBivariateFejerTail_le_relativeGaussianMass
  obtain ⟨Jfourier, hfourier⟩ := Filter.eventually_atTop.1
    eventually_harperScheduledBivariateFourierError_le_fejerTail
  obtain ⟨Jgauss, hgauss⟩ :=
    exists_harperScheduledTwoHeightGaussianRectangleMass_lower
  obtain ⟨Jsmall, hsmall⟩ :=
    exists_eventually_harperTwoHeightScheduledCovariance_postCoherence_small
      (by norm_num : (0 : Real) < 1 / 8)
  obtain ⟨Jvar, hvar⟩ :=
    exists_eventually_harperTwoHeightScheduledCoordinateVariance_third_threeEighths
  let J := max 4 (max Jtail (max Jfourier (max Jgauss (max Jsmall Jvar))))
  refine ⟨J, ?_⟩
  intro shell j y hj hy t ht s hs hsep a b hmoderate
  have hjFour : 4 ≤ j := by
    dsimp only [J] at hj
    omega
  have hjTail : Jtail ≤ j := by
    dsimp only [J] at hj
    omega
  have hjFourier : Jfourier ≤ j := by
    dsimp only [J] at hj
    omega
  have hjGauss : Jgauss + (shell + 1) ≤ j := by
    dsimp only [J] at hj
    omega
  have hjSmall : Jsmall + (shell + 1) ≤ j := by
    dsimp only [J] at hj
    omega
  have hjVar : Jvar ≤ j := by
    dsimp only [J] at hj
    omega
  let F : Real := Problem520.harperScheduledStrongComparisonFrequency j
  let T : Real := F / 2
  let r : Real := Real.sqrt F
  let delta : Real := Problem520.harperScheduledRelativeIntervalWidth j
  let lambda : Real := harperTwoHeightRegressionCoefficient y
    (Problem520.harperScheduledPrimeBlock y j) t s
  let nu : Measure (Real × Real) := harperTwoHeightGaussianLaw y
    (Problem520.harperScheduledPrimeBlock y j) t s
  have hFPos : 0 < F := by
    dsimp only [F]
    exact Problem520.harperScheduledStrongComparisonFrequency_pos j
  have hTPos : 0 < T := by dsimp only [T]; positivity
  have hrPos : 0 < r := by dsimp only [r]; exact Real.sqrt_pos.2 hFPos
  have hdeltaPos : 0 < delta := by
    dsimp only [delta]
    exact Problem520.harperScheduledRelativeIntervalWidth_pos j
  have hdeltaOne : delta ≤ 1 := by
    dsimp only [delta]
    exact Problem520.harperScheduledRelativeIntervalWidth_le_one j
  have hpow : (16 : Nat) ≤ 2 ^ j := by
    simpa only [show (16 : Nat) = 2 ^ 4 by norm_num] using
      Nat.pow_le_pow_right (by norm_num : 0 < 2) hjFour
  have hFlarge : (65536 : Real) ≤ F := by
    dsimp only [F]
    calc
      (65536 : Real) = ((2 ^ 16 : Nat) : Real) := by norm_num
      _ ≤ ((2 ^ (2 ^ j) : Nat) : Real) := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < 2) hpow
      _ = Problem520.harperScheduledStrongComparisonFrequency j := by
        simp only [Problem520.harperScheduledStrongComparisonFrequency,
          Nat.cast_pow, Nat.cast_ofNat]
  have hrTwo : 2 ≤ r := by
    dsimp only [r]
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have hfrequency :
      4 * T ≤ Real.sqrt (Problem520.harperBlockEndpoint j : Real) := by
    dsimp only [T, F]
    convert Problem520.harperScheduledStrongComparisonFrequency_condition j using 1 <;>
      ring
  have hvarj := hvar j hjVar y hy t ht s hs
  have htt := hvarj t ht
  have hq :
      |harperTwoHeightBlockCoordinateCovariance y
          (Problem520.harperScheduledPrimeBlock y j) t s t s| ≤
        (1 / 8 : Real) :=
    (hsmall shell j y hjSmall hy t ht s hs hsep).le
  have hlambda : |lambda| ≤ (3 / 8 : Real) := by
    dsimp only [lambda, harperTwoHeightRegressionCoefficient]
    have h := abs_regressionCoefficient_le_three_mul
      htt.1.le (by norm_num : (0 : Real) ≤ 1 / 8) hq
    norm_num at h ⊢
    exact h
  have htailBudget := htail j hjTail lambda a b hlambda hmoderate
  have hgaussLower := hgauss shell j y hjGauss hy t ht s hs hsep
    a b delta hdeltaPos hdeltaOne
  have htailGauss :
      2 / r ≤ delta *
        nu.real (Ioc a (a + delta) ×ˢ Ioc b (b + delta)) := by
    calc
      2 / r ≤ delta *
          ((delta ^ (2 : Nat) / 64) *
            Real.exp (-2 *
              ((|a| + 1) ^ (2 : Nat) +
                (|b - lambda * a + delta / 4| + 1) ^ (2 : Nat)))) := by
        simpa only [r, F, delta] using htailBudget
      _ ≤ delta * nu.real
          (Ioc a (a + delta) ×ˢ Ioc b (b + delta)) :=
        mul_le_mul_of_nonneg_left hgaussLower hdeltaPos.le
  have hfourierTail :
      (2 * Real.pi)⁻¹ ^ (2 : Nat) *
            |((a + delta) + r / T) - (a - r / T)| *
            |((b + delta) + r / T) - (b - r / T)| *
            (Real.sqrt (Problem520.harperBlockEndpoint j : Real))⁻¹ *
              (512 * T ^ (5 : Nat) + 128 * T ^ (6 : Nat)) ≤
          2 / r := by
    have hf := hfourier j hjFourier
    simpa only [F, T, r, delta,
      show ((a + Problem520.harperScheduledRelativeIntervalWidth j) +
          Real.sqrt (Problem520.harperScheduledStrongComparisonFrequency j) /
            (Problem520.harperScheduledStrongComparisonFrequency j / 2)) -
          (a - Real.sqrt
            (Problem520.harperScheduledStrongComparisonFrequency j) /
              (Problem520.harperScheduledStrongComparisonFrequency j / 2)) =
        Problem520.harperScheduledRelativeIntervalWidth j +
          2 * (Real.sqrt
            (Problem520.harperScheduledStrongComparisonFrequency j) /
              (Problem520.harperScheduledStrongComparisonFrequency j / 2)) by ring,
      show ((b + Problem520.harperScheduledRelativeIntervalWidth j) +
          Real.sqrt (Problem520.harperScheduledStrongComparisonFrequency j) /
            (Problem520.harperScheduledStrongComparisonFrequency j / 2)) -
          (b - Real.sqrt
            (Problem520.harperScheduledStrongComparisonFrequency j) /
              (Problem520.harperScheduledStrongComparisonFrequency j / 2)) =
        Problem520.harperScheduledRelativeIntervalWidth j +
          2 * (Real.sqrt
            (Problem520.harperScheduledStrongComparisonFrequency j) /
              (Problem520.harperScheduledStrongComparisonFrequency j / 2)) by ring,
      pow_two, mul_assoc] using hf
  have hraw := harperScheduledTwoHeightRectangleMass_le_gaussianExpanded_explicit
    y j t s T r
      (a := a) (b := a + delta) (c := b) (d := b + delta)
      (by linarith) (by linarith) hTPos hrTwo hfrequency
  let expanded : Set (Real × Real) :=
    Ioc (a - 2 * (r / T)) ((a + delta) + 2 * (r / T)) ×ˢ
      Ioc (b - 2 * (r / T)) ((b + delta) + 2 * (r / T))
  have hsubset :
      Ioc a (a + delta) ×ˢ Ioc b (b + delta) ⊆ expanded := by
    intro z hz
    have hexpand : 0 ≤ 2 * (r / T) := by positivity
    constructor <;> constructor <;>
      linarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]
  have hmono :
      nu.real (Ioc a (a + delta) ×ˢ Ioc b (b + delta)) ≤
        nu.real expanded := measureReal_mono hsubset
  have hfourierGauss :
      (2 * Real.pi)⁻¹ ^ (2 : Nat) *
            |((a + delta) + r / T) - (a - r / T)| *
            |((b + delta) + r / T) - (b - r / T)| *
            (Real.sqrt (Problem520.harperBlockEndpoint j : Real))⁻¹ *
              (512 * T ^ (5 : Nat) + 128 * T ^ (6 : Nat)) ≤
          delta * nu.real (Ioc a (a + delta) ×ˢ Ioc b (b + delta)) :=
    hfourierTail.trans htailGauss
  change (1 - 2 / r) ^ (2 : Nat) *
      (harperTwoHeightPrimeBlockVectorLaw y
        (Problem520.harperScheduledPrimeBlock y j) t s).real
          (Ioc a (a + delta) ×ˢ Ioc b (b + delta)) ≤
    (1 + 2 * delta) * nu.real expanded
  calc
    _ ≤ nu.real expanded + 2 / r +
        (2 * Real.pi)⁻¹ ^ (2 : Nat) *
          |((a + delta) + r / T) - (a - r / T)| *
          |((b + delta) + r / T) - (b - r / T)| *
          (Real.sqrt (Problem520.harperBlockEndpoint j : Real))⁻¹ *
            (512 * T ^ (5 : Nat) + 128 * T ^ (6 : Nat)) := by
      simpa only [nu, expanded] using hraw
    _ ≤ nu.real expanded +
          delta * nu.real (Ioc a (a + delta) ×ˢ Ioc b (b + delta)) +
          delta * nu.real (Ioc a (a + delta) ×ˢ Ioc b (b + delta)) :=
      (add_le_add) (add_le_add le_rfl htailGauss) hfourierGauss
    _ ≤ (1 + 2 * delta) * nu.real expanded := by
      nlinarith [hmono, (measureReal_nonneg : 0 ≤ nu.real expanded),
        hdeltaPos.le]

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperTwoHeightClosedRectangle.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section














theorem iInter_Ioc_sub_inv_succ_eq_Icc (a b : Real) :
    (⋂ m : Nat, Ioc (a - (((m + 1 : Nat) : Real))⁻¹) b) = Icc a b := by
  have hinv : Tendsto
      (fun m : Nat ↦ (((m + 1 : Nat) : Real))⁻¹) atTop (nhds 0) :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp
      (tendsto_add_atTop_nat 1)
  ext x
  simp only [Set.mem_iInter, Set.mem_Ioc, Set.mem_Icc]
  constructor
  · intro hx
    constructor
    · have hlower : Tendsto
          (fun m : Nat ↦ a - (((m + 1 : Nat) : Real))⁻¹)
          atTop (nhds a) := by
        convert tendsto_const_nhds.sub hinv using 1 <;> norm_num
      exact le_of_tendsto hlower
        (Eventually.of_forall fun m ↦ (hx m).1.le)
    · exact (hx 0).2
  · intro hx m
    have hinvPos : (0 : Real) < (((m + 1 : Nat) : Real))⁻¹ := by positivity
    constructor
    · linarith [hx.1]
    · exact hx.2


theorem iInter_prod_Ioc_sub_inv_succ_eq_prod_Icc
    (a b c d : Real) :
    (⋂ m : Nat,
      Ioc (a - (((m + 1 : Nat) : Real))⁻¹) b ×ˢ
        Ioc (c - (((m + 1 : Nat) : Real))⁻¹) d) =
      Icc a b ×ˢ Icc c d := by
  ext x
  simp only [Set.mem_iInter, Set.mem_prod, Set.mem_Ioc, Set.mem_Icc]
  constructor
  · intro hx
    have hx1 : x.1 ∈ ⋂ m : Nat,
        Ioc (a - (((m + 1 : Nat) : Real))⁻¹) b := by
      exact Set.mem_iInter.mpr fun m ↦ (hx m).1
    have hx2 : x.2 ∈ ⋂ m : Nat,
        Ioc (c - (((m + 1 : Nat) : Real))⁻¹) d := by
      exact Set.mem_iInter.mpr fun m ↦ (hx m).2
    rw [iInter_Ioc_sub_inv_succ_eq_Icc] at hx1 hx2
    exact ⟨hx1, hx2⟩
  · intro hx m
    have hx1 : x.1 ∈ ⋂ m : Nat,
        Ioc (a - (((m + 1 : Nat) : Real))⁻¹) b := by
      rw [iInter_Ioc_sub_inv_succ_eq_Icc]
      exact hx.1
    have hx2 : x.2 ∈ ⋂ m : Nat,
        Ioc (c - (((m + 1 : Nat) : Real))⁻¹) d := by
      rw [iInter_Ioc_sub_inv_succ_eq_Icc]
      exact hx.2
    exact ⟨Set.mem_iInter.mp hx1 m, Set.mem_iInter.mp hx2 m⟩

set_option maxHeartbeats 800000 in




theorem harperScheduledTwoHeightClosedCorridorRectangleMass_le_independentGaussian_cutoff
    (y j n : Nat) (t s : Real) {a b c d : Real}
    (hn : 4 ≤ n)
    (hab : a ≤ b) (hcd : c ≤ d)
    (habWidth : b - a ≤ 65 * (n : Real) - 1)
    (hcdWidth : d - c ≤ 65 * (n : Real) - 1)
    (hfrequency :
      4 * (n : Real) ^ (6 : Nat) ≤
        Real.sqrt (Problem520.harperBlockEndpoint j : Real))
    (hendpoint :
      1048576 * (n : Real) ^ (48 : Nat) ≤
        Real.sqrt (Problem520.harperBlockEndpoint j : Real))
    (hcovariance :
      |harperTwoHeightBlockCoordinateCovariance y
          (Problem520.harperScheduledPrimeBlock y j) t s t s| ≤
        1 / (n : Real) ^ (40 : Nat)) :
    ((1 - 2 / (n : Real) ^ (4 : Nat)) ^ (2 : Nat)) ^ (2 : Nat) *
        (harperTwoHeightPrimeBlockVectorLaw y
          (Problem520.harperScheduledPrimeBlock y j) t s).real
            (Icc a b ×ˢ Icc c d) ≤
      (harperTwoHeightIndependentGaussianBlockLaw y
        (Problem520.harperScheduledPrimeBlock y j) t s).real
          (Icc (a - 4 * (1 / (n : Real) ^ (2 : Nat)))
              (b + 4 * (1 / (n : Real) ^ (2 : Nat))) ×ˢ
            Icc (c - 4 * (1 / (n : Real) ^ (2 : Nat)))
              (d + 4 * (1 / (n : Real) ^ (2 : Nat)))) +
        6 / (n : Real) ^ (4 : Nat) := by
  let P := harperTwoHeightPrimeBlockVectorLaw y
    (Problem520.harperScheduledPrimeBlock y j) t s
  let Q := harperTwoHeightIndependentGaussianBlockLaw y
    (Problem520.harperScheduledPrimeBlock y j) t s
  let beta : Real :=
    ((1 - 2 / (n : Real) ^ (4 : Nat)) ^ (2 : Nat)) ^ (2 : Nat)
  let err : Real := 6 / (n : Real) ^ (4 : Nat)
  let e : Nat → Real := fun m ↦ (((m + 1 : Nat) : Real))⁻¹
  let A : Nat → Set (Real × Real) := fun m ↦
    Ioc (a - e m) b ×ˢ Ioc (c - e m) d
  let G : Nat → Set (Real × Real) := fun m ↦
    Ioc ((a - e m) - 4 * (1 / (n : Real) ^ (2 : Nat)))
        (b + 4 * (1 / (n : Real) ^ (2 : Nat))) ×ˢ
      Ioc ((c - e m) - 4 * (1 / (n : Real) ^ (2 : Nat)))
        (d + 4 * (1 / (n : Real) ^ (2 : Nat)))
  have hePos (m : Nat) : 0 < e m := by
    dsimp only [e]
    positivity
  have heOne (m : Nat) : e m ≤ 1 := by
    dsimp only [e]
    apply inv_le_one_of_one_le₀
    exact_mod_cast (show 1 ≤ m + 1 by omega)
  have hAanti : Antitone A := by
    intro m k hmk x hx
    have hmkCast : ((m + 1 : Nat) : Real) ≤ (k + 1 : Nat) := by
      exact_mod_cast (show m + 1 ≤ k + 1 by omega)
    have he : e k ≤ e m := by
      dsimp only [e]
      exact inv_anti₀ (by positivity) hmkCast
    rcases hx with ⟨⟨hxa, hxb⟩, hxc, hxd⟩
    exact ⟨⟨by dsimp only [e] at he ⊢; linarith, hxb⟩,
      by dsimp only [e] at he ⊢; linarith, hxd⟩
  have hGanti : Antitone G := by
    intro m k hmk x hx
    have hmkCast : ((m + 1 : Nat) : Real) ≤ (k + 1 : Nat) := by
      exact_mod_cast (show m + 1 ≤ k + 1 by omega)
    have he : e k ≤ e m := by
      dsimp only [e]
      exact inv_anti₀ (by positivity) hmkCast
    rcases hx with ⟨⟨hxa, hxb⟩, hxc, hxd⟩
    exact ⟨⟨by dsimp only [e] at he ⊢; linarith, hxb⟩,
      by dsimp only [e] at he ⊢; linarith, hxd⟩
  have hAmeas (m : Nat) : MeasurableSet (A m) :=
    measurableSet_Ioc.prod measurableSet_Ioc
  have hGmeas (m : Nat) : MeasurableSet (G m) :=
    measurableSet_Ioc.prod measurableSet_Ioc
  have hAinter : (⋂ m, A m) = Icc a b ×ˢ Icc c d := by
    simpa only [A, e] using
      iInter_prod_Ioc_sub_inv_succ_eq_prod_Icc a b c d
  have hGinter : (⋂ m, G m) =
      Icc (a - 4 * (1 / (n : Real) ^ (2 : Nat)))
          (b + 4 * (1 / (n : Real) ^ (2 : Nat))) ×ˢ
        Icc (c - 4 * (1 / (n : Real) ^ (2 : Nat)))
          (d + 4 * (1 / (n : Real) ^ (2 : Nat))) := by
    have hGeq (m : Nat) : G m =
        Ioc ((a - 4 * (1 / (n : Real) ^ (2 : Nat))) - e m)
            (b + 4 * (1 / (n : Real) ^ (2 : Nat))) ×ˢ
          Ioc ((c - 4 * (1 / (n : Real) ^ (2 : Nat))) - e m)
            (d + 4 * (1 / (n : Real) ^ (2 : Nat))) := by
      dsimp only [G]
      congr 1 <;> ring
    calc
      (⋂ m, G m) =
          ⋂ m,
            Ioc ((a - 4 * (1 / (n : Real) ^ (2 : Nat))) - e m)
                (b + 4 * (1 / (n : Real) ^ (2 : Nat))) ×ˢ
              Ioc ((c - 4 * (1 / (n : Real) ^ (2 : Nat))) - e m)
                (d + 4 * (1 / (n : Real) ^ (2 : Nat))) := by
            congr 1
            funext m
            exact hGeq m
      _ = _ := by
        simpa only [e] using
          iInter_prod_Ioc_sub_inv_succ_eq_prod_Icc
            (a - 4 * (1 / (n : Real) ^ (2 : Nat)))
            (b + 4 * (1 / (n : Real) ^ (2 : Nat)))
            (c - 4 * (1 / (n : Real) ^ (2 : Nat)))
            (d + 4 * (1 / (n : Real) ^ (2 : Nat)))
  have hlocal (m : Nat) : beta * P.real (A m) ≤ Q.real (G m) + err := by
    have habm : a - e m ≤ b := by linarith [hab, hePos m]
    have hcdm : c - e m ≤ d := by linarith [hcd, hePos m]
    have hwidthA : b - (a - e m) ≤ 65 * (n : Real) := by
      have hnR : (4 : Real) ≤ n := by exact_mod_cast hn
      nlinarith [habWidth, heOne m]
    have hwidthC : d - (c - e m) ≤ 65 * (n : Real) := by
      have hnR : (4 : Real) ≤ n := by exact_mod_cast hn
      nlinarith [hcdWidth, heOne m]
    simpa only [P, Q, beta, err, A, G, e] using
      harperScheduledTwoHeightCorridorRectangleMass_le_independentGaussian_cutoff
        y j n t s hn habm hcdm hwidthA hwidthC hfrequency hendpoint
          hcovariance
  have hPmeasure : Tendsto (fun m ↦ P (A m)) atTop
      (nhds (P (Icc a b ×ˢ Icc c d))) := by
    have hh := tendsto_measure_iInter_atTop (μ := P)
      (fun m ↦ (hAmeas m).nullMeasurableSet) hAanti ⟨0, measure_ne_top P _⟩
    rw [hAinter] at hh
    exact hh
  have hQmeasure : Tendsto (fun m ↦ Q (G m)) atTop
      (nhds (Q
        (Icc (a - 4 * (1 / (n : Real) ^ (2 : Nat)))
            (b + 4 * (1 / (n : Real) ^ (2 : Nat))) ×ˢ
          Icc (c - 4 * (1 / (n : Real) ^ (2 : Nat)))
            (d + 4 * (1 / (n : Real) ^ (2 : Nat)))))) := by
    have hh := tendsto_measure_iInter_atTop (μ := Q)
      (fun m ↦ (hGmeas m).nullMeasurableSet) hGanti ⟨0, measure_ne_top Q _⟩
    rw [hGinter] at hh
    exact hh
  have hPreal : Tendsto (fun m ↦ P.real (A m)) atTop
      (nhds (P.real (Icc a b ×ˢ Icc c d))) :=
    (ENNReal.tendsto_toReal (measure_ne_top P _)).comp hPmeasure
  have hQreal : Tendsto (fun m ↦ Q.real (G m)) atTop
      (nhds (Q.real
        (Icc (a - 4 * (1 / (n : Real) ^ (2 : Nat)))
            (b + 4 * (1 / (n : Real) ^ (2 : Nat))) ×ˢ
          Icc (c - 4 * (1 / (n : Real) ^ (2 : Nat)))
            (d + 4 * (1 / (n : Real) ^ (2 : Nat)))))) :=
    (ENNReal.tendsto_toReal (measure_ne_top Q _)).comp hQmeasure
  change beta * P.real (Icc a b ×ˢ Icc c d) ≤
    Q.real
      (Icc (a - 4 * (1 / (n : Real) ^ (2 : Nat)))
          (b + 4 * (1 / (n : Real) ^ (2 : Nat))) ×ˢ
        Icc (c - 4 * (1 / (n : Real) ^ (2 : Nat)))
          (d + 4 * (1 / (n : Real) ^ (2 : Nat)))) + err
  exact le_of_tendsto_of_tendsto'
    (tendsto_const_nhds.mul hPreal)
    (hQreal.add tendsto_const_nhds)
    hlocal


end

end Problem1144
end Erdos

end
