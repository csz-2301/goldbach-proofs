import Conjectures.Erdos.P1144.Part09
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.Integral
import Conjectures.Erdos.P1144.Part08
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Real.Sqrt

-- Adapted from Sigurd William Rachlew Høystad's Erdős #1144 proof.
-- https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6
-- Apache-2.0, see the original project license and third-party notices.

-- Adapted from Erdos/Problem520/SmoothScheduleBudget.lean.
section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace Erdos
namespace Problem520

















def smoothRankinHalfIndex (E : ℕ) : ℕ := E / 2 + 1


noncomputable def smoothRankinScheduleDelta (E : ℕ) : ℝ :=
  1 / (E : ℝ)


noncomputable def smoothRankinScheduleExponent
    (C : ℝ) (N E : ℕ) : ℝ :=
  let m := smoothRankinHalfIndex E
  let delta := smoothRankinScheduleDelta E
  (1 - (2 : ℝ) ^ (-(1 - delta)))⁻¹ *
    (((2 ^ m : ℕ) : ℝ) ^ delta *
        (primeReciprocalPrefix N +
          C * (logLogNat (2 ^ m) - logLogNat N) +
            2 * C / Real.log (N : ℝ)) +
      (((2 ^ (2 * m) : ℕ) : ℝ) ^ delta *
        (C * Real.log 2 +
          2 * C / Real.log ((2 ^ m : ℕ) : ℝ))))


noncomputable def smoothRankinScheduleCardinalityBound
    (C : ℝ) (N z E : ℕ) : ℝ :=
  (z : ℝ) ^ (1 - smoothRankinScheduleDelta E) *
    Real.exp (smoothRankinScheduleExponent C N E)








noncomputable def smoothRankinGeometricConstant : ℝ :=
  (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹








noncomputable def smoothRankinPrefixLogConstant (C : ℝ) (N : ℕ) : ℝ :=
  primeReciprocalPrefix N +
    C * (|Real.log (Real.log 2)| + |logLogNat N|) +
      2 * C / Real.log (N : ℝ)


noncomputable def smoothRankinUpperLogConstant (C : ℝ) : ℝ :=
  C * Real.log 2 + 2 * C / Real.log 2


noncomputable def smoothRankinLogConstant (C : ℝ) (N : ℕ) : ℝ :=
  smoothRankinGeometricConstant *
    (2 * (C + smoothRankinPrefixLogConstant C N) +
      4 * smoothRankinUpperLogConstant C) + 1









def smoothContributionPointwiseFailure
    (tests : ℕ → Finset ℕ) (z cutoff : ℕ → ℕ → ℕ)
    (threshold : ℕ → ℕ → ℝ) (ell : ℕ) : Set Omega :=
  {omega |
    ∃ r ∈ tests ell,
      threshold ell r < |Ψ omega (z ell r) (cutoff ell r)|}


noncomputable def smoothContributionPointwiseBudget
    (tests : ℕ → Finset ℕ) (z cutoff : ℕ → ℕ → ℕ)
    (threshold : ℕ → ℕ → ℝ) (ell : ℕ) : ℝ :=
  ∑ r ∈ tests ell,
    (Nat.smoothNumbersUpTo (z ell r) (cutoff ell r + 1)).card /
      threshold ell r ^ 2







end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/CaichAuxiliaryAssembly.lean.
section

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology

namespace Erdos
namespace Problem520























noncomputable def caichAuxiliaryLogFactor (ell : ℕ) : ℝ :=
  (ell : ℝ) * Real.log (ell : ℝ)



noncomputable def caichAuxiliaryPower (K ell : ℕ) : ℝ :=
  (ell : ℝ) ^ ((K : ℝ) / 2)



noncomputable def caichLambdaAuxThreshold (K ell : ℕ) : ℝ :=
  (ell : ℝ) ^ 10 /
    (caichAuxiliaryPower K ell * caichAuxiliaryLogFactor ell)



noncomputable def caichLargeAuxThreshold (K ell : ℕ) : ℝ :=
  (ell : ℝ) ^ 10 / caichAuxiliaryPower K ell


noncomputable def caichWAuxThreshold (K ell : ℕ) : ℝ :=
  1 / caichAuxiliaryPower K ell



noncomputable def caichAuxiliaryTotal (ell : ℕ)
    (lambda2 lambda3 L12 L2 WoverX : ℝ) : ℝ :=
  caichAuxiliaryLogFactor ell * (lambda2 + lambda3) +
    L12 + L2 + WoverX







noncomputable def caichExplicitAuxiliaryRemainder
    (lambda2 lambda3 L12 L2 WoverX : ℕ → ℕ → Omega → ℝ)
    (ell r : ℕ) (omega : Omega) : ℝ :=
  caichAuxiliaryTotal ell
    (lambda2 ell r omega) (lambda3 ell r omega)
    (L12 ell r omega) (L2 ell r omega) (WoverX ell r omega)



def caichAuxiliaryComponentGoodAtScale
    (tests : ℕ → Finset ℕ) (value : ℕ → ℕ → Omega → ℝ)
    (threshold : ℕ → ℝ) (ell : ℕ) (omega : Omega) : Prop :=
  ∀ r ∈ tests ell, value ell r omega ≤ threshold ell


def caichAuxiliaryComponentFailure
    (tests : ℕ → Finset ℕ) (value : ℕ → ℕ → Omega → ℝ)
    (threshold : ℕ → ℝ) (ell : ℕ) : Set Omega :=
  {omega | ¬ caichAuxiliaryComponentGoodAtScale
    tests value threshold ell omega}


def caichAuxiliaryComponentsGoodAtScale
    (tests : ℕ → Finset ℕ)
    (lambda2 lambda3 L12 L2 WoverX : ℕ → ℕ → Omega → ℝ)
    (K ell : ℕ) (omega : Omega) : Prop :=
  caichAuxiliaryComponentGoodAtScale tests lambda2
      (caichLambdaAuxThreshold K) ell omega ∧
    caichAuxiliaryComponentGoodAtScale tests lambda3
      (caichLambdaAuxThreshold K) ell omega ∧
    caichAuxiliaryComponentGoodAtScale tests L12
      (caichLargeAuxThreshold K) ell omega ∧
    caichAuxiliaryComponentGoodAtScale tests L2
      (caichLargeAuxThreshold K) ell omega ∧
    caichAuxiliaryComponentGoodAtScale tests WoverX
      (caichWAuxThreshold K) ell omega





end Problem520
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperBlock.lean.
section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Erdos
namespace Problem1144







def intervalBlockSuccess
    (lo hi : ℕ → ℕ) (M : ℕ → ℝ) (omega : Omega) (j : ℕ) : Prop :=
  ∃ N, lo j ≤ N ∧ N ≤ hi j ∧ M j ≤ normSum omega N


def intervalBlockFailure
    (lo hi : ℕ → ℕ) (M : ℕ → ℝ) (j : ℕ) : Set Omega :=
  {omega | ¬ intervalBlockSuccess lo hi M omega j}


theorem blockSuccess_iff_intervalBlockSuccess
    (lo hi : ℕ → ℕ) (M : ℕ → ℝ) (omega : Omega) (j : ℕ) :
    blockSuccess lo hi M omega j ↔
      intervalBlockSuccess lo hi M omega j := by
  constructor
  · rintro ⟨N, hN, hM⟩
    exact ⟨N, (Finset.mem_Icc.mp hN).1, (Finset.mem_Icc.mp hN).2, hM⟩
  · rintro ⟨N, hlo, hhi, hM⟩
    exact ⟨N, Finset.mem_Icc.mpr ⟨hlo, hhi⟩, hM⟩


theorem blockFailure_eq_intervalBlockFailure
    (lo hi : ℕ → ℕ) (M : ℕ → ℝ) (j : ℕ) :
    blockFailure lo hi M j =
      intervalBlockFailure lo hi M j := by
  ext omega
  simp [blockFailure, intervalBlockFailure,
    blockSuccess_iff_intervalBlockSuccess lo hi M omega j]







structure OneSidedHarperBlockCertificate where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  M : ℕ → ℝ
  delta : ℕ → ℝ
  lo_tendsto_atTop : Tendsto lo atTop atTop
  M_tendsto_atTop : Tendsto M atTop atTop
  delta_nonneg : ∀ j, 0 ≤ delta j
  delta_summable : Summable delta
  block_failure_bound :
    ∀ j,
      mu (intervalBlockFailure lo hi M j) ≤ ENNReal.ofReal (delta j)



noncomputable def positiveBlockOmega_of_oneSidedHarperBlockCertificate
    (h : OneSidedHarperBlockCertificate) :
    PositiveBlockOmega where
  X := h.lo
  Y := h.hi
  M := h.M
  fail := fun j => ENNReal.ofReal (h.delta j)
  X_tendsto := h.lo_tendsto_atTop
  M_tendsto := h.M_tendsto_atTop
  fail_summable := h.delta_summable.tsum_ofReal_ne_top
  prob_fail := by
    intro j
    rw [blockFailure_eq_intervalBlockFailure h.lo h.hi h.M j]
    exact h.block_failure_bound j


end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperBrownianBlock.lean.
section

open MeasureTheory Filter
open scoped BigOperators ENNReal Topology

namespace Erdos
namespace Problem1144




















noncomputable def brownianPartialSum
    (Z : ℕ → ℕ → Omega → ℝ) (j m : ℕ) (omega : Omega) : ℝ :=
  Finset.sum (Finset.Icc 1 m) fun r => Z j r omega


def brownianCrossingSuccess
    (Z : ℕ → ℕ → Omega → ℝ) (mesh : ℕ → ℕ)
    (threshold : ℕ → ℝ) (omega : Omega) (j : ℕ) : Prop :=
  ∃ m ∈ Finset.Icc 1 (mesh j),
    threshold j ≤ brownianPartialSum Z j m omega


def brownianCrossingFailure
    (Z : ℕ → ℕ → Omega → ℝ) (mesh : ℕ → ℕ)
    (threshold : ℕ → ℝ) (j : ℕ) : Set Omega :=
  {omega | ¬ brownianCrossingSuccess Z mesh threshold omega j}







structure GoodCovMatrix
    (M : ℕ) (sigma2 delta : ℝ) (Sigma : ℕ → ℕ → ℝ) : Prop where
  diag :
    ∀ r, r ∈ Finset.Icc 1 M →
      |Sigma r r - sigma2| ≤ delta * sigma2
  row :
    ∀ r, r ∈ Finset.Icc 1 M →
      Finset.sum ((Finset.Icc 1 M).erase r) (fun s => |Sigma r s|) ≤
        delta * sigma2


def goodCovEvent
    (mesh : ℕ → ℕ) (sigma2 delta : ℕ → ℝ)
    (Sigma : ℕ → Omega → ℕ → ℕ → ℝ) (j : ℕ) : Set Omega :=
  {omega | GoodCovMatrix (mesh j) (sigma2 j) (delta j) (Sigma j omega)}





structure BrownianCovarianceCertificate where
  mesh : ℕ → ℕ
  sigma2 : ℕ → ℝ
  delta : ℕ → ℝ
  Sigma : ℕ → Omega → ℕ → ℕ → ℝ
  errCov : ℕ → ℝ≥0∞
  prob_bad_cov :
    ∀ j, mu (goodCovEvent mesh sigma2 delta Sigma j)ᶜ ≤ errCov j







structure BrownianGaussianReplacementCertificate
    (Z : ℕ → ℕ → Omega → ℝ) (mesh : ℕ → ℕ)
    (threshold : ℕ → ℝ) (good : ℕ → Set Omega) where
  gaussianFail : ℕ → ℝ≥0∞
  errPerron : ℕ → ℝ≥0∞
  errGauss : ℕ → ℝ≥0∞
  errCut : ℕ → ℝ≥0∞
  prob_crossing_failure_on_good :
    ∀ j,
      mu (good j ∩ brownianCrossingFailure Z mesh threshold j) ≤
        gaussianFail j + errPerron j + errGauss j + errCut j






structure BrownianGaussianCrossingCertificate
    (gaussianFail : ℕ → ℝ≥0∞) where
  etaTerm : ℕ → ℝ≥0∞
  meshTerm : ℕ → ℝ≥0∞
  perturbTerm : ℕ → ℝ≥0∞
  gaussian_failure_bound :
    ∀ j,
      gaussianFail j ≤ etaTerm j + meshTerm j + perturbTerm j



noncomputable def brownianAnalyticBudget
    (errCov etaTerm meshTerm perturbTerm errPerron errGauss errCut :
      ℕ → ℝ≥0∞) (j : ℕ) : ℝ≥0∞ :=
  errCov j +
    (etaTerm j + meshTerm j + perturbTerm j +
      errPerron j + errGauss j + errCut j)







structure BrownianBlockCertificate where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  endpoint : ℕ → ℕ → ℕ
  level : ℕ → ℝ
  threshold : ℕ → ℝ
  Z : ℕ → ℕ → Omega → ℝ
  cov : BrownianCovarianceCertificate
  replace :
    BrownianGaussianReplacementCertificate Z cov.mesh threshold
      (goodCovEvent cov.mesh cov.sigma2 cov.delta cov.Sigma)
  cross :
    BrownianGaussianCrossingCertificate replace.gaussianFail
  fail : ℕ → ℝ≥0∞
  endpoint_in_block :
    ∀ j m, m ∈ Finset.Icc 1 (cov.mesh j) →
      endpoint j m ∈ Finset.Icc (lo j) (hi j)
  crossing_implies_block :
    ∀ j omega m,
      m ∈ Finset.Icc 1 (cov.mesh j) →
      threshold j ≤ brownianPartialSum Z j m omega →
        level j ≤ normSum omega (endpoint j m)
  lo_tendsto_atTop : Tendsto lo atTop atTop
  level_tendsto_atTop : Tendsto level atTop atTop
  fail_bound :
    ∀ j,
      brownianAnalyticBudget
        cov.errCov cross.etaTerm cross.meshTerm cross.perturbTerm
        replace.errPerron replace.errGauss replace.errCut j ≤ fail j
  fail_summable : (∑' j, fail j) ≠ ⊤

private theorem blockFailure_subset_cov_or_crossingFailure
    (h : BrownianBlockCertificate) (j : ℕ) :
    blockFailure h.lo h.hi h.level j ⊆
      (goodCovEvent h.cov.mesh h.cov.sigma2 h.cov.delta h.cov.Sigma j)ᶜ ∪
        ((goodCovEvent h.cov.mesh h.cov.sigma2 h.cov.delta h.cov.Sigma j) ∩
          brownianCrossingFailure h.Z h.cov.mesh h.threshold j) := by
  intro omega hfail
  by_cases hgood :
      omega ∈ goodCovEvent h.cov.mesh h.cov.sigma2 h.cov.delta h.cov.Sigma j
  · right
    refine ⟨hgood, ?_⟩
    intro hcross
    rcases hcross with ⟨m, hm, hthreshold⟩
    have hblock : blockSuccess h.lo h.hi h.level omega j :=
      ⟨h.endpoint j m, h.endpoint_in_block j m hm,
        h.crossing_implies_block j omega m hm hthreshold⟩
    exact hfail hblock
  · left
    exact hgood

private theorem crossing_failure_on_good_le_budget
    (h : BrownianBlockCertificate) (j : ℕ) :
    mu
        (goodCovEvent h.cov.mesh h.cov.sigma2 h.cov.delta h.cov.Sigma j ∩
          brownianCrossingFailure h.Z h.cov.mesh h.threshold j) ≤
      h.cross.etaTerm j + h.cross.meshTerm j + h.cross.perturbTerm j +
        h.replace.errPerron j + h.replace.errGauss j + h.replace.errCut j := by
  calc
    mu
        (goodCovEvent h.cov.mesh h.cov.sigma2 h.cov.delta h.cov.Sigma j ∩
          brownianCrossingFailure h.Z h.cov.mesh h.threshold j)
        ≤
          h.replace.gaussianFail j +
            h.replace.errPerron j + h.replace.errGauss j + h.replace.errCut j :=
            h.replace.prob_crossing_failure_on_good j
    _ ≤
        (h.cross.etaTerm j + h.cross.meshTerm j + h.cross.perturbTerm j) +
          h.replace.errPerron j + h.replace.errGauss j + h.replace.errCut j := by
          have hle := add_le_add_right
            (add_le_add_right
              (add_le_add_right (h.cross.gaussian_failure_bound j)
                (h.replace.errPerron j))
              (h.replace.errGauss j))
            (h.replace.errCut j)
          simpa [add_assoc, add_comm, add_left_comm] using hle
    _ =
        h.cross.etaTerm j + h.cross.meshTerm j + h.cross.perturbTerm j +
          h.replace.errPerron j + h.replace.errGauss j + h.replace.errCut j := by
          ac_rfl


noncomputable def positiveBlockOmega_of_brownianBlockCertificate
    (h : BrownianBlockCertificate) :
    PositiveBlockOmega where
  X := h.lo
  Y := h.hi
  M := h.level
  fail := h.fail
  X_tendsto := h.lo_tendsto_atTop
  M_tendsto := h.level_tendsto_atTop
  fail_summable := h.fail_summable
  prob_fail := by
    intro j
    let good :=
      goodCovEvent h.cov.mesh h.cov.sigma2 h.cov.delta h.cov.Sigma j
    let crossFail :=
      brownianCrossingFailure h.Z h.cov.mesh h.threshold j
    calc
      mu (blockFailure h.lo h.hi h.level j)
          ≤ mu (goodᶜ ∪ (good ∩ crossFail)) := by
            exact measure_mono
              (blockFailure_subset_cov_or_crossingFailure h j)
      _ ≤ mu goodᶜ + mu (good ∩ crossFail) :=
            measure_union_le _ _
      _ ≤
          h.cov.errCov j +
            (h.cross.etaTerm j + h.cross.meshTerm j +
              h.cross.perturbTerm j + h.replace.errPerron j +
                h.replace.errGauss j + h.replace.errCut j) := by
            exact add_le_add
              (h.cov.prob_bad_cov j)
              (crossing_failure_on_good_le_budget h j)
      _ =
          brownianAnalyticBudget
            h.cov.errCov h.cross.etaTerm h.cross.meshTerm
            h.cross.perturbTerm h.replace.errPerron h.replace.errGauss
            h.replace.errCut j := by
            rfl
      _ ≤ h.fail j := h.fail_bound j


end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperScreenOrbitMoments.lean.
section

open MeasureTheory
open scoped BigOperators ENNReal

namespace Erdos
namespace Problem1144













noncomputable def orbitLinear
    (s : Finset ℕ) (a : ℕ → ℝ) (omega : Omega) (t : Finset ℕ) : ℝ :=
  epsLinearForm s a (freshSignFlip t omega)

theorem orbitLinear_insert_of_subset
    {p : ℕ} {s t : Finset ℕ} (hp : p ∉ s) (ht : t ⊆ s)
    (a : ℕ → ℝ) (omega : Omega) :
    orbitLinear (insert p s) a omega t =
      a p * eps omega p + orbitLinear s a omega t := by
  classical
  unfold orbitLinear epsLinearForm
  rw [Finset.sum_insert hp]
  rw [eps_freshSignFlip_of_notMem t omega]
  exact fun hpt => hp (ht hpt)

theorem orbitLinear_insert_flip_of_subset
    {p : ℕ} {s t : Finset ℕ} (hp : p ∉ s) (_ht : t ⊆ s)
    (a : ℕ → ℝ) (omega : Omega) :
    orbitLinear (insert p s) a omega (insert p t) =
      -(a p * eps omega p) + orbitLinear s a omega t := by
  classical
  unfold orbitLinear epsLinearForm
  rw [Finset.sum_insert hp]
  rw [eps_freshSignFlip_of_mem (insert p t) omega (Finset.mem_insert_self p t)]
  rw [show a p * -eps omega p = -(a p * eps omega p) by ring]
  congr 1
  apply Finset.sum_congr rfl
  intro q hqs
  have hqp : q ≠ p := by
    intro h
    subst q
    exact hp hqs
  unfold freshSignFlip eps
  simp [hqp]

theorem sum_orbitLinear_sq
    (s : Finset ℕ) (a : ℕ → ℝ) (omega : Omega) :
    (∑ t ∈ s.powerset, orbitLinear s a omega t ^ 2) =
      (2 ^ s.card : ℕ) * ∑ p ∈ s, a p ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [orbitLinear, epsLinearForm]
  | @insert p s hp ih =>
      rw [Finset.sum_powerset_insert hp]
      rw [← Finset.sum_add_distrib]
      have hpair (t : Finset ℕ) (ht : t ∈ s.powerset) :
          orbitLinear (insert p s) a omega t ^ 2 +
              orbitLinear (insert p s) a omega (insert p t) ^ 2 =
            2 * (a p * eps omega p) ^ 2 +
              2 * orbitLinear s a omega t ^ 2 := by
        rw [orbitLinear_insert_of_subset hp (Finset.mem_powerset.mp ht) a omega,
          orbitLinear_insert_flip_of_subset hp (Finset.mem_powerset.mp ht) a omega]
        ring
      rw [Finset.sum_congr rfl hpair]
      have heps : (eps omega p) ^ 2 = 1 := by
        rw [pow_two, eps_mul_self]
      simp_rw [mul_pow, heps, mul_one]
      rw [Finset.card_insert_of_notMem hp, pow_succ, Finset.sum_insert hp]
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
      rw [← Finset.mul_sum, ih]
      norm_num [Nat.cast_mul]
      ring

theorem sum_orbitLinear_fourth_le
    (s : Finset ℕ) (a : ℕ → ℝ) (omega : Omega) :
    (∑ t ∈ s.powerset, orbitLinear s a omega t ^ 4) ≤
      3 * (2 ^ s.card : ℕ) * (∑ p ∈ s, a p ^ 2) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [orbitLinear, epsLinearForm]
  | @insert p s hp ih =>
      rw [Finset.sum_powerset_insert hp, ← Finset.sum_add_distrib]
      have hpair (t : Finset ℕ) (ht : t ∈ s.powerset) :
          orbitLinear (insert p s) a omega t ^ 4 +
              orbitLinear (insert p s) a omega (insert p t) ^ 4 =
            2 * (a p * eps omega p) ^ 4 +
              12 * (a p * eps omega p) ^ 2 *
                orbitLinear s a omega t ^ 2 +
              2 * orbitLinear s a omega t ^ 4 := by
        rw [orbitLinear_insert_of_subset hp (Finset.mem_powerset.mp ht) a omega,
          orbitLinear_insert_flip_of_subset hp (Finset.mem_powerset.mp ht) a omega]
        ring
      rw [Finset.sum_congr rfl hpair]
      have heps2 : (eps omega p) ^ 2 = 1 := by
        rw [pow_two, eps_mul_self]
      have heps4 : (eps omega p) ^ 4 = 1 := by
        rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, heps2]
        simp
      simp_rw [mul_pow, heps2, heps4, mul_one]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
      rw [← Finset.mul_sum]
      rw [sum_orbitLinear_sq]
      rw [show (∑ x ∈ s.powerset,
          2 * orbitLinear s a omega x ^ 4) =
            2 * (∑ x ∈ s.powerset, orbitLinear s a omega x ^ 4) by
          rw [Finset.mul_sum]]
      rw [Finset.card_insert_of_notMem hp, pow_succ, Finset.sum_insert hp]
      have hC : 0 ≤ ((2 ^ s.card : ℕ) : ℝ) := by positivity
      have hb : 0 ≤ a p ^ 2 := sq_nonneg _
      have hV : 0 ≤ ∑ x ∈ s, a x ^ 2 :=
        Finset.sum_nonneg fun x _hx => sq_nonneg _
      have hmono :
          ((2 ^ s.card : ℕ) : ℝ) * (2 * a p ^ 4) +
                12 * a p ^ 2 *
                  (((2 ^ s.card : ℕ) : ℝ) * ∑ x ∈ s, a x ^ 2) +
                2 * ∑ x ∈ s.powerset, orbitLinear s a omega x ^ 4
              ≤
            ((2 ^ s.card : ℕ) : ℝ) * (2 * a p ^ 4) +
                12 * a p ^ 2 *
                  (((2 ^ s.card : ℕ) : ℝ) * ∑ x ∈ s, a x ^ 2) +
                2 *
                  (3 * ((2 ^ s.card : ℕ) : ℝ) *
                    (∑ x ∈ s, a x ^ 2) ^ 2) := by
        gcongr
      have hfinal :
          ((2 ^ s.card : ℕ) : ℝ) * (2 * a p ^ 4) +
                12 * a p ^ 2 *
                  (((2 ^ s.card : ℕ) : ℝ) * ∑ x ∈ s, a x ^ 2) +
                2 *
                  (3 * ((2 ^ s.card : ℕ) : ℝ) *
                    (∑ x ∈ s, a x ^ 2) ^ 2)
              ≤
            3 * (((2 ^ s.card : ℕ) : ℝ) * 2) *
              (a p ^ 2 + ∑ x ∈ s, a x ^ 2) ^ 2 := by
        nlinarith [mul_nonneg hC (sq_nonneg (a p ^ 2))]
      rw [show (((2 ^ (s.card + 1) : ℕ) : ℝ)) =
          ((2 ^ s.card : ℕ) : ℝ) * 2 by
        norm_num [pow_succ, Nat.cast_mul]]
      convert hmono.trans hfinal using 1 <;> ring

noncomputable def orbitLargeSet
    (s : Finset ℕ) (a : ℕ → ℝ) (omega : Omega) (U : ℝ) : Finset (Finset ℕ) := by
  classical
  exact s.powerset.filter fun t => U ≤ |orbitLinear s a omega t|

theorem card_orbitLargeSet_lower
    (s : Finset ℕ) (a : ℕ → ℝ) (omega : Omega) (U : ℝ)
    (hV : 0 < ∑ p ∈ s, a p ^ 2)
    (hU : U ^ 2 ≤ (∑ p ∈ s, a p ^ 2) / 2) :
    ((2 ^ s.card : ℕ) : ℝ) / 12 ≤
      ((orbitLargeSet s a omega U).card : ℝ) := by
  classical
  let P := s.powerset
  let G := orbitLargeSet s a omega U
  let V : ℝ := ∑ p ∈ s, a p ^ 2
  by_cases hUnonpos : U ≤ 0
  · have hG : G = P := by
      apply Finset.filter_eq_self.mpr
      intro t ht
      exact hUnonpos.trans (abs_nonneg _)
    change ((2 ^ s.card : ℕ) : ℝ) / 12 ≤ (G.card : ℝ)
    rw [hG]
    simp only [P, Finset.card_powerset]
    have hC : 0 ≤ (((2 ^ s.card : ℕ) : ℝ)) := by positivity
    linarith
  · have hUpos : 0 < U := lt_of_not_ge hUnonpos
    have hGsub : G ⊆ P := Finset.filter_subset _ _
    have hpoint (t : Finset ℕ) (ht : t ∈ P) :
        orbitLinear s a omega t ^ 2 ≤
          U ^ 2 + if t ∈ G then orbitLinear s a omega t ^ 2 else 0 := by
      by_cases htG : t ∈ G
      · simp [htG, sq_nonneg (U)]
      · have htNotLarge : ¬ U ≤ |orbitLinear s a omega t| := by
          intro hlarge
          exact htG (Finset.mem_filter.mpr ⟨ht, hlarge⟩)
        have habs : |orbitLinear s a omega t| ≤ U :=
          (lt_of_not_ge htNotLarge).le
        have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
        rw [← abs_pow, abs_of_nonneg (sq_nonneg _)] at hsq
        simpa [htG] using hsq
    have hsumUpper :
        (∑ t ∈ P, orbitLinear s a omega t ^ 2) ≤
          (P.card : ℝ) * U ^ 2 +
            ∑ t ∈ G, orbitLinear s a omega t ^ 2 := by
      calc
        (∑ t ∈ P, orbitLinear s a omega t ^ 2)
            ≤ ∑ t ∈ P,
                (U ^ 2 + if t ∈ G then orbitLinear s a omega t ^ 2 else 0) :=
              Finset.sum_le_sum hpoint
        _ = (P.card : ℝ) * U ^ 2 +
              ∑ t ∈ P,
                if t ∈ G then orbitLinear s a omega t ^ 2 else 0 := by
              rw [Finset.sum_add_distrib]
              simp [nsmul_eq_mul]
        _ = (P.card : ℝ) * U ^ 2 +
              ∑ t ∈ G, orbitLinear s a omega t ^ 2 := by
              congr 1
              rw [← Finset.sum_filter]
              apply Finset.sum_congr
              · ext t
                simp only [Finset.mem_filter]
                constructor
                · exact fun h => h.2
                · exact fun h => ⟨hGsub h, h⟩
              · intro t _ht
                rfl
    have hsecond :
        (P.card : ℝ) * V =
          ∑ t ∈ P, orbitLinear s a omega t ^ 2 := by
      simpa [P, V, Finset.card_powerset, mul_comm] using
        (sum_orbitLinear_sq s a omega).symm
    have hgoodSecond :
        (P.card : ℝ) * V / 2 ≤
          ∑ t ∈ G, orbitLinear s a omega t ^ 2 := by
      have hPnonneg : 0 ≤ (P.card : ℝ) := by positivity
      have hUscaled : (P.card : ℝ) * U ^ 2 ≤ (P.card : ℝ) * (V / 2) :=
        mul_le_mul_of_nonneg_left (by simpa [V] using hU) hPnonneg
      rw [← hsecond] at hsumUpper
      linarith
    have hcauchy :
        (∑ t ∈ G, orbitLinear s a omega t ^ 2) ^ 2 ≤
          (G.card : ℝ) *
            ∑ t ∈ G, (orbitLinear s a omega t ^ 2) ^ 2 := by
      simpa using
        (sq_sum_le_card_mul_sum_sq (s := G)
          (f := fun t => orbitLinear s a omega t ^ 2))
    have hfourthG :
        (∑ t ∈ G, (orbitLinear s a omega t ^ 2) ^ 2) ≤
          3 * (P.card : ℝ) * V ^ 2 := by
      calc
        (∑ t ∈ G, (orbitLinear s a omega t ^ 2) ^ 2)
            = ∑ t ∈ G, orbitLinear s a omega t ^ 4 := by
                apply Finset.sum_congr rfl
                intro t _ht
                ring
        _ ≤ ∑ t ∈ P, orbitLinear s a omega t ^ 4 := by
              exact Finset.sum_le_sum_of_subset_of_nonneg hGsub
                (fun _t _htP _htG => by positivity)
        _ ≤ 3 * (P.card : ℝ) * V ^ 2 := by
              simpa [P, V, Finset.card_powerset] using
                sum_orbitLinear_fourth_le s a omega
    have hcombined :
        ((P.card : ℝ) * V / 2) ^ 2 ≤
          (G.card : ℝ) * (3 * (P.card : ℝ) * V ^ 2) := by
      calc
        ((P.card : ℝ) * V / 2) ^ 2
            ≤ (∑ t ∈ G, orbitLinear s a omega t ^ 2) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hgoodSecond 2
        _ ≤ (G.card : ℝ) *
              ∑ t ∈ G, (orbitLinear s a omega t ^ 2) ^ 2 := hcauchy
        _ ≤ (G.card : ℝ) * (3 * (P.card : ℝ) * V ^ 2) :=
              mul_le_mul_of_nonneg_left hfourthG (by positivity)
    have hPpos : 0 < (P.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨∅, by simp [P]⟩
    have hGnonneg : 0 ≤ (G.card : ℝ) := by positivity
    have hVpos : 0 < V := by simpa [V] using hV
    have hDpos : 0 < (P.card : ℝ) * V ^ 2 :=
      mul_pos hPpos (sq_pos_of_pos hVpos)
    have hmul :
        ((P.card : ℝ) / 4) * ((P.card : ℝ) * V ^ 2) ≤
          (3 * (G.card : ℝ)) * ((P.card : ℝ) * V ^ 2) := by
      convert hcombined using 1 <;> ring
    have hcancel : (P.card : ℝ) / 4 ≤ 3 * (G.card : ℝ) := by
      nlinarith
    have htarget : (P.card : ℝ) / 12 ≤ (G.card : ℝ) := by
      linarith
    simpa [P, G, Finset.card_powerset] using htarget











noncomputable def orbitEventCount
    (s : Finset ℕ) (E : Set Omega) (omega : Omega) : ℝ := by
  classical
  exact ((s.powerset.filter fun t => freshSignFlip t omega ∈ E).card : ℝ)

theorem orbitEventCount_eq_sum_indicator
    (s : Finset ℕ) (E : Set Omega) (omega : Omega) :
    orbitEventCount s E omega =
      ∑ t ∈ s.powerset,
        (freshSignFlip t ⁻¹' E).indicator
          (fun _ : Omega => (1 : ℝ)) omega := by
  classical
  unfold orbitEventCount
  rw [Finset.card_filter]
  simp only [Set.indicator, Set.mem_preimage]
  norm_cast

theorem measurable_orbitEventCount
    (s : Finset ℕ) {E : Set Omega} (hE : MeasurableSet E) :
    Measurable (orbitEventCount s E) := by
  have hfun : orbitEventCount s E = fun omega =>
      ∑ t ∈ s.powerset,
        (freshSignFlip t ⁻¹' E).indicator
          (fun _ : Omega => (1 : ℝ)) omega := by
    funext omega
    exact orbitEventCount_eq_sum_indicator s E omega
  rw [hfun]
  exact Finset.measurable_sum _ fun t _ht =>
    measurable_const.indicator (hE.preimage (measurable_freshSignFlip t))

theorem integrable_orbitEventCount
    (s : Finset ℕ) {E : Set Omega} (hE : MeasurableSet E) :
    Integrable (orbitEventCount s E) mu := by
  classical
  refine Integrable.of_bound
    (measurable_orbitEventCount s hE).aestronglyMeasurable
    (s.powerset.card : ℝ) ?_
  exact ae_of_all mu fun omega => by
    have hnonneg : 0 ≤ orbitEventCount s E omega := by
      unfold orbitEventCount
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    unfold orbitEventCount
    exact_mod_cast
      Finset.card_filter_le s.powerset (fun t => freshSignFlip t omega ∈ E)


theorem integral_indicator_orbitEventCount
    (s : Finset ℕ) {G E : Set Omega}
    (hG : MeasurableSet G) (hE : MeasurableSet E)
    (hinv : ∀ t, t ∈ s.powerset → ∀ omega,
      omega ∈ G ↔ freshSignFlip t omega ∈ G) :
    (∫ omega, G.indicator (orbitEventCount s E) omega ∂mu) =
      (2 ^ s.card : ℕ) * mu.real (G ∩ E) := by
  classical
  have hfun :
      (fun omega => G.indicator (orbitEventCount s E) omega) =
        fun omega => ∑ t ∈ s.powerset,
          (freshSignFlip t ⁻¹' (G ∩ E)).indicator
            (fun _ : Omega => (1 : ℝ)) omega := by
    funext omega
    by_cases homegaG : omega ∈ G
    · rw [Set.indicator_of_mem homegaG]
      rw [orbitEventCount_eq_sum_indicator]
      apply Finset.sum_congr rfl
      intro t ht
      have hflipG : freshSignFlip t omega ∈ G :=
        (hinv t ht omega).mp homegaG
      by_cases hflipE : freshSignFlip t omega ∈ E
      · simp [hflipG, hflipE]
      · simp [hflipG, hflipE]
    · rw [Set.indicator_of_notMem homegaG]
      symm
      apply Finset.sum_eq_zero
      intro t ht
      have hflipNotG : freshSignFlip t omega ∉ G := by
        intro h
        exact homegaG ((hinv t ht omega).mpr h)
      simp [hflipNotG]
  rw [hfun, integral_finsetSum]
  · calc
      (∑ t ∈ s.powerset,
          ∫ omega,
            (freshSignFlip t ⁻¹' (G ∩ E)).indicator
              (fun _ : Omega => (1 : ℝ)) omega ∂mu) =
          ∑ _t ∈ s.powerset, mu.real (G ∩ E) := by
            apply Finset.sum_congr rfl
            intro t _ht
            calc
              (∫ omega,
                  (freshSignFlip t ⁻¹' (G ∩ E)).indicator
                    (fun _ : Omega => (1 : ℝ)) omega ∂mu) =
                  mu.real (freshSignFlip t ⁻¹' (G ∩ E)) := by
                    exact integral_indicator_one
                      (μ := mu)
                      ((hG.inter hE).preimage (measurable_freshSignFlip t))
              _ = mu.real (G ∩ E) :=
                    (measurePreserving_freshSignFlip t).measureReal_preimage
                      (hG.inter hE).nullMeasurableSet
      _ = (2 ^ s.card : ℕ) * mu.real (G ∩ E) := by
            simp [nsmul_eq_mul]
  · intro t _ht
    exact (integrable_const (1 : ℝ)).indicator
      ((hG.inter hE).preimage (measurable_freshSignFlip t))



theorem measureReal_inter_lower_of_orbitEventCount
    (s : Finset ℕ) {G E : Set Omega}
    (hG : MeasurableSet G) (hE : MeasurableSet E)
    (hinv : ∀ t, t ∈ s.powerset → ∀ omega,
      omega ∈ G ↔ freshSignFlip t omega ∈ G)
    (c : ℝ)
    (hcount : ∀ omega ∈ G,
      c * (2 ^ s.card : ℕ) ≤ orbitEventCount s E omega) :
    c * mu.real G ≤ mu.real (G ∩ E) := by
  have hCpos : 0 < (((2 ^ s.card : ℕ) : ℝ)) := by positivity
  have hpoint : ∀ omega,
      G.indicator (fun _ : Omega => c * (2 ^ s.card : ℕ)) omega ≤
        G.indicator (orbitEventCount s E) omega := by
    intro omega
    by_cases homega : omega ∈ G
    · rw [Set.indicator_of_mem homega, Set.indicator_of_mem homega]
      exact hcount omega homega
    · simp [homega]
  have hleftInt :
      (∫ omega,
        G.indicator (fun _ : Omega => c * (2 ^ s.card : ℕ)) omega ∂mu) =
        (c * (2 ^ s.card : ℕ)) * mu.real G := by
    rw [integral_indicator_const (c * (2 ^ s.card : ℕ)) hG]
    simp [smul_eq_mul, mul_comm]
  have hrightInt :
      (∫ omega, G.indicator (orbitEventCount s E) omega ∂mu) =
        (2 ^ s.card : ℕ) * mu.real (G ∩ E) :=
    integral_indicator_orbitEventCount s hG hE hinv
  have hmono :
      (∫ omega,
        G.indicator (fun _ : Omega => c * (2 ^ s.card : ℕ)) omega ∂mu) ≤
      ∫ omega, G.indicator (orbitEventCount s E) omega ∂mu := by
    apply integral_mono
    · exact (integrable_const _).indicator hG
    · exact (integrable_orbitEventCount s hE).indicator hG
    · exact hpoint
  rw [hleftInt, hrightInt] at hmono
  nlinarith


end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperTrackB.lean.
section

open MeasureTheory Filter
open scoped BigOperators ENNReal Topology

namespace Erdos
namespace Problem1144


















noncomputable def squarefreeCriticalSum (omega : Omega) (N : ℕ) : ℝ :=
  Finset.sum (Finset.Icc 1 (N + 1)) fun d =>
    gSquarefree omega d / Real.sqrt ((d : ℕ) : ℝ)


noncomputable def trackBError (omega : Omega) (N : ℕ) : ℝ :=
  normSum omega N - squarefreeCriticalSum omega N



theorem measurable_squarefreeCriticalSum (N : ℕ) :
    Measurable fun omega : Omega => squarefreeCriticalSum omega N := by
  unfold squarefreeCriticalSum
  exact
    Finset.measurable_sum _ fun d _ =>
      (measurable_gSquarefree d).div_const _



theorem measurable_trackBError (N : ℕ) :
    Measurable fun omega : Omega => trackBError omega N := by
  unfold trackBError
  exact (measurable_normSum N).sub (measurable_squarefreeCriticalSum N)



def trackBSquarefreeBlockSuccess
    (base : ℕ) (endpoint : ℕ → ℕ → ℕ) (mesh : ℕ → ℕ)
    (B : ℕ → ℝ) (omega : Omega) (j : ℕ) : Prop :=
  ∃ m ∈ Finset.Icc 1 (mesh j),
    B j ≤
      squarefreeCriticalSum omega (endpoint j m) -
        squarefreeCriticalSum omega base


def trackBSquarefreeBlockFailure
    (base : ℕ) (endpoint : ℕ → ℕ → ℕ) (mesh : ℕ → ℕ)
    (B : ℕ → ℝ) (j : ℕ) : Set Omega :=
  {omega | ¬ trackBSquarefreeBlockSuccess base endpoint mesh B omega j}



def trackBMovingSquarefreeBlockSuccess
    (base : ℕ → ℕ) (endpoint : ℕ → ℕ → ℕ) (mesh : ℕ → ℕ)
    (B : ℕ → ℝ) (omega : Omega) (j : ℕ) : Prop :=
  ∃ m ∈ Finset.Icc 1 (mesh j),
    B j ≤
      squarefreeCriticalSum omega (endpoint j m) -
        squarefreeCriticalSum omega (base j)


def trackBMovingSquarefreeBlockFailure
    (base : ℕ → ℕ) (endpoint : ℕ → ℕ → ℕ) (mesh : ℕ → ℕ)
    (B : ℕ → ℝ) (j : ℕ) : Set Omega :=
  {omega | ¬ trackBMovingSquarefreeBlockSuccess base endpoint mesh B omega j}


def trackBStartGood
    (base : ℕ → ℕ) (A : ℕ → ℝ) (omega : Omega) (j : ℕ) : Prop :=
  -A j ≤ squarefreeCriticalSum omega (base j)


def trackBStartFailure
    (base : ℕ → ℕ) (A : ℕ → ℝ) (j : ℕ) : Set Omega :=
  {omega | ¬ trackBStartGood base A omega j}


def trackBGridErrorGood
    (endpoint : ℕ → ℕ → ℕ) (mesh : ℕ → ℕ) (A : ℕ → ℝ)
    (omega : Omega) (j : ℕ) : Prop :=
  ∀ m, m ∈ Finset.Icc 1 (mesh j) →
    |trackBError omega (endpoint j m)| ≤ A j


def trackBGridErrorFailure
    (endpoint : ℕ → ℕ → ℕ) (mesh : ℕ → ℕ) (A : ℕ → ℝ)
    (j : ℕ) : Set Omega :=
  {omega | ¬ trackBGridErrorGood endpoint mesh A omega j}










noncomputable def trackBGridSecondMomentBudget
    (_endpoint : ℕ → ℕ → ℕ) (mesh : ℕ → ℕ) (A : ℕ → ℝ)
    (errorSecond : ℕ → ℕ → ℝ) (j : ℕ) : ℝ≥0∞ :=
  ∑ m ∈ Finset.Icc 1 (mesh j),
    ENNReal.ofReal (errorSecond j m / (A j) ^ 2)


theorem measure_abs_error_gt_le_second
    (E : Omega → ℝ) (A V : ℝ)
    (hA : 0 < A)
    (hint : Integrable (fun omega => (E omega) ^ 2) mu)
    (hsecond : (∫ omega, (E omega) ^ 2 ∂mu) ≤ V) :
    mu {omega | A < |E omega|} ≤ ENNReal.ofReal (V / A ^ 2) := by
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
  have hEreal : mu.real {omega | A < |E omega|} ≤ V / A ^ 2 :=
    (measureReal_mono hsubset).trans hTreal
  rw [← ofReal_measureReal (μ := mu) (s := {omega | A < |E omega|})]
  exact ENNReal.ofReal_le_ofReal hEreal







structure TrackBSquarefreeBrownianCertificate where
  base : ℕ
  endpoint : ℕ → ℕ → ℕ
  mesh : ℕ → ℕ
  level : ℕ → ℝ
  B : ℕ → ℝ
  A : ℕ → ℝ
  failBrownian : ℕ → ℝ≥0∞
  failError : ℕ → ℝ≥0∞
  B_pos : ∀ j, 0 < B j
  A_le_quarter_B : ∀ j, A j ≤ B j / 4
  level_le_half_B : ∀ j, level j ≤ B j / 2
  endpoint_tendsto_atTop :
    ∀ N0 : ℕ, ∀ᶠ j in atTop,
      ∀ m, m ∈ Finset.Icc 1 (mesh j) → N0 ≤ endpoint j m
  level_tendsto_atTop : Tendsto level atTop atTop
  B_tendsto_atTop : Tendsto B atTop atTop
  fail_summable : (∑' j, (failBrownian j + failError j)) ≠ ⊤
  prob_brownian_fail :
    ∀ j,
      mu (trackBSquarefreeBlockFailure base endpoint mesh B j) ≤
        failBrownian j
  prob_error_fail :
    ∀ j,
      mu (trackBGridErrorFailure endpoint mesh A j) ≤ failError j






structure TrackBSecondMomentCertificate where
  base : ℕ
  endpoint : ℕ → ℕ → ℕ
  mesh : ℕ → ℕ
  level : ℕ → ℝ
  B : ℕ → ℝ
  A : ℕ → ℝ
  failBrownian : ℕ → ℝ≥0∞
  errorSecond : ℕ → ℕ → ℝ
  B_pos : ∀ j, 0 < B j
  A_pos : ∀ j, 0 < A j
  A_le_quarter_B : ∀ j, A j ≤ B j / 4
  level_le_half_B : ∀ j, level j ≤ B j / 2
  endpoint_tendsto_atTop :
    ∀ N0 : ℕ, ∀ᶠ j in atTop,
      ∀ m, m ∈ Finset.Icc 1 (mesh j) → N0 ≤ endpoint j m
  level_tendsto_atTop : Tendsto level atTop atTop
  B_tendsto_atTop : Tendsto B atTop atTop
  error_second_integrable :
    ∀ j m, m ∈ Finset.Icc 1 (mesh j) →
      Integrable
        (fun omega => (trackBError omega (endpoint j m)) ^ 2) mu
  error_second_upper :
    ∀ j m, m ∈ Finset.Icc 1 (mesh j) →
      (∫ omega, (trackBError omega (endpoint j m)) ^ 2 ∂mu) ≤
        errorSecond j m
  fail_summable :
    (∑' j,
      (failBrownian j +
        trackBGridSecondMomentBudget endpoint mesh A errorSecond j)) ≠ ⊤
  prob_brownian_fail :
    ∀ j,
      mu (trackBSquarefreeBlockFailure base endpoint mesh B j) ≤
        failBrownian j



theorem measure_trackBGridErrorFailure_le_secondMomentBudget
    (endpoint : ℕ → ℕ → ℕ) (mesh : ℕ → ℕ) (A : ℕ → ℝ)
    (errorSecond : ℕ → ℕ → ℝ)
    (hA_pos : ∀ j, 0 < A j)
    (herror_int :
      ∀ j m, m ∈ Finset.Icc 1 (mesh j) →
        Integrable
          (fun omega => (trackBError omega (endpoint j m)) ^ 2) mu)
    (herror_second :
      ∀ j m, m ∈ Finset.Icc 1 (mesh j) →
        (∫ omega, (trackBError omega (endpoint j m)) ^ 2 ∂mu) ≤
          errorSecond j m)
    (j : ℕ) :
    mu (trackBGridErrorFailure endpoint mesh A j) ≤
      trackBGridSecondMomentBudget endpoint mesh A errorSecond j := by
  classical
  let s : Finset ℕ := Finset.Icc 1 (mesh j)
  let point : ℕ → Set Omega := fun m =>
    {omega | A j < |trackBError omega (endpoint j m)|}
  have hsubset :
      trackBGridErrorFailure endpoint mesh A j ⊆
        ⋃ m ∈ s, point m := by
    intro omega hfail
    change ¬ trackBGridErrorGood endpoint mesh A omega j at hfail
    unfold trackBGridErrorGood at hfail
    push Not at hfail
    rcases hfail with ⟨m, hm, hbad⟩
    exact Set.mem_iUnion₂.mpr ⟨m, hm, hbad⟩
  calc
    mu (trackBGridErrorFailure endpoint mesh A j)
        ≤ mu (⋃ m ∈ s, point m) :=
          measure_mono hsubset
    _ ≤ ∑ m ∈ s, mu (point m) :=
          MeasureTheory.measure_biUnion_finset_le s point
    _ ≤
        ∑ m ∈ s,
          ENNReal.ofReal (errorSecond j m / (A j) ^ 2) := by
          exact Finset.sum_le_sum fun m hm =>
            measure_abs_error_gt_le_second
              (E := fun omega =>
                trackBError omega (endpoint j m))
              (A := A j)
              (V := errorSecond j m)
              (hA_pos j)
              (herror_int j m hm)
              (herror_second j m hm)
    _ =
        trackBGridSecondMomentBudget endpoint mesh A errorSecond j := by
          rfl




structure TrackBMovingBaseSecondMomentCertificate where
  base : ℕ → ℕ
  endpoint : ℕ → ℕ → ℕ
  mesh : ℕ → ℕ
  level : ℕ → ℝ
  B : ℕ → ℝ
  A : ℕ → ℝ
  startCenter : ℕ → ℝ
  startSecond : ℕ → ℝ
  failBrownian : ℕ → ℝ≥0∞
  errorSecond : ℕ → ℕ → ℝ
  A_pos : ∀ j, 0 < A j
  startCenter_nonneg : ∀ j, 0 ≤ startCenter j
  level_margin : ∀ j, level j + 2 * A j ≤ B j
  endpoint_tendsto_atTop :
    ∀ N0 : ℕ, ∀ᶠ j in atTop,
      ∀ m, m ∈ Finset.Icc 1 (mesh j) → N0 ≤ endpoint j m
  level_tendsto_atTop : Tendsto level atTop atTop
  start_second_integrable :
    ∀ j,
      Integrable
        (fun omega =>
          (squarefreeCriticalSum omega (base j) - startCenter j) ^ 2) mu
  start_second_upper :
    ∀ j,
      (∫ omega,
        (squarefreeCriticalSum omega (base j) - startCenter j) ^ 2 ∂mu) ≤
          startSecond j
  error_second_integrable :
    ∀ j m, m ∈ Finset.Icc 1 (mesh j) →
      Integrable
        (fun omega => (trackBError omega (endpoint j m)) ^ 2) mu
  error_second_upper :
    ∀ j m, m ∈ Finset.Icc 1 (mesh j) →
      (∫ omega, (trackBError omega (endpoint j m)) ^ 2 ∂mu) ≤
        errorSecond j m
  fail_summable :
    (∑' j,
      (failBrownian j +
        ENNReal.ofReal (startSecond j / (A j) ^ 2) +
        trackBGridSecondMomentBudget endpoint mesh A errorSecond j)) ≠ ⊤
  prob_brownian_fail :
    ∀ j,
      mu (trackBMovingSquarefreeBlockFailure base endpoint mesh B j) ≤
        failBrownian j




noncomputable def trackBSquarefreeBrownianCertificate_of_secondMoment
    (h : TrackBSecondMomentCertificate) :
    TrackBSquarefreeBrownianCertificate where
  base := h.base
  endpoint := h.endpoint
  mesh := h.mesh
  level := h.level
  B := h.B
  A := h.A
  failBrownian := h.failBrownian
  failError := fun j =>
    trackBGridSecondMomentBudget h.endpoint h.mesh h.A h.errorSecond j
  B_pos := h.B_pos
  A_le_quarter_B := h.A_le_quarter_B
  level_le_half_B := h.level_le_half_B
  endpoint_tendsto_atTop := h.endpoint_tendsto_atTop
  level_tendsto_atTop := h.level_tendsto_atTop
  B_tendsto_atTop := h.B_tendsto_atTop
  fail_summable := h.fail_summable
  prob_brownian_fail := h.prob_brownian_fail
  prob_error_fail :=
    measure_trackBGridErrorFailure_le_secondMomentBudget
      h.endpoint h.mesh h.A h.errorSecond h.A_pos
      h.error_second_integrable h.error_second_upper



end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem520/ExactEnergyMartingale.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace Erdos
namespace Problem520























noncomputable def primeEnergyNormalizer (y : ℕ) : ℝ :=
  ∏ p ∈ (y + 1).primesBelow, (1 + (p : ℝ)⁻¹)


noncomputable def freshPrimeEnergyNormalizer (a b : ℕ) : ℝ :=
  ∏ p ∈ freshPrimes a b, (1 + (p : ℝ)⁻¹)

theorem primeEnergyNormalizer_pos (y : ℕ) :
    0 < primeEnergyNormalizer y := by
  unfold primeEnergyNormalizer
  exact Finset.prod_pos fun p hp => by positivity

theorem freshPrimeEnergyNormalizer_pos (a b : ℕ) :
    0 < freshPrimeEnergyNormalizer a b := by
  unfold freshPrimeEnergyNormalizer
  exact Finset.prod_pos fun p hp => by positivity

theorem primeEnergyNormalizer_factor {a b : ℕ} (hab : a ≤ b) :
    primeEnergyNormalizer b =
      primeEnergyNormalizer a * freshPrimeEnergyNormalizer a b := by
  unfold primeEnergyNormalizer freshPrimeEnergyNormalizer
  rw [primesBelow_succ_eq_union_freshPrimes hab]
  exact Finset.prod_union (primesBelow_succ_disjoint_freshPrimes a b)









noncomputable def exactNormalizedEnergy (omega : Omega) (y : ℕ) : ℝ :=
  smoothEnergy omega y / primeEnergyNormalizer y









noncomputable def primeEnergyFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace Omega) where
  seq y := Filtration.piFinset ((y + 1).primesBelow)
  mono' a b hab := by
    apply Filtration.piFinset.mono
    intro p hp
    have hpinfo := Nat.mem_primesBelow.mp hp
    exact Nat.mem_primesBelow.mpr
      ⟨hpinfo.1.trans_le (Nat.add_le_add_right hab 1), hpinfo.2⟩
  le' y := Filtration.piFinset.le _

@[simp] theorem primeEnergyFiltration_apply (y : ℕ) :
    primeEnergyFiltration y =
      Filtration.piFinset ((y + 1).primesBelow) := rfl



end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/IntegerThinSchedule.lean.
section

open Finset

namespace Erdos
namespace Problem520
















def integerThinBlockCount (K ell : ℕ) : ℕ := (ell + 1) ^ K


def integerThinIndex (K ell j : ℕ) : ℕ :=
  min j (integerThinBlockCount K ell)


def integerThinExponent (B K ell j : ℕ) : ℕ :=
  let L := ell + 1
  let J := integerThinBlockCount K ell
  let m := integerThinIndex K ell j
  B * L ^ (J - m) * (L + 1) ^ m


def integerThinEndpoint (B K ell j : ℕ) : ℕ :=
  2 ^ integerThinExponent B K ell j
























end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/CaichMainBlockComparison.lean.
section

open Finset MeasureTheory Set
open scoped BigOperators

namespace Erdos
namespace Problem520
















noncomputable def caichLocalizedSmoothCutoff (x : ℕ) (z : ℝ) : ℕ :=
  ⌊(x : ℝ) / z⌋₊





noncomputable def caichLocalizedMainEnergy
    (x a b : ℕ) (omega : Omega) : ℝ :=
  (Real.log (b : ℝ))⁻¹ *
    ∫ z in Ioc ((x : ℝ) / (b : ℝ)) ((x : ℝ) / (a : ℝ)),
      |ΨReal omega z (caichLocalizedSmoothCutoff x z)| ^ 2 / z ^ 2


set_option maxHeartbeats 800000 in



theorem measurable_ΨReal_caichLocalizedSmoothCutoff
    (omega : Omega) (x : ℕ) :
    Measurable fun z : ℝ ↦
      ΨReal omega z (caichLocalizedSmoothCutoff x z) := by
  let F : ℝ × ℕ → ℝ := fun zy ↦ ΨReal omega zy.1 zy.2
  have hF : Measurable F := by
    apply measurable_from_prod_countable_left
    intro y
    exact measurable_ΨReal_cutoff omega y
  have hcutoff : Measurable fun z : ℝ ↦
      caichLocalizedSmoothCutoff x z := by
    unfold caichLocalizedSmoothCutoff
    exact Nat.measurable_floor.comp (measurable_const.div measurable_id)
  exact hF.comp (measurable_id.prodMk hcutoff)



end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/CaichAuxiliaryMomentTail.lean.
section

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology

namespace Erdos
namespace Problem520














noncomputable def caichAuxiliaryFiniteUnionMomentBudget
    (tests : ℕ → Finset ℕ) (moment : ℕ → ℕ → ℝ)
    (threshold : ℕ → ℝ) (q : ℕ) (ell : ℕ) : ℝ :=
  ∑ r ∈ tests ell, moment ell r / threshold ell ^ q




end Problem520
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperDecomposition.lean.
section

open scoped BigOperators

namespace Erdos
namespace Problem1144


def IsXSmooth (X n : ℕ) : Prop :=
  ∀ p ∈ n.primeFactors, p ≤ X



theorem not_isXSmooth_iff_exists_large_prime_of_ne_zero
    (X n : ℕ) (hn : n ≠ 0) :
    ¬ IsXSmooth X n ↔
      ∃ p : ℕ, p.Prime ∧ X < p ∧ p ∣ n := by
  constructor
  · intro h
    unfold IsXSmooth at h
    push Not at h
    rcases h with ⟨p, hp_mem, hXp⟩
    exact
      ⟨p, Nat.prime_of_mem_primeFactors hp_mem, hXp,
        Nat.dvd_of_mem_primeFactors hp_mem⟩
  · rintro ⟨p, hp, hXp, hpn⟩ hsmooth
    have hp_mem : p ∈ n.primeFactors := hp.mem_primeFactors hpn hn
    exact not_lt_of_ge (hsmooth p hp_mem) hXp


noncomputable def smoothSum (omega : Omega) (X N : ℕ) : ℝ :=
  by
    classical
    exact ∑ n ∈ (Finset.Icc 1 N).filter (fun n => IsXSmooth X n), f omega n


noncomputable def roughSum (omega : Omega) (X N : ℕ) : ℝ :=
  by
    classical
    exact ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ IsXSmooth X n), f omega n


noncomputable def roughSet (X N : ℕ) : Finset ℕ :=
  by
    classical
    exact (Finset.Icc 1 N).filter (fun n => ¬ IsXSmooth X n)


theorem mem_roughSet {X N n : ℕ} :
    n ∈ roughSet X N ↔ n ∈ Finset.Icc 1 N ∧ ¬ IsXSmooth X n := by
  classical
  rw [roughSet, Finset.mem_filter]


theorem S_eq_smoothSum_add_roughSum
    (omega : Omega) (X N : ℕ) :
    S omega N = smoothSum omega X N + roughSum omega X N := by
  classical
  unfold S smoothSum roughSum
  rw [← Finset.sum_filter_add_sum_filter_not
    (s := Finset.Icc 1 N)
    (p := fun n => IsXSmooth X n)
    (f := fun n => f omega n)]


theorem roughSum_eq_sum_roughSet
    (omega : Omega) (X N : ℕ) :
    roughSum omega X N = ∑ n ∈ roughSet X N, f omega n := by
  classical
  rfl


theorem prime_dvd_le_of_mem_Icc
    {p n N : ℕ}
    (hn : n ∈ Finset.Icc 1 N) (hpn : p ∣ n) :
    p ≤ N := by
  have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
  have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
  exact (Nat.le_of_dvd hn_pos hpn).trans hnN




noncomputable def largePrimeInterval (X N : ℕ) : Finset ℕ :=
  (Finset.Icc (X + 1) N).filter (fun p => p.Prime)


theorem mem_largePrimeInterval {X N p : ℕ} :
    p ∈ largePrimeInterval X N ↔ p.Prime ∧ X < p ∧ p ≤ N := by
  rw [largePrimeInterval, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hXp, hpN⟩, hp⟩
    exact ⟨hp, Nat.lt_of_succ_le hXp, hpN⟩
  · rintro ⟨hp, hXp, hpN⟩
    exact ⟨⟨Nat.succ_le_of_lt hXp, hpN⟩, hp⟩



noncomputable def largePrimePairs (X N : ℕ) :
    Finset (Sigma fun _p : ℕ => ℕ) :=
  (largePrimeInterval X N).sigma fun p => Finset.Icc 1 (N / p)


theorem mem_largePrimePairs {X N : ℕ} {a : Sigma fun _p : ℕ => ℕ} :
    a ∈ largePrimePairs X N ↔
      a.1 ∈ largePrimeInterval X N ∧ a.2 ∈ Finset.Icc 1 (N / a.1) := by
  rw [largePrimePairs, Finset.mem_sigma]


theorem exists_largePrimeInterval_of_not_isXSmooth
    {X N n : ℕ}
    (hn : n ∈ Finset.Icc 1 N) (hrough : ¬ IsXSmooth X n) :
    ∃ p ∈ largePrimeInterval X N, p ∣ n := by
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one (Finset.mem_Icc.mp hn).1
  have hn_ne : n ≠ 0 := hn_pos.ne'
  rcases (not_isXSmooth_iff_exists_large_prime_of_ne_zero X n hn_ne).mp hrough with
    ⟨p, hp, hXp, hpn⟩
  exact
    ⟨p,
      (mem_largePrimeInterval (X := X) (N := N) (p := p)).mpr
        ⟨hp, hXp, prime_dvd_le_of_mem_Icc hn hpn⟩,
      hpn⟩








theorem large_prime_unique_of_lt_square
    {X N n p q : ℕ}
    (hN : N < X ^ 2)
    (hn : n ∈ Finset.Icc 1 N)
    (hp : p.Prime) (hXp : X < p) (hpn : p ∣ n)
    (hq : q.Prime) (hXq : X < q) (hqn : q ∣ n) :
    p = q := by
  by_contra hpq_ne
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq_ne
  have hpq_dvd : p * q ∣ n :=
    hcop.mul_dvd_of_dvd_of_dvd hpn hqn
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one (Finset.mem_Icc.mp hn).1
  have hpq_le_n : p * q ≤ n := Nat.le_of_dvd hn_pos hpq_dvd
  have hn_le_N : n ≤ N := (Finset.mem_Icc.mp hn).2
  have hpq_le_N : p * q ≤ N := hpq_le_n.trans hn_le_N
  have hXsq_lt_pq : X ^ 2 < p * q := by
    simpa [pow_two] using Nat.mul_lt_mul_of_lt_of_lt hXp hXq
  have hN_lt_pq : N < p * q := hN.trans hXsq_lt_pq
  exact not_lt_of_ge hpq_le_N hN_lt_pq



theorem isXSmooth_of_lt
    {X m : ℕ} (hmX : m < X) :
    IsXSmooth X m := by
  intro q hq
  exact (Nat.le_of_mem_primeFactors hq).trans hmX.le



theorem quotient_lt_X_of_le_div_large
    {X N p m : ℕ}
    (hN : N < X ^ 2) (hXp : X < p) (hm_le : m ≤ N / p) :
    m < X := by
  have hXpos : 0 < X := by
    by_contra hXnot
    have hXzero : X = 0 := Nat.eq_zero_of_not_pos hXnot
    simp [hXzero] at hN
  by_contra hm_not
  have hXm : X ≤ m := le_of_not_gt hm_not
  have hm_pos : 0 < m := lt_of_lt_of_le hXpos hXm
  have hmp_le_N : m * p ≤ N := Nat.mul_le_of_le_div p m N hm_le
  have hXsq_lt_mp : X ^ 2 < m * p := by
    simpa [pow_two] using Nat.mul_lt_mul_of_le_of_lt hXm hXp hm_pos
  exact not_lt_of_ge hmp_le_N (hN.trans hXsq_lt_mp)



theorem not_dvd_of_le_div_large
    {X N p m : ℕ}
    (hN : N < X ^ 2) (hXp : X < p) (hm_pos : 0 < m)
    (hm_le : m ≤ N / p) :
    ¬ p ∣ m := by
  have hmX : m < X := quotient_lt_X_of_le_div_large hN hXp hm_le
  exact Nat.not_dvd_of_pos_of_lt hm_pos (hmX.trans hXp)


theorem isXSmooth_of_le_div_large
    {X N p m : ℕ}
    (hN : N < X ^ 2) (hXp : X < p) (hm_le : m ≤ N / p) :
    IsXSmooth X m :=
  isXSmooth_of_lt (quotient_lt_X_of_le_div_large hN hXp hm_le)



noncomputable def largePrimeContribution
    (omega : Omega) (X N : ℕ) : ℝ :=
  ∑ p ∈ largePrimeInterval X N, eps omega p * S omega (N / p)







theorem largePrimeContribution_eq_pairSum
    (omega : Omega) {X N : ℕ} (hN : N < X ^ 2) :
    largePrimeContribution omega X N =
      ∑ p ∈ largePrimeInterval X N,
        ∑ m ∈ Finset.Icc 1 (N / p), f omega (p * m) := by
  unfold largePrimeContribution S
  refine Finset.sum_congr rfl fun p hp_mem => ?_
  rcases (mem_largePrimeInterval (X := X) (N := N) (p := p)).mp hp_mem with
    ⟨hp_prime, hXp, _⟩
  calc
    eps omega p * (∑ m ∈ Finset.Icc 1 (N / p), f omega m)
        = ∑ m ∈ Finset.Icc 1 (N / p), eps omega p * f omega m := by
          rw [Finset.mul_sum]
    _ = ∑ m ∈ Finset.Icc 1 (N / p), f omega (p * m) := by
          refine Finset.sum_congr rfl fun m hm_mem => ?_
          have hm_pos : 0 < m :=
            lt_of_lt_of_le zero_lt_one (Finset.mem_Icc.mp hm_mem).1
          have hm_le : m ≤ N / p := (Finset.mem_Icc.mp hm_mem).2
          have hpm : ¬ p ∣ m :=
            not_dvd_of_le_div_large hN hXp hm_pos hm_le
          exact (f_prime_mul_of_not_dvd omega hp_prime hm_pos hpm).symm


theorem largePrimePair_product_mem_roughSet
    {X N : ℕ}
    {a : Sigma fun _p : ℕ => ℕ}
    (ha : a ∈ largePrimePairs X N) :
    a.1 * a.2 ∈ roughSet X N := by
  rcases (mem_largePrimePairs (X := X) (N := N) (a := a)).mp ha with
    ⟨hp_mem, hm_mem⟩
  rcases (mem_largePrimeInterval (X := X) (N := N) (p := a.1)).mp hp_mem with
    ⟨hp_prime, hXp, _⟩
  have hm_pos : 0 < a.2 :=
    lt_of_lt_of_le zero_lt_one (Finset.mem_Icc.mp hm_mem).1
  have hm_le : a.2 ≤ N / a.1 := (Finset.mem_Icc.mp hm_mem).2
  have hmul_pos : 0 < a.1 * a.2 :=
    Nat.mul_pos hp_prime.pos hm_pos
  have hmul_le_N : a.1 * a.2 ≤ N := by
    simpa [mul_comm] using Nat.mul_le_of_le_div a.1 a.2 N hm_le
  have hnot_smooth : ¬ IsXSmooth X (a.1 * a.2) := by
    rw [not_isXSmooth_iff_exists_large_prime_of_ne_zero X (a.1 * a.2)
      hmul_pos.ne']
    exact ⟨a.1, hp_prime, hXp, dvd_mul_right a.1 a.2⟩
  rw [mem_roughSet]
  exact ⟨Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt hmul_pos, hmul_le_N⟩, hnot_smooth⟩







theorem largePrimePair_product_injective
    {X N : ℕ} (hN : N < X ^ 2)
    {a b : Sigma fun _p : ℕ => ℕ}
    (ha : a ∈ largePrimePairs X N)
    (hb : b ∈ largePrimePairs X N)
    (hab : a.1 * a.2 = b.1 * b.2) :
    a = b := by
  rcases a with ⟨p, m⟩
  rcases b with ⟨q, k⟩
  simp only at ha hb hab ⊢
  rcases (mem_largePrimePairs (X := X) (N := N)
      (a := (⟨p, m⟩ : Sigma fun _p : ℕ => ℕ))).mp ha with
    ⟨hp_mem, hm_mem⟩
  rcases (mem_largePrimePairs (X := X) (N := N)
      (a := (⟨q, k⟩ : Sigma fun _p : ℕ => ℕ))).mp hb with
    ⟨hq_mem, hk_mem⟩
  rcases (mem_largePrimeInterval (X := X) (N := N) (p := p)).mp hp_mem with
    ⟨hp_prime, hXp, _⟩
  rcases (mem_largePrimeInterval (X := X) (N := N) (p := q)).mp hq_mem with
    ⟨hq_prime, hXq, _⟩
  have hn_mem : p * m ∈ Finset.Icc 1 N :=
    (mem_roughSet.mp
      (largePrimePair_product_mem_roughSet
        (a := (⟨p, m⟩ : Sigma fun _p : ℕ => ℕ)) ha)).1
  have hpq : p = q := by
    exact large_prime_unique_of_lt_square
      (X := X) (N := N) (n := p * m) (p := p) (q := q)
      hN hn_mem
      hp_prime hXp (dvd_mul_right p m)
      hq_prime hXq ⟨k, hab⟩
  subst q
  have hmk : m = k := Nat.mul_left_cancel hp_prime.pos hab
  subst k
  rfl




theorem exists_largePrimePair_product_eq_of_mem_roughSet
    {X N n : ℕ}
    (hn : n ∈ roughSet X N) :
    ∃ a ∈ largePrimePairs X N, a.1 * a.2 = n := by
  rcases (mem_roughSet.mp hn) with ⟨hnIcc, hrough⟩
  rcases exists_largePrimeInterval_of_not_isXSmooth hnIcc hrough with
    ⟨p, hp_mem, hpn⟩
  let m : ℕ := n / p
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one (Finset.mem_Icc.mp hnIcc).1
  rcases (mem_largePrimeInterval (X := X) (N := N) (p := p)).mp hp_mem with
    ⟨hp_prime, _, _⟩
  have hp_le_n : p ≤ n := Nat.le_of_dvd hn_pos hpn
  have hm_pos : 0 < m := Nat.div_pos hp_le_n hp_prime.pos
  have hm_le : m ≤ N / p :=
    Nat.div_le_div_right (Finset.mem_Icc.mp hnIcc).2
  refine
    ⟨⟨p, m⟩,
      (mem_largePrimePairs (X := X) (N := N)
        (a := (⟨p, m⟩ : Sigma fun _p : ℕ => ℕ))).mpr
        ⟨hp_mem, Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt hm_pos, hm_le⟩⟩,
      ?_⟩
  dsimp [m]
  simpa [mul_comm] using (Nat.div_mul_cancel hpn)


theorem largePrimePair_sum_eq_roughSum
    (omega : Omega) {X N : ℕ} (hN : N < X ^ 2) :
    (∑ a ∈ largePrimePairs X N, f omega (a.1 * a.2)) =
      roughSum omega X N := by
  rw [roughSum_eq_sum_roughSet]
  exact Finset.sum_bij
    (fun a _ha => a.1 * a.2)
    (fun a ha => largePrimePair_product_mem_roughSet ha)
    (fun a₁ ha₁ a₂ ha₂ hEq =>
      largePrimePair_product_injective hN ha₁ ha₂ hEq)
    (fun n hn => by
      rcases exists_largePrimePair_product_eq_of_mem_roughSet hn with
        ⟨a, ha, hprod⟩
      exact ⟨a, ha, hprod⟩)
    (fun _ _ => rfl)







theorem roughSum_eq_largePrimeContribution
    (omega : Omega) {X N : ℕ} (hN : N < X ^ 2) :
    roughSum omega X N = largePrimeContribution omega X N := by
  rw [← largePrimePair_sum_eq_roughSum omega hN]
  rw [largePrimeContribution_eq_pairSum omega hN]
  rw [largePrimePairs, Finset.sum_sigma']






theorem S_eq_smoothSum_add_largePrimeContribution
    (omega : Omega) {X N : ℕ} (hN : N < X ^ 2) :
    S omega N = smoothSum omega X N + largePrimeContribution omega X N := by
  rw [S_eq_smoothSum_add_roughSum omega X N,
    roughSum_eq_largePrimeContribution omega hN]

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperShortMemoryCovariance.lean.
section

open MeasureTheory Filter
open scoped BigOperators ENNReal Topology

namespace Erdos
namespace Problem1144



























abbrev ShortMemoryCoeff := ℕ → ℕ → Omega → ℕ → ℝ


noncomputable def shortMemorySharpCovariance
    (bSet : ℕ → Finset ℕ) (coeff : ShortMemoryCoeff)
    (j : ℕ) (omega : Omega) (r s : ℕ) : ℝ :=
  ∑ b ∈ bSet j, coeff j r omega b * coeff j s omega b



noncomputable def shortMemoryEnergyOn
    (S : Finset ℕ) (coeff : ShortMemoryCoeff)
    (j r : ℕ) (omega : Omega) : ℝ :=
  ∑ b ∈ S, (coeff j r omega b) ^ 2


noncomputable def shortMemoryCovarianceOn
    (S : Finset ℕ) (coeff : ShortMemoryCoeff)
    (j : ℕ) (omega : Omega) (r s : ℕ) : ℝ :=
  ∑ b ∈ S, coeff j r omega b * coeff j s omega b







def ShortMemoryTridiagonalSupport
    (mesh : ℕ → ℕ) (bSet : ℕ → Finset ℕ)
    (coeff : ShortMemoryCoeff) : Prop :=
  ∀ j omega r s b,
    r ∈ Finset.Icc 1 (mesh j) →
    s ∈ Finset.Icc 1 (mesh j) →
    (r + 1 < s ∨ s + 1 < r) →
    b ∈ bSet j →
      coeff j r omega b = 0 ∨ coeff j s omega b = 0






noncomputable def shortMemoryCoreBoundaryCovariance
    (bSet : ℕ → Finset ℕ) (core boundary : ShortMemoryCoeff)
    (j : ℕ) (omega : Omega) (r s : ℕ) : ℝ :=
  shortMemorySharpCovariance bSet core j omega r s +
    shortMemorySharpCovariance bSet boundary j omega r s







structure ShortMemoryGoodCovMatrix
    (M : ℕ) (V rho : ℝ) (Sigma : ℕ → ℕ → ℝ) : Prop where
  diag_floor :
    ∀ r, r ∈ Finset.Icc 1 M → V ≤ Sigma r r
  row :
    ∀ r, r ∈ Finset.Icc 1 M →
      Finset.sum ((Finset.Icc 1 M).erase r) (fun s => |Sigma r s|) ≤
        rho * V


def shortMemoryGoodCovEvent
    (mesh : ℕ → ℕ) (V rho : ℕ → ℝ)
    (Sigma : ℕ → Omega → ℕ → ℕ → ℝ) (j : ℕ) : Set Omega :=
  {omega | ShortMemoryGoodCovMatrix (mesh j) (V j) (rho j) (Sigma j omega)}













structure ShortMemoryCovarianceCertificate where
  mesh : ℕ → ℕ
  bSet : ℕ → Finset ℕ
  coeff : ShortMemoryCoeff
  Sigma : ℕ → Omega → ℕ → ℕ → ℝ
  V : ℕ → ℝ
  rho : ℕ → ℝ
  errCov : ℕ → ℝ≥0∞
  sharp_cov_eq :
    ∀ j omega r s,
      Sigma j omega r s =
        shortMemorySharpCovariance bSet coeff j omega r s
  good_cov :
    ∀ j omega,
      ShortMemoryGoodCovMatrix (mesh j) (V j) (rho j) (Sigma j omega)
  prob_bad_cov :
    ∀ j, mu (shortMemoryGoodCovEvent mesh V rho Sigma j)ᶜ ≤ errCov j





end Problem1144
end Erdos

end
