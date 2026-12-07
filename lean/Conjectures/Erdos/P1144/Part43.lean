import Conjectures.Erdos.P1144.Part42
import Conjectures.Erdos.P1144.Part31
import Conjectures.Erdos.P1144.Part38
import Conjectures.Erdos.P1144.Part35
import Conjectures.Erdos.P1144.Part39
import Conjectures.Erdos.P1144.Part33
import Conjectures.Erdos.P1144.Part05

-- Adapted from Sigurd William Rachlew Høystad's Erdős #1144 proof.
-- https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6
-- Apache-2.0, see the original project license and third-party notices.

-- Adapted from Erdos/Problem1144/HarperOverlapShellAssembly.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section

private theorem overlapSmallFactors {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    a * r * r * r * b ≤ a * 1 * 1 * 1 * b := by
  gcongr














theorem exists_harper1144LogBallot_shell_pointwise_le :
    ∃ C > 0, ∃ J : Nat,
      ∀ start q d m y : Nat, J ≤ start → q + 1 ≤ d → 4 ≤ m →
        Problem520.harperBlockEndpoint (start + (d + m)) = y →
          ∀ t ∈ harperLowerVerticalBand,
            ∀ s ∈ harperLowerVerticalBand,
              (1 / 2 : Real) ^ (q + 1) < |t - s| →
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
                harperTwoHeightCorrelation y t s *
                    (harperTwoHeightCubeLaw y t s).real
                      (harper1144LogBallotCubeEvent y start (d + m) t ∩
                        harper1144LogBallotCubeEvent y start (d + m) s) ≤
                  C * (4 : Real) ^ start *
                    (2 : Real) ^ (q + 1) /
                    (((q + 1 : Nat) : Real) ^ (4 : Nat)) *
                    (5000 * (64 * (d : Real) + 4) ^ (2 : Nat) *
                      (m : Real)⁻¹) := by
  obtain ⟨B, hB, Jroot, hroot⟩ :=
    exists_harper1144LogBallot_rooted_commonPrefix_suffix_le
  obtain ⟨D, hD, Jcorr, hcorr⟩ :=
    exists_harperScheduledPrefixComplement_shell_le_four_pow_start
  let C : Real := B * D
  let J : Nat := max (Jroot + 1) Jcorr
  refine ⟨C, mul_pos hB hD, J, ?_⟩
  intro start q d m y hstart hqd hm hy t ht s hs hsep
    hfrequency hendpoint hcovariance hdriftFirst hdriftSecond
    hvarianceFirst hvarianceSecond
  have hstartRoot : Jroot + 1 ≤ start :=
    (le_max_left (Jroot + 1) Jcorr).trans hstart
  have hstartCorr : Jcorr ≤ start :=
    (le_max_right (Jroot + 1) Jcorr).trans hstart
  have hrooted := hroot start (q + 1) d m y hstartRoot
    (by omega) hqd hm hy.le t ht s hs hfrequency hendpoint hcovariance
      hdriftFirst hdriftSecond hvarianceFirst hvarianceSecond
  dsimp only at hrooted
  have hcomp := hcorr q start (q + 1) (d + m) y hstartCorr
    (by omega) (by omega) hy t ht s hs hsep
  have hleftNonneg :
      0 ≤ B * (2 : Real) ^ (q + 1) /
        (((q + 1 : Nat) : Real) ^ (4 : Nat)) := by positivity
  have hsuffixNonneg :
      0 ≤ 5000 * (64 * (d : Real) + 4) ^ (2 : Nat) *
        (m : Real)⁻¹ := by positivity
  calc
    harperTwoHeightCorrelation y t s *
          (harperTwoHeightCubeLaw y t s).real
            (harper1144LogBallotCubeEvent y start (d + m) t ∩
              harper1144LogBallotCubeEvent y start (d + m) s) ≤
        ((B * (2 : Real) ^ (q + 1) /
              (((q + 1 : Nat) : Real) ^ (4 : Nat))) *
            harperSubsetCorrelation y
              (Problem520.harperScheduledPrimeRangeFrom
                y start (q + 1))ᶜ t s) *
          (5000 * (64 * (d : Real) + 4) ^ (2 : Nat) *
            (m : Real)⁻¹) := hrooted
    _ ≤ ((B * (2 : Real) ^ (q + 1) /
              (((q + 1 : Nat) : Real) ^ (4 : Nat))) *
            (D * (4 : Real) ^ start)) *
          (5000 * (64 * (d : Real) + 4) ^ (2 : Nat) *
            (m : Real)⁻¹) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcomp hleftNonneg) hsuffixNonneg
    _ = C * (4 : Real) ^ start * (2 : Real) ^ (q + 1) /
          (((q + 1 : Nat) : Real) ^ (4 : Nat)) *
          (5000 * (64 * (d : Real) + 4) ^ (2 : Nat) *
            (m : Real)⁻¹) := by
      dsimp only [C]
      ring







theorem exists_harper1144LogBallot_naturalShell_pointwise_le :
    ∃ C > 0, ∃ J : Nat,
      ∀ start q d m y : Nat, J <= start -> q + 1 <= d -> 0 < m ->
        Problem520.harperBlockEndpoint (start + (d + m)) = y ->
          ∀ t ∈ harperLowerVerticalBand,
            ∀ s ∈ harperLowerVerticalBand,
              (1 / 2 : Real) ^ (q + 1) < |t - s| ->
                harperTwoHeightCorrelation y t s *
                    (harperTwoHeightCubeLaw y t s).real
                      (harper1144LogBallotCubeEvent y start (d + m) t ∩
                        harper1144LogBallotCubeEvent y start (d + m) s) <=
                  C * (4 : Real) ^ start *
                    (2 : Real) ^ (q + 1) /
                    (((q + 1 : Nat) : Real) ^ (4 : Nat)) *
                    ((((d + 1 : Nat) : Real) ^ (2 : Nat)) *
                      (m : Real)⁻¹) := by
  obtain ⟨B, hB, L, hL, Jroot, hroot⟩ :=
    exists_harper1144LogBallot_rooted_naturalSuffix_le
  obtain ⟨D, hD, Jcorr, hcorr⟩ :=
    exists_harperScheduledPrefixComplement_shell_le_four_pow_start
  let K : Real :=
    4 * Real.exp 4 * (4096 * 68 * (536 * L + 68))
  let C : Real := B * D * K
  let J : Nat := max Jroot Jcorr
  refine ⟨C, by dsimp only [C, K]; positivity, J, ?_⟩
  intro start q d m y hstart hqd hm hy t ht s hs hsep
  have hstartRoot : Jroot <= start :=
    (le_max_left Jroot Jcorr).trans hstart
  have hstartCorr : Jcorr <= start :=
    (le_max_right Jroot Jcorr).trans hstart
  have hyRoot : Problem520.harperBlockEndpoint (start + d + m) <= y := by
    simpa only [add_assoc] using hy.le
  have hrooted := hroot start q d m y hstartRoot hqd hm hyRoot
    t ht s hs hsep
  dsimp only at hrooted
  have hcomp := hcorr q start (q + 1) (d + m) y hstartCorr
    (by omega) (by omega) hy t ht s hs hsep
  have hleftNonneg :
      0 <= B * (2 : Real) ^ (q + 1) /
        (((q + 1 : Nat) : Real) ^ (4 : Nat)) := by positivity
  have hsuffixNonneg :
      0 <= 4 * Real.exp 4 *
        ((4096 * 68 * (536 * L + 68)) *
          (((d + 1 : Nat) : Real) ^ (2 : Nat)) * (m : Real)⁻¹) := by
    positivity
  calc
    harperTwoHeightCorrelation y t s *
          (harperTwoHeightCubeLaw y t s).real
            (harper1144LogBallotCubeEvent y start (d + m) t ∩
              harper1144LogBallotCubeEvent y start (d + m) s) <=
        ((B * (2 : Real) ^ (q + 1) /
              (((q + 1 : Nat) : Real) ^ (4 : Nat))) *
            harperSubsetCorrelation y
              (Problem520.harperScheduledPrimeRangeFrom
                y start (q + 1))ᶜ t s) *
          (4 * Real.exp 4 *
            ((4096 * 68 * (536 * L + 68)) *
              (((d + 1 : Nat) : Real) ^ (2 : Nat)) * (m : Real)⁻¹)) :=
        hrooted
    _ <= ((B * (2 : Real) ^ (q + 1) /
              (((q + 1 : Nat) : Real) ^ (4 : Nat))) *
            (D * (4 : Real) ^ start)) *
          (4 * Real.exp 4 *
            ((4096 * 68 * (536 * L + 68)) *
              (((d + 1 : Nat) : Real) ^ (2 : Nat)) * (m : Real)⁻¹)) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcomp hleftNonneg) hsuffixNonneg
    _ = C * (4 : Real) ^ start * (2 : Real) ^ (q + 1) /
          (((q + 1 : Nat) : Real) ^ (4 : Nat)) *
          ((((d + 1 : Nat) : Real) ^ (2 : Nat)) * (m : Real)⁻¹) := by
      dsimp only [C, K]
      ring



theorem integral_harper1144OverlapShell_le_of_naturalRooted_bound
    (q start d m : Nat) (C : Real) (hC : 0 <= C)
    (f : Real × Real -> Real) (hfNonneg : ∀ ts, 0 <= f ts)
    (hpoint : ∀ ts ∈ harperLowerVerticalBand ×ˢ harperLowerVerticalBand,
      ts ∈ harper1144OverlapShell q ->
        f ts <= C * (4 : Real) ^ start * (2 : Real) ^ (q + 1) /
          (((q + 1 : Nat) : Real) ^ (4 : Nat)) *
          ((((d + 1 : Nat) : Real) ^ (2 : Nat)) * (m : Real)⁻¹)) :
    (∫ ts in harper1144OverlapShell q, f ts
        ∂(volume.restrict harperLowerVerticalBand).prod
          (volume.restrict harperLowerVerticalBand)) <=
      (2 * C / 3) * (4 : Real) ^ start /
        (((q + 1 : Nat) : Real) ^ (4 : Nat)) *
        ((((d + 1 : Nat) : Real) ^ (2 : Nat)) * (m : Real)⁻¹) := by
  let nu : Measure Real := volume.restrict harperLowerVerticalBand
  let mu : Measure (Real × Real) := nu.prod nu
  let M : Real := C * (4 : Real) ^ start * (2 : Real) ^ (q + 1) /
    (((q + 1 : Nat) : Real) ^ (4 : Nat)) *
    ((((d + 1 : Nat) : Real) ^ (2 : Nat)) * (m : Real)⁻¹)
  have hbandFinite : volume harperLowerVerticalBand ≠ ∞ := by
    simp [harperLowerVerticalBand, Real.volume_Icc]
  letI : IsFiniteMeasure nu := isFiniteMeasure_restrict.2 hbandFinite
  have hband : ∀ᵐ ts ∂mu,
      ts ∈ harperLowerVerticalBand ×ˢ harperLowerVerticalBand := by
    rw [Measure.ae_prod_mem_iff_ae_ae_mem
      (measurableSet_harperLowerVerticalBand.prod
        measurableSet_harperLowerVerticalBand)]
    filter_upwards [ae_restrict_mem measurableSet_harperLowerVerticalBand]
      with t ht
    filter_upwards [ae_restrict_mem measurableSet_harperLowerVerticalBand]
      with s hs
    exact ⟨ht, hs⟩
  have hstripFinite : mu (harper1144OverlapShell q) < ∞ :=
    measure_lt_top _ _
  have hnorm :
      ‖∫ ts in harper1144OverlapShell q, f ts ∂mu‖ <=
        M * mu.real (harper1144OverlapShell q) := by
    apply norm_setIntegral_le_of_norm_le_const_ae' hstripFinite
    filter_upwards [hband] with ts hts
    rw [Real.norm_eq_abs, abs_of_nonneg (hfNonneg ts)]
    exact hpoint ts hts
  have hintegralNonneg :
      0 <= ∫ ts in harper1144OverlapShell q, f ts ∂mu :=
    integral_nonneg_of_ae (ae_of_all _ fun ts => hfNonneg ts)
  have hmeasure := measureReal_harper1144OverlapShell_le q
  have hMnonneg : 0 <= M := by
    dsimp only [M]
    positivity
  calc
    (∫ ts in harper1144OverlapShell q, f ts ∂
        (volume.restrict harperLowerVerticalBand).prod
          (volume.restrict harperLowerVerticalBand)) =
        ∫ ts in harper1144OverlapShell q, f ts ∂mu := by rfl
    _ <= ‖∫ ts in harper1144OverlapShell q, f ts ∂mu‖ := by
      rw [Real.norm_eq_abs, abs_of_nonneg hintegralNonneg]
    _ <= M * mu.real (harper1144OverlapShell q) := hnorm
    _ <= M * ((1 / 3 : Real) * ((2 : Real) ^ q)⁻¹) := by
      exact mul_le_mul_of_nonneg_left (by simpa only [mu, nu] using hmeasure)
        hMnonneg
    _ = (2 * C / 3) * (4 : Real) ^ start /
          (((q + 1 : Nat) : Real) ^ (4 : Nat)) *
          ((((d + 1 : Nat) : Real) ^ (2 : Nat)) * (m : Real)⁻¹) := by
      dsimp only [M]
      have hpow : (2 : Real) ^ q ≠ 0 := by positivity
      rw [pow_succ]
      field_simp



theorem harper1144_naturalShell_numeric_le_weight
    {n q : Nat} (hq : q + 2 <= n) :
    (2 / 3 : Real) /
          (((q + 1 : Nat) : Real) ^ (4 : Nat)) *
        ((((q + 2 : Nat) : Real) ^ (2 : Nat)) *
          ((n - (q + 1) : Nat) : Real)⁻¹) <=
      8 * harper1144OverlapShellWeight n q := by
  let a : Real := ((q + 1 : Nat) : Real)
  let m : Real := ((n - (q + 1) : Nat) : Real)
  have ha : 0 < a := by dsimp only [a]; positivity
  have hmNat : 0 < n - (q + 1) := by omega
  have hm : 0 < m := by
    change (0 : Real) < ((n - (q + 1) : Nat) : Real)
    exact_mod_cast hmNat
  have hmOne : 1 <= m := by
    change (1 : Real) <= ((n - (q + 1) : Nat) : Real)
    exact_mod_cast hmNat
  have hqLinear : ((q + 2 : Nat) : Real) <= 2 * a := by
    dsimp only [a]
    exact_mod_cast (show q + 2 <= 2 * (q + 1) by omega)
  have hqSquare :
      (((q + 2 : Nat) : Real) ^ (2 : Nat)) <= 4 * a ^ (2 : Nat) := by
    nlinarith [sq_nonneg (((q + 2 : Nat) : Real)), sq_nonneg a]
  have htailNat : n - q + 1 = (n - (q + 1)) + 2 := by omega
  have htail : ((n - q + 1 : Nat) : Real) = m + 2 := by
    dsimp only [m]
    exact_mod_cast htailNat
  have hmInvLe : m⁻¹ <= 1 := (inv_le_one₀ hm).2 hmOne
  have hinvTail : m⁻¹ <= 3 * (m + 2)⁻¹ := by
    rw [show 3 * (m + 2)⁻¹ = 3 / (m + 2) by
      rw [div_eq_mul_inv]]
    apply (le_div_iff₀ (by linarith : 0 < m + 2)).2
    have hmne : m ≠ 0 := ne_of_gt hm
    have hid : m⁻¹ * (m + 2) = 1 + 2 * m⁻¹ := by
      field_simp
    rw [hid]
    linarith
  unfold harper1144OverlapShellWeight
  calc
    (2 / 3 : Real) /
          (((q + 1 : Nat) : Real) ^ (4 : Nat)) *
        ((((q + 2 : Nat) : Real) ^ (2 : Nat)) *
          ((n - (q + 1) : Nat) : Real)⁻¹) <=
        (2 / 3 : Real) /
          (((q + 1 : Nat) : Real) ^ (4 : Nat)) *
        ((4 * (((q + 1 : Nat) : Real) ^ (2 : Nat))) *
          (3 * ((((n - q + 1 : Nat) : Real)))⁻¹)) := by
      have hleft : 0 <= (2 / 3 : Real) /
          (((q + 1 : Nat) : Real) ^ (4 : Nat)) := by positivity
      apply mul_le_mul_of_nonneg_left _ hleft
      apply mul_le_mul hqSquare (by simpa only [htail] using hinvTail)
        (by positivity) (by positivity)
    _ = 8 *
        ((((q + 1 : Nat) : Real) ^ (2 : Nat)) *
          (((n - (q + 1) : Nat) : Real) + 2))⁻¹ := by
      rw [htail]
      field_simp
      ring
    _ = 8 *
        ((((q + 1 : Nat) : Real) ^ (2 : Nat)) *
          ((n - q + 1 : Nat) : Real))⁻¹ := by rw [htail]



theorem exists_harper1144LogBallot_fixedStart_naturalShell_integral_le :
    ∃ C > 0, ∃ J : Nat, ∀ start : Nat, J <= start ->
      ∀ n q : Nat, q + 2 <= n ->
        let y := Problem520.harperBlockEndpoint (start + n)
        (∫ ts in harper1144OverlapShell q,
            harperTwoHeightCorrelation y ts.1 ts.2 *
              (harperTwoHeightCubeLaw y ts.1 ts.2).real
                (harper1144LogBallotCubeEvent y start n ts.1 ∩
                  harper1144LogBallotCubeEvent y start n ts.2)
          ∂(volume.restrict harperLowerVerticalBand).prod
            (volume.restrict harperLowerVerticalBand)) <=
          C * (4 : Real) ^ start *
            harper1144OverlapShellWeight n q := by
  obtain ⟨C₀, hC₀, J, hpoint⟩ :=
    exists_harper1144LogBallot_naturalShell_pointwise_le
  refine ⟨8 * C₀, by positivity, J, ?_⟩
  intro start hstart n q hq
  dsimp only
  let d : Nat := q + 1
  let m : Nat := n - (q + 1)
  let y : Nat := Problem520.harperBlockEndpoint (start + n)
  have hm : 0 < m := by dsimp only [m]; omega
  have hsum : d + m = n := by dsimp only [d, m]; omega
  let f : Real × Real -> Real := fun ts =>
    harperTwoHeightCorrelation y ts.1 ts.2 *
      (harperTwoHeightCubeLaw y ts.1 ts.2).real
        (harper1144LogBallotCubeEvent y start n ts.1 ∩
          harper1144LogBallotCubeEvent y start n ts.2)
  have hfNonneg : ∀ ts, 0 <= f ts := fun ts =>
    mul_nonneg (harperTwoHeightCorrelation_pos y ts.1 ts.2).le
      measureReal_nonneg
  have hpoint' : ∀ ts ∈
      harperLowerVerticalBand ×ˢ harperLowerVerticalBand,
      ts ∈ harper1144OverlapShell q ->
        f ts <= C₀ * (4 : Real) ^ start * (2 : Real) ^ (q + 1) /
          (((q + 1 : Nat) : Real) ^ (4 : Nat)) *
          ((((d + 1 : Nat) : Real) ^ (2 : Nat)) * (m : Real)⁻¹) := by
    intro ts hband hshell
    have hsepInv := (mem_harper1144OverlapShell_iff.mp hshell).1
    have hsep : (1 / 2 : Real) ^ (q + 1) < |ts.1 - ts.2| := by
      rw [show (1 / 2 : Real) = (2 : Real)⁻¹ by norm_num, inv_pow]
      exact hsepInv
    have hyEq :
        Problem520.harperBlockEndpoint (start + (d + m)) = y := by
      dsimp only [y]
      rw [hsum]
    have hmain := hpoint start q d m y hstart (by simp [d]) hm
      hyEq ts.1 hband.1 ts.2 hband.2 hsep
    simpa only [f, hsum] using hmain
  have hintegral :=
    integral_harper1144OverlapShell_le_of_naturalRooted_bound
      q start d m C₀ hC₀.le f hfNonneg hpoint'
  have hnumeric := harper1144_naturalShell_numeric_le_weight hq
  have hfactor :
      (2 * C₀ / 3) * (4 : Real) ^ start /
          (((q + 1 : Nat) : Real) ^ (4 : Nat)) *
          ((((d + 1 : Nat) : Real) ^ (2 : Nat)) * (m : Real)⁻¹) <=
        (8 * C₀) * (4 : Real) ^ start *
          harper1144OverlapShellWeight n q := by
    dsimp only [d, m]
    have hmul : 0 <= C₀ * (4 : Real) ^ start := by positivity
    rw [show q + 1 + 1 = q + 2 by omega]
    calc
      (2 * C₀ / 3) * (4 : Real) ^ start /
            (((q + 1 : Nat) : Real) ^ (4 : Nat)) *
            ((((q + 1 + 1 : Nat) : Real) ^ (2 : Nat)) *
              ((n - (q + 1) : Nat) : Real)⁻¹) =
          (C₀ * (4 : Real) ^ start) *
            ((2 / 3 : Real) /
              (((q + 1 : Nat) : Real) ^ (4 : Nat)) *
              ((((q + 2 : Nat) : Real) ^ (2 : Nat)) *
                ((n - (q + 1) : Nat) : Real)⁻¹)) := by
        ring
      _ <= (C₀ * (4 : Real) ^ start) *
          (8 * harper1144OverlapShellWeight n q) :=
        mul_le_mul_of_nonneg_left hnumeric hmul
      _ = (8 * C₀) * (4 : Real) ^ start *
          harper1144OverlapShellWeight n q := by ring
  exact hintegral.trans (by simpa only [f, y, hsum] using hfactor)



theorem integral_harper1144OverlapShell_le_of_bound
    (q : Nat) (M : Real) (hM : 0 <= M)
    (f : Real × Real -> Real) (hfNonneg : ∀ ts, 0 <= f ts)
    (hpoint : ∀ ts ∈ harperLowerVerticalBand ×ˢ harperLowerVerticalBand,
      ts ∈ harper1144OverlapShell q -> f ts <= M) :
    (∫ ts in harper1144OverlapShell q, f ts
        ∂(volume.restrict harperLowerVerticalBand).prod
          (volume.restrict harperLowerVerticalBand)) <=
      M * ((1 / 3 : Real) * ((2 : Real) ^ q)⁻¹) := by
  let nu : Measure Real := volume.restrict harperLowerVerticalBand
  let mu : Measure (Real × Real) := nu.prod nu
  have hbandFinite : volume harperLowerVerticalBand ≠ ∞ := by
    simp [harperLowerVerticalBand, Real.volume_Icc]
  letI : IsFiniteMeasure nu := isFiniteMeasure_restrict.2 hbandFinite
  have hband : ∀ᵐ ts ∂mu,
      ts ∈ harperLowerVerticalBand ×ˢ harperLowerVerticalBand := by
    rw [Measure.ae_prod_mem_iff_ae_ae_mem
      (measurableSet_harperLowerVerticalBand.prod
        measurableSet_harperLowerVerticalBand)]
    filter_upwards [ae_restrict_mem measurableSet_harperLowerVerticalBand]
      with t ht
    filter_upwards [ae_restrict_mem measurableSet_harperLowerVerticalBand]
      with s hs
    exact ⟨ht, hs⟩
  have hstripFinite : mu (harper1144OverlapShell q) < ∞ :=
    measure_lt_top _ _
  have hnorm :
      ‖∫ ts in harper1144OverlapShell q, f ts ∂mu‖ <=
        M * mu.real (harper1144OverlapShell q) := by
    apply norm_setIntegral_le_of_norm_le_const_ae' hstripFinite
    filter_upwards [hband] with ts hts
    rw [Real.norm_eq_abs, abs_of_nonneg (hfNonneg ts)]
    exact hpoint ts hts
  have hintegralNonneg :
      0 <= ∫ ts in harper1144OverlapShell q, f ts ∂mu :=
    integral_nonneg_of_ae (ae_of_all _ fun ts => hfNonneg ts)
  have hmeasure := measureReal_harper1144OverlapShell_le q
  calc
    (∫ ts in harper1144OverlapShell q, f ts ∂
        (volume.restrict harperLowerVerticalBand).prod
          (volume.restrict harperLowerVerticalBand)) =
        ∫ ts in harper1144OverlapShell q, f ts ∂mu := by rfl
    _ <= ‖∫ ts in harper1144OverlapShell q, f ts ∂mu‖ := by
      rw [Real.norm_eq_abs, abs_of_nonneg hintegralNonneg]
    _ <= M * mu.real (harper1144OverlapShell q) := hnorm
    _ <= M * ((1 / 3 : Real) * ((2 : Real) ^ q)⁻¹) :=
      mul_le_mul_of_nonneg_left
        (by simpa only [mu, nu] using hmeasure) hM




theorem exists_harper1144LogBallot_fixedStart_terminalShell_integral_le :
    ∃ C > 0, ∃ J : Nat, ∀ start : Nat, J <= start ->
      ∀ n : Nat, 0 < n ->
        let y := Problem520.harperBlockEndpoint (start + n)
        (∫ ts in harper1144OverlapShell (n - 1),
            harperTwoHeightCorrelation y ts.1 ts.2 *
              (harperTwoHeightCubeLaw y ts.1 ts.2).real
                (harper1144LogBallotCubeEvent y start n ts.1 ∩
                  harper1144LogBallotCubeEvent y start n ts.2)
          ∂(volume.restrict harperLowerVerticalBand).prod
            (volume.restrict harperLowerVerticalBand)) <=
          C * (4 : Real) ^ start *
            harper1144OverlapShellWeight n (n - 1) := by
  obtain ⟨C₀, hC₀, J, hterminal⟩ :=
    exists_harperTerminalCapped_correlation_probability_le_powTwo_mul_four_pow_div_sq
  refine ⟨4 * C₀ / 3, by positivity, J, ?_⟩
  intro start hstart n hn
  dsimp only
  let y := Problem520.harperBlockEndpoint (start + n)
  let f : Real × Real -> Real := fun ts =>
    harperTwoHeightCorrelation y ts.1 ts.2 *
      (harperTwoHeightCubeLaw y ts.1 ts.2).real
        (harper1144LogBallotCubeEvent y start n ts.1 ∩
          harper1144LogBallotCubeEvent y start n ts.2)
  let M : Real := C₀ * (2 : Real) ^ n * (n : Real)⁻¹ *
    (n : Real)⁻¹ * (n : Real)⁻¹ * (n : Real)⁻¹ *
      (4 : Real) ^ start
  have hfNonneg : ∀ ts, 0 <= f ts := fun ts =>
    mul_nonneg (harperTwoHeightCorrelation_pos y ts.1 ts.2).le
      measureReal_nonneg
  have hM : 0 <= M := by dsimp only [M]; positivity
  have hpoint : ∀ ts ∈
      harperLowerVerticalBand ×ˢ harperLowerVerticalBand,
      ts ∈ harper1144OverlapShell (n - 1) -> f ts <= M := by
    intro ts hband _hshell
    have hmeasure :
        (harperTwoHeightCubeLaw y ts.1 ts.2).real
            (harper1144LogBallotCubeEvent y start n ts.1 ∩
              harper1144LogBallotCubeEvent y start n ts.2) <=
          (harperTwoHeightCubeLaw y ts.1 ts.2).real
            (harperTerminalCappedCentralLowerBallotCubeEvent
                  y start n ts.1 ∩
              harperTerminalCappedCentralLowerBallotCubeEvent
                  y start n ts.2) :=
      measureReal_mono
        (harper1144LogBallotCubeEvent_inter_subset_terminalCapped
          y start n ts.1 ts.2 hn)
    have hbase := hterminal start n y hstart hn rfl
      ts.1 hband.1 ts.2 hband.2
    calc
      f ts <= harperTwoHeightCorrelation y ts.1 ts.2 *
          (harperTwoHeightCubeLaw y ts.1 ts.2).real
            (harperTerminalCappedCentralLowerBallotCubeEvent
                  y start n ts.1 ∩
              harperTerminalCappedCentralLowerBallotCubeEvent
                  y start n ts.2) :=
        mul_le_mul_of_nonneg_left hmeasure
          (harperTwoHeightCorrelation_pos y ts.1 ts.2).le
      _ <= M := by simpa only [M, y] using hbase
  have hintegral := integral_harper1144OverlapShell_le_of_bound
    (n - 1) M hM f hfNonneg hpoint
  have hnR : (0 : Real) < n := by exact_mod_cast hn
  have hnOne : (1 : Real) <= n := by exact_mod_cast hn
  have hinvLe : (n : Real)⁻¹ <= 1 := (inv_le_one₀ hnR).2 hnOne
  have hpowCancel :
      (2 : Real) ^ n * ((2 : Real) ^ (n - 1))⁻¹ = 2 := by
    have hnSplit : n = (n - 1) + 1 := by omega
    have hpowN : (2 : Real) ^ n = (2 : Real) ^ (n - 1) * 2 := by
      exact (congrArg (fun k : Nat => (2 : Real) ^ k) hnSplit).trans
        (pow_succ (2 : Real) (n - 1))
    rw [hpowN]
    field_simp
  have hweight :
      harper1144OverlapShellWeight n (n - 1) =
        (((n : Real) ^ (2 : Nat)) * 2)⁻¹ := by
    unfold harper1144OverlapShellWeight
    have hfirst : n - 1 + 1 = n := by omega
    have hsecond : n - (n - 1) + 1 = 2 := by omega
    rw [hfirst, hsecond]
    norm_num
  have hfinal :
      M * ((1 / 3 : Real) * ((2 : Real) ^ (n - 1))⁻¹) <=
        (4 * C₀ / 3) * (4 : Real) ^ start *
          harper1144OverlapShellWeight n (n - 1) := by
    rw [hweight]
    dsimp only [M]
    have hsq : (n : Real)⁻¹ * (n : Real)⁻¹ <= 1 := by
      have hinvNonneg : 0 <= (n : Real)⁻¹ := by positivity
      nlinarith [mul_nonneg hinvNonneg (sub_nonneg.mpr hinvLe)]
    have hnonneg : 0 <=
        (2 * C₀ / 3) * (4 : Real) ^ start *
          ((n : Real)⁻¹ * (n : Real)⁻¹) := by positivity
    calc
      C₀ * (2 : Real) ^ n * (n : Real)⁻¹ *
            (n : Real)⁻¹ * (n : Real)⁻¹ * (n : Real)⁻¹ *
            (4 : Real) ^ start *
            ((1 / 3 : Real) * ((2 : Real) ^ (n - 1))⁻¹) =
          (2 * C₀ / 3) * (4 : Real) ^ start *
            ((n : Real)⁻¹ * (n : Real)⁻¹) *
            ((n : Real)⁻¹ * (n : Real)⁻¹) := by
        calc
          _ = (C₀ / 3 * (4 : Real) ^ start *
                ((n : Real)⁻¹ * (n : Real)⁻¹) *
                ((n : Real)⁻¹ * (n : Real)⁻¹)) *
              ((2 : Real) ^ n * ((2 : Real) ^ (n - 1))⁻¹) := by
            ring
          _ = _ := by rw [hpowCancel]; ring
      _ <= (2 * C₀ / 3) * (4 : Real) ^ start *
            ((n : Real)⁻¹ * (n : Real)⁻¹) * 1 := by
        gcongr
      _ = (4 * C₀ / 3) * (4 : Real) ^ start *
          (((n : Real) ^ (2 : Nat)) * 2)⁻¹ := by
        field_simp
        ring
  exact hintegral.trans (by simpa only [f, y] using hfinal)




def Harper1144TwoHeightFixedStartOverlapShellStatement : Prop :=
  ∃ C > 0, ∃ start : Nat, ∀ n : Nat, 0 < n ->
    let y := Problem520.harperBlockEndpoint (start + n)
    ∀ r < n,
      (∫ ts in harper1144OverlapShell r,
          harperTwoHeightCorrelation y ts.1 ts.2 *
            (harperTwoHeightCubeLaw y ts.1 ts.2).real
              (harper1144LogBallotCubeEvent y start n ts.1 ∩
                harper1144LogBallotCubeEvent y start n ts.2)
        ∂(volume.restrict harperLowerVerticalBand).prod
          (volume.restrict harperLowerVerticalBand)) <=
        C * harper1144OverlapShellWeight n r



theorem harper1144TwoHeightFixedStartOverlapShellStatement_unconditional :
    Harper1144TwoHeightFixedStartOverlapShellStatement := by
  obtain ⟨C₀, hC₀, J₀, hnatural⟩ :=
    exists_harper1144LogBallot_fixedStart_naturalShell_integral_le
  obtain ⟨C₁, hC₁, J₁, hterminal⟩ :=
    exists_harper1144LogBallot_fixedStart_terminalShell_integral_le
  let start : Nat := max J₀ J₁
  let C : Real := (C₀ + C₁) * (4 : Real) ^ start
  refine ⟨C, by dsimp only [C]; positivity, start, ?_⟩
  intro n hn
  dsimp only
  let y := Problem520.harperBlockEndpoint (start + n)
  intro r hr
  have hstart₀ : J₀ <= start := le_max_left _ _
  have hstart₁ : J₁ <= start := le_max_right _ _
  by_cases hnonterminal : r + 2 <= n
  · have hmain := hnatural start hstart₀ n r hnonterminal
    have hweight := harper1144OverlapShellWeight_nonneg n r
    calc
      (∫ ts in harper1144OverlapShell r,
          harperTwoHeightCorrelation y ts.1 ts.2 *
            (harperTwoHeightCubeLaw y ts.1 ts.2).real
              (harper1144LogBallotCubeEvent y start n ts.1 ∩
                harper1144LogBallotCubeEvent y start n ts.2)
        ∂(volume.restrict harperLowerVerticalBand).prod
          (volume.restrict harperLowerVerticalBand)) <=
          C₀ * (4 : Real) ^ start *
            harper1144OverlapShellWeight n r := by
        simpa only [y] using hmain
      _ <= (C₀ + C₁) * (4 : Real) ^ start *
            harper1144OverlapShellWeight n r := by
        have : C₀ <= C₀ + C₁ := by linarith
        gcongr
      _ = C * harper1144OverlapShellWeight n r := by
        dsimp only [C]
  · have hrLast : r = n - 1 := by omega
    subst r
    have hmain := hterminal start hstart₁ n hn
    have hweight := harper1144OverlapShellWeight_nonneg n (n - 1)
    calc
      (∫ ts in harper1144OverlapShell (n - 1),
          harperTwoHeightCorrelation y ts.1 ts.2 *
            (harperTwoHeightCubeLaw y ts.1 ts.2).real
              (harper1144LogBallotCubeEvent y start n ts.1 ∩
                harper1144LogBallotCubeEvent y start n ts.2)
        ∂(volume.restrict harperLowerVerticalBand).prod
          (volume.restrict harperLowerVerticalBand)) <=
          C₁ * (4 : Real) ^ start *
            harper1144OverlapShellWeight n (n - 1) := by
        simpa only [y] using hmain
      _ <= (C₀ + C₁) * (4 : Real) ^ start *
            harper1144OverlapShellWeight n (n - 1) := by
        have : C₁ <= C₀ + C₁ := by linarith
        gcongr
      _ = C * harper1144OverlapShellWeight n (n - 1) := by
        dsimp only [C]



theorem exists_harper1144LogBallot_fixedStart_overlapShellSum_le :
    ∃ C > 0, ∃ start : Nat, ∀ n : Nat, 0 < n ->
      let y := Problem520.harperBlockEndpoint (start + n)
      let f : Real × Real -> Real := fun ts =>
        harperTwoHeightCorrelation y ts.1 ts.2 *
          (harperTwoHeightCubeLaw y ts.1 ts.2).real
            (harper1144LogBallotCubeEvent y start n ts.1 ∩
              harper1144LogBallotCubeEvent y start n ts.2)
      (∑ r ∈ Finset.range n,
        ∫ ts in harper1144OverlapShell r, f ts
          ∂(volume.restrict harperLowerVerticalBand).prod
            (volume.restrict harperLowerVerticalBand)) <=
        C * (n : Real)⁻¹ := by
  obtain ⟨C₀, hC₀, start, hshell⟩ :=
    harper1144TwoHeightFixedStartOverlapShellStatement_unconditional
  refine ⟨4 * C₀, by positivity, start, ?_⟩
  intro n hn
  dsimp only
  let y := Problem520.harperBlockEndpoint (start + n)
  let f : Real × Real -> Real := fun ts =>
    harperTwoHeightCorrelation y ts.1 ts.2 *
      (harperTwoHeightCubeLaw y ts.1 ts.2).real
        (harper1144LogBallotCubeEvent y start n ts.1 ∩
          harper1144LogBallotCubeEvent y start n ts.2)
  have hsum := sum_harper1144OverlapShell_integrals_le_of_bound
    n hn C₀ hC₀.le f (fun r hr => by
      simpa only [f, y] using hshell n hn r hr)
  simpa only [f, y] using hsum



theorem exists_harper1144LogBallot_fixedStart_nearDiagonal_uniform_le :
    ∃ C > 0, ∃ J : Nat, ∀ start : Nat, J <= start ->
      ∀ n : Nat, 0 < n ->
        let y := Problem520.harperBlockEndpoint (start + n)
        (∫ ts in harperTerminalNearDiagonalStrip n,
            harperTwoHeightCorrelation y ts.1 ts.2 *
              (harperTwoHeightCubeLaw y ts.1 ts.2).real
                (harper1144LogBallotCubeEvent y start n ts.1 ∩
                  harper1144LogBallotCubeEvent y start n ts.2)
          ∂(volume.restrict harperLowerVerticalBand).prod
            (volume.restrict harperLowerVerticalBand)) <=
          C * (4 : Real) ^ start * (n : Real)⁻¹ := by
  obtain ⟨C₀, hC₀, J, hterminal⟩ :=
    exists_harperTerminalCapped_correlation_probability_le_powTwo_mul_four_pow_div_sq
  refine ⟨C₀ / 3, by positivity, J, ?_⟩
  intro start hstart n hn
  dsimp only
  let y := Problem520.harperBlockEndpoint (start + n)
  let f : Real × Real -> Real := fun ts =>
    harperTwoHeightCorrelation y ts.1 ts.2 *
      (harperTwoHeightCubeLaw y ts.1 ts.2).real
        (harper1144LogBallotCubeEvent y start n ts.1 ∩
          harper1144LogBallotCubeEvent y start n ts.2)
  let K : Real := C₀ * (4 : Real) ^ start
  have hK : 0 <= K := by dsimp only [K]; positivity
  have hnR : (0 : Real) < n := by exact_mod_cast hn
  have hnOne : (1 : Real) <= n := by exact_mod_cast hn
  have hinvLe : (n : Real)⁻¹ <= 1 := (inv_le_one₀ hnR).2 hnOne
  have hbound : ∀ ts,
      ts.1 ∈ harperLowerVerticalBand ->
      ts.2 ∈ harperLowerVerticalBand ->
      f ts <= K * (2 : Real) ^ n * (n : Real)⁻¹ := by
    intro ts ht hs
    have hmeasure :
        (harperTwoHeightCubeLaw y ts.1 ts.2).real
            (harper1144LogBallotCubeEvent y start n ts.1 ∩
              harper1144LogBallotCubeEvent y start n ts.2) <=
          (harperTwoHeightCubeLaw y ts.1 ts.2).real
            (harperTerminalCappedCentralLowerBallotCubeEvent
                  y start n ts.1 ∩
              harperTerminalCappedCentralLowerBallotCubeEvent
                  y start n ts.2) :=
      measureReal_mono
        (harper1144LogBallotCubeEvent_inter_subset_terminalCapped
          y start n ts.1 ts.2 hn)
    have hbase := hterminal start n y hstart hn rfl
      ts.1 ht ts.2 hs
    calc
      f ts <= harperTwoHeightCorrelation y ts.1 ts.2 *
          (harperTwoHeightCubeLaw y ts.1 ts.2).real
            (harperTerminalCappedCentralLowerBallotCubeEvent
                  y start n ts.1 ∩
              harperTerminalCappedCentralLowerBallotCubeEvent
                  y start n ts.2) :=
        mul_le_mul_of_nonneg_left hmeasure
          (harperTwoHeightCorrelation_pos y ts.1 ts.2).le
      _ <= C₀ * (2 : Real) ^ n * (n : Real)⁻¹ *
            (n : Real)⁻¹ * (n : Real)⁻¹ * (n : Real)⁻¹ *
              (4 : Real) ^ start := hbase
      _ <= C₀ * (2 : Real) ^ n * (n : Real)⁻¹ * 1 * 1 * 1 *
              (4 : Real) ^ start := by
        exact overlapSmallFactors (by positivity) (by positivity) (by positivity) hinvLe
      _ = K * (2 : Real) ^ n * (n : Real)⁻¹ := by
        dsimp only [K]
        ring
  have hresult := integral_harperTerminalNearDiagonalStrip_le_of_bound
    n hn f K hK
    (fun ts => mul_nonneg
      (harperTwoHeightCorrelation_pos y ts.1 ts.2).le measureReal_nonneg)
    hbound
  calc
    (∫ ts in harperTerminalNearDiagonalStrip n,
        harperTwoHeightCorrelation
            (Problem520.harperBlockEndpoint (start + n)) ts.1 ts.2 *
          (harperTwoHeightCubeLaw
            (Problem520.harperBlockEndpoint (start + n)) ts.1 ts.2).real
            (harper1144LogBallotCubeEvent
                  (Problem520.harperBlockEndpoint (start + n)) start n ts.1 ∩
              harper1144LogBallotCubeEvent
                  (Problem520.harperBlockEndpoint (start + n)) start n ts.2)
      ∂(volume.restrict harperLowerVerticalBand).prod
        (volume.restrict harperLowerVerticalBand)) <=
        K / 3 * (n : Real)⁻¹ := by simpa only [f, y] using hresult
    _ = (C₀ / 3) * (4 : Real) ^ start * (n : Real)⁻¹ := by
      dsimp only [K]
      ring



theorem integral_harper1144OverlapShell_le_of_rooted_bound
    (q start d m : Nat) (C : Real) (hC : 0 ≤ C)
    (f : Real × Real → Real) (hfNonneg : ∀ ts, 0 ≤ f ts)
    (hpoint : ∀ ts ∈ harperLowerVerticalBand ×ˢ harperLowerVerticalBand,
      ts ∈ harper1144OverlapShell q →
        f ts ≤ C * (4 : Real) ^ start * (2 : Real) ^ (q + 1) /
          (((q + 1 : Nat) : Real) ^ (4 : Nat)) *
          (5000 * (64 * (d : Real) + 4) ^ (2 : Nat) *
            (m : Real)⁻¹)) :
    (∫ ts in harper1144OverlapShell q, f ts
        ∂(volume.restrict harperLowerVerticalBand).prod
          (volume.restrict harperLowerVerticalBand)) ≤
      (2 * C / 3) * (4 : Real) ^ start /
        (((q + 1 : Nat) : Real) ^ (4 : Nat)) *
        (5000 * (64 * (d : Real) + 4) ^ (2 : Nat) *
          (m : Real)⁻¹) := by
  let nu : Measure Real := volume.restrict harperLowerVerticalBand
  let mu : Measure (Real × Real) := nu.prod nu
  let M : Real := C * (4 : Real) ^ start * (2 : Real) ^ (q + 1) /
    (((q + 1 : Nat) : Real) ^ (4 : Nat)) *
    (5000 * (64 * (d : Real) + 4) ^ (2 : Nat) * (m : Real)⁻¹)
  have hbandFinite : volume harperLowerVerticalBand ≠ ∞ := by
    simp [harperLowerVerticalBand, Real.volume_Icc]
  letI : IsFiniteMeasure nu := isFiniteMeasure_restrict.2 hbandFinite
  have hband : ∀ᵐ ts ∂mu,
      ts ∈ harperLowerVerticalBand ×ˢ harperLowerVerticalBand := by
    rw [Measure.ae_prod_mem_iff_ae_ae_mem
      (measurableSet_harperLowerVerticalBand.prod
        measurableSet_harperLowerVerticalBand)]
    filter_upwards [ae_restrict_mem measurableSet_harperLowerVerticalBand]
      with t ht
    filter_upwards [ae_restrict_mem measurableSet_harperLowerVerticalBand]
      with s hs
    exact ⟨ht, hs⟩
  have hstripFinite : mu (harper1144OverlapShell q) < ∞ :=
    measure_lt_top _ _
  have hnorm :
      ‖∫ ts in harper1144OverlapShell q, f ts ∂mu‖ ≤
        M * mu.real (harper1144OverlapShell q) := by
    apply norm_setIntegral_le_of_norm_le_const_ae' hstripFinite
    filter_upwards [hband] with ts hts
    rw [Real.norm_eq_abs, abs_of_nonneg (hfNonneg ts)]
    exact hpoint ts hts
  have hintegralNonneg :
      0 ≤ ∫ ts in harper1144OverlapShell q, f ts ∂mu :=
    integral_nonneg_of_ae (ae_of_all _ fun ts ↦ hfNonneg ts)
  have hmeasure := measureReal_harper1144OverlapShell_le q
  have hMnonneg : 0 ≤ M := by
    dsimp only [M]
    positivity
  calc
    (∫ ts in harper1144OverlapShell q, f ts ∂
        (volume.restrict harperLowerVerticalBand).prod
          (volume.restrict harperLowerVerticalBand)) =
        ∫ ts in harper1144OverlapShell q, f ts ∂mu := by rfl
    _ ≤ ‖∫ ts in harper1144OverlapShell q, f ts ∂mu‖ := by
      rw [Real.norm_eq_abs, abs_of_nonneg hintegralNonneg]
    _ ≤ M * mu.real (harper1144OverlapShell q) := hnorm
    _ ≤ M * ((1 / 3 : Real) * ((2 : Real) ^ q)⁻¹) := by
      exact mul_le_mul_of_nonneg_left (by simpa only [mu, nu] using hmeasure)
        hMnonneg
    _ = (2 * C / 3) * (4 : Real) ^ start /
          (((q + 1 : Nat) : Real) ^ (4 : Nat)) *
          (5000 * (64 * (d : Real) + 4) ^ (2 : Nat) *
            (m : Real)⁻¹) := by
      dsimp only [M]
      have hpow : (2 : Real) ^ q ≠ 0 := by positivity
      rw [pow_succ]
      field_simp




theorem exists_harper1144LogBallotFixedStart_nearDiagonal_integral_le :
    ∃ C > 0, ∃ start : Nat, ∀ n : Nat, 0 < n →
      let y := Problem520.harperBlockEndpoint (start + n)
      (∫ ts in harperTerminalNearDiagonalStrip n,
          harperTwoHeightCorrelation y ts.1 ts.2 *
            (harperTwoHeightCubeLaw y ts.1 ts.2).real
              (harper1144LogBallotCubeEvent y start n ts.1 ∩
                harper1144LogBallotCubeEvent y start n ts.2)
        ∂(volume.restrict harperLowerVerticalBand).prod
          (volume.restrict harperLowerVerticalBand)) ≤
        C * (n : Real)⁻¹ := by
  obtain ⟨C₀, hC₀, J₀, hterminal⟩ :=
    exists_harperTerminalCapped_correlation_probability_le_powTwo_mul_four_pow_div_sq
  let C : Real := C₀ * (4 : Real) ^ J₀ / 3
  refine ⟨C, by dsimp only [C]; positivity, J₀, ?_⟩
  intro n hn
  dsimp only
  let y := Problem520.harperBlockEndpoint (J₀ + n)
  let f : Real × Real → Real := fun ts ↦
    harperTwoHeightCorrelation y ts.1 ts.2 *
      (harperTwoHeightCubeLaw y ts.1 ts.2).real
        (harper1144LogBallotCubeEvent y J₀ n ts.1 ∩
          harper1144LogBallotCubeEvent y J₀ n ts.2)
  have hpoint (ts : Real × Real)
      (ht : ts.1 ∈ harperLowerVerticalBand)
      (hs : ts.2 ∈ harperLowerVerticalBand) :
      f ts ≤ (C₀ * (4 : Real) ^ J₀) *
        (2 : Real) ^ n * (n : Real)⁻¹ := by
    have hmeasure :
        (harperTwoHeightCubeLaw y ts.1 ts.2).real
            (harper1144LogBallotCubeEvent y J₀ n ts.1 ∩
              harper1144LogBallotCubeEvent y J₀ n ts.2) ≤
          (harperTwoHeightCubeLaw y ts.1 ts.2).real
            (harperTerminalCappedCentralLowerBallotCubeEvent
                  y J₀ n ts.1 ∩
              harperTerminalCappedCentralLowerBallotCubeEvent
                  y J₀ n ts.2) :=
      measureReal_mono
        (harper1144LogBallotCubeEvent_inter_subset_terminalCapped
          y J₀ n ts.1 ts.2 hn)
    have hbase := hterminal J₀ n y le_rfl hn rfl ts.1 ht ts.2 hs
    have hnR : (1 : Real) ≤ n := by exact_mod_cast hn
    have hinvLe : (n : Real)⁻¹ ≤ 1 :=
      (inv_le_one₀ (by positivity)).2 hnR
    calc
      f ts ≤ harperTwoHeightCorrelation y ts.1 ts.2 *
          (harperTwoHeightCubeLaw y ts.1 ts.2).real
            (harperTerminalCappedCentralLowerBallotCubeEvent
                  y J₀ n ts.1 ∩
              harperTerminalCappedCentralLowerBallotCubeEvent
                  y J₀ n ts.2) :=
        mul_le_mul_of_nonneg_left hmeasure
          (harperTwoHeightCorrelation_pos y ts.1 ts.2).le
      _ ≤ C₀ * (2 : Real) ^ n * (n : Real)⁻¹ *
          (n : Real)⁻¹ * (n : Real)⁻¹ * (n : Real)⁻¹ *
            (4 : Real) ^ J₀ := hbase
      _ ≤ C₀ * (2 : Real) ^ n * (n : Real)⁻¹ *
          1 * 1 * 1 * (4 : Real) ^ J₀ := by
        exact overlapSmallFactors (by positivity) (by positivity) (by positivity) hinvLe
      _ = (C₀ * (4 : Real) ^ J₀) *
          (2 : Real) ^ n * (n : Real)⁻¹ := by ring
  have hintegral := integral_harperTerminalNearDiagonalStrip_le_of_bound
    n hn f (C₀ * (4 : Real) ^ J₀) (by positivity)
    (fun ts ↦ mul_nonneg
      (harperTwoHeightCorrelation_pos y ts.1 ts.2).le measureReal_nonneg)
    hpoint
  simpa only [f, y, C] using hintegral

end

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceNearFactors.lean.
section

open Filter
open scoped Topology

namespace Erdos.Problem1144
noncomputable section



theorem candidate_eventually_covarianceSchedule_small_order :
    ∀ᶠ T : ℝ in atTop,
      1 ≤ candidateCovarianceScheduleOrder T ∧
      4 * (candidateCovarianceScheduleOrder T : ℝ) ≤ Real.log T ∧
      2 * (candidateCovarianceScheduleOrder T : ℝ) + 1 ≤ Real.log T := by
  filter_upwards [candidate_covarianceSchedule_order_tendsto.eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1]
    with T hk hq hlogq
  change 1 ≤ Real.log (Real.log T) at hlogq
  have hu : 0 ≤ Real.log T / (4000 * Real.log (Real.log T)) := by positivity
  have hf := Nat.floor_le hu
  change (candidateCovarianceScheduleOrder T : ℝ) ≤
    Real.log T / (4000 * Real.log (Real.log T)) at hf
  have hden : 0 < 4000 * Real.log (Real.log T) := by positivity
  have hmul := (le_div_iff₀ hden).mp hf
  have hk0 : (0 : ℝ) ≤ candidateCovarianceScheduleOrder T := Nat.cast_nonneg _
  have h4 : 4 * (candidateCovarianceScheduleOrder T : ℝ) ≤ Real.log T := by
    nlinarith
  exact ⟨hk, h4, by linarith⟩


theorem candidate_eventually_covarianceSchedule_log_start_ge_log (J : ℕ) :
    ∀ᶠ T : ℝ in atTop, Real.log T ≤
      Real.log (Problem520.harperBlockEndpoint (candidateCovarianceScheduleStart J T) : ℝ) := by
  have hq : Tendsto (fun T : ℝ => Real.log T ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp Real.tendsto_log_atTop
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 2,
    hq.eventually_ge_atTop (Real.log (Problem520.harperBlockEndpoint 0 : ℝ))] with T hlog hqT
  have hb := (candidate_covarianceSchedule_start_log_bounds J hqT).1
  have hh := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := J))
    (show 0 ≤ Real.log T ^ 2 / 2 by positivity)
  nlinarith




theorem candidate_eventually_covarianceSchedule_gapMomentFactor_le
    (C D : ℝ) (hC : 0 ≤ C) (J : ℕ) :
    ∀ᶠ T : ℝ in atTop,
      candidateCovarianceGapMomentFactor C D (candidateCovarianceScheduleStart J T)
        (2 * candidateCovarianceScheduleOrder T) ≤
          Real.log T ^ (69 * candidateCovarianceScheduleOrder T) := by
  let c₀ : ℝ := 4 * Real.log 4 + 8 / 3
  filter_upwards [candidate_eventually_covarianceSchedule_small_order,
    candidate_eventually_covarianceSchedule_log_start_ge_log J,
    Real.tendsto_log_atTop.eventually_ge_atTop 2,
    Real.tendsto_log_atTop.eventually_ge_atTop (max 1 D),
    Real.tendsto_log_atTop.eventually_ge_atTop (Real.exp c₀),
    Real.tendsto_log_atTop.eventually_ge_atTop (Real.exp (8 * C))]
    with T hk hA hq hD hlin herror
  let k := candidateCovarianceScheduleOrder T
  let q := Real.log T
  let A := Real.log (Problem520.harperBlockEndpoint (candidateCovarianceScheduleStart J T) : ℝ)
  have hk1 : 1 ≤ k := hk.1
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hq1 : 1 ≤ q := by dsimp only [q]; linarith
  have hq0 : 0 < q := by dsimp only [q]; linarith
  have hA0 : 0 < A := hq0.trans_le hA
  have hkA : (k : ℝ) ≤ A := by dsimp only [k] at *; linarith [hk.2.1]
  have hki : (k : ℝ) / A ≤ 1 := (div_le_one hA0).mpr hkA
  have hkisq : ((k : ℝ) / A) ^ 2 ≤ 1 := by
    have hn : 0 ≤ (k : ℝ) / A := div_nonneg hk0 hA0.le
    nlinarith
  have hE : 2 * C * ((2 * k : ℕ) : ℝ) ^ 2 *
      Problem520.invLog (Problem520.harperBlockEndpoint (candidateCovarianceScheduleStart J T)) ^ 2 ≤
        8 * C := by
    have hh := mul_le_mul_of_nonneg_left hkisq (show 0 ≤ 8 * C by positivity)
    convert hh using 1 <;> (try dsimp only [A, Problem520.invLog]) <;> push_cast <;> ring
  have herr : Real.exp (2 * C * ((2 * k : ℕ) : ℝ) ^ 2 *
      Problem520.invLog (Problem520.harperBlockEndpoint (candidateCovarianceScheduleStart J T)) ^ 2) ≤
        q ^ k := by
    exact ((Real.exp_le_exp.mpr hE).trans herror).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hq1 hk1)
  have hnormal : (max 1 D) ^ (2 * k) ≤ q ^ (2 * k) :=
    pow_le_pow_left₀ ((by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)) hD _
  have hlinear : Real.exp (c₀ * ((2 * k : ℕ) : ℝ)) ≤ q ^ (2 * k) := by
    rw [mul_comm, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos c₀).le hlin _
  have hinteraction : Real.exp (32 * ((2 * k : ℕ) : ℝ) *
      Real.log (((2 * k : ℕ) : ℝ) + 1)) ≤ q ^ (64 * k) := by
    have hlog : Real.log (((2 * k : ℕ) : ℝ) + 1) ≤ Real.log q :=
      Real.log_le_log (by positivity) (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hk.2.2)
    have hh := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hlog (show 0 ≤ 32 * ((2 * k : ℕ) : ℝ) by positivity))
    apply hh.trans_eq
    rw [show 32 * ((2 * k : ℕ) : ℝ) * Real.log q = ((64 * k : ℕ) : ℝ) * Real.log q by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log hq0]
  unfold candidateCovarianceGapMomentFactor
  change (max 1 D) ^ (2 * k) * Real.exp (c₀ * ((2 * k : ℕ) : ℝ) +
    32 * ((2 * k : ℕ) : ℝ) * Real.log (((2 * k : ℕ) : ℝ) + 1) +
    2 * C * ((2 * k : ℕ) : ℝ) ^ 2 *
      Problem520.invLog (Problem520.harperBlockEndpoint (candidateCovarianceScheduleStart J T)) ^ 2) ≤ _
  rw [Real.exp_add, Real.exp_add]
  calc
    _ ≤ q ^ (2 * k) * (q ^ (2 * k) * q ^ (64 * k) * q ^ k) := by gcongr
    _ = q ^ (69 * k) := by simp only [← pow_add]; congr 1; omega

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceResonanceGapIntegral.lean.
section

open Finset MeasureTheory Set
open scoped BigOperators

namespace Erdos.Problem1144

private theorem gap_profile_integrable {n : ℕ} {M : ℝ} {G : ℝ → ℝ}
    (hG : IntegrableOn G (Icc 0 M)) :
    Integrable (fun x : Fin (n + 1) → ℝ => ∏ i : Fin n, G (x i.castSucc))
      (Measure.pi (fun _ : Fin (n + 1) => volume.restrict (Icc (0 : ℝ) M))) := by
  let w : Fin (n + 1) → ℝ → ℝ := fun i x => if i = Fin.last n then 1 else G x
  have hi (i : Fin (n + 1)) : IntegrableOn (w i) (Icc 0 M) := by
    by_cases h : i = Fin.last n
    · simp only [w, if_pos h]; exact integrable_const 1
    · simpa only [w, if_neg h] using hG
  have he : (fun x => ∏ i, w i (x i)) =
      fun x : Fin (n + 1) → ℝ => ∏ i : Fin n, G (x i.castSucc) := by
    funext x
    rw [Fin.prod_univ_castSucc]
    simp [w]
  exact he ▸ Integrable.fintype_prod hi

private theorem gap_profile_integral {n : ℕ} {M : ℝ} (hM : 0 ≤ M) (G : ℝ → ℝ) :
    (∫ x : Fin (n + 1) → ℝ, (∏ i : Fin n, G (x i.castSucc))
      ∂Measure.pi (fun _ : Fin (n + 1) => volume.restrict (Icc (0 : ℝ) M))) =
        M * (∫ x in Icc (0 : ℝ) M, G x) ^ n := by
  let w : Fin (n + 1) → ℝ → ℝ := fun i x => if i = Fin.last n then 1 else G x
  have he : (fun x => ∏ i, w i (x i)) =
      fun x : Fin (n + 1) → ℝ => ∏ i : Fin n, G (x i.castSucc) := by
    funext x
    rw [Fin.prod_univ_castSucc]
    simp [w]
  rw [← he, integral_fintype_prod_eq_prod, Fin.prod_univ_castSucc]
  simp [w, Real.volume_real_Icc_of_le hM, mul_comm]

private theorem internal_small_count {n : ℕ} (g : Fin (n + 1) → ℝ) (δ : ℝ) :
    (Finset.univ.filter (fun i : Fin (n + 1) => i.val < n ∧ g i < δ)).card =
      (Finset.univ.filter (fun i : Fin n => g i.castSucc < δ)).card := by
  classical
  rw [Finset.card_filter, Fin.sum_univ_castSucc, Finset.card_filter]
  simp





theorem candidate_integral_gapBox_resonance_le {n : ℕ} (hn : 1 ≤ n)
    (signs : Fin (n + 1) → ℤ) (hsigns : ∀ i, signs i = 1 ∨ signs i = -1)
    (k : ℕ) (hk : 2 * k ≤ n + 1)
    {M ε K δ U W : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (hU : 0 ≤ U) (hW : 1 ≤ W) (m : ℤ)
    (G : ℝ → ℝ) (hG : Measurable G) (hGi : IntegrableOn G (Icc 0 M))
    (hGn : ∀ x, 0 ≤ G x)
    (hGK : ∀ x ∈ Icc (0 : ℝ) M, δ ≤ x → G x ≤ K)
    (hGU : (∫ x in Icc (0 : ℝ) M, G x) ≤ U) :
    (∫ x, {x : Fin (n + 1) → ℝ |
      |(∑ i, (candidateGapCoefficients n signs i : ℝ) * x i) - (m : ℝ)| ≤ ε}.indicator
        (fun x => ∏ i : Fin n, G (x i.castSucc) *
          (if x i.castSucc < δ then (W ^ 1000)⁻¹ else W ^ 6) ^ 2) x
      ∂Measure.pi (fun _ : Fin (n + 1) => volume.restrict (Icc (0 : ℝ) M))) ≤
      W ^ (12 * n) * M *
        (U ^ n / W ^ (2012 * k) + 2 * ε * n * K * U ^ (n - 1)) := by
  classical
  let μ : Measure (Fin (n + 1) → ℝ) :=
    Measure.pi (fun _ : Fin (n + 1) => volume.restrict (Icc (0 : ℝ) M))
  let c := candidateGapCoefficients n signs
  let E : Set (Fin (n + 1) → ℝ) :=
    {x | |(∑ i, (c i : ℝ) * x i) - (m : ℝ)| ≤ ε}
  let P : (Fin (n + 1) → ℝ) → ℝ := fun x => ∏ i : Fin n, G (x i.castSucc)
  let Q : (Fin (n + 1) → ℝ) → ℝ := fun x => ∏ i : Fin n, G (x i.castSucc) *
    (if x i.castSucc < δ then (W ^ 1000)⁻¹ else W ^ 6) ^ 2
  let H : Fin n → (Fin (n + 1) → ℝ) → ℝ := fun j =>
    if c j.castSucc = 0 then 0 else
      {x | |(∑ i, (c i : ℝ) * x i) - (m : ℝ)| ≤ ε ∧ δ ≤ x j.castSucc}.indicator P
  let C := W ^ (12 * n)
  let D := W ^ (2012 * k)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hPn (x) : 0 ≤ P x := Finset.prod_nonneg (fun i _ => hGn _)
  have hQn (x) : 0 ≤ Q x := Finset.prod_nonneg (fun i _ => mul_nonneg (hGn _) (sq_nonneg _))
  have hHn (j) (x) : 0 ≤ H j x := by
    dsimp only [H]
    split_ifs
    · exact le_rfl
    · exact Set.indicator_nonneg (fun x _ => hPn x) x
  have hPi : Integrable P μ := gap_profile_integrable hGi
  have hPm : Measurable P := by unfold P; fun_prop
  have hEm : MeasurableSet E := by
    exact measurableSet_le (by fun_prop) measurable_const
  have hHm (j : Fin n) : MeasurableSet
      {x : Fin (n + 1) → ℝ |
        |(∑ i, (c i : ℝ) * x i) - (m : ℝ)| ≤ ε ∧ δ ≤ x j.castSucc} := by
    exact hEm.inter (measurableSet_le measurable_const (measurable_pi_apply _))
  have hHi (j : Fin n) : Integrable (H j) μ := by
    dsimp only [H]
    split_ifs
    · exact integrable_zero _ _ _
    · exact hPi.indicator (hHm j)
  have hsumI : Integrable (fun x => ∑ j, H j x) μ := integrable_finsetSum _ (fun j _ => hHi j)
  have hQm : Measurable Q := by
    unfold Q
    apply Finset.measurable_prod
    intro i _
    apply Measurable.mul (hG.comp (measurable_pi_apply _))
    exact (Measurable.ite (measurableSet_lt (measurable_pi_apply _) measurable_const)
      measurable_const measurable_const).pow_const 2
  have hQbound (x) : Q x ≤ C * P x := by
    have hs := candidate_prod_squared_gapSaving_le W hW δ
      (fun i : Fin n => x i.castSucc) 0 (Nat.zero_le _)
    simp only [Fintype.card_fin, Nat.mul_zero, pow_zero, div_one] at hs
    dsimp only [Q, P, C]
    rw [Finset.prod_mul_distrib]
    exact (mul_le_mul_of_nonneg_left hs (hPn x)).trans_eq (mul_comm _ _)
  have hQi : Integrable Q μ := by
    apply (hPi.const_mul C).mono' hQm.aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hQn x)] using hQbound x)
  have hpoint (x : Fin (n + 1) → ℝ) :
      E.indicator Q x ≤ C * (P x / D + ∑ j, H j x) := by
    have hsum0 : 0 ≤ ∑ j, H j x := Finset.sum_nonneg (fun j _ => hHn j x)
    by_cases he : x ∈ E
    · rw [Set.indicator_of_mem he]
      rcases candidate_gapCoefficients_small_or_resonant_gap n signs hsigns k hk x δ with hs | hs
      · rw [internal_small_count] at hs
        have hsave := candidate_prod_squared_gapSaving_le W hW δ
          (fun i : Fin n => x i.castSucc) k hs
        simp only [Fintype.card_fin] at hsave
        have hsmall : Q x ≤ C * (P x / D) := by
          dsimp only [Q]
          rw [Finset.prod_mul_distrib]
          exact (mul_le_mul_of_nonneg_left hsave (hPn x)).trans_eq (by dsimp [C, D, P]; ring)
        exact hsmall.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hsum0) hC)
      · obtain ⟨i, hi, hlarge, hci⟩ := hs
        let j : Fin n := ⟨i.val, hi⟩
        have hj : j.castSucc = i := Fin.ext rfl
        have hc : c j.castSucc ≠ 0 := by
          rw [hj]
          intro hzero
          have : (1 : ℤ) ≤ |(0 : ℤ)| := hzero ▸ hci
          norm_num at this
        have hHeq : H j x = P x := by
          dsimp only [H]
          rw [if_neg hc]
          exact Set.indicator_of_mem (show x ∈ {x : Fin (n + 1) → ℝ |
            |(∑ i, (c i : ℝ) * x i) - (m : ℝ)| ≤ ε ∧ δ ≤ x j.castSucc} from
              ⟨he, hj ▸ hlarge⟩) _
        have hsum : P x ≤ ∑ j, H j x := hHeq ▸
          (Finset.single_le_sum (fun j _ => hHn j x) (Finset.mem_univ j))
        exact (hQbound x).trans (mul_le_mul_of_nonneg_left
          (hsum.trans (le_add_of_nonneg_left (div_nonneg (hPn x) hD.le))) hC)
    · rw [Set.indicator_of_notMem he]
      exact mul_nonneg hC (add_nonneg (div_nonneg (hPn x) hD.le) hsum0)
  have hlarge (j : Fin n) : (∫ x, H j x ∂μ) ≤ 2 * ε * K * M * U ^ (n - 1) := by
    by_cases hc : c j.castSucc = 0
    · simp only [H, if_pos hc, Pi.zero_apply, integral_zero]
      positivity
    · simpa only [H, if_neg hc] using
        candidate_integral_gapBox_large_resonance_le hn c j hc hM hε hK hU m G hG hGi
          (fun x _ => hGn x) hGK hGU
  have hI : 0 ≤ ∫ x in Icc (0 : ℝ) M, G x := integral_nonneg hGn
  have hmass : (∫ x, P x ∂μ) ≤ M * U ^ n := by
    rw [show (∫ x, P x ∂μ) = M * (∫ x in Icc (0 : ℝ) M, G x) ^ n from
      gap_profile_integral hM G]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hI hGU n) hM
  have hiR := (hPi.div_const D).add hsumI |>.const_mul C
  change (∫ x, E.indicator Q x ∂μ) ≤ _
  calc
    _ ≤ ∫ x, C * (P x / D + ∑ j, H j x) ∂μ :=
      integral_mono (hQi.indicator hEm) hiR hpoint
    _ = C * ((∫ x, P x ∂μ) / D + ∑ j, ∫ x, H j x ∂μ) := by
      rw [integral_const_mul, integral_add (hPi.div_const D) hsumI, integral_div,
        integral_finsetSum _ (fun j _ => hHi j)]
    _ ≤ C * (M * U ^ n / D + n * (2 * ε * K * M * U ^ (n - 1))) := by
      apply mul_le_mul_of_nonneg_left _ hC
      apply add_le_add (div_le_div_of_nonneg_right hmass hD.le)
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
        Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) => hlarge j)
    _ = _ := by dsimp only [C, D]; ring

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateWeightedEulerInterval.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace Erdos.Problem1144
noncomputable section










def candidateShiftedEulerIntervalEnergy (y : ℕ) (a u v : ℝ)
    (ω : Problem520.Omega) : ℝ :=
  ∫ t in Icc u v, harperRankinEulerDensity y a ω t


theorem candidate_continuous_shifted_euler_density (y : ℕ) (a : ℝ)
    (ω : Problem520.Omega) : Continuous (harperRankinEulerDensity y a ω) := by
  unfold harperRankinEulerDensity harperRankinEulerFactor
  fun_prop


theorem candidate_shifted_euler_density_zero_pos (y : ℕ)
    {a : ℝ} (ha : 0 ≤ a) (ω : Problem520.Omega) :
    0 < harperRankinEulerDensity y a ω 0 := by
  unfold harperRankinEulerDensity
  apply Finset.prod_pos
  intro p hp
  have hpP := (Nat.mem_primesBelow.mp hp).2
  have hr0 := harperRankinEulerRadius_nonneg p a
  have hr1 : harperRankinEulerRadius p a < 1 := by
    refine (harperRankinEulerRadius_le_inv_sqrt hpP.one_le ha).trans_lt ?_
    apply inv_lt_one_of_one_lt₀
    apply (Real.lt_sqrt (by norm_num)).mpr
    norm_num
    exact_mod_cast hpP.one_lt
  simp only [harperRankinEulerFactor, zero_mul, Real.cos_zero,
    Real.sin_zero, mul_one, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
  apply sq_pos_of_pos
  cases he : ω p <;> simp [Problem520.ε, he] <;> linarith


theorem candidate_shifted_euler_interval_nonneg (y : ℕ) (a u v : ℝ)
    (ω : Problem520.Omega) :
    0 ≤ candidateShiftedEulerIntervalEnergy y a u v ω :=
  integral_nonneg fun t ↦ harperRankinEulerDensity_nonneg y a ω t

private theorem finite_integral_swap {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (f : Ω → ℝ → ℝ)
    (u v : ℝ) (hf : ∀ ω, IntegrableOn (f ω) (Icc u v)) :
    (∫ ω, (∫ t in Icc u v, f ω t) ∂P) =
      ∫ t in Icc u v, ∫ ω, f ω t ∂P := by
  simp_rw [integral_fintype (Integrable.of_finite : Integrable _ P), smul_eq_mul]
  rw [integral_finsetSum _ (fun ω _ ↦ (hf ω).const_mul _)]
  simp_rw [integral_const_mul]

private theorem finite_jensen {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (R : Ω → ℝ)
    (hR : ∀ ω, 0 ≤ R ω) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (∫ ω, R ω ^ q ∂P) ≤ (∫ ω, R ω ∂P) ^ q := by
  exact (Real.concaveOn_rpow hq0 hq1).le_map_integral
    (Real.continuous_rpow_const hq0).continuousOn isClosed_Ici
    (ae_of_all P hR) Integrable.of_finite Integrable.of_finite

private theorem finite_eighth_moment_split {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A R : Ω → ℝ)
    (hA : ∀ ω, 0 ≤ A ω) (hR : ∀ ω, 0 ≤ R ω) :
    (∫ ω, (A ω * R ω) ^ (1 / 8 : ℝ) ∂P) ≤
      (∫ ω, A ω ^ (1 / 4 : ℝ) ∂P) ^ (1 / 2 : ℝ) *
        (∫ ω, R ω ∂P) ^ (1 / 8 : ℝ) := by
  have hm (f : Ω → ℝ) : MemLp f (ENNReal.ofReal (2 : ℝ)) P :=
    eLpNorm_lt_top_of_finite (measurable_of_finite f).aestronglyMeasurable
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := P) (p := (2 : ℝ)) (q := (2 : ℝ))
    (Real.holderConjugate_iff.mpr (by norm_num))
    (ae_of_all P fun ω ↦ Real.rpow_nonneg (hA ω) (1 / 8 : ℝ))
    (ae_of_all P fun ω ↦ Real.rpow_nonneg (hR ω) (1 / 8 : ℝ))
    (hm (fun ω ↦ A ω ^ (1 / 8 : ℝ)))
    (hm (fun ω ↦ R ω ^ (1 / 8 : ℝ)))
  have hp (f : Ω → ℝ) (hf : ∀ ω, 0 ≤ f ω) (ω : Ω) :
      (f ω ^ (1 / 8 : ℝ)) ^ (2 : ℝ) = f ω ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_mul (hf ω)]
    norm_num
  simp_rw [hp A hA, hp R hR] at h
  calc
    _ = ∫ ω, A ω ^ (1 / 8 : ℝ) * R ω ^ (1 / 8 : ℝ) ∂P := by
      apply integral_congr_ae
      exact ae_of_all P fun ω ↦ Real.mul_rpow (hA ω) (hR ω)
    _ ≤ _ := h
    _ ≤ (∫ ω, A ω ^ (1 / 4 : ℝ) ∂P) ^ (1 / 2 : ℝ) *
        ((∫ ω, R ω ∂P) ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) := by
      apply mul_le_mul_of_nonneg_left
      · exact Real.rpow_le_rpow
          (integral_nonneg fun ω ↦ Real.rpow_nonneg (hR ω) _)
          (finite_jensen P R hR (q := (1 / 4 : ℝ)) (by norm_num) (by norm_num))
          (by norm_num)
      · exact Real.rpow_nonneg
          (integral_nonneg fun ω ↦ Real.rpow_nonneg (hA ω) _) _
    _ = _ := by
      rw [← Real.rpow_mul (integral_nonneg hR)]
      norm_num




theorem candidate_integral_shifted_euler_interval_eighth_le {y : ℕ}
    (hy : 2 ≤ y) {a u v : ℝ} (ha : 0 ≤ a) (huv : u ≤ v)
    (hwindow : ∀ t ∈ Icc u v, |t| ≤ (Real.log (y : ℝ))⁻¹) :
    (∫ ω, candidateShiftedEulerIntervalEnergy y a u v ω ^ (1 / 8 : ℝ)
        ∂Problem520.μ) ≤
      Real.exp (-(∑ p ∈ (y + 1).primesBelow,
        harperRankinEulerRadius p a ^ 2) / 16) *
      (Real.exp (8 * (1 + (Real.log 4 + 4) / Real.log 2)) *
        (v - u)) ^ (1 / 8 : ℝ) := by
  let P := Problem520.harperFairCubeLaw y
  let D : Problem520.HarperPrimeCube y → ℝ → ℝ :=
    fun η t ↦ harperRankinCubeDensity y a t η
  let A : Problem520.HarperPrimeCube y → ℝ := fun η ↦ D η 0
  let R : Problem520.HarperPrimeCube y → ℝ := fun η ↦
    ∫ t in Icc u v, D η t / A η
  let C := Real.exp (8 * (1 + (Real.log 4 + 4) / Real.log 2))
  have hD (η : Problem520.HarperPrimeCube y) (t : ℝ) : 0 ≤ D η t := by
    unfold D harperRankinCubeDensity
    exact Finset.prod_nonneg fun p _ ↦
      harperRankinEulerFactor_nonneg (fun _ ↦ η p) p.1 a t
  have hcont (η : Problem520.HarperPrimeCube y) : Continuous (D η) := by
    unfold D harperRankinCubeDensity harperRankinCoordinateFactor harperRankinEulerFactor
    fun_prop
  have hApos (η : Problem520.HarperPrimeCube y) : 0 < A η := by
    let ω : Problem520.Omega := fun n ↦
      if h : n ∈ (y + 1).primesBelow then η ⟨n, h⟩ else false
    have he : Problem520.harperPrimeRestriction y ω = η := by
      funext p
      simp [Problem520.harperPrimeRestriction, ω, p.2]
    rw [show A η = harperRankinEulerDensity y a ω 0 by
      dsimp only [A, D]
      rw [← he, harperRankinCubeDensity_harperPrimeRestriction]]
    exact candidate_shifted_euler_density_zero_pos y ha ω
  have hR : ∀ η, 0 ≤ R η := fun η ↦
    integral_nonneg fun t ↦ div_nonneg (hD η t) (hApos η).le
  have hfactor (η : Problem520.HarperPrimeCube y) :
      (∫ t in Icc u v, D η t) = A η * R η := by
    dsimp [R]
    rw [integral_div]
    field_simp [(hApos η).ne']
  have hRmean : (∫ η, R η ∂P) ≤ C * (v - u) := by
    rw [show R = _ from rfl, finite_integral_swap P _ u v
      (fun η ↦ ((hcont η).div_const (A η)).integrableOn_Icc)]
    have hbound (t : ℝ) (ht : t ∈ Icc u v) :
        (∫ η, D η t / A η ∂P) ≤ C := by
      have hpull := Problem520.integral_comp_harperPrimeRestriction_mu y
        (fun η ↦ D η t / A η)
      have he : (fun ω ↦ D (Problem520.harperPrimeRestriction y ω) t /
          A (Problem520.harperPrimeRestriction y ω)) =
          candidateShiftedEulerRatio y a t := by
        funext ω
        simp only [D, A, harperRankinCubeDensity_harperPrimeRestriction,
          candidateShiftedEulerRatio]
      rw [he] at hpull
      change (∫ η, D η t / A η
        ∂Measure.pi (fun _ : Problem520.HarperPrimeIndex y ↦ Problem520.coin)) ≤ C
      rw [← hpull]
      exact candidate_integral_shifted_euler_ratio_local_le hy ha (hwindow t ht)
    have hmeancont : Continuous (fun t ↦ ∫ η, D η t / A η ∂P) := by
      simp_rw [integral_fintype (Integrable.of_finite : Integrable _ P)]
      fun_prop
    calc
      _ ≤ ∫ t in Icc u v, C := by
        apply setIntegral_mono_on (μ := volume) hmeancont.integrableOn_Icc
          (continuous_const.integrableOn_Icc : IntegrableOn (fun _ : ℝ ↦ C) (Icc u v))
          measurableSet_Icc
        exact hbound
      _ = C * (v - u) := by
        simp [Real.volume_real_Icc_of_le huv, mul_comm]
  have hAmean : (∫ η, A η ^ (1 / 4 : ℝ) ∂P) ≤
      Real.exp (-(∑ p ∈ (y + 1).primesBelow,
        harperRankinEulerRadius p a ^ 2) / 8) := by
    have hpull := Problem520.integral_comp_harperPrimeRestriction_mu y
      (fun η ↦ A η ^ (1 / 4 : ℝ))
    simp only [A, D, harperRankinCubeDensity_harperPrimeRestriction] at hpull
    change (∫ η, harperRankinCubeDensity y a 0 η ^ (1 / 4 : ℝ)
      ∂Measure.pi (fun _ : Problem520.HarperPrimeIndex y ↦ Problem520.coin)) ≤ _
    rw [← hpull]
    exact candidate_integral_shifted_euler_quarter_le_exp y ha
  have hpull := Problem520.integral_comp_harperPrimeRestriction_mu y
    (fun η ↦ (∫ t in Icc u v, D η t) ^ (1 / 8 : ℝ))
  have he : (fun ω ↦ (∫ t in Icc u v,
      D (Problem520.harperPrimeRestriction y ω) t) ^ (1 / 8 : ℝ)) =
      (fun ω ↦ candidateShiftedEulerIntervalEnergy y a u v ω ^ (1 / 8 : ℝ)) := by
    funext ω
    simp only [D, harperRankinCubeDensity_harperPrimeRestriction,
      candidateShiftedEulerIntervalEnergy]
  rw [he] at hpull
  rw [hpull]
  simp_rw [hfactor]
  refine (finite_eighth_moment_split P A R (fun η ↦ (hApos η).le) hR).trans ?_
  calc
    _ ≤ (Real.exp (-(∑ p ∈ (y + 1).primesBelow,
        harperRankinEulerRadius p a ^ 2) / 8)) ^ (1 / 2 : ℝ) *
        (C * (v - u)) ^ (1 / 8 : ℝ) := by
      apply mul_le_mul
      · exact Real.rpow_le_rpow
          (integral_nonneg fun η ↦ Real.rpow_nonneg (hApos η).le _) hAmean (by norm_num)
      · exact Real.rpow_le_rpow (integral_nonneg hR) hRmean (by norm_num)
      · exact Real.rpow_nonneg (integral_nonneg hR) _
      · positivity
    _ = _ := by
      rw [← Real.exp_mul]
      congr 2
      ring

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceMeshDeletion.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace Erdos.Problem1144

private theorem lower_failure_charge {x d W : ℝ} (hx : 0 ≤ x) (hd : 0 < d) (hW : 0 < W)
    (hbad : Real.sqrt d < W⁻¹) : x ≤ W⁻¹ ^ 2 * (x / d) := by
  have hs := Real.sq_sqrt hd.le
  have hsp := Real.sqrt_nonneg d
  have hWinv := inv_pos.mpr hW
  have hdW : d ≤ W⁻¹ ^ 2 := by nlinarith
  have hh := mul_le_mul_of_nonneg_left hdW (div_nonneg hx hd.le)
  have heq : x / d * d = x := div_mul_cancel₀ x hd.ne'
  nlinarith

private theorem upper_failure_charge {x d e L W : ℝ}
    (hx : 0 ≤ x) (hd : 0 < d) (he : 0 < e) (hL : 0 < L) (hW : 0 < W)
    (hmesh : Real.sqrt e ≤ L * W ^ 5) (hbad : L * W ^ 6 < Real.sqrt d) :
    x ≤ W⁻¹ ^ 2 * (x * (d / e)) := by
  have heS := Real.sq_sqrt he.le
  have hdS := Real.sq_sqrt hd.le
  have heP := Real.sqrt_nonneg e
  have hdP := Real.sqrt_nonneg d
  have hmeshSq : e ≤ (L * W ^ 5) ^ 2 := by nlinarith [mul_pos hL (pow_pos hW 5)]
  have hbadSq : (L * W ^ 6) ^ 2 ≤ d := by nlinarith [mul_pos hL (pow_pos hW 6)]
  have heD : W ^ 2 * e ≤ d := by
    calc
      _ ≤ W ^ 2 * (L * W ^ 5) ^ 2 := mul_le_mul_of_nonneg_left hmeshSq (sq_nonneg W)
      _ = (L * W ^ 6) ^ 2 := by ring
      _ ≤ d := hbadSq
  have hratio : W ^ 2 ≤ d / e := (le_div_iff₀ he).mpr heD
  have hh := mul_le_mul_of_nonneg_left hratio (mul_nonneg (sq_nonneg W⁻¹) hx)
  have heq : W⁻¹ ^ 2 * x * W ^ 2 = x := by field_simp
  nlinarith




theorem candidate_covarianceMesh_DStar_weighted_deletion_le
    (start N y : ℕ) (hy : Problem520.harperBlockEndpoint (start + N) ≤ y)
    (t W : ℝ) (hW : 0 < W) :
    (∫ ω in candidateCovarianceMeshEvent start N t W \
      candidateCovarianceDStarEvent start N t W,
      Problem520.harperEulerDensity y ω t ∂Problem520.μ) ≤
    Problem520.primeEnergyNormalizer y *
      (Real.exp (16 * (1 + (Real.log 4 + 4) / Real.log 2)) + 1) *
      (N + 1 : ℕ) / W ^ 2 := by
  let B : Fin (N + 1) → ℕ := fun j => Problem520.harperBlockEndpoint (start + j.val)
  let u : Fin (N + 1) → ℝ := fun j => candidateCovarianceMeshPoint (start + j.val) t
  let R : Fin (N + 1) → Problem520.Omega → ℝ := fun j ω =>
    Problem520.harperEulerDensity y ω t *
      (Problem520.harperEulerDensity (B j) ω t / Problem520.harperEulerDensity (B j) ω (u j))
  let Q : Fin (N + 1) → Problem520.Omega → ℝ := fun j ω =>
    Problem520.harperEulerDensity y ω t / Problem520.harperEulerDensity (B j) ω t
  let S := candidateCovarianceMeshEvent start N t W \ candidateCovarianceDStarEvent start N t W
  let C := Real.exp (16 * (1 + (Real.log 4 + 4) / Real.log 2))
  have hBy (j : Fin (N + 1)) : B j ≤ y :=
    (Problem520.strictMono_harperBlockEndpoint.monotone (by omega)).trans hy
  have hB2 (j : Fin (N + 1)) : 2 ≤ B j := by
    dsimp only [B]
    have := Problem520.harperBlockEndpoint_ge_sixteen (start + j.val)
    omega
  have hR (j : Fin (N + 1)) : Integrable (R j) Problem520.μ :=
    candidate_integrable_weighted_eulerRatio (hBy j) t (u j)
  have hQ (j : Fin (N + 1)) : Integrable (Q j) Problem520.μ :=
    candidate_integrable_eulerDensity_div_prefix (hBy j) t
  have hRbound (j : Fin (N + 1)) : (∫ ω, R j ω ∂Problem520.μ) ≤ Problem520.primeEnergyNormalizer y * C :=
    candidate_integral_weighted_eulerRatio_local_le (hB2 j) (hBy j)
      (candidate_covarianceMeshPoint_close (start + j.val) t)
  have hQbound (j : Fin (N + 1)) : (∫ ω, Q j ω ∂Problem520.μ) ≤ Problem520.primeEnergyNormalizer y :=
    candidate_integral_eulerDensity_div_prefix_le (hBy j) t
  have hnonneg (j : Fin (N + 1)) (ω : Problem520.Omega) : 0 ≤ R j ω ∧ 0 ≤ Q j ω := by
    dsimp only [R, Q]
    constructor
    · exact mul_nonneg (Problem520.harperEulerDensity_nonneg _ _ _)
        (div_nonneg (Problem520.harperEulerDensity_nonneg _ _ _) (Problem520.harperEulerDensity_nonneg _ _ _))
    · exact div_nonneg (Problem520.harperEulerDensity_nonneg _ _ _) (Problem520.harperEulerDensity_nonneg _ _ _)
  have hpair : Measurable (fun ω : Problem520.Omega => (t, ω)) :=
    measurable_const.prodMk measurable_id
  have hmD := (candidate_measurableSet_covarianceMesh_joint start N W).preimage hpair
  have hmStar := (candidate_measurableSet_covarianceDStar_joint start N W).preimage hpair
  have hS : MeasurableSet S := hmD.diff hmStar
  have hpoint (ω : Problem520.Omega) :
      S.indicator (fun ω => Problem520.harperEulerDensity y ω t) ω ≤
        W⁻¹ ^ 2 * ∑ j : Fin (N + 1), (R j ω + Q j ω) := by
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω]
      obtain ⟨hD, hnot⟩ := hω
      change ¬ (∀ j : Fin (N + 1), _ ∧ _) at hnot
      simp only [not_forall, not_and_or, not_le] at hnot
      obtain ⟨j, hbad⟩ := hnot
      have hsum : R j ω + Q j ω ≤ ∑ k : Fin (N + 1), (R k ω + Q k ω) :=
        Finset.single_le_sum (fun k _ => add_nonneg (hnonneg k ω).1 (hnonneg k ω).2) (Finset.mem_univ j)
      have hcharge : Problem520.harperEulerDensity y ω t ≤ W⁻¹ ^ 2 * (R j ω + Q j ω) := by
        rcases hbad with hlower | hupper
        · have h := lower_failure_charge (Problem520.harperEulerDensity_nonneg y ω t)
            (Problem520.harperEulerDensity_pos _ _ _) hW hlower
          exact h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hnonneg j ω).1) (sq_nonneg _))
        · have h := upper_failure_charge (Problem520.harperEulerDensity_nonneg y ω t)
            (Problem520.harperEulerDensity_pos _ _ _) (Problem520.harperEulerDensity_pos _ _ _)
            (lt_of_lt_of_le zero_lt_one (Problem520.one_le_log_harperBlockEndpoint _)) hW (hD j) hupper
          exact h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hnonneg j ω).2) (sq_nonneg _))
      exact hcharge.trans (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))
    · rw [Set.indicator_of_notMem hω]
      exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ => add_nonneg (hnonneg j ω).1 (hnonneg j ω).2)
  have hsumInt : Integrable (fun ω => ∑ j : Fin (N + 1), (R j ω + Q j ω)) Problem520.μ :=
    integrable_finsetSum _ fun j _ => (hR j).add (hQ j)
  rw [← integral_indicator hS]
  have hmono := integral_mono ((Problem520.integrable_harperEulerDensity y t).indicator hS)
    (hsumInt.const_mul (W⁻¹ ^ 2)) hpoint
  apply hmono.trans
  rw [integral_const_mul, integral_finsetSum Finset.univ
    (f := fun j ω => R j ω + Q j ω) (fun j _ => (hR j).add (hQ j))]
  calc
    _ ≤ W⁻¹ ^ 2 * ∑ _j : Fin (N + 1),
        (Problem520.primeEnergyNormalizer y * C + Problem520.primeEnergyNormalizer y) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply Finset.sum_le_sum
      intro j hj
      rw [integral_add (hR j) (hQ j)]
      exact add_le_add (hRbound j) (hQbound j)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; dsimp only [C]; ring

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperArbitraryCutoffBallot.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section

private theorem cutoffSmallFactors {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    a * r * r * r * b ≤ a * 1 * 1 * 1 * b := by
  gcongr













theorem exists_harper1144LogBallot_naturalShell_pointwise_le_envelope :
    ∃ C > 0, ∃ J : Nat,
      ∀ start q d m y : Nat, J ≤ start → q + 1 ≤ d → 0 < m →
        Problem520.harperBlockEndpoint (start + (d + m)) ≤ y →
        y < Problem520.harperBlockEndpoint (start + (d + m) + 1) →
          ∀ t ∈ harperLowerVerticalBand,
            ∀ s ∈ harperLowerVerticalBand,
              (1 / 2 : Real) ^ (q + 1) < |t - s| →
                harperTwoHeightCorrelation y t s *
                    (harperTwoHeightCubeLaw y t s).real
                      (harper1144LogBallotCubeEvent y start (d + m) t ∩
                        harper1144LogBallotCubeEvent y start (d + m) s) ≤
                  C * (4 : Real) ^ start *
                    (2 : Real) ^ (q + 1) /
                    (((q + 1 : Nat) : Real) ^ (4 : Nat)) *
                    ((((d + 1 : Nat) : Real) ^ (2 : Nat)) *
                      (m : Real)⁻¹) := by
  obtain ⟨B, hB, L, hL, Jroot, hroot⟩ :=
    exists_harper1144LogBallot_rooted_naturalSuffix_le
  obtain ⟨D, hD, Jcorr, hcorr⟩ :=
    exists_harperScheduledPrefixComplement_shell_le_four_pow_start_envelope
  let K : Real :=
    4 * Real.exp 4 * (4096 * 68 * (536 * L + 68))
  let C : Real := B * D * K
  let J : Nat := max Jroot Jcorr
  refine ⟨C, by dsimp only [C, K]; positivity, J, ?_⟩
  intro start q d m y hstart hqd hm hlower hupper t ht s hs hsep
  have hstartRoot : Jroot ≤ start :=
    (le_max_left Jroot Jcorr).trans hstart
  have hstartCorr : Jcorr ≤ start :=
    (le_max_right Jroot Jcorr).trans hstart
  have hlowerRoot :
      Problem520.harperBlockEndpoint (start + d + m) ≤ y := by
    simpa only [add_assoc] using hlower
  have hrooted := hroot start q d m y hstartRoot hqd hm hlowerRoot
    t ht s hs hsep
  dsimp only at hrooted
  have hcomp := hcorr q start (q + 1) (d + m) y hstartCorr
    (by omega) (by omega) hlower hupper t ht s hs hsep
  have hleftNonneg :
      0 ≤ B * (2 : Real) ^ (q + 1) /
        (((q + 1 : Nat) : Real) ^ (4 : Nat)) := by positivity
  have hsuffixNonneg :
      0 ≤ 4 * Real.exp 4 *
        ((4096 * 68 * (536 * L + 68)) *
          (((d + 1 : Nat) : Real) ^ (2 : Nat)) * (m : Real)⁻¹) := by
    positivity
  calc
    harperTwoHeightCorrelation y t s *
          (harperTwoHeightCubeLaw y t s).real
            (harper1144LogBallotCubeEvent y start (d + m) t ∩
              harper1144LogBallotCubeEvent y start (d + m) s) ≤
        ((B * (2 : Real) ^ (q + 1) /
              (((q + 1 : Nat) : Real) ^ (4 : Nat))) *
            harperSubsetCorrelation y
              (Problem520.harperScheduledPrimeRangeFrom
                y start (q + 1))ᶜ t s) *
          (4 * Real.exp 4 *
            ((4096 * 68 * (536 * L + 68)) *
              (((d + 1 : Nat) : Real) ^ (2 : Nat)) * (m : Real)⁻¹)) :=
        hrooted
    _ ≤ ((B * (2 : Real) ^ (q + 1) /
              (((q + 1 : Nat) : Real) ^ (4 : Nat))) *
            (D * (4 : Real) ^ start)) *
          (4 * Real.exp 4 *
            ((4096 * 68 * (536 * L + 68)) *
              (((d + 1 : Nat) : Real) ^ (2 : Nat)) * (m : Real)⁻¹)) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcomp hleftNonneg) hsuffixNonneg
    _ = C * (4 : Real) ^ start * (2 : Real) ^ (q + 1) /
          (((q + 1 : Nat) : Real) ^ (4 : Nat)) *
          ((((d + 1 : Nat) : Real) ^ (2 : Nat)) * (m : Real)⁻¹) := by
      dsimp only [C, K]
      ring



theorem exists_harper1144LogBallot_naturalShell_integral_le_envelope :
    ∃ C > 0, ∃ J : Nat, ∀ start : Nat, J ≤ start →
      ∀ n q y : Nat, q + 2 ≤ n →
        Problem520.harperBlockEndpoint (start + n) ≤ y →
        y < Problem520.harperBlockEndpoint (start + n + 1) →
        (∫ ts in harper1144OverlapShell q,
            harperTwoHeightCorrelation y ts.1 ts.2 *
              (harperTwoHeightCubeLaw y ts.1 ts.2).real
                (harper1144LogBallotCubeEvent y start n ts.1 ∩
                  harper1144LogBallotCubeEvent y start n ts.2)
          ∂(volume.restrict harperLowerVerticalBand).prod
            (volume.restrict harperLowerVerticalBand)) ≤
          C * (4 : Real) ^ start *
            harper1144OverlapShellWeight n q := by
  obtain ⟨C₀, hC₀, J, hpoint⟩ :=
    exists_harper1144LogBallot_naturalShell_pointwise_le_envelope
  refine ⟨8 * C₀, by positivity, J, ?_⟩
  intro start hstart n q y hq hlower hupper
  let d : Nat := q + 1
  let m : Nat := n - (q + 1)
  have hm : 0 < m := by dsimp only [m]; omega
  have hsum : d + m = n := by dsimp only [d, m]; omega
  let f : Real × Real → Real := fun ts ↦
    harperTwoHeightCorrelation y ts.1 ts.2 *
      (harperTwoHeightCubeLaw y ts.1 ts.2).real
        (harper1144LogBallotCubeEvent y start n ts.1 ∩
          harper1144LogBallotCubeEvent y start n ts.2)
  have hfNonneg : ∀ ts, 0 ≤ f ts := fun ts ↦
    mul_nonneg (harperTwoHeightCorrelation_pos y ts.1 ts.2).le
      measureReal_nonneg
  have hpoint' : ∀ ts ∈
      harperLowerVerticalBand ×ˢ harperLowerVerticalBand,
      ts ∈ harper1144OverlapShell q →
        f ts ≤ C₀ * (4 : Real) ^ start * (2 : Real) ^ (q + 1) /
          (((q + 1 : Nat) : Real) ^ (4 : Nat)) *
          ((((d + 1 : Nat) : Real) ^ (2 : Nat)) * (m : Real)⁻¹) := by
    intro ts hband hshell
    have hsepInv := (mem_harper1144OverlapShell_iff.mp hshell).1
    have hsep : (1 / 2 : Real) ^ (q + 1) < |ts.1 - ts.2| := by
      rw [show (1 / 2 : Real) = (2 : Real)⁻¹ by norm_num, inv_pow]
      exact hsepInv
    have hlower' :
        Problem520.harperBlockEndpoint (start + (d + m)) ≤ y := by
      simpa only [hsum] using hlower
    have hupper' :
        y < Problem520.harperBlockEndpoint (start + (d + m) + 1) := by
      simpa only [hsum] using hupper
    have hmain := hpoint start q d m y hstart (by simp [d]) hm
      hlower' hupper' ts.1 hband.1 ts.2 hband.2 hsep
    simpa only [f, hsum] using hmain
  have hintegral :=
    integral_harper1144OverlapShell_le_of_naturalRooted_bound
      q start d m C₀ hC₀.le f hfNonneg hpoint'
  have hnumeric := harper1144_naturalShell_numeric_le_weight hq
  have hfactor :
      (2 * C₀ / 3) * (4 : Real) ^ start /
          (((q + 1 : Nat) : Real) ^ (4 : Nat)) *
          ((((d + 1 : Nat) : Real) ^ (2 : Nat)) * (m : Real)⁻¹) ≤
        (8 * C₀) * (4 : Real) ^ start *
          harper1144OverlapShellWeight n q := by
    dsimp only [d, m]
    have hmul : 0 ≤ C₀ * (4 : Real) ^ start := by positivity
    rw [show q + 1 + 1 = q + 2 by omega]
    calc
      (2 * C₀ / 3) * (4 : Real) ^ start /
            (((q + 1 : Nat) : Real) ^ (4 : Nat)) *
            ((((q + 1 + 1 : Nat) : Real) ^ (2 : Nat)) *
              ((n - (q + 1) : Nat) : Real)⁻¹) =
          (C₀ * (4 : Real) ^ start) *
            ((2 / 3 : Real) /
              (((q + 1 : Nat) : Real) ^ (4 : Nat)) *
              ((((q + 2 : Nat) : Real) ^ (2 : Nat)) *
                ((n - (q + 1) : Nat) : Real)⁻¹)) := by
        ring
      _ ≤ (C₀ * (4 : Real) ^ start) *
          (8 * harper1144OverlapShellWeight n q) :=
        mul_le_mul_of_nonneg_left hnumeric hmul
      _ = (8 * C₀) * (4 : Real) ^ start *
          harper1144OverlapShellWeight n q := by ring
  exact hintegral.trans (by simpa only [f, hsum] using hfactor)



theorem exists_harper1144LogBallot_terminalShell_integral_le_envelope :
    ∃ C > 0, ∃ J : Nat, ∀ start : Nat, J ≤ start →
      ∀ n y : Nat, 0 < n →
        Problem520.harperBlockEndpoint (start + n) ≤ y →
        y < Problem520.harperBlockEndpoint (start + n + 1) →
        (∫ ts in harper1144OverlapShell (n - 1),
            harperTwoHeightCorrelation y ts.1 ts.2 *
              (harperTwoHeightCubeLaw y ts.1 ts.2).real
                (harper1144LogBallotCubeEvent y start n ts.1 ∩
                  harper1144LogBallotCubeEvent y start n ts.2)
          ∂(volume.restrict harperLowerVerticalBand).prod
            (volume.restrict harperLowerVerticalBand)) ≤
          C * (4 : Real) ^ start *
            harper1144OverlapShellWeight n (n - 1) := by
  obtain ⟨C₀, hC₀, J, hterminal⟩ :=
    exists_harperTerminalCapped_correlation_probability_le_powTwo_mul_four_pow_div_sq_envelope
  refine ⟨4 * C₀ / 3, by positivity, J, ?_⟩
  intro start hstart n y hn hlower hupper
  let f : Real × Real → Real := fun ts ↦
    harperTwoHeightCorrelation y ts.1 ts.2 *
      (harperTwoHeightCubeLaw y ts.1 ts.2).real
        (harper1144LogBallotCubeEvent y start n ts.1 ∩
          harper1144LogBallotCubeEvent y start n ts.2)
  let M : Real := C₀ * (2 : Real) ^ n * (n : Real)⁻¹ *
    (n : Real)⁻¹ * (n : Real)⁻¹ * (n : Real)⁻¹ *
      (4 : Real) ^ start
  have hfNonneg : ∀ ts, 0 ≤ f ts := fun ts ↦
    mul_nonneg (harperTwoHeightCorrelation_pos y ts.1 ts.2).le
      measureReal_nonneg
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hpoint : ∀ ts ∈
      harperLowerVerticalBand ×ˢ harperLowerVerticalBand,
      ts ∈ harper1144OverlapShell (n - 1) → f ts ≤ M := by
    intro ts hband _hshell
    have hmeasure :
        (harperTwoHeightCubeLaw y ts.1 ts.2).real
            (harper1144LogBallotCubeEvent y start n ts.1 ∩
              harper1144LogBallotCubeEvent y start n ts.2) ≤
          (harperTwoHeightCubeLaw y ts.1 ts.2).real
            (harperTerminalCappedCentralLowerBallotCubeEvent
                  y start n ts.1 ∩
              harperTerminalCappedCentralLowerBallotCubeEvent
                  y start n ts.2) :=
      measureReal_mono
        (harper1144LogBallotCubeEvent_inter_subset_terminalCapped
          y start n ts.1 ts.2 hn)
    have hbase := hterminal start n y hstart hn hlower hupper
      ts.1 hband.1 ts.2 hband.2
    calc
      f ts ≤ harperTwoHeightCorrelation y ts.1 ts.2 *
          (harperTwoHeightCubeLaw y ts.1 ts.2).real
            (harperTerminalCappedCentralLowerBallotCubeEvent
                  y start n ts.1 ∩
              harperTerminalCappedCentralLowerBallotCubeEvent
                  y start n ts.2) :=
        mul_le_mul_of_nonneg_left hmeasure
          (harperTwoHeightCorrelation_pos y ts.1 ts.2).le
      _ ≤ M := by simpa only [M] using hbase
  have hintegral := integral_harper1144OverlapShell_le_of_bound
    (n - 1) M hM f hfNonneg hpoint
  have hnR : (0 : Real) < n := by exact_mod_cast hn
  have hnOne : (1 : Real) ≤ n := by exact_mod_cast hn
  have hinvLe : (n : Real)⁻¹ ≤ 1 := (inv_le_one₀ hnR).2 hnOne
  have hpowCancel :
      (2 : Real) ^ n * ((2 : Real) ^ (n - 1))⁻¹ = 2 := by
    have hnSplit : n = (n - 1) + 1 := by omega
    have hpowN : (2 : Real) ^ n = (2 : Real) ^ (n - 1) * 2 := by
      exact (congrArg (fun k : Nat ↦ (2 : Real) ^ k) hnSplit).trans
        (pow_succ (2 : Real) (n - 1))
    rw [hpowN]
    field_simp
  have hweight :
      harper1144OverlapShellWeight n (n - 1) =
        (((n : Real) ^ (2 : Nat)) * 2)⁻¹ := by
    unfold harper1144OverlapShellWeight
    have hfirst : n - 1 + 1 = n := by omega
    have hsecond : n - (n - 1) + 1 = 2 := by omega
    rw [hfirst, hsecond]
    norm_num
  have hfinal :
      M * ((1 / 3 : Real) * ((2 : Real) ^ (n - 1))⁻¹) ≤
        (4 * C₀ / 3) * (4 : Real) ^ start *
          harper1144OverlapShellWeight n (n - 1) := by
    rw [hweight]
    dsimp only [M]
    have hsq : (n : Real)⁻¹ * (n : Real)⁻¹ ≤ 1 := by
      have hinvNonneg : 0 ≤ (n : Real)⁻¹ := by positivity
      nlinarith [mul_nonneg hinvNonneg (sub_nonneg.mpr hinvLe)]
    calc
      C₀ * (2 : Real) ^ n * (n : Real)⁻¹ *
            (n : Real)⁻¹ * (n : Real)⁻¹ * (n : Real)⁻¹ *
            (4 : Real) ^ start *
            ((1 / 3 : Real) * ((2 : Real) ^ (n - 1))⁻¹) =
          (2 * C₀ / 3) * (4 : Real) ^ start *
            ((n : Real)⁻¹ * (n : Real)⁻¹) *
            ((n : Real)⁻¹ * (n : Real)⁻¹) := by
        calc
          _ = (C₀ / 3 * (4 : Real) ^ start *
                ((n : Real)⁻¹ * (n : Real)⁻¹) *
                ((n : Real)⁻¹ * (n : Real)⁻¹)) *
              ((2 : Real) ^ n * ((2 : Real) ^ (n - 1))⁻¹) := by
            ring
          _ = _ := by rw [hpowCancel]; ring
      _ ≤ (2 * C₀ / 3) * (4 : Real) ^ start *
            ((n : Real)⁻¹ * (n : Real)⁻¹) * 1 := by
        gcongr
      _ = (4 * C₀ / 3) * (4 : Real) ^ start *
          (((n : Real) ^ (2 : Nat)) * 2)⁻¹ := by
        field_simp
        ring
  exact hintegral.trans (by simpa only [f] using hfinal)



theorem exists_harper1144LogBallot_nearDiagonal_integral_le_envelope :
    ∃ C > 0, ∃ J : Nat, ∀ start : Nat, J ≤ start →
      ∀ n y : Nat, 0 < n →
        Problem520.harperBlockEndpoint (start + n) ≤ y →
        y < Problem520.harperBlockEndpoint (start + n + 1) →
        (∫ ts in harperTerminalNearDiagonalStrip n,
            harperTwoHeightCorrelation y ts.1 ts.2 *
              (harperTwoHeightCubeLaw y ts.1 ts.2).real
                (harper1144LogBallotCubeEvent y start n ts.1 ∩
                  harper1144LogBallotCubeEvent y start n ts.2)
          ∂(volume.restrict harperLowerVerticalBand).prod
            (volume.restrict harperLowerVerticalBand)) ≤
          C * (4 : Real) ^ start * (n : Real)⁻¹ := by
  obtain ⟨C₀, hC₀, J, hterminal⟩ :=
    exists_harperTerminalCapped_correlation_probability_le_powTwo_mul_four_pow_div_sq_envelope
  refine ⟨C₀ / 3, by positivity, J, ?_⟩
  intro start hstart n y hn hlower hupper
  let f : Real × Real → Real := fun ts ↦
    harperTwoHeightCorrelation y ts.1 ts.2 *
      (harperTwoHeightCubeLaw y ts.1 ts.2).real
        (harper1144LogBallotCubeEvent y start n ts.1 ∩
          harper1144LogBallotCubeEvent y start n ts.2)
  let K : Real := C₀ * (4 : Real) ^ start
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hnR : (0 : Real) < n := by exact_mod_cast hn
  have hnOne : (1 : Real) ≤ n := by exact_mod_cast hn
  have hinvLe : (n : Real)⁻¹ ≤ 1 := (inv_le_one₀ hnR).2 hnOne
  have hbound : ∀ ts,
      ts.1 ∈ harperLowerVerticalBand →
      ts.2 ∈ harperLowerVerticalBand →
      f ts ≤ K * (2 : Real) ^ n * (n : Real)⁻¹ := by
    intro ts ht hs
    have hmeasure :
        (harperTwoHeightCubeLaw y ts.1 ts.2).real
            (harper1144LogBallotCubeEvent y start n ts.1 ∩
              harper1144LogBallotCubeEvent y start n ts.2) ≤
          (harperTwoHeightCubeLaw y ts.1 ts.2).real
            (harperTerminalCappedCentralLowerBallotCubeEvent
                  y start n ts.1 ∩
              harperTerminalCappedCentralLowerBallotCubeEvent
                  y start n ts.2) :=
      measureReal_mono
        (harper1144LogBallotCubeEvent_inter_subset_terminalCapped
          y start n ts.1 ts.2 hn)
    have hbase := hterminal start n y hstart hn hlower hupper
      ts.1 ht ts.2 hs
    calc
      f ts ≤ harperTwoHeightCorrelation y ts.1 ts.2 *
          (harperTwoHeightCubeLaw y ts.1 ts.2).real
            (harperTerminalCappedCentralLowerBallotCubeEvent
                  y start n ts.1 ∩
              harperTerminalCappedCentralLowerBallotCubeEvent
                  y start n ts.2) :=
        mul_le_mul_of_nonneg_left hmeasure
          (harperTwoHeightCorrelation_pos y ts.1 ts.2).le
      _ ≤ C₀ * (2 : Real) ^ n * (n : Real)⁻¹ *
            (n : Real)⁻¹ * (n : Real)⁻¹ * (n : Real)⁻¹ *
              (4 : Real) ^ start := hbase
      _ ≤ C₀ * (2 : Real) ^ n * (n : Real)⁻¹ * 1 * 1 * 1 *
              (4 : Real) ^ start := by
        exact cutoffSmallFactors (by positivity) (by positivity) (by positivity) hinvLe
      _ = K * (2 : Real) ^ n * (n : Real)⁻¹ := by
        dsimp only [K]
        ring
  have hresult := integral_harperTerminalNearDiagonalStrip_le_of_bound
    n hn f K hK
    (fun ts ↦ mul_nonneg
      (harperTwoHeightCorrelation_pos y ts.1 ts.2).le measureReal_nonneg)
    hbound
  calc
    (∫ ts in harperTerminalNearDiagonalStrip n,
        harperTwoHeightCorrelation y ts.1 ts.2 *
          (harperTwoHeightCubeLaw y ts.1 ts.2).real
            (harper1144LogBallotCubeEvent y start n ts.1 ∩
              harper1144LogBallotCubeEvent y start n ts.2)
      ∂(volume.restrict harperLowerVerticalBand).prod
        (volume.restrict harperLowerVerticalBand)) ≤
        K / 3 * (n : Real)⁻¹ := by simpa only [f] using hresult
    _ = (C₀ / 3) * (4 : Real) ^ start * (n : Real)⁻¹ := by
      dsimp only [K]
      ring



theorem exists_harper1144LogBallot_partitioned_integral_le_envelope :
    ∃ C > 0, ∃ J : Nat, ∀ start : Nat, J ≤ start →
      ∀ n y : Nat, 0 < n →
        Problem520.harperBlockEndpoint (start + n) ≤ y →
        y < Problem520.harperBlockEndpoint (start + n + 1) →
        let f : Real × Real → Real := fun ts ↦
          harperTwoHeightCorrelation y ts.1 ts.2 *
            (harperTwoHeightCubeLaw y ts.1 ts.2).real
              (harper1144LogBallotCubeEvent y start n ts.1 ∩
                harper1144LogBallotCubeEvent y start n ts.2)
        (∫ ts in harperTerminalNearDiagonalStrip n, f ts
            ∂(volume.restrict harperLowerVerticalBand).prod
              (volume.restrict harperLowerVerticalBand)) +
          ∑ r ∈ Finset.range n,
            ∫ ts in harper1144OverlapShell r, f ts
              ∂(volume.restrict harperLowerVerticalBand).prod
                (volume.restrict harperLowerVerticalBand) ≤
          C * (4 : Real) ^ start * (n : Real)⁻¹ := by
  obtain ⟨C₀, hC₀, J₀, hnatural⟩ :=
    exists_harper1144LogBallot_naturalShell_integral_le_envelope
  obtain ⟨C₁, hC₁, J₁, hterminal⟩ :=
    exists_harper1144LogBallot_terminalShell_integral_le_envelope
  obtain ⟨C₂, hC₂, J₂, hnear⟩ :=
    exists_harper1144LogBallot_nearDiagonal_integral_le_envelope
  let Cshell : Real := C₀ + C₁
  let C : Real := 4 * Cshell + C₂
  let J : Nat := max (max J₀ J₁) J₂
  refine ⟨C, by dsimp only [C, Cshell]; positivity, J, ?_⟩
  intro start hstart n y hn hlower hupper
  dsimp only
  let f : Real × Real → Real := fun ts ↦
    harperTwoHeightCorrelation y ts.1 ts.2 *
      (harperTwoHeightCubeLaw y ts.1 ts.2).real
        (harper1144LogBallotCubeEvent y start n ts.1 ∩
          harper1144LogBallotCubeEvent y start n ts.2)
  have hstart₀ : J₀ ≤ start :=
    (le_max_left J₀ J₁).trans
      ((le_max_left (max J₀ J₁) J₂).trans hstart)
  have hstart₁ : J₁ ≤ start :=
    (le_max_right J₀ J₁).trans
      ((le_max_left (max J₀ J₁) J₂).trans hstart)
  have hstart₂ : J₂ ≤ start :=
    (le_max_right (max J₀ J₁) J₂).trans hstart
  have hshell (r : Nat) (hr : r < n) :
      (∫ ts in harper1144OverlapShell r, f ts
          ∂(volume.restrict harperLowerVerticalBand).prod
            (volume.restrict harperLowerVerticalBand)) ≤
        Cshell * (4 : Real) ^ start *
          harper1144OverlapShellWeight n r := by
    by_cases hnonterminal : r + 2 ≤ n
    · have hmain := hnatural start hstart₀ n r y hnonterminal
        hlower hupper
      have hweight := harper1144OverlapShellWeight_nonneg n r
      calc
        (∫ ts in harper1144OverlapShell r, f ts
            ∂(volume.restrict harperLowerVerticalBand).prod
              (volume.restrict harperLowerVerticalBand)) ≤
            C₀ * (4 : Real) ^ start *
              harper1144OverlapShellWeight n r := by
          simpa only [f] using hmain
        _ ≤ Cshell * (4 : Real) ^ start *
              harper1144OverlapShellWeight n r := by
          have : C₀ ≤ Cshell := by dsimp only [Cshell]; linarith
          gcongr
    · have hrLast : r = n - 1 := by omega
      subst r
      have hmain := hterminal start hstart₁ n y hn hlower hupper
      have hweight := harper1144OverlapShellWeight_nonneg n (n - 1)
      calc
        (∫ ts in harper1144OverlapShell (n - 1), f ts
            ∂(volume.restrict harperLowerVerticalBand).prod
              (volume.restrict harperLowerVerticalBand)) ≤
            C₁ * (4 : Real) ^ start *
              harper1144OverlapShellWeight n (n - 1) := by
          simpa only [f] using hmain
        _ ≤ Cshell * (4 : Real) ^ start *
              harper1144OverlapShellWeight n (n - 1) := by
          have : C₁ ≤ Cshell := by dsimp only [Cshell]; linarith
          gcongr
  have hsum := sum_harper1144OverlapShell_integrals_le_of_bound
    n hn (Cshell * (4 : Real) ^ start) (by positivity) f
      (fun r hr ↦ hshell r hr)
  have hnear' := hnear start hstart₂ n y hn hlower hupper
  calc
    (∫ ts in harperTerminalNearDiagonalStrip n, f ts
        ∂(volume.restrict harperLowerVerticalBand).prod
          (volume.restrict harperLowerVerticalBand)) +
        ∑ r ∈ Finset.range n,
          ∫ ts in harper1144OverlapShell r, f ts
            ∂(volume.restrict harperLowerVerticalBand).prod
              (volume.restrict harperLowerVerticalBand) ≤
      C₂ * (4 : Real) ^ start * (n : Real)⁻¹ +
        4 * (Cshell * (4 : Real) ^ start) * (n : Real)⁻¹ :=
      (add_le_add) (by simpa only [f] using hnear') hsum
    _ = C * (4 : Real) ^ start * (n : Real)⁻¹ := by
      dsimp only [C]
      ring

end

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateWeightedEulerIntervalSplit.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace Erdos.Problem1144
noncomputable section









private abbrev Cube (s : Finset ℕ) := s → Bool
private def cubeLaw (s : Finset ℕ) : Measure (Cube s) :=
  Measure.pi (fun _ ↦ Problem520.coin)
private instance (s : Finset ℕ) : IsProbabilityMeasure (cubeLaw s) := by
  unfold cubeLaw
  infer_instance
private def restrictSigns (s : Finset ℕ) (ω : Problem520.Omega) : Cube s := fun p ↦ ω p.1
private def setDensity (s : Finset ℕ) (a : ℝ) (ω : Problem520.Omega) (t : ℝ) : ℝ :=
  ∏ p ∈ s, harperRankinEulerFactor ω p a t
private def cubeDensity (s : Finset ℕ) (a : ℝ) (η : Cube s) (t : ℝ) : ℝ :=
  ∏ p : s, harperRankinCoordinateFactor p.1 a t (η p)

private theorem cubeDensity_restrict (s : Finset ℕ) (a t : ℝ)
    (ω : Problem520.Omega) :
    cubeDensity s a (restrictSigns s ω) t = setDensity s a ω t := by
  unfold cubeDensity setDensity
  change (∏ p : s, harperRankinEulerFactor ω p.1 a t) = _
  exact Finset.prod_coe_sort s (fun p ↦ harperRankinEulerFactor ω p a t)

private theorem integral_restrictSigns (s : Finset ℕ) (g : Cube s → ℝ) :
    (∫ ω, g (restrictSigns s ω) ∂Problem520.μ) = ∫ η, g η ∂cubeLaw s := by
  have hm : Measurable (restrictSigns s) :=
    Measurable.of_eval fun p ↦ measurable_pi_apply p.1
  have hIndep : iIndepFun (fun p : s ↦ fun ω : Problem520.Omega ↦ ω p.1)
      Problem520.μ := Problem520.iIndepFun_coordinates.precomp Subtype.val_injective
  have hmap := (iIndepFun_iff_map_fun_eq_pi_map
    (μ := Problem520.μ)
    (f := fun p : s ↦ fun ω : Problem520.Omega ↦ ω p.1)
    (fun p ↦ (measurable_pi_apply p.1).aemeasurable)).mp hIndep
  have hmap' : Problem520.μ.map (restrictSigns s) = cubeLaw s := by
    rw [show restrictSigns s = (fun ω p ↦ ω p.1) from rfl, hmap]
    unfold cubeLaw
    congr 1
    funext p
    exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ Problem520.coin) p.1
  rw [← integral_map hm.aemeasurable (measurable_of_finite g).aestronglyMeasurable,
    hmap']

private theorem cubeDensity_nonneg (s : Finset ℕ) (a t : ℝ) (η : Cube s) :
    0 ≤ cubeDensity s a η t :=
  Finset.prod_nonneg fun p _ ↦ harperRankinEulerFactor_nonneg (fun _ ↦ η p) p.1 a t

private theorem cubeDensity_continuous (s : Finset ℕ) (a : ℝ) (η : Cube s) :
    Continuous (cubeDensity s a η) := by
  unfold cubeDensity harperRankinCoordinateFactor harperRankinEulerFactor
  fun_prop

private theorem integral_cubeDensity (s : Finset ℕ) (a t : ℝ) :
    (∫ η, cubeDensity s a η t ∂cubeLaw s) =
      ∏ p ∈ s, harperRankinEulerNormalizer p a := by
  let X : s → Cube s → ℝ := fun p η ↦ harperRankinCoordinateFactor p.1 a t (η p)
  have hbase : iIndepFun (fun p : s ↦ fun η : Cube s ↦ η p) (cubeLaw s) := by
    unfold cubeLaw
    exact iIndepFun_pi (X := fun _ : s ↦ id) (fun _ ↦ aemeasurable_id)
  have hX : iIndepFun X (cubeLaw s) := by
    simpa only [X, Function.comp_def] using
      hbase.comp (fun p b ↦ harperRankinCoordinateFactor p.1 a t b)
        (fun _ ↦ measurable_of_finite _)
  have hprod := hX.integral_fun_prod_eq_prod_integral
    (fun p ↦ (measurable_of_finite (X p)).aestronglyMeasurable)
  change (∫ η, ∏ p, X p η ∂cubeLaw s) = _
  rw [hprod]
  rw [← Finset.prod_coe_sort s (fun p ↦ harperRankinEulerNormalizer p a)]
  apply Finset.prod_congr rfl
  intro p _
  have hmp : MeasurePreserving (fun η : Cube s ↦ η p) (cubeLaw s) Problem520.coin := by
    unfold cubeLaw
    exact measurePreserving_eval (fun _ : s ↦ Problem520.coin) p
  have hi := integral_map (μ := cubeLaw s) hmp.measurable.aemeasurable
    (measurable_of_finite (harperRankinCoordinateFactor p.1 a t)).aestronglyMeasurable
  rw [hmp.map_eq] at hi
  change (∫ η, harperRankinCoordinateFactor p.1 a t (η p) ∂cubeLaw s) = _
  rw [← hi, Problem520.integral_coin_bool,
    harperRankinCoordinateFactor_false_add_true]
  ring

private theorem cubeDensity_union {s z : Finset ℕ} (h : Disjoint s z)
    (a t : ℝ) (η : Cube s) (ξ : Cube z) :
    cubeDensity (s ∪ z) a (MeasurableEquiv.piFinsetUnion (fun _ : ℕ ↦ Bool) h (η, ξ)) t =
      cubeDensity s a η t * cubeDensity z a ξ t := by
  let ω : Problem520.Omega := fun p ↦
    if hp : p ∈ s then η ⟨p, hp⟩ else if hp : p ∈ z then ξ ⟨p, hp⟩ else false
  have hs : restrictSigns s ω = η := by
    funext p
    simp [restrictSigns, ω, p.2]
  have hz : restrictSigns z ω = ξ := by
    funext p
    have hps : p.1 ∉ s := fun hps ↦ Finset.disjoint_left.mp h hps p.2
    simp [restrictSigns, ω, p.2, hps]
  have hu : restrictSigns (s ∪ z) ω =
      MeasurableEquiv.piFinsetUnion (fun _ : ℕ ↦ Bool) h (η, ξ) := by
    funext p
    rcases Finset.mem_union.mp p.2 with hp | hp
    · change ω p.1 = Equiv.piFinsetUnion (fun _ : ℕ ↦ Bool) h (η, ξ) p
      rw [Equiv.piFinsetUnion_left _ h hp p.2]
      simp [ω, hp]
    · have hps : p.1 ∉ s := fun hps ↦ Finset.disjoint_left.mp h hps hp
      change ω p.1 = Equiv.piFinsetUnion (fun _ : ℕ ↦ Bool) h (η, ξ) p
      rw [Equiv.piFinsetUnion_right _ h hp p.2]
      simp [ω, hp, hps]
  rw [← hu, ← hs, ← hz, cubeDensity_restrict, cubeDensity_restrict, cubeDensity_restrict]
  exact Finset.prod_union h

private theorem finite_swap {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (f : Ω → ℝ → ℝ)
    (u v : ℝ) (hf : ∀ ω, IntegrableOn (f ω) (Icc u v)) :
    (∫ ω, (∫ t in Icc u v, f ω t) ∂P) =
      ∫ t in Icc u v, ∫ ω, f ω t ∂P := by
  simp_rw [integral_fintype (Integrable.of_finite : Integrable _ P), smul_eq_mul]
  rw [integral_finsetSum _ (fun ω _ ↦ (hf ω).const_mul _)]
  simp_rw [integral_const_mul]

private theorem split_interval_moment {s z : Finset ℕ} (hsz : Disjoint s z)
    (a u v : ℝ) :
    (∫ ω, (∫ t in Icc u v, setDensity (s ∪ z) a ω t) ^ (1 / 8 : ℝ)
      ∂Problem520.μ) ≤
    (∏ p ∈ z, harperRankinEulerNormalizer p a) ^ (1 / 8 : ℝ) *
      (∫ ω, (∫ t in Icc u v, setDensity s a ω t) ^ (1 / 8 : ℝ)
        ∂Problem520.μ) := by
  let G : Cube (s ∪ z) → ℝ := fun θ ↦
    (∫ t in Icc u v, cubeDensity (s ∪ z) a θ t) ^ (1 / 8 : ℝ)
  have hleft := integral_restrictSigns (s ∪ z) G
  simp only [G, cubeDensity_restrict] at hleft
  rw [hleft]
  have hmp := measurePreserving_piFinsetUnion hsz (fun _ : ℕ ↦ Problem520.coin)
  have hconvert := hmp.integral_comp' G
  change (∫ θ, G θ ∂Measure.pi (fun _ : (s ∪ z : Finset ℕ) ↦ Problem520.coin)) ≤ _
  rw [← hconvert]
  rw [integral_prod _ Integrable.of_finite]
  have hnorm : 0 ≤ ∏ p ∈ z, harperRankinEulerNormalizer p a :=
    Finset.prod_nonneg fun p _ ↦ (harperRankinEulerNormalizer_pos p a).le
  have hsmall := integral_restrictSigns s
    (fun η ↦ (∫ t in Icc u v, cubeDensity s a η t) ^ (1 / 8 : ℝ))
  simp only [cubeDensity_restrict] at hsmall
  rw [hsmall, ← integral_const_mul]
  apply integral_mono Integrable.of_finite Integrable.of_finite
  intro η
  let Z : Cube z → ℝ := fun ξ ↦
    ∫ t in Icc u v, cubeDensity s a η t * cubeDensity z a ξ t
  have hZ (ξ : Cube z) : 0 ≤ Z ξ :=
    integral_nonneg fun t ↦ mul_nonneg
      (cubeDensity_nonneg s a t η) (cubeDensity_nonneg z a t ξ)
  have hJ : (∫ ξ, Z ξ ^ (1 / 8 : ℝ) ∂cubeLaw z) ≤
      (∫ ξ, Z ξ ∂cubeLaw z) ^ (1 / 8 : ℝ) := by
    exact (Real.concaveOn_rpow (by norm_num : (0 : ℝ) ≤ 1 / 8)
      (by norm_num : (1 / 8 : ℝ) ≤ 1)).le_map_integral
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 8)).continuousOn
      isClosed_Ici (ae_of_all _ hZ) Integrable.of_finite Integrable.of_finite
  have hmean : (∫ ξ, Z ξ ∂cubeLaw z) =
      (∏ p ∈ z, harperRankinEulerNormalizer p a) *
        (∫ t in Icc u v, cubeDensity s a η t) := by
    dsimp only [Z]
    rw [finite_swap (cubeLaw z)
      (fun ξ t ↦ cubeDensity s a η t * cubeDensity z a ξ t) u v (fun ξ ↦
        ((cubeDensity_continuous s a η).mul (cubeDensity_continuous z a ξ)).integrableOn_Icc)]
    simp_rw [integral_const_mul, integral_cubeDensity]
    rw [integral_mul_const]
    ring
  change (∫ ξ, G (MeasurableEquiv.piFinsetUnion (fun _ : ℕ ↦ Bool) hsz (η, ξ))
      ∂cubeLaw z) ≤ _
  simp only [G, cubeDensity_union]
  exact hJ.trans_eq (by
    rw [hmean, Real.mul_rpow hnorm (integral_nonneg fun t ↦ cubeDensity_nonneg s a t η)])




theorem candidate_integral_shifted_euler_interval_split_le
    {y Y : ℕ} (hyY : y ≤ Y) (a u v : ℝ) :
    (∫ ω, candidateShiftedEulerIntervalEnergy Y a u v ω ^ (1 / 8 : ℝ)
        ∂Problem520.μ) ≤
      (∏ p ∈ (Y + 1).primesBelow \ (y + 1).primesBelow,
        harperRankinEulerNormalizer p a) ^ (1 / 8 : ℝ) *
      (∫ ω, candidateShiftedEulerIntervalEnergy y a u v ω ^ (1 / 8 : ℝ)
        ∂Problem520.μ) := by
  have hs : (y + 1).primesBelow ⊆ (Y + 1).primesBelow := by
    intro p hp
    rcases Nat.mem_primesBelow.mp hp with ⟨hp, hpP⟩
    exact Nat.mem_primesBelow.mpr ⟨by omega, hpP⟩
  have hd : Disjoint (y + 1).primesBelow
      ((Y + 1).primesBelow \ (y + 1).primesBelow) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact (Finset.mem_sdiff.mp hq).2 hp
  have hu : (y + 1).primesBelow ∪
      ((Y + 1).primesBelow \ (y + 1).primesBelow) = (Y + 1).primesBelow :=
    Finset.union_sdiff_of_subset hs
  have h := split_interval_moment hd a u v
  rw [hu] at h
  exact h



theorem candidate_integral_shifted_euler_interval_large_eighth_le
    {y Y : ℕ} (hy : 2 ≤ y) (hyY : y ≤ Y) {a u v : ℝ}
    (ha : 0 ≤ a) (huv : u ≤ v)
    (hwindow : ∀ t ∈ Icc u v, |t| ≤ (Real.log (y : ℝ))⁻¹) :
    (∫ ω, candidateShiftedEulerIntervalEnergy Y a u v ω ^ (1 / 8 : ℝ)
        ∂Problem520.μ) ≤
      Real.exp (-(∑ p ∈ (y + 1).primesBelow,
        harperRankinEulerRadius p a ^ 2) / 16) *
      ((∏ p ∈ (Y + 1).primesBelow \ (y + 1).primesBelow,
        harperRankinEulerNormalizer p a) *
        Real.exp (8 * (1 + (Real.log 4 + 4) / Real.log 2)) *
        (v - u)) ^ (1 / 8 : ℝ) := by
  have hnorm : 0 ≤ ∏ p ∈ (Y + 1).primesBelow \ (y + 1).primesBelow,
      harperRankinEulerNormalizer p a :=
    Finset.prod_nonneg fun p _ ↦ (harperRankinEulerNormalizer_pos p a).le
  refine (candidate_integral_shifted_euler_interval_split_le hyY a u v).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (candidate_integral_shifted_euler_interval_eighth_le hy ha huv hwindow)
    (Real.rpow_nonneg hnorm (1 / 8 : ℝ))).trans_eq ?_
  rw [show (∏ p ∈ (Y + 1).primesBelow \ (y + 1).primesBelow,
      harperRankinEulerNormalizer p a) *
      Real.exp (8 * (1 + (Real.log 4 + 4) / Real.log 2)) * (v - u) =
    (∏ p ∈ (Y + 1).primesBelow \ (y + 1).primesBelow,
      harperRankinEulerNormalizer p a) *
      (Real.exp (8 * (1 + (Real.log 4 + 4) / Real.log 2)) * (v - u)) by ring,
    Real.mul_rpow hnorm (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr huv))]
  ring

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperLogBallotCertificate.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section











def harper1144LogBallotHeightSection
    (y start n : Nat) (eta : Problem520.HarperPrimeCube y) : Set Real :=
  {t | eta ∈ harper1144LogBallotCubeEvent y start n t}

theorem measurableSet_harper1144LogBallotHeightSection
    (y start n : Nat) (eta : Problem520.HarperPrimeCube y) :
    MeasurableSet (harper1144LogBallotHeightSection y start n eta) := by
  let path : Real → Fin n → Real := fun t ↦
    Problem520.harperScheduledCenteredBlockVectorVarying
      y start n t (fun _i : Fin n ↦ t) eta
  have hsum (k : Fin n) : Measurable
      (fun t : Real ↦ Problem520.harperPathPartialSum (path t) k) :=
    (continuous_harperScheduledDiagonalPartialSum
      y start n eta k).measurable
  rw [show harper1144LogBallotHeightSection y start n eta =
      ⋂ k : Fin n, {t : Real |
        harper1144LogBallotLowerBarrier start n k ≤
            Problem520.harperPathPartialSum (path t) k ∧
          Problem520.harperPathPartialSum (path t) k ≤
            harper1144LogBallotUpperBarrier n k} by
    ext t
    simp only [harper1144LogBallotHeightSection,
      harper1144LogBallotCubeEvent,
      Problem520.mem_harperPartialSumBarrierSet, Set.mem_setOf_eq,
      Set.mem_iInter, Set.mem_preimage, path]]
  exact MeasurableSet.iInter fun k ↦
    (measurableSet_le measurable_const (hsum k)).inter
      (measurableSet_le (hsum k) measurable_const)


def harper1144LogBallotGraph
    (y start n : Nat) : Set (Real × Problem520.Omega) :=
  {w | Problem520.harperPrimeRestriction y w.2 ∈
    harper1144LogBallotCubeEvent y start n w.1}

theorem measurableSet_harper1144LogBallotGraph
    (y start n : Nat) :
    MeasurableSet (harper1144LogBallotGraph y start n) := by
  have heq : harper1144LogBallotGraph y start n =
      ⋃ eta : Problem520.HarperPrimeCube y,
        harper1144LogBallotHeightSection y start n eta ×ˢ
          ((Problem520.harperPrimeRestriction y) ⁻¹' {eta}) := by
    ext w
    constructor
    · intro hw
      change Problem520.harperPrimeRestriction y w.2 ∈
        harper1144LogBallotCubeEvent y start n w.1 at hw
      refine Set.mem_iUnion.2
        ⟨Problem520.harperPrimeRestriction y w.2, ?_⟩
      exact ⟨hw, rfl⟩
    · rintro hw
      obtain ⟨eta, heta⟩ := Set.mem_iUnion.1 hw
      change w.1 ∈ harper1144LogBallotHeightSection y start n eta ∧
        Problem520.harperPrimeRestriction y w.2 = eta at heta
      change Problem520.harperPrimeRestriction y w.2 ∈
        harper1144LogBallotCubeEvent y start n w.1
      rw [heta.2]
      exact heta.1
  rw [heq]
  exact MeasurableSet.iUnion fun eta ↦
    (measurableSet_harper1144LogBallotHeightSection
      y start n eta).prod
        ((measurableSet_singleton eta).preimage
          (Problem520.measurable_harperPrimeRestriction y))




theorem integrable_harperTwoHeightCubeMass_of_graph
    {y : Nat} {G : Set (Real × Problem520.Omega)}
    (hG : MeasurableSet G)
    (A : Real → Set (Problem520.HarperPrimeCube y))
    (hsection : ∀ t omega,
      (t, omega) ∈ G ↔ Problem520.harperPrimeRestriction y omega ∈ A t) :
    Integrable (fun ts : Real × Real ↦
        harperTwoHeightCubeMass y ts.1 ts.2 (A ts.1 ∩ A ts.2))
      ((volume.restrict harperLowerVerticalBand).prod
        (volume.restrict harperLowerVerticalBand)) := by
  let nu : Measure Real := volume.restrict harperLowerVerticalBand
  let F : Real × Problem520.Omega → Real := fun w ↦
    G.indicator
      (fun z : Real × Problem520.Omega ↦
        Problem520.harperEulerDensity y z.2 z.1) w
  let H : (Real × Real) × Problem520.Omega → Real := fun w ↦
    F (w.1.1, w.2) * F (w.1.2, w.2)
  have hfinite : volume harperLowerVerticalBand ≠ ∞ := by
    simp [harperLowerVerticalBand, Real.volume_Icc]
  letI : IsFiniteMeasure nu := isFiniteMeasure_restrict.2 hfinite
  have hFmeas : Measurable F := by
    simpa only [F] using
      (Problem520.measurable_harperEulerDensity_joint y).indicator hG
  have hHmeas : Measurable H := by
    apply Measurable.mul
    · exact hFmeas.comp (by fun_prop)
    · exact hFmeas.comp (by fun_prop)
  let U : Real := Problem520.harperEulerDensityUniformBound y
  have hFbounds (w : Real × Problem520.Omega) :
      0 ≤ F w ∧ F w ≤ U := by
    by_cases hw : w ∈ G
    · simp only [F, Set.indicator_of_mem hw]
      exact ⟨Problem520.harperEulerDensity_nonneg y w.2 w.1,
        Problem520.harperEulerDensity_le_uniformBound y w.2 w.1⟩
    · simp [F, hw, U,
        Problem520.harperEulerDensityUniformBound_nonneg]
  have hH : Integrable H ((nu.prod nu).prod Problem520.μ) := by
    apply Integrable.of_bound hHmeas.aestronglyMeasurable (U ^ (2 : Nat))
    exact ae_of_all _ fun w ↦ by
      have hleft := hFbounds (w.1.1, w.2)
      have hright := hFbounds (w.1.2, w.2)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hleft.1 hright.1)]
      rw [pow_two]
      exact mul_le_mul hleft.2 hright.2 hright.1
        (Problem520.harperEulerDensityUniformBound_nonneg y)
  have hinner (ts : Real × Real) :
      (∫ omega, H (ts, omega) ∂Problem520.μ) =
        harperTwoHeightCubeMass y ts.1 ts.2 (A ts.1 ∩ A ts.2) := by
    simpa only [H, F] using
      integral_graphIndicator_harperEulerDensity_mul_eq_twoHeightCubeMass
        A hsection ts.1 ts.2
  have hint := hH.integral_prod_left
  have hmass : Integrable (fun ts : Real × Real ↦
      harperTwoHeightCubeMass y ts.1 ts.2 (A ts.1 ∩ A ts.2))
      (nu.prod nu) := hint.congr (ae_of_all (nu.prod nu) hinner)
  simpa only [nu] using hmass



theorem integral_le_terminal_add_overlapShells
    (n : Nat) (f : Real × Real → Real)
    (hf : Integrable f
      ((volume.restrict harperLowerVerticalBand).prod
        (volume.restrict harperLowerVerticalBand)))
    (hfNonneg : ∀ ts, 0 ≤ f ts) :
    (∫ ts, f ts
        ∂(volume.restrict harperLowerVerticalBand).prod
          (volume.restrict harperLowerVerticalBand)) ≤
      (∫ ts in harperTerminalNearDiagonalStrip n, f ts
        ∂(volume.restrict harperLowerVerticalBand).prod
          (volume.restrict harperLowerVerticalBand)) +
        ∑ r ∈ Finset.range n,
          ∫ ts in harper1144OverlapShell r, f ts
            ∂(volume.restrict harperLowerVerticalBand).prod
              (volume.restrict harperLowerVerticalBand) := by
  let mu : Measure (Real × Real) :=
    (volume.restrict harperLowerVerticalBand).prod
      (volume.restrict harperLowerVerticalBand)
  let g : Real × Real → Real := fun ts ↦
    (harperTerminalNearDiagonalStrip n).indicator f ts +
      ∑ r ∈ Finset.range n, (harper1144OverlapShell r).indicator f ts
  have hterminalInt : Integrable
      ((harperTerminalNearDiagonalStrip n).indicator f) mu :=
    hf.indicator (measurableSet_harperTerminalNearDiagonalStrip n)
  have hshellInt (r : Nat) : Integrable
      ((harper1144OverlapShell r).indicator f) mu :=
    hf.indicator (measurableSet_harper1144OverlapShell r)
  have hsumInt : Integrable
      (fun ts ↦ ∑ r ∈ Finset.range n,
        (harper1144OverlapShell r).indicator f ts) mu :=
    integrable_finsetSum (Finset.range n) fun r _hr ↦ hshellInt r
  have hg : Integrable g mu := hterminalInt.add hsumInt
  have hband : ∀ᵐ ts ∂mu,
      ts ∈ harperLowerVerticalBand ×ˢ harperLowerVerticalBand := by
    rw [Measure.ae_prod_mem_iff_ae_ae_mem
      (measurableSet_harperLowerVerticalBand.prod
        measurableSet_harperLowerVerticalBand)]
    filter_upwards [ae_restrict_mem measurableSet_harperLowerVerticalBand]
      with t ht
    filter_upwards [ae_restrict_mem measurableSet_harperLowerVerticalBand]
      with s hs
    exact ⟨ht, hs⟩
  have hle : ∀ᵐ ts ∂mu, f ts ≤ g ts := by
    filter_upwards [hband] with ts hts
    rcases harperLowerVerticalBand_pair_terminal_or_overlapShell n hts with
        hterminal | ⟨r, hr, hshell⟩
    · have hsumNonneg : 0 ≤
          ∑ r ∈ Finset.range n,
            (harper1144OverlapShell r).indicator f ts := by
        exact Finset.sum_nonneg fun r _hr ↦
          Set.indicator_nonneg (fun z _hz ↦ hfNonneg z) ts
      simp only [g, Set.indicator_of_mem hterminal]
      linarith
    · have hrmem : r ∈ Finset.range n := Finset.mem_range.mpr hr
      have htermNonneg : 0 ≤
          (harperTerminalNearDiagonalStrip n).indicator f ts := by
        exact Set.indicator_nonneg (fun z _hz ↦ hfNonneg z) ts
      have hsingle : f ts ≤
          ∑ q ∈ Finset.range n,
            (harper1144OverlapShell q).indicator f ts := by
        calc
          f ts = (harper1144OverlapShell r).indicator f ts := by
            rw [Set.indicator_of_mem hshell]
          _ ≤ ∑ q ∈ Finset.range n,
              (harper1144OverlapShell q).indicator f ts := by
            exact Finset.single_le_sum
              (fun q hq ↦ Set.indicator_nonneg
                (fun z _hz ↦ hfNonneg z) ts) hrmem
      dsimp only [g]
      linarith
  have hmain := integral_mono_ae hf hg hle
  have hterminalEq :
      (∫ ts, (harperTerminalNearDiagonalStrip n).indicator f ts ∂mu) =
        ∫ ts in harperTerminalNearDiagonalStrip n, f ts ∂mu := by
    rw [integral_indicator (measurableSet_harperTerminalNearDiagonalStrip n)]
  have hshellEq (r : Nat) :
      (∫ ts, (harper1144OverlapShell r).indicator f ts ∂mu) =
        ∫ ts in harper1144OverlapShell r, f ts ∂mu := by
    rw [integral_indicator (measurableSet_harper1144OverlapShell r)]
  rw [show (∫ ts, g ts ∂mu) =
      (∫ ts, (harperTerminalNearDiagonalStrip n).indicator f ts ∂mu) +
        ∑ r ∈ Finset.range n,
          ∫ ts, (harper1144OverlapShell r).indicator f ts ∂mu by
    dsimp only [g]
    rw [integral_add hterminalInt hsumInt,
      integral_finsetSum (Finset.range n) (fun r _hr ↦ hshellInt r)]] at hmain
  simpa only [mu, hterminalEq, hshellEq] using hmain





theorem harperEconomicalPathLength_fixedStart_envelope
    {y start : Nat}
    (hroom : start + 5 ≤ Problem520.harperAvailableLogScale y) :
    let n := Problem520.harperEconomicalPathLength y start 0
    0 < n ∧
      Problem520.harperBlockEndpoint (start + n) ≤ y ∧
      y < Problem520.harperBlockEndpoint (start + n + 1) := by
  dsimp only
  let n := Problem520.harperEconomicalPathLength y start 0
  have hyne : y ≠ 0 := by
    intro hy
    subst y
    simp [Problem520.harperAvailableLogScale] at hroom
  have hfit : Problem520.harperEconomicalStart start 0 + 4 ≤
      Problem520.harperAvailableLogScale y := by
    simp only [Problem520.harperEconomicalStart]
    omega
  have hn : 0 < n := by
    dsimp only [n]
    exact Problem520.harperEconomicalPathLength_pos hroom
  have hlower : Problem520.harperBlockEndpoint (start + n) ≤ y := by
    have h := Problem520.harperBlockEndpoint_economicalStart_add_le
      hyne hfit (m := n) le_rfl
    simpa only [Problem520.harperEconomicalStart, Nat.add_zero] using h
  have hexact : start + n + 4 =
      Problem520.harperAvailableLogScale y := by
    have h := Problem520.harperEconomicalStart_add_path_add_four_eq hfit
    simpa only [Problem520.harperEconomicalStart, Nat.add_zero, n] using h
  have hupper : y < Problem520.harperBlockEndpoint (start + n + 1) := by
    by_contra hnot
    have hendpoint : Problem520.harperBlockEndpoint (start + n + 1) ≤ y :=
      Nat.le_of_not_gt hnot
    have havail :=
      Problem520.add_four_le_harperAvailableLogScale_of_blockEndpoint_le
        hendpoint
    omega
  exact ⟨hn, hlower, hupper⟩


theorem harperInitialCriticalScale_sq_eq_inv
    {y : Nat} (hy : 4 ≤ y) :
    harperInitialCriticalScale y ^ (2 : Nat) =
      (1 + Problem520.logLogNat y)⁻¹ := by
  have hL : 0 < 1 + Problem520.logLogNat y :=
    Problem520.one_add_logLogNat_pos_of_four_le hy
  unfold harperInitialCriticalScale
  rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
  have hexp : (-(1 : Real) / 2) * (2 : Nat) = -1 := by norm_num
  rw [hexp, Real.rpow_neg_one]



theorem exists_harper1144LogBallotFixedStart_oneHeight_ge_criticalScale :
    ∃ delta > 0, ∃ J : Nat, ∀ start : Nat, J ≤ start →
      ∀ n y : Nat, 0 < n → 4 ≤ y →
        Problem520.harperBlockEndpoint (start + n) ≤ y →
          ∀ t ∈ harperLowerVerticalBand,
            delta * harperInitialCriticalScale y ≤
              (Problem520.harperTiltedCubeLaw y t).real
                (harper1144LogBallotCubeEvent y start n t) := by
  obtain ⟨J, hone⟩ :=
    exists_harper1144LogBallotFixedStart_oneHeight_lower
  let a : Real := (3 / 16 : Real) *
    Real.exp (-2 - harper1144GaussianLogFenceCertificateBudget)
  let delta : Real := a / 2
  refine ⟨delta, by dsimp only [delta, a]; positivity, J, ?_⟩
  intro start hstart n y hn hy4 hendpoint t ht
  let L : Real := 1 + Problem520.logLogNat y
  have hL : 0 < L := by
    dsimp only [L]
    exact Problem520.one_add_logLogNat_pos_of_four_le hy4
  have hindex := half_index_le_logLogNat_of_harperBlockEndpoint_le hendpoint
  have hnL : (n : Real) ≤ 4 * L := by
    push_cast at hindex
    have hstartR : 0 ≤ (start : Real) := by positivity
    have hnHalf : (n : Real) / 2 ≤ Problem520.logLogNat y := by
      nlinarith
    have hnR' : 0 < (n : Real) := by exact_mod_cast hn
    dsimp only [L]
    nlinarith
  have hnR : 0 < (n : Real) := by exact_mod_cast hn
  have hsqrt : Real.sqrt (n : Real) ≤ 2 * Real.sqrt L := by
    calc
      Real.sqrt (n : Real) ≤ Real.sqrt (4 * L) :=
        Real.sqrt_le_sqrt hnL
      _ = 2 * Real.sqrt L := by
        rw [Real.sqrt_mul (by norm_num : (0 : Real) ≤ 4)]
        norm_num
  have hinv : (2 * Real.sqrt L)⁻¹ ≤
      (Real.sqrt (n : Real))⁻¹ := by
    simpa only [one_div] using
      one_div_le_one_div_of_le (Real.sqrt_pos.2 hnR) hsqrt
  have hcritical : harperInitialCriticalScale y / 2 ≤
      (Real.sqrt (n : Real))⁻¹ := by
    have hrewrite : harperInitialCriticalScale y = (Real.sqrt L)⁻¹ := by
      unfold harperInitialCriticalScale
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hL.le]
      congr 2
      ring
    rw [hrewrite]
    have hsqrtL : Real.sqrt L ≠ 0 := (Real.sqrt_pos.2 hL).ne'
    calc
      (Real.sqrt L)⁻¹ / 2 = (2 * Real.sqrt L)⁻¹ := by
        field_simp
      _ ≤ (Real.sqrt (n : Real))⁻¹ := hinv
  have hraw := hone start hstart n hn y hendpoint t ht
  calc
    delta * harperInitialCriticalScale y =
        a * (harperInitialCriticalScale y / 2) := by
      dsimp only [delta]
      ring
    _ ≤ a * (Real.sqrt (n : Real))⁻¹ := by
      gcongr
    _ = (3 / 16 : Real) *
          Real.exp (-2 - harper1144GaussianLogFenceCertificateBudget) /
            Real.sqrt (n : Real) := by
      dsimp only [a]
      rw [div_eq_mul_inv]
      ring
    _ ≤ (Problem520.harperTiltedCubeLaw y t).real
          (harper1144LogBallotCubeEvent y start n t) := hraw






theorem exists_harper1144LogBallot_economical_twoHeight_mass_le :
    ∃ J : Nat, ∀ start : Nat, J ≤ start →
      ∃ C > 0, ∃ Y : Nat, ∀ y : Nat, Y ≤ y → 4 ≤ y →
        let n := Problem520.harperEconomicalPathLength y start 0
        let A : Real → Set (Problem520.HarperPrimeCube y) := fun t ↦
          harper1144LogBallotCubeEvent y start n t
        (∫ ts,
            harperTwoHeightCubeMass y ts.1 ts.2 (A ts.1 ∩ A ts.2)
            ∂(volume.restrict harperLowerVerticalBand).prod
              (volume.restrict harperLowerVerticalBand)) ≤
          ((C * harperInitialCriticalScale y) *
            Real.log (y : Real)) ^ (2 : Nat) := by
  obtain ⟨C₀, hC₀, J, hpartition⟩ :=
    exists_harper1144LogBallot_partitioned_integral_le_envelope
  refine ⟨J, ?_⟩
  intro start hstart
  let K : Real := Real.exp
    (1 - Real.log (Real.log 2) +
      2 * (Real.log 4 + 4) / Real.log 2)
  let B : Real := C₀ * (4 : Real) ^ start
  let C : Real := K * Real.sqrt (3 * B)
  let Y : Nat := Problem520.harperBlockEndpoint (2 * start + 20)
  have hK : 0 < K := by dsimp only [K]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, Y, ?_⟩
  intro y hyY hy4
  dsimp only
  let n : Nat := Problem520.harperEconomicalPathLength y start 0
  let A : Real → Set (Problem520.HarperPrimeCube y) := fun t ↦
    harper1144LogBallotCubeEvent y start n t
  let G : Set (Real × Problem520.Omega) :=
    harper1144LogBallotGraph y start n
  let f : Real × Real → Real := fun ts ↦
    harperTwoHeightCorrelation y ts.1 ts.2 *
      (harperTwoHeightCubeLaw y ts.1 ts.2).real
        (A ts.1 ∩ A ts.2)
  let mass : Real × Real → Real := fun ts ↦
    harperTwoHeightCubeMass y ts.1 ts.2 (A ts.1 ∩ A ts.2)
  let E : Real := Problem520.primeEnergyNormalizer y
  let L : Real := 1 + Problem520.logLogNat y
  have havail : 2 * start + 24 ≤
      Problem520.harperAvailableLogScale y := by
    have hendpoint :
        Problem520.harperBlockEndpoint (2 * start + 20) ≤ y :=
      hyY
    have h :=
      Problem520.add_four_le_harperAvailableLogScale_of_blockEndpoint_le
        hendpoint
    omega
  have hroom : start + 5 ≤ Problem520.harperAvailableLogScale y := by
    omega
  have hnEnvelope := harperEconomicalPathLength_fixedStart_envelope hroom
  change 0 < n ∧
      Problem520.harperBlockEndpoint (start + n) ≤ y ∧
      y < Problem520.harperBlockEndpoint (start + n + 1) at hnEnvelope
  rcases hnEnvelope with ⟨hn, hnLower, hnUpper⟩
  have hnLarge : 10 ≤ n := by
    have hfit : Problem520.harperEconomicalStart start 0 + 4 ≤
        Problem520.harperAvailableLogScale y := by
      simp only [Problem520.harperEconomicalStart, Nat.add_zero]
      omega
    have hexact :=
      Problem520.harperEconomicalStart_add_path_add_four_eq hfit
    simp only [Problem520.harperEconomicalStart, Nat.add_zero, n] at hexact
    omega
  have hhalf : start + 0 ≤
      Problem520.harperAvailableLogScale y / 2 := by omega
  have hscale :=
    Problem520.one_add_logLogNat_le_two_mul_economicalPathLength_add_ten
      (y := y) (J := start) (h := 0) (by omega) hhalf
  change L ≤ 2 * (n : Real) + 10 at hscale
  have hscaleThree : L ≤ 3 * (n : Real) := by
    have hnLargeR : (10 : Real) ≤ (n : Real) := by exact_mod_cast hnLarge
    linarith
  have hL : 0 < L := by
    dsimp only [L]
    exact Problem520.one_add_logLogNat_pos_of_four_le hy4
  have hnR : 0 < (n : Real) := by exact_mod_cast hn
  have hinvScale : (n : Real)⁻¹ ≤ 3 * L⁻¹ := by
    have hrecip : (3 * (n : Real))⁻¹ ≤ L⁻¹ := by
      simpa only [one_div] using
        one_div_le_one_div_of_le hL hscaleThree
    have hnNe : (n : Real) ≠ 0 := hnR.ne'
    calc
      (n : Real)⁻¹ = 3 * (3 * (n : Real))⁻¹ := by
        field_simp
      _ ≤ 3 * L⁻¹ := by gcongr
  have hG : MeasurableSet G := by
    simpa only [G] using measurableSet_harper1144LogBallotGraph y start n
  have hsection : ∀ t omega,
      (t, omega) ∈ G ↔ Problem520.harperPrimeRestriction y omega ∈ A t := by
    intro t omega
    rfl
  have hmassInt : Integrable mass
      ((volume.restrict harperLowerVerticalBand).prod
        (volume.restrict harperLowerVerticalBand)) := by
    simpa only [mass] using
      integrable_harperTwoHeightCubeMass_of_graph hG A hsection
  have hE : 0 < E := by
    dsimp only [E]
    exact Problem520.primeEnergyNormalizer_pos y
  have hmassEq (ts : Real × Real) : mass ts = E ^ (2 : Nat) * f ts := by
    dsimp only [mass, f, E]
    rw [harperTwoHeightCubeMass_eq_normalizer_mul_probability,
      harperTwoHeightNormalizer_eq_energy_sq_mul_correlation]
    ring
  have hfInt : Integrable f
      ((volume.restrict harperLowerVerticalBand).prod
        (volume.restrict harperLowerVerticalBand)) := by
    have hscaled := hmassInt.const_mul (E ^ (2 : Nat))⁻¹
    apply hscaled.congr
    exact ae_of_all _ fun ts ↦ by
      change (E ^ (2 : Nat))⁻¹ * mass ts = f ts
      rw [hmassEq]
      field_simp [hE.ne']
  have hfNonneg (ts : Real × Real) : 0 ≤ f ts := by
    dsimp only [f]
    exact mul_nonneg (harperTwoHeightCorrelation_pos y ts.1 ts.2).le
      measureReal_nonneg
  have hfCover := integral_le_terminal_add_overlapShells n f hfInt hfNonneg
  have hfPartition := hpartition start hstart n y hn hnLower hnUpper
  have hfFull :
      (∫ ts, f ts
        ∂(volume.restrict harperLowerVerticalBand).prod
          (volume.restrict harperLowerVerticalBand)) ≤
        B * (n : Real)⁻¹ := by
    exact hfCover.trans (by simpa only [f, A, B] using hfPartition)
  have henergy : E ≤ K * Real.log (y : Real) := by
    simpa only [E, K] using
      Problem520.primeEnergyNormalizer_le_mertensConstant_mul_log
        (show 2 ≤ y by omega)
  have hlog : 0 < Real.log (y : Real) := by
    exact Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  have hcriticalSq := harperInitialCriticalScale_sq_eq_inv hy4
  have hCformula : C ^ (2 : Nat) = K ^ (2 : Nat) * (3 * B) := by
    dsimp only [C]
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 3 * B)]
  calc
    (∫ ts,
        harperTwoHeightCubeMass y ts.1 ts.2 (A ts.1 ∩ A ts.2)
        ∂(volume.restrict harperLowerVerticalBand).prod
          (volume.restrict harperLowerVerticalBand)) =
        ∫ ts, mass ts
          ∂(volume.restrict harperLowerVerticalBand).prod
            (volume.restrict harperLowerVerticalBand) := by rfl
    _ = E ^ (2 : Nat) *
        ∫ ts, f ts
          ∂(volume.restrict harperLowerVerticalBand).prod
            (volume.restrict harperLowerVerticalBand) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ hmassEq
    _ ≤ E ^ (2 : Nat) * (B * (n : Real)⁻¹) := by
      gcongr
    _ ≤ (K * Real.log (y : Real)) ^ (2 : Nat) *
          (B * (3 * L⁻¹)) := by
      have henergySq : E ^ (2 : Nat) ≤
          (K * Real.log (y : Real)) ^ (2 : Nat) := by
        gcongr
      exact mul_le_mul henergySq (mul_le_mul_of_nonneg_left hinvScale hB.le)
        (mul_nonneg hB.le (inv_nonneg.2 hnR.le))
        (sq_nonneg (K * Real.log (y : Real)))
    _ = ((C * harperInitialCriticalScale y) *
          Real.log (y : Real)) ^ (2 : Nat) := by
      have hLcritical : L⁻¹ =
          harperInitialCriticalScale y ^ (2 : Nat) := by
        simpa only [L] using hcriticalSq.symm
      rw [hLcritical]
      calc
        (K * Real.log (y : Real)) ^ (2 : Nat) *
              (B * (3 * harperInitialCriticalScale y ^ (2 : Nat))) =
            (K ^ (2 : Nat) * (3 * B)) *
              harperInitialCriticalScale y ^ (2 : Nat) *
                Real.log (y : Real) ^ (2 : Nat) := by ring
        _ = C ^ (2 : Nat) *
              harperInitialCriticalScale y ^ (2 : Nat) *
                Real.log (y : Real) ^ (2 : Nat) := by rw [← hCformula]
        _ = ((C * harperInitialCriticalScale y) *
              Real.log (y : Real)) ^ (2 : Nat) := by ring





theorem harperRestrictedTwoHeightBallotStatement_unconditional :
    HarperRestrictedTwoHeightBallotStatement := by
  obtain ⟨delta, hdelta, Jone, hone⟩ :=
    exists_harper1144LogBallotFixedStart_oneHeight_ge_criticalScale
  obtain ⟨Jtwo, htwo⟩ :=
    exists_harper1144LogBallot_economical_twoHeight_mass_le
  let start : Nat := max Jone Jtwo
  obtain ⟨C, hC, Ytwo, hmass⟩ :=
    htwo start (by dsimp only [start]; exact le_max_right _ _)
  let Yroom : Nat := Problem520.harperBlockEndpoint (2 * start + 20)
  let Y : Nat := max Ytwo Yroom
  refine ⟨delta, C, hdelta, hC, Y, ?_⟩
  intro y hyY hy4
  have hyTwo : Ytwo ≤ y :=
    (le_max_left Ytwo Yroom).trans hyY
  have hyRoom : Yroom ≤ y :=
    (le_max_right Ytwo Yroom).trans hyY
  let n : Nat := Problem520.harperEconomicalPathLength y start 0
  let G : Set (Real × Problem520.Omega) :=
    harper1144LogBallotGraph y start n
  let A : Real → Set (Problem520.HarperPrimeCube y) := fun t ↦
    harper1144LogBallotCubeEvent y start n t
  have havail : 2 * start + 24 ≤
      Problem520.harperAvailableLogScale y := by
    have hendpoint :
        Problem520.harperBlockEndpoint (2 * start + 20) ≤ y :=
      hyRoom
    have h :=
      Problem520.add_four_le_harperAvailableLogScale_of_blockEndpoint_le
        hendpoint
    omega
  have hroom : start + 5 ≤
      Problem520.harperAvailableLogScale y := by omega
  have hnEnvelope := harperEconomicalPathLength_fixedStart_envelope hroom
  change 0 < n ∧
      Problem520.harperBlockEndpoint (start + n) ≤ y ∧
      y < Problem520.harperBlockEndpoint (start + n + 1) at hnEnvelope
  rcases hnEnvelope with ⟨hn, hnLower, _hnUpper⟩
  refine ⟨G, A, ?_, ?_, ?_, ?_⟩
  · simpa only [G] using
      measurableSet_harper1144LogBallotGraph y start n
  · intro t omega
    rfl
  · intro t ht
    have hstartOne : Jone ≤ start := by
      dsimp only [start]
      exact le_max_left _ _
    simpa only [A] using
      hone start hstartOne n y hn hy4 hnLower t ht
  · simpa only [A, n] using hmass y hyTwo hy4



theorem harperRademacherInitialHalfMomentLowerStatement_unconditional :
    HarperRademacherInitialHalfMomentLowerStatement :=
  harperRademacherInitialHalfMomentLowerStatement_of_twoHeightBallot
    harperRestrictedTwoHeightBallotStatement_unconditional




theorem exists_harperInitialCriticalEnergy_fixedProbability_unconditional :
    ∃ delta : ℝ, 0 < delta ∧ ∃ c : ℝ, 0 < c ∧ ∃ Y : ℕ, ∀ y : ℕ,
      Y ≤ y →
      delta ≤ Problem520.μ.real
        (halfMomentLargeEvent
          (Problem520.harperInitialNormalizedEnergy y)
          (c * harperInitialCriticalScale y ^ ((1 : ℝ) / 2))) :=
  exists_harperInitialCriticalEnergy_fixedProbability
    harperRademacherInitialHalfMomentLowerStatement_unconditional

end

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCoefficientScaleEnergy.lean.
section

open MeasureTheory Set

namespace Erdos
namespace Problem1144













theorem squarefreePartialSum_eq_Ψ_of_le
    (omega : Problem520.Omega) {N y : ℕ} (hNy : N ≤ y) :
    Problem520.partialSum omega N = Problem520.Ψ omega N y := by
  classical
  have hsmooth : Nat.smoothNumbersUpTo N (y + 1) =
      (Finset.range N).image Nat.succ := by
    ext n
    rw [Nat.mem_smoothNumbersUpTo]
    constructor
    · rintro ⟨hnN, hsmooth⟩
      have hn0 : 0 < n := Nat.pos_of_ne_zero
        (Nat.ne_zero_of_mem_smoothNumbers hsmooth)
      rw [Finset.mem_image]
      exact ⟨n - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro hn
      rw [Finset.mem_image] at hn
      rcases hn with ⟨k, hk, rfl⟩
      have hklt : k < N := Finset.mem_range.mp hk
      exact ⟨by omega,
        Nat.mem_smoothNumbers_of_lt (Nat.succ_pos k) (by omega)⟩
  unfold Problem520.partialSum Problem520.Ψ
  rw [hsmooth, Finset.sum_image]
  exact Nat.succ_injective.injOn



theorem ΨReal_eq_squarefreePartialSum_of_le
    (omega : Problem520.Omega) {z : ℝ} {y : ℕ}
    (hzy : z ≤ (y : ℝ)) :
    Problem520.ΨReal omega z y =
      Problem520.partialSum omega ⌊z⌋₊ := by
  have hfloor : ⌊z⌋₊ ≤ y := Nat.floor_le_of_le hzy
  unfold Problem520.ΨReal
  exact (squarefreePartialSum_eq_Ψ_of_le omega hfloor).symm




noncomputable def harperSquarefreeCoefficientPrefixEnergy
    (y : ℕ) (omega : Problem520.Omega) : ℝ :=
  ∫ z in Set.Ioc (1 : ℝ) (y : ℝ),
    |Problem520.ΨReal omega z y| ^ 2 / z ^ 2

theorem integrableOn_harperSquarefreeCoefficientPrefixEnergy
    (y : ℕ) (omega : Problem520.Omega) :
    IntegrableOn
      (fun z : ℝ ↦ |Problem520.ΨReal omega z y| ^ 2 / z ^ 2)
      (Set.Ioc (1 : ℝ) (y : ℝ)) := by
  exact (Problem520.integrableOn_smoothEnergy_integrand omega y).mono_set
    (by
      intro z hz
      exact (show (0 : ℝ) < z by linarith [hz.1]))

theorem harperSquarefreeCoefficientPrefixEnergy_nonneg
    (y : ℕ) (omega : Problem520.Omega) :
    0 ≤ harperSquarefreeCoefficientPrefixEnergy y omega := by
  unfold harperSquarefreeCoefficientPrefixEnergy
  exact integral_nonneg fun z ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)

set_option maxHeartbeats 800000 in

theorem measurable_harperSquarefreeCoefficientPrefixEnergy (y : ℕ) :
    Measurable fun omega : Problem520.Omega ↦
      harperSquarefreeCoefficientPrefixEnergy y omega := by
  let ν : Measure ℝ := volume.restrict (Set.Ioc (1 : ℝ) (y : ℝ))
  let F : Problem520.Omega × ℝ → ℝ := fun w ↦
    |Problem520.ΨReal w.1 w.2 y| ^ 2 / w.2 ^ 2
  have hswap : Measurable fun w : Problem520.Omega × ℝ ↦ (w.2, w.1) :=
    measurable_snd.prodMk measurable_fst
  have hΨ : Measurable fun w : Problem520.Omega × ℝ ↦
      Problem520.ΨReal w.1 w.2 y := by
    have hh := (Problem520.measurable_ΨReal_joint y).comp hswap
    simp only [Function.comp_def] at hh
    exact hh
  have hF : Measurable F := by
    exact ((continuous_abs.measurable.comp hΨ).pow_const 2).div
      (measurable_snd.pow_const 2)
  have hinner : Measurable fun omega : Problem520.Omega ↦
      ∫ z, F (omega, z) ∂ν :=
    (hF.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  change Measurable (fun omega : Problem520.Omega => ∫ z : ℝ, F (omega, z) ∂ν)
  exact hinner



noncomputable def harperSquarefreeCoefficientWeightedL1
    (y : ℕ) (omega : Problem520.Omega) : ℝ :=
  ∫ z in Set.Ioc (1 : ℝ) (y : ℝ),
    |Problem520.ΨReal omega z y| / z * (1 / Real.sqrt z)

theorem harperSquarefreeCoefficientWeightedL1_nonneg
    (y : ℕ) (omega : Problem520.Omega) :
    0 ≤ harperSquarefreeCoefficientWeightedL1 y omega := by
  unfold harperSquarefreeCoefficientWeightedL1
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  exact mul_nonneg (div_nonneg (abs_nonneg _) (by linarith [hz.1]))
    (div_nonneg (by norm_num) (Real.sqrt_nonneg _))

set_option maxHeartbeats 800000 in

theorem measurable_harperSquarefreeCoefficientWeightedL1 (y : ℕ) :
    Measurable fun omega : Problem520.Omega ↦
      harperSquarefreeCoefficientWeightedL1 y omega := by
  let ν : Measure ℝ := volume.restrict (Set.Ioc (1 : ℝ) (y : ℝ))
  let F : Problem520.Omega × ℝ → ℝ := fun w ↦
    |Problem520.ΨReal w.1 w.2 y| / w.2 * (1 / Real.sqrt w.2)
  have hswap : Measurable fun w : Problem520.Omega × ℝ ↦ (w.2, w.1) :=
    measurable_snd.prodMk measurable_fst
  have hΨ : Measurable fun w : Problem520.Omega × ℝ ↦
      Problem520.ΨReal w.1 w.2 y := by
    have hh := (Problem520.measurable_ΨReal_joint y).comp hswap
    simp only [Function.comp_def] at hh
    exact hh
  have hF : Measurable F := by
    exact (hΨ.abs.div measurable_snd).mul
      (measurable_const.div
        (Real.continuous_sqrt.measurable.comp measurable_snd))
  have hinner : Measurable fun omega : Problem520.Omega ↦
      ∫ z, F (omega, z) ∂ν :=
    (hF.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  change Measurable (fun omega : Problem520.Omega => ∫ z : ℝ, F (omega, z) ∂ν)
  exact hinner




theorem coefficientWeightedL1_le_sqrt_prefixEnergy_mul_sqrt_log
    (y : ℕ) (omega : Problem520.Omega) (hy : 1 < y) :
    harperSquarefreeCoefficientWeightedL1 y omega ≤
      Real.sqrt (harperSquarefreeCoefficientPrefixEnergy y omega) *
        Real.sqrt (Real.log (y : ℝ)) := by
  let ν : Measure ℝ := volume.restrict (Set.Ioc (1 : ℝ) (y : ℝ))
  let f : ℝ → ℝ := fun z ↦ |Problem520.ΨReal omega z y| / z
  let g : ℝ → ℝ := fun z ↦ 1 / Real.sqrt z
  have hfmeas : AEStronglyMeasurable f ν := by
    have hfm : Measurable f :=
      (Problem520.measurable_ΨReal_cutoff omega y).abs.div measurable_id
    exact hfm.aestronglyMeasurable
  have hfSq : Integrable (fun z ↦ f z ^ 2) ν := by
    dsimp only [f]
    simp only [div_pow]
    exact integrableOn_harperSquarefreeCoefficientPrefixEnergy y omega
  have hfLp : MemLp f 2 ν :=
    (memLp_two_iff_integrable_sq hfmeas).2 hfSq
  have hgmeas : AEStronglyMeasurable g ν := by
    exact (measurable_const.div
      (Real.continuous_sqrt.measurable.comp measurable_id)).aestronglyMeasurable
  have hinv : IntegrableOn (fun z : ℝ ↦ z⁻¹) (Set.Ioc (1 : ℝ) (y : ℝ)) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le
      (by exact_mod_cast hy.le)]
    exact intervalIntegral.intervalIntegrable_inv
      (fun z hz ↦ by
        rw [uIcc_of_le (by exact_mod_cast hy.le)] at hz
        linarith [hz.1]) continuous_id.continuousOn
  have hgSq : Integrable (fun z ↦ g z ^ 2) ν := by
    apply hinv.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    have hz0 : 0 ≤ z := by linarith [hz.1]
    simp only [g, one_div, inv_pow]
    rw [Real.sq_sqrt hz0]
  have hgLp : MemLp g 2 ν :=
    (memLp_two_iff_integrable_sq hgmeas).2 hgSq
  have hfLp' : MemLp f (ENNReal.ofReal (2 : ℝ)) ν := by simpa using hfLp
  have hgLp' : MemLp g (ENNReal.ofReal (2 : ℝ)) ν := by simpa using hgLp
  have hfnonneg : 0 ≤ᵐ[ν] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    exact div_nonneg (abs_nonneg _) (by linarith [hz.1])
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg
    Real.HolderConjugate.two_two
    (f := f) (g := g) (μ := ν)
    hfnonneg
    (Filter.Eventually.of_forall fun z ↦ div_nonneg (by norm_num)
      (Real.sqrt_nonneg _))
    hfLp' hgLp'
  have hfIntegral :
      (∫ z, f z ^ (2 : ℝ) ∂ν) =
        harperSquarefreeCoefficientPrefixEnergy y omega := by
    simp only [Real.rpow_two]
    change (∫ z in Set.Ioc (1 : ℝ) (y : ℝ),
      (|Problem520.ΨReal omega z y| / z) ^ 2) = _
    simp only [div_pow]
    rfl
  have hgIntegral : (∫ z, g z ^ (2 : ℝ) ∂ν) = Real.log (y : ℝ) := by
    simp only [Real.rpow_two]
    change (∫ z in Set.Ioc (1 : ℝ) (y : ℝ), (1 / Real.sqrt z) ^ 2) = _
    calc
      (∫ z in Set.Ioc (1 : ℝ) (y : ℝ), (1 / Real.sqrt z) ^ 2) =
          ∫ z in Set.Ioc (1 : ℝ) (y : ℝ), z⁻¹ := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro z hz
        have hz0 : 0 ≤ z := by linarith [hz.1]
        simp only [one_div, inv_pow]
        rw [Real.sq_sqrt hz0]
      _ = ∫ z in (1 : ℝ)..(y : ℝ), z⁻¹ := by
        rw [intervalIntegral.integral_of_le (by exact_mod_cast hy.le)]
      _ = Real.log (y : ℝ) := by
        rw [integral_inv_of_pos (by norm_num)
          (by exact_mod_cast Nat.zero_lt_of_lt hy)]
        simp
  rw [hfIntegral, hgIntegral] at hholder
  norm_num [Real.sqrt_eq_rpow, harperSquarefreeCoefficientWeightedL1,
    ν, f, g] at hholder ⊢
  exact hholder



theorem harperSquarefreeCoefficientPrefixEnergy_le_smoothEnergy
    (y : ℕ) (omega : Problem520.Omega) :
    harperSquarefreeCoefficientPrefixEnergy y omega ≤
      Problem520.smoothEnergy omega y := by
  unfold harperSquarefreeCoefficientPrefixEnergy Problem520.smoothEnergy
  apply setIntegral_mono_set
    (Problem520.integrableOn_smoothEnergy_integrand omega y)
  · exact Filter.Eventually.of_forall fun z ↦
      div_nonneg (sq_nonneg _) (sq_nonneg _)
  · exact Filter.Eventually.of_forall fun z hz ↦ by
      exact (show (0 : ℝ) < z by linarith [hz.1])



theorem harperSquarefreeCoefficientPrefixEnergy_eq_partialSum
    (y : ℕ) (omega : Problem520.Omega) :
    harperSquarefreeCoefficientPrefixEnergy y omega =
      ∫ z in Set.Ioc (1 : ℝ) (y : ℝ),
        |Problem520.partialSum omega ⌊z⌋₊| ^ 2 / z ^ 2 := by
  unfold harperSquarefreeCoefficientPrefixEnergy
  apply setIntegral_congr_fun measurableSet_Ioc
  intro z hz
  change |Problem520.ΨReal omega z y| ^ 2 / z ^ 2 =
    |Problem520.partialSum omega ⌊z⌋₊| ^ 2 / z ^ 2
  rw [ΨReal_eq_squarefreePartialSum_of_le omega hz.2]



noncomputable def harperSquarefreeCoefficientNormalizedEnergy
    (y : ℕ) (omega : Problem520.Omega) : ℝ :=
  (2 * Real.pi) * harperSquarefreeCoefficientPrefixEnergy y omega /
    Real.log (y : ℝ)

theorem harperSquarefreeCoefficientNormalizedEnergy_nonneg
    {y : ℕ} (hy : 1 < y) (omega : Problem520.Omega) :
    0 ≤ harperSquarefreeCoefficientNormalizedEnergy y omega := by
  unfold harperSquarefreeCoefficientNormalizedEnergy
  exact div_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
      (harperSquarefreeCoefficientPrefixEnergy_nonneg y omega))
    (Real.log_pos (by exact_mod_cast hy)).le





theorem weightedL1_div_log_le_normalizedEnergy_half
    (y : ℕ) (omega : Problem520.Omega) (hy : 1 < y) :
    harperSquarefreeCoefficientWeightedL1 y omega / Real.log (y : ℝ) ≤
      harperSquarefreeCoefficientNormalizedEnergy y omega ^ ((1 : ℝ) / 2) := by
  let W : ℝ := harperSquarefreeCoefficientWeightedL1 y omega
  let E : ℝ := harperSquarefreeCoefficientPrefixEnergy y omega
  let L : ℝ := Real.log (y : ℝ)
  let Z : ℝ := harperSquarefreeCoefficientNormalizedEnergy y omega
  have hW0 : 0 ≤ W := harperSquarefreeCoefficientWeightedL1_nonneg y omega
  have hE0 : 0 ≤ E := harperSquarefreeCoefficientPrefixEnergy_nonneg y omega
  have hL : 0 < L := Real.log_pos (by exact_mod_cast hy)
  have hZ0 : 0 ≤ Z :=
    harperSquarefreeCoefficientNormalizedEnergy_nonneg hy omega
  have hCauchy : W ≤ Real.sqrt E * Real.sqrt L := by
    simpa only [W, E, L] using
      coefficientWeightedL1_le_sqrt_prefixEnergy_mul_sqrt_log y omega hy
  have hright0 : 0 ≤ Real.sqrt E * Real.sqrt L :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hWsq : W ^ 2 ≤ E * L := by
    have hsquare := (sq_le_sq₀ hW0 hright0).2 hCauchy
    rw [mul_pow, Real.sq_sqrt hE0, Real.sq_sqrt hL.le] at hsquare
    exact hsquare
  have hquot0 : 0 ≤ W / L := div_nonneg hW0 hL.le
  have hquotSq : (W / L) ^ 2 ≤ Z := by
    have hpi : (1 : ℝ) ≤ 2 * Real.pi := by nlinarith [Real.pi_gt_three]
    have hZE : Z = (2 * Real.pi) * E / L := by
      simp only [Z, E, L, harperSquarefreeCoefficientNormalizedEnergy]
    rw [hZE, div_pow]
    have hfirst : W ^ 2 / L ^ 2 ≤ E / L := by
      apply (div_le_div_iff₀ (sq_pos_of_pos hL) hL).2
      nlinarith [hWsq]
    have hscale : E ≤ (2 * Real.pi) * E := by nlinarith
    exact hfirst.trans (div_le_div_of_nonneg_right hscale hL.le)
  have hsqrt : Real.sqrt Z = Z ^ ((1 : ℝ) / 2) :=
    Real.sqrt_eq_rpow Z
  rw [← hsqrt]
  exact (sq_le_sq₀ hquot0 (Real.sqrt_nonneg Z)).1 (by
    rw [Real.sq_sqrt hZ0]
    exact hquotSq)

theorem measurable_harperSquarefreeCoefficientNormalizedEnergy (y : ℕ) :
    Measurable fun omega : Problem520.Omega ↦
      harperSquarefreeCoefficientNormalizedEnergy y omega := by
  unfold harperSquarefreeCoefficientNormalizedEnergy
  exact ((measurable_harperSquarefreeCoefficientPrefixEnergy y).const_mul
    (2 * Real.pi)).div measurable_const



theorem harperSquarefreeCoefficientNormalizedEnergy_le_initial
    {y : ℕ} (hy : 1 < y) (omega : Problem520.Omega) :
    harperSquarefreeCoefficientNormalizedEnergy y omega ≤
      Problem520.harperInitialNormalizedEnergy y omega := by
  have hlog : 0 < Real.log (y : ℝ) :=
    Real.log_pos (by exact_mod_cast hy)
  unfold harperSquarefreeCoefficientNormalizedEnergy
    Problem520.harperInitialNormalizedEnergy
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (harperSquarefreeCoefficientPrefixEnergy_le_smoothEnergy y omega)
      (mul_nonneg (by norm_num) Real.pi_pos.le)) hlog.le

theorem integrable_harperSquarefreeCoefficientNormalizedEnergy
    {y : ℕ} (hy : 1 < y) :
    Integrable (harperSquarefreeCoefficientNormalizedEnergy y) Problem520.μ := by
  apply (Problem520.integrable_harperInitialNormalizedEnergy y).mono'
  · exact (measurable_harperSquarefreeCoefficientNormalizedEnergy y).aestronglyMeasurable
  · exact ae_of_all _ fun omega ↦ by
      have hZ0 := harperSquarefreeCoefficientNormalizedEnergy_nonneg hy omega
      have hH0 := Problem1144.harperInitialNormalizedEnergy_nonneg hy omega
      simpa only [Real.norm_eq_abs, abs_of_nonneg hZ0, abs_of_nonneg hH0] using
        harperSquarefreeCoefficientNormalizedEnergy_le_initial hy omega

theorem integrable_harperSquarefreeCoefficientNormalizedEnergy_half
    {y : ℕ} (hy : 1 < y) :
    Integrable (fun omega ↦
      harperSquarefreeCoefficientNormalizedEnergy y omega ^ ((1 : ℝ) / 2))
        Problem520.μ := by
  exact Problem520.integrable_rpow_of_integrable_nonneg
    (integrable_harperSquarefreeCoefficientNormalizedEnergy hy)
    (harperSquarefreeCoefficientNormalizedEnergy_nonneg hy)
    (by norm_num) (by norm_num)

theorem integrable_harperSquarefreeCoefficientWeightedL1_div_log
    {y : ℕ} (hy : 1 < y) :
    Integrable (fun omega ↦
      harperSquarefreeCoefficientWeightedL1 y omega / Real.log (y : ℝ))
        Problem520.μ := by
  apply (integrable_harperSquarefreeCoefficientNormalizedEnergy_half hy).mono'
  · exact ((measurable_harperSquarefreeCoefficientWeightedL1 y).div
      measurable_const).aestronglyMeasurable
  · exact ae_of_all _ fun omega ↦ by
      have hleft0 : 0 ≤ harperSquarefreeCoefficientWeightedL1 y omega /
          Real.log (y : ℝ) :=
        div_nonneg (harperSquarefreeCoefficientWeightedL1_nonneg y omega)
          (Real.log_pos (by exact_mod_cast hy)).le
      have hright0 : 0 ≤
          harperSquarefreeCoefficientNormalizedEnergy y omega ^ ((1 : ℝ) / 2) :=
        Real.rpow_nonneg
          (harperSquarefreeCoefficientNormalizedEnergy_nonneg hy omega) _
      simpa only [Real.norm_eq_abs, abs_of_nonneg hleft0,
        abs_of_nonneg hright0] using
        weightedL1_div_log_le_normalizedEnergy_half y omega hy

theorem measurableSet_halfMomentLargeEvent_squarefreeCoefficient
    (y : ℕ) (a : ℝ) :
    MeasurableSet (halfMomentLargeEvent
      (harperSquarefreeCoefficientNormalizedEnergy y) a) := by
  unfold halfMomentLargeEvent
  exact measurableSet_le measurable_const
    ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).measurable.comp
      (measurable_harperSquarefreeCoefficientNormalizedEnergy y))



theorem integrable_harperSquarefreeCoefficientNormalizedEnergy_twoThird
    {y : ℕ} (hy : 1 < y) :
    Integrable (fun omega : Problem520.Omega ↦
      harperSquarefreeCoefficientNormalizedEnergy y omega ^
        Problem520.harperTwoThird) Problem520.μ := by
  let Z : Problem520.Omega → ℝ := fun omega ↦
    harperSquarefreeCoefficientNormalizedEnergy y omega
  let H : Problem520.Omega → ℝ := fun omega ↦
    Problem520.harperInitialNormalizedEnergy y omega
  have hmajor : Integrable (fun omega ↦ H omega ^ Problem520.harperTwoThird)
      Problem520.μ :=
    Problem520.integrable_harperInitialNormalizedEnergy_twoThird hy
  apply hmajor.mono'
  · exact ((Real.continuous_rpow_const
      (by norm_num [Problem520.harperTwoThird] :
        (0 : ℝ) ≤ Problem520.harperTwoThird)).measurable.comp
        (measurable_harperSquarefreeCoefficientNormalizedEnergy y)).aestronglyMeasurable
  · exact ae_of_all _ fun omega ↦ by
      have hZ0 : 0 ≤ Z omega :=
        harperSquarefreeCoefficientNormalizedEnergy_nonneg hy omega
      have hZH : Z omega ≤ H omega :=
        harperSquarefreeCoefficientNormalizedEnergy_le_initial hy omega
      have hrpow : Z omega ^ Problem520.harperTwoThird ≤
          H omega ^ Problem520.harperTwoThird :=
        Real.rpow_le_rpow hZ0 hZH
          (by norm_num [Problem520.harperTwoThird])
      have hZpow : 0 ≤ Z omega ^ Problem520.harperTwoThird :=
        Real.rpow_nonneg hZ0 _
      have hH0 : 0 ≤ H omega := hZ0.trans hZH
      have hHpow : 0 ≤ H omega ^ Problem520.harperTwoThird :=
        Real.rpow_nonneg hH0 _
      simpa only [Real.norm_eq_abs, abs_of_nonneg hZpow,
        abs_of_nonneg hHpow, Z, H] using hrpow

theorem integral_harperSquarefreeCoefficientNormalizedEnergy_twoThird_le_initial
    {y : ℕ} (hy : 1 < y) :
    (∫ omega,
        harperSquarefreeCoefficientNormalizedEnergy y omega ^
          Problem520.harperTwoThird ∂Problem520.μ) ≤
      ∫ omega,
        Problem520.harperInitialNormalizedEnergy y omega ^
          Problem520.harperTwoThird ∂Problem520.μ := by
  apply integral_mono
    (integrable_harperSquarefreeCoefficientNormalizedEnergy_twoThird hy)
    (Problem520.integrable_harperInitialNormalizedEnergy_twoThird hy)
  intro omega
  exact Real.rpow_le_rpow
    (harperSquarefreeCoefficientNormalizedEnergy_nonneg hy omega)
    (harperSquarefreeCoefficientNormalizedEnergy_le_initial hy omega)
    (by norm_num [Problem520.harperTwoThird])

theorem integral_harperSquarefreeCoefficientNormalizedEnergy_twoThird_le_of_harperBound
    {C : ℝ} {Y y : ℕ}
    (hHarper : Problem520.HarperRademacherInitialMomentBound C Y)
    (hY : Y ≤ y) (hy : 2 ≤ y) :
    (∫ omega,
        harperSquarefreeCoefficientNormalizedEnergy y omega ^
          Problem520.harperTwoThird ∂Problem520.μ) ≤
      C / (1 + Problem520.logLogNat y) ^ ((1 : ℝ) / 3) := by
  exact (integral_harperSquarefreeCoefficientNormalizedEnergy_twoThird_le_initial
    (by omega)).trans (hHarper y hY hy)







def HarperSquarefreeCoefficientWeightedL1LowerBound (c : ℝ) (Y : ℕ) : Prop :=
  ∀ y : ℕ, Y ≤ y → 4 ≤ y →
    c * harperInitialCriticalScale y ^ ((1 : ℝ) / 2) ≤
      ∫ omega,
        harperSquarefreeCoefficientWeightedL1 y omega / Real.log (y : ℝ)
          ∂Problem520.μ

def HarperSquarefreeCoefficientWeightedL1LowerStatement : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ Y : ℕ,
    HarperSquarefreeCoefficientWeightedL1LowerBound c Y


def HarperSquarefreeCoefficientHalfMomentLowerBound (c : ℝ) (Y : ℕ) : Prop :=
  ∀ y : ℕ, Y ≤ y → 4 ≤ y →
    c * harperInitialCriticalScale y ^ ((1 : ℝ) / 2) ≤
      ∫ omega,
        harperSquarefreeCoefficientNormalizedEnergy y omega ^ ((1 : ℝ) / 2)
          ∂Problem520.μ

def HarperSquarefreeCoefficientHalfMomentLowerStatement : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ Y : ℕ,
    HarperSquarefreeCoefficientHalfMomentLowerBound c Y



theorem harperSquarefreeCoefficientHalfMomentLowerBound_of_weightedL1
    {c : ℝ} {Y : ℕ}
    (hweighted : HarperSquarefreeCoefficientWeightedL1LowerBound c Y) :
    HarperSquarefreeCoefficientHalfMomentLowerBound c Y := by
  intro y hY hy
  refine (hweighted y hY hy).trans ?_
  apply integral_mono
    (integrable_harperSquarefreeCoefficientWeightedL1_div_log (by omega))
    (integrable_harperSquarefreeCoefficientNormalizedEnergy_half (by omega))
  intro omega
  exact weightedL1_div_log_le_normalizedEnergy_half y omega (by omega)





theorem harperSquarefreeCoefficientCriticalEnergy_probability_lower
    {c C : ℝ} {Yhalf Ytwo y : ℕ}
    (hc : 0 < c) (hC : 0 < C)
    (hhalf : HarperSquarefreeCoefficientHalfMomentLowerBound c Yhalf)
    (htwo : Problem520.HarperRademacherInitialMomentBound C Ytwo)
    (hyHalf : Yhalf ≤ y) (hyTwo : Ytwo ≤ y) (hy : 4 ≤ y) :
    (c / (2 * C ^ ((3 : ℝ) / 4))) ^ (4 : ℝ) ≤
      Problem520.μ.real
        (halfMomentLargeEvent
          (harperSquarefreeCoefficientNormalizedEnergy y)
          (c * harperInitialCriticalScale y ^ ((1 : ℝ) / 2))) := by
  let Z : Problem520.Omega → ℝ :=
    harperSquarefreeCoefficientNormalizedEnergy y
  let K : ℝ := harperInitialCriticalScale y
  have hy1 : 1 < y := by omega
  have hZnonneg : ∀ omega, 0 ≤ Z omega :=
    harperSquarefreeCoefficientNormalizedEnergy_nonneg hy1
  have hZint : Integrable Z Problem520.μ :=
    integrable_harperSquarefreeCoefficientNormalizedEnergy hy1
  have hhalfInt : Integrable
      (fun omega ↦ Z omega ^ ((1 : ℝ) / 2)) Problem520.μ :=
    integrable_harperSquarefreeCoefficientNormalizedEnergy_half hy1
  have htwoInt : Integrable
      (fun omega ↦ Z omega ^ ((2 : ℝ) / 3)) Problem520.μ := by
    simpa only [Z, Problem520.harperTwoThird] using
      integrable_harperSquarefreeCoefficientNormalizedEnergy_twoThird hy1
  have hhalfLp : MemLp (fun omega ↦ Z omega ^ ((1 : ℝ) / 2))
      (ENNReal.ofReal ((4 : ℝ) / 3)) Problem520.μ := by
    have h := Problem520.memLp_rpow_of_integrable_rpow
      (ν := Problem520.μ) (Z := Z)
      (q := (1 : ℝ) / 2) (r := (2 : ℝ) / 3)
      (by norm_num) (by norm_num) hZint hZnonneg htwoInt
    norm_num at h ⊢
    exact h
  have htwoScale :
      (∫ omega, Z omega ^ ((2 : ℝ) / 3) ∂Problem520.μ) ≤
        C * K ^ ((2 : ℝ) / 3) := by
    calc
      (∫ omega, Z omega ^ ((2 : ℝ) / 3) ∂Problem520.μ) ≤
          C / (1 + Problem520.logLogNat y) ^ ((1 : ℝ) / 3) := by
        simpa only [Z, Problem520.harperTwoThird] using
          integral_harperSquarefreeCoefficientNormalizedEnergy_twoThird_le_of_harperBound
            htwo hyTwo (by omega)
      _ = C * K ^ ((2 : ℝ) / 3) := by
        rw [harperInitialCriticalScale_rpow_twoThird hy]
        ring
  exact criticalScale_halfMoment_twoThird_probability_lower
    (nu := Problem520.μ) (Z := Z) (c := c) (C := C) (K := K)
    (measurableSet_halfMomentLargeEvent_squarefreeCoefficient y
      (c * K ^ ((1 : ℝ) / 2)))
    hZnonneg hhalfInt hhalfLp hc hC (harperInitialCriticalScale_pos hy)
    (hhalf y hyHalf hy) htwoScale

theorem exists_harperSquarefreeCoefficientCriticalEnergy_fixedProbability
    (hhalfStatement : HarperSquarefreeCoefficientHalfMomentLowerStatement) :
    ∃ delta : ℝ, 0 < delta ∧ ∃ c : ℝ, 0 < c ∧ ∃ Y : ℕ, ∀ y : ℕ,
      Y ≤ y →
      delta ≤ Problem520.μ.real
        (halfMomentLargeEvent
          (harperSquarefreeCoefficientNormalizedEnergy y)
          (c * harperInitialCriticalScale y ^ ((1 : ℝ) / 2))) := by
  obtain ⟨c, hc, Yhalf, hhalf⟩ := hhalfStatement
  obtain ⟨C, hC, Ytwo, _hYtwo, htwo⟩ :=
    Problem520.harperRademacherInitialMomentStatement_unconditional
  let delta : ℝ := (c / (2 * C ^ ((3 : ℝ) / 4))) ^ (4 : ℝ)
  have hdelta : 0 < delta := by
    exact Real.rpow_pos_of_pos
      (div_pos hc (mul_pos (by norm_num) (Real.rpow_pos_of_pos hC _))) _
  refine ⟨delta, hdelta, c, hc, max 4 (max Yhalf Ytwo), ?_⟩
  intro y hy
  have hy4 : 4 ≤ y := (le_max_left _ _).trans hy
  have hyBoth : max Yhalf Ytwo ≤ y := (le_max_right _ _).trans hy
  have hyHalf : Yhalf ≤ y := (le_max_left _ _).trans hyBoth
  have hyTwo : Ytwo ≤ y := (le_max_right _ _).trans hyBoth
  simpa only [delta] using
    harperSquarefreeCoefficientCriticalEnergy_probability_lower
      hc hC hhalf htwo hyHalf hyTwo hy4

end Problem1144
end Erdos

end
