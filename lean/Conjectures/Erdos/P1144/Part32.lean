import Conjectures.Erdos.P1144.Part31
import Conjectures.Erdos.P1144.Part25
import Conjectures.Erdos.P1144.Part19
import Conjectures.Erdos.P1144.Part22

-- Adapted from Sigurd William Rachlew Høystad's Erdős #1144 proof.
-- https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6
-- Apache-2.0, see the original project license and third-party notices.

-- Adapted from Erdos/Problem520/HarperMovingHeightMomentIteration.lean.
section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Erdos
namespace Problem520














theorem exists_integral_harperMovingHeight_twoThird_le_iterated :
    ∃ E ≥ 0, ∃ D ≥ 0, ∃ J : ℕ,
      ∀ M start n y : ℕ,
        J + Nat.clog 2 (M + 1) ≤ start → 0 < n →
        harperBlockEndpoint (start + n) ≤ y → 2 ≤ y →
      ∀ I : Set ℝ, MeasurableSet I → volume I ≠ ∞ →
      (∀ t ∈ I, 1 ≤ |t|) → (∀ t ∈ I, |t| ≤ M) →
      ∀ C : ℝ, Real.log 4 ≤ C → ∀ L : ℕ,
        harperDyadicMomentGap L * Real.sqrt (n : ℝ) ≤ 2 →
        (∫ omega, harperEulerSetEnergy y I omega ^ harperTwoThird ∂μ) ≤
          harperDyadicMomentWeight (Real.sqrt (n : ℝ)) 0 *
            (2 *
                (harperPositiveLogDyadicGoodConstant
                    (volume.real I) harperTiltedPositiveLogSlope
                    (harperExplicitPrefixPositiveLogOffset
                      start M 0 E D + 3) C +
                  2 * Real.exp (-C)) +
              2 * max 1
                (harperExplicitMertensConstant * volume.real I)) := by
  obtain ⟨E, hE, D, hD, J, hstep⟩ :=
    exists_integral_harperEulerSetEnergy_rpow_le_of_explicitPrefixPositiveLog_unconditional
  refine ⟨E, hE, D, hD, J, ?_⟩
  intro M start n y hstart hn hyEndpoint hy I hI hIfinite
    htLower htUpper C hC L hstop
  let Z : Omega → ℝ := harperEulerSetEnergy y I
  let N : ℝ := Real.sqrt (n : ℝ)
  let V : ℝ := volume.real I
  let K : ℝ := harperTiltedPositiveLogSlope
  let X : ℝ :=
    harperExplicitPrefixPositiveLogOffset start M 0 E D + 3
  let T : ℝ := harperExplicitMertensConstant * V
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hN : 0 < N := by
    dsimp only [N]
    exact Real.sqrt_pos.2 hnR
  have hV : 0 ≤ V := by
    dsimp only [V]
    exact measureReal_nonneg
  have hK : 0 ≤ K := by
    dsimp only [K]
    exact harperTiltedPositiveLogSlope_nonneg
  have hC0 : 0 ≤ C := by
    have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    linarith
  have hX : 0 ≤ X := by
    dsimp only [X]
    have hoffset := harperExplicitPrefixPositiveLogOffset_nonneg
      start M (B := 0) (E := E) (D := D) (by norm_num) hE hD
    linarith
  have hT : 0 ≤ T := by
    dsimp only [T]
    exact mul_nonneg harperExplicitMertensConstant_pos.le hV
  have hA : 0 ≤
      harperPositiveLogDyadicGoodConstant V K X C := by
    unfold harperPositiveLogDyadicGoodConstant
    exact le_max_of_le_left (by norm_num)
  have hZ : Integrable Z μ := by
    dsimp only [Z]
    exact integrable_harperEulerSetEnergy y hI hIfinite
  have hZnonneg : ∀ omega, 0 ≤ Z omega := by
    dsimp only [Z]
    exact harperEulerSetEnergy_nonneg (by omega) hI
  have hrec : ∀ m, m < L →
      (∫ omega, Z omega ^ harperDyadicMomentExponent m ∂μ) ≤
        harperPositiveLogDyadicGoodConstant V K X C *
            harperDyadicMomentWeight N m +
          (1 * Real.exp (-2 * C / harperDyadicMomentGap m)) ^
              harperDyadicBadHolderExponent m *
            (∫ omega,
                Z omega ^ harperDyadicMomentExponent (m + 1) ∂μ) ^
              (harperDyadicMomentExponent m /
                harperDyadicMomentExponent (m + 1)) := by
    intro m hm
    let B : ℝ := C / harperDyadicMomentGap m
    let x : ℝ := harperExplicitPrefixPositiveLogOffset start M B E D
    let H : ℝ := harperTiltedPositiveLogProbabilityBound n x
    have hB : 0 ≤ B := by
      dsimp only [B]
      exact div_nonneg hC0 (harperDyadicMomentGap_pos m).le
    have hx : 0 ≤ x := by
      dsimp only [x]
      exact harperExplicitPrefixPositiveLogOffset_nonneg
        start M hB hE hD
    have hH0 : 0 ≤ H := by
      dsimp only [H]
      exact harperTiltedPositiveLogProbabilityBound_nonneg n hx
    have hH : H ≤ K *
        (X + C / harperDyadicMomentGap m) / N := by
      apply le_of_eq
      unfold H harperTiltedPositiveLogProbabilityBound
      dsimp only [K, X, N, x, B, harperTiltedPositiveLogSlope]
      unfold harperExplicitPrefixPositiveLogOffset
      ring
    have hraw := hstep M start n y hstart hn hyEndpoint hy
      I hI hIfinite htLower htUpper B hB
      (harperDyadicMomentExponent m)
      (harperDyadicMomentExponent (m + 1))
      (harperDyadicMomentExponent_pos m)
      (harperDyadicMomentExponent_strictMono (Nat.lt_succ_self m))
      (harperDyadicMomentExponent_lt_one (m + 1)).le
    have hraw' :
        (∫ omega, Z omega ^ harperDyadicMomentExponent m ∂μ) ≤
          (harperExplicitMertensConstant * (V * H)) ^
              harperDyadicMomentExponent m +
            Real.exp (-2 * C / harperDyadicMomentGap m) ^
                harperDyadicBadHolderExponent m *
              (∫ omega,
                  Z omega ^ harperDyadicMomentExponent (m + 1) ∂μ) ^
                (harperDyadicMomentExponent m /
                  harperDyadicMomentExponent (m + 1)) := by
      simpa only [Z, V, H, x, B, harperDyadicBadHolderExponent,
        div_eq_mul_inv, mul_assoc] using hraw
    have hconverted :=
      harperDyadicRecurrence_of_explicitPositiveLogStep
        m hV hN hK hX hC0 hH0 hH hraw'
    simpa only [Z, V, K, X, N, H, x, B, one_mul] using hconverted
  have hfirst : (∫ omega, Z omega ∂μ) ≤ T := by
    dsimp only [Z, T, V]
    exact integral_harperEulerSetEnergy_le_explicitMertens_mul_volume
      hy hI hIfinite
  have hdirect := integral_rpow_twoThird_le_of_harperDyadicRecurrences
    Z (N := N) (C := C) (Kbad := 1)
      (A := harperPositiveLogDyadicGoodConstant V K X C)
      (T := T) (L := L)
      hN (by norm_num) (by simpa using hC) hA hT hZ hZnonneg
      hrec hfirst (by simpa only [N] using hstop)
  simpa only [Z, N, V, K, X, T, max_self, one_mul, mul_one] using hdirect

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperUnconditionalFinalAssembly.lean.
section

open Finset MeasureTheory Set
open scoped BigOperators

namespace Erdos
namespace Problem520


















def HarperEconomicalLocalMomentBound (C : ℝ) (J : ℕ) : Prop :=
  ∀ y : ℕ, 8 * (J + 2) ≤ harperAvailableLogScale y → 4 ≤ y →
    ∀ positive shell, shell < harperEconomicalVerticalTruncation y →
      (∫ omega,
          harperEulerLocalEnergy y positive shell omega ^ harperTwoThird ∂μ) ≤
        (C * (1 + logLogNat y) ^ (-(1 : ℝ) / 3)) *
          harperLocalMomentLoss shell


def HarperEconomicalCentralUnitMomentBound (C : ℝ) (J : ℕ) : Prop :=
  ∀ y : ℕ, 8 * (J + 2) ≤ harperAvailableLogScale y → 4 ≤ y →
    (∫ omega,
        harperEulerSetEnergy y harperCentralUnitSet omega ^ harperTwoThird ∂μ) ≤
      C * (1 + logLogNat y) ^ (-(1 : ℝ) / 3)



def HarperEconomicalNoncentralLocalMomentBound
    (C : ℝ) (J : ℕ) : Prop :=
  ∀ y : ℕ, 8 * (J + 2) ≤ harperAvailableLogScale y → 4 ≤ y →
    ∀ positive shell, 1 ≤ shell →
      shell < harperEconomicalVerticalTruncation y →
        (∫ omega,
            harperEulerLocalEnergy y positive shell omega ^ harperTwoThird ∂μ) ≤
          (C * (1 + logLogNat y) ^ (-(1 : ℝ) / 3)) *
            harperLocalMomentLoss shell

theorem one_add_logLogNat_pos_of_four_le
    {y : ℕ} (hy : 4 ≤ y) :
    0 < 1 + logLogNat y := by
  have hyR : (4 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have hlogFour : (1 : ℝ) < Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
    nlinarith [Real.log_two_gt_d9]
  have hlogMono : Real.log (4 : ℝ) ≤ Real.log (y : ℝ) := by
    exact Real.strictMonoOn_log.monotoneOn
      (show (4 : ℝ) ∈ Set.Ioi 0 by norm_num)
      (show (y : ℝ) ∈ Set.Ioi 0 by
        rw [Set.mem_Ioi]
        positivity)
      hyR
  have hlogY : (1 : ℝ) < Real.log (y : ℝ) := hlogFour.trans_le hlogMono
  have hloglog : 0 < Real.log (Real.log (y : ℝ)) := by
    rw [← Real.log_one]
    exact Real.strictMonoOn_log
      (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
      (show Real.log (y : ℝ) ∈ Set.Ioi 0 by
        rw [Set.mem_Ioi]
        linarith)
      hlogY
  unfold logLogNat
  linarith

theorem one_le_harperLocalMomentLoss_public (shell : ℕ) :
    1 ≤ harperLocalMomentLoss shell := by
  unfold harperLocalMomentLoss harperShellScale
  exact Real.one_le_rpow (by norm_num) (by norm_num)




theorem harperScheduledLogTaylorAllowance_le_four_thirds (start : ℕ) :
    harperScheduledLogTaylorAllowance start ≤ (4 / 3 : ℝ) := by
  have hendNat : 1 ≤ harperBlockEndpoint start := by
    exact (by omega : 1 ≤ 16).trans (harperBlockEndpoint_ge_sixteen start)
  have hend : (1 : ℝ) ≤ (harperBlockEndpoint start : ℝ) := by
    exact_mod_cast hendNat
  have hendPos : (0 : ℝ) < (harperBlockEndpoint start : ℝ) := by
    exact_mod_cast harperBlockEndpoint_pos start
  have hsqrtPos : 0 < Real.sqrt (harperBlockEndpoint start : ℝ) :=
    Real.sqrt_pos.2 hendPos
  have hsqrtOne : 1 ≤ Real.sqrt (harperBlockEndpoint start : ℝ) :=
    Real.one_le_sqrt.mpr hend
  have hinv :
      (Real.sqrt (harperBlockEndpoint start : ℝ))⁻¹ ≤ 1 :=
    (inv_le_one₀ hsqrtPos).2 hsqrtOne
  unfold harperScheduledLogTaylorAllowance
  nlinarith



theorem
    harperExplicitPrefixPositiveLogOffset_economicalShellStart_zero_add_three_le
    (J shell : ℕ) {E D : ℝ} (hE : 0 ≤ E) (hD : 0 ≤ D) :
    harperExplicitPrefixPositiveLogOffset
          (harperEconomicalShellStart J shell) (shell + 1) 0 E D + 3 ≤
      (harperShellEntropyLossConstant J + E / 2 + D + 13 / 3) *
        harperLocalMomentLoss shell := by
  let L : ℝ := harperLocalMomentLoss shell
  have hbase :=
    harperExplicitPrefixEntropyBase_economicalShellStart_le_localMomentLoss
      J shell
  have htaylor :=
    harperScheduledLogTaylorAllowance_le_four_thirds
      (harperEconomicalShellStart J shell)
  have hL : 1 ≤ L := by
    simpa only [L] using one_le_harperLocalMomentLoss_public shell
  have hfixed : 0 ≤ E / 2 + D + 13 / 3 := by positivity
  unfold harperExplicitPrefixPositiveLogOffset
  calc
    harperExplicitPrefixEntropyBase
          (harperEconomicalShellStart J shell) (shell + 1) +
        0 + E / 2 + D +
          harperScheduledLogTaylorAllowance
            (harperEconomicalShellStart J shell) + 3 ≤
        harperShellEntropyLossConstant J * L +
          (E / 2 + D + 13 / 3) := by
      dsimp only [L] at hbase ⊢
      linarith
    _ ≤ (harperShellEntropyLossConstant J + E / 2 + D + 13 / 3) *
        L := by
      have hmul := mul_nonneg hfixed (sub_nonneg.mpr hL)
      nlinarith



theorem harperPositiveLogDyadicGoodConstant_economicalShell_le
    (J shell : ℕ) {E D C : ℝ}
    (hE : 0 ≤ E) (hD : 0 ≤ D) (hC : 0 ≤ C) :
    harperPositiveLogDyadicGoodConstant 1 harperTiltedPositiveLogSlope
        (harperExplicitPrefixPositiveLogOffset
          (harperEconomicalShellStart J shell) (shell + 1) 0 E D + 3) C ≤
      max 1
          (harperExplicitMertensConstant * harperTiltedPositiveLogSlope *
            (harperShellEntropyLossConstant J + E / 2 + D + 13 / 3 + C)) *
        harperLocalMomentLoss shell := by
  let L : ℝ := harperLocalMomentLoss shell
  let X : ℝ :=
    harperExplicitPrefixPositiveLogOffset
      (harperEconomicalShellStart J shell) (shell + 1) 0 E D + 3
  let Xbound : ℝ :=
    harperShellEntropyLossConstant J + E / 2 + D + 13 / 3
  let Qbound : ℝ :=
    harperExplicitMertensConstant * harperTiltedPositiveLogSlope *
      (Xbound + C)
  have hL : 1 ≤ L := by
    simpa only [L] using one_le_harperLocalMomentLoss_public shell
  have hX :=
    harperExplicitPrefixPositiveLogOffset_economicalShellStart_zero_add_three_le
      J shell hE hD
  have hX0 : 0 ≤ X := by
    dsimp only [X]
    have hoffset := harperExplicitPrefixPositiveLogOffset_nonneg
      (harperEconomicalShellStart J shell) (shell + 1)
      (B := 0) (E := E) (D := D) (by norm_num) hE hD
    linarith
  have hXbound0 : 0 ≤ Xbound := by
    dsimp only [Xbound]
    exact add_nonneg
      (add_nonneg
        (add_nonneg (harperShellEntropyLossConstant_nonneg J)
          (div_nonneg hE (by norm_num))) hD)
      (by norm_num)
  have hQbound0 : 0 ≤ Qbound := by
    dsimp only [Qbound]
    exact mul_nonneg
      (mul_nonneg harperExplicitMertensConstant_pos.le
        harperTiltedPositiveLogSlope_nonneg)
      (add_nonneg hXbound0 hC)
  have hQ :
      harperExplicitMertensConstant * 1 * harperTiltedPositiveLogSlope *
          (X + C) ≤ Qbound * L := by
    have hXC : X + C ≤ (Xbound + C) * L := by
      calc
        X + C ≤ Xbound * L + C := by
          dsimp only [X, Xbound, L] at hX ⊢
          linarith
        _ ≤ (Xbound + C) * L := by
          have hmul := mul_nonneg hC (sub_nonneg.mpr hL)
          nlinarith
    have hcoef :
        0 ≤ harperExplicitMertensConstant * harperTiltedPositiveLogSlope :=
      mul_nonneg harperExplicitMertensConstant_pos.le
        harperTiltedPositiveLogSlope_nonneg
    calc
      harperExplicitMertensConstant * 1 * harperTiltedPositiveLogSlope *
          (X + C) =
          (harperExplicitMertensConstant * harperTiltedPositiveLogSlope) *
            (X + C) := by ring
      _ ≤ (harperExplicitMertensConstant * harperTiltedPositiveLogSlope) *
          ((Xbound + C) * L) :=
        mul_le_mul_of_nonneg_left hXC hcoef
      _ = Qbound * L := by
        dsimp only [Qbound]
        ring
  unfold harperPositiveLogDyadicGoodConstant
  apply max_le
  · calc
      1 ≤ max 1 Qbound := le_max_left _ _
      _ ≤ max 1 Qbound * L := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hL
            (le_trans (by norm_num) (le_max_left 1 Qbound))
  · calc
      harperExplicitMertensConstant * 1 * harperTiltedPositiveLogSlope *
          (X + C) ≤ Qbound * L := hQ
      _ ≤ max 1 Qbound * L :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)



theorem exists_harperEconomicalNoncentralLocalMomentBound :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ J : ℕ,
      HarperEconomicalNoncentralLocalMomentBound C J := by
  obtain ⟨E, hE, D, hD, J, hiter⟩ :=
    exists_integral_harperMovingHeight_twoThird_le_iterated
  let Cballot : ℝ := Real.log 4
  let Q : ℝ :=
    max 1
      (harperExplicitMertensConstant * harperTiltedPositiveLogSlope *
        (harperShellEntropyLossConstant J + E / 2 + D + 13 / 3 + Cballot))
  let T : ℝ := max 1 harperExplicitMertensConstant
  let B : ℝ :=
    2 * (Q + 2 * Real.exp (-Cballot)) + 2 * T
  let W : ℝ :=
    (3 : ℝ) ^ (2 / 3 : ℝ) * 4 ^ ((1 : ℝ) / 3)
  let C : ℝ := W * B
  have hCballot : Real.log 4 ≤ Cballot := by rfl
  have hCballot0 : 0 ≤ Cballot := by
    dsimp only [Cballot]
    exact (Real.log_pos (by norm_num)).le
  have hQ0 : 0 ≤ Q := by
    dsimp only [Q]
    exact le_max_of_le_left (by norm_num)
  have hT0 : 0 ≤ T := by
    dsimp only [T]
    exact le_max_of_le_left (by norm_num)
  have hB0 : 0 ≤ B := by
    dsimp only [B]
    positivity
  have hW0 : 0 ≤ W := by
    dsimp only [W]
    positivity
  have hC0 : 0 ≤ C := by
    dsimp only [C]
    exact mul_nonneg hW0 hB0
  refine ⟨C, hC0, J, ?_⟩
  intro y hlarge hy positive shell hshellOne hshell
  let n : ℕ := harperEconomicalShellPathLength y J shell
  let I : Set ℝ := harperEulerUnitInterval positive shell
  let scale : ℝ := 1 + logLogNat y
  let loss : ℝ := harperLocalMomentLoss shell
  have hn : 0 < n := by
    dsimp only [n]
    exact harperEconomicalShellPathLength_pos hlarge hshell
  have hnOne : 1 ≤ n := hn
  have hendpoint :
      harperBlockEndpoint (harperEconomicalShellStart J shell + n) ≤ y := by
    dsimp only [n]
    exact harperBlockEndpoint_economicalShellStart_add_path_le
      (by omega) hlarge hshell
  have hI : MeasurableSet I := by
    dsimp only [I]
    exact measurableSet_harperEulerUnitInterval positive shell
  have hIfinite : volume I ≠ ⊤ := by
    dsimp only [I]
    cases positive <;>
      simp [harperEulerUnitInterval, Real.volume_Ioc, Real.volume_Ico]
  have htLower : ∀ t ∈ I, 1 ≤ |t| := by
    intro t ht
    exact one_le_abs_of_mem_harperEulerUnitInterval positive hshellOne ht
  have htUpper : ∀ t ∈ I, |t| ≤ (shell + 1 : ℕ) := by
    intro t ht
    exact abs_le_succ_of_mem_harperEulerUnitInterval positive shell ht
  have hstop : harperDyadicMomentGap n * Real.sqrt (n : ℝ) ≤ 2 :=
    harperDyadicMomentGap_mul_sqrt_nat_le_two_at_length hnOne
  have hraw := hiter (shell + 1) (harperEconomicalShellStart J shell)
    n y (by simp [harperEconomicalShellStart, harperEconomicalStart]) hn
    hendpoint (by omega) I hI hIfinite htLower htUpper
    Cballot hCballot n hstop
  have hvolume : volume.real I = 1 := by
    dsimp only [I]
    exact volume_real_harperEulerUnitInterval_eq_one positive shell
  have hgood :
      harperPositiveLogDyadicGoodConstant 1 harperTiltedPositiveLogSlope
          (harperExplicitPrefixPositiveLogOffset
            (harperEconomicalShellStart J shell) (shell + 1) 0 E D + 3)
          Cballot ≤ Q * loss := by
    dsimp only [Q, loss]
    exact harperPositiveLogDyadicGoodConstant_economicalShell_le
      J shell hE hD hCballot0
  have hlossOne : 1 ≤ loss := by
    dsimp only [loss]
    exact one_le_harperLocalMomentLoss_public shell
  have hbracket :
      2 *
            (harperPositiveLogDyadicGoodConstant 1
                harperTiltedPositiveLogSlope
                (harperExplicitPrefixPositiveLogOffset
                  (harperEconomicalShellStart J shell) (shell + 1) 0 E D + 3)
                Cballot +
              2 * Real.exp (-Cballot)) +
          2 * max 1 harperExplicitMertensConstant ≤ B * loss := by
    have hexp0 : 0 ≤ Real.exp (-Cballot) := Real.exp_pos _ |>.le
    have htail :
        2 * Real.exp (-Cballot) ≤
          (2 * Real.exp (-Cballot)) * loss := by
      nlinarith
    have hterminal : 2 * T ≤ (2 * T) * loss := by
      nlinarith
    dsimp only [T] at hterminal
    dsimp only [B]
    nlinarith
  have hscale : 0 < scale := by
    dsimp only [scale]
    exact one_add_logLogNat_pos_of_four_le hy
  have hcompare : scale ≤ 4 * (n : ℝ) := by
    dsimp only [scale, n]
    exact one_add_logLogNat_le_four_mul_economicalShellPathLength
      hlarge hshell
  have hweight :
      harperDyadicMomentWeight (Real.sqrt (n : ℝ)) 0 ≤
        W * scale ^ (-(1 : ℝ) / 3) := by
    dsimp only [W]
    exact harperDyadicMomentWeight_sqrt_nat_initial_le_of_scale
      hscale hnOne hcompare
  have hbracket0 :
      0 ≤
        2 *
            (harperPositiveLogDyadicGoodConstant 1
                harperTiltedPositiveLogSlope
                (harperExplicitPrefixPositiveLogOffset
                  (harperEconomicalShellStart J shell) (shell + 1) 0 E D + 3)
                Cballot +
              2 * Real.exp (-Cballot)) +
          2 * max 1 harperExplicitMertensConstant := by
    unfold harperPositiveLogDyadicGoodConstant
    positivity
  have hraw' :
      (∫ omega,
          harperEulerLocalEnergy y positive shell omega ^ harperTwoThird ∂μ) ≤
        harperDyadicMomentWeight (Real.sqrt (n : ℝ)) 0 *
          (2 *
              (harperPositiveLogDyadicGoodConstant 1
                  harperTiltedPositiveLogSlope
                  (harperExplicitPrefixPositiveLogOffset
                    (harperEconomicalShellStart J shell) (shell + 1) 0 E D + 3)
                  Cballot +
                2 * Real.exp (-Cballot)) +
            2 * max 1 harperExplicitMertensConstant) := by
    simpa only [I, harperEulerLocalEnergy, harperEulerSetEnergy, hvolume,
      one_mul, mul_one] using hraw
  calc
    (∫ omega,
        harperEulerLocalEnergy y positive shell omega ^ harperTwoThird ∂μ) ≤
        harperDyadicMomentWeight (Real.sqrt (n : ℝ)) 0 *
          (2 *
              (harperPositiveLogDyadicGoodConstant 1
                  harperTiltedPositiveLogSlope
                  (harperExplicitPrefixPositiveLogOffset
                    (harperEconomicalShellStart J shell) (shell + 1) 0 E D + 3)
                  Cballot +
                2 * Real.exp (-Cballot)) +
            2 * max 1 harperExplicitMertensConstant) := hraw'
    _ ≤ (W * scale ^ (-(1 : ℝ) / 3)) * (B * loss) := by
      exact mul_le_mul hweight hbracket hbracket0
        (mul_nonneg hW0 (Real.rpow_nonneg hscale.le _))
    _ = (C * (1 + logLogNat y) ^ (-(1 : ℝ) / 3)) *
          harperLocalMomentLoss shell := by
      dsimp only [C, scale, loss]
      ring




theorem harperEconomicalLocalMomentBound_of_central_noncentral
    {Ccentral Cnoncentral : ℝ} {Jcentral Jnoncentral : ℕ}
    (hCcentral : 0 ≤ Ccentral) (hCnoncentral : 0 ≤ Cnoncentral)
    (hcentral :
      HarperEconomicalCentralUnitMomentBound Ccentral Jcentral)
    (hnoncentral :
      HarperEconomicalNoncentralLocalMomentBound Cnoncentral Jnoncentral) :
    HarperEconomicalLocalMomentBound
      (Ccentral + Cnoncentral) (max Jcentral Jnoncentral) := by
  intro y hlarge hy positive shell hshell
  have hlargeCentral :
      8 * (Jcentral + 2) ≤ harperAvailableLogScale y := by
    have hJ : Jcentral ≤ max Jcentral Jnoncentral := le_max_left _ _
    omega
  have hlargeNoncentral :
      8 * (Jnoncentral + 2) ≤ harperAvailableLogScale y := by
    have hJ : Jnoncentral ≤ max Jcentral Jnoncentral := le_max_right _ _
    omega
  have hscale0 :
      0 ≤ (1 + logLogNat y) ^ (-(1 : ℝ) / 3) :=
    Real.rpow_nonneg (one_add_logLogNat_pos_of_four_le hy).le _
  cases shell with
  | zero =>
      have hzero :=
        integral_harperEulerLocalEnergy_zero_twoThird_le_of_centralUnit
          (show 2 ≤ y by omega)
          (hcentral y hlargeCentral hy) positive
      calc
        (∫ omega,
            harperEulerLocalEnergy y positive 0 omega ^ harperTwoThird ∂μ) ≤
            Ccentral * (1 + logLogNat y) ^ (-(1 : ℝ) / 3) := hzero
        _ ≤ (Ccentral + Cnoncentral) *
            (1 + logLogNat y) ^ (-(1 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_right hCnoncentral) hscale0
        _ = ((Ccentral + Cnoncentral) *
              (1 + logLogNat y) ^ (-(1 : ℝ) / 3)) *
            harperLocalMomentLoss 0 := by
          simp [harperLocalMomentLoss, harperShellScale]
  | succ shell =>
      have hmain := hnoncentral y hlargeNoncentral hy positive (shell + 1)
        (by omega) hshell
      have hloss0 : 0 ≤ harperLocalMomentLoss (shell + 1) := by
        unfold harperLocalMomentLoss
        exact Real.rpow_nonneg (harperShellScale_pos _).le _
      calc
        (∫ omega,
            harperEulerLocalEnergy y positive (shell + 1) omega ^
              harperTwoThird ∂μ) ≤
            (Cnoncentral *
              (1 + logLogNat y) ^ (-(1 : ℝ) / 3)) *
                harperLocalMomentLoss (shell + 1) := hmain
        _ ≤ ((Ccentral + Cnoncentral) *
              (1 + logLogNat y) ^ (-(1 : ℝ) / 3)) *
                harperLocalMomentLoss (shell + 1) := by
          apply mul_le_mul_of_nonneg_right _ hloss0
          exact mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_left hCcentral) hscale0



theorem one_add_logLogNat_le_sixteen_mul_economicalVerticalTruncation
    {y : ℕ} (havail : 16 ≤ harperAvailableLogScale y) :
    1 + logLogNat y ≤
      16 * (harperEconomicalVerticalTruncation y : ℝ) := by
  let A := harperAvailableLogScale y
  let M := harperEconomicalVerticalTruncation y
  have hlog := logLogNat_le_harperAvailableLogScale_add_one
    (show 1 ≤ harperAvailableLogScale y by omega)
  have hnat : A + 2 ≤ 16 * M := by
    dsimp only [A, M, harperEconomicalVerticalTruncation]
    omega
  have hnatR : (A : ℝ) + 2 ≤ 16 * (M : ℝ) := by
    exact_mod_cast hnat
  dsimp only [A, M] at hnatR ⊢
  linarith



theorem economicalParsevalTail_twoThird_le_scale
    {y : ℕ} (hy : 4 ≤ y)
    (havail : 16 ≤ harperAvailableLogScale y) :
    (2 * harperExplicitMertensConstant /
        (harperEconomicalVerticalTruncation y : ℝ)) ^ harperTwoThird ≤
      (8 * harperExplicitMertensConstant) ^ harperTwoThird *
          4 ^ ((1 : ℝ) / 3) *
        (1 + logLogNat y) ^ (-(1 : ℝ) / 3) := by
  let scale : ℝ := 1 + logLogNat y
  let M : ℕ := harperEconomicalVerticalTruncation y
  have hscale : 0 < scale := by
    simpa only [scale] using one_add_logLogNat_pos_of_four_le hy
  have hM : 1 ≤ M := by
    dsimp only [M, harperEconomicalVerticalTruncation]
    omega
  have hfourM : 1 ≤ 4 * M := by omega
  have hcompare : scale ≤ 4 * ((4 * M : ℕ) : ℝ) := by
    have h := one_add_logLogNat_le_sixteen_mul_economicalVerticalTruncation
      havail
    dsimp only [scale, M] at h ⊢
    convert h using 1 <;> norm_num <;> ring
  have htail := rpow_div_nat_twoThird_le_of_scale_le_four_mul
    (A := 8 * harperExplicitMertensConstant) (scale := scale)
    (n := 4 * M)
    (mul_nonneg (by norm_num) harperExplicitMertensConstant_pos.le)
    hscale hfourM hcompare
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have hfourM0 : ((4 * M : ℕ) : ℝ) ≠ 0 := by positivity
  convert htail using 1 <;>
    simp only [scale, M, harperTwoThird, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [hM0, hfourM0]
  <;> ring




theorem harperRademacherInitialMomentStatement_of_economicalLocalMoments
    {C : ℝ} {J : ℕ} (hC : 0 ≤ C)
    (hlocal : HarperEconomicalLocalMomentBound C J) :
    HarperRademacherInitialMomentStatement := by
  let S : ℝ := ∑' n : ℕ, harperGlobalMomentSeriesTerm n
  let Ctail : ℝ :=
    (8 * harperExplicitMertensConstant) ^ harperTwoThird *
      4 ^ ((1 : ℝ) / 3)
  let Cfinal : ℝ := 1 + 2 * C * 4 ^ harperTwoThird * S + Ctail
  let threshold : ℕ := 8 * (J + 2)
  let Y : ℕ := max 4 (harperBlockEndpoint threshold)
  have hS0 : 0 ≤ S := by
    dsimp only [S]
    exact tsum_nonneg fun n ↦
      Real.rpow_nonneg (harperShellScale_pos n).le _
  have hCtail0 : 0 ≤ Ctail := by
    dsimp only [Ctail]
    exact mul_nonneg
      (Real.rpow_nonneg
        (mul_nonneg (by norm_num) harperExplicitMertensConstant_pos.le) _)
      (Real.rpow_nonneg (by norm_num) _)
  have hCfinal : 0 < Cfinal := by
    dsimp only [Cfinal]
    positivity
  have hY : 2 ≤ Y := by
    dsimp only [Y]
    omega
  refine ⟨Cfinal, hCfinal, Y, hY, ?_⟩
  intro y hyY hy2
  have hy4 : 4 ≤ y := by
    have h4Y : 4 ≤ Y := by
      dsimp only [Y]
      exact le_max_left _ _
    exact h4Y.trans hyY
  have hendpoint : harperBlockEndpoint threshold ≤ y := by
    have hEY : harperBlockEndpoint threshold ≤ Y := by
      dsimp only [Y]
      exact le_max_right _ _
    exact hEY.trans hyY
  have hlarge : 8 * (J + 2) ≤ harperAvailableLogScale y := by
    have h := add_four_le_harperAvailableLogScale_of_blockEndpoint_le
      hendpoint
    dsimp only [threshold] at h ⊢
    omega
  have havail : 16 ≤ harperAvailableLogScale y := by
    have : 16 ≤ 8 * (J + 2) := by omega
    exact this.trans hlarge
  let scale : ℝ := 1 + logLogNat y
  let M : ℕ := harperEconomicalVerticalTruncation y
  have hscale : 0 < scale := by
    simpa only [scale] using one_add_logLogNat_pos_of_four_le hy4
  have hM : 1 ≤ M := by
    dsimp only [M, harperEconomicalVerticalTruncation]
    omega
  let A : ℝ := C * scale ^ (-(1 : ℝ) / 3)
  have hA : 0 ≤ A := by
    dsimp only [A]
    exact mul_nonneg hC (Real.rpow_nonneg hscale.le _)
  have hmoment : ∀ d n, n < M →
      (∫ omega,
          harperEulerLocalEnergy y d n omega ^ harperTwoThird ∂μ) ≤
        A * harperLocalMomentLoss n := by
    intro d n hn
    simpa only [A, scale, M] using hlocal y hlarge hy4 d n hn
  have hparseval :=
    integral_harperInitialNormalizedEnergy_twoThird_le_of_eulerLocalIntervals
      hy2 hM hmoment
  have hsum :
      (∑ n ∈ Finset.range M, harperGlobalMomentSeriesTerm n) ≤ S := by
    dsimp only [S]
    exact summable_harperGlobalMomentSeriesTerm.sum_le_tsum _
      (fun n _ ↦ Real.rpow_nonneg (harperShellScale_pos n).le _)
  have hmain :
      2 * A * 4 ^ harperTwoThird *
          (∑ n ∈ Finset.range M, harperGlobalMomentSeriesTerm n) ≤
        (2 * C * 4 ^ harperTwoThird * S) *
          scale ^ (-(1 : ℝ) / 3) := by
    have hcoef : 0 ≤ 2 * A * 4 ^ harperTwoThird := by positivity
    calc
      2 * A * 4 ^ harperTwoThird *
          (∑ n ∈ Finset.range M, harperGlobalMomentSeriesTerm n) ≤
          2 * A * 4 ^ harperTwoThird * S :=
        mul_le_mul_of_nonneg_left hsum hcoef
      _ = (2 * C * 4 ^ harperTwoThird * S) *
          scale ^ (-(1 : ℝ) / 3) := by
        dsimp only [A]
        ring
  have htail := economicalParsevalTail_twoThird_le_scale hy4 havail
  have hcombined :
      (∫ omega,
          harperInitialNormalizedEnergy y omega ^ harperTwoThird ∂μ) ≤
        (2 * C * 4 ^ harperTwoThird * S + Ctail) *
          scale ^ (-(1 : ℝ) / 3) := by
    calc
      (∫ omega,
          harperInitialNormalizedEnergy y omega ^ harperTwoThird ∂μ) ≤
          2 * A * 4 ^ harperTwoThird *
              (∑ n ∈ Finset.range M,
                harperGlobalMomentSeriesTerm n) +
            (2 * harperExplicitMertensConstant / (M : ℝ)) ^
              harperTwoThird := hparseval
      _ ≤ (2 * C * 4 ^ harperTwoThird * S) *
              scale ^ (-(1 : ℝ) / 3) +
            Ctail * scale ^ (-(1 : ℝ) / 3) := by
        exact add_le_add hmain (by simpa only [Ctail, scale, M] using htail)
      _ = (2 * C * 4 ^ harperTwoThird * S + Ctail) *
          scale ^ (-(1 : ℝ) / 3) := by ring
  have hcoefFinal :
      2 * C * 4 ^ harperTwoThird * S + Ctail ≤ Cfinal := by
    dsimp only [Cfinal]
    linarith
  have hpow0 : 0 ≤ scale ^ (-(1 : ℝ) / 3) :=
    Real.rpow_nonneg hscale.le _
  calc
    (∫ omega,
        harperInitialNormalizedEnergy y omega ^ ((2 : ℝ) / 3) ∂μ) ≤
        (2 * C * 4 ^ harperTwoThird * S + Ctail) *
          scale ^ (-(1 : ℝ) / 3) := by
      simpa only [harperTwoThird] using hcombined
    _ ≤ Cfinal * scale ^ (-(1 : ℝ) / 3) :=
      mul_le_mul_of_nonneg_right hcoefFinal hpow0
    _ = Cfinal / scale ^ ((1 : ℝ) / 3) := by
      rw [show (-(1 : ℝ) / 3) = -((1 : ℝ) / 3) by ring,
        Real.rpow_neg hscale.le]
      ring
    _ = Cfinal / (1 + logLogNat y) ^ ((1 : ℝ) / 3) := rfl

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperCentralEconomicalAssembly.lean.
section

open Finset MeasureTheory Set
open scoped BigOperators ENNReal

namespace Erdos
namespace Problem520











theorem volume_real_harperOuterCentralBand (positive : Bool) :
    volume.real (harperOuterCentralBand positive) = 1 / 2 := by
  cases positive <;>
    simp only [harperOuterCentralBand, Bool.false_eq_true, if_false, if_true,
      Measure.real, Real.volume_Ioc, Real.volume_Ico] <;>
    rw [ENNReal.toReal_ofReal] <;> norm_num

theorem volume_real_harperSignedDyadicBand_eq_half_pow
    (positive : Bool) (d : ℕ) :
    volume.real (harperSignedDyadicBand positive d) =
      (1 / 2 : ℝ) ^ (d + 2) := by
  rw [volume_real_harperSignedDyadicBand]
  unfold harperDyadicRadius
  rw [one_div_pow]

noncomputable def harperCentralEconomicalAffineSlope (J : ℕ) : ℝ :=
  harperCentralEntropyLinearConstant J + Real.log 2 / 2 + Real.log 4

noncomputable def harperCentralEconomicalAffineIntercept
    (E D : ℝ) : ℝ :=
  E / 2 + D + 5

theorem harperCentralEconomicalAffineSlope_nonneg (J : ℕ) :
    0 ≤ harperCentralEconomicalAffineSlope J := by
  have hcentral := harperCentralEntropyLinearConstant_nonneg J
  have hlog2 : 0 ≤ Real.log 2 / 2 := by positivity
  have hlog4 : 0 ≤ Real.log 4 := by positivity
  unfold harperCentralEconomicalAffineSlope
  linarith

theorem harperCentralEconomicalAffineIntercept_nonneg
    {E D : ℝ} (hE : 0 ≤ E) (hD : 0 ≤ D) :
    0 ≤ harperCentralEconomicalAffineIntercept E D := by
  unfold harperCentralEconomicalAffineIntercept
  positivity



theorem harperCentralEconomical_offset_add_height_le_affine
    (J d : ℕ) (E D : ℝ) :
    harperExplicitPrefixPositiveLogOffset
          (harperEconomicalCentralStart J d) 1 0 E D + 3 +
        (((d + 1 : ℕ) : ℝ) * Real.log 4) ≤
      harperCentralEconomicalAffineSlope J * ((d : ℝ) + 1) +
        harperCentralEconomicalAffineIntercept E D := by
  have hbase :=
    harperExplicitPrefixEntropyBase_economicalCentralStart_le_depth J d
  have htaylor :=
    harperScheduledLogTaylorAllowance_le_four_thirds
      (harperEconomicalCentralStart J d)
  unfold harperExplicitPrefixPositiveLogOffset
    harperCentralEconomicalAffineSlope
    harperCentralEconomicalAffineIntercept
  push_cast at hbase ⊢
  nlinarith



theorem exp_neg_centralHeight_le_half_pow (d : ℕ) :
    Real.exp (-(((d + 1 : ℕ) : ℝ) * Real.log 4)) ≤
      (1 / 2 : ℝ) ^ d := by
  have hexp :
      Real.exp (-(((d + 1 : ℕ) : ℝ) * Real.log 4)) =
        (1 / 4 : ℝ) ^ (d + 1) := by
    calc
      Real.exp (-(((d + 1 : ℕ) : ℝ) * Real.log 4)) =
          Real.exp (((d + 1 : ℕ) : ℝ) * (-Real.log 4)) := by ring
      _ = Real.exp (-Real.log 4) ^ (d + 1) := by
        rw [Real.exp_nat_mul]
      _ = (1 / 4 : ℝ) ^ (d + 1) := by
        rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
        simp only [one_div]
  rw [hexp, pow_succ]
  have hpow : (1 / 4 : ℝ) ^ d ≤ (1 / 2 : ℝ) ^ d := by
    gcongr <;> norm_num
  nlinarith [show 0 ≤ (1 / 4 : ℝ) ^ d by positivity]

private theorem centralSmallBracket_le_of_base_le
    {Q T z bad geometric : ℝ}
    (hQ0 : 0 ≤ Q) (hT0 : 0 ≤ T) (hz0 : 0 ≤ z)
    (hQ : Q ≤ z) (hT : T ≤ z) (hbad : bad ≤ geometric) :
    2 * ((Q ^ harperTwoThird + Q) + 2 * bad) +
        2 * (T ^ harperTwoThird + T) ≤
      4 * (z ^ harperTwoThird + z) + 4 * geometric := by
  have hq : 0 ≤ harperTwoThird := by norm_num [harperTwoThird]
  have hQpow : Q ^ harperTwoThird ≤ z ^ harperTwoThird :=
    Real.rpow_le_rpow hQ0 hQ hq
  have hTpow : T ^ harperTwoThird ≤ z ^ harperTwoThird :=
    Real.rpow_le_rpow hT0 hT hq
  nlinarith

noncomputable def harperCentralEconomicalBudgetSlope (J : ℕ) : ℝ :=
  harperExplicitMertensConstant * harperTiltedPositiveLogSlope *
    harperCentralEconomicalAffineSlope J

noncomputable def harperCentralEconomicalBudgetIntercept
    (E D : ℝ) : ℝ :=
  harperExplicitMertensConstant * harperTiltedPositiveLogSlope *
      harperCentralEconomicalAffineIntercept E D +
    harperExplicitMertensConstant

theorem harperCentralEconomicalBudgetSlope_nonneg (J : ℕ) :
    0 ≤ harperCentralEconomicalBudgetSlope J := by
  unfold harperCentralEconomicalBudgetSlope
  exact mul_nonneg
    (mul_nonneg harperExplicitMertensConstant_pos.le
      harperTiltedPositiveLogSlope_nonneg)
    (harperCentralEconomicalAffineSlope_nonneg J)

theorem harperCentralEconomicalBudgetIntercept_nonneg
    {E D : ℝ} (hE : 0 ≤ E) (hD : 0 ≤ D) :
    0 ≤ harperCentralEconomicalBudgetIntercept E D := by
  unfold harperCentralEconomicalBudgetIntercept
  exact add_nonneg
    (mul_nonneg
      (mul_nonneg harperExplicitMertensConstant_pos.le
        harperTiltedPositiveLogSlope_nonneg)
      (harperCentralEconomicalAffineIntercept_nonneg hE hD))
    harperExplicitMertensConstant_pos.le




theorem harperCentralEconomical_iteratedBracket_le
    (J d : ℕ) {E D : ℝ} (hE : 0 ≤ E) (hD : 0 ≤ D) :
    let V := volume.real (harperSignedDyadicBand true d)
    let X := harperExplicitPrefixPositiveLogOffset
      (harperEconomicalCentralStart J d) 1 0 E D + 3
    let C := (((d + 1 : ℕ) : ℝ) * Real.log 4)
    2 *
          (harperPositiveLogDyadicSmallGoodConstant V
              harperTiltedPositiveLogSlope X C +
            2 * Real.exp (-C)) +
        2 *
          ((harperExplicitMertensConstant * V) ^ harperTwoThird +
            harperExplicitMertensConstant * V) ≤
      4 * harperCentralDyadicBudgetTerm
          (harperCentralEconomicalBudgetSlope J)
          (harperCentralEconomicalBudgetIntercept E D) d +
        4 * (1 / 2 : ℝ) ^ d := by
  dsimp only
  let V : ℝ := (1 / 2 : ℝ) ^ (d + 2)
  let X : ℝ := harperExplicitPrefixPositiveLogOffset
    (harperEconomicalCentralStart J d) 1 0 E D + 3
  let C : ℝ := (((d + 1 : ℕ) : ℝ) * Real.log 4)
  let Q : ℝ := harperExplicitMertensConstant * V *
    harperTiltedPositiveLogSlope * (X + C)
  let T : ℝ := harperExplicitMertensConstant * V
  let z : ℝ := V *
    (harperCentralEconomicalBudgetSlope J * ((d : ℝ) + 1) +
      harperCentralEconomicalBudgetIntercept E D)
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hX : 0 ≤ X := by
    dsimp only [X]
    have h := harperExplicitPrefixPositiveLogOffset_nonneg
      (harperEconomicalCentralStart J d) 1
      (B := 0) (E := E) (D := D) (by norm_num) hE hD
    linarith
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hQ0 : 0 ≤ Q := by
    dsimp only [Q]
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg harperExplicitMertensConstant_pos.le hV)
        harperTiltedPositiveLogSlope_nonneg)
      (add_nonneg hX hC)
  have hT0 : 0 ≤ T := by
    dsimp only [T]
    exact mul_nonneg harperExplicitMertensConstant_pos.le hV
  have hz0 : 0 ≤ z := by
    dsimp only [z]
    exact mul_nonneg hV (add_nonneg
      (mul_nonneg (harperCentralEconomicalBudgetSlope_nonneg J)
        (by positivity))
      (harperCentralEconomicalBudgetIntercept_nonneg hE hD))
  have haff : X + C ≤
      harperCentralEconomicalAffineSlope J * ((d : ℝ) + 1) +
        harperCentralEconomicalAffineIntercept E D := by
    simpa only [X, C, Nat.cast_add, Nat.cast_one] using
      harperCentralEconomical_offset_add_height_le_affine J d E D
  have hcoefficient : 0 ≤ harperExplicitMertensConstant * V *
      harperTiltedPositiveLogSlope := by
    exact mul_nonneg
      (mul_nonneg harperExplicitMertensConstant_pos.le hV)
      harperTiltedPositiveLogSlope_nonneg
  have hQmain : Q ≤
      harperExplicitMertensConstant * V * harperTiltedPositiveLogSlope *
        (harperCentralEconomicalAffineSlope J * ((d : ℝ) + 1) +
          harperCentralEconomicalAffineIntercept E D) := by
    exact mul_le_mul_of_nonneg_left haff hcoefficient
  have hzSplit : z =
      harperExplicitMertensConstant * V * harperTiltedPositiveLogSlope *
          (harperCentralEconomicalAffineSlope J * ((d : ℝ) + 1) +
            harperCentralEconomicalAffineIntercept E D) + T := by
    dsimp only [z, T, harperCentralEconomicalBudgetSlope,
      harperCentralEconomicalBudgetIntercept]
    ring
  have hQ : Q ≤ z := by
    rw [hzSplit]
    exact hQmain.trans (le_add_of_nonneg_right hT0)
  have hT : T ≤ z := by
    rw [hzSplit]
    exact le_add_of_nonneg_left (mul_nonneg hcoefficient
      (add_nonneg
        (mul_nonneg (harperCentralEconomicalAffineSlope_nonneg J)
          (by positivity))
        (harperCentralEconomicalAffineIntercept_nonneg hE hD)))
  have hbad : Real.exp (-C) ≤ (1 / 2 : ℝ) ^ d := by
    simpa only [C] using exp_neg_centralHeight_le_half_pow d
  have hmain := centralSmallBracket_le_of_base_le
    hQ0 hT0 hz0 hQ hT hbad
  rw [volume_real_harperSignedDyadicBand_eq_half_pow true d]
  unfold harperPositiveLogDyadicSmallGoodConstant
  change 2 * ((Q ^ harperTwoThird + Q) + 2 * Real.exp (-C)) +
      2 * (T ^ harperTwoThird + T) ≤
    4 * harperCentralDyadicBudgetTerm
        (harperCentralEconomicalBudgetSlope J)
        (harperCentralEconomicalBudgetIntercept E D) d +
      4 * (1 / 2 : ℝ) ^ d
  have hzEq : z =
      (1 / 2 : ℝ) ^ (d + 2) *
        (harperCentralEconomicalBudgetSlope J * ((d : ℝ) + 1) +
          harperCentralEconomicalBudgetIntercept E D) := rfl
  rw [show harperCentralDyadicBudgetTerm
      (harperCentralEconomicalBudgetSlope J)
      (harperCentralEconomicalBudgetIntercept E D) d =
        z ^ harperTwoThird + z by
    unfold harperCentralDyadicBudgetTerm
    rw [hzEq]]
  exact hmain



theorem exists_harperEconomicalCentralUnitMomentBound :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ J : ℕ,
      HarperEconomicalCentralUnitMomentBound C J := by
  obtain ⟨E, hE, D, hD, J0, hiter⟩ :=
    exists_integral_harperCentralBand_twoThird_le_iterated
  let J : ℕ := J0 + 1
  let a : ℝ := harperCentralEconomicalBudgetSlope J
  let b : ℝ := harperCentralEconomicalBudgetIntercept E D
  have ha : 0 ≤ a := by
    dsimp only [a]
    exact harperCentralEconomicalBudgetSlope_nonneg J
  have hb : 0 ≤ b := by
    dsimp only [b]
    exact harperCentralEconomicalBudgetIntercept_nonneg hE hD
  obtain ⟨Kbudget, hKbudget, hbudgetSum⟩ :=
    exists_pos_bound_finset_sum_harperCentralDyadicBudgetTerm ha hb
  let W : ℝ := (3 : ℝ) ^ (2 / 3 : ℝ) * 4 ^ ((1 : ℝ) / 3)
  let Vouter : ℝ := 1 / 2
  let Xouter : ℝ := harperExplicitPrefixPositiveLogOffset
    (harperEconomicalCentralStart J0 0) 1 0 E D + 3
  let Couter : ℝ := Real.log 4
  let Bouter : ℝ :=
    2 *
        (harperPositiveLogDyadicSmallGoodConstant Vouter
            harperTiltedPositiveLogSlope Xouter Couter +
          2 * Real.exp (-Couter)) +
      2 *
        ((harperExplicitMertensConstant * Vouter) ^ harperTwoThird +
          harperExplicitMertensConstant * Vouter)
  let Ctail : ℝ := harperExplicitMertensConstant ^ harperTwoThird *
    16 ^ ((1 : ℝ) / 3)
  let Ccore : ℝ := Ctail + 2 * W * (4 * Kbudget + 8)
  let Cfinal : ℝ := 2 * W * Bouter + Ccore
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hVouter : 0 ≤ Vouter := by dsimp only [Vouter]; norm_num
  have hXouter : 0 ≤ Xouter := by
    dsimp only [Xouter]
    have h := harperExplicitPrefixPositiveLogOffset_nonneg
      (harperEconomicalCentralStart J0 0) 1
      (B := 0) (E := E) (D := D) (by norm_num) hE hD
    linarith
  have hCouter : 0 ≤ Couter := by dsimp only [Couter]; positivity
  have hBouter : 0 ≤ Bouter := by
    have hQ : 0 ≤ harperExplicitMertensConstant * Vouter *
        harperTiltedPositiveLogSlope * (Xouter + Couter) := by
      exact mul_nonneg
        (mul_nonneg
          (mul_nonneg harperExplicitMertensConstant_pos.le hVouter)
          harperTiltedPositiveLogSlope_nonneg)
        (add_nonneg hXouter hCouter)
    unfold Bouter harperPositiveLogDyadicSmallGoodConstant
    exact add_nonneg
      (mul_nonneg (by norm_num)
        (add_nonneg
          (add_nonneg (Real.rpow_nonneg hQ _ ) hQ)
          (mul_nonneg (by norm_num) (Real.exp_nonneg _))))
      (mul_nonneg (by norm_num)
        (add_nonneg
          (Real.rpow_nonneg
            (mul_nonneg harperExplicitMertensConstant_pos.le hVouter) _)
          (mul_nonneg harperExplicitMertensConstant_pos.le hVouter)))
  have hCtail : 0 ≤ Ctail := by
    dsimp only [Ctail]
    exact mul_nonneg
      (Real.rpow_nonneg harperExplicitMertensConstant_pos.le _)
      (Real.rpow_nonneg (by norm_num) _)
  have hCcore : 0 ≤ Ccore := by
    dsimp only [Ccore]
    exact add_nonneg hCtail
      (mul_nonneg (mul_nonneg (by norm_num) hW)
        (by nlinarith [hKbudget]))
  have hCfinal : 0 ≤ Cfinal := by
    dsimp only [Cfinal]
    exact add_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hW) hBouter)
      hCcore
  refine ⟨Cfinal, hCfinal, J, ?_⟩
  intro y hlarge hy
  let scale : ℝ := 1 + logLogNat y
  let N : ℕ := harperEconomicalCentralDepth y
  let m : ℕ := Nat.clog 2 N
  let scaleWeight : ℝ := scale ^ (-(1 : ℝ) / 3)
  have hscale : 0 < scale := by
    simpa only [scale] using one_add_logLogNat_pos_of_four_le hy
  have hscaleWeight : 0 ≤ scaleWeight := by
    dsimp only [scaleWeight]
    exact Real.rpow_nonneg hscale.le _
  have hlargeJ0 :
      8 * (J0 + 2) ≤ harperAvailableLogScale y := by
    dsimp only [J] at hlarge
    omega
  have hN : 1 ≤ N := by
    dsimp only [N, harperEconomicalCentralDepth]
    dsimp only [J] at hlarge
    omega
  have hmN : m ≤ N := by
    dsimp only [m]
    exact harper_clog_two_le_self N
  have hy0 : y ≠ 0 := by omega
  have hscaleN : scale ≤ 16 * (N : ℝ) := by
    have havail : 16 ≤ harperAvailableLogScale y := by
      dsimp only [J] at hlarge
      omega
    have h := one_add_logLogNat_le_sixteen_mul_economicalVerticalTruncation
      havail
    simpa only [scale, N, harperEconomicalCentralDepth,
      harperEconomicalVerticalTruncation] using h
  have hcoreRaw := integral_harperEulerSetEnergy_clogCore_twoThird_le
    (y := y) (n := N) (by omega) hN
  have hcoreScale := rpow_div_nat_twoThird_le_of_scale_le_mul
    (A := harperExplicitMertensConstant) (scale := scale)
    (factor := 16) (n := N)
    harperExplicitMertensConstant_pos.le hscale (by norm_num) hN hscaleN
  have hcore :
      (∫ omega,
        harperEulerSetEnergy y (harperDyadicCore m) omega ^
          harperTwoThird ∂μ) ≤ Ctail * scaleWeight := by
    have h := hcoreRaw.trans hcoreScale
    simpa only [m, Ctail, scaleWeight] using h
  have hband : ∀ positive d, d < m →
      (∫ omega,
        harperEulerSetEnergy y (harperSignedDyadicBand positive d) omega ^
          harperTwoThird ∂μ) ≤
        (W * scaleWeight) *
          (4 * harperCentralDyadicBudgetTerm a b d +
            4 * (1 / 2 : ℝ) ^ d) := by
    intro positive d hd
    have hdN : d < N := lt_of_lt_of_le hd hmN
    let start : ℕ := harperEconomicalCentralStart J d
    let path : ℕ := harperEconomicalCentralPathLength y J d
    let Cd : ℝ := (((d + 1 : ℕ) : ℝ) * Real.log 4)
    have hpath : 0 < path := by
      dsimp only [path]
      exact harperEconomicalCentralPathLength_pos hlarge hdN
    have hendpoint : harperBlockEndpoint (start + path) ≤ y := by
      dsimp only [start, path]
      exact harperBlockEndpoint_economicalCentralStart_add_path_le
        hy0 hlarge hdN
    have hstart : J0 + (d + 1) ≤ start := by
      dsimp only [start, J, harperEconomicalCentralStart,
        harperEconomicalStart]
      omega
    have hCd : Real.log 4 ≤ Cd := by
      dsimp only [Cd]
      have hlog : 0 ≤ Real.log 4 := by positivity
      push_cast
      nlinarith
    have hstop : harperDyadicMomentGap path *
        Real.sqrt (path : ℝ) ≤ 2 :=
      harperDyadicMomentGap_mul_sqrt_nat_le_two_at_length (by omega)
    have hraw := hiter (d + 1) start path y hstart hpath
      hendpoint (by omega)
      (harperSignedDyadicBand positive d)
      (measurableSet_harperSignedDyadicBand positive d)
      (harperSignedDyadicBand_finite positive d)
      (fun t ht ↦ (abs_bounds_of_mem_harperSignedDyadicBand
        positive d ht).1)
      (fun t ht ↦ (abs_bounds_of_mem_harperSignedDyadicBand
        positive d ht).2)
      Cd hCd path hstop
    have hbracket := harperCentralEconomical_iteratedBracket_le
      J d hE hD
    have hraw' :
        (∫ omega,
          harperEulerSetEnergy y (harperSignedDyadicBand positive d) omega ^
            harperTwoThird ∂μ) ≤
          harperDyadicMomentWeight (Real.sqrt (path : ℝ)) 0 *
            (2 *
                (harperPositiveLogDyadicSmallGoodConstant
                    (volume.real (harperSignedDyadicBand positive d))
                    harperTiltedPositiveLogSlope
                    (harperExplicitPrefixPositiveLogOffset
                      start 1 0 E D + 3) Cd +
                  2 * Real.exp (-Cd)) +
              2 *
                ((harperExplicitMertensConstant *
                    volume.real (harperSignedDyadicBand positive d)) ^
                    harperTwoThird +
                  harperExplicitMertensConstant *
                    volume.real (harperSignedDyadicBand positive d))) := by
      simpa only [start, path, Cd] using hraw
    have hbracket' :
        2 *
              (harperPositiveLogDyadicSmallGoodConstant
                  (volume.real (harperSignedDyadicBand positive d))
                  harperTiltedPositiveLogSlope
                  (harperExplicitPrefixPositiveLogOffset
                    start 1 0 E D + 3) Cd +
                2 * Real.exp (-Cd)) +
            2 *
              ((harperExplicitMertensConstant *
                  volume.real (harperSignedDyadicBand positive d)) ^
                  harperTwoThird +
                harperExplicitMertensConstant *
                  volume.real (harperSignedDyadicBand positive d)) ≤
          4 * harperCentralDyadicBudgetTerm a b d +
            4 * (1 / 2 : ℝ) ^ d := by
      rw [volume_real_harperSignedDyadicBand_eq_half_pow positive d]
      simpa only [start, Cd, J, a, b,
        volume_real_harperSignedDyadicBand_eq_half_pow] using hbracket
    have hweight := harperDyadicMomentWeight_sqrt_nat_initial_le_of_scale
      hscale (show 1 ≤ path by omega)
      (one_add_logLogNat_le_four_mul_economicalCentralPathLength
        hlarge hdN)
    have hwalkPos : 0 < Real.sqrt (path : ℝ) := by
      exact Real.sqrt_pos.2 (by exact_mod_cast hpath)
    have hweight0 : 0 ≤
        harperDyadicMomentWeight (Real.sqrt (path : ℝ)) 0 :=
      (harperDyadicMomentWeight_pos hwalkPos 0).le
    have hbudget0 : 0 ≤ harperCentralDyadicBudgetTerm a b d := by
      unfold harperCentralDyadicBudgetTerm
      have hz : 0 ≤ (1 / 2 : ℝ) ^ (d + 2) *
          (a * ((d : ℝ) + 1) + b) := by positivity
      exact add_nonneg (Real.rpow_nonneg hz _) hz
    have henv0 : 0 ≤
        4 * harperCentralDyadicBudgetTerm a b d +
          4 * (1 / 2 : ℝ) ^ d := by positivity
    calc
      (∫ omega,
          harperEulerSetEnergy y (harperSignedDyadicBand positive d) omega ^
            harperTwoThird ∂μ) ≤
          harperDyadicMomentWeight (Real.sqrt (path : ℝ)) 0 *
            (2 *
                (harperPositiveLogDyadicSmallGoodConstant
                    (volume.real (harperSignedDyadicBand positive d))
                    harperTiltedPositiveLogSlope
                    (harperExplicitPrefixPositiveLogOffset
                      start 1 0 E D + 3) Cd +
                  2 * Real.exp (-Cd)) +
              2 *
                ((harperExplicitMertensConstant *
                    volume.real (harperSignedDyadicBand positive d)) ^
                    harperTwoThird +
                  harperExplicitMertensConstant *
                    volume.real (harperSignedDyadicBand positive d))) := hraw'
      _ ≤ harperDyadicMomentWeight (Real.sqrt (path : ℝ)) 0 *
          (4 * harperCentralDyadicBudgetTerm a b d +
            4 * (1 / 2 : ℝ) ^ d) :=
        mul_le_mul_of_nonneg_left hbracket' hweight0
      _ ≤ (W * scaleWeight) *
          (4 * harperCentralDyadicBudgetTerm a b d +
            4 * (1 / 2 : ℝ) ^ d) := by
        exact mul_le_mul_of_nonneg_right
          (by simpa only [W, scaleWeight] using hweight) henv0
  have hsumEnvelope :
      (∑ d ∈ Finset.range m,
        (4 * harperCentralDyadicBudgetTerm a b d +
          4 * (1 / 2 : ℝ) ^ d)) ≤ 4 * Kbudget + 8 := by
    calc
      (∑ d ∈ Finset.range m,
          (4 * harperCentralDyadicBudgetTerm a b d +
            4 * (1 / 2 : ℝ) ^ d)) =
          4 * (∑ d ∈ Finset.range m,
            harperCentralDyadicBudgetTerm a b d) +
            4 * (∑ d ∈ Finset.range m, (1 / 2 : ℝ) ^ d) := by
        simp only [Finset.sum_add_distrib]
        rw [Finset.mul_sum, Finset.mul_sum]
      _ ≤ 4 * Kbudget + 4 * 2 := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left (hbudgetSum m) (by norm_num))
          (mul_le_mul_of_nonneg_left (sum_range_inv_two_pow_le_two m)
            (by norm_num))
      _ = 4 * Kbudget + 8 := by ring
  have hcoreZero := integral_harperEulerSetEnergy_core_zero_twoThird_le
    (y := y) (m := m) (by omega) hcore hband
  have hpairSum :
      (∑ d ∈ Finset.range m,
        (((W * scaleWeight) *
            (4 * harperCentralDyadicBudgetTerm a b d +
              4 * (1 / 2 : ℝ) ^ d)) +
          ((W * scaleWeight) *
            (4 * harperCentralDyadicBudgetTerm a b d +
              4 * (1 / 2 : ℝ) ^ d)))) ≤
        2 * W * (4 * Kbudget + 8) * scaleWeight := by
    calc
      (∑ d ∈ Finset.range m,
          (((W * scaleWeight) *
              (4 * harperCentralDyadicBudgetTerm a b d +
                4 * (1 / 2 : ℝ) ^ d)) +
            ((W * scaleWeight) *
              (4 * harperCentralDyadicBudgetTerm a b d +
                4 * (1 / 2 : ℝ) ^ d)))) =
          (2 * W * scaleWeight) *
            (∑ d ∈ Finset.range m,
              (4 * harperCentralDyadicBudgetTerm a b d +
                4 * (1 / 2 : ℝ) ^ d)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d hd
        ring
      _ ≤ (2 * W * scaleWeight) * (4 * Kbudget + 8) := by
        exact mul_le_mul_of_nonneg_left hsumEnvelope (by positivity)
      _ = 2 * W * (4 * Kbudget + 8) * scaleWeight := by ring
  have hcoreZero' :
      (∫ omega,
        harperEulerSetEnergy y (harperDyadicCore 0) omega ^
          harperTwoThird ∂μ) ≤ Ccore * scaleWeight := by
    calc
      (∫ omega,
          harperEulerSetEnergy y (harperDyadicCore 0) omega ^
            harperTwoThird ∂μ) ≤
          Ctail * scaleWeight +
            ∑ d ∈ Finset.range m,
              (((W * scaleWeight) *
                  (4 * harperCentralDyadicBudgetTerm a b d +
                    4 * (1 / 2 : ℝ) ^ d)) +
                ((W * scaleWeight) *
                  (4 * harperCentralDyadicBudgetTerm a b d +
                    4 * (1 / 2 : ℝ) ^ d))) := hcoreZero
      _ ≤ Ctail * scaleWeight +
          2 * W * (4 * Kbudget + 8) * scaleWeight :=
        (add_le_add) le_rfl hpairSum
      _ = Ccore * scaleWeight := by
        dsimp only [Ccore]
        ring
  have houter : ∀ positive,
      (∫ omega,
        harperEulerSetEnergy y (harperOuterCentralBand positive) omega ^
          harperTwoThird ∂μ) ≤ (W * Bouter) * scaleWeight := by
    intro positive
    let start : ℕ := harperEconomicalCentralStart J0 0
    let path : ℕ := harperEconomicalCentralPathLength y J0 0
    have hdepth : 0 < harperEconomicalCentralDepth y := by
      exact Nat.lt_of_succ_le hN
    have hpath : 0 < path := by
      dsimp only [path]
      exact harperEconomicalCentralPathLength_pos hlargeJ0 hdepth
    have hendpoint : harperBlockEndpoint (start + path) ≤ y := by
      dsimp only [start, path]
      exact harperBlockEndpoint_economicalCentralStart_add_path_le
        hy0 hlargeJ0 hdepth
    have hstart : J0 + 0 ≤ start := by
      dsimp only [start, harperEconomicalCentralStart,
        harperEconomicalStart]
      omega
    have hstop : harperDyadicMomentGap path *
        Real.sqrt (path : ℝ) ≤ 2 :=
      harperDyadicMomentGap_mul_sqrt_nat_le_two_at_length (by omega)
    have hraw := hiter 0 start path y hstart hpath hendpoint (by omega)
      (harperOuterCentralBand positive)
      (measurableSet_harperOuterCentralBand positive)
      (harperOuterCentralBand_finite positive)
      (fun t ht ↦ by
        simpa only [zero_add, pow_one] using
          (abs_bounds_of_mem_harperOuterCentralBand positive ht).1)
      (fun t ht ↦ by
        simpa only [pow_zero] using
          (abs_bounds_of_mem_harperOuterCentralBand positive ht).2)
      (Real.log 4) (le_rfl) path hstop
    have hraw' :
        (∫ omega,
          harperEulerSetEnergy y (harperOuterCentralBand positive) omega ^
            harperTwoThird ∂μ) ≤
          harperDyadicMomentWeight (Real.sqrt (path : ℝ)) 0 * Bouter := by
      rw [volume_real_harperOuterCentralBand positive] at hraw
      simpa only [start, path, Vouter, Xouter, Couter, Bouter] using hraw
    have hweight := harperDyadicMomentWeight_sqrt_nat_initial_le_of_scale
      hscale (show 1 ≤ path by omega)
      (one_add_logLogNat_le_four_mul_economicalCentralPathLength
        hlargeJ0 hdepth)
    calc
      (∫ omega,
          harperEulerSetEnergy y (harperOuterCentralBand positive) omega ^
            harperTwoThird ∂μ) ≤
          harperDyadicMomentWeight (Real.sqrt (path : ℝ)) 0 * Bouter := hraw'
      _ ≤ (W * scaleWeight) * Bouter :=
        mul_le_mul_of_nonneg_right
          (by simpa only [W, scaleWeight] using hweight) hBouter
      _ = (W * Bouter) * scaleWeight := by ring
  have hcentral := integral_harperEulerSetEnergy_centralUnit_twoThird_le
    (y := y) (by omega)
    (outerBudget := fun _ ↦ (W * Bouter) * scaleWeight)
    (coreBudget := Ccore * scaleWeight) houter hcoreZero'
  calc
    (∫ omega,
      harperEulerSetEnergy y harperCentralUnitSet omega ^
        harperTwoThird ∂μ) ≤
        (W * Bouter) * scaleWeight + Ccore * scaleWeight +
          (W * Bouter) * scaleWeight := hcentral
    _ = Cfinal * (1 + logLogNat y) ^ (-(1 : ℝ) / 3) := by
      dsimp only [Cfinal, scaleWeight, scale]
      ring

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperUnconditionalInitialMoment.lean.
section

namespace Erdos
namespace Problem520












theorem harperRademacherInitialMomentStatement_unconditional :
    HarperRademacherInitialMomentStatement := by
  obtain ⟨Ccentral, hCcentral, Jcentral, hcentral⟩ :=
    exists_harperEconomicalCentralUnitMomentBound
  obtain ⟨Cnoncentral, hCnoncentral, Jnoncentral, hnoncentral⟩ :=
    exists_harperEconomicalNoncentralLocalMomentBound
  have hlocal : HarperEconomicalLocalMomentBound
      (Ccentral + Cnoncentral) (max Jcentral Jnoncentral) :=
    harperEconomicalLocalMomentBound_of_central_noncentral
      hCcentral hCnoncentral hcentral hnoncentral
  exact harperRademacherInitialMomentStatement_of_economicalLocalMoments
    (add_nonneg hCcentral hCnoncentral) hlocal

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperPositiveProbabilityEnergy.lean.
section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Erdos
namespace Problem1144











noncomputable def harperInitialCriticalScale (y : ℕ) : ℝ :=
  (1 + Problem520.logLogNat y) ^ (-(1 : ℝ) / 2)

theorem harperInitialCriticalScale_pos {y : ℕ} (hy : 4 ≤ y) :
    0 < harperInitialCriticalScale y := by
  exact Real.rpow_pos_of_pos
    (Problem520.one_add_logLogNat_pos_of_four_le hy) _

theorem harperInitialCriticalScale_rpow_twoThird
    {y : ℕ} (hy : 4 ≤ y) :
    harperInitialCriticalScale y ^ ((2 : ℝ) / 3) =
      1 / (1 + Problem520.logLogNat y) ^ ((1 : ℝ) / 3) := by
  have hL : 0 < 1 + Problem520.logLogNat y :=
    Problem520.one_add_logLogNat_pos_of_four_le hy
  unfold harperInitialCriticalScale
  rw [← Real.rpow_mul hL.le]
  have hexp : (-(1 : ℝ) / 2) * ((2 : ℝ) / 3) =
      -((1 : ℝ) / 3) := by ring
  rw [hexp, Real.rpow_neg hL.le]
  simp only [one_div]




def HarperRademacherInitialHalfMomentLowerBound (c : ℝ) (Y : ℕ) : Prop :=
  ∀ y : ℕ, Y ≤ y → 4 ≤ y →
    c * harperInitialCriticalScale y ^ ((1 : ℝ) / 2) ≤
      ∫ omega,
        Problem520.harperInitialNormalizedEnergy y omega ^ ((1 : ℝ) / 2)
          ∂Problem520.μ


def HarperRademacherInitialHalfMomentLowerStatement : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ Y : ℕ,
    HarperRademacherInitialHalfMomentLowerBound c Y

theorem harperInitialNormalizedEnergy_nonneg
    {y : ℕ} (hy : 1 < y) (omega : Problem520.Omega) :
    0 ≤ Problem520.harperInitialNormalizedEnergy y omega := by
  rw [← Problem520.caichNormalizedEnergy_initial_eq_harper 1 1 y hy omega]
  exact Problem520.caichNormalizedEnergy_nonneg hy omega

theorem stronglyMeasurable_harperInitialNormalizedEnergy (y : ℕ) :
    StronglyMeasurable
      (Problem520.harperInitialNormalizedEnergy y) := by
  unfold Problem520.harperInitialNormalizedEnergy
  have hH : StronglyMeasurable
      (fun omega : Problem520.Omega ↦ Problem520.smoothEnergy omega y) :=
    (Problem520.stronglyMeasurable_smoothEnergy y).mono
      (Filtration.piFinset.le _)
  exact (hH.const_mul (2 * Real.pi)).div stronglyMeasurable_const

theorem measurableSet_halfMomentLargeEvent_harperInitial
    (y : ℕ) (a : ℝ) :
    MeasurableSet (halfMomentLargeEvent
      (Problem520.harperInitialNormalizedEnergy y) a) := by
  unfold halfMomentLargeEvent
  exact measurableSet_le measurable_const
    ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).measurable.comp
      (stronglyMeasurable_harperInitialNormalizedEnergy y).measurable)

theorem integrable_harperInitialNormalizedEnergy_half
    {y : ℕ} (hy : 1 < y) :
    Integrable (fun omega ↦
      Problem520.harperInitialNormalizedEnergy y omega ^ ((1 : ℝ) / 2))
        Problem520.μ := by
  exact Problem520.integrable_rpow_of_integrable_nonneg
    (Problem520.integrable_harperInitialNormalizedEnergy y)
    (harperInitialNormalizedEnergy_nonneg hy) (by norm_num) (by norm_num)



theorem harperInitialCriticalEnergy_probability_lower
    {c C : ℝ} {Yhalf Ytwo y : ℕ}
    (hc : 0 < c) (hC : 0 < C)
    (hhalf : HarperRademacherInitialHalfMomentLowerBound c Yhalf)
    (htwo : Problem520.HarperRademacherInitialMomentBound C Ytwo)
    (hyHalf : Yhalf ≤ y) (hyTwo : Ytwo ≤ y) (hy : 4 ≤ y) :
    (c / (2 * C ^ ((3 : ℝ) / 4))) ^ (4 : ℝ) ≤
      Problem520.μ.real
        (halfMomentLargeEvent
          (Problem520.harperInitialNormalizedEnergy y)
          (c * harperInitialCriticalScale y ^ ((1 : ℝ) / 2))) := by
  let Z : Problem520.Omega → ℝ :=
    Problem520.harperInitialNormalizedEnergy y
  let K : ℝ := harperInitialCriticalScale y
  have hy1 : 1 < y := by omega
  have hZnonneg : ∀ omega, 0 ≤ Z omega :=
    harperInitialNormalizedEnergy_nonneg hy1
  have hZint : Integrable Z Problem520.μ :=
    Problem520.integrable_harperInitialNormalizedEnergy y
  have hhalfInt : Integrable
      (fun omega ↦ Z omega ^ ((1 : ℝ) / 2)) Problem520.μ :=
    integrable_harperInitialNormalizedEnergy_half hy1
  have htwoInt : Integrable
      (fun omega ↦ Z omega ^ ((2 : ℝ) / 3)) Problem520.μ := by
    simpa only [Z, Problem520.harperTwoThird] using
      Problem520.integrable_harperInitialNormalizedEnergy_twoThird hy1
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
          C / (1 + Problem520.logLogNat y) ^ ((1 : ℝ) / 3) :=
        htwo y hyTwo (by omega)
      _ = C * K ^ ((2 : ℝ) / 3) := by
        rw [harperInitialCriticalScale_rpow_twoThird hy]
        ring
  exact criticalScale_halfMoment_twoThird_probability_lower
    (nu := Problem520.μ) (Z := Z) (c := c) (C := C) (K := K)
    (measurableSet_halfMomentLargeEvent_harperInitial y
      (c * K ^ ((1 : ℝ) / 2)))
    hZnonneg hhalfInt hhalfLp hc hC (harperInitialCriticalScale_pos hy)
    (hhalf y hyHalf hy) htwoScale



theorem exists_harperInitialCriticalEnergy_fixedProbability
    (hhalfStatement : HarperRademacherInitialHalfMomentLowerStatement) :
    ∃ delta : ℝ, 0 < delta ∧ ∃ c : ℝ, 0 < c ∧ ∃ Y : ℕ, ∀ y : ℕ,
      Y ≤ y →
      delta ≤ Problem520.μ.real
        (halfMomentLargeEvent
          (Problem520.harperInitialNormalizedEnergy y)
          (c * harperInitialCriticalScale y ^ ((1 : ℝ) / 2))) := by
  obtain ⟨c, hc, Yhalf, hhalf⟩ := hhalfStatement
  obtain ⟨C, hC, Ytwo, hYtwo, htwo⟩ :=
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
  simpa only [delta] using harperInitialCriticalEnergy_probability_lower
    hc hC hhalf htwo hyHalf hyTwo hy4

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/RestrictedEnergyHalfMoment.lean.
section

open MeasureTheory
open scoped ENNReal

namespace Erdos
namespace Problem1144


















theorem integral_sq_pos_and_rpow_half_lower_of_restricted_first_second
    {Omega : Type*} [MeasurableSpace Omega] {nu : Measure Omega}
    [IsProbabilityMeasure nu] {Z R : Omega -> Real}
    (hRnonneg : forall omega, 0 <= R omega)
    (hRle : forall omega, R omega <= Z omega)
    (hRint : Integrable R nu)
    (hRhalfInt : Integrable (fun omega => R omega ^ ((1 : Real) / 2)) nu)
    (hRsqInt : Integrable (fun omega => R omega ^ (2 : Nat)) nu)
    (hZhalfInt : Integrable (fun omega => Z omega ^ ((1 : Real) / 2)) nu)
    (hfirst : 0 < integral nu R) :
    0 < integral nu (fun omega => R omega ^ (2 : Nat)) ∧
      (integral nu R) ^ ((3 : Real) / 2) /
          Real.sqrt (integral nu (fun omega => R omega ^ (2 : Nat))) <=
        integral nu (fun omega => Z omega ^ ((1 : Real) / 2)) := by
  let f : Omega -> Real := fun omega => R omega ^ ((1 : Real) / 3)
  let g : Omega -> Real := fun omega => R omega ^ ((2 : Real) / 3)
  have hf_nonneg : 0 ≤ᵐ[nu] f :=
    Filter.Eventually.of_forall fun omega => Real.rpow_nonneg (hRnonneg omega) _
  have hg_nonneg : 0 ≤ᵐ[nu] g :=
    Filter.Eventually.of_forall fun omega => Real.rpow_nonneg (hRnonneg omega) _
  have hf : MemLp f (ENNReal.ofReal ((3 : Real) / 2)) nu := by
    have h := Problem520.memLp_rpow_of_integrable_rpow
      (ν := nu) (Z := R) (q := (1 : Real) / 3) (r := (1 : Real) / 2)
      (by norm_num) (by norm_num) hRint hRnonneg hRhalfInt
    norm_num at h ⊢
    exact h
  have hg : MemLp g (ENNReal.ofReal (3 : Real)) nu := by
    have hRsqRpow :
        Integrable (fun omega => R omega ^ (2 : Real)) nu := by
      convert hRsqInt using 1
      funext omega
      exact Real.rpow_natCast (R omega) 2
    have h := Problem520.memLp_rpow_of_integrable_rpow
      (ν := nu) (Z := R) (q := (2 : Real) / 3) (r := (2 : Real))
      (by norm_num) (by norm_num) hRint hRnonneg hRsqRpow
    norm_num at h ⊢
    exact h
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg
    (p := (3 : Real) / 2) (q := (3 : Real)) (μ := nu)
    (Real.holderConjugate_iff.mpr (by norm_num))
    hf_nonneg hg_nonneg hf hg
  have hmul : (fun omega => f omega * g omega) = R := by
    funext omega
    simp only [f, g]
    rw [<- Real.rpow_add_of_nonneg (hRnonneg omega) (by norm_num) (by norm_num)]
    norm_num
  have hfpow :
      (integral nu (fun omega => f omega ^ ((3 : Real) / 2))) =
        integral nu (fun omega => R omega ^ ((1 : Real) / 2)) := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun omega => by
      simp only [f]
      rw [<- Real.rpow_mul (hRnonneg omega)]
      norm_num
  have hgpow :
      (integral nu (fun omega => g omega ^ (3 : Real))) =
        integral nu (fun omega => R omega ^ (2 : Nat)) := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun omega => by
      simp only [g]
      rw [<- Real.rpow_mul (hRnonneg omega)]
      norm_num
  rw [hmul, hfpow, hgpow] at hholder
  norm_num at hholder
  let A : Real := integral nu (fun omega => R omega ^ ((1 : Real) / 2))
  let B : Real := integral nu (fun omega => R omega ^ (2 : Nat))
  have hA : 0 <= A := integral_nonneg fun omega => Real.rpow_nonneg (hRnonneg omega) _
  have hB : 0 < B := by
    have hRleHolder : integral nu R <= A ^ ((2 : Real) / 3) * B ^ ((1 : Real) / 3) := by
      simpa only [A, B] using hholder
    have hprodPos : 0 < A ^ ((2 : Real) / 3) * B ^ ((1 : Real) / 3) :=
      hfirst.trans_le hRleHolder
    have hBnonneg : 0 <= B := integral_nonneg fun omega => sq_nonneg (R omega)
    by_contra hnot
    have hBzero : B = 0 := le_antisymm (le_of_not_gt hnot) hBnonneg
    rw [hBzero, Real.zero_rpow (by norm_num : (1 / 3 : Real) ≠ 0), mul_zero]
      at hprodPos
    exact (lt_irrefl 0) hprodPos
  have hpow := Real.rpow_le_rpow hfirst.le
    (show integral nu R <= A ^ ((2 : Real) / 3) * B ^ ((1 : Real) / 3) by
      simpa only [A, B] using hholder)
    (by norm_num : (0 : Real) <= 3 / 2)
  have hright :
      (A ^ ((2 : Real) / 3) * B ^ ((1 : Real) / 3)) ^ ((3 : Real) / 2) =
        A * Real.sqrt B := by
    rw [Real.mul_rpow (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB.le _),
      <- Real.rpow_mul hA, <- Real.rpow_mul hB.le, Real.sqrt_eq_rpow]
    norm_num
  rw [hright] at hpow
  have hrestricted :
      (integral nu R) ^ ((3 : Real) / 2) / Real.sqrt B <= A := by
    rw [div_le_iff₀ (Real.sqrt_pos.2 hB)]
    simpa only [mul_comm] using hpow
  have hmono : A <= integral nu (fun omega => Z omega ^ ((1 : Real) / 2)) := by
    exact integral_mono hRhalfInt hZhalfInt fun omega =>
      Real.rpow_le_rpow (hRnonneg omega) (hRle omega) (by norm_num)
  exact ⟨hB, hrestricted.trans hmono⟩







def HarperRestrictedEnergyFirstSecondStatement : Prop :=
  ∃ c C : Real, 0 < c ∧ 0 < C ∧ ∃ Y : Nat, ∀ y : Nat,
    Y <= y -> 4 <= y ->
      ∃ R : Problem520.Omega -> Real,
        (∀ omega, 0 <= R omega) ∧
        (∀ omega, R omega <=
          Problem520.harperInitialNormalizedEnergy y omega) ∧
        Integrable R Problem520.μ ∧
        Integrable (fun omega => R omega ^ (2 : Nat)) Problem520.μ ∧
        c * harperInitialCriticalScale y <=
          integral Problem520.μ R ∧
        integral Problem520.μ (fun omega => R omega ^ (2 : Nat)) <=
          (C * harperInitialCriticalScale y) ^ (2 : Nat)



theorem harperRademacherInitialHalfMomentLowerStatement_of_restrictedEnergy
    (hrestricted : HarperRestrictedEnergyFirstSecondStatement) :
    HarperRademacherInitialHalfMomentLowerStatement := by
  obtain ⟨c, C, hc, hC, Y, hcert⟩ := hrestricted
  let d : Real := c ^ ((3 : Real) / 2) / C
  have hd : 0 < d := div_pos (Real.rpow_pos_of_pos hc _) hC
  refine ⟨d, hd, Y, ?_⟩
  intro y hyY hy4
  obtain ⟨R, hRnonneg, hRle, hRint, hRsqInt, hmean, hsecond⟩ :=
    hcert y hyY hy4
  let Z : Problem520.Omega -> Real :=
    Problem520.harperInitialNormalizedEnergy y
  let K : Real := harperInitialCriticalScale y
  have hK : 0 < K := harperInitialCriticalScale_pos hy4
  have hy1 : 1 < y := by omega
  have hRhalfInt :
      Integrable (fun omega => R omega ^ ((1 : Real) / 2)) Problem520.μ :=
    Problem520.integrable_rpow_of_integrable_nonneg
      hRint hRnonneg (by norm_num) (by norm_num)
  have hZhalfInt :
      Integrable (fun omega => Z omega ^ ((1 : Real) / 2)) Problem520.μ := by
    simpa only [Z] using integrable_harperInitialNormalizedEnergy_half hy1
  have hbase :=
    integral_sq_pos_and_rpow_half_lower_of_restricted_first_second
      (nu := Problem520.μ) (Z := Z) (R := R)
      hRnonneg (by simpa only [Z] using hRle) hRint hRhalfInt hRsqInt
      hZhalfInt
      (mul_pos hc hK |>.trans_le (by simpa only [K] using hmean))
  let B : Real :=
    integral Problem520.μ (fun omega => R omega ^ (2 : Nat))
  have hD : 0 < C * K := mul_pos hC hK
  have hsqrt : Real.sqrt B <= C * K := by
    rw [Real.sqrt_le_iff]
    exact ⟨hD.le, by simpa only [B, K] using hsecond⟩
  have hcoeff : 0 <= d * K ^ ((1 : Real) / 2) :=
    mul_nonneg hd.le (Real.rpow_nonneg hK.le _)
  have hscale :
      (d * K ^ ((1 : Real) / 2)) * (C * K) =
        (c * K) ^ ((3 : Real) / 2) := by
    calc
      (d * K ^ ((1 : Real) / 2)) * (C * K) =
          c ^ ((3 : Real) / 2) *
            (K ^ ((1 : Real) / 2) * K) := by
        dsimp only [d]
        field_simp [hC.ne']
      _ = c ^ ((3 : Real) / 2) * K ^ ((3 : Real) / 2) := by
        congr 1
        calc
          K ^ ((1 : Real) / 2) * K =
              K ^ ((1 : Real) / 2) * K ^ (1 : Real) := by rw [Real.rpow_one]
          _ = K ^ ((1 : Real) / 2 + 1) :=
            (Real.rpow_add_of_nonneg hK.le (by norm_num) (by norm_num)).symm
          _ = K ^ ((3 : Real) / 2) := by norm_num
      _ = (c * K) ^ ((3 : Real) / 2) := by
        rw [Real.mul_rpow hc.le hK.le]
  have hnum :
      (c * K) ^ ((3 : Real) / 2) <=
        (integral Problem520.μ R) ^ ((3 : Real) / 2) := by
    exact Real.rpow_le_rpow (mul_nonneg hc.le hK.le)
      (by simpa only [K] using hmean) (by norm_num)
  have hratio :
      d * K ^ ((1 : Real) / 2) <=
        (integral Problem520.μ R) ^ ((3 : Real) / 2) /
          Real.sqrt B := by
    rw [le_div_iff₀ (Real.sqrt_pos.2 (by simpa only [B] using hbase.1))]
    calc
      (d * K ^ ((1 : Real) / 2)) * Real.sqrt B <=
          (d * K ^ ((1 : Real) / 2)) * (C * K) :=
        mul_le_mul_of_nonneg_left hsqrt hcoeff
      _ = (c * K) ^ ((3 : Real) / 2) := hscale
      _ <= (integral Problem520.μ R) ^ ((3 : Real) / 2) := hnum
  exact hratio.trans (by simpa only [B, Z, K, d] using hbase.2)

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperRestrictedGraphEnergy.lean.
section

open MeasureTheory Set
open scoped ENNReal

namespace Erdos
namespace Problem1144











noncomputable def harperLowerVerticalBand : Set Real :=
  Set.Icc ((1 : Real) / 3) ((1 : Real) / 2)

theorem measurableSet_harperLowerVerticalBand :
    MeasurableSet harperLowerVerticalBand := measurableSet_Icc



noncomputable def harperRestrictedGraphEnergy
    (y : Nat) (G : Set (Real × Problem520.Omega))
    (omega : Problem520.Omega) : Real :=
  (∫ t in harperLowerVerticalBand,
      G.indicator
        (fun w : Real × Problem520.Omega =>
          Problem520.harperEulerDensity y w.2 w.1) (t, omega)) /
    Real.log (y : Real)

theorem harperRestrictedGraphEnergy_nonneg
    {y : Nat} (hy : 1 < y) (G : Set (Real × Problem520.Omega))
    (omega : Problem520.Omega) :
    0 <= harperRestrictedGraphEnergy y G omega := by
  unfold harperRestrictedGraphEnergy
  apply div_nonneg
  · exact setIntegral_nonneg measurableSet_harperLowerVerticalBand
      fun t _ht => Set.indicator_nonneg
        (fun w _hw => Problem520.harperEulerDensity_nonneg y w.2 w.1) (t, omega)
  · exact (Real.log_pos (by exact_mod_cast hy)).le

theorem integrableOn_harperRestrictedGraphDensity
    (y : Nat) {G : Set (Real × Problem520.Omega)}
    (hG : MeasurableSet G) (omega : Problem520.Omega) :
    IntegrableOn
      (fun t => G.indicator
        (fun w : Real × Problem520.Omega =>
          Problem520.harperEulerDensity y w.2 w.1) (t, omega))
      harperLowerVerticalBand := by
  let fiber : Set Real := {t | (t, omega) ∈ G}
  have hfiber : MeasurableSet fiber := by
    exact hG.preimage (measurable_id.prodMk measurable_const)
  have hbase : IntegrableOn
      (fun t => Problem520.harperEulerDensity y omega t)
      harperLowerVerticalBand := by
    have hunit := Problem520.integrableOn_harperEulerDensity_unitInterval
      y true 0 omega
    apply hunit.mono_set
    intro t ht
    change (1 : Real) / 3 <= t ∧ t <= (1 : Real) / 2 at ht
    have hmem : t ∈ Set.Ico (0 : Real) 1 := by
      constructor <;> linarith
    simpa [Problem520.harperEulerUnitInterval] using hmem
  have hindicator :
      (fun t => G.indicator
          (fun w : Real × Problem520.Omega =>
            Problem520.harperEulerDensity y w.2 w.1) (t, omega)) =
        fiber.indicator
          (fun t => Problem520.harperEulerDensity y omega t) := by
    funext t
    by_cases ht : (t, omega) ∈ G
    · simp [fiber, ht]
    · simp [fiber, ht]
  rw [hindicator]
  exact hbase.indicator hfiber



theorem integrable_harperRestrictedGraphEnergy
    {y : Nat} {G : Set (Real × Problem520.Omega)}
    (hG : MeasurableSet G) :
    Integrable (harperRestrictedGraphEnergy y G) Problem520.μ := by
  let nu : Measure Real := volume.restrict harperLowerVerticalBand
  let F : Real × Problem520.Omega -> Real := fun w =>
    G.indicator
      (fun z : Real × Problem520.Omega =>
        Problem520.harperEulerDensity y z.2 z.1) w
  have hfinite : volume harperLowerVerticalBand ≠ ∞ := by
    simp [harperLowerVerticalBand, Real.volume_Icc]
  have hbase : Integrable
      (fun w : Real × Problem520.Omega =>
        Problem520.harperEulerDensity y w.2 w.1)
      ((volume.restrict harperLowerVerticalBand).prod Problem520.μ) :=
    Problem520.integrable_harperEulerDensity_prod_restrict y
      measurableSet_harperLowerVerticalBand hfinite
  have hF : Integrable F (nu.prod Problem520.μ) := by
    simpa only [nu, F] using hbase.indicator hG
  have hinner : Integrable
      (fun omega => ∫ t, F (t, omega) ∂nu) Problem520.μ :=
    hF.integral_prod_right
  exact hinner.div_const (Real.log (y : Real))

theorem harperRestrictedGraphEnergy_le_uniformBound
    {y : Nat} (hy : 1 < y) {G : Set (Real × Problem520.Omega)}
    (hG : MeasurableSet G) (omega : Problem520.Omega) :
    harperRestrictedGraphEnergy y G omega <=
      Problem520.harperEulerDensityUniformBound y / Real.log (y : Real) := by
  let restricted : Real -> Real := fun t =>
    G.indicator
      (fun w : Real × Problem520.Omega =>
        Problem520.harperEulerDensity y w.2 w.1) (t, omega)
  let U : Real := Problem520.harperEulerDensityUniformBound y
  have hrestricted : IntegrableOn restricted harperLowerVerticalBand := by
    simpa only [restricted] using
      integrableOn_harperRestrictedGraphDensity y hG omega
  have hfinite : volume harperLowerVerticalBand ≠ ∞ := by
    simp [harperLowerVerticalBand, Real.volume_Icc]
  have hconst : IntegrableOn (fun _t : Real => U) harperLowerVerticalBand :=
    integrableOn_const hfinite
  have hpoint (t : Real) (_ht : t ∈ harperLowerVerticalBand) :
      restricted t <= U := by
    by_cases hmem : (t, omega) ∈ G
    · simpa only [restricted, Set.indicator_of_mem hmem, U] using
        Problem520.harperEulerDensity_le_uniformBound y omega t
    · simp [restricted, hmem, U,
        Problem520.harperEulerDensityUniformBound_nonneg]
  have hint :
      (∫ t in harperLowerVerticalBand, restricted t) <=
        ∫ _t in harperLowerVerticalBand, U :=
    setIntegral_mono_on hrestricted hconst
      measurableSet_harperLowerVerticalBand hpoint
  have hvolume : volume.real harperLowerVerticalBand <= 1 := by
    norm_num [harperLowerVerticalBand, Measure.real, Real.volume_Icc]
  have hU : 0 <= U :=
    Problem520.harperEulerDensityUniformBound_nonneg y
  have hnum : (∫ t in harperLowerVerticalBand, restricted t) <= U := by
    calc
      (∫ t in harperLowerVerticalBand, restricted t) <=
          ∫ _t in harperLowerVerticalBand, U := hint
      _ = volume.real harperLowerVerticalBand * U := by simp
      _ <= 1 * U := mul_le_mul_of_nonneg_right hvolume hU
      _ = U := one_mul U
  have hlog : 0 <= Real.log (y : Real) :=
    (Real.log_pos (by exact_mod_cast hy)).le
  unfold harperRestrictedGraphEnergy
  change (∫ t in harperLowerVerticalBand, restricted t) /
      Real.log (y : Real) <= U / Real.log (y : Real)
  exact div_le_div_of_nonneg_right hnum hlog




theorem integrable_sq_harperRestrictedGraphEnergy
    {y : Nat} (hy : 1 < y) {G : Set (Real × Problem520.Omega)}
    (hG : MeasurableSet G) :
    Integrable (fun omega =>
      harperRestrictedGraphEnergy y G omega ^ (2 : Nat)) Problem520.μ := by
  let C : Real :=
    Problem520.harperEulerDensityUniformBound y / Real.log (y : Real)
  have hRint := integrable_harperRestrictedGraphEnergy (y := y) hG
  apply Integrable.of_bound (hRint.aestronglyMeasurable.pow 2) (C ^ 2)
  exact ae_of_all Problem520.μ fun omega => by
    have hnonneg := harperRestrictedGraphEnergy_nonneg hy G omega
    have hle : harperRestrictedGraphEnergy y G omega <= C := by
      simpa only [C] using
        harperRestrictedGraphEnergy_le_uniformBound hy hG omega
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ hnonneg hle 2

theorem harperRestrictedGraphEnergy_le_initial
    {y : Nat} (hy : 1 < y) {G : Set (Real × Problem520.Omega)}
    (hG : MeasurableSet G) (omega : Problem520.Omega) :
    harperRestrictedGraphEnergy y G omega <=
      Problem520.harperInitialNormalizedEnergy y omega := by
  have hlog : 0 < Real.log (y : Real) :=
    Real.log_pos (by exact_mod_cast hy)
  let density : Real -> Real := fun t =>
    Problem520.harperEulerDensity y omega t
  let weighted : Real -> Real := fun t =>
    density t / ((1 / 4 : Real) + t ^ 2)
  let restricted : Real -> Real := fun t =>
    G.indicator
      (fun w : Real × Problem520.Omega =>
        Problem520.harperEulerDensity y w.2 w.1) (t, omega)
  have hrestricted : IntegrableOn restricted harperLowerVerticalBand := by
    simpa only [restricted] using
      integrableOn_harperRestrictedGraphDensity y hG omega
  have hweighted : Integrable weighted := by
    simpa only [weighted, density] using
      Problem520.integrable_harperEulerDensity_div_cauchyKernel y omega
  have hpoint (t : Real) (ht : t ∈ harperLowerVerticalBand) :
      restricted t <= weighted t := by
    have htBounds : (1 : Real) / 3 <= t ∧ t <= (1 : Real) / 2 := ht
    have ht0 : 0 <= t := by linarith
    have hden : 0 < (1 / 4 : Real) + t ^ 2 := by positivity
    have hdenOne : (1 / 4 : Real) + t ^ 2 <= 1 := by
      nlinarith [sq_nonneg t]
    have hdensity : 0 <= density t :=
      Problem520.harperEulerDensity_nonneg y omega t
    have hleWeighted : density t <= weighted t := by
      dsimp only [weighted]
      exact (le_div_iff₀ hden).2 (by nlinarith)
    have hrestrictedDensity : restricted t <= density t := by
      by_cases hmem : (t, omega) ∈ G
      · simp [restricted, density, hmem]
      · simp [restricted, hmem, hdensity]
    exact hrestrictedDensity.trans hleWeighted
  have hband :
      (∫ t in harperLowerVerticalBand, restricted t) <=
        ∫ t in harperLowerVerticalBand, weighted t := by
    exact setIntegral_mono_on hrestricted hweighted.integrableOn
      measurableSet_harperLowerVerticalBand hpoint
  have hfull :
      (∫ t in harperLowerVerticalBand, weighted t) <= ∫ t, weighted t := by
    exact setIntegral_le_integral hweighted
      (ae_of_all _ fun t => div_nonneg
        (Problem520.harperEulerDensity_nonneg y omega t) (by positivity))
  rw [Problem520.harperInitialNormalizedEnergy_eq_verticalIntegral]
  norm_num [show ((1 / 2 : Real) ^ 2) = 1 / 4 by norm_num]
  unfold harperRestrictedGraphEnergy
  change (∫ t in harperLowerVerticalBand, restricted t) /
      Real.log (y : Real) <= (∫ t, weighted t) / Real.log (y : Real)
  exact div_le_div_of_nonneg_right (hband.trans hfull) hlog.le






theorem integral_harperRestrictedGraphEnergy_eq_tiltedProbabilities
    {y : Nat} {G : Set (Real × Problem520.Omega)}
    (hG : MeasurableSet G)
    (A : Real -> Set (Problem520.HarperPrimeCube y))
    (hsection : ∀ t omega,
      (t, omega) ∈ G ↔ Problem520.harperPrimeRestriction y omega ∈ A t) :
    (∫ omega, harperRestrictedGraphEnergy y G omega ∂Problem520.μ) =
      (Problem520.primeEnergyNormalizer y / Real.log (y : Real)) *
        ∫ t in harperLowerVerticalBand,
          (Problem520.harperTiltedCubeLaw y t).real (A t) := by
  let nu : Measure Real := volume.restrict harperLowerVerticalBand
  let F : Real × Problem520.Omega -> Real := fun w =>
    G.indicator
      (fun z : Real × Problem520.Omega =>
        Problem520.harperEulerDensity y z.2 z.1) w
  have hfinite : volume harperLowerVerticalBand ≠ ∞ := by
    simp [harperLowerVerticalBand, Real.volume_Icc]
  have hbase : Integrable
      (fun w : Real × Problem520.Omega =>
        Problem520.harperEulerDensity y w.2 w.1)
      ((volume.restrict harperLowerVerticalBand).prod Problem520.μ) :=
    Problem520.integrable_harperEulerDensity_prod_restrict y
      measurableSet_harperLowerVerticalBand hfinite
  have hF : Integrable F (nu.prod Problem520.μ) := by
    simpa only [nu, F] using hbase.indicator hG
  have hswap :
      (∫ omega, ∫ t, F (t, omega) ∂nu ∂Problem520.μ) =
        ∫ t, ∫ omega, F (t, omega) ∂Problem520.μ ∂nu :=
    (integral_prod_symm F hF).symm.trans (integral_prod F hF)
  have hinner (t : Real) :
      (∫ omega, F (t, omega) ∂Problem520.μ) =
        Problem520.primeEnergyNormalizer y *
          (Problem520.harperTiltedCubeLaw y t).real (A t) := by
    let P : Set Problem520.Omega :=
      Problem520.harperPrimeRestriction y ⁻¹' A t
    have hA : MeasurableSet (A t) := Set.toFinite (A t) |>.measurableSet
    have hP : MeasurableSet P :=
      hA.preimage (Problem520.measurable_harperPrimeRestriction y)
    have hfun : (fun omega => F (t, omega)) =
        P.indicator (fun omega =>
          Problem520.harperEulerDensity y omega t) := by
      funext omega
      by_cases hmem : omega ∈ P
      · have hGmem : (t, omega) ∈ G := (hsection t omega).2 hmem
        simp [F, P, hmem, hGmem]
      · have hGnot : (t, omega) ∉ G := by
          intro hmemG
          exact hmem ((hsection t omega).1 hmemG)
        simp [F, P, hmem, hGnot]
    rw [hfun, integral_indicator hP]
    have hdensity :
        (fun omega => Problem520.harperEulerDensity y omega t) =
          fun omega => Problem520.primeEnergyNormalizer y *
            Problem520.normalizedHarperEulerDensity y omega t := by
      funext omega
      unfold Problem520.normalizedHarperEulerDensity
      field_simp [(Problem520.primeEnergyNormalizer_pos y).ne']
    rw [hdensity, integral_const_mul]
    rw [Problem520.harperTiltedCubeLaw_real_apply_eq_omega]
  have houter :
      (∫ t, ∫ omega, F (t, omega) ∂Problem520.μ ∂nu) =
        Problem520.primeEnergyNormalizer y *
          ∫ t in harperLowerVerticalBand,
            (Problem520.harperTiltedCubeLaw y t).real (A t) := by
    rw [show (fun t => ∫ omega, F (t, omega) ∂Problem520.μ) =
        fun t => Problem520.primeEnergyNormalizer y *
          (Problem520.harperTiltedCubeLaw y t).real (A t) by
      funext t
      exact hinner t]
    rw [integral_const_mul]
  have hraw :
      (∫ omega, ∫ t, F (t, omega) ∂nu ∂Problem520.μ) =
        Problem520.primeEnergyNormalizer y *
          ∫ t in harperLowerVerticalBand,
            (Problem520.harperTiltedCubeLaw y t).real (A t) :=
    hswap.trans houter
  unfold harperRestrictedGraphEnergy
  rw [integral_div]
  change (∫ omega, ∫ t, F (t, omega) ∂nu ∂Problem520.μ) /
      Real.log (y : Real) = _
  rw [hraw]
  ring



theorem integrableOn_harperTiltedCubeLaw_real_of_graph
    {y : Nat} {G : Set (Real × Problem520.Omega)}
    (hG : MeasurableSet G)
    (A : Real -> Set (Problem520.HarperPrimeCube y))
    (hsection : ∀ t omega,
      (t, omega) ∈ G ↔ Problem520.harperPrimeRestriction y omega ∈ A t) :
    IntegrableOn
      (fun t => (Problem520.harperTiltedCubeLaw y t).real (A t))
      harperLowerVerticalBand := by
  let nu : Measure Real := volume.restrict harperLowerVerticalBand
  let F : Real × Problem520.Omega -> Real := fun w =>
    G.indicator
      (fun z : Real × Problem520.Omega =>
        Problem520.harperEulerDensity y z.2 z.1) w
  have hfinite : volume harperLowerVerticalBand ≠ ∞ := by
    simp [harperLowerVerticalBand, Real.volume_Icc]
  have hbase : Integrable
      (fun w : Real × Problem520.Omega =>
        Problem520.harperEulerDensity y w.2 w.1)
      ((volume.restrict harperLowerVerticalBand).prod Problem520.μ) :=
    Problem520.integrable_harperEulerDensity_prod_restrict y
      measurableSet_harperLowerVerticalBand hfinite
  have hF : Integrable F (nu.prod Problem520.μ) := by
    simpa only [nu, F] using hbase.indicator hG
  have hinner (t : Real) :
      (∫ omega, F (t, omega) ∂Problem520.μ) =
        Problem520.primeEnergyNormalizer y *
          (Problem520.harperTiltedCubeLaw y t).real (A t) := by
    let P : Set Problem520.Omega :=
      Problem520.harperPrimeRestriction y ⁻¹' A t
    have hA : MeasurableSet (A t) := Set.toFinite (A t) |>.measurableSet
    have hP : MeasurableSet P :=
      hA.preimage (Problem520.measurable_harperPrimeRestriction y)
    have hfun : (fun omega => F (t, omega)) =
        P.indicator (fun omega =>
          Problem520.harperEulerDensity y omega t) := by
      funext omega
      by_cases hmem : omega ∈ P
      · have hGmem : (t, omega) ∈ G := (hsection t omega).2 hmem
        simp [F, P, hmem, hGmem]
      · have hGnot : (t, omega) ∉ G := by
          intro hmemG
          exact hmem ((hsection t omega).1 hmemG)
        simp [F, P, hmem, hGnot]
    rw [hfun, integral_indicator hP]
    have hdensity :
        (fun omega => Problem520.harperEulerDensity y omega t) =
          fun omega => Problem520.primeEnergyNormalizer y *
            Problem520.normalizedHarperEulerDensity y omega t := by
      funext omega
      unfold Problem520.normalizedHarperEulerDensity
      field_simp [(Problem520.primeEnergyNormalizer_pos y).ne']
    rw [hdensity, integral_const_mul]
    rw [Problem520.harperTiltedCubeLaw_real_apply_eq_omega]
  have hmul : Integrable
      (fun t => Problem520.primeEnergyNormalizer y *
        (Problem520.harperTiltedCubeLaw y t).real (A t)) nu := by
    rw [← show (fun t => ∫ omega, F (t, omega) ∂Problem520.μ) =
        (fun t => Problem520.primeEnergyNormalizer y *
          (Problem520.harperTiltedCubeLaw y t).real (A t)) by
      funext t
      exact hinner t]
    exact hF.integral_prod_left
  have hdiv := hmul.div_const (Problem520.primeEnergyNormalizer y)
  simp only [mul_div_cancel_left₀ _
    (Problem520.primeEnergyNormalizer_pos y).ne'] at hdiv
  exact hdiv





theorem integral_harperRestrictedGraphEnergy_lower_of_tiltedProbabilities
    {y : Nat} (hy : 2 ≤ y) {G : Set (Real × Problem520.Omega)}
    (hG : MeasurableSet G)
    (A : Real -> Set (Problem520.HarperPrimeCube y))
    (hsection : ∀ t omega,
      (t, omega) ∈ G ↔ Problem520.harperPrimeRestriction y omega ∈ A t)
    {delta K : Real} (hdelta : 0 ≤ delta) (hK : 0 ≤ K)
    (hprob : ∀ t ∈ harperLowerVerticalBand,
      delta * K ≤ (Problem520.harperTiltedCubeLaw y t).real (A t)) :
    (delta / 12) * K ≤
      ∫ omega, harperRestrictedGraphEnergy y G omega ∂Problem520.μ := by
  have hlog : 0 < Real.log (y : Real) :=
    Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  have hratio : (1 / 2 : Real) ≤
      Problem520.primeEnergyNormalizer y / Real.log (y : Real) := by
    exact (le_div_iff₀ hlog).2
      (Problem520.half_mul_log_le_primeEnergyNormalizer hy)
  have hprobInt := integrableOn_harperTiltedCubeLaw_real_of_graph
    hG A hsection
  have hconstInt : IntegrableOn (fun _t : Real => delta * K)
      harperLowerVerticalBand := by
    exact integrableOn_const (by
      simp [harperLowerVerticalBand, Real.volume_Icc])
  have hintegral : (delta * K) / 6 ≤
      ∫ t in harperLowerVerticalBand,
        (Problem520.harperTiltedCubeLaw y t).real (A t) := by
    have hmono := setIntegral_mono_on hconstInt hprobInt
      measurableSet_harperLowerVerticalBand hprob
    calc
      (delta * K) / 6 =
          ∫ _t in harperLowerVerticalBand, delta * K := by
        norm_num [harperLowerVerticalBand, Real.volume_Icc] <;> ring
      _ ≤ _ := hmono
  rw [integral_harperRestrictedGraphEnergy_eq_tiltedProbabilities
    hG A hsection]
  have hnonneg : 0 ≤ (delta * K) / 6 := by positivity
  calc
    (delta / 12) * K = (1 / 2 : Real) * ((delta * K) / 6) := by ring
    _ ≤ (Problem520.primeEnergyNormalizer y / Real.log (y : Real)) *
          ((delta * K) / 6) :=
      mul_le_mul_of_nonneg_right hratio hnonneg
    _ ≤ (Problem520.primeEnergyNormalizer y / Real.log (y : Real)) *
          ∫ t in harperLowerVerticalBand,
            (Problem520.harperTiltedCubeLaw y t).real (A t) :=
      mul_le_mul_of_nonneg_left hintegral (by positivity)







def HarperRestrictedGraphBallotSecondStatement : Prop :=
  ∃ delta C : Real, 0 < delta ∧ 0 < C ∧ ∃ Y : Nat, ∀ y : Nat,
    Y <= y -> 4 <= y ->
      ∃ G : Set (Real × Problem520.Omega),
        ∃ A : Real -> Set (Problem520.HarperPrimeCube y),
          MeasurableSet G ∧
          (∀ t omega,
            (t, omega) ∈ G ↔
              Problem520.harperPrimeRestriction y omega ∈ A t) ∧
          (∀ t ∈ harperLowerVerticalBand,
            delta * harperInitialCriticalScale y <=
              (Problem520.harperTiltedCubeLaw y t).real (A t)) ∧
          (∫ omega,
              harperRestrictedGraphEnergy y G omega ^ (2 : Nat)
                ∂Problem520.μ) <=
            (C * harperInitialCriticalScale y) ^ (2 : Nat)



def HarperRestrictedGraphFirstSecondStatement : Prop :=
  ∃ c C : Real, 0 < c ∧ 0 < C ∧ ∃ Y : Nat, ∀ y : Nat,
    Y <= y -> 4 <= y ->
      ∃ G : Set (Real × Problem520.Omega), MeasurableSet G ∧
        c * harperInitialCriticalScale y <=
          ∫ omega, harperRestrictedGraphEnergy y G omega ∂Problem520.μ ∧
        (∫ omega,
            harperRestrictedGraphEnergy y G omega ^ (2 : Nat)
              ∂Problem520.μ) <=
          (C * harperInitialCriticalScale y) ^ (2 : Nat)



theorem harperRestrictedGraphFirstSecondStatement_of_ballotSecond
    (hballot : HarperRestrictedGraphBallotSecondStatement) :
    HarperRestrictedGraphFirstSecondStatement := by
  obtain ⟨delta, C, hdelta, hC, Y, hcert⟩ := hballot
  refine ⟨delta / 12, C, by positivity, hC, Y, ?_⟩
  intro y hyY hy4
  obtain ⟨G, A, hG, hsection, hprob, hsecond⟩ := hcert y hyY hy4
  refine ⟨G, hG, ?_, hsecond⟩
  exact integral_harperRestrictedGraphEnergy_lower_of_tiltedProbabilities
    (by omega) hG A hsection hdelta.le
      (harperInitialCriticalScale_pos hy4).le hprob




theorem harperRestrictedEnergyFirstSecondStatement_of_graph
    (hgraph : HarperRestrictedGraphFirstSecondStatement) :
    HarperRestrictedEnergyFirstSecondStatement := by
  obtain ⟨c, C, hc, hC, Y, hcert⟩ := hgraph
  refine ⟨c, C, hc, hC, Y, ?_⟩
  intro y hyY hy4
  obtain ⟨G, hG, hfirst, hsecond⟩ := hcert y hyY hy4
  let R : Problem520.Omega -> Real := harperRestrictedGraphEnergy y G
  refine ⟨R, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact harperRestrictedGraphEnergy_nonneg (by omega) G
  · exact harperRestrictedGraphEnergy_le_initial (by omega) hG
  · exact integrable_harperRestrictedGraphEnergy (y := y) hG
  · exact integrable_sq_harperRestrictedGraphEnergy (by omega) hG
  · simpa only [R] using hfirst
  · simpa only [R] using hsecond



theorem harperRademacherInitialHalfMomentLowerStatement_of_restrictedGraph
    (hgraph : HarperRestrictedGraphFirstSecondStatement) :
    HarperRademacherInitialHalfMomentLowerStatement :=
  harperRademacherInitialHalfMomentLowerStatement_of_restrictedEnergy
    (harperRestrictedEnergyFirstSecondStatement_of_graph hgraph)



theorem harperRademacherInitialHalfMomentLowerStatement_of_ballotSecond
    (hballot : HarperRestrictedGraphBallotSecondStatement) :
    HarperRademacherInitialHalfMomentLowerStatement :=
  harperRademacherInitialHalfMomentLowerStatement_of_restrictedGraph
    (harperRestrictedGraphFirstSecondStatement_of_ballotSecond hballot)

end Problem1144
end Erdos

end
