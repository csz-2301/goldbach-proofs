import Mathlib
import Main
import Conjectures.Goldbach.ContinuousParseval
import Conjectures.Goldbach.FrontierSkirtPolylogModuli
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.Goldbach.DeepPrimeMovingDiagonal

section
/- The following analytic lemmas specialize the residue-window argument of wangxuanran,
Conjectures.Cuts.Task880472fb0b5daadb04b588fa (Apache-2.0). Only its residue-mean
and rational-phase ingredients are used here. -/
local instance (priority := 2000) mathlibComplexDomain : IsDomain ℂ :=
  @IsDomain.of_isSimpleRing ℂ Complex.commRing
    (@DivisionRing.isSimpleRing ℂ Complex.instField.toDivisionRing)

local instance (priority := 2000) mathlibComplexTopologicalRing : IsTopologicalRing ℂ :=
  (@NormedDivisionRing.to_isTopologicalDivisionRing ℂ
    Complex.instNormedField.toNormedDivisionRing).toIsTopologicalRing

local instance (priority := 2000) mathlibComplexContinuousAdd : ContinuousAdd ℂ :=
  mathlibComplexTopologicalRing.toIsSemitopologicalRing.toIsSemitopologicalSemiring.toContinuousAdd

local instance (priority := 2000) mathlibComplexPolishSpace : PolishSpace ℂ :=
  Complex.equivRealProdCLM.toHomeomorph.isClosedEmbedding.polishSpace
section ShortWindowContourTailSection

open Complex MeasureTheory Set
open scoped Interval

noncomputable section

namespace ShortWindowContourTail

private def right (t : ℝ) : ℂ := 2 + (t : ℂ)*I

theorem right_log_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) :
    Goldbach.contourLog χ (right t) = -logDeriv (DirichletCharacter.LFunction χ) (right t) := by
  have hre : (right t).re = 2 := by simp [right]
  have hne : right t ≠ 1 := by
    intro he
    rw [he] at hre
    norm_num at hre
  have hz := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr hne)
    (by rw [hre]; norm_num)
  unfold Goldbach.contourLog
  rw [Goldbach.logDeriv_regularizedL_eq χ hne hz]
  ring

private def mangoldtTerm (n : ℕ) : ℂ := ArithmeticFunction.vonMangoldt n

private theorem uniform_right_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ),
      ‖Goldbach.contourLog χ (right t)‖ ≤ A := by
  have hU : Summable (fun n => ‖LSeries.term mangoldtTerm (2 : ℂ) n‖) :=
    summable_norm_iff.mpr (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (2:ℂ)) (by norm_num))
  let A := ∑' n, ‖LSeries.term mangoldtTerm (2 : ℂ) n‖
  have hA : 0 ≤ A := tsum_nonneg fun _ => norm_nonneg _
  refine ⟨A+1, by linarith, ?_⟩
  intro q _ χ t
  have hre : (right t).re = 2 := by simp [right]
  have hs : 1 < (right t).re := by rw [hre]; norm_num
  have hθ (n : ℕ) : ‖GoldbachSmoothing.twistedCoefficient χ n‖ ≤ ‖mangoldtTerm n‖ := by
    unfold GoldbachSmoothing.twistedCoefficient
    rw [Pi.mul_apply, norm_mul]
    change ‖χ (n : ZMod q)‖ * ‖mangoldtTerm n‖ ≤ ‖mangoldtTerm n‖
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (χ.norm_le_one (n : ZMod q)) (norm_nonneg (mangoldtTerm n))
  have hterm (n : ℕ) :
      ‖LSeries.term (GoldbachSmoothing.twistedCoefficient χ) (right t) n‖ ≤
        ‖LSeries.term mangoldtTerm (2:ℂ) n‖ :=
    (LSeries.norm_term_le (right t) (hθ n)).trans
      (LSeries.norm_term_le_of_re_le_re mangoldtTerm (by rw [hre]; norm_num) n)
  have hSummable := hU.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  rw [right_log_eq χ t, ← GoldbachSmoothing.LSeries_twistedCoefficient_eq χ hs]
  calc
    _ ≤ ∑' n, ‖LSeries.term (GoldbachSmoothing.twistedCoefficient χ) (right t) n‖ :=
      norm_tsum_le_tsum_norm hSummable
    _ ≤ A := hSummable.tsum_le_tsum hterm hU
    _ ≤ _ := by linarith

private def tailEnvelope (u : ℝ) : ℝ := (1+|u|) ^ (-2 : ℝ)

private theorem tailEnvelope_integrable : Integrable tailEnvelope := by
  unfold tailEnvelope
  simpa only [Real.norm_eq_abs] using
    (integrable_one_add_norm (E := ℝ) (r := (2:ℝ)) (μ := volume) (by simp [Module.finrank_self]))

private theorem envelope_dominates {T M t : ℝ} (hT : 0 < T) (hM : 0 ≤ M)
    (ht : T ≤ |t|) :
    M / |t|^2 ≤ (4*M/T^2)*tailEnvelope (t/T) := by
  have habs : 0 < |t| := hT.trans_le ht
  have hTt : 0 < T+|t| := by positivity
  have hsq : (T+|t|)^2 ≤ 4*|t|^2 := by
    calc
      _ ≤ (2*|t|)^2 := (sq_le_sq₀ hTt.le (by positivity)).2 (by linarith)
      _ = _ := by ring
  have he : (4*M/T^2)*tailEnvelope (t/T) = 4*M/(T+|t|)^2 := by
    unfold tailEnvelope
    rw [abs_div, abs_of_pos hT, Real.rpow_neg (by positivity)]
    have h : 1 + |t| / T = (T+|t|)/T := by field_simp [hT.ne']
    have hPow : (1+|t|/T) ^ (2:ℝ) = (1+|t|/T) ^ (2:ℕ) := by norm_num
    simp only [hPow]
    rw [h, div_pow]
    field_simp [hT.ne', hTt.ne']
  rw [he]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith [mul_le_mul_of_nonneg_left hsq hM]

/-- Discarding either tail of an absolutely convergent vertical integral costs a factor 1/T. -/
theorem integral_tail_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : ℝ → ℂ}, Integrable f →
      ∀ (lo hi T M : ℝ), 0 < T → lo ≤ -T → T ≤ hi → 0 ≤ M →
      (∀ t : ℝ, T ≤ |t| → ‖f t‖ ≤ M/|t|^2) →
      ‖(∫ t : ℝ, f t) - ∫ t in lo..hi, f t‖ ≤ C*M/T := by
  let J := ∫ u : ℝ, tailEnvelope u
  have hJ : 0 ≤ J := integral_nonneg fun u => by unfold tailEnvelope; positivity
  refine ⟨4*J+1, by linarith, ?_⟩
  intro f hf lo hi T M hT hlo hhi hM hbound
  have hlohi : lo ≤ hi := by linarith
  have hS : MeasurableSet (Ioc lo hi : Set ℝ) := measurableSet_Ioc
  rw [intervalIntegral.integral_of_le hlohi, ← integral_add_compl hS hf, add_sub_cancel_left,
    ← integral_indicator hS.compl]
  have hg := (integrable_comp_div_iff tailEnvelope hT.ne').2 tailEnvelope_integrable
  have hpos (t : ℝ) :
      ‖(Ioc lo hi)ᶜ.indicator f t‖ ≤ (4*M/T^2)*tailEnvelope (t/T) := by
    by_cases ht : t ∈ Ioc lo hi
    · rw [indicator_of_notMem (show t ∉ (Ioc lo hi)ᶜ from not_not.mpr ht), norm_zero]
      unfold tailEnvelope
      positivity
    · rw [indicator_of_mem (show t ∈ (Ioc lo hi)ᶜ from ht)]
      have habs : T ≤ |t| := by
        rcases not_and_or.mp (show ¬ (lo < t ∧ t ≤ hi) from ht) with h | h
        · exact (show T ≤ -t by linarith [le_of_not_gt h]).trans (neg_le_abs t)
        · exact hhi.trans ((le_of_lt (lt_of_not_ge h)).trans (le_abs_self t))
      exact (hbound t habs).trans (envelope_dominates hT hM habs)
  calc
    _ ≤ ∫ t : ℝ, ‖(Ioc lo hi)ᶜ.indicator f t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, (4*M/T^2)*tailEnvelope (t/T) :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (hg.const_mul _) (Filter.Eventually.of_forall hpos)
    _ = (4*J)*M/T := by
      rw [integral_const_mul, Measure.integral_comp_div, smul_eq_mul, abs_of_pos hT]
      change (4*M/T^2)*(T*J) = _
      field_simp [hT.ne']
    _ ≤ _ := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hM) hT.le

def rightIntegrand {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (x h t : ℝ) : ℂ := Goldbach.contourLog χ (right t)*GoldbachSmoothing.kernel x h (right t)

/-- Quantitative truncation on the absolutely convergent line at real part 2. -/
theorem uniform_right_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (x h lo hi T : ℝ), 0 < x → 0 < h → 0 < T → lo ≤ -T → T ≤ hi →
      ‖(∫ t : ℝ, rightIntegrand χ x h t) -
        ∫ t in lo..hi, rightIntegrand χ x h t‖ ≤ C*((x+h)^3+x^3)/(h*T) := by
  obtain ⟨A, hA, hright⟩ := uniform_right_bound
  obtain ⟨D, hD, htail⟩ := integral_tail_bound
  refine ⟨D*A, mul_pos hD hA, ?_⟩
  intro q _ χ x h lo hi T hx hh hT hlo hhi
  have hf : Integrable (rightIntegrand χ x h) := by
    unfold rightIntegrand
    simp_rw [right_log_eq χ]
    exact GoldbachSmoothing.integrable_twist_vertical χ hx hh
  let B := (x+h)^3+x^3
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let M := A * B / h
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hnorm (t : ℝ) (ht : T ≤ |t|) : ‖rightIntegrand χ x h t‖ ≤ M/|t|^2 := by
    have hta : 0 < |t| := hT.trans_le ht
    let s := right t
    have hsr : s.re = 2 := by simp [s, right]
    have hIm : |t| ≤ ‖s‖ := by simpa [s,right] using Complex.abs_im_le_norm s
    have hIm' : |t| ≤ ‖s+1‖ := by simpa [s,right] using Complex.abs_im_le_norm (s+1)
    have hDen : h * |t|^2 ≤ h * ‖s‖ * ‖s+1‖ := by
      rw [pow_two, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hIm hIm' hta.le (norm_nonneg _)) hh.le
    have hK : ‖GoldbachSmoothing.kernel x h s‖ ≤ B/(h*|t|^2) := by
      have hK' : ‖GoldbachSmoothing.kernel x h s‖ ≤ B/(h*‖s‖*‖s+1‖) := by
        convert GoldbachSmoothing.norm_kernel_le_tail hx hh (s := s) using 2
        simp [B, hsr, show (2:ℝ)+1=3 by norm_num]
      exact hK'.trans (div_le_div_of_nonneg_left hB (by positivity) hDen)
    change ‖Goldbach.contourLog χ s * GoldbachSmoothing.kernel x h s‖ ≤ _
    rw [norm_mul]
    calc
      _ ≤ A * (B/(h*|t|^2)) := mul_le_mul (hright q χ t) hK (norm_nonneg _) hA.le
      _ = _ := by dsimp [M]; ring
  refine (htail hf lo hi T M hT hlo hhi hM hnorm).trans_eq ?_
  dsimp [M, B]
  ring

-- These two local bounds come from Conjectures.Goldbach.GrhProgressionError.
private theorem horizontal_log_sq_le {q t : ℝ} (hq : 1 ≤ q) (ht : 1 ≤ |t|) :
    Real.log (2 * q * (2 + |t|)) ^ 2 ≤ 24 * q * |t| := by
  let v : ℝ := 2 * q * (2 + |t|)
  have hq₀ : 0 < q := by linarith only [hq]
  have hv₁ : 1 ≤ v := one_le_mul_of_one_le_of_one_le (by linarith only [hq])
    (by linarith only [ht])
  have hv₀ := zero_le_one.trans hv₁
  have hsqrt : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv₀
  have hlog : Real.log v ≤ 2 * Real.sqrt v := calc
    _ = Real.log ((Real.sqrt v) ^ 2) := by rw [hsqrt]
    _ = 2 * Real.log (Real.sqrt v) := by rw [Real.log_pow]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_self (Real.sqrt_nonneg _)) (by norm_num)
  change Real.log v ^ 2 ≤ 24 * q * |t|
  calc
    _ ≤ (2 * Real.sqrt v) ^ 2 :=
      (sq_le_sq₀ (Real.log_nonneg hv₁) (by positivity)).mpr hlog
    _ = 4 * v := by nlinarith only [hsqrt]
    _ = (8 * q) * (2 + |t|) := by dsimp [v]; ring
    _ ≤ (8 * q) * (3 * |t|) := mul_le_mul_of_nonneg_left (by linarith only [ht]) (by positivity)
    _ = _ := by ring

private theorem norm_horizontal_kernel_le {x h σ t : ℝ} (hx : 2 ≤ x) (hh : 0 < h)
    (hσ : σ ≤ 2) (ht : 1 ≤ |t|) :
    ‖GoldbachSmoothing.kernel x h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      ((x + h) ^ 3 + x ^ 3) / (h * |t| ^ 2) := by
  let z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hzRe : z.re = σ := by simp [z]
  have hzIm : z.im = t := by simp [z]
  have hzNextIm : (z + 1).im = t := by simp [hzIm]
  have hAbs₀ : 0 < |t| := zero_lt_one.trans_le ht
  have htZ : |t| ≤ ‖z‖ := by simpa only [hzIm] using Complex.abs_im_le_norm z
  have htZNext : |t| ≤ ‖z + 1‖ := by simpa only [hzNextIm] using Complex.abs_im_le_norm (z + 1)
  have hExp : z.re + 1 ≤ (3 : ℝ) := by linarith only [hzRe, hσ]
  have hXOne : (1 : ℝ) ≤ x := by linarith only [hx]
  have hXHOne : (1 : ℝ) ≤ x + h := by linarith only [hx, hh]
  have hNum : (x + h) ^ (z.re + 1) + x ^ (z.re + 1) ≤ (x + h) ^ 3 + x ^ 3 := by
    have h := add_le_add (Real.rpow_le_rpow_of_exponent_le hXHOne hExp)
      (Real.rpow_le_rpow_of_exponent_le hXOne hExp)
    simpa only [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast] using h
  have hDen : h * |t| ^ 2 ≤ h * ‖z‖ * ‖z + 1‖ := calc
    _ = h * (|t| * |t|) := by rw [pow_two]
    _ ≤ h * (‖z‖ * ‖z + 1‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul htZ htZNext (abs_nonneg _) (norm_nonneg _)) hh.le
    _ = _ := by ring
  change ‖GoldbachSmoothing.kernel x h z‖ ≤ ((x + h) ^ 3 + x ^ 3) / (h * |t| ^ 2)
  calc
    _ ≤ ((x + h) ^ (z.re + 1) + x ^ (z.re + 1)) / (h * ‖z‖ * ‖z + 1‖) :=
      GoldbachSmoothing.norm_kernel_le_tail (by linarith only [hx]) hh
    _ ≤ ((x + h) ^ 3 + x ^ 3) / (h * ‖z‖ * ‖z + 1‖) :=
      div_le_div_of_nonneg_right hNum (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hDen

def cubeBudget : ℝ := 9*(3*Real.exp 1)^3

private theorem cubeBudget_nonneg : 0 ≤ cubeBudget := by unfold cubeBudget; positivity

def shape (z h : ℝ) : ℝ := ((z+h)^3+z^3)/h

private theorem relative_shape_bound {X z : ℝ} (hX : 2 ≤ X) (hz : X ≤ z)
    (hzUp : z ≤ (3*Real.exp 1)*X) : shape z (z/X) ≤ cubeBudget*X^3 := by
  have hX0 : 0 < X := by linarith
  have hz0 : 0 ≤ z := by linarith
  have hh0 : 0 ≤ z/X := by positivity
  have hh1 : 1 ≤ z/X := (le_div_iff₀ hX0).2 (by simpa using hz)
  have hh2 : z/X ≤ z := div_le_self hz0 (by linarith)
  unfold shape cubeBudget
  calc
    _ ≤ (z+z/X)^3+z^3 := div_le_self (by positivity) hh1
    _ ≤ (2*z)^3+z^3 := by
      have hbase : z+z/X ≤ 2*z := by linarith
      exact add_le_add (pow_le_pow_left₀ (add_nonneg hz0 hh0) hbase 3) (le_refl (z^3))
    _ = 9*z^3 := by ring
    _ ≤ 9*(((3*Real.exp 1)*X)^3) := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hz0 hzUp 3) (by norm_num)
    _ = _ := by ring

def horizontalWindow {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (x h y k t : ℝ) : ℂ :=
  ∫ σ in (9/20 : ℝ)..2,
    Goldbach.contourLog χ ((σ:ℂ)+(t:ℂ)*I) *
      (GoldbachSmoothing.kernel y k ((σ:ℂ)+(t:ℂ)*I) -
       GoldbachSmoothing.kernel x h ((σ:ℂ)+(t:ℂ)*I))

set_option maxHeartbeats 800000 in
private theorem horizontalWindow_bound_aux {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x h y k A t : ℝ}
    (hx : 2 ≤ x) (hh : 0 < h) (hy : 2 ≤ y) (hk : 0 < k) (hA : 0 ≤ A)
    (ht : 1 ≤ |t|)
    (hLog : ∀ σ ∈ Icc (9/20 : ℝ) 2, ‖Goldbach.contourLog χ ((σ:ℂ)+(t:ℂ)*I)‖ ≤
      A * Goldbach.logHeight q t ^ 2) :
    ‖horizontalWindow χ x h y k t‖ ≤
      (2*A*(24*(q:ℝ))*(shape x h + shape y k))/|t| := by
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have ht0 : 0 < |t| := by linarith
  have hS : 0 ≤ shape x h + shape y k := by unfold shape; positivity
  have hb (σ : ℝ) (hσ : σ ∈ uIoc (9/20:ℝ) 2) :
      ‖Goldbach.contourLog χ ((σ:ℂ)+(t:ℂ)*I) *
        (GoldbachSmoothing.kernel y k ((σ:ℂ)+(t:ℂ)*I) -
         GoldbachSmoothing.kernel x h ((σ:ℂ)+(t:ℂ)*I))‖ ≤
        A*(24*(q:ℝ))*(shape x h+shape y k)/|t| := by
    rw [uIoc_of_le (by norm_num : (9/20:ℝ) ≤ 2)] at hσ
    let z : ℂ := (σ:ℂ)+(t:ℂ)*I
    have hKx : ‖GoldbachSmoothing.kernel x h z‖ ≤ shape x h / |t|^2 := by
      have hD : shape x h / |t|^2 = ((x+h)^3+x^3)/(h*|t|^2) := by
        unfold shape
        field_simp [hh.ne', ht0.ne']
      rw [hD]
      exact norm_horizontal_kernel_le hx hh hσ.2 ht
    have hKy : ‖GoldbachSmoothing.kernel y k z‖ ≤ shape y k / |t|^2 := by
      have hD : shape y k / |t|^2 = ((y+k)^3+y^3)/(k*|t|^2) := by
        unfold shape
        field_simp [hk.ne', ht0.ne']
      rw [hD]
      exact norm_horizontal_kernel_le hy hk hσ.2 ht
    have hK : ‖GoldbachSmoothing.kernel y k z - GoldbachSmoothing.kernel x h z‖ ≤
        (shape x h+shape y k)/|t|^2 := by
      calc
        _ ≤ ‖GoldbachSmoothing.kernel y k z‖ + ‖GoldbachSmoothing.kernel x h z‖ := norm_sub_le _ _
        _ ≤ shape y k / |t|^2 + shape x h / |t|^2 := add_le_add hKy hKx
        _ = _ := by ring
    have hL := (hLog σ ⟨hσ.1.le,hσ.2⟩).trans
      (mul_le_mul_of_nonneg_left (horizontal_log_sq_le hq ht) hA)
    change ‖Goldbach.contourLog χ z * _‖ ≤ _
    rw [norm_mul]
    calc
      _ ≤ (A*(24*(q:ℝ)*|t|))*((shape x h+shape y k)/|t|^2) :=
        mul_le_mul hL hK (norm_nonneg _) (by positivity)
      _ = _ := by field_simp [ht0.ne']
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hb
  change ‖horizontalWindow χ x h y k t‖ ≤ _
  refine hI.trans ?_
  rw [show |(2:ℝ) - 9/20| = 2 - 9/20 by norm_num]
  calc
    _ ≤ (A*(24*(q:ℝ))*(shape x h+shape y k)/|t|)*2 :=
      mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 800000 in
theorem horizontalWindow_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {X x y A t : ℝ} (hX : 2 ≤ X) (hqx : (q:ℝ) ≤ X)
    (hx : X ≤ x) (hxu : x ≤ (3*Real.exp 1)*X)
    (hy : X ≤ y) (hyu : y ≤ (3*Real.exp 1)*X)
    (hA : 0 ≤ A) (ht : X^4 ≤ |t|)
    (hLog : ∀ σ ∈ Icc (9/20 : ℝ) 2, ‖Goldbach.contourLog χ ((σ:ℂ)+(t:ℂ)*I)‖ ≤
      A * Goldbach.logHeight q t ^ 2) :
    ‖horizontalWindow χ x (x/X) y (y/X) t‖ ≤ 96*A*cubeBudget := by
  have hX0 : 0 < X := by linarith
  have hX4 : (1:ℝ) ≤ X^4 := one_le_pow₀ (by linarith)
  have ht0 : 0 < |t| := by linarith
  have hxdiv : 0 < x/X := div_pos (by linarith) hX0
  have hydiv : 0 < y/X := div_pos (by linarith) hX0
  have hAux : ‖horizontalWindow χ x (x/X) y (y/X) t‖ ≤
      (2*A*(24*(q:ℝ))*(shape x (x/X)+shape y (y/X)))/|t| :=
    horizontalWindow_bound_aux χ (x := x) (h := x/X) (y := y) (k := y/X)
      (hX.trans hx) hxdiv (hX.trans hy) hydiv hA (hX4.trans ht) hLog
  have hShape := add_le_add (relative_shape_bound hX hx hxu) (relative_shape_bound hX hy hyu)
  have hx0 := hX0.trans_le hx
  have hy0 := hX0.trans_le hy
  have hS0 : 0 ≤ shape x (x/X) + shape y (y/X) := by unfold shape; positivity
  have hFactor : 2*A*(24*(q:ℝ)) ≤ 2*A*(24*X) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqx (by norm_num)) (by positivity)
  have hNum : (2*A*(24*(q:ℝ)))*(shape x (x/X)+shape y (y/X)) ≤
      (2*A*(24*X))*(cubeBudget*X^3+cubeBudget*X^3) :=
    mul_le_mul hFactor hShape hS0 (by positivity)
  exact hAux.trans ((div_le_iff₀ ht0).2 (calc
    _ ≤ _ := hNum
    _ = 96*A*cubeBudget*X^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (mul_nonneg (by positivity : 0 ≤ 96*A) cubeBudget_nonneg)))

theorem uniform_relative_right_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (X x lo hi : ℝ), 2 ≤ X → X ≤ x → x ≤ (3*Real.exp 1)*X →
      lo ≤ -X^4 → X^4 ≤ hi →
      ‖(∫ t : ℝ, rightIntegrand χ x (x/X) t) -
        ∫ t in lo..hi, rightIntegrand χ x (x/X) t‖ ≤ C := by
  obtain ⟨D,hD,hBound⟩ := uniform_right_tail
  refine ⟨D*cubeBudget, by unfold cubeBudget; positivity, ?_⟩
  intro q _ χ X x lo hi hX hx hxu hlo hhi
  have hX0 : 0 < X := by linarith
  have hh : 0 < x/X := div_pos (by linarith) hX0
  have h := hBound q χ x (x/X) lo hi (X^4) (by linarith) hh (by positivity) hlo hhi
  have h3 : X^3 ≤ X^4 := by
    have h1 : 1 ≤ X := by linarith
    nlinarith [mul_nonneg (pow_nonneg hX0.le 3) (sub_nonneg.mpr h1)]
  calc
    _ ≤ _ := h
    _ = D * shape x (x/X) / X^4 := by
      unfold shape
      field_simp [hh.ne',pow_ne_zero 4 hX0.ne']
    _ ≤ _ := by
      apply (div_le_iff₀ (by positivity : 0 < X^4)).2
      calc
        _ ≤ D*(cubeBudget*X^3) := mul_le_mul_of_nonneg_left (relative_shape_bound hX hx hxu) hD.le
        _ ≤ D*(cubeBudget*X^4) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h3 cubeBudget_nonneg) hD.le
        _ = _ := by ring

end ShortWindowContourTail

end
end ShortWindowContourTailSection

section RelativePerronWindowSection

open Complex

noncomputable section

namespace RelativePerronWindow

private theorem kernel_scale {a x h : ℝ} (ha : 0 < a) (hx : 0 < x) (hh : 0 < h)
    {s : ℂ} (hs : 0 < s.re) :
    GoldbachSmoothing.kernel (a * x) (a * h) s =
      (a : ℂ) ^ s * GoldbachSmoothing.kernel x h s := by
  have haC : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hhC : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
  have hsC : s ≠ 0 := by
    intro hz
    simp [hz] at hs
  have hs1 : s + 1 ≠ 0 := by
    intro hz
    have h := congrArg Complex.re hz
    simp only [add_re, one_re, zero_re] at h
    linarith
  unfold GoldbachSmoothing.kernel
  rw [← mul_add]
  simp only [ofReal_mul]
  rw [mul_cpow_ofReal_nonneg ha.le (by positivity),
    mul_cpow_ofReal_nonneg ha.le hx.le, cpow_add _ _ haC, cpow_one]
  field_simp [haC, hhC, hsC, hs1]

/-- Use the same relative smoothing width at both endpoints. -/
def relativeKernel (τ x : ℝ) (s : ℂ) : ℂ := GoldbachSmoothing.kernel x (x * τ) s

theorem relativeKernel_eq {x τ : ℝ} (hx : 0 < x) (hτ : 0 < τ) {s : ℂ}
    (hs : 0 < s.re) :
    relativeKernel τ x s = (x : ℂ) ^ s * GoldbachSmoothing.kernel 1 τ s := by
  simpa [relativeKernel] using (kernel_scale hx zero_lt_one hτ hs)

theorem relativeKernel_difference {x τ ell : ℝ} (hx : 0 < x) (hτ : 0 < τ)
    {s : ℂ} (hs : 0 < s.re) :
    relativeKernel τ (x * Real.exp ell) s - relativeKernel τ x s =
      (x : ℂ) ^ s * (s * GoldbachSmoothing.kernel 1 τ s) *
        ((Complex.exp (s * (ell : ℂ)) - 1) / s) := by
  have he := Real.exp_pos ell
  have hsC : s ≠ 0 := by
    intro hz
    simp [hz] at hs
  have hepow : ((Real.exp ell : ℝ) : ℂ) ^ s = Complex.exp (s * (ell : ℂ)) := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr he.ne'), ← ofReal_log he.le, Real.log_exp, mul_comm]
  rw [relativeKernel_eq (mul_pos hx he) hτ hs, relativeKernel_eq hx hτ hs,
    ofReal_mul, mul_cpow_ofReal_nonneg hx.le he.le, hepow]
  field_simp [hsC]

/-- The extra factor from relative averaging costs only a bounded multiplier. -/
theorem norm_relative_multiplier_le {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    {s : ℂ} (hs : 0 < s.re) (hs1 : s.re ≤ 1) :
    ‖s * GoldbachSmoothing.kernel 1 τ s‖ ≤ 2 := by
  have hsC : s ≠ 0 := by
    intro hz
    simp [hz] at hs
  rw [norm_mul]
  calc
    _ ≤ ‖s‖ * ((1 + τ) ^ s.re / ‖s‖) := mul_le_mul_of_nonneg_left
      (GoldbachSmoothing.norm_kernel_le zero_lt_one hτ hs) (norm_nonneg _)
    _ = (1 + τ) ^ s.re := by field_simp [norm_ne_zero_iff.mpr hsC]
    _ ≤ (1 + τ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hs1
    _ ≤ 2 := by rw [Real.rpow_one]; linarith

open Finset MeasureTheory Set
open scoped Interval

theorem relativeKernel_analytic {x τ : ℝ} (hx : 0 < x) (hτ : 0 < τ) :
    AnalyticOnNhd ℂ (relativeKernel τ x) {s : ℂ | 0 < s.re} :=
  GoldbachSmoothing.kernel_analytic hx (mul_pos hx hτ)

theorem relativeKernel_pole_difference {x τ ell : ℝ} (hx : 0 < x) (hτ : 0 < τ) :
    relativeKernel τ (x * Real.exp ell) 1 - relativeKernel τ x 1 =
      (((1 + τ / 2) * x * (Real.exp ell - 1) : ℝ) : ℂ) := by
  unfold relativeKernel
  rw [GoldbachSmoothing.kernel_at_one (by positivity), GoldbachSmoothing.kernel_at_one (by positivity)]
  push_cast
  ring

/-- Fix the rectangle and its zeros before choosing the window kernel. -/
theorem exists_common_contour (hGRH : Goldbach.GRH) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        (∀ t : ℝ, ‖Goldbach.contourLog χ (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
          A * Goldbach.logHeight q t) ∧
        ∀ T : ℝ, 1 ≤ T → ∃ lo ∈ Icc (-T-1) (-T), ∃ hi ∈ Icc T (T+1),
          ∃ Z : Finset ℂ,
            (∀ ρ ∈ Z, ρ.re = 1 / 2 ∧ Goldbach.regularizedL χ ρ = 0 ∧ lo < ρ.im ∧ ρ.im < hi) ∧
            (∀ σ ∈ Icc (9 / 20 : ℝ) 2,
              ‖Goldbach.contourLog χ ((σ : ℂ) + (lo : ℂ) * I)‖ ≤ B * Goldbach.logHeight q lo ^ 2) ∧
            (∀ σ ∈ Icc (9 / 20 : ℝ) 2,
              ‖Goldbach.contourLog χ ((σ : ℂ) + (hi : ℂ) * I)‖ ≤ B * Goldbach.logHeight q hi ^ 2) ∧
            ∀ K : ℂ → ℂ, AnalyticOnNhd ℂ K {s : ℂ | 0 < s.re} →
              let J := fun z : ℂ => Goldbach.contourLog χ z * K z
              (∫ t in lo..hi, J (2 + (t : ℂ) * I)) =
                (∫ t in lo..hi, J (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * I)) +
                2 * (Real.pi : ℂ) * (Goldbach.principalFlag χ * K 1 -
                  ∑ ρ ∈ Z, (analyticOrderNatAt (Goldbach.regularizedL χ) ρ : ℂ) * K ρ) +
                I * ((∫ s in (9 / 20 : ℝ)..2, J ((s : ℂ) + (lo : ℂ) * I)) -
                  ∫ s in (9 / 20 : ℝ)..2, J ((s : ℂ) + (hi : ℂ) * I)) := by
  obtain ⟨A, B, hA, hB, hBounds⟩ :=
    Goldbach.dirichlet_contour_bounds hGRH Goldbach.uniform_dirichlet_log_control
  refine ⟨A, B, hA, hB, ?_⟩
  intro q _ χ
  obtain ⟨hLeft, hHeights⟩ := hBounds q χ
  refine ⟨hLeft, ?_⟩
  intro T hT
  obtain ⟨lo, hlo, hloZero, hloBound⟩ := hHeights (-T-1) (Or.inr (by linarith))
  obtain ⟨hi, hhi, hhiZero, hhiBound⟩ := hHeights T (Or.inl hT)
  have hlo' : lo ∈ Icc (-T-1) (-T) := by
    exact ⟨hlo.1, by linarith [hlo.2]⟩
  obtain ⟨Z, hZ, hInside, hReal⟩ :=
    Goldbach.exists_regularizedL_contourZeros χ hGRH lo hi hloZero hhiZero
  refine ⟨lo, hlo', hi, hhi, Z, ?_, hloBound, hhiBound, ?_⟩
  · intro ρ hρ
    exact ⟨Goldbach.regularizedL_zero_line χ hGRH (hReal ρ hρ).1 (hReal ρ hρ).2,
      (hReal ρ hρ).2, (hInside ρ hρ).2.1, (hInside ρ hρ).2.2⟩
  intro K hK
  have hFanalytic : AnalyticOnNhd ℂ (Goldbach.regularizedL χ)
      (Icc (9 / 20 : ℝ) 2 ×ℂ Icc lo hi) :=
    (Goldbach.analytic_regularizedL χ).mono (subset_univ _)
  have hKanalytic : AnalyticOnNhd ℂ K (Icc (9 / 20 : ℝ) 2 ×ℂ Icc lo hi) := by
    apply hK.mono
    intro z hz
    exact (by norm_num : (0 : ℝ) < 9 / 20).trans_le hz.1.1
  have hR := Goldbach.rectBoundaryIntegral_neg_logDeriv_add_pole_mul
    (Goldbach.regularizedL χ) K Z (Goldbach.principalFlag χ)
    (by norm_num : (9 / 20 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)
    (show lo < 0 by linarith [hlo'.2]) (show 0 < hi by linarith [hhi.1])
    hFanalytic hKanalytic
    (fun z hz => ⟨fun hz0 => (hZ z).2 ⟨hz, hz0⟩, fun hs => ((hZ z).1 hs).2⟩)
    (fun z hz => ⟨(hInside z hz).1.1, (hInside z hz).1.2,
      (hInside z hz).2.1, (hInside z hz).2.2⟩)
    (fun z _ => Goldbach.regularizedL_analyticOrder_ne_top χ z)
    (Goldbach.regularizedL_ne_zero_at_one χ)
  simpa only [Goldbach.contourLog, ofReal_ofNat] using Goldbach.right_vertical_integral_of_rect hR

/-- At a real endpoint, smoothing of width h changes at most h + 1 integer terms. -/
theorem real_cutoff_sub_sharp (a : ℕ → ℂ) {x h M : ℝ}
    (hx : 0 ≤ x) (hh : 0 < h) (hM : 0 ≤ M)
    (hA : ∀ n : ℕ, (n : ℝ) ≤ x + h → ‖a n‖ ≤ M) :
    ‖(∑' n, a n * GoldbachSmoothing.cutoff x h n) -
      ∑ n ∈ Finset.range (⌊x⌋₊ + 1), a n‖ ≤ (h+1)*M := by
  let A := ⌊x⌋₊
  let B := ⌊x+h⌋₊
  have hAB : A ≤ B := Nat.floor_mono (le_add_of_nonneg_right hh.le)
  have hxA : (A : ℝ) ≤ x := Nat.floor_le hx
  have hxA' : x < (A : ℝ)+1 := Nat.lt_floor_add_one _
  have hxB : (B : ℝ) ≤ x+h := Nat.floor_le (add_nonneg hx hh.le)
  have hxB' : x+h < (B : ℝ)+1 := Nat.lt_floor_add_one _
  have hfinite : (∑' n, a n*GoldbachSmoothing.cutoff x h n) =
      ∑ n ∈ Finset.range (B+1), a n*GoldbachSmoothing.cutoff x h n := by
    apply tsum_eq_sum
    intro n hn
    have hBn : (B:ℝ)+1 ≤ (n:ℝ) := by
      have hN : B+1 ≤ n := by simpa only [Finset.mem_range, not_lt] using hn
      exact_mod_cast hN
    rw [GoldbachSmoothing.cutoff_eq_zero hh.le (hxB'.le.trans hBn), mul_zero]
  have hfixed : (∑ n ∈ Finset.range (A+1), a n*GoldbachSmoothing.cutoff x h n) =
      ∑ n ∈ Finset.range (A+1), a n := by
    apply Finset.sum_congr rfl
    intro n hn
    have hna : n ≤ A := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hnAR : (n:ℝ) ≤ (A:ℝ) := by exact_mod_cast hna
    rw [GoldbachSmoothing.cutoff_eq_one hh (hnAR.trans hxA), mul_one]
  have hsize : ((Finset.Ico (A+1) (B+1)).card : ℝ) ≤ h+1 := by
    rw [Nat.card_Ico, Nat.add_sub_add_right, Nat.cast_sub hAB]
    linarith
  change ‖(∑' n, a n * GoldbachSmoothing.cutoff x h n) - ∑ n ∈ Finset.range (A+1), a n‖ ≤ _
  rw [hfinite, ← Finset.sum_range_add_sum_Ico _ (Nat.add_le_add_right hAB 1),
    hfixed, add_sub_cancel_left]
  calc
    _ ≤ ∑ n ∈ Finset.Ico (A+1) (B+1), ‖a n*GoldbachSmoothing.cutoff x h n‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Ico (A+1) (B+1), M := by
      apply Finset.sum_le_sum
      intro n hn
      have hnB : n ≤ B := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hn).2
      have hnR : (n:ℝ) ≤ (B:ℝ) := by exact_mod_cast hnB
      rw [norm_mul]
      calc
        _ ≤ ‖a n‖ * 1 := mul_le_mul_of_nonneg_left
          (GoldbachSmoothing.norm_cutoff_le_one x hh n) (norm_nonneg _)
        _ ≤ _ := by simpa only [mul_one] using hA n (hnR.trans hxB)
    _ = ((Finset.Ico (A+1) (B+1)).card : ℝ)*M := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hsize hM

end RelativePerronWindow

end
end RelativePerronWindowSection

section ShortWindowVerticalMeanSection

open MeasureTheory Set FourierTransform
open scoped SchwartzMap FourierTransform ContDiff Interval

noncomputable section

namespace ShortWindowVerticalMean

-- The ordinary-integral Plancherel proof below comes from
-- Conjectures.Goldbach.ShortProgressionsMeanTheta, namespace ShortAP.

private theorem test_fourier_swap {f : ℝ → ℂ} (hf : Integrable f) (g : 𝓢(ℝ, ℂ)) :
    (∫ x, (𝓕 f) x • g x) = ∫ x, f x • (𝓕 g) x := by
  simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner hf g.integrable

private theorem ae_eq_of_schwartz_test {u v : ℝ → ℂ}
    (hu : LocallyIntegrable u volume) (hv : LocallyIntegrable v volume)
    (h : ∀ φ : 𝓢(ℝ, ℂ), (∫ x, φ x * u x) = ∫ x, φ x * v x) :
    u =ᵐ[volume] v := by
  apply ae_eq_of_integral_contDiff_smul_eq hu hv
  intro g hg hgc
  let φ := (hgc.comp_left (show Complex.ofRealCLM 0 = 0 by simp)).toSchwartzMap
    (show ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) by fun_prop)
  simp only [RCLike.real_smul_eq_coe_mul]
  exact h φ

private theorem lp_test (v : Lp ℂ 2 (volume : Measure ℝ)) (φ : 𝓢(ℝ, ℂ)) :
    (∫ x, (𝓕 φ) x • v x) = ∫ x, φ x • (𝓕 v) x := calc
  _ = Lp.toTemperedDistribution v (𝓕 φ) := (Lp.toTemperedDistribution_apply ..).symm
  _ = (𝓕 (Lp.toTemperedDistribution v)) φ := rfl
  _ = Lp.toTemperedDistribution (𝓕 v) φ := by rw [Lp.fourier_toTemperedDistribution_eq]
  _ = _ := Lp.toTemperedDistribution_apply ..

/-- Identify the ordinary Fourier integral with the L² transform by testing
against compactly supported smooth functions. Box functions need not be smooth. -/
private theorem fourier_agrees {f : ℝ → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2) :
    (𝓕 f) =ᵐ[volume] (𝓕 (h₂.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) := by
  let v := h₂.toLp f
  have hc : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ h₁
  apply ae_eq_of_schwartz_test hc.locallyIntegrable
    ((Lp.memLp (𝓕 v)).locallyIntegrable (by norm_num))
  intro φ
  have A := test_fourier_swap (f := f) h₁ φ
  have B := lp_test v φ
  simp only [smul_eq_mul] at A B
  have C : (∫ x : ℝ, f x * (𝓕 φ) x) = ∫ x : ℝ, (𝓕 φ) x * v x := by
    apply integral_congr_ae
    filter_upwards [h₂.coeFn_toLp] with x hx
    change f x * (𝓕 φ) x = (𝓕 φ) x * (h₂.toLp f) x
    rw [hx, mul_comm]
  have D : (∫ x : ℝ, φ x * (𝓕 f) x) = ∫ x : ℝ, (𝓕 f) x * φ x :=
    integral_congr_ae (ae_of_all _ fun x => mul_comm ..)
  exact D.trans (A.trans (C.trans B))

private theorem lp_energy (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫ x, ‖f x‖^2 = ‖f‖^2 := by
  conv_rhs => rw [norm_sq_eq_re_inner (𝕜 := ℂ), MeasureTheory.L2.inner_def,
    ← integral_re (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) f f)]
  exact integral_congr_ae (ae_of_all _ fun x => norm_sq_eq_re_inner (𝕜 := ℂ) (f x))

private theorem box_plancherel {f : ℝ → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2) :
    Integrable (fun ξ => ‖𝓕 f ξ‖^2) ∧ (∫ ξ, ‖𝓕 f ξ‖^2) = ∫ x, ‖f x‖^2 := by
  let v := h₂.toLp f
  have he := fourier_agrees h₁ h₂
  have hae : (fun ξ => ‖𝓕 f ξ‖^2) =ᵐ[volume] (fun ξ => ‖(𝓕 v) ξ‖^2) := by
    filter_upwards [he] with ξ h using congrArg (fun z : ℂ => ‖z‖^2) h
  refine ⟨((Lp.memLp (𝓕 v)).norm.integrable_sq).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, lp_energy, Lp.norm_fourier_eq, ← lp_energy]
  apply integral_congr_ae
  filter_upwards [h₂.coeFn_toLp] with x h using congrArg (fun z : ℂ => ‖z‖^2) h

/-- The vertical-line Fourier integral with angular frequency. -/
def verticalPhase (f : ℝ → ℂ) (u : ℝ) : ℂ :=
  ∫ t : ℝ, Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) * f t

theorem verticalPhase_eq_fourier (f : ℝ → ℂ) (u : ℝ) :
    verticalPhase f u = (𝓕 f) (u / (-(2 * Real.pi))) := by
  unfold verticalPhase
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards [] with t
  have hπ : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hphase : -2 * Real.pi * t * (u / (-(2 * Real.pi))) = t * u := by
    field_simp [hπ, Real.pi_ne_zero]
  simp only [hphase, smul_eq_mul]

theorem line_plancherel {f : ℝ → ℂ} (hf : Integrable f) (hf₂ : MemLp f 2) :
    Integrable (fun u => ‖verticalPhase f u‖ ^ 2) ∧
      (∫ u : ℝ, ‖verticalPhase f u‖ ^ 2) = (2 * Real.pi) * ∫ t : ℝ, ‖f t‖ ^ 2 := by
  let g : ℝ → ℝ := fun y => ‖(𝓕 f) y‖ ^ 2
  obtain ⟨hg, hgI⟩ := box_plancherel hf hf₂
  have hπ : 0 < 2 * Real.pi := by positivity
  have hPhaseEq : (fun u : ℝ => ‖verticalPhase f u‖ ^ 2) =
      fun u => g (u / (-(2 * Real.pi))) := by
    funext u
    exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (verticalPhase_eq_fourier f u)
  rw [hPhaseEq]
  refine ⟨(integrable_comp_div_iff g (neg_ne_zero.mpr hπ.ne')).2 hg, ?_⟩
  calc
    _ = |-(2 * Real.pi)| • (∫ y : ℝ, g y) := Measure.integral_comp_div g _
    _ = (2 * Real.pi) * ∫ y : ℝ, g y := by rw [abs_neg, abs_of_pos hπ, smul_eq_mul]
    _ = _ := congrArg (fun z : ℝ => (2 * Real.pi) * z) hgI

/-- A bound for the vertical side of a Mellin contour on a physical dyadic range. -/
theorem physical_vertical_mean {f : ℝ → ℂ} (hf : Integrable f) (hf₂ : MemLp f 2)
    {X σ : ℝ} (hX : 0 < X) (hσ : 0 ≤ σ) :
    (∫ x in X..3*X, x ^ (2*σ) * ‖verticalPhase f (Real.log x)‖ ^ 2) ≤
      (3*X) ^ (2*σ+1) * (2 * Real.pi) * (∫ t : ℝ, ‖f t‖ ^ 2) := by
  let g (v : ℝ) := ‖verticalPhase f v‖ ^ 2
  let w (x : ℝ) := x⁻¹ * g (Real.log x)
  let A := (3*X) ^ (2*σ+1)
  have hX3 : X ≤ 3*X := by linarith
  have hA : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨hgInt, hgMean⟩ := line_plancherel hf hf₂
  have hwInt : IntegrableOn w (Ioi (0 : ℝ)) := by
    simpa only [w, smul_eq_mul] using (integrableOn_comp_log_Ioi_zero g).2 hgInt
  have hSub : Ioc X (3*X) ⊆ Ioi (0 : ℝ) := fun x hx => hX.trans hx.1
  have hWin : IntervalIntegrable w volume X (3*X) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hX3).2 (hwInt.mono_set hSub)
  have hOrd := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
  have hContPhase : Continuous (verticalPhase f) := by
    rw [show verticalPhase f = (fun u : ℝ => (𝓕 f) (u / (-(2 * Real.pi)))) from
      funext (verticalPhase_eq_fourier f)]
    exact hOrd.comp (by fun_prop)
  have hG : Continuous g := hContPhase.norm.pow 2
  have hLog : ContinuousOn Real.log (Icc X (3*X)) := by
    intro x hx
    exact (Real.continuousAt_log (hX.trans_le hx.1).ne').continuousWithinAt
  have hPow : ContinuousOn (fun x : ℝ => x ^ (2*σ)) (Icc X (3*X)) :=
    continuous_id.continuousOn.rpow_const fun _ _ => Or.inr (by positivity)
  have hWhole := hPow.mul (hG.comp_continuousOn hLog)
  have hDom (x : ℝ) (hx : x ∈ Icc X (3*X)) :
      x ^ (2*σ) * g (Real.log x) ≤ A * w x := by
    have hx0 : 0 < x := hX.trans_le hx.1
    have he : x ^ (2*σ+1) * x⁻¹ = x ^ (2*σ) := by
      rw [Real.rpow_add hx0, Real.rpow_one]
      field_simp [hx0.ne']
    have hb : x ^ (2*σ+1) ≤ A :=
      Real.rpow_le_rpow hx0.le hx.2 (by positivity)
    have hw : 0 ≤ w x := mul_nonneg (inv_nonneg.mpr hx0.le) (sq_nonneg _)
    simpa only [w, ← mul_assoc, he] using mul_le_mul_of_nonneg_right hb hw
  have hWholeMean : (∫ x in X..3*X, w x) ≤ ∫ x in Ioi (0 : ℝ), w x := by
    rw [intervalIntegral.integral_of_le hX3]
    exact setIntegral_mono_set hwInt
      ((ae_restrict_mem measurableSet_Ioi).mono fun x hx =>
        mul_nonneg (inv_nonneg.mpr hx.le) (sq_nonneg _)) hSub.eventuallySubset
  have hWholeLog : (∫ x in Ioi (0 : ℝ), w x) = ∫ v : ℝ, g v := by
    simpa only [w, smul_eq_mul] using integral_comp_log_Ioi_zero g
  calc
    _ ≤ ∫ x in X..3*X, A * w x :=
      intervalIntegral.integral_mono_on hX3
        (hWhole.intervalIntegrable_of_Icc hX3) (hWin.const_mul A) hDom
    _ = A * ∫ x in X..3*X, w x := by rw [intervalIntegral.integral_const_mul]
    _ ≤ A * (∫ x in Ioi (0 : ℝ), w x) := mul_le_mul_of_nonneg_left hWholeMean hA
    _ = _ := by rw [hWholeLog]; change A * (∫ v : ℝ, ‖verticalPhase f v‖ ^ 2) = _; rw [hgMean]; ring

end ShortWindowVerticalMean

end
end ShortWindowVerticalMeanSection

section ShortWindowLogBoundSection

open MeasureTheory

noncomputable section

namespace ShortWindowLogBound

def envelope (v : ℝ) : ℝ := (1 + |v|) ^ (-(3 / 2) : ℝ)

def coefficient (q ell t : ℝ) : ℝ :=
  min ell (1 + |t|)⁻¹ * Real.log (2*q*(2+|t|))

private theorem envelope_integrable : Integrable envelope := by
  unfold envelope
  simpa only [Real.norm_eq_abs] using
    (integrable_one_add_norm (E := ℝ) (r := (3/2 : ℝ)) (μ := volume)
      (by norm_num [Module.finrank_self]))

private theorem weight_le {ell t : ℝ} (he : 0 < ell) :
    min ell (1 + |t|)⁻¹ ≤ 2*ell / (1 + ell*|t|) := by
  have hpos : 0 < 1 + ell*|t| := by positivity
  by_cases h : ell*|t| ≤ 1
  · exact (min_le_left ell _).trans ((le_div_iff₀ hpos).2 (by
      nlinarith [mul_nonneg he.le (sub_nonneg.mpr h)]))
  · refine (min_le_right ell _).trans ?_
    rw [← one_div (1+|t|)]
    exact (div_le_div_iff₀ (by positivity) hpos).2 (by
      nlinarith [lt_of_not_ge h, abs_nonneg t])

private theorem log_nonneg {q : ℝ} (hq : 1 ≤ q) (t : ℝ) :
    0 ≤ Real.log (2*q*(2+|t|)) := by
  apply Real.log_nonneg
  calc
    (1 : ℝ) ≤ 2 * 1 * 2 := by norm_num
    _ ≤ _ := mul_le_mul (by linarith) (by linarith [abs_nonneg t]) (by norm_num) (by linarith)

private theorem log_scale_lower {q ell : ℝ} (hq : 1 ≤ q) (he : 0 < ell)
    (he1 : ell ≤ 1) : 1 ≤ Real.log (4*q/ell) := by
  have h₄ : (1 : ℝ) ≤ Real.log 4 := by
    have h := Real.one_sub_inv_le_log_of_pos (show 0 < (2:ℝ) by norm_num)
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    norm_num at h
    linarith
  apply h₄.trans
  apply Real.log_le_log (by norm_num)
  exact (le_div_iff₀ he).2 (by linarith)

private theorem coefficient_sq_le {q ell : ℝ} (hq : 1 ≤ q)
    (he : 0 < ell) (he1 : ell ≤ 1) (t : ℝ) :
    coefficient q ell t ^ 2 ≤
      (100 * ell ^ 2 * Real.log (4*q/ell) ^ 2) * envelope (ell*t) := by
  let y := 1 + ell * |t|
  let L := Real.log (4*q/ell)
  have hL : 1 ≤ L := log_scale_lower hq he he1
  have hL0 : 0 ≤ L := by linarith
  have hq0 : 0 ≤ q := by linarith
  have hy : 1 ≤ y := by
    dsimp [y]
    linarith [mul_nonneg he.le (abs_nonneg t)]
  have hy0 : 0 < y := by linarith
  have hlogy : 0 ≤ Real.log y := Real.log_nonneg hy
  have harg : 2*q*(2+|t|) ≤ (4*q/ell)*y := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ he).2
    have he₀ : ell*(2+|t|) ≤ 2*y := by
      dsimp [y]
      nlinarith [mul_nonneg he.le (abs_nonneg t)]
    nlinarith [mul_le_mul_of_nonneg_left he₀ (show 0 ≤ 2*q by positivity)]
  have hlog : Real.log (2*q*(2+|t|)) ≤ L + Real.log y := by
    have h := Real.log_le_log (by positivity : 0 < 2*q*(2+|t|)) harg
    rw [Real.log_mul (by positivity) hy0.ne'] at h
    exact h
  have hrpow : 1 ≤ y ^ (1/4 : ℝ) := Real.one_le_rpow hy (by norm_num)
  have hlt : Real.log y ≤ 4 * y ^ (1/4 : ℝ) := by
    have hv := Real.log_le_rpow_div hy0.le (show (0 : ℝ) < 1/4 by norm_num)
    norm_num [div_eq_mul_inv] at hv
    linarith
  have hlogB : Real.log (2*q*(2+|t|)) ≤ 5*L*y ^ (1/4 : ℝ) := by
    calc
      _ ≤ L + Real.log y := hlog
      _ ≤ L * (1 + Real.log y) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hL) hlogy]
      _ ≤ L * (5*y ^ (1/4 : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hL0
      _ = _ := by ring
  have hw : min ell ((1+|t|)⁻¹) ≤ 2*ell/y := weight_le he
  have hMul : coefficient q ell t ≤ (2*ell/y) * (5*L*y ^ (1/4 : ℝ)) := by
    unfold coefficient
    exact mul_le_mul hw hlogB (log_nonneg hq t) (by positivity)
  have hCoeff : 0 ≤ coefficient q ell t := by
    unfold coefficient
    exact mul_nonneg (le_min he.le (by positivity)) (log_nonneg hq t)
  have hbase : ((2*ell/y) * (5*L*y ^ (1/4 : ℝ))) =
      (10 * ell * L) * y ^ (-(3/4) : ℝ) := by
    rw [show (-(3/4) : ℝ) = 1/4 - 1 by norm_num, Real.rpow_sub hy0, Real.rpow_one]
    ring
  have hpow : (y ^ (-(3/4) : ℝ)) ^ (2 : ℕ) = y ^ (-(3/2) : ℝ) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hy0.le]
    norm_num
  have hsq : coefficient q ell t ^ 2 ≤ ((2*ell/y) * (5*L*y ^ (1/4 : ℝ))) ^ 2 := by
    gcongr
  calc
    _ ≤ _ := hsq
    _ = _ := by
      rw [hbase, mul_pow, hpow]
      simp only [envelope, abs_mul, abs_of_pos he]
      change (10*ell*L)^2 * y^(-(3/2):ℝ) = (100*ell^2*L^2) * y^(-(3/2):ℝ)
      ring

theorem coefficient_square_integrable {q ell : ℝ} (hq : 1 ≤ q)
    (he : 0 < ell) (he1 : ell ≤ 1) : Integrable (fun t : ℝ => coefficient q ell t ^ 2) := by
  have hEnv : Integrable (fun t => envelope (ell * t)) :=
    (integrable_comp_mul_left_iff envelope he.ne').2 envelope_integrable
  refine (hEnv.const_mul (100 * ell ^ 2 * Real.log (4*q/ell) ^ 2)).mono' ?_ ?_
  · unfold coefficient
    fun_prop
  · exact Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact coefficient_sq_le hq he he1 t

/-- The uniform integral estimate for a window coefficient times the log derivative bound. -/
theorem coefficient_integral_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (q ell : ℝ), 1 ≤ q → 0 < ell → ell ≤ 1 →
      (∫ t : ℝ, coefficient q ell t ^ 2) ≤ C * ell * Real.log (4*q/ell) ^ 2 := by
  let I₀ := ∫ v : ℝ, envelope v
  have hI₀ : 0 ≤ I₀ := integral_nonneg (by intro v; unfold envelope; positivity)
  refine ⟨100*I₀+1, by linarith, ?_⟩
  intro q ell hq he he1
  let K := 100 * ell ^ 2 * Real.log (4*q/ell) ^ 2
  have hEnv : Integrable (fun t => envelope (ell * t)) :=
    (integrable_comp_mul_left_iff envelope he.ne').2 envelope_integrable
  have hB := integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun t => sq_nonneg (coefficient q ell t))
    (hEnv.const_mul K)
    (Filter.Eventually.of_forall (coefficient_sq_le hq he he1))
  rw [integral_const_mul, Measure.integral_comp_mul_left, smul_eq_mul, abs_inv, abs_of_pos he] at hB
  change (∫ t : ℝ, coefficient q ell t ^ 2) ≤ _ 
  refine hB.trans ?_
  change K * (ell⁻¹ * I₀) ≤ (100*I₀+1)*ell*Real.log (4*q/ell) ^ 2
  dsimp only [K]
  have heq : (100 * ell ^ 2 * Real.log (4*q/ell) ^ 2) * (ell⁻¹ * I₀) =
      (100*I₀)*ell*Real.log (4*q/ell) ^ 2 := by
    field_simp [he.ne']
  rw [heq]
  gcongr
  linarith

end ShortWindowLogBound

end
end ShortWindowLogBoundSection

section ShortWindowZeroKernelSection

open Finset

noncomputable section

namespace ShortWindowZeroKernel

def kernel (x : ℝ) : ℝ := 1 / (1 + x ^ 2)

private theorem tail_term (k : ℕ) :
    kernel ((k : ℝ) + 1) ≤
      2 * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := by
  have ha : 0 < (k : ℝ) + 1 := by positivity
  have hb : 0 < (k : ℝ) + 2 := by positivity
  have hc : 0 < 1 + ((k : ℝ) + 1) ^ 2 := by positivity
  have he : 2 * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
      2 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
    field_simp
    ring
  unfold kernel
  rw [he]
  exact (div_le_div_iff₀ hc (mul_pos ha hb)).2 (by
    nlinarith [sq_nonneg (k : ℝ), Nat.cast_nonneg (α := ℝ) k])

private theorem telescope (N : ℕ) :
    (∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2))) =
      1 - 1 / ((N : ℝ) + 1) := by
  induction N with
  | zero => norm_num
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ]
      ring

private theorem kernel_sum_range (N : ℕ) :
    (∑ k ∈ Finset.range N, kernel k) ≤ 3 := by
  cases N with
  | zero => norm_num
  | succ n =>
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_succ]
      have ht : (∑ k ∈ Finset.range n, kernel ((k : ℝ) + 1)) ≤
          2 * (∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2))) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun k _ => tail_term k
      rw [telescope] at ht
      norm_num [kernel] at ht ⊢
      have h : 0 ≤ ((n : ℝ) + 1)⁻¹ := by positivity
      linarith

private def bin (x : ℝ) := ⌊|x|⌋₊

private theorem kernel_le_bin (x : ℝ) : kernel x ≤ kernel (bin x) := by
  have ha : (bin x : ℝ) ≤ |x| := Nat.floor_le (abs_nonneg x)
  have hb : (0 : ℝ) ≤ bin x := Nat.cast_nonneg _
  unfold kernel
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [sq_abs x, mul_nonneg (sub_nonneg.mpr ha) (add_nonneg (abs_nonneg x) hb)]

theorem row_sum_le {ι : Type*} (Z : Finset ι) (γ : ι → ℝ) (x B : ℝ) (hB : 0 ≤ B)
    (hCount : ∀ t : ℝ, (((Z.filter fun i => |γ i - t| ≤ 1).card : ℕ) : ℝ) ≤ B) :
    (∑ i ∈ Z, kernel (γ i - x)) ≤ 6 * B := by
  classical
  let P : ι → ℕ := fun i => bin (γ i - x)
  have hBin : ∀ k : ℕ, ((Z.filter fun i => P i = k).card : ℝ) ≤ 2 * B := by
    intro k
    let A := Z.filter fun i => |γ i - (x + (k : ℝ))| ≤ 1
    let C := Z.filter fun i => |γ i - (x - (k : ℝ))| ≤ 1
    have hsub : Z.filter (fun i => P i = k) ⊆ A ∪ C := by
      classical
      intro i hi
      obtain ⟨hiZ, hk⟩ := Finset.mem_filter.mp hi
      have hk' : ⌊|γ i - x|⌋₊ = k := hk
      have hlo := Nat.floor_le (abs_nonneg (γ i - x))
      have hhi := Nat.lt_floor_add_one (γ i - x |> abs)
      rw [hk'] at hlo hhi
      rw [Finset.mem_union]
      by_cases hpos : 0 ≤ γ i - x
      · left
        refine Finset.mem_filter.mpr ⟨hiZ, abs_le.mpr ?_⟩
        rw [abs_of_nonneg hpos] at hlo hhi
        exact ⟨by linarith, by linarith⟩
      · right
        refine Finset.mem_filter.mpr ⟨hiZ, abs_le.mpr ?_⟩
        rw [abs_of_neg (lt_of_not_ge hpos)] at hlo hhi
        exact ⟨by linarith, by linarith⟩
    have h1 : ((Z.filter fun i => P i = k).card : ℝ) ≤ ((A ∪ C).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have h2 : ((A ∪ C).card : ℝ) ≤ (A.card : ℝ) + (C.card : ℝ) := by
      exact_mod_cast Finset.card_union_le A C
    linarith [hCount (x + (k : ℝ)), hCount (x - (k : ℝ))]
  let M := (Z.image P).sup id + 1
  have hsub : Z.image P ⊆ Finset.range M := by
    intro k hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  have hSum : (∑ k ∈ Z.image P, kernel k) ≤ 3 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => by
      unfold kernel
      positivity)).trans (kernel_sum_range M)
  calc
    _ ≤ ∑ i ∈ Z, kernel (P i) := Finset.sum_le_sum fun i _ => kernel_le_bin (γ i - x)
    _ = ∑ k ∈ Z.image P, ((Z.filter fun i => P i = k).card : ℝ) * kernel k := by
      rw [← Finset.sum_fiberwise_of_maps_to' (fun i hi => Finset.mem_image_of_mem P hi)
        (fun k => kernel k)]
      simp [nsmul_eq_mul]
    _ ≤ ∑ k ∈ Z.image P, (2 * B) * kernel k := by
      exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hBin k) (by
        unfold kernel
        positivity)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      nlinarith [mul_le_mul_of_nonneg_left hSum (show 0 ≤ 2 * B by positivity)]

/-- Bound the square-decay pair sum using a zero count on unit neighborhoods. -/
theorem pair_sum_le {ι : Type*} (Z : Finset ι) (γ : ι → ℝ) (c : ι → ℂ) (B : ℝ)
    (hB : 0 ≤ B)
    (hCount : ∀ t : ℝ, ((Z.filter fun i => |γ i - t| ≤ 1).card : ℝ) ≤ B) :
    (∑ i ∈ Z, ∑ j ∈ Z, ‖c i‖ * ‖c j‖ * kernel (γ j - γ i)) ≤
      (6 * B) * (∑ i ∈ Z, ‖c i‖ ^ 2) := by
  have hsym : ∀ i j, kernel (γ j - γ i) = kernel (γ i - γ j) := by
    intro i j
    unfold kernel
    ring_nf
  refine (OAI.Problem337.VaughanBilinear.symmetric_weighted_sum_le Z (fun i => ‖c i‖)
    (fun i j => kernel (γ j - γ i)) (fun i _ j _ => by unfold kernel; positivity)
    (fun i _ j _ => hsym i j)).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_comm (6 * B)]
  exact mul_le_mul_of_nonneg_left (row_sum_le Z γ (γ i) B hB hCount) (sq_nonneg _)

open MeasureTheory
open scoped Interval

/-- The difference of the two endpoint factors of a zero at logarithmic width `ell`. -/
def windowCoefficient (ell : ℝ) (ρ : ℂ) : ℂ :=
  (Complex.exp (ρ * (ell : ℂ)) - 1) / ρ

theorem windowCoefficient_bound {ell : ℝ} (hell0 : 0 ≤ ell) (hell1 : ell ≤ 1)
    {ρ : ℂ} (hline : ρ.re = 1 / 2) :
    ‖windowCoefficient ell ρ‖ ≤ Real.exp (1 / 2) * ell ∧
      ‖windowCoefficient ell ρ‖ ≤ 3 * (Real.exp (1 / 2) + 1) / (1 + |ρ.im|) := by
  have hρ : ρ ≠ 0 := by
    intro h
    rw [h] at hline
    norm_num at hline
  have exp_bound (t : ℝ) (ht : t ≤ 1) :
      ‖Complex.exp (ρ * (t : ℂ))‖ ≤ Real.exp (1 / 2) := by
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, hline]
    exact Real.exp_le_exp.mpr (by linarith)
  constructor
  · have hint : (∫ t in (0 : ℝ)..ell, Complex.exp (ρ * (t : ℂ))) =
        windowCoefficient ell ρ := by
      rw [integral_exp_mul_complex hρ]
      simp [windowCoefficient]
    rw [← hint]
    simpa [abs_of_nonneg hell0] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := ell) (C := Real.exp (1 / 2))
        (f := fun t => Complex.exp (ρ * (t : ℂ))) (fun t ht => by
          rw [Set.uIoc_of_le hell0] at ht
          exact exp_bound t (ht.2.trans hell1)))
  · have hRe : (1 / 2 : ℝ) ≤ ‖ρ‖ := by simpa [hline] using Complex.re_le_norm ρ
    have hIm := Complex.abs_im_le_norm ρ
    have hscale : 1 + |ρ.im| ≤ 3 * ‖ρ‖ := by linarith
    unfold windowCoefficient
    rw [norm_div]
    calc
      _ ≤ (Real.exp (1 / 2) + 1) / ‖ρ‖ := by
        apply div_le_div_of_nonneg_right _ (norm_nonneg _)
        exact (norm_sub_le _ _).trans (by simpa using exp_bound ell hell1)
      _ ≤ 3 * (Real.exp (1 / 2) + 1) / (1 + |ρ.im|) := by
        apply (div_le_div_iff₀ (norm_pos_iff.mpr hρ) (by positivity)).2
        calc
          _ ≤ (Real.exp (1 / 2) + 1) * (3 * ‖ρ‖) :=
            mul_le_mul_of_nonneg_left hscale (by positivity)
          _ = _ := by ring

end ShortWindowZeroKernel

end
end ShortWindowZeroKernelSection

section ShortWindowSpectralMeanSection

open Finset MeasureTheory Complex
open scoped Interval ComplexConjugate

noncomputable section

namespace ShortWindowSpectralMean

private def oscillation (a t : ℝ) : ℂ :=
  Complex.exp (I * (a : ℂ) * (t : ℂ))

private theorem conj_oscillation (a t : ℝ) :
    conj (oscillation a t) = oscillation (-a) t := by
  unfold oscillation
  rw [← exp_conj]
  simp [map_mul, neg_mul, mul_neg]

private theorem oscillation_mul (a b t : ℝ) :
    oscillation a t * oscillation b t = oscillation (a + b) t := by
  unfold oscillation
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

def spectralSum {ι : Type*} (Z : Finset ι) (γ : ι → ℝ) (c : ι → ℂ) (t : ℝ) : ℂ :=
  ∑ i ∈ Z, c i * oscillation (γ i) t

private def gaussianTerm (a t : ℝ) : ℂ :=
  oscillation a t * Complex.exp (-((t : ℂ) ^ 2))

def gaussianMass : ℝ := ‖((Real.pi : ℂ) ^ (1 / 2 : ℂ))‖

private theorem gaussianTerm_integrable (a : ℝ) : Integrable (gaussianTerm a) := by
  convert integrable_cexp_quadratic (b := 1) (by norm_num) (I * (a : ℂ)) 0 using 1
  funext t
  simp [gaussianTerm, oscillation, ← Complex.exp_add, add_comm]

private theorem gaussianTerm_integral_norm (a : ℝ) :
    ‖∫ t : ℝ, gaussianTerm a t‖ = gaussianMass * Real.exp (-(a ^ 2) / 4) := by
  have h : (∫ t : ℝ, gaussianTerm a t) =
      ((Real.pi : ℂ) ^ (1 / 2 : ℂ)) * Complex.exp (-((a : ℂ) ^ 2) / 4) := by
    simpa [gaussianTerm, oscillation] using
      (fourierIntegral_gaussian (b := 1) (by norm_num) (a : ℂ))
  have hexp : -((a : ℂ) ^ 2) / (4 : ℂ) = ((-(a ^ 2) / 4 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h, hexp, norm_mul, Complex.norm_exp, Complex.ofReal_re]
  rfl

private theorem gaussian_le_kernel (a : ℝ) :
    Real.exp (-(a ^ 2) / 4) ≤ 4 * ShortWindowZeroKernel.kernel (-a) := by
  have h : 1 + a ^ 2 ≤ 4 * Real.exp (a ^ 2 / 4) := by
    linarith [Real.add_one_le_exp (a ^ 2 / 4)]
  rw [show -(a ^ 2) / 4 = -(a ^ 2 / 4) by ring, Real.exp_neg]
  unfold ShortWindowZeroKernel.kernel
  rw [neg_sq, mul_one_div]
  rw [← one_div (Real.exp (a ^ 2 / 4))]
  exact (div_le_div_iff₀ (Real.exp_pos _) (by positivity)).2 (by simpa using h)

private def pairTerm {ι : Type*} (γ : ι → ℝ) (c : ι → ℂ) (i j : ι) (t : ℝ) : ℂ :=
  (c i * conj (c j)) * gaussianTerm (γ i - γ j) t

private def energy {ι : Type*} (Z : Finset ι) (γ : ι → ℝ) (c : ι → ℂ) (t : ℝ) : ℝ :=
  Real.exp (-(t ^ 2)) * ‖spectralSum Z γ c t‖ ^ 2

private theorem energy_expansion {ι : Type*} (Z : Finset ι) (γ : ι → ℝ) (c : ι → ℂ) (t : ℝ) :
    (energy Z γ c t : ℂ) = ∑ i ∈ Z, ∑ j ∈ Z, pairTerm γ c i j t := by
  have hSquare :
      spectralSum Z γ c t * conj (spectralSum Z γ c t) =
        ∑ i ∈ Z, ∑ j ∈ Z, (c i * conj (c j)) * oscillation (γ i - γ j) t := by
    rw [spectralSum, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [map_mul, conj_oscillation, sub_eq_add_neg, ← oscillation_mul]
    ring
  have hGauss : ((Real.exp (-(t ^ 2))) : ℂ) = Complex.exp (-((t : ℂ) ^ 2)) := by
    rw [Complex.ofReal_exp]
    push_cast
    rfl
  unfold energy
  rw [Complex.ofReal_mul, hGauss, Complex.ofReal_pow, ← Complex.mul_conj', hSquare]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  unfold pairTerm gaussianTerm
  ring

private theorem pairTerm_integrable {ι : Type*} (γ : ι → ℝ) (c : ι → ℂ) (i j : ι) :
    Integrable (pairTerm γ c i j) :=
  (gaussianTerm_integrable (γ i - γ j)).const_mul _

private theorem energy_integrable {ι : Type*} (Z : Finset ι) (γ : ι → ℝ) (c : ι → ℂ) :
    Integrable (energy Z γ c) := by
  have h : Integrable (fun t : ℝ => ∑ i ∈ Z, ∑ j ∈ Z, pairTerm γ c i j t) :=
    integrable_finsetSum Z fun i hi =>
      integrable_finsetSum Z fun j hj => pairTerm_integrable γ c i j
  have h' : Integrable (fun t : ℝ => (energy Z γ c t : ℂ)) := by
    simpa only [energy_expansion] using h
  have hr := Complex.reCLM.integrable_comp h'
  simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using hr

private theorem energy_integral_bound {ι : Type*} (Z : Finset ι) (γ : ι → ℝ) (c : ι → ℂ)
    (B : ℝ) (hB : 0 ≤ B)
    (hCount : ∀ t : ℝ, ((Z.filter fun i => |γ i - t| ≤ 1).card : ℝ) ≤ B) :
    (∫ t : ℝ, energy Z γ c t) ≤
      (24 * gaussianMass * B) * (∑ i ∈ Z, ‖c i‖ ^ 2) := by
  have hInt : (∫ t : ℝ, (energy Z γ c t : ℂ)) =
      ∑ i ∈ Z, ∑ j ∈ Z, (c i * conj (c j)) * ∫ t : ℝ, gaussianTerm (γ i - γ j) t := by
    simp_rw [energy_expansion]
    rw [integral_finsetSum Z (fun i hi => integrable_finsetSum Z
      (fun j hj => pairTerm_integrable γ c i j))]
    apply Finset.sum_congr rfl
    intro i hi
    rw [integral_finsetSum Z (fun j hj => pairTerm_integrable γ c i j)]
    apply Finset.sum_congr rfl
    intro j hj
    exact integral_const_mul _ _
  have hreal : (∫ t : ℝ, energy Z γ c t) = ‖∫ t : ℝ, (energy Z γ c t : ℂ)‖ := by
    have hcast : (∫ t : ℝ, (energy Z γ c t : ℂ)) =
        Complex.ofReal (∫ t : ℝ, energy Z γ c t) := integral_complex_ofReal
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    exact integral_nonneg (fun t => by unfold energy; positivity)
  rw [hreal, hInt]
  calc
    _ ≤ ∑ i ∈ Z, ∑ j ∈ Z, ‖(c i * conj (c j)) * ∫ t : ℝ, gaussianTerm (γ i - γ j) t‖ := by
      apply le_trans (norm_sum_le _ _)
      apply Finset.sum_le_sum
      intro i hi
      exact norm_sum_le _ _
    _ ≤ ∑ i ∈ Z, ∑ j ∈ Z, (4 * gaussianMass) *
        (‖c i‖ * ‖c j‖ * ShortWindowZeroKernel.kernel (γ j - γ i)) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_mul, norm_mul, Complex.norm_conj, gaussianTerm_integral_norm]
      have h := gaussian_le_kernel (γ i - γ j)
      rw [neg_sub] at h
      calc
        _ ≤ ‖c i‖ * ‖c j‖ * (gaussianMass * (4 * ShortWindowZeroKernel.kernel (γ j - γ i))) := by
          gcongr
          exact norm_nonneg _
        _ = _ := by ring
    _ ≤ _ := by
      simp only [← Finset.mul_sum]
      have h := mul_le_mul_of_nonneg_left
        (ShortWindowZeroKernel.pair_sum_le Z γ c B hB hCount)
        (show 0 ≤ 4 * gaussianMass by unfold gaussianMass; positivity)
      exact h.trans (by
        ring_nf
        exact le_rfl)

theorem interval_mean_square_le {ι : Type*} (Z : Finset ι) (γ : ι → ℝ) (c : ι → ℂ)
    (B L : ℝ) (hB : 0 ≤ B) (hL : 0 ≤ L) (hL1 : L ≤ 1)
    (hCount : ∀ t : ℝ, ((Z.filter fun i => |γ i - t| ≤ 1).card : ℝ) ≤ B) :
    (∫ t in (0 : ℝ)..L, ‖spectralSum Z γ c t‖ ^ 2) ≤
      (Real.exp 1 * (24 * gaussianMass * B)) * (∑ i ∈ Z, ‖c i‖ ^ 2) := by
  have hEnergy := energy_integrable Z γ c
  have hSpec : Continuous (fun t => ‖spectralSum Z γ c t‖ ^ 2) := by
    unfold spectralSum oscillation
    fun_prop
  calc
    _ ≤ ∫ t in (0 : ℝ)..L, Real.exp 1 * energy Z γ c t := by
      apply intervalIntegral.integral_mono_on hL (hSpec.intervalIntegrable 0 L)
        (hEnergy.const_mul (Real.exp 1)).intervalIntegrable
      intro t ht
      have hp : Real.exp 0 ≤ Real.exp (1 - t ^ 2) := by
        apply Real.exp_le_exp.mpr
        simpa using (show 0 ≤ 1 - t ^ 2 from by
          have ht1 := ht.2.trans hL1
          nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht1)])
      unfold energy
      rw [← mul_assoc, ← Real.exp_add]
      exact le_mul_of_one_le_left (sq_nonneg _) (by simpa [sub_eq_add_neg] using hp)
    _ ≤ ∫ t : ℝ, Real.exp 1 * energy Z γ c t := by
      rw [intervalIntegral.integral_of_le hL]
      exact setIntegral_le_integral (hEnergy.const_mul _) (Filter.Eventually.of_forall fun t => by
        unfold energy
        positivity)
    _ ≤ _ := by
      rw [integral_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (energy_integral_bound Z γ c B hB hCount)
        (Real.exp_pos _).le

end ShortWindowSpectralMean

end
end ShortWindowSpectralMeanSection

section ShortWindowCriticalMeanSection

open Finset MeasureTheory
open scoped Interval

noncomputable section

namespace ShortWindowCriticalMean

open ShortWindowZeroKernel

private theorem scaled_count_le {ι : Type*} (Z : Finset ι) (γ : ι → ℝ) {B ell : ℝ}
    (he : 0 < ell) (he1 : ell ≤ 1) (hB : 0 ≤ B)
    (hCount : ∀ t : ℝ, ((Z.filter fun i => |γ i-t| ≤ 1).card : ℝ) ≤ B) (x : ℝ) :
    ((Z.filter fun i => |ell*γ i-x| ≤ 1).card : ℝ) ≤ 3*B/ell := by
  classical
  let a := (x-1)/ell
  let N := ⌊2/ell⌋₊
  let bins (j : ℕ) := Z.filter fun i => |γ i-(a+j)| ≤ 1
  have hSub : Z.filter (fun i => |ell*γ i-x| ≤ 1) ⊆ (Finset.range (N+1)).biUnion bins := by
    intro i hi
    obtain ⟨hiZ, hdist⟩ := Finset.mem_filter.mp hi
    obtain ⟨hlo, hhi⟩ := abs_le.mp hdist
    have heq : ell*a = x-1 := by dsimp [a]; field_simp [he.ne']
    have hlow : 0 ≤ γ i - a := by
      apply nonneg_of_mul_nonneg_left _ he
      rw [mul_comm, mul_sub, heq]
      linarith
    have hup : γ i - a ≤ 2/ell := by
      apply (le_div_iff₀ he).2
      rw [mul_comm, mul_sub, heq]
      linarith
    let j := ⌊γ i - a⌋₊
    have hj : j ≤ N := Nat.floor_mono hup
    have hj₀ := Nat.floor_le hlow
    have hj₁ := Nat.lt_floor_add_one (γ i-a)
    apply Finset.mem_biUnion.mpr
    refine ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), ?_⟩
    have hdist' : |γ i - (a + (j:ℝ))| ≤ 1 := by
      rw [abs_of_nonneg (by dsimp [j]; linarith [hj₀])]
      dsimp [j]
      linarith
    exact Finset.mem_filter.mpr ⟨hiZ, hdist'⟩
  have hCount' : ((Z.filter fun i => |ell*γ i-x| ≤ 1).card : ℝ) ≤
      ∑ j ∈ Finset.range (N+1), ((bins j).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hSub).trans Finset.card_biUnion_le
  have hN : (N : ℝ) ≤ 2/ell := Nat.floor_le (by positivity)
  have hN' : (N : ℝ) + 1 ≤ 3/ell := by
    calc
      _ ≤ 2/ell+1 := by linarith
      _ ≤ _ := by
        have hEq : 2/ell+1 = (2+ell)/ell := by field_simp [he.ne']
        rw [hEq]
        exact div_le_div_of_nonneg_right (by linarith) he.le
  calc
    _ ≤ _ := hCount'
    _ ≤ ∑ j ∈ Finset.range (N+1), B := Finset.sum_le_sum fun j _ => hCount (a+j)
    _ = ((N : ℝ) + 1) * B := by simp [nsmul_eq_mul]
    _ ≤ (3/ell)*B := mul_le_mul_of_nonneg_right hN' hB
    _ = _ := by ring

private theorem square_weight_le {ell : ℝ} (he : 0 < ell) (t : ℝ) :
    min ell (1+|t|)⁻¹ ^ 2 ≤ (2 * ell^2) * kernel (ell*t) := by
  have hlt : 0 ≤ ell * |t| := by positivity
  have hN : (ell*t)^2 = (ell*|t|)^2 := by rw [mul_pow, mul_pow, sq_abs]
  have hmin : 0 ≤ min ell (1+|t|)⁻¹ := le_min he.le (by positivity)
  have hd : 0 < 1+(ell*|t|)^2 := by positivity
  unfold kernel
  rw [hN, mul_one_div]
  by_cases h : ell*|t| ≤ 1
  · have hs : (ell*|t|)^2 ≤ 1 := by
      simpa using (sq_le_sq₀ hlt (by norm_num : (0:ℝ) ≤ 1)).2 h
    refine (show (min ell (1+|t|)⁻¹)^2 ≤ ell^2 by
      exact (sq_le_sq₀ hmin he.le).2 (min_le_left _ _)).trans ?_
    apply (le_div_iff₀ hd).2
    nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg ell)]
  · have hs : 1 ≤ (ell*|t|)^2 := by
      simpa using (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1) hlt).2 (le_of_not_ge h)
    have ht : ell*|t| ≤ ell*(1+|t|) := mul_le_mul_of_nonneg_left (by linarith) he.le
    have hS : (ell*|t|)^2 ≤ (ell*(1+|t|))^2 :=
      (sq_le_sq₀ hlt (by positivity)).2 ht
    refine (show (min ell (1+|t|)⁻¹)^2 ≤ ((1+|t|)⁻¹)^2 by
      exact (sq_le_sq₀ hmin (by positivity)).2 (min_le_right _ _)).trans ?_
    rw [inv_pow, ← one_div]
    apply (div_le_div_iff₀ (by positivity) hd).2
    rw [one_mul]
    rw [mul_pow] at hS
    nlinarith

/-- Squared short-window weights have total mass proportional to the width. -/
theorem square_weights_sum_le {ι : Type*} (Z : Finset ι) (γ : ι → ℝ)
    {B ell : ℝ} (he : 0 < ell) (he1 : ell ≤ 1) (hB : 0 ≤ B)
    (hCount : ∀ t : ℝ, ((Z.filter fun i => |γ i-t| ≤ 1).card : ℝ) ≤ B) :
    (∑ i ∈ Z, (min ell (1+|γ i|)⁻¹)^2) ≤ 36*B*ell := by
  have hs := row_sum_le Z (fun i => ell*γ i) 0 (3*B/ell)
    (by positivity) (scaled_count_le Z γ he he1 hB hCount)
  simp only [sub_zero] at hs
  calc
    _ ≤ ∑ i ∈ Z, (2*ell^2)*kernel (ell*γ i) :=
      Finset.sum_le_sum fun i _ => square_weight_le he (γ i)
    _ = (2*ell^2)*∑ i ∈ Z, kernel (ell*γ i) := by rw [Finset.mul_sum]
    _ ≤ (2*ell^2)*(6*(3*B/ell)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by
      field_simp [he.ne']
      ring

private theorem norm_window_le {ell : ℝ} (he : 0 ≤ ell) (he1 : ell ≤ 1)
    {ρ : ℂ} (hr : ρ.re = 1 / 2) :
    ‖windowCoefficient ell ρ‖ ≤
      (3*(Real.exp (1 / 2) + 1)) * min ell (1+|ρ.im|)⁻¹ := by
  obtain ⟨hSmall, hLarge⟩ := windowCoefficient_bound he he1 hr
  by_cases h : ell ≤ (1+|ρ.im|)⁻¹
  · rw [min_eq_left h]
    exact hSmall.trans (mul_le_mul_of_nonneg_right (by
      nlinarith [Real.exp_pos (1 / 2)]) he)
  · rw [min_eq_right (le_of_not_ge h), ← div_eq_mul_inv]
    exact hLarge

/-- The finite critical-line part has a mean square saving linear in the window width.
The factors `d` include bounded normalization and arbitrary changes of log origin. -/
theorem critical_window_mean {ι : Type*} (Z : Finset ι) (ρ : ι → ℂ) (d : ι → ℂ)
    {B ell L : ℝ} (he : 0 < ell) (he1 : ell ≤ 1) (hL : 0 ≤ L) (hL1 : L ≤ 1)
    (hB : 0 ≤ B) (hLine : ∀ i ∈ Z, (ρ i).re = 1 / 2)
    (hD : ∀ i ∈ Z, ‖d i‖ ≤ 2)
    (hCount : ∀ t : ℝ, ((Z.filter fun i => |(ρ i).im-t| ≤ 1).card : ℝ) ≤ B) :
    (∫ v in (0 : ℝ)..L, ‖ShortWindowSpectralMean.spectralSum Z (fun i => (ρ i).im)
      (fun i => d i * windowCoefficient ell (ρ i)) v‖ ^ 2) ≤
      (Real.exp 1 * (24 * ShortWindowSpectralMean.gaussianMass * B)) *
        ((6*(Real.exp (1 / 2)+1))^2 * (36*B*ell)) := by
  have hW := square_weights_sum_le Z (fun i => (ρ i).im) he he1 hB hCount
  let M := 6*(Real.exp (1 / 2)+1)
  have hCoeff : (∑ i ∈ Z, ‖d i * windowCoefficient ell (ρ i)‖ ^ 2) ≤ M^2 * (36*B*ell) := by
    calc
      _ ≤ ∑ i ∈ Z, M^2 * (min ell (1 + |(ρ i).im|)⁻¹)^2 := by
        apply Finset.sum_le_sum
        intro i hi
        have hNorm := norm_window_le he.le he1 (hLine i hi)
        have hMin : 0 ≤ min ell (1+|(ρ i).im|)⁻¹ := le_min he.le (by positivity)
        have hC : ‖d i * windowCoefficient ell (ρ i)‖ ≤ M * min ell (1+|(ρ i).im|)⁻¹ := by
          rw [norm_mul]
          calc
            _ ≤ 2 * ((3*(Real.exp (1 / 2)+1)) * min ell (1+|(ρ i).im|)⁻¹) :=
              mul_le_mul (hD i hi) hNorm (norm_nonneg _) (by norm_num)
            _ = _ := by dsimp [M]; ring
        simpa only [mul_pow] using
          (sq_le_sq₀ (norm_nonneg _) (show 0 ≤ M * min ell (1+|(ρ i).im|)⁻¹ by
            exact mul_nonneg (by dsimp [M]; positivity) hMin)).2 hC
      _ = _ := by rw [← Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hW (sq_nonneg M)
  refine (ShortWindowSpectralMean.interval_mean_square_le Z (fun i => (ρ i).im)
    (fun i => d i * windowCoefficient ell (ρ i)) B L hB hL hL1 hCount).trans ?_
  exact mul_le_mul_of_nonneg_left hCoeff (by unfold ShortWindowSpectralMean.gaussianMass; positivity)

end ShortWindowCriticalMean

end
end ShortWindowCriticalMeanSection

section ShortWindowDirichletZerosSection

open Complex Finset MeasureTheory Set
open scoped Interval

noncomputable section

namespace ShortWindowDirichletZeros

/-- Distinct complex zeros are tagged with an index below their multiplicity. -/
def tagged (Z : Finset ℂ) (m : ℂ → ℕ) : Finset (Sigma (fun _ : ℂ => ℕ)) :=
  Z.sigma (fun z => Finset.range (m z))

theorem sum_tagged (Z : Finset ℂ) (m : ℂ → ℕ) (a : ℂ → ℂ) :
    (∑ i ∈ tagged Z m, a i.1) = ∑ z ∈ Z, (m z : ℂ) * a z := by
  rw [tagged, Finset.sum_sigma]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem card_tagged_filter (Z : Finset ℂ) (m : ℂ → ℕ)
    (P : ℂ → Prop) [DecidablePred P] :
    ((tagged Z m).filter fun i => P i.1).card = ∑ z ∈ Z.filter P, m z := by
  rw [Finset.card_filter, tagged, Finset.sum_sigma, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z hz
  by_cases h : P z <;> simp [h]

def multiplicity {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ) : ℕ :=
  analyticOrderNatAt (Goldbach.regularizedL χ) z

/-- The local density required by the finite zero-sum estimate, for an actual truncated rectangle. -/
theorem uniform_tagged_zero_count (hGRH : Goldbach.GRH) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (T : ℝ), 1 ≤ T → ∀ Z : Finset ℂ,
      (∀ z ∈ Z, z.re = 1/2 ∧ Goldbach.regularizedL χ z = 0 ∧ |z.im| ≤ T+1) →
      ∀ t : ℝ,
        (((tagged Z (multiplicity χ)).filter (fun i => |i.1.im-t| ≤ 1)).card : ℝ) ≤
          D * Real.log (2*(q:ℝ)*(T+4)) := by
  classical
  obtain ⟨D, hD, hCount⟩ := Goldbach.uniform_dirichlet_zero_slice hGRH
  refine ⟨D, hD, ?_⟩
  intro q _ χ T hT Z hZ t
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hq0 : 0 < (q:ℝ) := by linarith
  have htarg : 1 ≤ 2*(q:ℝ)*(T+4) := by
    calc
      (1:ℝ) ≤ 2*(1:ℝ)*(1+4) := by norm_num
      _ ≤ _ := by gcongr
  rw [card_tagged_filter Z (multiplicity χ) (fun z : ℂ => |z.im-t| ≤ 1)]
  by_cases ht : |t| ≤ T+2
  · obtain ⟨hfinite, hDcount⟩ := hCount q χ t
    let S := Goldbach.criticalZeroSlice (Goldbach.regularizedL χ) t
    let W := hfinite.toFinset
    let m (z : ℂ) : ℝ := multiplicity χ z
    have hSubset : Z.filter (fun z => |z.im-t| ≤ 1) ⊆ W := by
      intro z hz
      obtain ⟨hzZ, hzI⟩ := Finset.mem_filter.mp hz
      obtain ⟨hRe, hzero, _⟩ := hZ z hzZ
      apply hfinite.mem_toFinset.mpr
      exact ⟨by linarith, by linarith, hzI, hzero⟩
    have hSup : Function.support (S.indicator m) ⊆ (W : Set ℂ) := by
      intro z hz
      apply hfinite.mem_toFinset.mpr
      by_contra hh
      exact hz (indicator_of_notMem hh _)
    have hEq : (∑ᶠ z : ℂ, S.indicator m z) = ∑ z ∈ W, m z := by
      rw [finsum_eq_sum_of_support_subset _ hSup]
      exact Finset.sum_congr rfl fun z hz => indicator_of_mem (hfinite.mem_toFinset.mp hz) _
    push_cast
    change (∑ z ∈ Z.filter (fun z => |z.im-t| ≤ 1), m z) ≤ _
    calc
      _ ≤ ∑ z ∈ W, m z :=
        Finset.sum_le_sum_of_subset_of_nonneg hSubset (fun z _ _ => by dsimp [m]; positivity)
      _ = _ := hEq.symm
      _ ≤ D * Real.log (2*(q:ℝ)*(2+|t|)) := hDcount
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hD.le
        apply Real.log_le_log (by positivity)
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · have hempty : Z.filter (fun z => |z.im-t| ≤ 1) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro z hz hnear
      apply ht
      obtain ⟨_, _, hlim⟩ := hZ z hz
      obtain ⟨hl, hu⟩ := abs_le.mp hlim
      obtain ⟨hl', hu'⟩ := abs_le.mp hnear
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [hempty, Finset.sum_empty, Nat.cast_zero]
    exact mul_nonneg hD.le (Real.log_nonneg htarg)

def zeroDifference (Z : Finset ℂ) (m : ℂ → ℕ) (τ ell x : ℝ) : ℂ :=
  ∑ z ∈ Z, (m z : ℂ) *
    (RelativePerronWindow.relativeKernel τ (x * Real.exp ell) z -
     RelativePerronWindow.relativeKernel τ x z)

private def weight (τ X : ℝ) (z : ℂ) : ℂ :=
  (z * GoldbachSmoothing.kernel 1 τ z) *
    Complex.exp (I * (z.im : ℂ) * (Real.log X : ℂ))

private theorem weight_norm_le {τ X : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    {z : ℂ} (hline : z.re = 1/2) : ‖weight τ X z‖ ≤ 2 := by
  have hE : ‖Complex.exp (I * (z.im : ℂ) * (Real.log X : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  unfold weight
  rw [norm_mul, hE, mul_one]
  exact RelativePerronWindow.norm_relative_multiplier_le hτ hτ1
    (by norm_num [hline]) (by norm_num [hline])

private theorem cpow_critical {x : ℝ} (hx : 0 < x) {z : ℂ} (hline : z.re = 1/2) :
    (x : ℂ)^z = (Real.sqrt x : ℂ) * Complex.exp (I * (z.im : ℂ) * (Real.log x : ℂ)) := by
  have hZ : z = ((1/2 : ℝ) : ℂ) + (z.im : ℂ)*I := by
    simpa only [hline] using (Complex.re_add_im z).symm
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'), ← Complex.ofReal_log hx.le,
    Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  conv_lhs => rw [hZ]
  push_cast
  ring

private theorem zeroDifference_as_spectral (Z : Finset ℂ) (m : ℂ → ℕ) {τ X x ell : ℝ}
    (hτ : 0 < τ) (hX : 0 < X) (hx : 0 < x) (hline : ∀ z ∈ Z, z.re = 1/2) :
    zeroDifference Z m τ ell x = (Real.sqrt x : ℂ) *
      ShortWindowSpectralMean.spectralSum (tagged Z m) (fun i => i.1.im)
        (fun i => weight τ X i.1 * ShortWindowZeroKernel.windowCoefficient ell i.1)
        (Real.log (x/X)) := by
  unfold zeroDifference
  rw [← sum_tagged]
  change _ = (Real.sqrt x : ℂ) * ∑ i ∈ tagged Z m,
    (weight τ X i.1 * ShortWindowZeroKernel.windowCoefficient ell i.1) *
      Complex.exp (I * (i.1.im : ℂ) * (Real.log (x/X) : ℂ))
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hiZ : i.1 ∈ Z := (Finset.mem_sigma.mp hi).1
  have hRe := hline i.1 hiZ
  have hPos : 0 < i.1.re := by rw [hRe]; norm_num
  rw [RelativePerronWindow.relativeKernel_difference hx hτ hPos, cpow_critical hx hRe]
  unfold weight ShortWindowZeroKernel.windowCoefficient
  have hshift : Complex.exp (I * (i.1.im : ℂ) * (Real.log x : ℂ)) =
      Complex.exp (I * (i.1.im : ℂ) * (Real.log X : ℂ)) *
        Complex.exp (I * (i.1.im : ℂ) * (Real.log (x/X) : ℂ)) := by
    rw [← Complex.exp_add, Real.log_div hx.ne' hX.ne']
    congr 1
    push_cast
    ring
  rw [hshift]
  ring

/-- Change a log-coordinate mean square on one dyadic window to the physical interval. -/
private theorem physicalize {F : ℝ → ℂ} (hF : Continuous F) {X : ℝ} (hX : 0 < X) :
    (∫ x in X..2*X, x*‖F (Real.log (x/X))‖^2) ≤
      (4*X^2)*∫ u in (0 : ℝ)..Real.log 2, ‖F u‖^2 := by
  let P (v : ℝ) := X * Real.exp v
  let g (x : ℝ) := x*‖F (Real.log (x/X))‖^2
  let L := Real.log 2
  have hL : 0 ≤ L := Real.log_nonneg (by norm_num)
  have hLexp : Real.exp L = 2 := Real.exp_log (by norm_num)
  have hP : Continuous P := by unfold P; fun_prop
  have hP0 (v : ℝ) : 0 < P v := mul_pos hX (Real.exp_pos _)
  have hLog : ContinuousOn (fun x => Real.log (x/X)) (Ioi (0 : ℝ)) := by
    exact Real.continuousOn_log.comp (continuous_id.div_const X).continuousOn
      (fun x hx => (div_pos (show 0 < x from hx) hX).ne')
  have hg : ContinuousOn g (Ioi (0 : ℝ)) :=
    continuous_id.continuousOn.mul (hF.norm.pow 2 |>.comp_continuousOn hLog)
  have hsubst : (∫ v in (0 : ℝ)..L, g (P v) * P v) = ∫ x in X..2*X, g x := by
    have hd (v : ℝ) : HasDerivAt P (P v) v := (Real.hasDerivAt_exp v).const_mul X
    have hgi : ContinuousOn g (P '' uIcc (0 : ℝ) L) := by
      apply hg.mono
      rintro x ⟨v, _, rfl⟩
      exact hP0 v
    have h := intervalIntegral.integral_comp_mul_deriv' (fun v _ => hd v) hP.continuousOn hgi
    simpa only [Function.comp_def, P, Real.exp_zero, mul_one, hLexp, mul_comm X 2] using h
  have hCont : Continuous (fun v => g (P v) * P v) := by
    exact (hg.comp_continuous hP hP0).mul hP
  have hdom (v : ℝ) (hv : v ∈ Icc (0 : ℝ) L) :
      g (P v) * P v ≤ (4*X^2)*‖F v‖^2 := by
    have hp : P v ≤ 2*X := by
      calc
        _ ≤ X * Real.exp L := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hv.2) hX.le
        _ = _ := by rw [hLexp]; ring
    have hpS : (P v)^2 ≤ 4*X^2 := by
      calc
        _ ≤ (2*X)^2 := (sq_le_sq₀ (hP0 v).le (by positivity)).2 hp
        _ = _ := by ring
    have hlog : Real.log (P v/X) = v := by
      rw [show P v / X = Real.exp v by dsimp [P]; field_simp [hX.ne'], Real.log_exp]
    change (P v * ‖F (Real.log (P v/X))‖^2) * P v ≤ _
    rw [hlog]
    calc
      _ = (P v)^2 * ‖F v‖^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hpS (sq_nonneg _)
  change (∫ x in X..2*X, g x) ≤ (4*X^2)*∫ u in (0 : ℝ)..L, ‖F u‖^2
  rw [← hsubst, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hL (hCont.intervalIntegrable _ _)
    (((hF.norm.pow 2).const_mul (4*X^2)).intervalIntegrable _ _) hdom

/-- The bound for the actual zero contribution on a dyadic physical window. -/
theorem physical_critical_mean (Z : Finset ℂ) (m : ℂ → ℕ)
    {B τ ell X : ℝ} (hB : 0 ≤ B) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (he : 0 < ell) (he1 : ell ≤ 1)
    (hX : 0 < X) (hline : ∀ z ∈ Z, z.re = 1/2)
    (hCount : ∀ t : ℝ, (((tagged Z m).filter (fun i => |i.1.im-t| ≤ 1)).card : ℝ) ≤ B) :
    (∫ x in X..2*X, ‖zeroDifference Z m τ ell x‖^2) ≤ (4*X^2) *
      ((Real.exp 1 * (24*ShortWindowSpectralMean.gaussianMass*B)) *
        ((6*(Real.exp (1/2)+1))^2*(36*B*ell))) := by
  let S := tagged Z m
  let ρ : (Sigma (fun _ : ℂ => ℕ)) → ℂ := fun i => i.1
  let d := fun i => weight τ X (ρ i)
  let F := ShortWindowSpectralMean.spectralSum S (fun i => (ρ i).im)
    (fun i => d i * ShortWindowZeroKernel.windowCoefficient ell (ρ i))
  have hF : Continuous F := by
    change Continuous (fun v : ℝ => ∑ i ∈ S, (d i * ShortWindowZeroKernel.windowCoefficient ell (ρ i)) *
      Complex.exp (I * ((ρ i).im : ℂ) * (v : ℂ)))
    fun_prop
  have hLog : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    linarith
  have hFi (i) (hi : i ∈ S) : (ρ i).re = 1/2 := hline i.1 ((Finset.mem_sigma.mp hi).1)
  have hD (i) (hi : i ∈ S) : ‖d i‖ ≤ 2 := weight_norm_le hτ hτ1 (hFi i hi)
  have hFmean := ShortWindowCriticalMean.critical_window_mean S ρ d he he1
    (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)) hLog hB hFi hD hCount
  have hEq : (∫ x in X..2*X, ‖zeroDifference Z m τ ell x‖^2) =
      (∫ x in X..2*X, x*‖F (Real.log (x/X))‖^2) := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hEnd : X ≤ 2*X := by linarith
    have hx' : x ∈ Icc X (2*X) := by simpa only [uIcc_of_le hEnd] using hx
    have hx0 : 0 < x := hX.trans_le hx'.1
    change ‖zeroDifference Z m τ ell x‖^2 = x * ‖F (Real.log (x/X))‖^2
    rw [zeroDifference_as_spectral Z m hτ hX hx0 hline, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg x), mul_pow, Real.sq_sqrt hx0.le]
  rw [hEq]
  exact (physicalize hF hX).trans (mul_le_mul_of_nonneg_left hFmean (by positivity))

theorem uniform_dirichlet_finite_mean (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (T : ℝ), 1 ≤ T → ∀ Z : Finset ℂ,
      (∀ z ∈ Z, z.re = 1/2 ∧ Goldbach.regularizedL χ z = 0 ∧ |z.im| ≤ T+1) →
      ∀ (τ ell X : ℝ), 0 < τ → τ ≤ 1 → 0 < ell → ell ≤ 1 → 0 < X →
      (∫ x in X..2*X, ‖zeroDifference Z (multiplicity χ) τ ell x‖^2) ≤
        C * X^2 * ell * Real.log (2*(q:ℝ)*(T+4))^2 := by
  obtain ⟨D, hD, hCount⟩ := uniform_tagged_zero_count hGRH
  let C₀ := 4 * Real.exp 1 * (24*ShortWindowSpectralMean.gaussianMass) *
    (6*(Real.exp (1/2)+1))^2*36*D^2
  have hMass : 0 ≤ ShortWindowSpectralMean.gaussianMass := by
    unfold ShortWindowSpectralMean.gaussianMass
    positivity
  refine ⟨C₀+1, by dsimp [C₀]; positivity, ?_⟩
  intro q _ χ T hT Z hZ τ ell X hτ hτ1 he he1 hX
  let L := Real.log (2*(q:ℝ)*(T+4))
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hL : 0 ≤ L := by
    dsimp [L]
    apply Real.log_nonneg
    calc
      (1:ℝ) ≤ 2*(1:ℝ)*(1+4) := by norm_num
      _ ≤ _ := by gcongr
  have hh := physical_critical_mean Z (multiplicity χ) (B := D*L)
    (mul_nonneg hD.le hL) hτ hτ1 he he1 hX (fun z hz => (hZ z hz).1) (hCount q χ T hT Z hZ)
  refine hh.trans ?_
  calc
    _ = C₀*X^2*ell*L^2 := by dsimp only [C₀]; ring
    _ ≤ _ := by
      gcongr
      linarith

theorem zeroDifference_continuousOn (Z : Finset ℂ) (m : ℂ → ℕ) {τ ell : ℝ}
    (hτ : 0 < τ) (hline : ∀ z ∈ Z, z.re = 1/2) :
    ContinuousOn (zeroDifference Z m τ ell) (Ioi (0:ℝ)) := by
  let S := tagged Z m
  let w (i : Sigma (fun _ : ℂ => ℕ)) :=
    weight τ (1:ℝ) i.1 * ShortWindowZeroKernel.windowCoefficient ell i.1
  let F := ShortWindowSpectralMean.spectralSum S (fun i => i.1.im) w
  have hF : Continuous F := by
    change Continuous (fun v : ℝ => ∑ i ∈ S, w i * Complex.exp (I * (i.1.im : ℂ) * (v : ℂ)))
    fun_prop
  have hLog : ContinuousOn Real.log (Ioi (0:ℝ)) :=
    Real.continuousOn_log.mono fun x hx => (show 0 < x from hx).ne'
  have hSqrt : Continuous (fun x : ℝ => (Real.sqrt x : ℂ)) := by fun_prop
  have hNorm := hSqrt.continuousOn.mul (hF.comp_continuousOn hLog)
  apply hNorm.congr
  intro x hx
  simpa only [div_one, Pi.mul_apply, Function.comp_def, F, S, w] using
    (zeroDifference_as_spectral Z m (X := (1:ℝ)) hτ zero_lt_one hx hline)

theorem uniform_dirichlet_finite_mean_three (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (T : ℝ), 1 ≤ T → ∀ Z : Finset ℂ,
      (∀ z ∈ Z, z.re = 1/2 ∧ Goldbach.regularizedL χ z = 0 ∧ |z.im| ≤ T+1) →
      ∀ (τ ell X : ℝ), 0 < τ → τ ≤ 1 → 0 < ell → ell ≤ 1 → 0 < X →
      (∫ x in X..3*X, ‖zeroDifference Z (multiplicity χ) τ ell x‖^2) ≤
        C * X^2 * ell * Real.log (2*(q:ℝ)*(T+4))^2 := by
  obtain ⟨C, hC, hbound⟩ := uniform_dirichlet_finite_mean hGRH
  refine ⟨5*C, by positivity, ?_⟩
  intro q _ χ T hT Z hZ τ ell X hτ hτ1 he he1 hX
  let g (x : ℝ) := ‖zeroDifference Z (multiplicity χ) τ ell x‖^2
  have hg : ContinuousOn g (Ioi (0:ℝ)) :=
    (zeroDifference_continuousOn Z (multiplicity χ) hτ (fun z hz => (hZ z hz).1)).norm.pow 2
  have hint {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : IntervalIntegrable g volume a b :=
    (hg.mono (show Icc a b ⊆ Ioi (0 : ℝ) from fun x hx => ha.trans_le hx.1)).intervalIntegrable_of_Icc hab
  have h2X : 0 < 2*X := by positivity
  have h12 : X ≤ 2*X := by linarith
  have h23 : 2*X ≤ 3*X := by linarith
  have h24 : 2*X ≤ 2*(2*X) := by linarith
  have h34 : 3*X ≤ 2*(2*X) := by linarith
  have hfirst := hbound q χ T hT Z hZ τ ell X hτ hτ1 he he1 hX
  have hsecond := hbound q χ T hT Z hZ τ ell (2*X) hτ hτ1 he he1 h2X
  change (∫ x in X..3*X, g x) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint hX h12) (hint h2X h23)]
  have hsub : (∫ x in 2*X..3*X, g x) ≤ ∫ x in 2*X..2*(2*X), g x :=
    intervalIntegral.integral_mono_interval le_rfl h23 h34
      (Filter.Eventually.of_forall fun x => sq_nonneg _) (hint h2X h24)
  exact (add_le_add hfirst (hsub.trans hsecond)).trans_eq (by ring)

end ShortWindowDirichletZeros

end
end ShortWindowDirichletZerosSection

section ShortWindowScaleTransferSection

open MeasureTheory Set Function
open scoped Interval

noncomputable section

namespace ShortWindowScaleTransfer

def incrementSq (F : ℝ → ℂ) (x h : ℝ) : ℝ := ‖F (x + h) - F x‖ ^ 2

def relativeSq (F : ℝ → ℂ) (x δ : ℝ) : ℝ := incrementSq F x (x * δ)

private theorem increment_nonneg (F : ℝ → ℂ) (x h : ℝ) : 0 ≤ incrementSq F x h :=
  sq_nonneg _

private theorem relative_nonneg (F : ℝ → ℂ) (x δ : ℝ) : 0 ≤ relativeSq F x δ :=
  increment_nonneg _ _ _

private theorem common_endpoint_bound (F : ℝ → ℂ) (x h u : ℝ) :
    incrementSq F x h ≤ 2 * (incrementSq F x u + incrementSq F (x + h) (u - h)) := by
  let a := F (x + u) - F x
  let b := F (x + u) - F (x + h)
  have hdiff : F (x + h) - F x = a - b := by
    dsimp [a, b]
    abel
  change ‖F (x+h)-F x‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖F (x+h+(u-h))-F (x+h)‖ ^ 2)
  rw [hdiff, show x + h + (u - h) = x + u by ring]
  change ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2)
  calc
    _ ≤ (‖a‖ + ‖b‖) ^ 2 := by gcongr; exact norm_sub_le _ _
    _ ≤ _ := by nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

private theorem rescale_window (F : ℝ → ℂ) {z : ℝ} (hz : 0 < z) (a b : ℝ) :
    (∫ u in a..b, incrementSq F z u) =
      z * ∫ δ in a/z..b/z, relativeSq F z δ := by
  calc
    _ = ∫ u in a..b, relativeSq F z (u / z) := by
      apply intervalIntegral.integral_congr
      intro u hu
      change incrementSq F z u = incrementSq F z (z * (u / z))
      have hzu : z * (u / z) = u := by field_simp [hz.ne']
      rw [hzu]
    _ = _ := by
      rw [intervalIntegral.integral_comp_div _ hz.ne', smul_eq_mul]

private theorem enlarge_relative {F : ℝ → ℂ} (hF : Continuous F)
    {X h z a b : ℝ} (hX : 0 < X) (hh : 0 < h)
    (hz₀ : X ≤ z) (hz₁ : z ≤ 3 * X) (ha : h ≤ a) (hab : a ≤ b) (hb : b ≤ 3 * h) :
    (∫ u in a..b, incrementSq F z u) ≤
      3 * X * (∫ δ in h / (3*X)..3*h/X, relativeSq F z δ) := by
  have hz := hX.trans_le hz₀
  have hX3 : 0 < 3 * X := by positivity
  have hleft : h / (3 * X) ≤ a / z := by
    apply (div_le_div_iff₀ hX3 hz).2
    exact (mul_le_mul_of_nonneg_left hz₁ hh.le).trans
      (mul_le_mul_of_nonneg_right ha hX3.le)
  have hright : b / z ≤ 3 * h / X := by
    apply (div_le_div_iff₀ hz hX).2
    exact (mul_le_mul_of_nonneg_right hb hX.le).trans
      (mul_le_mul_of_nonneg_left hz₀ (by positivity))
  have hmid := div_le_div_of_nonneg_right hab hz.le
  have hg : Continuous (relativeSq F z) := by
    unfold relativeSq incrementSq
    fun_prop
  have hint : (∫ δ in a/z..b/z, relativeSq F z δ) ≤
      ∫ δ in h/(3*X)..3*h/X, relativeSq F z δ :=
    intervalIntegral.integral_mono_interval hleft hmid hright
      (Filter.Eventually.of_forall fun δ => relative_nonneg F z δ) (hg.intervalIntegrable _ _)
  rw [rescale_window F hz]
  refine (mul_le_mul_of_nonneg_left hint hz.le).trans ?_
  exact mul_le_mul_of_nonneg_right hz₁
    (intervalIntegral.integral_nonneg (hleft.trans (hmid.trans hright)) fun δ _ => relative_nonneg F z δ)

private theorem averaged_endpoint_bound {F : ℝ → ℂ} (hF : Continuous F)
    {X h x : ℝ} (hX : 0 < X) (hh : 0 < h) (hhX : h ≤ X) (hxl : X ≤ x) (hxu : x ≤ 2*X) :
    h * incrementSq F x h ≤
      6 * X * ((∫ δ in h/(3*X)..3*h/X, relativeSq F x δ) +
        (∫ δ in h/(3*X)..3*h/X, relativeSq F (x+h) δ)) := by
  have ha : Continuous (incrementSq F x) := by unfold incrementSq; fun_prop
  have hb : Continuous (fun u => incrementSq F (x+h) (u-h)) := by unfold incrementSq; fun_prop
  have hsum := (ha.add hb).const_mul (2 : ℝ)
  have hTwoThree : 2*h ≤ 3*h := by linarith
  have hfirst := enlarge_relative hF hX hh hxl (by linarith : x ≤ 3*X)
    (by linarith : h ≤ 2*h) hTwoThree (le_refl (3*h))
  have hsecond : (∫ u in 2*h..3*h, incrementSq F (x+h) (u-h)) ≤
      3*X*(∫ δ in h/(3*X)..3*h/X, relativeSq F (x+h) δ) := by
    rw [intervalIntegral.integral_comp_sub_right, show 2*h - h = h by ring,
      show 3*h - h = 2*h by ring]
    exact enlarge_relative hF hX hh (by linarith) (by linarith) le_rfl (by linarith) hTwoThree
  calc
    _ = ∫ _ in 2*h..3*h, incrementSq F x h := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      congr 1
      ring
    _ ≤ ∫ u in 2*h..3*h, 2*(incrementSq F x u + incrementSq F (x+h) (u-h)) := by
      apply intervalIntegral.integral_mono_on hTwoThree intervalIntegrable_const (hsum.intervalIntegrable _ _)
      exact fun u _ => common_endpoint_bound F x h u
    _ = 2 * ((∫ u in 2*h..3*h, incrementSq F x u) +
        (∫ u in 2*h..3*h, incrementSq F (x+h) (u-h))) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (ha.intervalIntegrable _ _) (hb.intervalIntegrable _ _)]
    _ ≤ _ := by linarith [hfirst, hsecond]

/-- Saffari--Vaughan window transfer by integrating over a common right endpoint. -/
theorem fixed_window_le_relative_mean {F : ℝ → ℂ} (hF : Continuous F)
    {X h : ℝ} (hX : 0 < X) (hh : 0 < h) (hhX : h ≤ X) :
    h * (∫ x in X..2*X, incrementSq F x h) ≤
      12 * X * (∫ δ in h/(3*X)..3*h/X, ∫ x in X..3*X, relativeSq F x δ) := by
  let a := h / (3 * X)
  let b := 3 * h / X
  let A (x : ℝ) := ∫ δ in a..b, relativeSq F x δ
  have hab : a ≤ b := by
    dsimp [a,b]
    apply (div_le_div_iff₀ (by positivity) hX).2
    nlinarith [mul_pos hX hh]
  have hXtwo : X ≤ 2*X := by linarith
  have hXthree : X ≤ 3*X := by linarith
  have hcont : Continuous (Function.uncurry (relativeSq F)) := by
    unfold Function.uncurry relativeSq incrementSq
    fun_prop
  have hK : IsCompact (Icc X (3*X) ×ˢ Icc a b) := isCompact_Icc.prod isCompact_Icc
  have hProd : IntegrableOn (Function.uncurry (relativeSq F)) (Ioc X (3*X) ×ˢ Ioc a b) :=
    (hcont.continuousOn.integrableOn_compact hK).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hProd' : Integrable (Function.uncurry (relativeSq F))
      ((volume.restrict (Ioc X (3*X))).prod (volume.restrict (Ioc a b))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hProd
  have hA : IntervalIntegrable A volume X (3*X) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hXthree).2
    simpa only [A, intervalIntegral.integral_of_le hab, Function.uncurry, IntegrableOn] using hProd'.integral_prod_left
  have hpos : ∀ x, 0 ≤ A x :=
    fun x => intervalIntegral.integral_nonneg hab fun δ _ => relative_nonneg F x δ
  have hAl : IntervalIntegrable A volume X (2*X) := by
    apply hA.mono_set
    rw [uIcc_of_le hXtwo, uIcc_of_le hXthree]
    exact Icc_subset_Icc le_rfl (by linarith)
  have hAr : IntervalIntegrable A volume (X+h) (2*X+h) := by
    apply hA.mono_set
    rw [uIcc_of_le (by linarith : X+h ≤ 2*X+h), uIcc_of_le hXthree]
    exact Icc_subset_Icc (by linarith) (by linarith)
  have hShift : IntervalIntegrable (fun x => A (x+h)) volume X (2*X) := by
    simpa using hAr.comp_add_right h
  have hInc : Continuous (fun x => incrementSq F x h) := by unfold incrementSq; fun_prop
  have hSwap : (∫ x in X..3*X, A x) =
      ∫ δ in a..b, ∫ x in X..3*X, relativeSq F x δ := by
    apply intervalIntegral_intervalIntegral_swap
    rw [uIoc_of_le hXthree, uIoc_of_le hab]
    exact hProd
  have hleft : (∫ x in X..2*X, A x) ≤ ∫ x in X..3*X, A x :=
    intervalIntegral.integral_mono_interval le_rfl hXtwo (by linarith)
      (Filter.Eventually.of_forall hpos) hA
  have hright : (∫ x in X..2*X, A (x+h)) ≤ ∫ x in X..3*X, A x := by
    rw [intervalIntegral.integral_comp_add_right]
    exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Filter.Eventually.of_forall hpos) hA
  calc
    _ = ∫ x in X..2*X, h * incrementSq F x h := by rw [intervalIntegral.integral_const_mul]
    _ ≤ ∫ x in X..2*X, (6*X)*(A x + A (x+h)) := by
      apply intervalIntegral.integral_mono_on hXtwo ((hInc.const_mul h).intervalIntegrable _ _)
        ((hAl.add hShift).const_mul (6*X))
      intro x hx
      exact averaged_endpoint_bound hF hX hh hhX hx.1 hx.2
    _ = (6*X)*((∫ x in X..2*X, A x) + (∫ x in X..2*X, A (x+h))) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hAl hShift]
    _ ≤ (12*X)*(∫ x in X..3*X, A x) := by
      have h := mul_le_mul_of_nonneg_left (add_le_add hleft hright) (show 0 ≤ 6*X by positivity)
      exact h.trans_eq (by ring)
    _ = _ := by rw [hSwap]

end ShortWindowScaleTransfer

end
end ShortWindowScaleTransferSection

section BalancedMellinMeanCheckSection

open Complex MeasureTheory DirichletCharacter Filter Set Finset
open scoped Interval

noncomputable section

namespace BalancedShiftedContour

def seriesCoefficient {q : ℕ} (χ : DirichletCharacter ℂ q) (T : ℝ) (n : ℕ) : ℂ :=
  GoldbachSmoothing.twistedCoefficient χ n * (n : ℂ) ^ ((T : ℂ) * I)

@[simp] theorem seriesCoefficient_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (T : ℝ) :
    seriesCoefficient χ T 0 = 0 := by
  simp [seriesCoefficient, GoldbachSmoothing.twistedCoefficient_zero]

theorem series_term_translate {q : ℕ} (χ : DirichletCharacter ℂ q) (T : ℝ) (s : ℂ) (n : ℕ) :
    LSeries.term (seriesCoefficient χ T) s n =
      LSeries.term (GoldbachSmoothing.twistedCoefficient χ) (s - (T : ℂ) * I) n := by
  by_cases hn : n = 0
  · subst n
    simp
  · have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
    unfold seriesCoefficient
    have hp : (n : ℂ) ^ s = (n : ℂ) ^ (s - (T : ℂ) * I) * (n : ℂ) ^ ((T : ℂ) * I) := by
      simpa only [sub_add_cancel] using (cpow_add (s - (T : ℂ) * I) ((T : ℂ) * I) hnC)
    rw [hp]
    have hnphase : (n : ℂ) ^ ((T : ℂ) * I) ≠ 0 := by
      rw [cpow_def_of_ne_zero hnC]
      exact exp_ne_zero _
    exact mul_div_mul_right _ _ hnphase

theorem norm_term_translate {q : ℕ} (χ : DirichletCharacter ℂ q) (T σ : ℝ) (n : ℕ) :
    ‖LSeries.term (seriesCoefficient χ T) (σ : ℂ) n‖ =
      ‖LSeries.term (GoldbachSmoothing.twistedCoefficient χ) (σ : ℂ) n‖ := by
  rw [series_term_translate]
  by_cases hn : n = 0
  · subst n
    simp
  · simp only [LSeries.term_of_ne_zero hn, norm_div,
      norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), sub_re, ofReal_re, mul_I_re, ofReal_im,
      neg_zero, sub_zero]

theorem log_derivative_of_shifted_series {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T : ℝ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (seriesCoefficient χ T) s = -logDeriv (LFunction χ) (s - (T : ℂ) * I) := by
  have hs' : 1 < (s - (T : ℂ) * I).re := by simpa using hs
  rw [← GoldbachSmoothing.LSeries_twistedCoefficient_eq χ hs']
  exact tsum_congr (series_term_translate χ T s)

theorem summable_shifted_series {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) :
    Summable (fun n => ‖LSeries.term (seriesCoefficient χ T) (2 : ℂ) n‖) := by
  have hAbs : Summable (fun n => ‖LSeries.term (GoldbachSmoothing.twistedCoefficient χ) (2 : ℂ) n‖) :=
    summable_norm_iff.mpr (χ.LSeriesSummable_twist_vonMangoldt (by norm_num))
  exact hAbs.congr (fun n => (norm_term_translate χ T 2 n).symm)

def shiftedLog {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) (s : ℂ) : ℂ :=
  Goldbach.contourLog χ (s - (T : ℂ) * I)

noncomputable def rightIntegrand {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T x h t : ℝ) : ℂ :=
  shiftedLog χ T (2 + (t : ℂ) * I) * GoldbachSmoothing.kernel x h (2 + (t : ℂ) * I)

theorem right_log {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (v : ℝ) :
    Goldbach.contourLog χ (2 + (v : ℂ) * I) = -logDeriv (LFunction χ) (2 + (v : ℂ) * I) := by
  let s : ℂ := 2 + (v : ℂ) * I
  have hs : s.re = 2 := by simp [s]
  have hne : s ≠ 1 := fun h => by simp [h] at hs
  have hL : LFunction χ s ≠ 0 := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr hne)
    (by rw [hs]; norm_num)
  change Goldbach.contourLog χ s = -logDeriv (LFunction χ) s
  unfold Goldbach.contourLog
  rw [Goldbach.logDeriv_regularizedL_eq χ hne hL]
  ring

theorem rightIntegrand_eq_series {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T x h t : ℝ) :
    rightIntegrand χ T x h t =
      LSeries (seriesCoefficient χ T) (2 + (t : ℂ) * I) *
        GoldbachSmoothing.kernel x h (2 + (t : ℂ) * I) := by
  unfold rightIntegrand shiftedLog
  have hs : 1 < (2 + (t : ℂ) * I).re := by norm_num
  rw [log_derivative_of_shifted_series χ T hs,
    show 2 + (t : ℂ) * I - (T : ℂ) * I = 2 + ((t - T : ℝ) : ℂ) * I by push_cast; ring, right_log]

theorem mellin_shifted_cutoff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T : ℝ) {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    (∑' n, seriesCoefficient χ T n * GoldbachSmoothing.cutoff x h n) =
      (1 / (2 * Real.pi)) • (∫ t : ℝ, rightIntegrand χ T x h t) := by
  rw [GoldbachSmoothing.cutoff_tsum_eq_vertical (seriesCoefficient χ T)
    (seriesCoefficient_zero χ T) hx hh (σ := 2) (by norm_num) (summable_shifted_series χ T)]
  simp only [rightIntegrand_eq_series, ofReal_ofNat]

theorem integrable_rightIntegrand {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T : ℝ) {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    Integrable (rightIntegrand χ T x h) := by
  rw [show rightIntegrand χ T x h = _ from funext (rightIntegrand_eq_series χ T x h)]
  simpa only [ofReal_ofNat] using GoldbachSmoothing.integrable_LSeries_mul_kernel
    (seriesCoefficient χ T) hx hh (σ := 2) (by norm_num) (summable_shifted_series χ T)

set_option maxHeartbeats 1100000 in
/-- Select heights for the unshifted Dirichlet function, then translate the kernel
and the contour coordinates. Multiplicities remain those of the original zeros. -/
theorem exists_shifted_rectangle (hGRH : Goldbach.GRH) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ),
        (∀ t : ℝ, ‖shiftedLog χ T (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
          A * Goldbach.logHeight q (t - T)) ∧
        ∀ W : ℝ, |T| + 2 ≤ W → ∃ lo ∈ Icc (-W - 1) (-W),
          ∃ hi ∈ Icc W (W + 1), ∃ Z : Finset ℂ,
            (∀ ρ ∈ Z, ρ.re = 1 / 2 ∧ Goldbach.regularizedL χ ρ = 0 ∧
              lo < ρ.im + T ∧ ρ.im + T < hi) ∧
            (∀ σ ∈ Icc (9 / 20 : ℝ) 2,
              ‖shiftedLog χ T ((σ : ℂ) + (lo : ℂ) * I)‖ ≤ B * Goldbach.logHeight q (lo - T) ^ 2) ∧
            (∀ σ ∈ Icc (9 / 20 : ℝ) 2,
              ‖shiftedLog χ T ((σ : ℂ) + (hi : ℂ) * I)‖ ≤ B * Goldbach.logHeight q (hi - T) ^ 2) ∧
            ∀ K : ℂ → ℂ, AnalyticOnNhd ℂ K {s : ℂ | 0 < s.re} →
              let J := fun z : ℂ => shiftedLog χ T z * K z
              (∫ t in lo..hi, J (2 + (t : ℂ) * I)) =
                (∫ t in lo..hi, J (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * I)) +
                2 * (Real.pi : ℂ) * (Goldbach.principalFlag χ * K (1 + (T : ℂ) * I) -
                  ∑ ρ ∈ Z, (analyticOrderNatAt (Goldbach.regularizedL χ) ρ : ℂ) *
                    K (ρ + (T : ℂ) * I)) +
                I * ((∫ s in (9 / 20 : ℝ)..2, J ((s : ℂ) + (lo : ℂ) * I)) -
                  ∫ s in (9 / 20 : ℝ)..2, J ((s : ℂ) + (hi : ℂ) * I)) := by
  obtain ⟨A, B, hA, hB, hBounds⟩ :=
    Goldbach.dirichlet_contour_bounds hGRH Goldbach.uniform_dirichlet_log_control
  refine ⟨A, B, hA, hB, ?_⟩
  intro q _ χ T
  obtain ⟨hLeft, hHeights⟩ := hBounds q χ
  have hLog (σ t : ℝ) :
      shiftedLog χ T ((σ : ℂ) + (t : ℂ) * I) =
        Goldbach.contourLog χ ((σ : ℂ) + ((t - T : ℝ) : ℂ) * I) := by
    unfold shiftedLog
    congr 1
    push_cast
    ring
  refine ⟨fun t => by rw [hLog]; exact hLeft (t - T), ?_⟩
  intro W hW
  obtain ⟨a, ha, haZero, haBound⟩ := hHeights (-W - T - 1)
    (Or.inr (by linarith [neg_abs_le T]))
  obtain ⟨b, hb, hbZero, hbBound⟩ := hHeights (W - T)
    (Or.inl (by linarith [le_abs_self T]))
  obtain ⟨Z, hZ, hInside, hReal⟩ :=
    Goldbach.exists_regularizedL_contourZeros χ hGRH a b haZero hbZero
  refine ⟨a + T, ⟨by linarith [ha.1], by linarith [ha.2]⟩,
    b + T, ⟨by linarith [hb.1], by linarith [hb.2]⟩, Z, ?_, ?_, ?_, ?_⟩
  · intro ρ hρ
    exact ⟨Goldbach.regularizedL_zero_line χ hGRH (hReal ρ hρ).1 (hReal ρ hρ).2,
      (hReal ρ hρ).2, by linarith [(hInside ρ hρ).2.1],
      by linarith [(hInside ρ hρ).2.2]⟩
  · intro σ hσ
    simpa only [hLog, add_sub_cancel_right] using haBound σ hσ
  · intro σ hσ
    simpa only [hLog, add_sub_cancel_right] using hbBound σ hσ
  intro K hK
  let K' := fun z : ℂ => K (z + (T : ℂ) * I)
  let J := fun z : ℂ => shiftedLog χ T z * K z
  change (∫ t in a+T..b+T, J (2+(t:ℂ)*I)) = _
  have hFanalytic : AnalyticOnNhd ℂ (Goldbach.regularizedL χ)
      (Icc (9 / 20 : ℝ) 2 ×ℂ Icc a b) :=
    (Goldbach.analytic_regularizedL χ).mono (subset_univ _)
  have hKanalytic : AnalyticOnNhd ℂ K' (Icc (9 / 20 : ℝ) 2 ×ℂ Icc a b) := by
    intro z hz
    have hs : 0 < (z + (T : ℂ) * I).re := by
      simpa using (by norm_num : (0 : ℝ) < 9/20).trans_le hz.1.1
    exact (hK _ hs).comp (analyticAt_id.add analyticAt_const)
  have hRect := Goldbach.rectBoundaryIntegral_neg_logDeriv_add_pole_mul
    (Goldbach.regularizedL χ) K' Z (Goldbach.principalFlag χ)
    (by norm_num : (9 / 20 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)
    (show a < 0 by linarith [ha.2, neg_abs_le T])
    (show 0 < b by linarith [hb.1, le_abs_self T]) hFanalytic hKanalytic
    (fun z hz => ⟨fun hz0 => (hZ z).2 ⟨hz, hz0⟩, fun hs => ((hZ z).1 hs).2⟩)
    (fun z hz => ⟨(hInside z hz).1.1, (hInside z hz).1.2,
      (hInside z hz).2.1, (hInside z hz).2.2⟩)
    (fun z _ => Goldbach.regularizedL_analyticOrder_ne_top χ z)
    (Goldbach.regularizedL_ne_zero_at_one χ)
  have hTranslate (s t : ℝ) :
      J ((s : ℂ) + ((t + T : ℝ) : ℂ) * I) =
        Goldbach.contourLog χ ((s : ℂ) + (t : ℂ) * I) * K' ((s : ℂ) + (t : ℂ) * I) := by
    dsimp only [J, K']
    rw [hLog, add_sub_cancel_right]
    congr 2
    push_cast
    ring
  have hVert (s : ℝ) :
      (∫ t in a + T..b + T, J ((s : ℂ) + (t : ℂ) * I)) =
        ∫ t in a..b, Goldbach.contourLog χ ((s : ℂ) + (t : ℂ) * I) *
          K' ((s : ℂ) + (t : ℂ) * I) := by
    rw [← intervalIntegral.integral_comp_add_right]
    apply intervalIntegral.integral_congr
    intro t _
    exact hTranslate _ _
  have hHori (t : ℝ) :
      (∫ s in (9 / 20 : ℝ)..2, J ((s : ℂ) + ((t + T : ℝ) : ℂ) * I)) =
        ∫ s in (9 / 20 : ℝ)..2, Goldbach.contourLog χ ((s : ℂ) + (t : ℂ) * I) *
          K' ((s : ℂ) + (t : ℂ) * I) := by
    apply intervalIntegral.integral_congr
    intro s _
    exact hTranslate _ _
  change (∫ t in a+T..b+T, J (2+(t:ℂ)*I)) =
      (∫ t in a+T..b+T, J (((9/20:ℝ):ℂ)+(t:ℂ)*I)) +
      2*(Real.pi:ℂ)*(Goldbach.principalFlag χ*K (1+(T:ℂ)*I) -
        ∑ ρ ∈ Z, (analyticOrderNatAt (Goldbach.regularizedL χ) ρ:ℂ)*K (ρ+(T:ℂ)*I)) +
      I*((∫ s in (9/20:ℝ)..2, J ((s:ℂ)+((a+T:ℝ):ℂ)*I)) -
        ∫ s in (9/20:ℝ)..2, J ((s:ℂ)+((b+T:ℝ):ℂ)*I))
  rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num, hVert 2, hVert (9/20), hHori a, hHori b]
  simpa only [Goldbach.contourLog, K', ofReal_ofNat] using Goldbach.right_vertical_integral_of_rect hRect

end BalancedShiftedContour


open Complex Finset MeasureTheory Set DirichletCharacter
open scoped Interval

noncomputable section
namespace BalancedShiftedTail

open ShortWindowContourTail BalancedShiftedContour

private def right (t : ℝ) : ℂ := 2 + (t : ℂ) * I

private theorem right_log_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (v : ℝ) :
    Goldbach.contourLog χ (right v) = -logDeriv (LFunction χ) (right v) := by
  exact BalancedShiftedContour.right_log χ v

private def mangoldtTerm (n : ℕ) : ℂ := ArithmeticFunction.vonMangoldt n

private theorem uniform_right_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ),
      ‖Goldbach.contourLog χ (right t)‖ ≤ A := by
  have hU : Summable (fun n => ‖LSeries.term mangoldtTerm (2 : ℂ) n‖) :=
    summable_norm_iff.mpr (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (2:ℂ)) (by norm_num))
  let A := ∑' n, ‖LSeries.term mangoldtTerm (2 : ℂ) n‖
  have hA : 0 ≤ A := tsum_nonneg fun _ => norm_nonneg _
  refine ⟨A+1, by linarith, ?_⟩
  intro q _ χ t
  have hre : (right t).re = 2 := by simp [right]
  have hs : 1 < (right t).re := by rw [hre]; norm_num
  have hθ (n : ℕ) : ‖GoldbachSmoothing.twistedCoefficient χ n‖ ≤ ‖mangoldtTerm n‖ := by
    unfold GoldbachSmoothing.twistedCoefficient
    rw [Pi.mul_apply, norm_mul]
    change ‖χ (n : ZMod q)‖ * ‖mangoldtTerm n‖ ≤ ‖mangoldtTerm n‖
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (χ.norm_le_one (n : ZMod q)) (norm_nonneg (mangoldtTerm n))
  have hterm (n : ℕ) :
      ‖LSeries.term (GoldbachSmoothing.twistedCoefficient χ) (right t) n‖ ≤
        ‖LSeries.term mangoldtTerm (2:ℂ) n‖ :=
    (LSeries.norm_term_le (right t) (hθ n)).trans
      (LSeries.norm_term_le_of_re_le_re mangoldtTerm (by rw [hre]; norm_num) n)
  have hSummable := hU.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  rw [right_log_eq χ t, ← GoldbachSmoothing.LSeries_twistedCoefficient_eq χ hs]
  calc
    _ ≤ ∑' n, ‖LSeries.term (GoldbachSmoothing.twistedCoefficient χ) (right t) n‖ :=
      norm_tsum_le_tsum_norm hSummable
    _ ≤ A := hSummable.tsum_le_tsum hterm hU
    _ ≤ _ := by linarith

/-- Quantitative truncation on the absolutely convergent line at real part 2. -/
theorem uniform_right_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (D x h lo hi T : ℝ), 0 < x → 0 < h → 0 < T → lo ≤ -T → T ≤ hi →
      ‖(∫ t : ℝ, rightIntegrand χ D x h t) -
        ∫ t in lo..hi, rightIntegrand χ D x h t‖ ≤ C*((x+h)^3+x^3)/(h*T) := by
  obtain ⟨A, hA, hright⟩ := uniform_right_bound
  obtain ⟨Ctail, hCtail, htail⟩ := integral_tail_bound
  refine ⟨Ctail*A, mul_pos hCtail hA, ?_⟩
  intro q _ χ D x h lo hi T hx hh hT hlo hhi
  have hf := BalancedShiftedContour.integrable_rightIntegrand χ D hx hh
  let B := (x+h)^3+x^3
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let M := A * B / h
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hnorm (t : ℝ) (ht : T ≤ |t|) : ‖rightIntegrand χ D x h t‖ ≤ M/|t|^2 := by
    have hta : 0 < |t| := hT.trans_le ht
    let s := right t
    have hsr : s.re = 2 := by simp [s, right]
    have hIm : |t| ≤ ‖s‖ := by simpa [s,right] using Complex.abs_im_le_norm s
    have hIm' : |t| ≤ ‖s+1‖ := by simpa [s,right] using Complex.abs_im_le_norm (s+1)
    have hDen : h * |t|^2 ≤ h * ‖s‖ * ‖s+1‖ := by
      rw [pow_two, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hIm hIm' hta.le (norm_nonneg _)) hh.le
    have hK : ‖GoldbachSmoothing.kernel x h s‖ ≤ B/(h*|t|^2) := by
      have hK' : ‖GoldbachSmoothing.kernel x h s‖ ≤ B/(h*‖s‖*‖s+1‖) := by
        convert GoldbachSmoothing.norm_kernel_le_tail hx hh (s := s) using 2
        simp [B, hsr, show (2:ℝ)+1=3 by norm_num]
      exact hK'.trans (div_le_div_of_nonneg_left hB (by positivity) hDen)
    change ‖BalancedShiftedContour.shiftedLog χ D s * GoldbachSmoothing.kernel x h s‖ ≤ _
    rw [norm_mul]
    have he : BalancedShiftedContour.shiftedLog χ D (right t) = Goldbach.contourLog χ (right (t-D)) := by
      unfold BalancedShiftedContour.shiftedLog right
      congr 1
      push_cast
      ring
    rw [show s = right t from rfl, he]
    calc
      _ ≤ A * (B/(h*|t|^2)) := mul_le_mul (hright q χ (t-D)) hK (norm_nonneg _) hA.le
      _ = _ := by dsimp [M]; ring
  refine (htail hf lo hi T M hT hlo hhi hM hnorm).trans_eq ?_
  dsimp [M, B]
  ring

-- These two local bounds come from Conjectures.Goldbach.GrhProgressionError.
private theorem horizontal_log_sq_le {q t : ℝ} (hq : 1 ≤ q) (ht : 1 ≤ |t|) :
    Real.log (2 * q * (2 + |t|)) ^ 2 ≤ 24 * q * |t| := by
  let v : ℝ := 2 * q * (2 + |t|)
  have hq₀ : 0 < q := by linarith only [hq]
  have hv₁ : 1 ≤ v := one_le_mul_of_one_le_of_one_le (by linarith only [hq])
    (by linarith only [ht])
  have hv₀ := zero_le_one.trans hv₁
  have hsqrt : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv₀
  have hlog : Real.log v ≤ 2 * Real.sqrt v := calc
    _ = Real.log ((Real.sqrt v) ^ 2) := by rw [hsqrt]
    _ = 2 * Real.log (Real.sqrt v) := by rw [Real.log_pow]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_self (Real.sqrt_nonneg _)) (by norm_num)
  change Real.log v ^ 2 ≤ 24 * q * |t|
  calc
    _ ≤ (2 * Real.sqrt v) ^ 2 :=
      (sq_le_sq₀ (Real.log_nonneg hv₁) (by positivity)).mpr hlog
    _ = 4 * v := by nlinarith only [hsqrt]
    _ = (8 * q) * (2 + |t|) := by dsimp [v]; ring
    _ ≤ (8 * q) * (3 * |t|) := mul_le_mul_of_nonneg_left (by linarith only [ht]) (by positivity)
    _ = _ := by ring

private theorem norm_horizontal_kernel_le {x h σ t : ℝ} (hx : 2 ≤ x) (hh : 0 < h)
    (hσ : σ ≤ 2) (ht : 1 ≤ |t|) :
    ‖GoldbachSmoothing.kernel x h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      ((x + h) ^ 3 + x ^ 3) / (h * |t| ^ 2) := by
  let z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hzRe : z.re = σ := by simp [z]
  have hzIm : z.im = t := by simp [z]
  have hzNextIm : (z + 1).im = t := by simp [hzIm]
  have hAbs₀ : 0 < |t| := zero_lt_one.trans_le ht
  have htZ : |t| ≤ ‖z‖ := by simpa only [hzIm] using Complex.abs_im_le_norm z
  have htZNext : |t| ≤ ‖z + 1‖ := by simpa only [hzNextIm] using Complex.abs_im_le_norm (z + 1)
  have hExp : z.re + 1 ≤ (3 : ℝ) := by linarith only [hzRe, hσ]
  have hXOne : (1 : ℝ) ≤ x := by linarith only [hx]
  have hXHOne : (1 : ℝ) ≤ x + h := by linarith only [hx, hh]
  have hNum : (x + h) ^ (z.re + 1) + x ^ (z.re + 1) ≤ (x + h) ^ 3 + x ^ 3 := by
    have h := add_le_add (Real.rpow_le_rpow_of_exponent_le hXHOne hExp)
      (Real.rpow_le_rpow_of_exponent_le hXOne hExp)
    simpa only [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast] using h
  have hDen : h * |t| ^ 2 ≤ h * ‖z‖ * ‖z + 1‖ := calc
    _ = h * (|t| * |t|) := by rw [pow_two]
    _ ≤ h * (‖z‖ * ‖z + 1‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul htZ htZNext (abs_nonneg _) (norm_nonneg _)) hh.le
    _ = _ := by ring
  change ‖GoldbachSmoothing.kernel x h z‖ ≤ ((x + h) ^ 3 + x ^ 3) / (h * |t| ^ 2)
  calc
    _ ≤ ((x + h) ^ (z.re + 1) + x ^ (z.re + 1)) / (h * ‖z‖ * ‖z + 1‖) :=
      GoldbachSmoothing.norm_kernel_le_tail (by linarith only [hx]) hh
    _ ≤ ((x + h) ^ 3 + x ^ 3) / (h * ‖z‖ * ‖z + 1‖) :=
      div_le_div_of_nonneg_right hNum (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hDen

def cubeBudget : ℝ := 9*(3*Real.exp 1)^3

private theorem cubeBudget_nonneg : 0 ≤ cubeBudget := by unfold cubeBudget; positivity

def shape (z h : ℝ) : ℝ := ((z+h)^3+z^3)/h

private theorem relative_shape_bound {X z : ℝ} (hX : 2 ≤ X) (hz : X ≤ z)
    (hzUp : z ≤ (3*Real.exp 1)*X) : shape z (z/X) ≤ cubeBudget*X^3 := by
  have hX0 : 0 < X := by linarith
  have hz0 : 0 ≤ z := by linarith
  have hh0 : 0 ≤ z/X := by positivity
  have hh1 : 1 ≤ z/X := (le_div_iff₀ hX0).2 (by simpa using hz)
  have hh2 : z/X ≤ z := div_le_self hz0 (by linarith)
  unfold shape cubeBudget
  calc
    _ ≤ (z+z/X)^3+z^3 := div_le_self (by positivity) hh1
    _ ≤ (2*z)^3+z^3 := by
      have hbase : z+z/X ≤ 2*z := by linarith
      exact add_le_add (pow_le_pow_left₀ (add_nonneg hz0 hh0) hbase 3) (le_refl (z^3))
    _ = 9*z^3 := by ring
    _ ≤ 9*(((3*Real.exp 1)*X)^3) := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hz0 hzUp 3) (by norm_num)
    _ = _ := by ring

def horizontalWindow {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (D : ℝ)
    (x h y k t : ℝ) : ℂ :=
  ∫ σ in (9/20 : ℝ)..2,
    BalancedShiftedContour.shiftedLog χ D ((σ:ℂ)+(t:ℂ)*I) *
      (GoldbachSmoothing.kernel y k ((σ:ℂ)+(t:ℂ)*I) -
       GoldbachSmoothing.kernel x h ((σ:ℂ)+(t:ℂ)*I))

set_option maxHeartbeats 800000 in
private theorem horizontalWindow_bound_aux {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (D : ℝ)
    {x h y k A t : ℝ}
    (hx : 2 ≤ x) (hh : 0 < h) (hy : 2 ≤ y) (hk : 0 < k) (hA : 0 ≤ A)
    (ht : 1 ≤ |t|)
    (hLog : ∀ σ ∈ Icc (9/20 : ℝ) 2, ‖BalancedShiftedContour.shiftedLog χ D ((σ:ℂ)+(t:ℂ)*I)‖ ≤
      A * Goldbach.logHeight q t ^ 2) :
    ‖horizontalWindow χ D x h y k t‖ ≤
      (2*A*(24*(q:ℝ))*(shape x h + shape y k))/|t| := by
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have ht0 : 0 < |t| := by linarith
  have hS : 0 ≤ shape x h + shape y k := by unfold shape; positivity
  have hb (σ : ℝ) (hσ : σ ∈ uIoc (9/20:ℝ) 2) :
      ‖BalancedShiftedContour.shiftedLog χ D ((σ:ℂ)+(t:ℂ)*I) *
        (GoldbachSmoothing.kernel y k ((σ:ℂ)+(t:ℂ)*I) -
         GoldbachSmoothing.kernel x h ((σ:ℂ)+(t:ℂ)*I))‖ ≤
        A*(24*(q:ℝ))*(shape x h+shape y k)/|t| := by
    rw [uIoc_of_le (by norm_num : (9/20:ℝ) ≤ 2)] at hσ
    let z : ℂ := (σ:ℂ)+(t:ℂ)*I
    have hKx : ‖GoldbachSmoothing.kernel x h z‖ ≤ shape x h / |t|^2 := by
      have hD : shape x h / |t|^2 = ((x+h)^3+x^3)/(h*|t|^2) := by
        unfold shape
        field_simp [hh.ne', ht0.ne']
      rw [hD]
      exact norm_horizontal_kernel_le hx hh hσ.2 ht
    have hKy : ‖GoldbachSmoothing.kernel y k z‖ ≤ shape y k / |t|^2 := by
      have hD : shape y k / |t|^2 = ((y+k)^3+y^3)/(k*|t|^2) := by
        unfold shape
        field_simp [hk.ne', ht0.ne']
      rw [hD]
      exact norm_horizontal_kernel_le hy hk hσ.2 ht
    have hK : ‖GoldbachSmoothing.kernel y k z - GoldbachSmoothing.kernel x h z‖ ≤
        (shape x h+shape y k)/|t|^2 := by
      calc
        _ ≤ ‖GoldbachSmoothing.kernel y k z‖ + ‖GoldbachSmoothing.kernel x h z‖ := norm_sub_le _ _
        _ ≤ shape y k / |t|^2 + shape x h / |t|^2 := add_le_add hKy hKx
        _ = _ := by ring
    have hL := (hLog σ ⟨hσ.1.le,hσ.2⟩).trans
      (mul_le_mul_of_nonneg_left (horizontal_log_sq_le hq ht) hA)
    change ‖BalancedShiftedContour.shiftedLog χ D z * _‖ ≤ _
    rw [norm_mul]
    calc
      _ ≤ (A*(24*(q:ℝ)*|t|))*((shape x h+shape y k)/|t|^2) :=
        mul_le_mul hL hK (norm_nonneg _) (by positivity)
      _ = _ := by field_simp [ht0.ne']
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hb
  change ‖horizontalWindow χ D x h y k t‖ ≤ _
  refine hI.trans ?_
  rw [show |(2:ℝ) - 9/20| = 2 - 9/20 by norm_num]
  calc
    _ ≤ (A*(24*(q:ℝ))*(shape x h+shape y k)/|t|)*2 :=
      mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 800000 in
theorem horizontalWindow_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (D : ℝ)
    {X x y A t : ℝ} (hX : 2 ≤ X) (hqx : (q:ℝ) ≤ X)
    (hx : X ≤ x) (hxu : x ≤ (3*Real.exp 1)*X)
    (hy : X ≤ y) (hyu : y ≤ (3*Real.exp 1)*X)
    (hA : 0 ≤ A) (ht : X^4 ≤ |t|)
    (hLog : ∀ σ ∈ Icc (9/20 : ℝ) 2, ‖BalancedShiftedContour.shiftedLog χ D ((σ:ℂ)+(t:ℂ)*I)‖ ≤
      A * Goldbach.logHeight q t ^ 2) :
    ‖horizontalWindow χ D x (x/X) y (y/X) t‖ ≤ 96*A*cubeBudget := by
  have hX0 : 0 < X := by linarith
  have hX4 : (1:ℝ) ≤ X^4 := one_le_pow₀ (by linarith)
  have ht0 : 0 < |t| := by linarith
  have hxdiv : 0 < x/X := div_pos (by linarith) hX0
  have hydiv : 0 < y/X := div_pos (by linarith) hX0
  have hAux : ‖horizontalWindow χ D x (x/X) y (y/X) t‖ ≤
      (2*A*(24*(q:ℝ))*(shape x (x/X)+shape y (y/X)))/|t| :=
    horizontalWindow_bound_aux χ D (x := x) (h := x/X) (y := y) (k := y/X)
      (hX.trans hx) hxdiv (hX.trans hy) hydiv hA (hX4.trans ht) hLog
  have hShape := add_le_add (relative_shape_bound hX hx hxu) (relative_shape_bound hX hy hyu)
  have hx0 := hX0.trans_le hx
  have hy0 := hX0.trans_le hy
  have hS0 : 0 ≤ shape x (x/X) + shape y (y/X) := by unfold shape; positivity
  have hFactor : 2*A*(24*(q:ℝ)) ≤ 2*A*(24*X) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqx (by norm_num)) (by positivity)
  have hNum : (2*A*(24*(q:ℝ)))*(shape x (x/X)+shape y (y/X)) ≤
      (2*A*(24*X))*(cubeBudget*X^3+cubeBudget*X^3) :=
    mul_le_mul hFactor hShape hS0 (by positivity)
  exact hAux.trans ((div_le_iff₀ ht0).2 (calc
    _ ≤ _ := hNum
    _ = 96*A*cubeBudget*X^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (mul_nonneg (by positivity : 0 ≤ 96*A) cubeBudget_nonneg)))

theorem uniform_relative_right_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (D X x lo hi : ℝ), 2 ≤ X → X ≤ x → x ≤ (3*Real.exp 1)*X →
      lo ≤ -X^4 → X^4 ≤ hi →
      ‖(∫ t : ℝ, rightIntegrand χ D x (x/X) t) -
        ∫ t in lo..hi, rightIntegrand χ D x (x/X) t‖ ≤ C := by
  obtain ⟨W,hW,hBound⟩ := uniform_right_tail
  refine ⟨W*cubeBudget, by unfold cubeBudget; positivity, ?_⟩
  intro q _ χ D X x lo hi hX hx hxu hlo hhi
  have hX0 : 0 < X := by linarith
  have hh : 0 < x/X := div_pos (by linarith) hX0
  have h := hBound q χ D x (x/X) lo hi (X^4) (by linarith) hh (by positivity) hlo hhi
  have h3 : X^3 ≤ X^4 := by
    have h1 : 1 ≤ X := by linarith
    nlinarith [mul_nonneg (pow_nonneg hX0.le 3) (sub_nonneg.mpr h1)]
  calc
    _ ≤ _ := h
    _ = W * shape x (x/X) / X^4 := by
      unfold shape
      field_simp [hh.ne',pow_ne_zero 4 hX0.ne']
    _ ≤ _ := by
      apply (div_le_iff₀ (by positivity : 0 < X^4)).2
      calc
        _ ≤ W*(cubeBudget*X^3) := mul_le_mul_of_nonneg_left (relative_shape_bound hX hx hxu) hW.le
        _ ≤ W*(cubeBudget*X^4) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h3 cubeBudget_nonneg) hW.le
        _ = _ := by ring



theorem logHeight_mellin_le (q : ℕ) [NeZero q] (D t : ℝ) :
    Goldbach.logHeight q (t-D) ≤ Real.log (2*((q:ℝ)*(2+|D|))*(2+|t|)) := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  unfold Goldbach.logHeight
  apply Real.log_le_log (by positivity)
  have h : 2+|t-D| ≤ (2+|D|)*(2+|t|) := by
    nlinarith [abs_sub t D, abs_nonneg D, abs_nonneg t, mul_nonneg (abs_nonneg D) (abs_nonneg t)]
  exact (mul_le_mul_of_nonneg_left h (show 0≤2*(q:ℝ) by positivity)).trans_eq (by ring)

theorem logHeight_mellin_le_twice (q : ℕ) [NeZero q] {D t : ℝ} (hD : |D| ≤ |t|) :
    Goldbach.logHeight q (t-D) ≤ 2*Goldbach.logHeight q t := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hScale : 2+|t-D| ≤ 2*(2+|t|) := by linarith [abs_sub t D]
  have h := Real.log_le_log (show 0 < 2*(q:ℝ)*(2+|t-D|) by positivity)
    ((mul_le_mul_of_nonneg_left hScale (show 0≤2*(q:ℝ) by positivity)).trans_eq
      (show (2*(q:ℝ))*(2*(2+|t|)) = 2*(2*(q:ℝ)*(2+|t|)) by ring))
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity)] at h
  have H : Real.log (2:ℝ) ≤ Goldbach.logHeight q t := by linarith [Real.log_two_lt_d9,Goldbach.logHeight_ge_one q t]
  change Goldbach.logHeight q (t-D) ≤ 2*Goldbach.logHeight q t
  change Goldbach.logHeight q (t-D) ≤ Real.log 2 + Goldbach.logHeight q t at h
  linarith

theorem shifted_left_eq (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (D t : ℝ) :
    BalancedShiftedContour.shiftedLog χ D (((9/20:ℝ):ℂ)+(t:ℂ)*I) =
      Goldbach.contourLog χ (((9/20:ℝ):ℂ)+((t-D:ℝ):ℂ)*I) := by
  unfold BalancedShiftedContour.shiftedLog
  congr 1
  push_cast
  ring

theorem continuous_shifted_left (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (D : ℝ)
    (hGRH : Goldbach.GRH) :
    Continuous (fun t : ℝ => BalancedShiftedContour.shiftedLog χ D (((9/20:ℝ):ℂ)+(t:ℂ)*I)) := by
  have hEq : (fun t : ℝ => BalancedShiftedContour.shiftedLog χ D (((9/20:ℝ):ℂ)+(t:ℂ)*I)) =
      (fun t : ℝ => Goldbach.contourLog χ (((9/20:ℝ):ℂ)+((t-D:ℝ):ℂ)*I)) :=
    funext (shifted_left_eq q χ D)
  have hC : Continuous (fun t : ℝ => Goldbach.contourLog χ (((9/20:ℝ):ℂ)+((t-D:ℝ):ℂ)*I)) :=
    (Goldbach.contourLog_continuous_left χ hGRH).comp (continuous_id.sub continuous_const)
  exact Eq.mp (congrArg (fun f : ℝ → ℂ => Continuous f) hEq.symm) hC

end BalancedShiftedTail

open Complex MeasureTheory Set
open scoped Interval

noncomputable section

namespace BalancedGenericLeft

private def ordinate (t : ℝ) : ℂ := ((9/20 : ℝ) : ℂ) + (t : ℂ) * I

private theorem ordinate_re (t : ℝ) : (ordinate t).re = 9/20 := by simp [ordinate]

private theorem ordinate_im (t : ℝ) : (ordinate t).im = t := by simp [ordinate]

private theorem ordinate_ne (t : ℝ) : ordinate t ≠ 0 := by
  intro hz
  have h := ordinate_re t
  rw [hz] at h
  norm_num at h

private def ratio (ell t : ℝ) : ℂ :=
  (Complex.exp (ordinate t * (ell : ℂ)) - 1) / ordinate t

private theorem ratio_bound {ell : ℝ} (he : 0 ≤ ell) (he1 : ell ≤ 1) (t : ℝ) :
    ‖ratio ell t‖ ≤ (5 * (Real.exp 1+1)) * min ell (1+|t|)⁻¹ := by
  have hExp (u : ℝ) (hu : u ≤ 1) :
      ‖Complex.exp (ordinate t * (u : ℂ))‖ ≤ Real.exp 1 := by
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, ordinate_re]
    exact Real.exp_le_exp.mpr (by linarith)
  have hShort : ‖ratio ell t‖ ≤ Real.exp 1*ell := by
    have hI : (∫ u in (0:ℝ)..ell, Complex.exp (ordinate t * (u : ℂ))) = ratio ell t := by
      rw [integral_exp_mul_complex (ordinate_ne t)]
      simp [ratio]
    rw [← hI]
    simpa [abs_of_nonneg he] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := ell)
        (C := Real.exp 1) (f := fun u => Complex.exp (ordinate t * (u : ℂ)))
        (fun u hu => by rw [uIoc_of_le he] at hu; exact hExp u (hu.2.trans he1)))
  have hRe : (9/20 : ℝ) ≤ ‖ordinate t‖ := by
    simpa [ordinate_re] using Complex.re_le_norm (ordinate t)
  have hIm : |t| ≤ ‖ordinate t‖ := by
    simpa [ordinate_im] using Complex.abs_im_le_norm (ordinate t)
  have hScale : 1+|t| ≤ 5*‖ordinate t‖ := by linarith
  have hLong : ‖ratio ell t‖ ≤ 5 * (Real.exp 1+1) / (1+|t|) := by
    unfold ratio
    rw [norm_div]
    calc
      _ ≤ (Real.exp 1+1) / ‖ordinate t‖ := by
        apply div_le_div_of_nonneg_right _ (norm_nonneg _)
        exact (norm_sub_le _ _).trans (by simpa using hExp ell he1)
      _ ≤ _ := by
        apply (div_le_div_iff₀ (norm_pos_iff.mpr (ordinate_ne t)) (by positivity)).2
        calc
          _ ≤ (Real.exp 1+1) * (5*‖ordinate t‖) :=
            mul_le_mul_of_nonneg_left hScale (by positivity)
          _ = _ := by ring
  by_cases hh : ell ≤ (1+|t|)⁻¹
  · rw [min_eq_left hh]
    exact hShort.trans (mul_le_mul_of_nonneg_right
      (by linarith [Real.exp_pos 1]) he)
  · rw [min_eq_right (le_of_not_ge hh), ← div_eq_mul_inv]
    exact hLong

private def integrand (G : ℝ → ℂ)
    (τ ell t : ℝ) : ℂ :=
  G t * (ordinate t * GoldbachSmoothing.kernel 1 τ (ordinate t)) *
    ratio ell t

private theorem integrand_continuous (G : ℝ → ℂ)
    (hG : Continuous G) {τ : ℝ} (hτ : 0 < τ) (ell : ℝ) :
    Continuous (integrand G τ ell) := by
  have hz : Continuous ordinate := by unfold ordinate; fun_prop
  have hK : Continuous (fun t => GoldbachSmoothing.kernel 1 τ (ordinate t)) :=
    (GoldbachSmoothing.kernel_analytic zero_lt_one hτ).continuousOn.comp_continuous hz
      (fun t => by change 0 < (ordinate t).re; norm_num [ordinate_re])
  have hRatio : Continuous (ratio ell) := by
    unfold ratio
    apply Continuous.div (g := ordinate) _ hz ordinate_ne
    fun_prop
  unfold integrand
  exact (hG.mul (hz.mul hK)).mul hRatio

private def truncated (G : ℝ → ℂ)
    (lo hi τ ell : ℝ) : ℝ → ℂ :=
  (Ioc lo hi).indicator (integrand G τ ell)

private theorem truncated_integrability (G : ℝ → ℂ)
    (hG : Continuous G) {τ : ℝ} (hτ : 0 < τ) (lo hi ell : ℝ) :
    Integrable (truncated G lo hi τ ell) ∧ MemLp (truncated G lo hi τ ell) 2 := by
  have hcont := integrand_continuous G hG hτ ell
  unfold truncated
  constructor
  · exact (integrable_indicator_iff measurableSet_Ioc).2 hcont.integrableOn_Ioc
  · rw [memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet]
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc lo hi)) :=
      ⟨by
      rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top⟩
    have hcIcc : ContinuousOn (integrand G τ ell) (Icc lo hi) := hcont.continuousOn
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcIcc
    apply MemLp.of_bound hcont.aestronglyMeasurable C
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hC t (Ioc_subset_Icc_self ht)

private theorem truncated_bound (G : ℝ → ℂ)
    {Q : ℝ} (hQ : 1 ≤ Q) {τ ell A lo hi : ℝ} (hA : 0 ≤ A) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (he : 0 ≤ ell) (he1 : ell ≤ 1)
    (hLeft : ∀ t, ‖G t‖ ≤ A * Real.log (2 * Q * (2 + |t|))) (t : ℝ) :
    ‖truncated G lo hi τ ell t‖ ≤ (10*A*(Real.exp 1+1))*ShortWindowLogBound.coefficient Q ell t := by
  have hLog : 0 ≤ Real.log (2 * Q * (2 + |t|)) :=
    Real.log_nonneg (by nlinarith [abs_nonneg t])
  unfold truncated
  by_cases ht : t ∈ Ioc lo hi
  · rw [indicator_of_mem ht, integrand, norm_mul, norm_mul]
    have hk := RelativePerronWindow.norm_relative_multiplier_le hτ hτ1
      (s := ordinate t) (by norm_num [ordinate_re]) (by norm_num [ordinate_re])
    calc
      _ ≤ (A*Real.log (2 * Q * (2 + |t|)))*2*((5*(Real.exp 1+1))*min ell (1+|t|)⁻¹) :=
        mul_le_mul (mul_le_mul (hLeft t) hk (norm_nonneg _) (mul_nonneg hA hLog))
          (ratio_bound he he1 t) (norm_nonneg _) (by positivity)
      _ = _ := by unfold ShortWindowLogBound.coefficient; ring
  · rw [indicator_of_notMem ht, norm_zero]
    exact mul_nonneg (by positivity) (mul_nonneg
      (le_min he (by positivity)) hLog)

def leftWindow (G : ℝ → ℂ)
    (lo hi τ ell x : ℝ) : ℂ :=
  ∫ t in lo..hi, G t *
    (RelativePerronWindow.relativeKernel τ (x * Real.exp ell) (ordinate t) -
      RelativePerronWindow.relativeKernel τ x (ordinate t))

private theorem cpow_ordinate {x : ℝ} (hx : 0 < x) (t : ℝ) :
    (x:ℂ) ^ ordinate t = ((x^(9/20 : ℝ):ℝ):ℂ) *
      Complex.exp (((t * Real.log x : ℝ):ℂ)*I) := by
  have hce : Complex.log (x:ℂ) = (Real.log x : ℂ) := (Complex.ofReal_log hx.le).symm
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'), hce,
    Real.rpow_def_of_pos hx, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  unfold ordinate
  push_cast
  ring

theorem leftWindow_eq_phase (G : ℝ → ℂ)
    {lo hi τ ell x : ℝ} (hlohi : lo ≤ hi) (hτ : 0 < τ) (hx : 0 < x) :
    leftWindow G lo hi τ ell x = ((x ^ (9/20 : ℝ) : ℝ) : ℂ) *
      ShortWindowVerticalMean.verticalPhase (truncated G lo hi τ ell) (Real.log x) := by
  unfold leftWindow ShortWindowVerticalMean.verticalPhase
  rw [intervalIntegral.integral_of_le hlohi, ← integral_indicator measurableSet_Ioc,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  by_cases ht : t ∈ Ioc lo hi
  · rw [indicator_of_mem ht, truncated, indicator_of_mem ht, integrand,
      RelativePerronWindow.relativeKernel_difference hx hτ (by norm_num [ordinate_re]),
      cpow_ordinate hx]
    unfold ratio
    ring
  · simp [truncated, ht]

theorem leftWindow_mean_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℝ), 1 ≤ Q → ∀ (G : ℝ → ℂ),
      Continuous G → ∀ (A lo hi τ ell X : ℝ), 0 ≤ A → lo ≤ hi →
      0 < τ → τ ≤ 1 → 0 < ell → ell ≤ 1 → 0 < X →
      (∀ t, ‖G t‖ ≤ A * Real.log (2 * Q * (2 + |t|))) →
      (∫ x in X..3*X, ‖leftWindow G lo hi τ ell x‖ ^ 2) ≤
        C * ((3*X) ^ (19/10 : ℝ) * (2 * Real.pi) *
          ((10*A*(Real.exp 1+1))^2 * ell * Real.log (4*Q/ell)^2)) := by
  obtain ⟨C, hC, hlog⟩ := ShortWindowLogBound.coefficient_integral_le
  refine ⟨C, hC, ?_⟩
  intro Q hQ G hG A lo hi τ ell X hA hlohi hτ hτ1 he he1 hX hLeft
  let f := truncated G lo hi τ ell
  let D := 10*A*(Real.exp 1+1)
  obtain ⟨hf, hf₂⟩ := truncated_integrability G hG hτ lo hi ell
  have hP := ShortWindowVerticalMean.physical_vertical_mean hf hf₂ hX
    (show 0 ≤ (9/20 : ℝ) by norm_num)
  have hEq : (∫ x in X..3*X, ‖leftWindow G lo hi τ ell x‖^2) =
      ∫ x in X..3*X, x ^ (2*(9/20:ℝ)) * ‖ShortWindowVerticalMean.verticalPhase f (Real.log x)‖^2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' : x ∈ Icc X (3*X) := by simpa [uIcc_of_le (show X ≤ 3*X by linarith)] using hx
    have hx0 := hX.trans_le hx'.1
    change ‖leftWindow G lo hi τ ell x‖^2 =
      x^(2*(9/20:ℝ))*‖ShortWindowVerticalMean.verticalPhase f (Real.log x)‖^2
    rw [leftWindow_eq_phase G hlohi hτ hx0, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hx0.le _), mul_pow, ← Real.rpow_natCast (x^(9/20:ℝ)) 2,
      ← Real.rpow_mul hx0.le, mul_comm (9/20 : ℝ)]
    norm_num [f]
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hI : (∫ t:ℝ, ‖f t‖^2) ≤ D^2 * (∫ t:ℝ, ShortWindowLogBound.coefficient Q ell t ^ 2) := by
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun t => sq_nonneg ‖f t‖)
      ((ShortWindowLogBound.coefficient_square_integrable hQ he he1).const_mul _)
    refine Filter.Eventually.of_forall fun t => ?_
    have hb := truncated_bound G hQ (lo := lo) (hi := hi) hA hτ hτ1 he.le he1 hLeft t
    have hLog : 0 ≤ Real.log (2 * Q * (2 + |t|)) :=
    Real.log_nonneg (by nlinarith [abs_nonneg t])
    have hPos : 0 ≤ D * ShortWindowLogBound.coefficient Q ell t :=
      mul_nonneg hD (mul_nonneg (le_min he.le (by positivity)) hLog)
    simpa only [mul_pow] using (sq_le_sq₀ (norm_nonneg _) hPos).2 hb
  rw [hEq]
  calc
    _ ≤ (3*X)^(19/10:ℝ) * (2*Real.pi) * (∫ t:ℝ, ‖f t‖^2) := by
      norm_num at hP ⊢
      exact hP
    _ ≤ (3*X)^(19/10:ℝ) * (2*Real.pi) * (D^2*(C*ell*Real.log (4*Q/ell)^2)) :=
      mul_le_mul_of_nonneg_left
        (hI.trans (mul_le_mul_of_nonneg_left (hlog Q ell hQ he he1) (sq_nonneg D))) (by positivity)
    _ = _ := by dsimp [D]; ring

open FourierTransform
open scoped FourierTransform

theorem leftWindow_continuousOn (G : ℝ → ℂ)
    (hG : Continuous G) {lo hi τ ell : ℝ} (hlohi : lo ≤ hi) (hτ : 0 < τ) :
    ContinuousOn (leftWindow G lo hi τ ell) (Ioi (0:ℝ)) := by
  let f := truncated G lo hi τ ell
  have hf : Integrable f := (truncated_integrability G hG hτ lo hi ell).1
  have hOrd := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
  have hPhase : Continuous (ShortWindowVerticalMean.verticalPhase f) := by
    rw [show ShortWindowVerticalMean.verticalPhase f =
      (fun u : ℝ => (𝓕 f) (u / (-(2 * Real.pi)))) from
        funext (ShortWindowVerticalMean.verticalPhase_eq_fourier f)]
    exact hOrd.comp (by fun_prop)
  have hLog : ContinuousOn Real.log (Ioi (0:ℝ)) :=
    Real.continuousOn_log.mono fun x hx => (show 0 < x from hx).ne'
  have hRealPow : ContinuousOn (fun x : ℝ => x ^ (9/20:ℝ)) (Ioi (0:ℝ)) :=
    continuous_id.continuousOn.rpow_const fun _ _ => Or.inr (by norm_num)
  have hPow : ContinuousOn (fun x : ℝ => ((x ^ (9/20:ℝ) : ℝ) : ℂ)) (Ioi (0:ℝ)) :=
    Complex.continuous_ofReal.comp_continuousOn hRealPow
  apply (hPow.mul (hPhase.comp_continuousOn hLog)).congr
  intro x hx
  simpa only [Pi.mul_apply, Function.comp_def, f] using
    leftWindow_eq_phase G hlohi hτ hx

end BalancedGenericLeft


open Complex DirichletCharacter Finset MeasureTheory Set
open scoped Interval Classical

noncomputable section

namespace BalancedShiftedZeros

open ShortWindowDirichletZeros

def translate (T : ℝ) : ℂ ↪ ℂ :=
  ⟨fun z => z + (T : ℂ) * I, fun _ _ h => add_right_cancel h⟩

@[simp] theorem translate_im (T : ℝ) (z : ℂ) : (translate T z).im = z.im + T := by
  change (z + (T : ℂ) * I).im = z.im + T
  simp

@[simp] theorem translate_re (T : ℝ) (z : ℂ) : (translate T z).re = z.re := by
  change (z + (T : ℂ) * I).re = z.re
  simp

def inverseMultiplicity (m : ℂ → ℕ) (T : ℝ) (z : ℂ) : ℕ := m (z - (T : ℂ) * I)

@[simp] theorem inverseMultiplicity_translate (m : ℂ → ℕ) (T : ℝ) (z : ℂ) :
    inverseMultiplicity m T (translate T z) = m z := by
  change m (z + (T : ℂ) * I - (T : ℂ) * I) = m z
  rw [add_sub_cancel_right]

def zeroDifference (Z : Finset ℂ) (m : ℂ → ℕ) (T τ ell x : ℝ) : ℂ :=
  ∑ z ∈ Z, (m z : ℂ) *
    (RelativePerronWindow.relativeKernel τ (x * Real.exp ell) (translate T z) -
     RelativePerronWindow.relativeKernel τ x (translate T z))

theorem zeroDifference_eq_map (Z : Finset ℂ) (m : ℂ → ℕ) (T τ ell x : ℝ) :
    zeroDifference Z m T τ ell x =
      ShortWindowDirichletZeros.zeroDifference (Z.map (translate T)) (inverseMultiplicity m T) τ ell x := by
  unfold zeroDifference ShortWindowDirichletZeros.zeroDifference
  rw [sum_map]
  simp only [inverseMultiplicity_translate]

theorem translated_count (Z : Finset ℂ) (m : ℂ → ℕ) (T t : ℝ) :
    ((tagged (Z.map (translate T)) (inverseMultiplicity m T)).filter
      (fun i => |i.1.im - t| ≤ 1)).card =
    ((tagged Z m).filter (fun i => |i.1.im - (t - T)| ≤ 1)).card := by
  rw [card_tagged_filter _ _ (fun z : ℂ => |z.im - t| ≤ 1),
    card_tagged_filter _ _ (fun z : ℂ => |z.im - (t - T)| ≤ 1)]
  have hMap : (Z.map (translate T)).filter (fun z => |z.im - t| ≤ 1) =
      (Z.filter fun z => |z.im - (t - T)| ≤ 1).map (translate T) := by
    ext p
    constructor
    · intro hp
      obtain ⟨hZ,hB⟩ := mem_filter.mp hp
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hZ
      refine mem_map.mpr ⟨z,mem_filter.mpr ⟨hz,?_⟩,rfl⟩
      simpa only [translate_im, sub_sub_eq_add_sub] using hB
    · intro hp
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hp
      refine mem_filter.mpr ⟨mem_map.mpr ⟨z,(mem_filter.mp hz).1,rfl⟩,?_⟩
      simpa only [translate_im, sub_sub_eq_add_sub] using (mem_filter.mp hz).2
  rw [hMap, sum_map]
  simp only [inverseMultiplicity_translate]

theorem zeroDifference_continuousOn (Z : Finset ℂ) (m : ℂ → ℕ) (T : ℝ) {τ ell : ℝ}
    (hτ : 0 < τ) (hline : ∀ z ∈ Z, z.re = 1/2) :
    ContinuousOn (zeroDifference Z m T τ ell) (Ioi (0:ℝ)) := by
  have hOther : ContinuousOn
      (ShortWindowDirichletZeros.zeroDifference (Z.map (translate T)) (inverseMultiplicity m T) τ ell)
      (Ioi (0:ℝ)) := by
    apply ShortWindowDirichletZeros.zeroDifference_continuousOn _ _ hτ
    intro ρ hρ
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hρ
    simpa only [translate_re] using hline z hz
  have hEq := funext (zeroDifference_eq_map Z m T τ ell)
  exact hEq.symm ▸ hOther

theorem uniform_dirichlet_finite_mean (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (W : ℝ), 1 ≤ W → ∀ Z : Finset ℂ,
      (∀ z ∈ Z, z.re = 1/2 ∧ Goldbach.regularizedL χ z = 0 ∧ |z.im| ≤ W+1) →
      ∀ (T τ ell X : ℝ), 0 < τ → τ ≤ 1 → 0 < ell → ell ≤ 1 → 0 < X →
      (∫ x in X..2*X, ‖zeroDifference Z (multiplicity χ) T τ ell x‖^2) ≤
        C * X^2 * ell * Real.log (2*(q:ℝ)*(W+4))^2 := by
  obtain ⟨D, hD, hCount⟩ := uniform_tagged_zero_count hGRH
  let C₀ := 4 * Real.exp 1 * (24*ShortWindowSpectralMean.gaussianMass) *
    (6*(Real.exp (1/2)+1))^2*36*D^2
  have hMass : 0 ≤ ShortWindowSpectralMean.gaussianMass := by
    unfold ShortWindowSpectralMean.gaussianMass
    positivity
  refine ⟨C₀+1, by dsimp [C₀]; positivity, ?_⟩
  intro q _ χ W hW Z hZ T τ ell X hτ hτ1 he he1 hX
  let L := Real.log (2*(q:ℝ)*(W+4))
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hL : 0 ≤ L := by
    dsimp [L]
    apply Real.log_nonneg
    calc
      (1:ℝ) ≤ 2*(1:ℝ)*(1+4) := by norm_num
      _ ≤ _ := by gcongr
  have hline : ∀ ρ ∈ Z.map (translate T), ρ.re = 1/2 := by
    intro ρ hρ
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hρ
    simpa only [translate_re] using (hZ z hz).1
  have hC (t : ℝ) :
      (((tagged (Z.map (translate T)) (inverseMultiplicity (multiplicity χ) T)).filter
        (fun i => |i.1.im-t| ≤ 1)).card : ℝ) ≤ D * L := by
    rw [translated_count]
    exact hCount q χ W hW Z hZ (t-T)
  simp_rw [zeroDifference_eq_map]
  have hh := physical_critical_mean (Z.map (translate T)) (inverseMultiplicity (multiplicity χ) T)
    (B := D*L) (mul_nonneg hD.le hL) hτ hτ1 he he1 hX hline hC
  refine hh.trans ?_
  calc
    _ = C₀*X^2*ell*L^2 := by dsimp only [C₀]; ring
    _ ≤ _ := by gcongr; linarith

theorem uniform_dirichlet_finite_mean_three (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (T : ℝ), 1 ≤ T → ∀ Z : Finset ℂ,
      (∀ z ∈ Z, z.re = 1/2 ∧ Goldbach.regularizedL χ z = 0 ∧ |z.im| ≤ T+1) →
      ∀ (D τ ell X : ℝ), 0 < τ → τ ≤ 1 → 0 < ell → ell ≤ 1 → 0 < X →
      (∫ x in X..3*X, ‖zeroDifference Z (multiplicity χ) D τ ell x‖^2) ≤
        C * X^2 * ell * Real.log (2*(q:ℝ)*(T+4))^2 := by
  obtain ⟨C, hC, hbound⟩ := uniform_dirichlet_finite_mean hGRH
  refine ⟨5*C, by positivity, ?_⟩
  intro q _ χ T hT Z hZ D τ ell X hτ hτ1 he he1 hX
  let g (x : ℝ) := ‖zeroDifference Z (multiplicity χ) D τ ell x‖^2
  have hg : ContinuousOn g (Ioi (0:ℝ)) :=
    (zeroDifference_continuousOn Z (multiplicity χ) D hτ (fun z hz => (hZ z hz).1)).norm.pow 2
  have hint {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : IntervalIntegrable g volume a b :=
    (hg.mono (show Icc a b ⊆ Ioi (0 : ℝ) from fun x hx => ha.trans_le hx.1)).intervalIntegrable_of_Icc hab
  have h2X : 0 < 2*X := by positivity
  have h12 : X ≤ 2*X := by linarith
  have h23 : 2*X ≤ 3*X := by linarith
  have h24 : 2*X ≤ 2*(2*X) := by linarith
  have h34 : 3*X ≤ 2*(2*X) := by linarith
  have hfirst := hbound q χ T hT Z hZ D τ ell X hτ hτ1 he he1 hX
  have hsecond := hbound q χ T hT Z hZ D τ ell (2*X) hτ hτ1 he he1 h2X
  change (∫ x in X..3*X, g x) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint hX h12) (hint h2X h23)]
  have hsub : (∫ x in 2*X..3*X, g x) ≤ ∫ x in 2*X..2*(2*X), g x :=
    intervalIntegral.integral_mono_interval le_rfl h23 h34
      (Filter.Eventually.of_forall fun x => sq_nonneg _) (hint h2X h24)
  exact (add_le_add hfirst (hsub.trans hsecond)).trans_eq (by ring)

end BalancedShiftedZeros


open Complex Finset MeasureTheory Set
open scoped Interval

noncomputable section

namespace BalancedShiftedSmoothed

open RelativePerronWindow BalancedShiftedContour BalancedShiftedTail
open ShortWindowDirichletZeros (multiplicity)

def pole (D : ℝ) : ℂ := 1 + (D : ℂ) * I

def leftLog {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (D : ℝ) (t : ℝ) : ℂ :=
  shiftedLog χ D (((9/20:ℝ):ℂ)+(t:ℂ)*I)

def smoothed {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (D τ x : ℝ) : ℂ :=
  ∑' n, seriesCoefficient χ D n * GoldbachSmoothing.cutoff x (x*τ) n

/-- The smoothed increment with the principal pole removed, multiplied by 2π. -/
def corrected {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (D τ ell x : ℝ) : ℂ :=
  (2*(Real.pi : ℂ)) *
    (smoothed χ D τ (x*Real.exp ell) - smoothed χ D τ x - Goldbach.principalFlag χ *
      (relativeKernel τ (x*Real.exp ell) (pole D) - relativeKernel τ x (pole D)))

private theorem smoothed_eq_right {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (D : ℝ) {x τ : ℝ} (hx : 0 < x) (hτ : 0 < τ) :
    (2*(Real.pi : ℂ))*smoothed χ D τ x = ∫ t : ℝ, rightIntegrand χ D x (x*τ) t := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc : (2*(Real.pi:ℂ))*((1/(2*Real.pi):ℝ):ℂ) = 1 := by
    push_cast
    field_simp [hπ]
  unfold smoothed
  rw [mellin_shifted_cutoff χ D hx (mul_pos hx hτ),Complex.real_smul,←mul_assoc,hc,one_mul]

private theorem right_interval_integrable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (D : ℝ) {x h : ℝ} (hx : 0 < x) (hh : 0 < h) (lo hi : ℝ) :
    IntervalIntegrable (rightIntegrand χ D x h) volume lo hi :=
  (integrable_rightIntegrand χ D hx hh).intervalIntegrable

set_option maxHeartbeats 1400000 in
/-- One common rectangle gives the smoothed increment with a uniformly bounded omitted part. -/
theorem exists_smoothed_decomposition (hGRH : Goldbach.GRH) :
    ∃ A R : ℝ, 0 < A ∧ 0 < R ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (D X : ℝ), 2 ≤ X → (q:ℝ) ≤ X → |D| ≤ X^2 →
      ∃ lo hi : ℝ, ∃ Z : Finset ℂ, lo ≤ hi ∧
        (∀ t : ℝ, ‖leftLog χ D t‖ ≤ A * Goldbach.logHeight q (t-D)) ∧
        (∀ z ∈ Z, z.re = 1/2 ∧ Goldbach.regularizedL χ z = 0 ∧ |z.im| ≤ 2*X^4+1) ∧
        ∀ ell : ℝ, 0 < ell → ell ≤ 1 → ∀ x ∈ Icc X (3*X),
          ‖corrected χ D (1/X) ell x -
            BalancedGenericLeft.leftWindow (leftLog χ D) lo hi (1/X) ell x +
            (2*(Real.pi : ℂ))*BalancedShiftedZeros.zeroDifference Z (multiplicity χ) D (1/X) ell x‖ ≤ R := by
  obtain ⟨A,B,hA,hB,hCommon⟩ := exists_shifted_rectangle hGRH
  obtain ⟨Tail,hTailPos,hTail⟩ := uniform_relative_right_tail
  let R := 2*Tail + 768*B*cubeBudget
  refine ⟨A,R,hA,by dsimp [R,cubeBudget]; positivity,?_⟩
  intro q _ χ D X hX hq hD
  have hX0 : 0 < X := by linarith
  have hX2 : 4 ≤ X^2 := (show (4:ℝ)=2^2 by norm_num).le.trans
    (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hX 2)
  have hX4 : 4*X^2 ≤ X^4 :=
    (mul_le_mul_of_nonneg_right hX2 (sq_nonneg X)).trans_eq (by ring)
  have hW : |D|+2 ≤ X^4 := by linarith
  obtain ⟨hLeft,hTchoose⟩ := hCommon q χ D
  obtain ⟨lo,hlo,hi,hhi,Z,hZ,hL,hH,hRect⟩ := hTchoose (X^4) hW
  have hLH : lo ≤ hi := by linarith [hlo.2,hhi.1]
  have hZactual : ∀ z ∈ Z, z.re = 1/2 ∧ Goldbach.regularizedL χ z = 0 ∧ |z.im| ≤ 2*X^4+1 := by
    intro z hz
    obtain ⟨hr,hzero,hlow,hup⟩ := hZ z hz
    exact ⟨hr,hzero,abs_le.mpr ⟨by linarith [hlo.1,le_abs_self D],
      by linarith [hhi.2,neg_abs_le D]⟩⟩
  refine ⟨lo,hi,Z,hLH,hLeft,hZactual,?_⟩
  intro ell he he1 x hx
  let τ := 1/X
  let y := x * Real.exp ell
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hWidth (z : ℝ) : z*τ=z/X := by simp only [τ,div_eq_mul_inv,one_mul]
  have hx0 := hX0.trans_le hx.1
  have hy0 : 0 < y := by dsimp [y]; positivity
  have hyL : X ≤ y := by
    have hexp : 1 ≤ Real.exp ell := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr he.le
    exact hx.1.trans (by simpa only [y,mul_one] using mul_le_mul_of_nonneg_left hexp hx0.le)
  have hxR : x ≤ (3*Real.exp 1)*X := by
    have h1 : 1 ≤ Real.exp 1 := by simpa using Real.exp_le_exp.mpr (by norm_num : (0:ℝ)≤1)
    exact hx.2.trans (by nlinarith [mul_le_mul_of_nonneg_left h1 (show 0≤3*X by positivity)])
  have hyR : y ≤ (3*Real.exp 1)*X := by
    dsimp only [y]
    calc
      _ ≤ (3*X)*Real.exp 1 := mul_le_mul hx.2 (Real.exp_le_exp.mpr he1)
        (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  let K (s : ℂ) := relativeKernel τ y s - relativeKernel τ x s
  have hK : AnalyticOnNhd ℂ K {s : ℂ | 0 < s.re} :=
    (relativeKernel_analytic hy0 hτ).sub (relativeKernel_analytic hx0 hτ)
  let H (t : ℝ) := horizontalWindow χ D x (x*τ) y (y*τ) t
  let tail (z : ℝ) := (∫ t : ℝ, rightIntegrand χ D z (z*τ) t) -
    ∫ t in lo..hi, rightIntegrand χ D z (z*τ) t
  have hCut :
      (∫ t in lo..hi, rightIntegrand χ D y (y*τ) t) -
        (∫ t in lo..hi, rightIntegrand χ D x (x*τ) t) =
      ∫ t in lo..hi, shiftedLog χ D (2+(t:ℂ)*I) * K (2+(t:ℂ)*I) := by
    rw [← intervalIntegral.integral_sub (right_interval_integrable χ D hy0 (mul_pos hy0 hτ) lo hi)
      (right_interval_integrable χ D hx0 (mul_pos hx0 hτ) lo hi)]
    apply intervalIntegral.integral_congr
    intro t _
    change shiftedLog χ D (2+(t:ℂ)*I) * GoldbachSmoothing.kernel y (y*τ) (2+(t:ℂ)*I) -
      shiftedLog χ D (2+(t:ℂ)*I) * GoldbachSmoothing.kernel x (x*τ) (2+(t:ℂ)*I) = _
    unfold K relativeKernel
    simp only [mul_sub]
  have hRect' : (∫ t in lo..hi, shiftedLog χ D (2+(t:ℂ)*I) * K (2+(t:ℂ)*I)) =
      BalancedGenericLeft.leftWindow (leftLog χ D) lo hi τ ell x +
      (2*(Real.pi:ℂ)) * (Goldbach.principalFlag χ * K (pole D) - BalancedShiftedZeros.zeroDifference Z (multiplicity χ) D τ ell x) +
      I * (H lo - H hi) := hRect K hK
  have hCorrected : corrected χ D τ ell x =
      (∫ t : ℝ, rightIntegrand χ D y (y*τ) t) -
      (∫ t : ℝ, rightIntegrand χ D x (x*τ) t) -
      (2*(Real.pi:ℂ))*Goldbach.principalFlag χ*K (pole D) := by
    rw [← smoothed_eq_right χ D hy0 hτ, ← smoothed_eq_right χ D hx0 hτ]
    unfold corrected
    change (2*(Real.pi:ℂ)) *
      (smoothed χ D τ y - smoothed χ D τ x - Goldbach.principalFlag χ*K (pole D)) = _
    ring
  have hE : corrected χ D τ ell x - BalancedGenericLeft.leftWindow (leftLog χ D) lo hi τ ell x +
      (2*(Real.pi:ℂ))*BalancedShiftedZeros.zeroDifference Z (multiplicity χ) D τ ell x =
      (tail y-tail x) + I*(H lo-H hi) := by
    rw [hCorrected]
    have hsplit :
        (∫ t : ℝ, rightIntegrand χ D y (y*τ) t) - (∫ t : ℝ, rightIntegrand χ D x (x*τ) t) =
          ((∫ t in lo..hi, rightIntegrand χ D y (y*τ) t) -
            ∫ t in lo..hi, rightIntegrand χ D x (x*τ) t) + (tail y-tail x) := by
      unfold tail
      abel
    rw [hsplit,hCut,hRect']
    ring
  have hTailX : ‖tail x‖ ≤ Tail := by
    simpa only [tail,hWidth] using hTail q χ D X x lo hi hX hx.1 hxR hlo.2 hhi.1
  have hTailY : ‖tail y‖ ≤ Tail := by
    simpa only [tail,hWidth] using hTail q χ D X y lo hi hX hyL hyR hlo.2 hhi.1
  have hAbslo : X^4 ≤ |lo| := (show X^4≤ -lo by linarith [hlo.2]).trans (neg_le_abs lo)
  have hAbshi : X^4 ≤ |hi| := hhi.1.trans (le_abs_self hi)
  have hAdjust (t : ℝ) (ht : X^4 ≤ |t|)
      (h : ∀ σ ∈ Icc (9/20:ℝ) 2, ‖shiftedLog χ D ((σ:ℂ)+(t:ℂ)*I)‖ ≤
        B * Goldbach.logHeight q (t-D)^2) :
      ∀ σ ∈ Icc (9/20:ℝ) 2, ‖shiftedLog χ D ((σ:ℂ)+(t:ℂ)*I)‖ ≤
        (4*B) * Goldbach.logHeight q t^2 := by
    intro σ hσ
    have hhD : |D| ≤ |t| := hD.trans ((by linarith : X^2 ≤ X^4).trans ht)
    have hp : 0 ≤ Goldbach.logHeight q (t-D) := (Goldbach.logHeight_ge_one q _).trans' (by norm_num)
    have hsq := pow_le_pow_left₀ hp (logHeight_mellin_le_twice q hhD) 2
    exact (h σ hσ).trans ((mul_le_mul_of_nonneg_left hsq hB.le).trans_eq (by ring))
  have hBot : ‖H lo‖ ≤ 384*B*cubeBudget := by
    simpa only [H,hWidth,show (384*B:ℝ)=96*(4*B) by ring] using
      horizontalWindow_bound χ D hX hq hx.1 hxR hyL hyR
        (show 0≤4*B by positivity) hAbslo (hAdjust lo hAbslo hL)
  have hTop : ‖H hi‖ ≤ 384*B*cubeBudget := by
    simpa only [H,hWidth,show (384*B:ℝ)=96*(4*B) by ring] using
      horizontalWindow_bound χ D hX hq hx.1 hxR hyL hyR
        (show 0≤4*B by positivity) hAbshi (hAdjust hi hAbshi hH)
  change ‖corrected χ D τ ell x - BalancedGenericLeft.leftWindow (leftLog χ D) lo hi τ ell x +
      (2*(Real.pi:ℂ))*BalancedShiftedZeros.zeroDifference Z (multiplicity χ) D τ ell x‖ ≤ R
  rw [hE]
  calc
    _ ≤ ‖tail y-tail x‖ + ‖I*(H lo-H hi)‖ := norm_add_le _ _
    _ ≤ (‖tail y‖+‖tail x‖)+(‖H lo‖+‖H hi‖) := by
      rw [norm_mul,norm_I,one_mul]
      exact add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
    _ ≤ _ := by dsimp [R]; linarith

private theorem mean_square_of_parts {a b R : ℝ} (hab : a ≤ b) (hR : 0 ≤ R)
    (F U V : ℝ → ℂ)
    (hU : IntervalIntegrable (fun x => ‖U x‖^2) volume a b)
    (hV : IntervalIntegrable (fun x => ‖V x‖^2) volume a b)
    (hE : ∀ x ∈ Icc a b, ‖F x-U x+(2*(Real.pi:ℂ))*V x‖ ≤ R) :
    (∫ x in a..b, ‖F x‖^2) ≤
      3*((∫ x in a..b, ‖U x‖^2)+(2*Real.pi)^2*(∫ x in a..b, ‖V x‖^2)+(b-a)*R^2) := by
  let c := (2*Real.pi : ℝ)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hcNorm : ‖(2*(Real.pi:ℂ))‖ = c := by
    norm_num [c,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg Real.pi_pos.le]
  have hdom (x : ℝ) (hx : x ∈ Ioc a b) :
      ‖F x‖^2 ≤ 3*(‖U x‖^2+c^2*‖V x‖^2+R^2) := by
    let E := F x-U x+(2*(Real.pi:ℂ))*V x
    have hFp : F x = (E+U x) - (2*(Real.pi:ℂ))*V x := by dsimp [E]; ring
    have hn : ‖F x‖ ≤ R+‖U x‖+c*‖V x‖ := by
      rw [hFp]
      calc
        _ ≤ ‖E+U x‖+‖(2*(Real.pi:ℂ))*V x‖ := norm_sub_le _ _
        _ ≤ (‖E‖+‖U x‖)+c*‖V x‖ := by
          rw [norm_mul,hcNorm]
          exact add_le_add (norm_add_le _ _) le_rfl
        _ ≤ _ := by linarith [hE x (Ioc_subset_Icc_self hx)]
    have hsq : ‖F x‖^2 ≤ (R+‖U x‖+c*‖V x‖)^2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hn
    have h1 := sq_nonneg (R - ‖U x‖)
    have h2 := sq_nonneg (R - c * ‖V x‖)
    have h3 := sq_nonneg (‖U x‖ - c * ‖V x‖)
    exact hsq.trans (by nlinarith)
  have hIConst : IntervalIntegrable (fun _ : ℝ => R^2) volume a b := intervalIntegrable_const
  have hI := ((hU.add (hV.const_mul (c^2))).add hIConst).const_mul (3:ℝ)
  have hIne : (∫ x in a..b, ‖F x‖^2) ≤ ∫ x in a..b, 3*(‖U x‖^2+c^2*‖V x‖^2+R^2) := by
    rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab]
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _)
      hI.1 ((ae_restrict_mem measurableSet_Ioc).mono hdom)
  refine hIne.trans_eq ?_
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (hU.add (hV.const_mul (c^2))) hIConst,
    intervalIntegral.integral_add hU (hV.const_mul (c^2)),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul]

set_option maxHeartbeats 1000000 in
/-- The smoothed short-window mean square, uniform in the modulus and the character. -/
theorem uniform_smoothed_mean (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (D X ell : ℝ), 2 ≤ X → (q:ℝ) ≤ X → |D| ≤ X^2 → 0 < ell → 1/(6*X) ≤ ell → ell ≤ 1 →
      (∫ x in X..3*X, ‖corrected χ D (1/X) ell x‖^2) ≤
        C*X^2*ell*Real.log (24*(q:ℝ)*X)^2 := by
  obtain ⟨A,R,hA,hR,hDec⟩ := exists_smoothed_decomposition hGRH
  obtain ⟨CZ,hCZ,hZero⟩ := BalancedShiftedZeros.uniform_dirichlet_finite_mean_three hGRH
  obtain ⟨CL,hCL,hLeft⟩ := BalancedGenericLeft.leftWindow_mean_bound
  let AL := CL*(9*(2*Real.pi)*(10*A*(Real.exp 1+1))^2*16)
  let AZ := (2*Real.pi)^2*(16*CZ)
  let AR := 12*R^2
  refine ⟨3*(AL+AZ+AR),by dsimp [AL,AZ,AR]; positivity,?_⟩
  intro q _ χ D X ell hX hqx hD he heLow he1
  obtain ⟨lo,hi,Z,hLH,hLeftLog,hZ,hE⟩ := hDec q χ D X hX hqx hD
  let L := Real.log (24*(q:ℝ)*X)
  let τ := 1/X
  let U := BalancedGenericLeft.leftWindow (leftLog χ D) lo hi τ ell
  let V := BalancedShiftedZeros.zeroDifference Z (multiplicity χ) D τ ell
  have hX0 : 0 < X := by linarith
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hq0 : 0 ≤ (q:ℝ) := by positivity
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτ1 : τ ≤ 1 := (div_le_iff₀ hX0).2 (by linarith)
  have hX3 : X ≤ 3*X := by linarith
  have hT : (1:ℝ) ≤ 2*X^4 := by nlinarith [one_le_pow₀ (show (1:ℝ) ≤ X by linarith) (n:=4)]
  have hScale : 1 ≤ (6*X)*ell := by
    have h := (div_le_iff₀ (by positivity : (0:ℝ)<6*X)).mp heLow
    simpa only [mul_comm] using h
  have hL1 : 1 ≤ L := by
    have hArg : 2*(q:ℝ)*(2+|X|) ≤ 24*(q:ℝ)*X := by
      rw [abs_of_pos hX0]
      have h : 2+X ≤ 12*X := by linarith
      nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 2*(q:ℝ) by positivity)]
    exact (Goldbach.logHeight_ge_one q X).trans (Real.log_le_log (by positivity) hArg)
  have hL0 : 0 ≤ L := by linarith
  let Q : ℝ := (q:ℝ)*(2+|D|)
  have hQ : 1 ≤ Q := by
    change 1 ≤ (q:ℝ)*(2+|D|)
    nlinarith [abs_nonneg D, mul_nonneg (sub_nonneg.mpr hq) (abs_nonneg D)]
  have hF : Continuous (leftLog χ D) := continuous_shifted_left q χ D hGRH
  have hLeftBound (t : ℝ) : ‖leftLog χ D t‖ ≤ A * Real.log (2*Q*(2+|t|)) :=
    (hLeftLog t).trans (mul_le_mul_of_nonneg_left (logHeight_mellin_le q D t) hA.le)
  have hLeftLog0 : 0 ≤ Real.log (4*Q/ell) :=
    Real.log_nonneg ((le_div_iff₀ he).2 (by linarith))
  have hLeftLogL : Real.log (4*Q/ell) ≤ 4*L := by
    have hInv : 1/ell ≤ 6*X := (div_le_iff₀ he).2 (by nlinarith only [hScale])
    have hX2 : (2:ℝ) ≤ X^2 := by nlinarith [sq_nonneg (X-2)]
    have hQcap : Q ≤ 2*(q:ℝ)*X^2 := by
      dsimp only [Q]
      calc
        _ ≤ (q:ℝ)*(2*X^2) := mul_le_mul_of_nonneg_left (by linarith) hq0
        _ = _ := by ring
    have hcap : 4*Q/ell ≤ 48*(q:ℝ)*X^3 := calc
      _ = (4*Q)*(1/ell) := by ring
      _ ≤ (4*(2*(q:ℝ)*X^2))*(6*X) := by gcongr
      _ = _ := by ring
    have hdom : 48*(q:ℝ)*X^3 ≤ (24*(q:ℝ)*X)^4 := by
      have hA0 : 2 ≤ 24*(q:ℝ) := by linarith
      have hA1 : 1 ≤ 24*(q:ℝ)*X := by nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hX)]
      calc
        _ ≤ (24*(q:ℝ)*X)^3 := by
          rw [mul_pow]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          calc
            _ = 2*(24*(q:ℝ)) := by ring
            _ ≤ (24*(q:ℝ))*(24*(q:ℝ)) :=
              mul_le_mul_of_nonneg_right hA0 (by positivity)
            _ = (24*(q:ℝ))^2 := by ring
            _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
        _ ≤ _ := pow_le_pow_right₀ hA1 (by decide)
    have h := Real.log_le_log (show 0 < 4*Q/ell by positivity) (hcap.trans hdom)
    simpa only [L,Real.log_pow,Nat.cast_ofNat] using h
  have hZeroLog0 : 0 ≤ Real.log (2*(q:ℝ)*(2*X^4+4)) := by
    apply Real.log_nonneg
    calc
      (1:ℝ) ≤ 2*(1:ℝ)*(1+4) := by norm_num
      _ ≤ _ := by gcongr
  have hX4 : 4 ≤ X^4 := by
    exact (show (4:ℝ) ≤ 2^4 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hX 4)
  have hZeroArg : 2*(q:ℝ)*(2*X^4+4) ≤ (24*(q:ℝ)*X)^4 := by
    calc
      _ ≤ (6*(q:ℝ))*X^4 := by
        have hh := mul_le_mul_of_nonneg_left (add_le_add_left hX4 (X^4)) (show 0 ≤ 2*(q:ℝ) by positivity)
        nlinarith
      _ ≤ (6*(q:ℝ))^4 * X^4 :=
        mul_le_mul_of_nonneg_right
          (by simpa only [pow_one] using pow_le_pow_right₀ (show 1≤6*(q:ℝ) by linarith) (by norm_num : 1≤4))
          (by positivity)
      _ = (6*(q:ℝ)*X)^4 := by ring
      _ ≤ _ := by
        have hxq : (6*(q:ℝ)*X) ≤ 24*(q:ℝ)*X :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num : (6:ℝ) ≤ 24) hq0) hX0.le
        exact pow_le_pow_left₀ (by positivity) hxq 4
  have hZeroLogL : Real.log (2*(q:ℝ)*(2*X^4+4)) ≤ 4*L := by
    have h := Real.log_le_log (by positivity : 0 < 2*(q:ℝ)*(2*X^4+4)) hZeroArg
    simpa only [L, Real.log_pow, Nat.cast_ofNat] using h
  have hPow : (3*X) ^ (19/10 : ℝ) ≤ 9*X^2 := by
    calc
      _ ≤ (3*X)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = _ := by
        rw [show (2:ℝ) = (2:ℕ) by norm_num, Real.rpow_natCast]
        ring
  have hLbound : (∫ x in X..3*X, ‖U x‖^2) ≤ AL*X^2*ell*L^2 := by
    refine (hLeft Q hQ (leftLog χ D) hF A lo hi τ ell X hA.le hLH hτ hτ1 he he1 hX0 hLeftBound).trans ?_
    have hS := (sq_le_sq₀ hLeftLog0 (show 0≤4*L by positivity)).2 hLeftLogL
    calc
      _ ≤ CL*((9*X^2)*(2*Real.pi)*((10*A*(Real.exp 1+1))^2*ell*(4*L)^2)) := by
        gcongr
      _ = _ := by dsimp [AL]; ring
  have hZbound : (2*Real.pi)^2*(∫ x in X..3*X, ‖V x‖^2) ≤ AZ*X^2*ell*L^2 := by
    have h := hZero q χ (2*X^4) hT Z hZ D τ ell X hτ hτ1 he he1 hX0
    have hS := (sq_le_sq₀ hZeroLog0 (by positivity : 0≤4*L)).2 hZeroLogL
    calc
      _ ≤ (2*Real.pi)^2*(CZ*X^2*ell*(4*L)^2) :=
        mul_le_mul_of_nonneg_left
          (h.trans (mul_le_mul_of_nonneg_left hS (show 0 ≤ CZ*X^2*ell by positivity))) (sq_nonneg _)
      _ = _ := by dsimp [AZ]; ring
  have hErr : (3*X-X)*R^2 ≤ AR*X^2*ell*L^2 := by
    have hLsq : 1 ≤ L^2 := by nlinarith [sq_nonneg (L-1)]
    have hSize : (3*X-X) ≤ 12*X^2*ell := by
      nlinarith [mul_le_mul_of_nonneg_left hScale (show 0≤2*X by positivity)]
    calc
      _ ≤ (12*X^2*ell)*R^2 := mul_le_mul_of_nonneg_right hSize (sq_nonneg _)
      _ = AR*X^2*ell*1 := by dsimp [AR]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hLsq (by dsimp [AR]; positivity)
  have hSub : Icc X (3*X) ⊆ Ioi (0:ℝ) := fun x hx => hX0.trans_le hx.1
  have hIU : IntervalIntegrable (fun x => ‖U x‖^2) volume X (3*X) :=
    (((BalancedGenericLeft.leftWindow_continuousOn (leftLog χ D) hF hLH hτ).norm.pow 2).mono hSub)
      |>.intervalIntegrable_of_Icc hX3
  have hIV : IntervalIntegrable (fun x => ‖V x‖^2) volume X (3*X) :=
    (((BalancedShiftedZeros.zeroDifference_continuousOn Z (multiplicity χ) D hτ (fun z hz => (hZ z hz).1)).norm.pow 2).mono hSub)
      |>.intervalIntegrable_of_Icc hX3
  have h := mean_square_of_parts hX3 hR.le (corrected χ D τ ell) U V hIU hIV (hE ell he he1)
  refine h.trans ?_
  calc
    _ ≤ 3*(AL*X^2*ell*L^2 + AZ*X^2*ell*L^2 + AR*X^2*ell*L^2) := by
      nlinarith [hLbound,hZbound,hErr]
    _ = _ := by ring


end BalancedShiftedSmoothed

open Complex MeasureTheory Set Filter
open scoped Interval Topology

noncomputable section

namespace BalancedShiftedFixedSmoothed

open BalancedShiftedSmoothed ShortWindowScaleTransfer RelativePerronWindow

theorem smoothed_continuousOn {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (D : ℝ)
    {τ : ℝ} (hτ : 0 < τ) : ContinuousOn (smoothed χ D τ) (Ioi (0:ℝ)) := by
  intro x hx
  have hx0 : 0 < x := hx
  let N := ⌊2*x*(1+τ)⌋₊
  let f (y : ℝ) : ℂ := ∑ n ∈ Finset.range (N+1),
    BalancedShiftedContour.seriesCoefficient χ D n * GoldbachSmoothing.cutoff y (y*τ) n
  have hEach (n : ℕ) : ContinuousAt
      (fun y : ℝ => GoldbachSmoothing.cutoff y (y*τ) n) x := by
    unfold GoldbachSmoothing.cutoff GoldbachSmoothing.triangle
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · exact Complex.ofReal_ne_zero.mpr (mul_pos hx0 hτ).ne'
  have hf : ContinuousAt f x := by
    unfold f
    fun_prop
  have hEq : f =ᶠ[𝓝 x] smoothed χ D τ := by
    filter_upwards [isOpen_Ioo.mem_nhds (show x ∈ Ioo (0:ℝ) (2*x) from ⟨hx0,by linarith⟩)]
      with y hy
    symm
    unfold smoothed f
    apply tsum_eq_sum
    intro n hn
    have hN : (N:ℝ)+1 ≤ (n:ℝ) := by
      have hNat : N+1 ≤ n := by simpa only [Finset.mem_range,not_lt] using hn
      exact_mod_cast hNat
    have hTop : 2*x*(1+τ) < (N:ℝ)+1 := Nat.lt_floor_add_one _
    have hCut : y+y*τ ≤ 2*x*(1+τ) := by
      have h := mul_le_mul_of_nonneg_right hy.2.le (show 0≤1+τ by linarith)
      nlinarith
    rw [GoldbachSmoothing.cutoff_eq_zero (mul_nonneg hy.1.le hτ.le)
      (hCut.trans (hTop.le.trans hN)),mul_zero]
  exact (hf.congr hEq).continuousWithinAt

theorem relativePole_continuousOn (D : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ContinuousOn (fun x : ℝ => relativeKernel τ x (pole D)) (Ioi (0:ℝ)) := by
  have hLog : ContinuousOn Real.log (Ioi (0:ℝ)) :=
    Real.continuousOn_log.mono fun x hx => (show 0<x from hx).ne'
  have hC : ContinuousOn (fun x : ℝ =>
      Complex.exp (pole D * (Real.log x : ℂ)) * GoldbachSmoothing.kernel 1 τ (pole D))
      (Ioi (0:ℝ)) :=
    (Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hLog))).mul continuousOn_const
  refine hC.congr ?_
  intro x hx
  have hx0 : 0 < x := hx
  have hRe : 0 < (pole D).re := by simp [pole]
  change relativeKernel τ x (pole D) =
    Complex.exp (pole D * (Real.log x : ℂ)) * GoldbachSmoothing.kernel 1 τ (pole D)
  rw [relativeKernel_eq hx0 hτ hRe, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx0.ne'),
    ← Complex.ofReal_log hx0.le, mul_comm (Real.log x : ℂ) (pole D)]

private def centered {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (D τ x : ℝ) : ℂ :=
  let y := max x 1
  smoothed χ D τ y - Goldbach.principalFlag χ * relativeKernel τ y (pole D)

private theorem centered_continuous {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (D : ℝ)
    {τ : ℝ} (hτ : 0 < τ) : Continuous (centered χ D τ) := by
  have hm : Continuous (fun x : ℝ => max x 1) := continuous_id.max continuous_const
  have hY (x : ℝ) : max x 1 ∈ Ioi (0:ℝ) :=
    zero_lt_one.trans_le (le_max_right x 1)
  have hs := (smoothed_continuousOn χ D hτ).comp_continuous hm hY
  unfold centered
  have hc := (relativePole_continuousOn D hτ).comp_continuous hm hY
  exact hs.sub (continuous_const.mul hc)

private theorem corrected_eq_relative_increment {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (D : ℝ)
    {τ x δ : ℝ} (hτ : 0 < τ) (hx : 1 ≤ x) (hδ : 0 ≤ δ) :
    corrected χ D τ (Real.log (1+δ)) x =
      (2*(Real.pi:ℂ))*(centered χ D τ (x+x*δ)-centered χ D τ x) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hP : 0 < 1+δ := by linarith
  have hE : Real.exp (Real.log (1+δ)) = 1+δ := Real.exp_log hP
  have hy : x * (1+δ) = x+x*δ := by ring
  have hy1 : 1 ≤ x+x*δ := by nlinarith [mul_nonneg hx0.le hδ]
  unfold corrected centered
  dsimp only
  rw [hE, hy,max_eq_left hy1,max_eq_left hx]
  ring

private theorem log_bounds_for_transfer {X h δ : ℝ} (hX : 0 < X) (hh : 1 ≤ h)
    (hδLo : h/(3*X) ≤ δ) (hδHi : δ ≤ 1) :
    0 < Real.log (1+δ) ∧ 1/(6*X) ≤ Real.log (1+δ) ∧ Real.log (1+δ) ≤ δ := by
  have hh0 : 0 < h := zero_lt_one.trans_le hh
  have hδ : 0 < δ := (div_pos hh0 (by positivity)).trans_le hδLo
  have hP : 0 < 1+δ := by linarith
  have hLog := Real.one_sub_inv_le_log_of_pos hP
  have he : 1-(1+δ)⁻¹ = δ/(1+δ) := by
    field_simp [hP.ne']
    ring
  rw [he] at hLog
  have hl : δ/2 ≤ δ/(1+δ) := div_le_div_of_nonneg_left hδ.le hP (by linarith)
  have hu : 1/(6*X) ≤ δ/2 := by
    calc
      _ = (1/(3*X))/2 := by field_simp [hX.ne]; ring
      _ ≤ (h/(3*X))/2 := div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right hh (by positivity)) (by norm_num)
      _ ≤ _ := div_le_div_of_nonneg_right hδLo (by norm_num)
  exact ⟨Real.log_pos (by linarith),hu.trans (hl.trans hLog),
    by simpa using Real.log_le_sub_one_of_pos hP⟩

set_option maxHeartbeats 1200000 in
/-- Fixed additive windows for the relatively smoothed twisted prime count. -/
theorem fixed_smoothed_mean (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (D X h : ℝ), 2 ≤ X → (q:ℝ) ≤ X → |D| ≤ X^2 → 1 ≤ h → h ≤ X/3 →
      (∫ x in X..2*X, ‖smoothed χ D (1/X) (x+h)-smoothed χ D (1/X) x -
        Goldbach.principalFlag χ * (relativeKernel (1/X) (x+h) (pole D) -
          relativeKernel (1/X) x (pole D))‖^2) ≤
        C*h*X*Real.log (24*(q:ℝ)*X)^2 := by
  obtain ⟨C,hC,hMoment⟩ := uniform_smoothed_mean hGRH
  refine ⟨108*C,by positivity,?_⟩
  intro q _ χ D X h hX hq hD hh hh3
  have hX0 : 0 < X := by linarith
  have hh0 : 0 < h := zero_lt_one.trans_le hh
  have hX3 : X ≤ 3*X := by linarith
  have hτ : 0 < 1/X := by positivity
  let a := h/(3*X)
  let b := 3*h/X
  let L := Real.log (24*(q:ℝ)*X)
  let F := centered χ D (1/X)
  have hF : Continuous F := centered_continuous χ D hτ
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hab : a ≤ b := by
    dsimp [a,b]
    apply (div_le_div_iff₀ (by positivity) hX0).2
    nlinarith [mul_nonneg hh0.le hX0.le]
  have hb1 : b ≤ 1 := (div_le_iff₀ hX0).2 (by linarith)
  have hπ : 1 ≤ (2*Real.pi)^2 := by nlinarith [Real.pi_gt_three]
  have hcNorm : ‖(2*(Real.pi:ℂ))‖ = 2*Real.pi := by
    norm_num [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg Real.pi_pos.le]
  have hRel (δ : ℝ) (hδ : δ ∈ Icc a b) : (∫ x in X..3*X, relativeSq F x δ) ≤ C*X^2*b*L^2 := by
    obtain ⟨he,heLow,heHi⟩ := log_bounds_for_transfer hX0 hh hδ.1 (hδ.2.trans hb1)
    have hMean := hMoment q χ D X (Real.log (1+δ)) hX hq hD he heLow (heHi.trans (hδ.2.trans hb1))
    have hEq : (∫ x in X..3*X, ‖corrected χ D (1/X) (Real.log (1+δ)) x‖^2) =
        (2*Real.pi)^2*(∫ x in X..3*X, relativeSq F x δ) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x hx
      have hx' : x ∈ Icc X (3*X) := by simpa only [uIcc_of_le hX3] using hx
      change ‖corrected χ D (1/X) (Real.log (1+δ)) x‖^2 =
        (2*Real.pi)^2 * ‖centered χ D (1/X) (x+x*δ)-centered χ D (1/X) x‖^2
      rw [corrected_eq_relative_increment χ D hτ (by linarith [hx'.1]) (ha0.trans hδ.1),norm_mul,
        hcNorm,mul_pow]
    have hNonneg : 0 ≤ ∫ x in X..3*X, relativeSq F x δ :=
      intervalIntegral.integral_nonneg hX3 fun _ _ => sq_nonneg _
    calc
      _ ≤ (2*Real.pi)^2*(∫ x in X..3*X, relativeSq F x δ) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hπ hNonneg
      _ ≤ C*X^2*Real.log (1+δ)*L^2 := hEq ▸ hMean
      _ ≤ _ := by gcongr; exact heHi.trans hδ.2
  have hOuter : (∫ δ in a..b, ∫ x in X..3*X, relativeSq F x δ) ≤ 9*C*h^2*L^2 := by
    calc
      _ ≤ ∫ _ in a..b, C*X^2*b*L^2 := by
        rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab]
        exact integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun δ => intervalIntegral.integral_nonneg hX3 fun _ _ => sq_nonneg _)
          (intervalIntegrable_const (c := C*X^2*b*L^2) (a := a) (b := b)).1
          ((ae_restrict_mem measurableSet_Ioc).mono fun δ hδ => hRel δ (Ioc_subset_Icc_self hδ))
      _ = (b-a)*(C*X^2*b*L^2) := by rw [intervalIntegral.integral_const,smul_eq_mul]
      _ ≤ b*(C*X^2*b*L^2) := mul_le_mul_of_nonneg_right (by linarith) (by
        have hb : 0 ≤ b := ha0.trans hab
        positivity)
      _ = _ := by dsimp [b]; field_simp [hX0.ne']; ring
  have hScale := fixed_window_le_relative_mean hF hX0 hh0 (by linarith)
  have hBound : (∫ x in X..2*X, incrementSq F x h) ≤ 108*C*h*X*L^2 := by
    apply le_of_mul_le_mul_left _ hh0
    calc
      _ ≤ _ := hScale
      _ ≤ (12*X)*(9*C*h^2*L^2) := mul_le_mul_of_nonneg_left hOuter (by positivity)
      _ = _ := by ring
  refine le_trans ?_ hBound
  apply le_of_eq
  apply intervalIntegral.integral_congr
  intro x hx
  have hx' : x ∈ Icc X (2*X) := by
    simpa only [uIcc_of_le (show X≤2*X by linarith)] using hx
  have hx1 : 1 ≤ x := by linarith [hx'.1]
  have hy1 : 1 ≤ x+h := by linarith
  change ‖smoothed χ D (1/X) (x+h)-smoothed χ D (1/X) x -
      Goldbach.principalFlag χ * (relativeKernel (1/X) (x+h) (pole D) -
          relativeKernel (1/X) x (pole D))‖^2 =
    ‖centered χ D (1/X) (x+h)-centered χ D (1/X) x‖^2
  simp only [centered,max_eq_left hx1,max_eq_left hy1]
  congr 2
  push_cast
  ring

end BalancedShiftedFixedSmoothed


open Complex MeasureTheory Set
open scoped Interval

noncomputable section

namespace BalancedShiftedFixedSharp

open BalancedShiftedSmoothed BalancedShiftedFixedSmoothed RelativePerronWindow
open BalancedShiftedContour

def polePrimitive (D x : ℝ) : ℂ := (x : ℂ)^(pole D) / pole D

theorem integral_phase_eq (D a b : ℝ) :
    (∫ y in a..b, (y : ℂ)^((D:ℂ)*I)) = polePrimitive D b - polePrimitive D a := by
  have hRe : (-1:ℝ) < ((D:ℂ)*I).re := by norm_num
  rw [integral_cpow (Or.inl hRe)]
  simp only [polePrimitive, pole, add_comm (1:ℂ) ((D:ℂ)*I)]
  ring

theorem norm_phase {x : ℝ} (hx : 0 < x) (D : ℝ) : ‖(x:ℂ)^((D:ℂ)*I)‖=1 := by
  rw [norm_cpow_eq_rpow_re_of_pos hx]
  simp

theorem pole_average_error (D : ℝ) {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    ‖GoldbachSmoothing.kernel x h (pole D) - polePrimitive D x‖ ≤ h := by
  have hRe : (pole D).re = 1 := by simp [pole]
  have hIn : IntervalIntegrable (fun y : ℝ => (y:ℂ)^(pole D)) volume x (x+h) :=
    intervalIntegral.intervalIntegrable_cpow' (by rw [hRe]; norm_num)
  have hEq : GoldbachSmoothing.kernel x h (pole D) - polePrimitive D x =
      (∫ y in x..x+h, (polePrimitive D y - polePrimitive D x)) / (h:ℂ) := by
    unfold polePrimitive
    rw [GoldbachSmoothing.kernel_eq_interval (by rw [hRe]; norm_num),
      intervalIntegral.integral_sub (hIn.div_const _) intervalIntegrable_const,
      intervalIntegral.integral_div, intervalIntegral.integral_const, Complex.real_smul, add_sub_cancel_left]
    have hs0 : pole D ≠ 0 := fun hz => by simp [hz] at hRe
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hh.ne', hs0] <;> ring
  have hbound (y : ℝ) (hy : y ∈ uIoc x (x+h)) :
      ‖polePrimitive D y - polePrimitive D x‖ ≤ h := by
    rw [uIoc_of_le (by linarith)] at hy
    rw [← integral_phase_eq]
    have hNorm (v : ℝ) (hv : v ∈ uIoc x y) : ‖(v:ℂ)^((D:ℂ)*I)‖ ≤ 1 := by
      rw [uIoc_of_le hy.1.le] at hv
      exact (norm_phase (hx.trans hv.1) D).le
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hNorm).trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hy.1.le),one_mul]
    linarith [hy.2]
  rw [hEq,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
  refine (div_le_iff₀ hh).2 ((intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans ?_)
  have hlen : |x+h-x|=h := by rw [add_sub_cancel_left,abs_of_pos hh]
  rw [hlen]

def sharp {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (D x : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (⌊x⌋₊+1), seriesCoefficient χ D n

def sharpWindow {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (D x h : ℝ) : ℂ :=
  sharp χ D (x+h) - sharp χ D x - Goldbach.principalFlag χ * (polePrimitive D (x+h)-polePrimitive D x)

private def smoothWindow {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (D X x h : ℝ) : ℂ :=
  smoothed χ D (1/X) (x+h) - smoothed χ D (1/X) x -
    Goldbach.principalFlag χ * (relativeKernel (1/X) (x+h) (pole D) - relativeKernel (1/X) x (pole D))

private theorem base_coefficient_le_log {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {Y : ℝ} (hY : 1 ≤ Y) {n : ℕ} (hnY : (n:ℝ) ≤ Y) :
    ‖GoldbachSmoothing.twistedCoefficient χ n‖ ≤ Real.log Y := by
  by_cases hn : n=0
  · rw [hn,GoldbachSmoothing.twistedCoefficient_zero,norm_zero]
    exact Real.log_nonneg hY
  · have hpos : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hM := ArithmeticFunction.vonMangoldt_nonneg (n := n)
    unfold GoldbachSmoothing.twistedCoefficient
    rw [Pi.mul_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hM]
    calc
      _ ≤ 1 * ArithmeticFunction.vonMangoldt n :=
        mul_le_mul_of_nonneg_right (χ.norm_le_one _) hM
      _ ≤ Real.log n := by simpa only [one_mul] using ArithmeticFunction.vonMangoldt_le_log (n := n)
      _ ≤ _ := Real.log_le_log hpos hnY

private theorem coefficient_le_log {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (D : ℝ)
    {Y : ℝ} (hY : 1 ≤ Y) {n : ℕ} (hnY : (n:ℝ) ≤ Y) :
    ‖seriesCoefficient χ D n‖ ≤ Real.log Y := by
  by_cases hn : n=0
  · subst n
    simpa only [seriesCoefficient_zero,norm_zero] using Real.log_nonneg hY
  unfold seriesCoefficient
  have hnR : (0:ℝ) < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hnorm : ‖(n:ℂ)^((D:ℂ)*I)‖=1 := by
    simpa only [Complex.ofReal_natCast] using norm_phase hnR D
  rw [norm_mul, hnorm, mul_one]
  exact base_coefficient_le_log χ hY hnY

private theorem smoothed_sub_sharp_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (D : ℝ)
    {X x : ℝ} (hX : 2 ≤ X) (hx : x ∈ Icc X (3*X)) :
    ‖smoothed χ D (1/X) x - sharp χ D x‖ ≤ 4*Real.log (6*X) := by
  have hX0 : 0 < X := by linarith
  have hx0 := hX0.trans_le hx.1
  let w := x*(1/X)
  have hw : 0 < w := by dsimp [w]; positivity
  have hw3 : w ≤ 3 := by
    dsimp [w]
    rw [one_div,← div_eq_mul_inv]
    exact (div_le_iff₀ hX0).2 (by linarith [hx.2])
  have hY : 1 ≤ 6*X := by linarith
  have hComp : ∀ n : ℕ, (n:ℝ) ≤ x+w →
      ‖seriesCoefficient χ D n‖ ≤ Real.log (6*X) :=
    fun n hn => coefficient_le_log χ D hY (hn.trans (by linarith [hw3,hx.2]))
  have h := RelativePerronWindow.real_cutoff_sub_sharp (seriesCoefficient χ D)
    hx0.le hw (Real.log_nonneg hY) hComp
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith [hw3]) (Real.log_nonneg hY))

private theorem norm_flag_le_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ‖Goldbach.principalFlag χ‖ ≤ 1 := by
  classical
  unfold Goldbach.principalFlag
  split <;> simp

private theorem error_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (D : ℝ)
    {X x h : ℝ} (hX : 2 ≤ X) (hh : 1 ≤ h) (hh3 : h ≤ X/3) (hx : x ∈ Icc X (2*X)) :
    ‖sharpWindow χ D x h - smoothWindow χ D X x h‖ ≤ 14*Real.log (24*(q:ℝ)*X) := by
  have hX0 : 0 < X := by linarith
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hLog : Real.log (6*X) ≤ Real.log (24*(q:ℝ)*X) :=
    Real.log_le_log (by positivity) (by
      have hhq : (6:ℝ) ≤ 24*(q:ℝ) := by linarith
      exact mul_le_mul_of_nonneg_right hhq hX0.le)
  have h1 : 1 ≤ Real.log (24*(q:ℝ)*X) := by
    have hArg : 2*(q:ℝ)*(2+|X|) ≤ 24*(q:ℝ)*X := by
      rw [abs_of_pos hX0]
      nlinarith [mul_le_mul_of_nonneg_left (show 2+X ≤ 12*X by linarith)
        (show 0 ≤ 2*(q:ℝ) by positivity)]
    exact (Goldbach.logHeight_ge_one q X).trans (Real.log_le_log (by positivity) hArg)
  have hXat : x ∈ Icc X (3*X) := ⟨hx.1,by linarith [hx.2]⟩
  have hYat : x+h ∈ Icc X (3*X) := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hSmX := smoothed_sub_sharp_bound χ D hX hXat
  have hSmY := smoothed_sub_sharp_bound χ D hX hYat
  let E (y : ℝ) := relativeKernel (1/X) y (pole D) - polePrimitive D y
  have hE : sharpWindow χ D x h - smoothWindow χ D X x h =
      (sharp χ D (x+h)-smoothed χ D (1/X) (x+h))-(sharp χ D x-smoothed χ D (1/X) x) +
        Goldbach.principalFlag χ * (E (x+h)-E x) := by
    unfold sharpWindow smoothWindow E
    ring
  have hPole (y : ℝ) (hy : y ∈ Icc X (3*X)) : ‖E y‖ ≤ 3 := by
    have hy0 := hX0.trans_le hy.1
    have hv : ‖E y‖ ≤ y*(1/X) := pole_average_error D hy0 (by positivity)
    apply hv.trans
    rw [one_div,←div_eq_mul_inv,div_le_iff₀ hX0]
    exact hy.2
  have hP : ‖Goldbach.principalFlag χ*(E (x+h)-E x)‖ ≤ 6 := by
    rw [norm_mul]
    exact (mul_le_mul (norm_flag_le_one χ) ((norm_sub_le _ _).trans (add_le_add (hPole _ hYat) (hPole _ hXat)))
      (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
  rw [hE]
  calc
    _ ≤ ‖(sharp χ D (x+h)-smoothed χ D (1/X) (x+h))-(sharp χ D x-smoothed χ D (1/X) x)‖ +
      ‖Goldbach.principalFlag χ * (E (x+h)-E x)‖ := norm_add_le _ _
    _ ≤ (‖sharp χ D (x+h)-smoothed χ D (1/X) (x+h)‖+
      ‖sharp χ D x-smoothed χ D (1/X) x‖)+6 := add_le_add (norm_sub_le _ _) hP
    _ ≤ _ := by rw [norm_sub_rev (sharp χ D (x+h)),norm_sub_rev (sharp χ D x)]
                linarith

set_option maxHeartbeats 750000 in
/-- The sharp fixed-window mean square for a single twisted Mangoldt sum. -/
theorem fixed_mellin_mean (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (D X h : ℝ), 2 ≤ X → (q:ℝ) ≤ X → |D| ≤ X^2 → 1 ≤ h → h ≤ X/3 →
      (∫ x in X..2*X, ‖sharpWindow χ D x h‖^2) ≤ C*h*X*Real.log (24*(q:ℝ)*X)^2 := by
  obtain ⟨C,hC,hMean⟩ := fixed_smoothed_mean hGRH
  refine ⟨2*(C+196),by positivity,?_⟩
  intro q _ χ D X h hX hq hD hh hh3
  let L := Real.log (24*(q:ℝ)*X)
  have hX0 : 0 < X := by linarith
  have hX2 : X ≤ 2*X := by linarith
  have hh0 : 0 ≤ h := by linarith
  have hq1 : 1 ≤ (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hL : 0 ≤ L := by
    dsimp [L]
    apply Real.log_nonneg
    calc
      (1:ℝ) ≤ 24*(1:ℝ)*2 := by norm_num
      _ ≤ _ := by gcongr
  have hs := smoothed_continuousOn χ D (show 0<1/X by positivity)
  have hs' : ContinuousOn (fun x => smoothed χ D (1/X) (x+h)) (Ioi (0:ℝ)) :=
    hs.comp (continuous_id.add continuous_const).continuousOn
      (fun x hx => show (0:ℝ) < x+h from add_pos_of_pos_of_nonneg (show 0<x from hx) hh0)
  have hR := relativePole_continuousOn D (τ:=1/X) (by positivity)
  have hR' : ContinuousOn (fun x => relativeKernel (1/X) (x+h) (pole D)) (Ioi (0:ℝ)) :=
    hR.comp (continuous_id.add continuous_const).continuousOn
      (fun x hx => show (0:ℝ) < x+h from add_pos_of_pos_of_nonneg (show 0<x from hx) hh0)
  have hSmooth : ContinuousOn (smoothWindow χ D X · h) (Ioi (0:ℝ)) :=
    (hs'.sub hs).sub (continuousOn_const.mul (hR'.sub hR))
  have hInt : IntervalIntegrable (fun x => ‖smoothWindow χ D X x h‖^2) volume X (2*X) :=
    ((hSmooth.norm.pow 2).mono (show Icc X (2*X) ⊆ Ioi (0:ℝ) from
      fun x hx => hX0.trans_le hx.1)).intervalIntegrable_of_Icc hX2
  have hdom (x : ℝ) (hx : x ∈ Ioc X (2*X)) :
      ‖sharpWindow χ D x h‖^2 ≤ 2*(‖smoothWindow χ D X x h‖^2+(14*L)^2) := by
    have hErr := error_bound χ D hX hh hh3 (Ioc_subset_Icc_self hx)
    have hT : ‖sharpWindow χ D x h‖ ≤ ‖smoothWindow χ D X x h‖ + 14*L := by
      calc
        _ = ‖smoothWindow χ D X x h + (sharpWindow χ D x h-smoothWindow χ D X x h)‖ := by abel_nf
        _ ≤ ‖smoothWindow χ D X x h‖ + ‖sharpWindow χ D x h - smoothWindow χ D X x h‖ :=
          norm_add_le _ _
        _ ≤ _ := add_le_add (le_refl _) hErr
    have hsquare := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hT
    exact hsquare.trans (by nlinarith [sq_nonneg (‖smoothWindow χ D X x h‖ - 14*L)])
  have hCInt : IntervalIntegrable (fun _ : ℝ => (14*L)^2) volume X (2*X) :=
    intervalIntegrable_const
  have hBound : (∫ x in X..2*X, ‖sharpWindow χ D x h‖^2) ≤
      ∫ x in X..2*X, 2*(‖smoothWindow χ D X x h‖^2+(14*L)^2) := by
    rw [intervalIntegral.integral_of_le hX2,intervalIntegral.integral_of_le hX2]
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _)
      ((hInt.add hCInt).const_mul (2:ℝ)).1 ((ae_restrict_mem measurableSet_Ioc).mono hdom)
  calc
    _ ≤ _ := hBound
    _ = 2*((∫ x in X..2*X, ‖smoothWindow χ D X x h‖^2)+X*(14*L)^2) := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hInt hCInt,
        intervalIntegral.integral_const,smul_eq_mul]
      ring
    _ ≤ 2*((C*h*X*L^2)+h*(X*(14*L)^2)) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add (hMean q χ D X h hX hq hD hh hh3)
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hh (by positivity : 0≤X*(14*L)^2)))
        (by norm_num)
    _ = _ := by dsimp [L]; ring

end BalancedShiftedFixedSharp

end
end
end
end
end
end
end
end BalancedMellinMeanCheckSection

section BalancedShiftedResiduesSection

open Complex Finset MeasureTheory Set
open scoped ComplexConjugate Interval

noncomputable section

namespace BalancedShiftedResidues

private theorem conj_eq_inverse_input {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {b : ZMod q} (hb : IsUnit b) :
    conj (χ b) = χ b⁻¹ := by
  have hUnit : b * ((hb.unit⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
    simpa only [hb.unit_spec] using hb.unit.mul_inv
  have hInv : b⁻¹ = ((hb.unit⁻¹ : (ZMod q)ˣ) : ZMod q) :=
    ZMod.inv_eq_of_mul_eq_one q b _ hUnit
  have hRing : Ring.inverse b = ((hb.unit⁻¹ : (ZMod q)ˣ) : ZMod q) :=
    (congrArg Ring.inverse hb.unit_spec.symm).trans (Ring.inverse_unit _)
  rw [← RCLike.star_def,MulChar.star_apply',MulChar.inv_apply,hRing,← hInv]

private def transform {q : ℕ} [NeZero q] (E : ZMod q → ℂ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ a : ZMod q, χ a * E a

private theorem transform_product {q : ℕ} [NeZero q] (E : ZMod q → ℂ)
    (χ : DirichletCharacter ℂ q) :
    transform E χ * conj (transform E χ) =
      ∑ a : ZMod q, ∑ b : ZMod q, (E a*conj (E b))*(χ a*conj (χ b)) := by
  rw [transform,map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  rw [map_mul]
  ring

theorem residue_parseval {q : ℕ} [NeZero q] (E : ZMod q → ℂ)
    (hSupport : ∀ a : ZMod q, ¬ IsUnit a → E a=0) :
    (∑ χ : DirichletCharacter ℂ q, ‖transform E χ‖^2) =
      (q.totient:ℝ) * ∑ a : ZMod q, ‖E a‖^2 := by
  classical
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj']
  have hSwap : (∑ χ : DirichletCharacter ℂ q, transform E χ*conj (transform E χ)) =
      ∑ a : ZMod q, ∑ b : ZMod q, (E a*conj (E b)) *
        ∑ χ : DirichletCharacter ℂ q, χ a*conj (χ b) := by
    simp_rw [transform_product,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.sum_comm]
  rw [hSwap,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have hInner (b : ZMod q) :
      (E a*conj (E b))*(∑ χ : DirichletCharacter ℂ q, χ a*conj (χ b)) =
        if b=a then (q.totient:ℂ)*(E a*conj (E a)) else 0 := by
    by_cases hb : IsUnit b
    · have hχ : (∑ χ : DirichletCharacter ℂ q, χ a*conj (χ b)) =
          if b=a then (q.totient:ℂ) else 0 := by
        calc
          _ = ∑ χ : DirichletCharacter ℂ q, χ b⁻¹ * χ a := by
            apply Finset.sum_congr rfl
            intro χ hχ
            rw [conj_eq_inverse_input χ hb, mul_comm]
          _ = _ := DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) hb a
      rw [hχ]
      by_cases he : b=a
      · subst b
        simp only [ite_true]
        ring
      · simp [he]
    · by_cases he : b=a
      · subst b
        simp [hSupport _ hb]
      · simp [he,hSupport _ hb]
  simp_rw [hInner]
  simp

/-- A prime logarithmic initial sum in one residue class, with a real endpoint. -/
def residuePrefix (q : ℕ) (T x : ℝ) (a : ZMod q) : ℂ :=
  ∑ n ∈ Finset.range (⌊x⌋₊+1),
    if (n : ZMod q)=a then (ArithmeticFunction.vonMangoldt n:ℂ)*(n:ℂ)^((T:ℂ)*I) else 0

def residueWindow (q : ℕ) (T x h : ℝ) (a : ZMod q) : ℂ := by
  classical
  exact if IsUnit a then residuePrefix q T (x+h) a - residuePrefix q T x a -
    (BalancedShiftedFixedSharp.polePrimitive T (x+h)-BalancedShiftedFixedSharp.polePrimitive T x)/(q.totient:ℂ) else 0

private theorem transform_prefix {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T x : ℝ) :
    (∑ a : ZMod q, χ a * residuePrefix q T x a) = BalancedShiftedFixedSharp.sharp χ T x := by
  unfold residuePrefix BalancedShiftedFixedSharp.sharp
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    BalancedShiftedContour.seriesCoefficient, GoldbachSmoothing.twistedCoefficient,Pi.mul_apply,mul_assoc]

private theorem sum_character {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    (∑ a : ZMod q, χ a) = (q.totient:ℂ)*Goldbach.principalFlag χ := by
  classical
  by_cases hχ : χ=1
  · rw [hχ]
    simp [MulChar.sum_one_eq_card_units,ZMod.card_units_eq_totient,Goldbach.principalFlag]
  · rw [MulChar.sum_eq_zero_of_ne_one hχ]
    simp [Goldbach.principalFlag,hχ]

private theorem transform_window {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T x h : ℝ) :
    transform (residueWindow q T x h) χ = BalancedShiftedFixedSharp.sharpWindow χ T x h := by
  have ht : transform (residueWindow q T x h) χ =
      ∑ a : ZMod q, χ a * (residuePrefix q T (x+h) a-residuePrefix q T x a -
        (BalancedShiftedFixedSharp.polePrimitive T (x+h)-BalancedShiftedFixedSharp.polePrimitive T x)/(q.totient:ℂ)) := by
    apply Finset.sum_congr rfl
    intro a ha
    by_cases hu : IsUnit a
    · simp [residueWindow,hu]
    · simp [residueWindow,hu,MulChar.map_nonunit χ hu]
  have hp : (q.totient:ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
  rw [ht,BalancedShiftedFixedSharp.sharpWindow]
  simp only [mul_sub,Finset.sum_sub_distrib,transform_prefix]
  rw [← Finset.sum_mul,sum_character]
  push_cast
  field_simp [hp]

theorem window_residue_parseval {q : ℕ} [NeZero q] (T x h : ℝ) :
    (q.totient:ℝ) * (∑ a : ZMod q, ‖residueWindow q T x h a‖^2) =
      ∑ χ : DirichletCharacter ℂ q, ‖BalancedShiftedFixedSharp.sharpWindow χ T x h‖^2 := by
  have h := residue_parseval (residueWindow q T x h)
    (fun a ha => by simp [residueWindow,ha])
  simpa only [transform_window] using h.symm

private def genericPrefix (f : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (⌊x⌋₊+1), f n

private theorem prefix_increment_integrable_sq (f : ℕ → ℂ) (c : ℝ → ℂ)
    {a b h : ℝ} (hab : a ≤ b) (hh : 0 ≤ h) (hc : ContinuousOn c (Icc a b)) :
    IntervalIntegrable (fun x => ‖genericPrefix f (x+h)-genericPrefix f x-c x‖^2) volume a b := by
  let N := ⌊b+h⌋₊
  let R := ∑ n ∈ Finset.range (N+1), ‖f n‖
  have hPrefix : Measurable (genericPrefix f) :=
    (measurable_of_countable (fun k : ℕ => ∑ n ∈ Finset.range (k+1), f n)).comp Nat.measurable_floor
  have hM : Measurable (fun x => genericPrefix f (x+h)-genericPrefix f x) := by fun_prop
  have hC : AEStronglyMeasurable c ((volume : Measure ℝ).restrict (Ioc a b)) :=
    (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hD := ((hM.aestronglyMeasurable.sub hC).norm.pow 2)
  obtain ⟨P,hBound⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hB (y : ℝ) (hy : y ≤ b+h) : ‖genericPrefix f y‖ ≤ R := by
    have hN : ⌊y⌋₊ ≤ N := Nat.floor_mono hy
    exact (norm_sum_le _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
        (fun _ _ _ => norm_nonneg _))
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc a b)) := ⟨by
      rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top⟩
  have hK : Integrable (fun _ : ℝ => (2*R+max P 0)^2) ((volume : Measure ℝ).restrict (Ioc a b)) :=
    integrable_const _
  refine hK.mono' hD ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hXY : x+h ≤ b+h := by linarith [hx.2]
  have hXB : x ≤ b+h := by linarith [hx.2]
  have hN : ‖genericPrefix f (x+h)-genericPrefix f x-c x‖ ≤ 2*R+max P 0 := by
    have hNorm := (norm_sub_le (genericPrefix f (x+h)-genericPrefix f x) (c x)).trans
      (add_le_add (norm_sub_le _ _) le_rfl)
    linarith [hB (x+h) hXY,hB x hXB,(hBound x (Ioc_subset_Icc_self hx)).trans (le_max_left P (0:ℝ))]
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hN

private theorem continuous_primitive (T : ℝ) :
    ContinuousOn (BalancedShiftedFixedSharp.polePrimitive T) (Ioi (0:ℝ)) := by
  let s := BalancedShiftedSmoothed.pole T
  have hLog : ContinuousOn Real.log (Ioi (0:ℝ)) :=
    Real.continuousOn_log.mono fun x hx => (show 0<x from hx).ne'
  have hE : ContinuousOn (fun x : ℝ => Complex.exp (Complex.ofReal (Real.log x) * s) / s)
      (Ioi (0:ℝ)) :=
    (Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn hLog).mul continuousOn_const)).div_const s
  refine hE.congr ?_
  intro x hx
  have hx0 : 0 < x := hx
  exact congrArg (fun z : ℂ => z/s) (by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx0.ne'),←Complex.ofReal_log hx0.le])

private theorem continuous_primitive_difference (T : ℝ) {a b h : ℝ} (ha : 0<a) (hh : 0≤h) :
    ContinuousOn (fun x => BalancedShiftedFixedSharp.polePrimitive T (x+h) -
      BalancedShiftedFixedSharp.polePrimitive T x) (Icc a b) := by
  have hset : Icc a b ⊆ Ioi (0:ℝ) := fun x hx => ha.trans_le hx.1
  have hT := continuous_primitive T
  exact (hT.comp (continuous_id.add continuous_const).continuousOn
    (fun x hx => show 0 < x+h from add_pos_of_pos_of_nonneg (hset hx) hh)).sub (hT.mono hset)

theorem residue_integrable_sq (q : ℕ) (u : ZMod q) (T : ℝ) {a b h : ℝ}
    (ha : 0<a) (hab : a ≤ b) (hh : 0 ≤ h) :
    IntervalIntegrable (fun x => ‖residueWindow q T x h u‖^2) volume a b := by
  classical
  by_cases hu : IsUnit u
  · simp only [residueWindow,hu,ite_true]
    exact prefix_increment_integrable_sq (fun n : ℕ =>
      if (n:ZMod q)=u then (ArithmeticFunction.vonMangoldt n:ℂ)*(n:ℂ)^((T:ℂ)*I) else 0)
      _ hab hh ((continuous_primitive_difference T ha hh).div_const _)
  · simp only [residueWindow,hu,ite_false,norm_zero]
    exact intervalIntegrable_const

private theorem twisted_integrable_sq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ)
    {a b h : ℝ} (ha : 0<a) (hab : a ≤ b) (hh : 0 ≤ h) :
    IntervalIntegrable (fun x => ‖BalancedShiftedFixedSharp.sharpWindow χ T x h‖^2) volume a b :=
  prefix_increment_integrable_sq (BalancedShiftedContour.seriesCoefficient χ T) _ hab hh
    (continuousOn_const.mul (continuous_primitive_difference T ha hh))

/-- Prachar's fixed-window mean square in the range used by the low-convolution reduction. -/
theorem residue_fixed_window_mean (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (T X h : ℝ),
      2 ≤ X → (q:ℝ) ≤ X → |T| ≤ X^2 → 1 ≤ h → h ≤ X/3 →
      (∑ a : ZMod q, ∫ x in X..2*X, ‖residueWindow q T x h a‖^2) ≤
        C*h*X*Real.log (24*(q:ℝ)*X)^2 := by
  obtain ⟨C,hC,hBound⟩ := BalancedShiftedFixedSharp.fixed_mellin_mean hGRH
  refine ⟨C,hC,?_⟩
  intro q _ T X h hX hq hT hh hh3
  have hX2 : X ≤ 2*X := by linarith
  have hh0 : 0 ≤ h := by linarith
  have hIp : (q.totient:ℝ) * (∑ a : ZMod q, ∫ x in X..2*X, ‖residueWindow q T x h a‖^2) =
      (∑ χ : DirichletCharacter ℂ q, ∫ x in X..2*X, ‖BalancedShiftedFixedSharp.sharpWindow χ T x h‖^2) := by
    rw [← intervalIntegral.integral_finsetSum (fun a _ => residue_integrable_sq q a T (by linarith : 0<X) hX2 hh0),
      ← intervalIntegral.integral_finsetSum (fun χ _ => twisted_integrable_sq χ T (by linarith : 0<X) hX2 hh0),
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    exact window_residue_parseval T x h
  have hCard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have hSum : (∑ χ : DirichletCharacter ℂ q, ∫ x in X..2*X, ‖BalancedShiftedFixedSharp.sharpWindow χ T x h‖^2) ≤
      (q.totient:ℝ)*(C*h*X*Real.log (24*(q:ℝ)*X)^2) := by
    calc
      _ ≤ ∑ χ : DirichletCharacter ℂ q, C*h*X*Real.log (24*(q:ℝ)*X)^2 :=
        Finset.sum_le_sum fun χ _ => hBound q χ T X h hX hq hT hh hh3
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hCard]
  have hp : 0 < (q.totient:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  exact le_of_mul_le_mul_left (hIp.le.trans hSum) hp


end BalancedShiftedResidues

end
end BalancedShiftedResiduesSection

section BalancedWindowSamplingSection

open Finset MeasureTheory
open scoped Interval Classical

namespace BalancedGoldbach

theorem sample_card_le {ι κ : Type*} (rows : Finset ι) (probes : Finset κ)
    (f : ι → κ → ℂ) {c R : ℝ} (hc : 0 < c)
    (hR : ∑ i ∈ rows, ∑ j ∈ probes, ‖f i j‖^2 ≤ R) :
    ((rows.filter (fun i => ∃ j ∈ probes, c ≤ ‖f i j‖)).card:ℝ) ≤ R/c^2 := by
  let bad := rows.filter (fun i => ∃ j ∈ probes, c ≤ ‖f i j‖)
  apply (le_div_iff₀ (sq_pos_of_pos hc)).2
  change (bad.card:ℝ)*c^2 ≤ R
  calc
    _ = ∑ _i ∈ bad, c^2 := by simp [nsmul_eq_mul]
    _ ≤ ∑ i ∈ bad, ∑ j ∈ probes, ‖f i j‖^2 := by
      apply sum_le_sum
      intro i hi
      obtain ⟨j,hj,hij⟩ := (mem_filter.mp hi).2
      exact (pow_le_pow_left₀ hc.le hij 2).trans
        (single_le_sum (fun k _ => sq_nonneg ‖f i k‖) hj)
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)).trans hR

/-- Rounding a initial sum to the preceding point of the sampling grid leaves
strictly fewer than one step's worth of summands. -/
theorem round_prefix_down {h u L : ℕ} (hL : 0 < L) (hu : u ≤ h) :
    ∃ k ∈ range (h/L+1), k*L ≤ u ∧ u < k*L+L := by
  refine ⟨u/L,mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hu)),Nat.div_mul_le_self _ _,?_⟩
  have h := Nat.mod_add_div u L
  have hm := Nat.mod_lt u hL
  rw [Nat.mul_comm L (u/L)] at h
  omega

/-- Compare integer start values of a initial sum discrepancy to its continuous
short-window mean by integrating the local rounding error. -/
theorem sample_square_sum_le (a : ℝ) (n : ℕ) (f : ℝ → ℂ) {E : ℝ}
    (hE : 0 ≤ E)
    (hInt : IntervalIntegrable (fun x => ‖f x‖^2) volume a (a+n))
    (hRound : ∀ j ∈ range n,
      ∀ᵐ x ∂volume.restrict (Set.Icc (a+(j:ℝ)) (a+((j+1:ℕ):ℝ))), ‖f (a+j)-f x‖ ≤ E) :
    ∑ j ∈ range n, ‖f (a+j)‖^2 ≤
      2*(∫ x in a..a+n, ‖f x‖^2) + 2*(n:ℝ)*E^2 := by
  let u := fun j : ℕ => a+(j:ℝ)
  have hCellBounds (j : ℕ) (hj : j < n) :
      a ≤ u j ∧ u j ≤ u (j+1) ∧ u (j+1) ≤ a+n := by
    have h : (j:ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hj
    dsimp only [u]
    push_cast
    constructor
    · exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    exact ⟨by linarith,by linarith⟩
  have hCellInt (j : ℕ) (hj : j < n) :
      IntervalIntegrable (fun x => ‖f x‖^2) volume (u j) (u (j+1)) := by
    obtain ⟨h1,h2,h3⟩ := hCellBounds j hj
    apply hInt.mono_set
    rw [Set.uIcc_of_le h2, Set.uIcc_of_le (by linarith : a ≤ a+(n:ℝ))]
    exact Set.Icc_subset_Icc h1 h3
  have hCell (j : ℕ) (hj : j ∈ range n) :
      ‖f (u j)‖^2 ≤ ∫ x in u j..u (j+1), 2*(‖f x‖^2+E^2) := by
    have hv := (hCellBounds j (mem_range.mp hj)).2.1
    have hInt' := ((hCellInt j (mem_range.mp hj)).add (intervalIntegrable_const (c:=E^2))).const_mul (2:ℝ)
    have h := intervalIntegral.integral_mono_ae_restrict hv intervalIntegrable_const hInt' (by
      filter_upwards [hRound j hj] with x hx
      have hg : ‖f (u j)‖ ≤ ‖f x‖+E := by
        simpa only [sub_add_cancel] using
          (norm_add_le (f (u j)-f x) (f x)).trans (by
            rw [add_comm]; exact add_le_add le_rfl hx)
      exact (pow_le_pow_left₀ (norm_nonneg _) hg 2).trans
        (by nlinarith [sq_nonneg (‖f x‖-E)]))
    rw [intervalIntegral.integral_const,smul_eq_mul] at h
    have hL : u (j+1)-u j=1 := by dsimp [u]; push_cast; ring
    simpa only [hL,one_mul] using h
  calc
    _ ≤ ∑ j ∈ range n, ∫ x in u j..u (j+1), 2*(‖f x‖^2+E^2) := sum_le_sum hCell
    _ = ∫ x in u 0..u n, 2*(‖f x‖^2+E^2) := by
      exact intervalIntegral.sum_integral_adjacent_intervals fun j hj =>
        ((hCellInt j hj).add (intervalIntegrable_const (c:=E^2))).const_mul (2:ℝ)
    _ = _ := by
      simp only [u,Nat.cast_zero,add_zero]
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hInt intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
      ring

end BalancedGoldbach

end BalancedWindowSamplingSection

section BalancedDiscreteMellinSection

open Complex Finset MeasureTheory Set
open scoped Classical Interval

noncomputable section

namespace BalancedGoldbach

open BalancedShiftedResidues
open BalancedShiftedFixedSharp (polePrimitive integral_phase_eq norm_phase)

theorem pole_step {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (T : ℝ) :
    ‖polePrimitive T v - polePrimitive T u‖ ≤ v-u := by
  rw [← integral_phase_eq]
  have hnorm (t : ℝ) (ht : t ∈ uIoc u v) : ‖(t:ℂ)^((T:ℂ)*I)‖ ≤ 1 := by
    rw [uIoc_of_le huv] at ht
    exact (norm_phase (hu.trans ht.1) T).le
  simpa [abs_of_nonneg (sub_nonneg.mpr huv)] using
    intervalIntegral.norm_integral_le_of_norm_le_const hnorm

private theorem prefix_on_unit {q t : ℕ} (r : ZMod q) (T y Y : ℝ)
    (hy : y ∈ Set.Icc (t:ℝ) ((t:ℝ)+1)) (hY : ((t+1:ℕ):ℝ)≤Y) :
    ‖residuePrefix q T y r - residuePrefix q T t r‖ ≤ Real.log Y := by
  have ht : 0 ≤ y := (Nat.cast_nonneg t).trans hy.1
  have htl : t ≤ ⌊y⌋₊ := Nat.le_floor hy.1
  have htu : ⌊y⌋₊ ≤ t+1 := calc
    _ ≤ ⌊((t+1:ℕ):ℝ)⌋₊ := Nat.floor_le_floor (by simpa only [Nat.cast_add,Nat.cast_one] using hy.2)
    _ = _ := Nat.floor_natCast _
  rcases (le_iff_lt_or_eq).mp htu with h | h
  · have hh : ⌊y⌋₊ = t := by omega
    simp only [residuePrefix,hh,Nat.floor_natCast,sub_self,norm_zero]
    exact Real.log_nonneg ((by exact_mod_cast (show 1≤t+1 by omega) : (1:ℝ)≤(t+1:ℕ)).trans hY)
  · simp only [residuePrefix,h,Nat.floor_natCast,Finset.sum_range_succ,add_sub_cancel_left]
    split_ifs with hv
    · have hn : 0 < ((t+1:ℕ):ℝ) := by positivity
      rw [norm_mul,show ‖((t+1:ℕ):ℂ)^((T:ℂ)*I)‖=1 by
        simpa only [Complex.ofReal_natCast] using norm_phase hn T,mul_one]
      have hp := ArithmeticFunction.vonMangoldt_nonneg (n:=t+1)
      simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
      exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hn hY)
    · rw [norm_zero]
      exact Real.log_nonneg ((by exact_mod_cast (show 1≤t+1 by omega) : (1:ℝ)≤(t+1:ℕ)).trans hY)

private theorem residue_unit_error {q t u : ℕ} [NeZero q] (r : ZMod q) (T y Y : ℝ)
    (ht : 0 < t) (hy : y ∈ Set.Icc (t:ℝ) ((t:ℝ)+1))
    (hY : ((t+u+1:ℕ):ℝ) ≤ Y) :
    ‖residueWindow q T t u r - residueWindow q T y u r‖ ≤ 2*Real.log Y+2 := by
  by_cases hr : IsUnit r
  · have hy' : y+(u:ℝ) ∈ Set.Icc ((t+u:ℕ):ℝ) (((t+u:ℕ):ℝ)+1) := by
      constructor <;> push_cast <;> linarith [hy.1,hy.2]
    have hY' : ((t+1:ℕ):ℝ) ≤ Y :=
      (Nat.cast_le.mpr (by omega : t+1 ≤ t+u+1)).trans hY
    have hA := prefix_on_unit (t:=t) r T y Y hy hY'
    have hB := prefix_on_unit (t:=t+u) r T (y+u) Y hy' hY
    have htR : 0 < (t:ℝ) := by exact_mod_cast ht
    have hP₁ := pole_step htR hy.1 T
    have hP₂ := pole_step (show 0 < (t:ℝ)+u by positivity)
      (add_le_add hy.1 (le_rfl (a:=(u:ℝ)))) T
    let A := polePrimitive T (y+u)-polePrimitive T y
    let B := polePrimitive T ((t:ℝ)+u)-polePrimitive T t
    have hMain : ‖A-B‖ ≤ 2 := by
      have hEq : A-B=(polePrimitive T (y+u)-polePrimitive T ((t:ℝ)+u)) -
          (polePrimitive T y-polePrimitive T t) := by dsimp [A,B]; ring
      rw [hEq]
      exact (norm_sub_le _ _).trans (by linarith [hP₁,hP₂,hy.2])
    have hden : (1:ℝ)≤q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
    have hM : ‖(A-B)/(q.totient:ℂ)‖≤2 := by
      rw [norm_div,Complex.norm_natCast]
      exact (div_le_self (norm_nonneg _) hden).trans hMain
    simp only [residueWindow,hr,ite_true]
    have hEq : residuePrefix q T ((t:ℝ)+u) r-residuePrefix q T t r-
        B/(q.totient:ℂ) - (residuePrefix q T (y+u) r-residuePrefix q T y r-A/(q.totient:ℂ))
        = ((residuePrefix q T ((t:ℝ)+u) r-residuePrefix q T (y+u) r) -
          (residuePrefix q T t r-residuePrefix q T y r)) +
          (A-B)/(q.totient:ℂ) := by ring
    change ‖residuePrefix q T ((t:ℝ)+u) r-residuePrefix q T t r-
        B/(q.totient:ℂ) - (residuePrefix q T (y+u) r-residuePrefix q T y r-A/(q.totient:ℂ))‖ ≤ _
    rw [hEq]
    have hCmp : ‖(residuePrefix q T ((t:ℝ)+u) r-residuePrefix q T (y+u) r)-
        (residuePrefix q T t r-residuePrefix q T y r)+(A-B)/(q.totient:ℂ)‖ ≤
      ‖residuePrefix q T ((t:ℝ)+u) r-residuePrefix q T (y+u) r‖ +
        ‖residuePrefix q T t r-residuePrefix q T y r‖ + 2 :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) hM)
    apply hCmp.trans
    push_cast at hB
    rw [norm_sub_rev (residuePrefix q T (t:ℝ) r),
      norm_sub_rev (residuePrefix q T ((t:ℝ)+u) r)]
    linarith
  · simp [residueWindow,hr]
    have hNat : 1≤t+u+1 := by omega
    have hMin : (1:ℝ)≤((t+u+1:ℕ):ℝ) := by exact_mod_cast hNat
    have hY1 : 1 ≤ Y := hMin.trans hY
    linarith [Real.log_nonneg hY1]

/-- The residue-class short-window mean for integer starts. The extra term
is an explicit cost for moving the real start by at most one. -/
theorem discrete_residue_mellin_mean (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0<C ∧ ∀ (q : ℕ) [NeZero q] (T : ℝ) (X u : ℕ),
      2≤X → q≤X → |T|≤(X:ℝ)^2 → 1≤u → (u:ℝ)≤(X:ℝ)/3 →
      (∑ a : ZMod q, ∑ j ∈ range X, ‖residueWindow q T ((X:ℝ)+j) u a‖^2) ≤
        2*(C*(u:ℝ)*(X:ℝ)*Real.log (24*(q:ℝ)*(X:ℝ))^2) +
        2*(q:ℝ)*X*(2*Real.log (4*(X:ℝ))+2)^2 := by
  obtain ⟨C,hC,hMean⟩ := BalancedShiftedResidues.residue_fixed_window_mean hGRH
  refine ⟨C,hC,?_⟩
  intro q _ T X u hX hq hT hu huX
  let R := 2*Real.log (4*(X:ℝ))+2
  have hX' : (2:ℝ) ≤ X := by exact_mod_cast hX
  have hXR : (0:ℝ) < X := by linarith
  have hInt : ∀ r : ZMod q, IntervalIntegrable
      (fun x => ‖residueWindow q T x u r‖^2) volume X (2*(X:ℝ)) :=
    fun r => BalancedShiftedResidues.residue_integrable_sq q r T hXR (by linarith) (by positivity)
  have hR : 0 ≤ R := by dsimp [R]; linarith [Real.log_nonneg (by linarith : (1:ℝ)≤4*(X:ℝ))]
  have hsample (r : ZMod q) :
      (∑ j∈range X,‖residueWindow q T ((X:ℝ)+j) u r‖^2) ≤
        2*(∫ x in (X:ℝ)..2*(X:ℝ),‖residueWindow q T x u r‖^2) + 2*(X:ℝ)*R^2 := by
    have hRound : ∀ j ∈ range X, ∀ᵐ y ∂volume.restrict (Set.Icc ((X:ℝ)+(j:ℝ))
        ((X:ℝ)+((j+1:ℕ):ℝ))),
        ‖residueWindow q T ((X:ℝ)+j) u r-residueWindow q T y u r‖ ≤ R := by
      intro j hj
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with y hy
      let t := X+j
      have ht : 0 < t := by have : X≤t := Nat.le_add_right ..; omega
      have hY : ((t+u+1:ℕ):ℝ)≤4*(X:ℝ) := by
        have hjR : ((j+1:ℕ):ℝ)≤X := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hj)
        dsimp only [t]
        push_cast at hjR ⊢
        linarith
      have hy' : y∈Set.Icc (t:ℝ) (((t:ℕ):ℝ)+1) := by
        dsimp only [t]
        push_cast at hy ⊢
        simpa only [add_assoc] using hy
      simpa only [t,Nat.cast_add,R] using residue_unit_error r T y (4*(X:ℝ)) ht hy' hY
    have hU := sample_square_sum_le (X:ℝ) X (fun x => residueWindow q T x u r) hR
      (by simpa only [two_mul] using hInt r) hRound
    simpa only [←two_mul] using hU
  calc
    _ ≤ ∑ r : ZMod q, (2*(∫ x in (X:ℝ)..2*(X:ℝ),‖residueWindow q T x u r‖^2) + 2*(X:ℝ)*R^2) :=
      sum_le_sum fun r _ => hsample r
    _ = 2*(∑ r : ZMod q,∫ x in (X:ℝ)..2*(X:ℝ),‖residueWindow q T x u r‖^2) +
        (q:ℝ)*(2*(X:ℝ)*R^2) := by
      rw [sum_add_distrib,←mul_sum,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
    _ ≤ _ := by
      have h := hMean q T X u hX' (by exact_mod_cast hq) hT (by exact_mod_cast hu) huX
      dsimp only [R]
      nlinarith only [h]

end BalancedGoldbach

end
end BalancedDiscreteMellinSection

section BalancedMellinRationalSection

open Complex Finset
open scoped Classical

noncomputable section

namespace BalancedGoldbach

open BalancedShiftedResidues

theorem root_pow_residue {q : ℕ} [NeZero q] {w : ℂ} (hw : w ^ q = 1) (n : ℕ) :
    w ^ n = w ^ (n : ZMod q).val := by
  rw [ZMod.val_natCast]
  conv_lhs => rw [← Nat.mod_add_div n q]
  rw [pow_add, pow_mul, hw, one_pow, mul_one]

theorem residue_increment (q x h : ℕ) (T : ℝ) (a : ZMod q) :
    residuePrefix q T ((x:ℝ)+h) a - residuePrefix q T x a =
      ∑ n ∈ (Ioc x (x+h)).filter (fun n : ℕ => (n:ZMod q)=a),
        ((ArithmeticFunction.vonMangoldt n:ℝ):ℂ)*(n:ℂ)^((T:ℂ)*I) := by
  classical
  unfold residuePrefix
  rw [←Nat.cast_add,Nat.floor_natCast,Nat.floor_natCast,
      ← Finset.sum_range_add_sum_Ico _ (Nat.add_le_add_right (Nat.le_add_right x h) 1),add_sub_cancel_left,Finset.sum_filter]
  congr 1
  ext n
  simp only [mem_Ico,mem_Ioc]
  omega

theorem mellin_rational_prefix_decompose {q : ℕ} [NeZero q] (x h : ℕ) (T : ℝ)
    {w : ℂ} (hw : w^q=1) :
    (∑ n∈(Ioc x (x+h)).filter (fun n : ℕ => IsUnit (n:ZMod q)),
      (ArithmeticFunction.vonMangoldt n:ℂ)*(n:ℂ)^((T:ℂ)*I)*w^n) =
    ∑ a ∈ (univ : Finset (ZMod q)).filter IsUnit,
      (residueWindow q T x h a +
      (BalancedShiftedFixedSharp.polePrimitive T ((x:ℝ)+h) -
        BalancedShiftedFixedSharp.polePrimitive T x)/(q.totient:ℂ))*w^a.val := by
  let F : ℕ → ℂ := fun n => ((ArithmeticFunction.vonMangoldt n:ℝ):ℂ)*(n:ℂ)^((T:ℂ)*I)
  let P := (univ : Finset (ZMod q)).filter IsUnit
  let A := BalancedShiftedFixedSharp.polePrimitive T ((x:ℝ)+h) -
    BalancedShiftedFixedSharp.polePrimitive T x
  change (∑ n ∈ (Ioc x (x+h)).filter (fun n : ℕ => IsUnit (n:ZMod q)), F n*w^n) =
    ∑ a ∈ P, (residueWindow q T x h a + A/(q.totient:ℂ))*w^a.val
  have hPer (a : ZMod q) (ha : a ∈ P) :
      residueWindow q T x h a + A/(q.totient:ℂ) =
        ∑ n ∈ (Ioc x (x+h)).filter (fun n : ℕ => (n:ZMod q)=a), F n := by
    have hu := (mem_filter.mp ha).2
    simp only [residueWindow,hu,ite_true,A,sub_add_cancel]
    exact residue_increment q x h T a
  calc
    _ = ∑ n ∈ Ioc x (x+h), if IsUnit (n:ZMod q) then F n*w^n else 0 :=
      Finset.sum_filter ..
    _ = ∑ n ∈ Ioc x (x+h), ∑ a ∈ P, if (n:ZMod q)=a then F n*w^a.val else 0 := by
      apply sum_congr rfl
      intro n hn
      rw [sum_ite_eq, root_pow_residue hw n]
      simp [P]
    _ = ∑ a ∈ P, (∑ n ∈ (Ioc x (x+h)).filter (fun n : ℕ => (n:ZMod q)=a),F n)*w^a.val := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a ha
      rw [sum_filter,sum_mul]
      simp only [ite_mul,zero_mul]
    _ = _ := by
      apply sum_congr rfl
      intro a ha
      rw [hPer a ha]
end BalancedGoldbach

end
end BalancedMellinRationalSection

namespace BalancedGoldbach
theorem log_power_cost (X v : ℕ) (hX : 3≤X) (hv : v≤3*X) :
    ((5*(Nat.log 2 v+1):ℕ):ℝ)*Real.log v≤ 70*(Real.log X)^2 := by
  have hx : 0<(X:ℝ) := by exact_mod_cast (by omega : 0<X)
  have hlg : 1≤Real.log X := (Real.le_log_iff_exp_le hx).mpr
    (Real.exp_one_lt_three.le.trans (by exact_mod_cast hX))
  have hm : Real.log v≤2*Real.log X := by
    rcases Nat.eq_zero_or_pos v with rfl | hvp
    · simp only [Nat.cast_zero,Real.log_zero]; linarith only [hlg]
    · apply (Real.log_le_log (Nat.cast_pos.mpr hvp)
        (by exact_mod_cast hv : (v:ℝ)≤(3*X:ℕ))).trans
      rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) hx.ne']
      have h3 := Real.log_le_log (by norm_num : (0:ℝ)<3) (by exact_mod_cast hX : (3:ℝ)≤X)
      linarith only [h3]
  have hd : (Nat.log 2 v:ℝ)≤4*Real.log X := by
    rw [←Real.natFloor_logb_natCast]
    have h2 : (1:ℝ)/2≤Real.log 2 := by linarith [Real.log_two_gt_d9]
    apply (Nat.floor_le (div_nonneg (Real.log_natCast_nonneg _) (by linarith : 0≤Real.log 2))).trans
    apply (div_le_iff₀ (by linarith : 0<Real.log 2)).mpr
    have h := mul_le_mul_of_nonneg_right h2 (show 0≤4*Real.log X by linarith)
    linarith only [hm,h]
  have hc : ((5*(Nat.log 2 v+1):ℕ):ℝ)≤35*Real.log X := by
    push_cast
    linarith only [hd,hlg]
  exact (mul_le_mul hc hm (Real.log_natCast_nonneg _) (by positivity [Real.log_natCast_nonneg X])).trans_eq (by ring)


end BalancedGoldbach
namespace BalancedGoldbach.MajorKernel
noncomputable def phase (t : ℝ) : ℂ := Complex.exp (((2*Real.pi*t:ℝ):ℂ)*Complex.I)

theorem norm_phase (t:ℝ) : ‖phase t‖=1 := Complex.norm_exp_ofReal_mul_I _

end BalancedGoldbach.MajorKernel
namespace GoldbachBalancedLinear
noncomputable def primeWeight (n : ℕ) : ℝ := if Nat.Prime n then Real.log n else 0
end GoldbachBalancedLinear
namespace BalancedShortMajor
open BalancedGoldbach.MajorKernel
noncomputable def arithmeticAmplitude (q : ℕ) : ℂ :=
  ((ArithmeticFunction.moebius q : ℤ):ℂ)/(q.totient:ℂ)
theorem phase_additive (a b : ℝ) : phase (a+b)=phase a*phase b := by
  unfold phase
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_nat (n : ℕ) (a : ℝ) : phase ((n:ℝ)*a)=(phase a)^n :=
by
  unfold phase
  rw [←Complex.exp_nat_mul]
  congr 1
  push_cast
  ring
theorem phase_integer (a : ℤ) : phase (a:ℝ)=1 := by
  unfold phase
  convert Complex.exp_int_mul_two_pi_mul_I a using 2
  push_cast
  ring

end BalancedShortMajor
end


section
open Finset
namespace ShortLinnikCells

/-- A whole cell of width at most Q⁻² fits into a single rational arc. -/
theorem cell_rational (c : ℝ) (Q : ℕ) (hQ : 0 < Q) :
    ∃ r : ℚ, r.den ≤ Q ∧ ∀ t : ℝ, |t-c| ≤ 1/(Q:ℝ)^2 →
      |t-(r:ℝ)| ≤ 2/((Q:ℝ)*r.den) := by
  obtain ⟨r, hr, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le c hQ
  have hp : (0:ℝ) < Q := by exact_mod_cast hQ
  have hd : (0:ℝ) < r.den := by exact_mod_cast r.pos
  have hle : (r.den:ℝ) ≤ Q := by exact_mod_cast hden
  refine ⟨r, hden, fun t ht => ?_⟩
  have hc : |c-(r:ℝ)| ≤ 1/((Q:ℝ)*r.den) := hr.trans (by
    apply one_div_le_one_div_of_le (by positivity)
    gcongr; linarith)
  have ht' : |t-c| ≤ 1/((Q:ℝ)*r.den) := ht.trans (by
    apply one_div_le_one_div_of_le (by positivity)
    rw [sq]; gcongr)
  calc |t-(r:ℝ)| ≤ |t-c|+|c-(r:ℝ)| := abs_sub_le _ _ _
       _ ≤ _ := (add_le_add ht' hc).trans_eq (by ring)

/-- Summing a windowed summation by parts estimate costs a bounded factor if d*h ≤ 1.
B controls the sum of squared initial-sum errors at each common length, on all start points. -/
theorem smooth_variance (Y : Finset ℕ) (h : ℕ) (d B : ℝ)
    (F : ℕ → ℝ) (V : ℕ → ℕ → ℝ)
    (hd : 0 ≤ d) (hB : 0 ≤ B) (hdh : d*h ≤ 1)
    (hV : ∀ u, 1 ≤ u → u ≤ h → ∑ y ∈ Y, V y u ≤ B)
    (hp : ∀ y ∈ Y, F y ≤ 2*V y h +
        2*d^2*(h:ℝ)*∑ j ∈ range h, V y (j+1)) (hh : 1 ≤ h) :
    ∑ y ∈ Y, F y ≤ 4*B := by
  have hs : (∑ j ∈ range h, ∑ y ∈ Y, V y (j+1)) ≤ (h:ℝ)*B := by
    calc _ ≤ ∑ _j ∈ range h, B := by
            apply sum_le_sum
            intro j hj
            exact hV (j+1) (by omega) (mem_range.mp hj)
         _ = _ := by simp
  have hsq := pow_le_pow_left₀ (mul_nonneg hd (Nat.cast_nonneg _)) hdh 2
  have hx : 2*d^2*(h:ℝ)*((h:ℝ)*B) ≤ 2*B := by
    nlinarith only [mul_le_mul_of_nonneg_right hsq hB]
  calc _ ≤ ∑ y ∈ Y, (2*V y h + 2*d^2*(h:ℝ)*∑ j ∈ range h, V y (j+1)) := sum_le_sum hp
       _ = 2*(∑ y ∈ Y, V y h) + 2*d^2*(h:ℝ)*(∑ j ∈ range h, ∑ y ∈ Y, V y (j+1)) := by
           rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm (s := Y) (t := range h)]
       _ ≤ 2*B + 2*d^2*(h:ℝ)*((h:ℝ)*B) := by
           exact add_le_add (mul_le_mul_of_nonneg_left (hV h hh le_rfl) (by norm_num))
             (mul_le_mul_of_nonneg_left hs (by positivity))
       _ ≤ _ := by linarith

theorem exponent_margin : (1:ℝ)/2500 ≤ 347/1000 - Real.log 2 / 2 := by
  linarith only [Real.log_two_lt_d9]

/-- Li–Liu's region at λ=25/32 has radius strictly less than 3/4. -/
theorem region_radius {b : ℝ} (_hb : 0 ≤ b)
    (he : b^2 = ((25/32:ℝ)^2/2)*(1+b)) : b < 3/4 := by
  by_contra! h
  nlinarith only [he, mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ b+3/4-(25/32:ℝ)^2/2 by linarith)]

/-- Cardinality cost of an entire marked family, inclusive of cells touching only at a boundary. -/
theorem marked_cell_count {M : ℕ} (hM : 0 < M) (S : Finset ℕ) {A : Set ℝ}
    (hcover : ∀ i ∈ S, Set.Ioc ((i:ℝ)/M) (((i:ℝ)+1)/M) ⊆ A) :
    ENNReal.ofReal ((S.card:ℝ)/(M:ℝ)) ≤ MeasureTheory.volume A := by
  classical
  let J := fun i : ℕ => Set.Ioc ((i:ℝ)/M) (((i:ℝ)+1)/M)
  have hm : (0:ℝ) < M := by exact_mod_cast hM
  have hd : (S : Set ℕ).PairwiseDisjoint J := by
    intro i hi j hj hij
    apply Set.disjoint_left.mpr
    intro t ht hjt
    change (i:ℝ)/M < t ∧ t ≤ ((i:ℝ)+1)/M at ht
    change (j:ℝ)/M < t ∧ t ≤ ((j:ℝ)+1)/M at hjt
    rcases lt_or_gt_of_ne hij with h | h
    · have h' : (i:ℝ)+1 ≤ j := by exact_mod_cast h
      linarith only [ht.2, hjt.1, div_le_div_of_nonneg_right h' hm.le]
    · have h' : (j:ℝ)+1 ≤ i := by exact_mod_cast h
      linarith only [hjt.2, ht.1, div_le_div_of_nonneg_right h' hm.le]
  have hlen (i : ℕ) : MeasureTheory.volume (J i) = ENNReal.ofReal (1/(M:ℝ)) := by
    rw [show J i = _ from rfl, Real.volume_Ioc]
    congr 1; ring
  have hsub : (⋃ i ∈ S, J i) ⊆ A := by
    simpa only [Set.iUnion_subset_iff] using hcover
  have hvol := MeasureTheory.measure_biUnion_finset (μ := MeasureTheory.volume) hd
    (fun i _ => (measurableSet_Ioc : MeasurableSet (J i)))
  calc ENNReal.ofReal ((S.card:ℝ)/(M:ℝ)) =
        ∑ i ∈ S, MeasureTheory.volume (J i) := by
          simp only [hlen, Finset.sum_const, nsmul_eq_mul]
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; ring
       _ ≤ _ := by simpa only [hvol] using MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsub

/-- A sharp dyadic exponential-moment bound. At each step the two real
projections have opposite signs, with the same remaining terms. -/
theorem dyadic_moment (g : ℝ → ℝ)
    (half : ∀ t, g (t+1/2) = -g t) (bound : ∀ t, |g t| ≤ 1) :
    let orbit := fun n t => ∑ j ∈ range n, g ((2:ℝ)^j*t)
    ∀ n k : ℕ, ∑ a ∈ range (2^(n+k)), Real.exp (Real.log 3 *
      orbit n ((a:ℝ) / (2:ℝ)^(n+k))) ≤
      (2:ℝ)^(n+k)*(5/3:ℝ)^n := by
  dsimp only
  have per (t : ℝ) : g (t+1) = g t := by
    rw [show t+1=t+1/2+1/2 by ring,half,half,neg_neg]
  have perp (t : ℝ) (j : ℕ) : g (t+(j:ℝ))=g t := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.cast_succ,← add_assoc,per,ih]
  have cs : Real.cosh (Real.log 3) = 5/3 := by
    rw [Real.cosh_eq, Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ)<3)]
    norm_num
  have ln : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  intro n
  induction n with
  | zero => intro k; simp
  | succ n ih =>
    intro k
    let B := (2:ℕ)^(n+k)
    have hB : (B:ℝ) = (2:ℝ)^(n+k) := by simp [B]
    have hB0 : (0:ℝ) < B := by rw [hB]; positivity
    let f := fun a : ℕ => Real.exp (Real.log 3 * ∑ j ∈ range (n+1),
                    g ((2:ℝ)^j*((a:ℝ)/(2*(B:ℝ)))))
    let U := fun a : ℕ => ∑ j ∈ range n, g ((2:ℝ)^j*((a:ℝ)/(B:ℝ)))
    have pair (a : ℕ) : f a + f (B+a) ≤ (2*(5/3:ℝ))*Real.exp (Real.log 3*U a) := by
      let x : ℝ := (a:ℝ)/(2*(B:ℝ))
      have ha : ((B+a:ℕ):ℝ)/(2*(B:ℝ)) = x + 1/2 := by
        dsimp [x]; push_cast; field_simp; ring
      have tail (j : ℕ) : (2:ℝ)^(j+1)*x=(2:ℝ)^j*((a:ℝ)/(B:ℝ)) := by
        dsimp [x]; rw [pow_succ]; ring
      have tail' (j : ℕ) : g ((2:ℝ)^(j+1)*(x+1/2))=g ((2:ℝ)^j*((a:ℝ)/(B:ℝ))) := by
        rw [mul_add,tail,show (2:ℝ)^(j+1)*(1/2)=((2^j:ℕ):ℝ) by push_cast; ring,perp]
      have hcos : Real.cosh (Real.log 3 * g x) ≤ 5/3 := by
        rw [← cs, Real.cosh_le_cosh, abs_mul, abs_of_nonneg ln]
        simpa using mul_le_mul_of_nonneg_left (bound x) ln
      rw [Real.cosh_eq] at hcos
      simp only [f,ha,show ((a:ℝ)/(2*(B:ℝ)))=x from rfl,sum_range_succ',pow_zero,one_mul,
        half,tail,tail']
      dsimp only [U] at *
      simp only [mul_add, Real.exp_add, mul_neg]
      nlinarith only [mul_le_mul_of_nonneg_right hcos
        (Real.exp_pos (Real.log 3*(∑ j ∈ range n, g ((2:ℝ)^j*((a:ℝ)/(B:ℝ)))))).le]
    have h2n : (2:ℕ)^(n+1+k) = B+B := by
      dsimp [B]; rw [show n+1+k=(n+k)+1 by omega,pow_succ]; omega
    have h2r : (2:ℝ)^(n+1+k) = 2*(B:ℝ) := by
      rw [hB, show n+1+k=(n+k)+1 by omega,pow_succ,mul_comm]
    rw [h2n,h2r]
    change (∑ a ∈ range (B+B), f a) ≤ _
    rw [sum_range_add,←sum_add_distrib]
    calc _ ≤ ∑ a ∈ range B, (2*(5/3:ℝ))*Real.exp (Real.log 3*U a) := sum_le_sum (fun a _ => pair a)
         _ = (2*(5/3:ℝ))*∑ a ∈ range B, Real.exp (Real.log 3*U a) := (mul_sum ..).symm
         _ ≤ (2*(5/3:ℝ))*((2:ℝ)^(n+k)*(5/3:ℝ)^n) := by
           apply mul_le_mul_of_nonneg_left _ (by norm_num)
           simpa only [U,hB] using ih k
         _ = _ := by rw [hB,pow_succ]; ring

theorem sharp_margin : (1:ℝ)/2000 ≤ (781/1000:ℝ)*Real.log 3 -
    Real.log (5/3) - Real.log 2/2 := by
  rw [Real.log_div (by norm_num : (5:ℝ)≠0) (by norm_num : (3:ℝ)≠0)]
  linarith only [Real.log_three_gt_d9,Real.log_five_lt_d9,Real.log_two_lt_d9]

/-- No short-window condition: this bound applies even for u much bigger than sqrt X. -/
theorem power_bases_in_window {X y u k : ℕ} (hX : 1 ≤ X) (hxy : X ≤ y)
    (hk : 2 ≤ k) (B : Finset ℕ) (hb : ∀ b ∈ B, y < b^k ∧ b^k ≤ y+u) :
    B.card ≤ u / X.sqrt + 1 := by
  classical
  rcases B.eq_empty_or_nonempty with he | hn
  · simp [he]
  let a := B.min' hn
  have ha := B.min'_mem hn
  have hay := (hb a ha).1
  have ha1 : 0 < a := by
    by_contra! h
    have hz : a = 0 := by omega
    rw [hz,zero_pow (by omega : k≠0)] at hay
    omega
  have hs : X.sqrt ≤ a^(k-1) := by
    have hp : a^k ≤ (a^(k-1))^2 := by
      rw [←pow_mul]
      exact Nat.pow_le_pow_right ha1 (by omega)
    exact (Nat.sqrt_le_sqrt (hxy.trans (hay.le.trans hp))).trans_eq (Nat.sqrt_eq' _)
  have hspos : 0 < X.sqrt := (Nat.le_sqrt'.2 (by simpa using hX : 1^2 ≤ X))
  have sub : B ⊆ Icc a (a + u / X.sqrt) := by
    intro b hb'
    have hab : a ≤ b := B.min'_le _ hb'
    have hbtop := (hb b hb').2
    have step : a^k + (b-a)*a^(k-1) ≤ b^k := by
      have haeq : a^k = a*a^(k-1) := by rw [←pow_succ']; congr 1; omega
      have hbeq : b^k = b*b^(k-1) := by rw [←pow_succ']; congr 1; omega
      rw [haeq,hbeq,←Nat.add_mul,Nat.add_sub_of_le hab]
      exact Nat.mul_le_mul_left b (Nat.pow_le_pow_left hab _)
    have hmul := Nat.mul_le_mul_left (b-a) hs
    have hd := (Nat.le_div_iff_mul_le hspos).2 (show (b-a)*X.sqrt ≤ u by omega)
    exact mem_Icc.mpr ⟨hab,by omega⟩
  have hc := card_le_card sub
  rw [Nat.card_Icc, show ∀ v : ℕ, a+v+1-a = v+1 by intro v; omega] at hc
  exact hc

/-- Count a direction on a dyadic grid at the threshold used after rounding. -/
theorem projected_count (g : ℝ → ℝ)
    (half : ∀ t, g (t+1/2) = -g t) (bound : ∀ t, |g t| ≤ 1) (n k : ℕ) :
    let Z := fun a : ℕ => ∑ j ∈ range n, g ((2:ℝ)^j*((a:ℝ)/(2:ℝ)^(n+k)))
    let S := (range (2^(n+k))).filter (fun a => (781/1000:ℝ)*n ≤ Z a)
    (S.card:ℝ) * Real.exp ((781/1000:ℝ)*n*Real.log 3) ≤ (2:ℝ)^(n+k)*(5/3:ℝ)^n := by
  classical
  intro Z S
  let V := fun a : ℕ => Real.exp (Real.log 3 * Z a)
  have hln : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  calc _ = ∑ _a ∈ S, Real.exp ((781/1000:ℝ)*n*Real.log 3) := by simp
       _ ≤ ∑ a ∈ S, V a := by
         apply sum_le_sum
         intro a ha
         change Real.exp _ ≤ Real.exp (Real.log 3 * Z a)
         apply Real.exp_le_exp.mpr
         rw [mul_comm (Real.log 3)]
         exact mul_le_mul_of_nonneg_right (mem_filter.mp ha).2 hln
       _ ≤ ∑ a ∈ range (2^(n+k)), V a :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => (Real.exp_pos _).le)
       _ ≤ _ := dyadic_moment g half bound n k

abbrev Direction := {p : ℂ →L[ℝ] ℝ // ‖p‖ ≤ 1}

/-- One fixed finite set of projections detects large normalized sums at every length. -/
theorem finite_directions :
    ∃ T : Finset Direction, ∀ z : ℂ, ‖z‖ ≤ 1 → (7811/10000:ℝ) ≤ ‖z‖ →
      ∃ p ∈ T, (781/1000:ℝ) < p.val z := by
  let A := Metric.closedBall (0:ℂ) 1 ∩ {z : ℂ | (7811/10000:ℝ) ≤ ‖z‖}
  have hc : IsCompact A := (isCompact_closedBall (0:ℂ) 1).inter_right
    (isClosed_le continuous_const continuous_norm)
  let U := fun p : Direction => {z : ℂ | (781/1000:ℝ) < p.val z}
  have hU (p : Direction) : IsOpen (U p) := isOpen_lt continuous_const p.val.continuous
  have cov : A ⊆ ⋃ p, U p := by
    intro z hz
    obtain ⟨p,hp,hpz⟩ := exists_dual_vector'' ℝ z
    have hz' : (7811/10000:ℝ) ≤ ‖z‖ := hz.2
    exact Set.mem_iUnion.mpr ⟨⟨p,hp⟩,show (781/1000:ℝ) < p z by rw [hpz]; change (781/1000:ℝ) < ‖z‖; linarith⟩
  obtain ⟨T,ht⟩ := hc.elim_finite_subcover U hU cov
  refine ⟨T,fun z hz hlow => ?_⟩
  have hzin : z ∈ A := ⟨by simpa using hz,hlow⟩
  simpa only [Set.mem_iUnion, U, Set.mem_ofPred_eq, exists_prop] using ht hzin

/-- All marked grid points, all sufficiently well aligned directions combined. -/
theorem radial_count (phase : ℝ → ℂ) (half : ∀ t, phase (t+1/2) = -phase t)
    (bound : ∀ t, ‖phase t‖ ≤ 1) :
    ∃ C : ℕ, ∀ n k : ℕ, 0 < n →
    let Z := fun a : ℕ => ∑ j ∈ range n, phase ((2:ℝ)^j*((a:ℝ)/(2:ℝ)^(n+k)))
    let S := (range (2^(n+k))).filter (fun a => (7811/10000:ℝ)*n ≤ ‖Z a‖)
    (S.card:ℝ)*Real.exp ((781/1000:ℝ)*n*Real.log 3) ≤
      C*((2:ℝ)^(n+k)*(5/3:ℝ)^n) := by
  classical
  obtain ⟨T,hT⟩ := finite_directions
  refine ⟨T.card, ?_⟩
  intro n k hn Z S
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  let grid := range (2^(n+k))
  let D := fun p : Direction => grid.filter (fun a => (781/1000:ℝ)*n ≤ p.val (Z a))
  have sub : S ⊆ T.biUnion D := by
    intro a ha
    obtain ⟨hg,hl⟩ := mem_filter.mp ha
    have hu : ‖Z a‖ ≤ n := by
      exact (norm_sum_le ..).trans ((sum_le_sum (fun j (_ : j ∈ range n) => bound _)).trans_eq (by simp))
    have hnorm : ‖(n:ℝ)⁻¹ • Z a‖ = ‖Z a‖ / n := by
      rw [norm_smul,Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
    obtain ⟨p,hp,hz⟩ := hT ((n:ℝ)⁻¹ • Z a)
      (by rw [hnorm, div_le_iff₀ hnr]; linarith) (by rwa [hnorm, le_div_iff₀ hnr])
    rw [map_smul,smul_eq_mul,←div_eq_inv_mul,lt_div_iff₀ hnr] at hz
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hg,hz.le⟩⟩
  let w := Real.exp ((781/1000:ℝ)*n*Real.log 3)
  have hc : (S.card:ℝ) ≤ ∑ p ∈ T, ((D p).card:ℝ) := by
    exact_mod_cast (card_le_card sub).trans (card_biUnion_le ..)
  have he (p : Direction) : ((D p).card:ℝ)*w ≤ (2:ℝ)^(n+k)*(5/3:ℝ)^n := by
    let g := fun t => p.val (phase t)
    have hbound (t : ℝ) : |g t| ≤ 1 := by
      exact (p.val.le_opNorm _).trans ((mul_le_mul_of_nonneg_right p.prop (norm_nonneg _)).trans
        (by simpa using bound t))
    have hproj := projected_count g (by intro t; dsimp only [g]; rw [half,map_neg]) hbound n k
    simpa only [D, Z, grid, g, w, map_sum] using hproj
  calc _ ≤ (∑ p ∈ T, ((D p).card:ℝ))*w := mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
       _ = ∑ p ∈ T, ((D p).card:ℝ)*w := sum_mul ..
       _ ≤ ∑ _p ∈ T, ((2:ℝ)^(n+k)*(5/3:ℝ)^n) := sum_le_sum (fun p _ => he p)
       _ = _ := by simp

noncomputable def e (t : ℝ) : ℂ := Complex.exp (((2*Real.pi*t:ℝ):ℂ)*Complex.I)
noncomputable def G (L : ℕ) (t : ℝ) : ℂ := ∑ j ∈ range L, e ((2:ℝ)^(j+1)*t)

theorem e_half (t : ℝ) : e (t+1/2) = -e t := by
  unfold e
  rw [show 2*Real.pi*(t+1/2) = 2*Real.pi*t+Real.pi by ring,Complex.ofReal_add,add_mul,Complex.exp_add,Complex.exp_pi_mul_I,mul_neg_one]

theorem e_norm (t : ℝ) : ‖e t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem e_difference (s t : ℝ) : ‖e s-e t‖ ≤ 2*Real.pi*|s-t| := by
  have he : e s = e (s-t)*e t := by
    unfold e
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc _ = ‖(e (s-t)-1)*e t‖ := by rw [he]; congr 1; ring
       _ = ‖e (s-t)-1‖ := by rw [norm_mul,e_norm,mul_one]
       _ ≤ |2*Real.pi*(s-t)| := by
         unfold e
         rw [mul_comm _ Complex.I]
         exact Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2*Real.pi*(s-t))
       _ = _ := by rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]

theorem G_distance (L : ℕ) (s t : ℝ) :
    ‖G L s-G L t‖ ≤ (L:ℝ)*(2*Real.pi*(2:ℝ)^L*|s-t|) := by
  unfold G
  rw [←sum_sub_distrib]
  calc _ ≤ ∑ j ∈ range L, ‖e (2^(j+1)*s)-e (2^(j+1)*t)‖ := norm_sum_le ..
       _ ≤ ∑ _j ∈ range L, 2*Real.pi*(2:ℝ)^L*|s-t| := by
         apply sum_le_sum
         intro j hj
         refine (e_difference _ _).trans ?_
         rw [←mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^(j+1)),←mul_assoc]
         exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
           (pow_le_pow_right₀ (by norm_num) (mem_range.mp hj)) (by positivity)) (abs_nonneg _)
       _ = _ := by simp

/-- Count every grid cell meeting the large set in the task, with no restriction on the numerator. -/
theorem task_marked_count :
    ∃ C : ℕ, ∀ L : ℕ, 100000 ≤ L → ∀ S : Finset ℕ,
    let M := (2:ℕ)^(L+20)
    S ⊆ range M →
    (∀ a ∈ S, ∃ t : ℝ, |(a:ℝ)/M-t| ≤ 1/M ∧ (25/32:ℝ)*L ≤ ‖G L t‖) →
    (S.card:ℝ)*Real.exp ((781/1000:ℝ)*(L+1)*Real.log 3) ≤
      C*((M:ℝ)*(5/3:ℝ)^(L+1)) := by
  classical
  obtain ⟨C,hC⟩ := radial_count e e_half (fun t => (e_norm t).le)
  refine ⟨C,?_⟩
  intro L hL S M hS hw
  have hm : (M:ℝ) = (2:ℝ)^L * 1048576 := by dsimp [M]; push_cast; rw [pow_add]; norm_num
  have hp : (0:ℝ) < M := by rw [hm]; positivity
  have hLr : (100000:ℝ) ≤ L := by exact_mod_cast hL
  let Z := fun a : ℕ => ∑ j ∈ range (L+1), e ((2:ℝ)^j*((a:ℝ)/M))
  let D := (range M).filter (fun a => (7811/10000:ℝ)*(L+1) ≤ ‖Z a‖)
  have sub : S ⊆ D := by
    intro a ha
    obtain ⟨t,ht,htG⟩ := hw a ha
    let x := (a:ℝ)/M
    have hwave := G_distance L x t
    have hx : (2:ℝ)^L*|x-t| ≤ 1/1048576 := by
      change |x-t| ≤ 1/(M:ℝ) at ht
      rw [hm] at ht
      have hh := (le_div_iff₀ (by positivity)).mp ht
      linarith
    have hpi := Real.pi_lt_four
    have cost : 2*Real.pi*(2:ℝ)^L*|x-t| ≤ 8/1048576 := by
      nlinarith only [mul_le_mul_of_nonneg_left hx (show 0 ≤ 2*Real.pi by positivity), hpi]
    have hn := norm_sub_norm_le (G L t) (G L x)
    rw [norm_sub_rev] at hn
    have heq : Z a = e x+G L x := by simp only [Z,x,G,sum_range_succ',pow_zero,one_mul]; apply add_comm
    have hz : ‖G L x‖ ≤ ‖Z a‖+1 := by
      have heq' : G L x = Z a-e x := by rw [heq]; abel
      calc _ = ‖Z a-e x‖ := congrArg _ heq'
           _ ≤ _ := (norm_sub_le ..).trans_eq (by rw [e_norm])
    refine mem_filter.mpr ⟨hS ha,?_⟩
    nlinarith only [hn,hwave,htG,hz,hLr,mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg L)]
  have h := hC (L+1) 19 (by omega)
  have h' : (D.card:ℝ)*Real.exp ((781/1000:ℝ)*(L+1)*Real.log 3) ≤ C*((M:ℝ)*(5/3:ℝ)^(L+1)) := by
    simpa only [D,Z,M,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_succ,show L+1+19=L+20 by omega] using h
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card sub) (Real.exp_pos _).le).trans h'

-- The proper-power decomposition and the final weighted comparison below are
-- adapted from BalancedLocalPowers in Conjectures.Cuts.Task880472fb0b5daadb04b588fa.
open ArithmeticFunction
noncomputable def primeWeight (n : ℕ) : ℝ := if n.Prime then Real.log n else 0
def bases (x t k : ℕ) := (range (x+t+1)).filter (fun p => p.Prime ∧ x < p^k ∧ p^k ≤ x+t)
theorem count_proper_powers (x t : ℕ) (hx : 1 ≤ x) :
    ((Ioc x (x+t)).filter (fun n => vonMangoldt n≠primeWeight n)).card≤(t / x.sqrt + 1)*(Nat.log 2 (x+t)+1) := by
  let K := Icc 2 (Nat.log 2 (x+t))
  let B (k : ℕ) := (bases x t k).image (fun p => p^k)
  have hb : (Ioc x (x+t)).filter (fun n => vonMangoldt n≠primeWeight n) ⊆ K.biUnion B := by
    intro n hn
    obtain ⟨hn,hbad⟩ := mem_filter.mp hn
    have hI := mem_Ioc.mp hn
    have hnp : ¬n.Prime := by
      intro hp
      apply hbad
      simp only [primeWeight,hp,ite_true,vonMangoldt_apply_prime hp]
    have hne : vonMangoldt n≠0 := by
      simpa [primeWeight,hnp] using hbad
    obtain ⟨k,hkL,hk,p,hp',heq,hp⟩ := (isPrimePow_nat_iff_bounded_log n).mp (vonMangoldt_ne_zero_iff.mp hne)
    have hk2 : 2≤k := by
      by_contra! hh
      have h1 : k=1 := by omega
      apply hnp
      simpa [heq,h1] using hp
    have hpK : p∈bases x t k := by
      have hpN : p≤n := by
        rw [heq]
        simpa only [pow_one] using Nat.pow_le_pow_right hp.pos (show 1≤k by omega)
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), hp, by simpa [←heq] using hI.1,
        by simpa [←heq] using hI.2⟩
    exact mem_biUnion.mpr ⟨k,mem_Icc.mpr ⟨hk2,hkL.trans (Nat.log_mono_right hI.2)⟩,mem_image.mpr ⟨p,hpK,heq.symm⟩⟩
  calc
    _ ≤ ∑ k∈K,(B k).card := (card_le_card hb).trans card_biUnion_le
    _ ≤ ∑ _k∈K,(t / x.sqrt + 1) := sum_le_sum fun k hk => card_image_le.trans
      (power_bases_in_window hx le_rfl (mem_Icc.mp hk).1 (bases x t k)
        (fun b hb => (mem_filter.mp hb).2.2))
    _ ≤ _ := by
      simp only [sum_const, smul_eq_mul,K,Nat.card_Icc]
      rw [mul_comm (t / x.sqrt + 1)]
      exact Nat.mul_le_mul_right _ (by omega)

theorem prime_weight_error (x t : ℕ) (hx : 1 ≤ x) (w : ℕ→ℂ)
    (hw : ∀ n∈Ioc x (x+t), ‖w n‖≤1) :
    ‖(∑ n∈Ioc x (x+t),(vonMangoldt n:ℂ)*w n)-
      (∑ n∈Ioc x (x+t),(primeWeight n:ℂ)*w n)‖ ≤
        (((t / x.sqrt + 1)*(Nat.log 2 (x+t)+1):ℕ):ℝ)*Real.log (x+t) := by
  let B := (Ioc x (x+t)).filter (fun n => vonMangoldt n≠primeWeight n)
  have he : (∑ n∈Ioc x (x+t),(vonMangoldt n:ℂ)*w n)-
      (∑ n∈Ioc x (x+t),(primeWeight n:ℂ)*w n) =
      ∑ n∈B,((vonMangoldt n-primeWeight n:ℝ):ℂ)*w n := by
    rw [←sum_sub_distrib]
    simp only [←sub_mul,←Complex.ofReal_sub,B,sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases hn : vonMangoldt n=primeWeight n <;> simp [hn]
  rw [he]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ _n∈B,Real.log (x+t) := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hn,hbad⟩ := mem_filter.mp hn
      have hp : ¬n.Prime := by
        intro hp; apply hbad; simp [primeWeight,hp,vonMangoldt_apply_prime hp]
      have hnp := (Nat.zero_le x).trans_lt (mem_Ioc.mp hn).1
      rw [primeWeight,ite_eq_right hp,sub_zero,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg vonMangoldt_nonneg]
      exact (mul_le_of_le_one_right vonMangoldt_nonneg (hw n hn)).trans
        (vonMangoldt_le_log.trans (Real.log_le_log (Nat.cast_pos.mpr hnp)
          (by exact_mod_cast (mem_Ioc.mp hn).2)))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (count_proper_powers x t hx))
        (by simpa only [Nat.cast_add] using Real.log_natCast_nonneg (x+t))


end ShortLinnikCells
end

section
open Finset MeasureTheory
namespace ShortLinnikSmoothing
noncomputable section

def ramp (d x : ℝ) : ℝ := min 1 (max 0 (x/d))
def weight (N D n : ℕ) : ℝ := ramp D ((n:ℝ)-D) - ramp D ((n:ℝ)-((N:ℝ)-D))
def pw (n : ℕ) : ℝ := if Nat.Prime n then Real.log n else 0
def sharp (cut n : ℕ) : ℝ := if cut < n then 1 else 0
def E (x : ℝ) : ℂ := Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
def poly (N : ℕ) (f : ℕ → ℝ) (t : ℝ) : ℂ := ∑ n ∈ range (N+1), (f n:ℂ)*E ((n:ℝ)*t)

theorem ramp_mono {d : ℝ} (hd : 0 ≤ d) : Monotone (ramp d) := fun _ _ h =>
  min_le_min le_rfl (max_le_max le_rfl (div_le_div_of_nonneg_right h hd))

theorem ramp_bounds (d x : ℝ) : 0 ≤ ramp d x ∧ ramp d x ≤ 1 :=
  ⟨le_min (by norm_num) (le_max_left ..),min_le_left ..⟩

theorem ramp_lipschitz {d : ℝ} (hd : 0 < d) (x y : ℝ) :
    |ramp d x - ramp d y| ≤ |x-y|/d := by
  let a := max 0 (x/d)
  let b := max 0 (y/d)
  have h1 : |min 1 a-min 1 b| ≤ |a-b| := by
    simpa [abs_nonneg] using abs_min_sub_min_le_max (1:ℝ) a 1 b
  have h2 : |a-b| ≤ |x/d-y/d| := by
    simpa [a,b,abs_nonneg] using abs_max_sub_max_le_max (0:ℝ) (x/d) 0 (y/d)
  refine h1.trans (h2.trans_eq ?_)
  rw [←sub_div,abs_div,abs_of_pos hd]

theorem weight_bounds {N D : ℕ} (h : 2*D ≤ N) (n : ℕ) :
    0 ≤ weight N D n ∧ weight N D n ≤ 1 := by
  have hd : (2:ℝ)*D ≤ N := by exact_mod_cast h
  have hr := ramp_mono (Nat.cast_nonneg (α:=ℝ) D) (show (n:ℝ)-((N:ℝ)-D) ≤ (n:ℝ)-D by linarith)
  unfold weight
  constructor
  · linarith
  · linarith [(ramp_bounds D ((n:ℝ)-D)).2,(ramp_bounds D ((n:ℝ)-((N:ℝ)-D))).1]

theorem weight_step {N D : ℕ} (hd : 0 < D) (n : ℕ) :
    |weight N D (n+1)-weight N D n| ≤ 2/(D:ℝ) := by
  have hd' : (0:ℝ) < D := by exact_mod_cast hd
  let A (b : ℝ) := ramp D ((n:ℝ)+1-b) - ramp D ((n:ℝ)-b)
  have hA (b : ℝ) : |A b| ≤ 1/(D:ℝ) := by
    have hh := ramp_lipschitz hd' ((n:ℝ)+1-b) ((n:ℝ)-b)
    simpa only [A,show (n:ℝ)+1-b-((n:ℝ)-b)=1 by ring,abs_one] using hh
  have he : weight N D (n+1)-weight N D n = A D - A ((N:ℝ)-D) := by unfold weight A; push_cast; ring
  rw [he]
  exact (abs_sub _ _).trans ((add_le_add (hA D) (hA ((N:ℝ)-D))).trans_eq (by ring))

theorem weight_one {N D n : ℕ} (hd : 0 < D) (hlo : 2*D ≤ n) (hhi : n+D ≤ N) :
    weight N D n = 1 := by
  have d : (0:ℝ) < D := by exact_mod_cast hd
  have lo : (2:ℝ)*D ≤ n := by exact_mod_cast hlo
  have hi : (n:ℝ)+D ≤ N := by exact_mod_cast hhi
  have ha : 1 ≤ ((n:ℝ)-D)/D := (le_div_iff₀ d).mpr (by linarith)
  have hb : ((n:ℝ)-((N:ℝ)-D))/D ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) d.le
  simp [weight,ramp,min_eq_left (ha.trans (le_max_right ..)),max_eq_left hb]

theorem cutoff_error {N D cut : ℕ} (hd : 0 < D) (hDN : 2*D ≤ N) (hcut : cut ≤ D) :
    (∫ t in (0:ℝ)..1, ‖poly N (fun n => sharp cut n * pw n) t -
        poly N (fun n => weight N D n * pw n) t‖^2) ≤ (3*(D:ℝ)+1)*(Real.log N)^2 := by
  classical
  let c := fun n => (sharp cut n-weight N D n)*pw n
  have he (t : ℝ) : poly N (fun n => sharp cut n*pw n) t -
        poly N (fun n => weight N D n*pw n) t = poly N c t := by
    unfold poly
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro n _
    dsimp [c]
    push_cast
    ring
  simp_rw [he]
  rw [show (∫ t in (0:ℝ)..1, ‖poly N c t‖^2) = ∑ n ∈ range (N+1), (c n)^2 from
    Conjectures.Goldbach.ContinuousParseval N c]
  let B := range (2*D+1) ∪ Ioc (N-D) N
  have hc (n : ℕ) (hn : n ∈ range (N+1)) (h : n ∉ B) : c n = 0 := by
    have hy := mem_range.mp hn
    simp only [B,mem_union,mem_range,mem_Ioc,not_or] at h
    have hi : n+D ≤ N := by omega
    have lo : 2*D ≤ n := by omega
    simp [c,sharp, show cut<n by omega, weight_one hd lo hi]
  have hcard : B.card ≤ 3*D+1 := by
    refine (card_union_le (s := range (2*D+1)) (t := Ioc (N-D) N)).trans ?_
    simp only [card_range,Nat.card_Ioc]; omega
  have hlog : 0 ≤ Real.log N := Real.log_natCast_nonneg _
  have bound (n : ℕ) (hn : n ∈ range (N+1)) : (c n)^2 ≤ (Real.log N)^2 := by
    have hw := weight_bounds hDN n
    have hmag : |sharp cut n-weight N D n| ≤ 1 := by
      unfold sharp
      split <;> rw [abs_le] <;> constructor <;> linarith
    have hp : |pw n| ≤ Real.log N := by
      unfold pw
      split_ifs with hp
      · rw [abs_of_nonneg (Real.log_natCast_nonneg _)]
        exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hn))
      · simpa using hlog
    have ha : |c n| ≤ Real.log N := by
      unfold c
      rw [abs_mul]
      exact (mul_le_mul hmag hp (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    simpa using pow_le_pow_left₀ (abs_nonneg _) ha 2
  calc _ = ∑ n ∈ (range (N+1)).filter (· ∈ B), (c n)^2 := by
         apply (sum_filter_of_ne ..).symm
         intro n hn hne
         by_contra hb
         simp [hc n hn hb] at hne
       _ ≤ ∑ _n ∈ (range (N+1)).filter (· ∈ B), (Real.log N)^2 :=
           sum_le_sum fun n hn => bound n (mem_filter.mp hn).1
       _ ≤ _ := by
         rw [sum_const,nsmul_eq_mul]
         apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
         have hsub : (range (N+1)).filter (· ∈ B) ⊆ B := fun _ hn => (mem_filter.mp hn).2
         exact_mod_cast (card_le_card hsub).trans hcard

end
end ShortLinnikSmoothing
end

section
open MeasureTheory Finset
namespace ShortLinnikGallagher
noncomputable section

-- Summation by parts after the Cell section of BlueBalancedShortMinorCellEnergy.
theorem sum_window_range' (x t : ℕ) (f : ℕ→ℂ) :
    (∑ n∈Ioc x (x+t),f n)=∑ i∈range t,f (x+1+i) := by
  rw [show Ioc x (x+t)=Ico (x+1) (x+t+1) by ext j; simp only [mem_Ioc,mem_Ico]; omega,
    Finset.sum_Ico_eq_sum_range]
  simp only [show x+t+1-(x+1)=t by omega,add_comm]

-- the summation-by-parts identity inside follows abel_translated of Conjectures.Cuts.Task880472fb0b5daadb04b588fa (wangxuanran)
/-- Summation by parts in square norm. -/
theorem abel_sq (c g : ℕ → ℂ) (y h : ℕ) {d : ℝ}
    (hg1 : ‖g (y+1+h)‖ ≤ 1)
    (hgd : ∀ j < h, ‖g (y+1+j) - g (y+1+(j+1))‖ ≤ d) :
    ‖∑ n ∈ Ioc y (y+h), c n * g n‖^2 ≤
      2*‖∑ n ∈ Ioc y (y+h), c n‖^2 +
        2*d^2*(h:ℝ)*∑ j ∈ range h, ‖∑ n ∈ Ioc y (y+(j+1)), c n‖^2 := by
  let a := fun i : ℕ => c (y+1+i)
  let v := fun i : ℕ => g (y+1+i)
  let b := fun u => ∑ j∈range u,a j
  have hb (u : ℕ) : b u = ∑ n ∈ Ioc y (y+u), c n := by
    dsimp only [b,a]; rw [←sum_window_range']
  have hId (u : ℕ) : (∑ j∈range u,a j*v j)=b u*v u+∑ j∈range u,b (j+1)*(v j-v (j+1)) := by
    induction u with
    | zero => simp [b]
    | succ u ih =>
      rw [sum_range_succ,ih,sum_range_succ]
      have h : b (u+1)=b u+a u := sum_range_succ _ _
      rw [h]
      ring
  rw [sum_window_range']
  change ‖∑ j∈range h,a j*v j‖^2 ≤ _
  rw [hId]
  have hFirst : ‖b h*v h‖≤‖b h‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hg1
  have hSecond : ‖∑ j∈range h,b (j+1)*(v j-v (j+1))‖ ≤ d*∑ j∈range h,‖b (j+1)‖ := by
    refine (norm_sum_le ..).trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hgd j (mem_range.mp hj)) (norm_nonneg _)
  have hCS : (∑ j∈range h,‖b (j+1)‖)^2 ≤ (h:ℝ)*∑ j∈range h,‖b (j+1)‖^2 := by
    have := sq_sum_le_card_mul_sum_sq (s := range h) (f := fun j => ‖b (j+1)‖)
    simpa only [card_range] using this
  have hB0 : 0 ≤ ∑ j∈range h,‖b (j+1)‖ := sum_nonneg fun _ _ => norm_nonneg _
  have h1 := (norm_add_le (b h*v h) (∑ j∈range h,b (j+1)*(v j-v (j+1)))).trans
    (add_le_add hFirst hSecond)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : (‖b h‖ + d*∑ j∈range h,‖b (j+1)‖)^2 ≤
      2*‖b h‖^2 + 2*d^2*(∑ j∈range h,‖b (j+1)‖)^2 := by
    nlinarith [sq_nonneg (‖b h‖ - d*∑ j∈range h,‖b (j+1)‖)]
  have h4 : 2*d^2*(∑ j∈range h,‖b (j+1)‖)^2 ≤ 2*d^2*((h:ℝ)*∑ j∈range h,‖b (j+1)‖^2) :=
    mul_le_mul_of_nonneg_left hCS (by positivity)
  have e : (∑ j ∈ range h, ‖∑ n ∈ Ioc y (y+(j+1)), c n‖^2) = ∑ j∈range h,‖b (j+1)‖^2 := by
    apply sum_congr rfl
    intro j _
    rw [hb]
  rw [← hb h, e]
  linarith



theorem moving_interior {N h lo : ℕ} (b : ℕ → ℂ)
    (supp : ∀ n, n ≤ lo+h ∨ N ≤ n → b n = 0) :
    (∑ m ∈ range ((N+h+1)+h), ‖Vcr.moving (N+h+1) h b m‖^2) =
      ∑ y ∈ Ico lo N, ‖∑ n ∈ Ioc y (y+h), b n‖^2 := by
  let S := (Ico lo N).image (fun y => y+h)
  have sub : S ⊆ range ((N+h+1)+h) := by
    intro m hm
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hm
    have := (mem_Ico.mp hy).2
    exact mem_range.mpr (by omega)
  have z (m : ℕ) (hm : m ∉ S) : Vcr.moving (N+h+1) h b m = 0 := by
    rw [Vcr.V21l]; apply sum_eq_zero
    intro n hn
    obtain ⟨_,nl,nu⟩ := mem_filter.mp hn
    apply supp
    by_contra! out
    apply hm
    exact mem_image.mpr ⟨m-h,mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩
  rw [←sum_subset sub (by intro m _ hm; simp [z m hm])]
  unfold S
  rw [sum_image (by intro i _ j _ e; dsimp at e; omega)]
  apply sum_congr rfl
  intro y hy
  rw [Vcr.V21l]
  have e : (range (N+h+1)).filter (fun n => y+h+1-h≤n ∧ n≤y+h) = Ioc y (y+h) := by
    ext n; simp only [mem_filter,mem_range,mem_Ioc]; have t := (mem_Ico.mp hy).2; omega
  rw [e]

def blocks (lo N : ℕ) := (range (Nat.log 2 N + 1)).filter fun j => lo < 2*2^j

theorem dyadic_mean {lo N : ℕ} (hlo : 0 < lo) (f : ℕ → ℝ) (hf : ∀ y, 0 ≤ f y) :
    ∑ y ∈ Ico lo N, f y ≤ ∑ j ∈ blocks lo N, ∑ y ∈ Ico (2^j) (2*2^j), f y := by
  classical
  have sub : Ico lo N ⊆ (blocks lo N).biUnion (fun j => Ico (2^j) (2*2^j)) := by
    intro y hy
    obtain ⟨hloy,hyN⟩ := mem_Ico.mp hy
    have hpos : y≠0 := by omega
    let j := Nat.log 2 y
    have h1 := Nat.pow_log_le_self 2 hpos
    have h2 : y < 2*2^j := by simpa [j,pow_succ,Nat.mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1<2) y
    have hjN : j ≤ Nat.log 2 N := Nat.log_mono_right hyN.le
    exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩,mem_Ico.mpr ⟨h1,h2⟩⟩
  refine (sum_le_sum_of_subset_of_nonneg sub (fun y _ _ => hf y)).trans ?_
  generalize blocks lo N = J
  induction J using Finset.induction_on with
  | empty => simp
  | @insert j J hnot ih =>
    rw [biUnion_insert, sum_insert hnot]
    let B := fun i : ℕ => Ico (2^i) (2*2^i)
    have he := sum_union_inter (f:=f) (s₁:=B j) (s₂:=J.biUnion B)
    have hn : 0 ≤ ∑ y ∈ B j ∩ J.biUnion B, f y := sum_nonneg (fun y _ => hf y)
    dsimp only [B] at he hn
    linarith

theorem smoothed_cell {N D h : ℕ} {δ : ℝ} (hd : 0 < D) (hh : 1 ≤ h) (hD : 2*h ≤ D)
    (hDN : 2*D ≤ N) (hδ : 0 ≤ δ) (hw : 6*(h:ℝ)*δ ≤ 1) (c : ℕ → ℂ)
    (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ j ∈ blocks (D-h) N, ∀ u, 1 ≤ u → u ≤ h →
      ∑ y ∈ Ico (2^j) (2*2^j), ‖∑ n ∈ Ioc y (y+u), c n‖^2 ≤ B) :
    let b := fun n => c n * (ShortLinnikSmoothing.weight N D n:ℂ)
    (h:ℝ)^2/4 * (∫ t in (-δ)..δ, ‖Vcr.poly (N+h+1) b t‖^2) ≤
      ((Nat.log 2 N:ℝ)+1)*(4*B) := by
  intro b
  let w := fun n => (ShortLinnikSmoothing.weight N D n:ℂ)
  have hdpos : (0:ℝ) < D := by exact_mod_cast hd
  have hDNr : 2*(D:ℝ) ≤ N := by exact_mod_cast hDN
  have hsupp (n : ℕ) (hn : n≤D-h+h ∨ N≤n) : b n=0 := by
    have hsmall : h ≤ D := by omega
    have clear : ShortLinnikSmoothing.weight N D n = 0 := by
      unfold ShortLinnikSmoothing.weight ShortLinnikSmoothing.ramp
      rcases hn with hs | hs
      · have hb : (n:ℝ) ≤ D := by exact_mod_cast (show n ≤ D by omega)
        rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hdpos.le),
          max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hdpos.le),sub_self]
      · have hb : (N:ℝ) ≤ n := by exact_mod_cast hs
        have h1 : (1:ℝ) ≤ ((n:ℝ)-(D:ℝ))/D :=
          (le_div_iff₀ hdpos).mpr (by linarith)
        have h2 : (1:ℝ) ≤ ((n:ℝ)-((N:ℝ)-D))/D :=
          (le_div_iff₀ hdpos).mpr (by linarith)
        rw [min_eq_left (h1.trans (le_max_right ..)),min_eq_left (h2.trans (le_max_right ..)),sub_self]
    simp [b,clear]
  have hw1 (n : ℕ) : ‖w n‖ ≤ 1 := by
    have h := ShortLinnikSmoothing.weight_bounds hDN n
    simpa [w,Real.norm_eq_abs,abs_of_nonneg h.1] using h.2
  have hs (n : ℕ) : ‖w n-w (n+1)‖ ≤ 2/(D:ℝ) := by
    rw [norm_sub_rev]
    simpa only [w,←Complex.ofReal_sub, Complex.norm_real,Real.norm_eq_abs] using
      ShortLinnikSmoothing.weight_step hd n
  let f := fun y => ‖∑ n ∈ Ioc y (y+h), b n‖^2
  have hj (j : ℕ) (hj : j ∈ blocks (D-h) N) : ∑ y ∈ Ico (2^j) (2*2^j), f y ≤ 4*B := by
    apply ShortLinnikCells.smooth_variance _ h (2/(D:ℝ)) B f
      (fun y u => ‖∑ n ∈ Ioc y (y+u), c n‖^2) (by positivity) hB
    · have h' : (2:ℝ)*h ≤ D := by exact_mod_cast hD
      rw [div_mul_eq_mul_div,div_le_iff₀ hdpos]; linarith
    · exact hb j hj
    · intro y _
      exact abel_sq c w y h (hw1 _) (fun j _ => by simpa only [Nat.add_assoc] using hs (y+1+j))
    · exact hh
  have hg := Vcr.V1zo (N+h+1) h b δ hh hδ hw
  rw [moving_interior b hsupp] at hg
  refine hg.trans ((dyadic_mean (lo:=D-h) (N:=N) (by omega) f (fun y => sq_nonneg _)).trans ?_)
  calc _ ≤ ∑ _j ∈ blocks (D-h) N, 4*B := sum_le_sum hj
       _ ≤ _ := by
         rw [sum_const,nsmul_eq_mul]
         apply mul_le_mul_of_nonneg_right _ (by positivity)
         exact_mod_cast (card_filter_le _ _).trans_eq (card_range _)

end
end ShortLinnikGallagher
end

section
open ShortLinnikSmoothing Finset MeasureTheory
namespace ShortLinnikProfiles
noncomputable section

-- The chord estimate is from the MajorKernel section of Task880472fb0b5daadb04b588fa.
theorem four_abs_le_chord {β : ℝ} (hβ : |β| ≤ 1/2) : 4*|β| ≤ ‖E β-1‖ := by
  have hAngle : |Real.pi*β| ≤ Real.pi/2 := by
    rw [abs_mul,abs_of_pos Real.pi_pos]
    calc
      _ ≤ Real.pi*(1/2) := mul_le_mul_of_nonneg_left hβ Real.pi_pos.le
      _ = _ := by ring
  have hSin : 2*|β|≤|Real.sin (Real.pi*β)| := calc
    _ = 2/Real.pi*|Real.pi*β| := by rw [abs_mul,abs_of_pos Real.pi_pos]; field_simp
    _ ≤ _ := Real.mul_abs_le_abs_sin hAngle
  rw [E,mul_comm _ Complex.I,Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show 2*Real.pi*β/2=Real.pi*β by ring,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith


theorem variation (N D k : ℕ) :
    ∑ j ∈ range k, |weight N D (j+1) - weight N D j| ≤ 2 := by
  let f := fun (b : ℝ) (j : ℕ) => ramp D ((j:ℝ)-b)
  let a := (D:ℝ)
  let b := (N:ℝ)-D
  have hm (c : ℝ) (j : ℕ) : f c j ≤ f c (j+1) := by
    apply ramp_mono (Nat.cast_nonneg D)
    push_cast; linarith
  have hh (j : ℕ) : |weight N D (j+1)-weight N D j| ≤
      (f a (j+1)-f a j)+(f b (j+1)-f b j) := by
    have h : weight N D (j+1)-weight N D j =
      (f a (j+1)-f a j)-(f b (j+1)-f b j) := by unfold weight f a b; ring
    rw [h]
    simpa only [abs_of_nonneg (sub_nonneg.mpr (hm a j)),abs_of_nonneg (sub_nonneg.mpr (hm b j))] using
      abs_sub (f a (j+1)-f a j) (f b (j+1)-f b j)
  calc _ ≤ ∑ j ∈ range k, ((f a (j+1)-f a j)+(f b (j+1)-f b j)) := sum_le_sum fun j _ => hh j
       _ ≤ _ := by
         rw [sum_add_distrib, sum_range_sub, sum_range_sub]
         linarith only [(ramp_bounds D ((k:ℝ)-a)).2,(ramp_bounds D ((0:ℝ)-a)).1,
           (ramp_bounds D ((k:ℝ)-b)).2,(ramp_bounds D ((0:ℝ)-b)).1,
           show f a k = ramp D ((k:ℝ)-a) from rfl,show f b k = ramp D ((k:ℝ)-b) from rfl,
           show f a 0 = ramp D ((0:ℝ)-a) by simp [f],show f b 0 = ramp D ((0:ℝ)-b) by simp [f]]

theorem geometric_abel (w : ℕ → ℂ) (z : ℂ) (k : ℕ) :
    (1-z)*(∑ j ∈ range k, w j*z^j) = w 0 - w k*z^k +
      ∑ j ∈ range k, (w (j+1)-w j)*z^(j+1) := by
  induction k with
  | zero => simp
  | succ k ih => simp only [sum_range_succ] at *; rw [mul_add,ih]; simp only [pow_succ]; ring

def kernel (N D : ℕ) (β : ℝ) : ℂ := ∑ j ∈ range (N+1), (weight N D j:ℂ)*(E β)^j

theorem kernel_bound {N D : ℕ} (h : 2*D ≤ N) {β : ℝ} (hb : |β| ≤ 1/2) (hn : β ≠ 0) :
    ‖kernel N D β‖ ≤ 1/|β| := by
  let w := fun j : ℕ => (weight N D j:ℂ)
  let z := E β
  have hnorm : ‖z‖=1 := Complex.norm_exp_ofReal_mul_I _
  have hw (j : ℕ) : ‖w j‖ ≤ 1 := by
    have hh := weight_bounds h j
    simpa [w,Real.norm_eq_abs,abs_of_nonneg hh.1] using hh.2
  have hs : ‖∑ j ∈ range (N+1), (w (j+1)-w j)*z^(j+1)‖ ≤ 2 := by
    refine (norm_sum_le ..).trans ?_
    simpa only [w,norm_mul,norm_pow,hnorm,one_pow,mul_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      using variation N D (N+1)
  have he := congrArg norm (geometric_abel w z (N+1))
  have hk : ‖kernel N D β‖*‖1-z‖ ≤ 4 := by
    change ‖∑ j ∈ range (N+1), w j*z^j‖*‖1-z‖ ≤ _
    rw [mul_comm,←norm_mul,he]
    refine (norm_add_le ..).trans ?_
    have hh := norm_sub_le (w 0) (w (N+1)*z^(N+1))
    rw [norm_mul,norm_pow,hnorm,one_pow,mul_one] at hh
    linarith only [hh,hs,hw 0,hw (N+1)]
  have hc : 4*|β| ≤ ‖1-z‖ := by rw [norm_sub_rev]; exact four_abs_le_chord hb
  apply (le_div_iff₀ (abs_pos.mpr hn)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hc (norm_nonneg (kernel N D β)),hk]

theorem positive_tail_square (N D : ℕ) (hND : 2*D ≤ N) {a : ℝ} (ha : 0<a) (ha1 : a≤1/2) :
    (∫ β in a..(1/2:ℝ), ‖kernel N D β‖^2) ≤ 1/a := by
  have hc : Continuous (kernel N D) := by unfold kernel E; fun_prop
  have hr : IntervalIntegrable (fun β : ℝ => β^(-2:ℤ)) volume a (1/2:ℝ) :=
    intervalIntegral.intervalIntegrable_zpow (Or.inr (by rw [Set.uIcc_of_le ha1]; exact fun h => (not_le.mpr ha) h.1))
  have hint : (∫ β in a..(1/2:ℝ), ‖kernel N D β‖^2) ≤ ∫ β in a..(1/2:ℝ), β^(-2:ℤ) := by
    apply intervalIntegral.integral_mono_on ha1 ((hc.norm.pow 2).intervalIntegrable _ _) hr
    intro β hb
    have hb' : β ∈ Set.Icc a (1/2:ℝ) := by simpa only [Set.uIcc_of_le ha1] using hb
    have hb0 := ha.trans_le hb'.1
    have h := pow_le_pow_left₀ (norm_nonneg _) (kernel_bound hND (by simpa [abs_of_pos hb0] using hb'.2) hb0.ne') 2
    simpa [abs_of_pos hb0,zpow_neg] using h
  refine hint.trans ?_
  rw [integral_zpow (Or.inr ⟨by norm_num,?_⟩)]
  · norm_num
    field_simp [ha.ne']
    linarith
  · rw [Set.uIcc_of_le ha1]
    exact fun h => (not_le.mpr ha) h.1

theorem norm_kernel_neg (N D : ℕ) (t : ℝ) : ‖kernel N D (-t)‖ = ‖kernel N D t‖ := by
  have he : E (-t) = (starRingEnd ℂ) (E t) := by
    unfold E
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
    push_cast
    ring
  have hk : kernel N D (-t) = (starRingEnd ℂ) (kernel N D t) := by
    unfold kernel
    simp only [map_sum,map_mul,map_pow,Complex.conj_ofReal,he]
  rw [hk,Complex.norm_conj]

theorem tail_integral (N D : ℕ) (hND : 2*D ≤ N) {ω b₁ b₂ : ℝ} (hω : 0 < ω) (hω2 : ω ≤ 1/2)
    (hb₁ : -(1/2) ≤ b₁) (hb : b₁ ≤ b₂) (hb₂ : b₂ ≤ 1/2) :
    (∫ β in b₁..b₂, (if ω < |β| then ‖kernel N D β‖^2 else 0)) ≤ 2/ω := by
  set G : ℝ → ℝ := fun β => if ω < |β| then ‖kernel N D β‖^2 else 0 with hG
  have hC : Continuous (fun β => ‖kernel N D β‖^2) := by
    have hc : Continuous (kernel N D) := by unfold kernel E; fun_prop
    exact (hc.norm.pow 2)
  have hS : MeasurableSet {β : ℝ | ω < |β|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hGi : G = Set.indicator {β : ℝ | ω < |β|} (fun β => ‖kernel N D β‖^2) := by
    funext β
    simp only [hG, Set.indicator, Set.mem_setOf_eq]
  have hint : ∀ a b : ℝ, IntervalIntegrable G volume a b := by
    intro a b
    rw [hGi]
    exact ⟨(hC.intervalIntegrable a b).1.indicator hS, (hC.intervalIntegrable a b).2.indicator hS⟩
  have hG0 : ∀ β, 0 ≤ G β := by
    intro β
    simp only [hG]
    split_ifs
    · positivity
    · exact le_rfl
  have hGle : ∀ β, G β ≤ ‖kernel N D β‖^2 := by
    intro β
    simp only [hG]
    split_ifs
    · exact le_rfl
    · positivity
  have h1 : (∫ β in b₁..b₂, G β) ≤ ∫ β in (-(1/2:ℝ))..(1/2), G β :=
    intervalIntegral.integral_mono_interval hb₁ hb hb₂ (Filter.Eventually.of_forall hG0) (hint _ _)
  have h2 : (∫ β in (-(1/2:ℝ))..(1/2), G β) =
      (∫ β in (-(1/2:ℝ))..0, G β) + ∫ β in (0:ℝ)..(1/2), G β :=
    (intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)).symm
  have hpos : (∫ β in (0:ℝ)..(1/2), G β) ≤ 1/ω := by
    have h3 : (∫ β in (0:ℝ)..(1/2), G β) = (∫ β in (0:ℝ)..ω, G β) + ∫ β in ω..(1/2), G β :=
      (intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)).symm
    have h4 : (∫ β in (0:ℝ)..ω, G β) = 0 := by
      have hz : ∀ β ∈ Set.uIcc (0:ℝ) ω, G β = (fun _ => (0:ℝ)) β := by
        intro β hβ
        rw [Set.uIcc_of_le hω.le] at hβ
        simp only [hG]
        rw [if_neg]
        rw [abs_of_nonneg hβ.1]; exact not_lt.mpr hβ.2
      rw [intervalIntegral.integral_congr hz]
      simp
    have h5 : (∫ β in ω..(1/2), G β) ≤ ∫ β in ω..(1/2), ‖kernel N D β‖^2 :=
      intervalIntegral.integral_mono_on hω2 (hint _ _) (hC.intervalIntegrable _ _)
        (fun β _ => hGle β)
    have h6 := positive_tail_square N D hND hω hω2
    linarith
  have hneg : (∫ β in (-(1/2:ℝ))..0, G β) ≤ 1/ω := by
    have h3 : (∫ β in (-(1/2:ℝ))..0, G β) = ∫ β in (0:ℝ)..(1/2), G (-β) := by
      rw [intervalIntegral.integral_comp_neg (fun β => G β)]
      simp
    have h4 : ∀ β, G (-β) = G β := by
      intro β
      simp only [hG, abs_neg, norm_kernel_neg]
    rw [h3]
    simp only [h4]
    exact hpos
  have e : 2/ω = 1/ω + 1/ω := by field_simp; ring
  linarith

end
end ShortLinnikProfiles
end

section
open Finset
namespace ShortLinnikRationals
noncomputable section

-- Totient estimate adapted from SharpBaseLimit in ReflectedMajorSharpFloor.
private theorem harm_prod (s : Finset ℕ) :
    (∀ p ∈ s, 2 ≤ p) → ∏ p ∈ s, (p:ℝ) / ((p:ℝ) - 1) ≤ (s.card : ℝ) + 1 := by
  induction s using Finset.induction_on_max with
  | empty => intro _; simp
  | insert a s hlt ih =>
    intro h2
    have ha : a ∉ s := fun h => lt_irrefl _ (hlt a h)
    have ha2 : 2 ≤ a := h2 a (Finset.mem_insert_self _ _)
    have ih' := ih (fun p hp => h2 p (Finset.mem_insert_of_mem hp))
    have hsub : s ⊆ Finset.Ico 2 a := by
      intro x hx
      rw [Finset.mem_Ico]
      exact ⟨h2 x (Finset.mem_insert_of_mem hx), hlt x hx⟩
    have hk : s.card ≤ a - 2 := by
      have := Finset.card_le_card hsub
      simpa using this
    have hk' : (s.card : ℝ) + 2 ≤ a := by
      have : s.card + 2 ≤ a := by omega
      exact_mod_cast this
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    push_cast
    have ha' : (2:ℝ) ≤ a := by exact_mod_cast ha2
    have hpos : (0:ℝ) < (a:ℝ) - 1 := by linarith
    have hP : 0 ≤ ∏ p ∈ s, (p:ℝ) / ((p:ℝ) - 1) := by
      apply Finset.prod_nonneg
      intro p hp
      have : (2:ℝ) ≤ p := by exact_mod_cast h2 p (Finset.mem_insert_of_mem hp)
      apply div_nonneg <;> linarith
    have hfrac : (a:ℝ) / ((a:ℝ) - 1) * ((s.card : ℝ) + 1) ≤ (s.card : ℝ) + 1 + 1 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
      nlinarith [Nat.cast_nonneg (α := ℝ) s.card]
    calc (a:ℝ) / ((a:ℝ) - 1) * ∏ p ∈ s, (p:ℝ) / ((p:ℝ) - 1)
        ≤ (a:ℝ) / ((a:ℝ) - 1) * ((s.card : ℝ) + 1) := by
          apply mul_le_mul_of_nonneg_left ih' (by positivity)
      _ ≤ _ := hfrac

theorem totient_ratio_le_four_log (q : ℕ) (hq : 0 < q) :
    (q:ℝ) / (q.totient : ℝ) ≤ 4 * Real.log ((q + 2 : ℕ) : ℝ) := by
  have hprime : ∀ p ∈ q.primeFactors, 2 ≤ p := fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have hh := harm_prod q.primeFactors hprime
  have hid := Nat.totient_mul_prod_primeFactors q
  have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hq
  have hP : (0:ℝ) < ∏ p ∈ q.primeFactors, (p:ℝ) := by
    apply Finset.prod_pos
    intro p hp
    have : (2:ℝ) ≤ p := by exact_mod_cast hprime p hp
    linarith
  have hP1 : (0:ℝ) < ∏ p ∈ q.primeFactors, ((p:ℝ) - 1) := by
    apply Finset.prod_pos
    intro p hp
    have : (2:ℝ) ≤ p := by exact_mod_cast hprime p hp
    linarith
  have hid' : (q.totient : ℝ) * ∏ p ∈ q.primeFactors, (p:ℝ)
      = (q:ℝ) * ∏ p ∈ q.primeFactors, ((p:ℝ) - 1) := by
    have := congrArg (fun x : ℕ => (x : ℝ)) hid
    simp only [Nat.cast_mul, Nat.cast_prod] at this
    rw [this]
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le]
    simp
  have heq : (q:ℝ) / (q.totient : ℝ) = ∏ p ∈ q.primeFactors, (p:ℝ) / ((p:ℝ) - 1) := by
    rw [Finset.prod_div_distrib, div_eq_div_iff hφ.ne' hP1.ne']
    linarith
  have hpow : 2 ^ q.primeFactors.card ≤ q := by
    calc 2 ^ q.primeFactors.card ≤ ∏ p ∈ q.primeFactors, p :=
          Finset.pow_card_le_prod _ _ _ hprime
      _ ≤ q := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  have hlog2 : (1:ℝ) / 2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)
    norm_num at this
    linarith
  have hk : (q.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log ((q + 2 : ℕ) : ℝ) := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    have : ((2 ^ q.primeFactors.card : ℕ) : ℝ) ≤ ((q + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 ^ q.primeFactors.card ≤ q + 2)
    simpa using this
  have hL : (1:ℝ) / 2 ≤ Real.log ((q + 2 : ℕ) : ℝ) := by
    refine hlog2.trans (Real.log_le_log (by norm_num) ?_)
    exact_mod_cast (by omega : 2 ≤ q + 2)
  have hc : (0:ℝ) ≤ q.primeFactors.card := Nat.cast_nonneg _
  rw [heq]
  have : (q.primeFactors.card : ℝ) * (1 / 2) ≤ q.primeFactors.card * Real.log 2 :=
    mul_le_mul_of_nonneg_left hlog2 hc
  linarith



/-- Dirichlet approximation, with representatives at both ends of the task interval.
The normalization of the numerator follows GBMoving.minor_approximant. -/
theorem cell (t : ℝ) (Q : ℕ) (hQ : 0 < Q) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧
       ∀ s : ℝ, |s-t| ≤ 1/(Q:ℝ)^2 → |s-(a:ℝ)/q| ≤ 2/((q:ℝ)*Q) := by
  obtain ⟨s,hs,hd⟩ := Real.exists_rat_abs_sub_le_and_den_le t hQ
  have hdpos : (0 : ℝ) < s.den := Nat.cast_pos.mpr s.pos
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  rw [Rat.cast_def, mul_comm ((Q : ℝ) + 1) (s.den : ℝ)] at hs
  have hclose : |t * s.den - s.num| < 1 := by
    have h := (mul_le_mul_of_nonneg_right hs hdpos.le)
    rw [← abs_of_pos hdpos, ← abs_mul, abs_of_pos hdpos] at h
    rw [sub_mul, div_mul_cancel₀ _ hdpos.ne'] at h
    refine h.trans_lt ?_
    rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    nlinarith
  obtain ⟨hl,hu⟩ := abs_lt.mp hclose
  have ht0 : 0 ≤ t * s.den := mul_nonneg ht.1 hdpos.le
  have ht1 : t * s.den ≤ s.den := by simpa using mul_le_mul_of_nonneg_right ht.2 hdpos.le
  have hnlo : (-1 : ℤ) < s.num := by exact_mod_cast (show (-1 : ℝ) < s.num by linarith)
  have hnhi : s.num < (s.den : ℤ) + 1 := by exact_mod_cast (show (s.num : ℝ) < s.den + 1 by linarith)
  have hcast : (s.num.natAbs : ℤ) = s.num := by rw [Int.natCast_natAbs, abs_of_nonneg (by omega)]
  have hcast' : (s.num.natAbs : ℝ) = s.num := by
    calc (s.num.natAbs : ℝ) = ((s.num.natAbs : ℤ) : ℝ) := by simp
         _ = _ := congrArg (fun z : ℤ => (z : ℝ)) hcast
  have hle : s.num.natAbs ≤ s.den := by exact_mod_cast (show (s.num.natAbs : ℤ) ≤ s.den by omega)
  rw [← hcast'] at hs

  refine ⟨s.den,s.num.natAbs,s.pos,hd,hle,s.reduced,?_⟩
  intro u hu
  have hc : |t-(s.num.natAbs:ℝ)/s.den| ≤ 1/((s.den:ℝ)*Q) := hs.trans (by
    apply one_div_le_one_div_of_le (by positivity)
    gcongr; linarith)
  have hu' : |u-t| ≤ 1/((s.den:ℝ)*Q) := hu.trans (by
    apply one_div_le_one_div_of_le (by positivity)
    rw [sq]; gcongr)
  exact (abs_sub_le u t _).trans ((add_le_add hu' hc).trans_eq (by ring))

/-- The extra numerator in 0..q, counting both boundary representations, costs a constant.
This majorizes the total of all squared profile tails without estimating individual cells. -/
theorem all_models (Q : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    (∑ q ∈ Icc 1 Q, ∑ _a ∈ range (q+1), 2*(q:ℝ)*R/(q.totient:ℝ)^2) ≤
      64*R*Q*(Real.log ((Q+2:ℕ):ℝ))^2 := by
  let Z := Real.log ((Q+2:ℕ):ℝ)
  have per (q : ℕ) (hq : q ∈ Icc 1 Q) :
      (∑ _a ∈ range (q+1), 2*(q:ℝ)*R/(q.totient:ℝ)^2) ≤ 64*R*Z^2 := by
    obtain ⟨hp,hqQ⟩ := mem_Icc.mp hq
    have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hp
    have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hp
    have hlog : (q:ℝ)/q.totient ≤ 4*Z := (totient_ratio_le_four_log q hp).trans
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hqQ 2)) (by norm_num))
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (q:ℝ)/q.totient) hlog 2
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
    calc _ ≤ (2*(q:ℝ))*(2*q*R/(q.totient:ℝ)^2) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
         _ = 4*R*((q:ℝ)/q.totient)^2 := by ring
         _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hpow hR]
  calc _ ≤ ∑ _q ∈ Icc 1 Q, 64*R*Z^2 := sum_le_sum per
       _ = _ := by simp [Nat.card_Icc,Z]; ring

end
end ShortLinnikRationals
end

section
open MeasureTheory Finset
namespace ShortLinnikGrid
noncomputable section

def cell (M a : ℕ) := Set.Icc ((a:ℝ)/M) (((a:ℝ)+1)/M)
def marked (M L : ℕ) : Finset ℕ := by
  classical
  exact (range M).filter (fun a => ∃ t ∈ cell M a, (25/32:ℝ)*L ≤ ‖ShortLinnikCells.G L t‖)

theorem cell_distance {M a : ℕ} (hm : 0 < M) {t : ℝ} (ht : t ∈ cell M a) :
    |(a:ℝ)/M - t| ≤ 1/(M:ℝ) := by
  have hp : (0:ℝ)<M := by exact_mod_cast hm
  obtain ⟨hl,hu⟩ := ht
  rw [abs_of_nonpos (sub_nonpos.mpr hl)]
  rw [add_div] at hu
  linarith

theorem covers {M : ℕ} (hm : 0 < M) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ a ∈ range M, t ∈ cell M a := by
  have hp : (0:ℝ)<M := by exact_mod_cast hm
  by_cases he : t=1
  · subst t
    refine ⟨M-1,mem_range.mpr (by omega),?_⟩
    have e : ((M-1:ℕ):ℝ)=(M:ℝ)-1 := by exact_mod_cast (Nat.cast_sub (R:=ℝ) (show 1≤M by omega))
    change (↑(M-1:ℕ):ℝ)/M ≤ 1 ∧ 1 ≤ ((↑(M-1:ℕ):ℝ)+1)/M
    rw [e,div_le_iff₀ hp,le_div_iff₀ hp]
    constructor <;> linarith
  · let a := ⌊t*(M:ℝ)⌋₊
    have ht1 := lt_of_le_of_ne ht.2 he
    have hx : 0 ≤ t*(M:ℝ) := mul_nonneg ht.1 hp.le
    have hlt : a < M := (Nat.floor_lt hx).mpr (by nlinarith only [mul_lt_mul_of_pos_right ht1 hp])
    refine ⟨a,mem_range.mpr hlt,?_⟩
    exact ⟨(div_le_iff₀ hp).mpr (Nat.floor_le hx),
      (le_div_iff₀ hp).mpr (Nat.lt_floor_add_one _).le⟩

theorem marked_count :
    ∃ C : ℕ, ∀ L : ℕ, 100000 ≤ L →
    let M := (2:ℕ)^(L+20)
    ((marked M L).card:ℝ)*Real.exp ((781/1000:ℝ)*(L+1)*Real.log 3) ≤
      C*((M:ℝ)*(5/3:ℝ)^(L+1)) := by
  classical
  obtain ⟨c,hc⟩ := ShortLinnikCells.task_marked_count
  refine ⟨c,?_⟩
  intro L hL M
  apply hc L hL (marked M L) (filter_subset _ _)
  intro a ha
  obtain ⟨t,ht,hl⟩ := (mem_filter.mp ha).2
  exact ⟨t,cell_distance (by positivity) ht,hl⟩

def major (P R : ℝ) := {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ (q:ℝ) ≤ P ∧ a ≤ q ∧ a.Coprime q ∧
    |t - (a:ℝ)/q| ≤ 1/((q:ℝ)*R)}

theorem parameterized_cover {M L Q : ℕ} (hQ : 4 ≤ Q) (hQM : Q^2 ≤ M) {P R : ℝ} (hP : (Q:ℝ) ≤ P) :
    ∃ idx : ℕ → ℕ × ℕ, (∀ a ∈ marked M L,
      let r := idx a
      1 ≤ r.1 ∧ r.1 ≤ Q ∧ r.2 ≤ r.1 ∧ r.2.Coprime r.1 ∧
      ∀ t ∈ cell M a, |t-(r.2:ℝ)/r.1| ≤ 2/((r.1:ℝ)*Q)) ∧
    ∀ t ∈ Set.Icc (0:ℝ) 1, t ∉ major P R → (25/32:ℝ)*L ≤ ‖ShortLinnikCells.G L t‖ →
      ∃ a ∈ marked M L, t ∈ cell M a ∧
        1/(((idx a).1:ℝ)*R) < |t-((idx a).2:ℝ)/(idx a).1| ∧ |t-((idx a).2:ℝ)/(idx a).1| ≤ 1/2 := by
  classical
  have hpos : 0<Q := by omega
  have hM : 0<M := (pow_pos hpos 2).trans_le hQM
  have hQr : (4:ℝ) ≤ Q := by exact_mod_cast hQ
  have hMr : (0:ℝ)<M := by exact_mod_cast hM
  have exists_r (a : ℕ) (ha : a ∈ marked M L) : ∃ r : ℕ × ℕ,
      1 ≤ r.1 ∧ r.1 ≤ Q ∧ r.2 ≤ r.1 ∧ r.2.Coprime r.1 ∧
      ∀ t ∈ cell M a, |t-(r.2:ℝ)/r.1| ≤ 2/((r.1:ℝ)*Q) := by
    have haM := mem_range.mp (mem_filter.mp ha).1
    have hpoint : (a:ℝ)/M ∈ Set.Icc (0:ℝ) 1 :=
      ⟨by positivity, (div_le_iff₀ hMr).mpr (by rw [one_mul]; exact_mod_cast haM.le)⟩
    obtain ⟨q,b,hq,hqQ,hb,hcop,ht⟩ := ShortLinnikRationals.cell _ Q hpos hpoint
    refine ⟨(q,b),hq,hqQ,hb,hcop,fun t ht' => ht t ?_⟩
    rw [abs_sub_comm]
    exact (cell_distance hM ht').trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hQM))
  let idx := fun a => if ha : a ∈ marked M L then (exists_r a ha).choose else (1,0)
  have spec (a : ℕ) (ha : a ∈ marked M L) := (exists_r a ha).choose_spec
  refine ⟨idx,?_,?_⟩
  · intro a ha
    simpa only [idx,dite_eq_left ha] using spec a ha
  · intro t ht hout hl
    obtain ⟨a,ha,ha'⟩ := covers hM t ht
    have hm : a ∈ marked M L := mem_filter.mpr ⟨ha,t,ha',hl⟩
    obtain ⟨hq,hqQ,hb,hcop,hs⟩ := spec a hm
    refine ⟨a,hm,ha',?_⟩
    simp only [idx,dite_eq_left hm]
    constructor
    · by_contra! h
      exact hout ⟨_,_,hq,(Nat.cast_le.mpr hqQ).trans hP,hb,hcop,h⟩
    · refine (hs t ha').trans ?_
      have hqr : (1:ℝ) ≤ ((exists_r a hm).choose.1:ℝ) := by exact_mod_cast hq
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [mul_nonneg (sub_nonneg.mpr hqr) (show 0≤(Q:ℝ) by positivity),hQr]

theorem shift_bound {U : Set ℝ} (hU : MeasurableSet U) (r A B : ℝ) (hAB : A ≤ B)
    (F : ℝ → ℝ) (hF : 0 ≤ F) (hint : IntervalIntegrable (fun t => F (t-r)) volume (A+r) (B+r))
    (sub : ∀ t ∈ U, A ≤ t-r ∧ t-r ≤ B) :
    (∫ t in (0:ℝ)..1, U.indicator (fun t => F (t-r)) t) ≤ ∫ t in A..B, F t := by
  have hh : A+r ≤ B+r := by linarith
  rw [intervalIntegral.integral_of_le zero_le_one,setIntegral_indicator hU]
  have hi : IntegrableOn (fun t => F (t-r)) (Set.Icc (A+r) (B+r)) volume := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hh).mp hint
  have hs : Set.Ioc (0:ℝ) 1 ∩ U ⊆ Set.Icc (A+r) (B+r) := by
    intro t ht
    obtain ⟨h1,h2⟩ := sub t ht.2
    exact ⟨by linarith, by linarith⟩
  calc _ ≤ ∫ t in Set.Icc (A+r) (B+r), F (t-r) :=
          setIntegral_mono_set hi (Filter.Eventually.of_forall (fun t => hF _)) (Filter.Eventually.of_forall hs)
       _ = ∫ t in A+r..B+r, F (t-r) := by rw [integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hh]
       _ = _ := by rw [intervalIntegral.integral_comp_sub_right]; simp

end
end ShortLinnikGrid
end

section
open MeasureTheory Finset
namespace ShortLinnikAssembly
noncomputable section

/-- Each marked cell pays its local fluctuation once. Each rational model is charged
once globally, even when many marked cells select the same rational. -/
theorem cover_energy {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (J : Finset ι) (D : Finset κ) (A : Set ℝ) (hA : MeasurableSet A)
    (S : ℝ → ℂ) (hS : Continuous S) (T : κ → ℝ → ℂ) (i : ι → κ)
    (U : ι → Set ℝ) (V : κ → Set ℝ)
    (cover : ∀ t ∈ Set.Icc (0:ℝ) 1, t ∈ A → ∃ j ∈ J,
      t ∈ U j ∧ i j ∈ D ∧ t ∈ V (i j))
    (hf : ∀ j ∈ J, IntervalIntegrable ((U j).indicator (fun t => ‖S t-T (i j) t‖^2)) volume 0 1)
    (hg : ∀ k ∈ D, IntervalIntegrable ((V k).indicator (fun t => ‖T k t‖^2)) volume 0 1) :
    (∫ t in (0:ℝ)..1, A.indicator (fun t => ‖S t‖^2) t) ≤
      2*(∑ j ∈ J, ∫ t in (0:ℝ)..1, (U j).indicator (fun t => ‖S t-T (i j) t‖^2) t) +
      2*(∑ k ∈ D, ∫ t in (0:ℝ)..1, (V k).indicator (fun t => ‖T k t‖^2) t) := by
  classical
  let f := fun j => (U j).indicator (fun t => ‖S t-T (i j) t‖^2)
  let g := fun k => (V k).indicator (fun t => ‖T k t‖^2)
  have f0 (j t) : 0 ≤ f j t := Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
  have g0 (k t) : 0 ≤ g k t := Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
  have pt (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      A.indicator (fun t => ‖S t‖^2) t ≤ 2*(∑ j ∈ J, f j t)+2*(∑ k ∈ D,g k t) := by
    by_cases h : t ∈ A
    · obtain ⟨j,hj,hU,hk,hV⟩ := cover t ht h
      rw [Set.indicator_of_mem h]
      have hsum := Finset.single_le_sum (f:=fun a => f a t) (fun a _ => f0 a t) hj
      have hmodel := Finset.single_le_sum (f:=fun a => g a t) (fun a _ => g0 a t) hk
      dsimp only [f,g] at hsum hmodel
      rw [Set.indicator_of_mem hU] at hsum
      rw [Set.indicator_of_mem hV] at hmodel
      have hz : ‖S t‖ ≤ ‖S t - T (i j) t‖ + ‖T (i j) t‖ := by
        simpa only [sub_add_cancel] using norm_add_le (S t-T (i j) t) (T (i j) t)
      have hs := pow_le_pow_left₀ (norm_nonneg _) hz 2
      nlinarith only [hs,hsum,hmodel,sq_nonneg (‖S t - T (i j) t‖ - ‖T (i j) t‖)]
    · rw [Set.indicator_of_notMem h]
      positivity [sum_nonneg (fun j (_ : j∈J) => f0 j t),sum_nonneg (fun k (_ : k∈D) => g0 k t)]
  have fi : IntervalIntegrable (fun t => ∑ j ∈ J, f j t) volume 0 1 :=
    by simpa only [← Finset.sum_apply] using (IntervalIntegrable.sum (s:=J) (fun j hj => hf j hj))
  have gi : IntervalIntegrable (fun t => ∑ k ∈ D, g k t) volume 0 1 :=
    by simpa only [← Finset.sum_apply] using (IntervalIntegrable.sum (s:=D) (fun k hk => hg k hk))
  have si : IntervalIntegrable (A.indicator (fun t => ‖S t‖^2)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      ((hS.norm.pow 2).intervalIntegrable 0 1)).indicator hA
  have H := intervalIntegral.integral_mono_on (μ:=volume) zero_le_one si
    ((fi.const_mul 2).add (gi.const_mul 2)) pt
  rw [intervalIntegral.integral_add (fi.const_mul 2) (gi.const_mul 2),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (s:=J) (fun j hj => hf j hj),
    intervalIntegral.integral_finsetSum (s:=D) (fun k hk => hg k hk)] at H
  exact H

end
end ShortLinnikAssembly
end

section
open Filter
open scoped Topology
namespace ShortLinnikScales

theorem lower_length (N L : ℕ) (hl : Nat.log 2 N / 20 ≤ L) :
    Real.log N < (20*((L:ℝ)+1)+1)*Real.log 2 := by
  have hb : Nat.log 2 N < 20*(L+1) := by omega
  have hr : ((Nat.log 2 N:ℕ):ℝ) < 20*((L:ℝ)+1) := by exact_mod_cast hb
  have hf := Nat.lt_floor_add_one (Real.logb 2 (N:ℝ))
  rw [←show ((2:ℕ):ℝ) = 2 by norm_num,Real.natFloor_logb_natCast] at hf
  norm_num only [Nat.cast_ofNat] at hf
  have he : Real.logb 2 (N:ℝ) < 20*((L:ℝ)+1)+1 := by linarith
  exact (div_lt_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mp he

/-- Uniform power saving for the full range of permitted lengths. -/
theorem error_rate (A : ℕ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop,
    ∀ L : ℕ, Nat.log 2 N / 20 ≤ L →
    (Real.log N)^A*Real.exp (-(L:ℝ)/2000) ≤ ε := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (A:ℝ) (1/80000)
    (by norm_num)).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have he := ht.eventually (gt_mem_nhds hε)
  have hg := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 42
  filter_upwards [he,hg] with N h hN
  intro L hL
  change 42 ≤ Real.log (N:ℝ) at hN
  have hlen := lower_length N L hL
  have hc : 0 < 20*((L:ℝ)+1)+1 := by positivity
  have hlog : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  have hlt : Real.log N < 20*((L:ℝ)+1)+1 := hlen.trans_le
    ((mul_le_mul_of_nonneg_left hlog hc.le).trans_eq (mul_one _))
  have hneg : -(L:ℝ)/2000 ≤ -(1/80000:ℝ)*Real.log N := by linarith
  have hh : (Real.log N)^A*Real.exp (-(1/80000:ℝ)*Real.log N) < ε := by
    simpa only [Function.comp_apply,Real.rpow_natCast] using h
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hneg)
    (pow_nonneg (Real.log_natCast_nonneg _) _)).trans hh.le

theorem upper_saving (A : ℕ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop,
    ∀ L : ℕ, 1 ≤ L →
    L ≤ ⌊Real.logb 2 (N:ℝ) - Real.sqrt (Real.logb 2 (N:ℝ))⌋₊ →
    (2:ℝ)^L/(N:ℝ)*(Real.logb 2 (N:ℝ))^A ≤ ε := by
  let c := Real.log 2
  have hc : 0 < c := Real.log_pos (by norm_num)
  let x := fun N : ℕ => Real.logb 2 (N:ℝ)
  have hxt : Tendsto x atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const hc
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((2*A:ℕ):ℝ) c hc).comp
    (Real.tendsto_sqrt_atTop.comp hxt)
  filter_upwards [ht.eventually (gt_mem_nhds hε),hxt.eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℕ)] with N h hxn hN
  intro L hl hu
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN
  have hx0 : 0 ≤ x N := by linarith
  have hx1 : 0 ≤ x N - Real.sqrt (x N) := by
    have := Real.sq_sqrt hx0
    nlinarith [Real.sqrt_nonneg (x N),sq_nonneg (Real.sqrt (x N)-1)]
  have hlu : (L:ℝ) ≤ x N - Real.sqrt (x N) := (Nat.cast_le.mpr hu).trans (Nat.floor_le hx1)
  have hxlog : x N * c = Real.log N := by dsimp [x,c,Real.logb]; exact div_mul_cancel₀ _ hc.ne'
  have hold : (2:ℝ)^L / (N:ℝ) = Real.exp ((L:ℝ)*c-Real.log N) := by
    rw [Real.exp_sub,Real.exp_log hNpos,mul_comm (L:ℝ) c,Real.exp_mul]
    dsimp [c]; rw [Real.exp_log (by norm_num : (0:ℝ)<2),Real.rpow_natCast]
  have hf : (2:ℝ)^L/(N:ℝ) ≤ Real.exp (-c*Real.sqrt (x N)) := by
    rw [hold,Real.exp_le_exp]
    nlinarith only [mul_le_mul_of_nonneg_right hlu hc.le,hxlog]
  have hsq : (Real.sqrt (x N))^(2*A) = (x N)^A := by rw [pow_mul,Real.sq_sqrt hx0]
  have hh : (x N)^A * Real.exp (-c*Real.sqrt (x N)) < ε := by
    simpa only [Function.comp_apply,Real.rpow_natCast,hsq] using h
  exact (mul_le_mul_of_nonneg_right hf (pow_nonneg hx0 A)).trans (by simpa only [mul_comm] using hh.le)

end ShortLinnikScales
end

section
namespace ShortLinnikBudget

theorem window_count_sq {X u : ℕ} (hX : 1 ≤ X) :
    (X:ℝ)*(↑(u / X.sqrt + 1):ℝ)^2 ≤ 8*(u:ℝ)^2+2*X := by
  have hp : 1 ≤ X.sqrt := Nat.le_sqrt'.2 (by simpa using hX)
  have hr : (1:ℝ) ≤ X.sqrt := by exact_mod_cast hp
  have hs : (X:ℝ) ≤ 4*((X.sqrt:ℕ):ℝ)^2 := by
    have hh := Nat.sqrt_lt'.mp (Nat.lt_succ_self X.sqrt)
    have h' : (X:ℝ) < ((X.sqrt:ℝ)+1)^2 := by exact_mod_cast hh
    nlinarith [sq_nonneg ((X.sqrt:ℝ)-1)]
  have hd : (↑(u / X.sqrt):ℝ)*(X.sqrt:ℝ) ≤ u := by exact_mod_cast Nat.div_mul_le_self u X.sqrt
  let v : ℝ := ↑(u / X.sqrt)
  have hv : 0 ≤ v := Nat.cast_nonneg _
  have hx : (X:ℝ)*v^2 ≤ 4*(u:ℝ)^2 := by
    have h2 := pow_le_pow_left₀ (mul_nonneg hv (Nat.cast_nonneg _)) hd 2
    nlinarith only [h2,mul_le_mul_of_nonneg_right hs (sq_nonneg v)]
  change (X:ℝ)*((u / X.sqrt + 1:ℕ):ℝ)^2 ≤ _
  rw [Nat.cast_add,Nat.cast_one]
  change (X:ℝ)*(v+1)^2 ≤ _
  nlinarith only [hx,mul_nonneg (Nat.cast_nonneg (α:=ℝ) X) (sq_nonneg (v-1))]

/-- Divide the rational-window variance by its Gallagher factor using qQ ≲ h. -/
theorem variance_budget {N Q q h u X C Z : ℝ}
    (hNQ : Q ≤ N) (hQ : 1 ≤ Q) (hq : 1 ≤ q) (hh : 1 ≤ h) (hu : 0 ≤ u) (huh : u ≤ h)
    (hX : 0 ≤ X) (hXN : X ≤ N) (hC : 1 ≤ C) (hZ : 1 ≤ Z)
    (hscale : q*Q ≤ 48*h) :
    Q*(4*C*q*u*X*Z^2 + 4*q^2*X*Z^2 + 9800*(8*u^2+2*X)*Z^4) ≤
      1200000*C*N*h^2*Z^4 := by
  have hq0 : 0 ≤ q := by linarith
  have hQ0 : 0 ≤ Q := by linarith
  have hh0 : 0 ≤ h := by linarith
  have hC0 : 0 ≤ C := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hq48 : q ≤ 48*h := (by nlinarith only [mul_nonneg hq0 (sub_nonneg.mpr hQ),hscale])
  have hQ48 : Q ≤ 48*h := by nlinarith only [mul_nonneg hQ0 (sub_nonneg.mpr hq),hscale]
  have z24 : Z^2 ≤ Z^4 := pow_le_pow_right₀ hZ (by norm_num)
  have cost : Q*q*u*X ≤ 48*N*h^2 := by
    calc Q*q*u*X ≤ (48*h)*h*N :=
           mul_le_mul (mul_le_mul (by simpa only [mul_comm] using hscale) huh hu (by positivity))
             hXN hX (by positivity)
         _ = _ := by ring
  have cost2 : Q*q^2*X ≤ 2304*N*h^2 := by
    calc Q*q^2*X = ((q*Q)*q)*X := by ring
         _ ≤ ((48*h)*(48*h))*N :=
           mul_le_mul (mul_le_mul hscale hq48 hq0 (by positivity)) hXN hX (by positivity)
         _ = _ := by ring
  have cost3 : Q*u^2 ≤ N*h^2 :=
    mul_le_mul hNQ (pow_le_pow_left₀ hu huh 2) (sq_nonneg _) hN0
  have cost4 : Q*X ≤ 48*N*h^2 := by
    have h1 := mul_le_mul hQ48 hXN hX (show 0 ≤ 48*h by positivity)
    nlinarith only [h1,mul_nonneg hN0 (mul_nonneg hh0 (sub_nonneg.mpr hh))]
  let W := C*Z^4
  have h2z : C*Z^2 ≤ W := mul_le_mul_of_nonneg_left z24 hC0
  have hz0 : 0 ≤ Z^2 := sq_nonneg _
  have hz : Z^2 ≤ W := z24.trans (le_mul_of_one_le_left (by positivity) hC)
  have hz4 : Z^4 ≤ W := le_mul_of_one_le_left (by positivity) hC
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have c1 := mul_le_mul cost h2z (mul_nonneg hC0 hz0) (show 0 ≤ 48*N*h^2 by positivity)
  have c2 := mul_le_mul cost2 hz hz0 (show 0 ≤ 2304*N*h^2 by positivity)
  have c3 := mul_le_mul cost3 hz4 (pow_nonneg (by linarith : 0 ≤ Z) _) (show 0≤N*h^2 by positivity)
  have c4 := mul_le_mul cost4 hz4 (pow_nonneg (by linarith : 0 ≤ Z) _) (show 0≤48*N*h^2 by positivity)
  have hpos := mul_nonneg (mul_nonneg hN0 (sq_nonneg h)) hW
  dsimp only [W] at *
  nlinarith only [c1,c2,c3,c4,hpos]

end ShortLinnikBudget
end

section
open Filter Finset
namespace ShortLinnikPrimeBudget

noncomputable def V (C : ℝ) (q X u : ℕ) : ℝ :=
      2*(q:ℝ)*(2*(C*(u:ℝ)*(X:ℝ)*Real.log (24*(q:ℝ)*(X:ℝ))^2) +
        2*(q:ℝ)*X*(2*Real.log (4*(X:ℝ))+2)^2) +
      2*(X:ℝ)*((↑(u / X.sqrt + 1):ℝ)*70*(Real.log X)^2)^2

theorem V_le (C : ℝ) (hC : 1 ≤ C) {N Q q X u h : ℕ}
    (hN : 4 ≤ N) (hQN : Q ≤ N) (hQ : 1 ≤ Q) (hqq : q ≤ Q) (hq : 1≤q) (hX : 1 ≤ X)
    (hXN : X ≤ N) (huh : u ≤ h) (hh : 1 ≤ h) (hs : q*Q ≤ 48*h) :
    V C q X u ≤ (1200000*C*(N:ℝ)*(h:ℝ)^2*(10*Real.log N)^4)/(Q:ℝ) := by
  let Z := 10*Real.log N
  have hpN : (4:ℝ) ≤ N := by exact_mod_cast hN
  have hpX : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hpq : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hxN : (X:ℝ) ≤ N := by exact_mod_cast hXN
  have hqN : (q:ℝ) ≤ N := by exact_mod_cast hqq.trans hQN
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ
  have hln : 1 ≤ Real.log N := (Real.le_log_iff_exp_le (by positivity)).mpr
    (by linarith only [Real.exp_one_lt_three,hpN])
  have hZ : 1 ≤ Z := by dsimp [Z]; linarith
  have hlx : Real.log X ≤ Z := (Real.log_le_log (by linarith) hxN).trans (by dsimp [Z]; linarith)
  have h24 : (24:ℝ) ≤ (N:ℝ)^3 := (by norm_num : (24:ℝ) ≤ 4^3).trans
    (pow_le_pow_left₀ (by norm_num) hpN 3)
  have hla : Real.log (24*(q:ℝ)*X) ≤ Z := by
    have hh : 24*(q:ℝ)*X ≤ (N:ℝ)^5 := by
      calc _ ≤ (N:ℝ)^3*N*N := by gcongr
           _ = _ := by ring
    have hlog := Real.log_le_log (by positivity) hh
    rw [Real.log_pow] at hlog
    norm_num only [Nat.cast_ofNat] at hlog
    dsimp [Z]; linarith
  have hlb : 2*Real.log (4*(X:ℝ))+2 ≤ Z := by
    have hh : 4*(X:ℝ) ≤ (N:ℝ)^2 := (mul_le_mul hpN hxN (by positivity) (by positivity)).trans_eq (sq _).symm
    have hlog := Real.log_le_log (by positivity) hh
    rw [Real.log_pow] at hlog
    norm_num only [Nat.cast_ofNat] at hlog
    dsimp [Z]; linarith
  have hlb0 : 0 ≤ 2*Real.log (4*(X:ℝ))+2 := by
    have hh : (1:ℝ) ≤ 4*X := by linarith
    linarith [Real.log_nonneg hh]
  have hla0 : 0 ≤ Real.log (24*(q:ℝ)*X) := Real.log_nonneg
    (by nlinarith only [mul_le_mul hpq hpX (by norm_num : (0:ℝ) ≤ 1) (by positivity : 0 ≤ (q:ℝ))])
  have hsq := ShortLinnikBudget.window_count_sq (u:=u) hX
  have hm : (X:ℝ)*((↑(u / X.sqrt + 1):ℝ)*70*(Real.log X)^2)^2 ≤
            4900*(8*(u:ℝ)^2+2*X)*Z^4 := by
    have h4 := pow_le_pow_left₀ (Real.log_natCast_nonneg X) hlx 4
    have hh' := mul_le_mul hsq h4 (pow_nonneg (Real.log_natCast_nonneg X) _) (by positivity : 0 ≤ 8*(u:ℝ)^2+2*X)
    nlinarith only [hh']
  have hb : V C q X u ≤
      4*C*q*u*X*Z^2 + 4*(q:ℝ)^2*X*Z^2 + 9800*(8*(u:ℝ)^2+2*X)*Z^4 := by
    unfold V
    have ha := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hla0 hla 2)
      (by positivity : 0 ≤ C*(q:ℝ)*u*X)
    have hbb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlb0 hlb 2)
      (by positivity : 0 ≤ (q:ℝ)^2*X)
    nlinarith only [hm,ha,hbb]
  apply (le_div_iff₀ hQ').mpr
  rw [mul_comm (V C q X u)]
  refine (mul_le_mul_of_nonneg_left hb hQ'.le).trans (ShortLinnikBudget.variance_budget
    (by exact_mod_cast hQN) (by exact_mod_cast hQ) (by exact_mod_cast hq) (by exact_mod_cast hh)
    (Nat.cast_nonneg u) (by exact_mod_cast huh) (Nat.cast_nonneg X) hxN hC hZ (by exact_mod_cast hs))

end ShortLinnikPrimeBudget
end

section
open Finset
namespace ShortLinnikMesh
def M (L : ℕ) := 2^(L+20)
def Q (L : ℕ) := 2^(L/2+10)
theorem size (L : ℕ) : (Q L)^2 ≤ M L ∧ M L ≤ 2*(Q L)^2 ∧ 1024 ≤ Q L := by
  unfold M Q
  rw [←pow_mul]
  constructor
  · exact Nat.pow_le_pow_right (by decide) (by omega)
  constructor
  · rw [←pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · change 2^10 ≤ 2^(L/2+10)
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem window {N L D q : ℕ} (hmD : 16*M L ≤ D) (hDN : 2*D ≤ N)
    (hq : 1 ≤ q) (hqq : q ≤ Q L) :
    let h := q*(Q L)/24
    1 ≤ h ∧ 2*h ≤ D ∧ q*(Q L) ≤ 48*h ∧
    6*(h:ℝ)*(2/((q:ℝ)*(Q L:ℝ))) ≤ 1 ∧
    ∀ j ∈ ShortLinnikGallagher.blocks (D-h) N,
      3 ≤ 2^j ∧ q ≤ 2^j ∧ 3*h ≤ 2^j ∧ 2^j ≤ N := by
  intro h
  obtain ⟨hl,_,hQ⟩ := size L
  have hpQ : 1 ≤ Q L := by omega
  have hqQ : q*Q L ≤ M L := (Nat.mul_le_mul_right _ hqq).trans ((sq _).symm.le.trans hl)
  have he : 1024 ≤ q*Q L := hQ.trans (Nat.le_mul_of_pos_left _ hq)
  have hu : 24*h ≤ q*Q L := by dsimp [h]; omega
  have hl' : q*Q L ≤ 48*h := by dsimp [h]; omega
  refine ⟨by dsimp [h]; omega,by omega,hl',?_,?_⟩
  · have hhq : (0:ℝ)<q := by exact_mod_cast hq
    have hhQ : (0:ℝ)<Q L := by exact_mod_cast hpQ
    rw [mul_div_assoc',div_le_iff₀ (by positivity)]
    have hh : 24*(h:ℝ) ≤ q*(Q L:ℝ) := by exact_mod_cast hu
    linarith
  · intro j hj
    obtain ⟨hj1,hj2⟩ := mem_filter.mp hj
    have h1 := mem_range.mp hj1
    have hupper := (Nat.pow_le_pow_right (by decide : 0<2)
      (show j≤Nat.log 2 N by omega)).trans (Nat.pow_log_le_self 2 (show N≠0 by omega))
    have hjlo : D-h < 2*(2^j) := hj2
    have hqM : q ≤ M L := (Nat.le_mul_of_pos_right _ hpQ).trans hqQ
    exact ⟨by omega,by omega,by omega,hupper⟩

end ShortLinnikMesh
end

section
open Finset
namespace ShortLinnikCount
open ShortLinnikMesh

set_option maxHeartbeats 800000 in
theorem marked_ratio : ∃ K : ℝ, 0<K ∧ ∀ L : ℕ, 100000≤L →
    ((ShortLinnikGrid.marked (M L) L).card:ℝ)/(Q L:ℝ) ≤ K*Real.exp (-(L:ℝ)/2000) := by
  obtain ⟨C,hC⟩ := ShortLinnikGrid.marked_count
  refine ⟨(C+1:ℝ)*4096,by positivity,?_⟩
  intro L hL
  let m := (M L:ℝ)
  let q := (Q L:ℝ)
  have hq : 0<q := by dsimp [q,Q]; positivity
  have hm : 0 < m := by dsimp [m,M]; positivity
  have hsq : m ≤ 2*q^2 := by
    change (↑(M L):ℝ) ≤ (2:ℝ)*(↑(Q L):ℝ)^2
    exact_mod_cast (size L).2.1
  let z := Real.exp ((L:ℝ)*Real.log 2/2)
  have hz : 0<z := Real.exp_pos _
  have zm : 1048576*z^2=m := by
    have hh : z*z=(2:ℝ)^L := by
      dsimp [z]
      rw [←Real.exp_add,show (L:ℝ)*Real.log 2/2 + L*Real.log 2/2 = Real.log 2*L by ring,
        Real.exp_mul,Real.exp_log (by norm_num : (0:ℝ)<2),Real.rpow_natCast]
    dsimp [m,M]; push_cast; rw [pow_add]; norm_num; rw [sq,hh]; ring
  have scale : m/q ≤ 2048*z := by
    apply (div_le_iff₀ hq).mpr
    have hzq : 512*z ≤ q := by
      by_contra! h
      have hh := mul_self_lt_mul_self hq.le h
      nlinarith only [hsq,zm,hh]
    nlinarith only [mul_le_mul_of_nonneg_right hzq hz.le,zm]
  let a := (781/1000:ℝ)*Real.log 3
  let b := Real.log (5/3)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hc := hC L hL
  change _ ≤ (C:ℝ)*(m*(5/3:ℝ)^(L+1)) at hc
  have h5 : (5/3:ℝ)^(L+1) = (5/3:ℝ)*Real.exp ((L:ℝ)*b) := by
    rw [pow_succ',mul_comm (L:ℝ) b,Real.exp_mul]
    dsimp [b]; rw [Real.exp_log (by norm_num : (0:ℝ)<5/3),Real.rpow_natCast]
  rw [h5] at hc
  have hex : Real.exp ((781/1000:ℝ)*(L+1)*Real.log 3) ≥ Real.exp ((L:ℝ)*a) := by
    apply Real.exp_le_exp.mpr
    dsimp [a] at *; linarith
  let card := ((ShortLinnikGrid.marked (M L) L).card:ℝ)
  have hcc : card*Real.exp ((L:ℝ)*a) ≤ (C:ℝ)*(m*((5/3:ℝ)*Real.exp ((L:ℝ)*b))) :=
    (mul_le_mul_of_nonneg_left hex (by dsimp [card]; positivity)).trans hc
  have raw : card ≤ (C:ℝ)*m*(5/3:ℝ)*Real.exp ((L:ℝ)*(b-a)) := by
    rw [mul_sub, Real.exp_sub, mul_div_assoc']
    exact (le_div_iff₀ (Real.exp_pos _)).mpr (hcc.trans_eq (by ring))
  have gap := ShortLinnikCells.sharp_margin
  have dec : z*Real.exp ((L:ℝ)*(b-a)) ≤ Real.exp (-(L:ℝ)/2000) := by
    dsimp only [z,b,a]
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith only [mul_le_mul_of_nonneg_right gap (Nat.cast_nonneg (α:=ℝ) L)]
  change card/q ≤ _
  calc _ ≤ (C:ℝ)*((5/3:ℝ)*(m/q))*Real.exp ((L:ℝ)*(b-a)) := by
             exact (div_le_div_of_nonneg_right raw hq.le).trans_eq (by ring)
       _ ≤ (C:ℝ)*(5/3:ℝ)*2048*(z*Real.exp ((L:ℝ)*(b-a))) := by
             nlinarith only [mul_le_mul_of_nonneg_right scale
               (by positivity : 0≤(C:ℝ)*(5/3:ℝ)*Real.exp ((L:ℝ)*(b-a)))]
       _ ≤ _ := by
             have hh := mul_le_mul_of_nonneg_left dec (by positivity : 0≤(C:ℝ)*(5/3:ℝ)*2048)
             refine hh.trans (mul_le_mul_of_nonneg_right (by nlinarith only [Nat.cast_nonneg (α:=ℝ) C]) (Real.exp_pos _).le)

end ShortLinnikCount
end

section
-- Local research module. Rational-window formulas adapted from the Cell section
-- of BlueBalancedShortMinorCellEnergy and the balanced prime sum proof of wangxuanran.
namespace ShortLinnikPrimeWindow
open Finset Filter
open scoped Classical
noncomputable section
open BalancedGoldbach.MajorKernel (phase norm_phase)
open BalancedShortMajor (arithmeticAmplitude)
open BalancedShiftedResidues (residueWindow)
open BalancedShiftedFixedSharp (polePrimitive)
open GoldbachBalancedLinear (primeWeight)

-- copied from Conjectures.Cuts.Task880472fb0b5daadb04b588fa (wangxuanran), there a private lemma root_at_rat
theorem root_at_rat {q : ℕ} (hq : 0<q) (a : ℕ) : (phase ((a:ℝ)/q))^q=1 := by
  have h : (q:ℝ)≠0 := by exact_mod_cast hq.ne'
  rw [←BalancedShortMajor.phase_nat,show (q:ℝ)*((a:ℝ)/q)=(a:ℝ) by field_simp]
  simpa only [Int.cast_natCast] using BalancedShortMajor.phase_integer (a:ℤ)

-- copied from Conjectures.Cuts.Task880472fb0b5daadb04b588fa (wangxuanran), there a private lemma ramanujan_positive
theorem ramanujan_positive {q : ℕ} [NeZero q] {a : ℕ} (ha : a.Coprime q) :
    (∑ v ∈ (univ : Finset (ZMod q)).filter IsUnit, (phase ((a:ℝ)/q))^v.val) =
      ((ArithmeticFunction.moebius q : ℤ):ℂ) := by
  let P := (univ : Finset (ZMod q)).filter IsUnit
  have hP : P.image ZMod.val=(range q).filter (fun j => j.Coprime q) := by
    ext j
    simp only [mem_image,mem_filter,mem_range,mem_univ,true_and,P]
    constructor
    · rintro ⟨v,hu,rfl⟩
      refine ⟨ZMod.val_lt v,?_⟩
      apply (ZMod.isUnit_iff_coprime _ _).mp
      rwa [ZMod.natCast_zmod_val]
    · rintro ⟨hj,hc⟩
      exact ⟨(j:ZMod q),(ZMod.isUnit_iff_coprime _ _).mpr hc,ZMod.val_natCast_of_lt hj⟩
  have hphase (v : ℕ) :
      (phase ((a:ℝ)/q))^v=(starRingEnd ℂ) (GoldbachDensity.rationalPhase a q v) := by
    have he : (starRingEnd ℂ) (GoldbachDensity.rationalPhase a q v)=
        Complex.exp (2*Real.pi*Complex.I*a*v/q) := by
      rw [GoldbachDensity.rationalPhase,←Complex.exp_conj]
      simp only [map_div₀,map_mul,map_neg,map_ofNat,map_natCast,Complex.conj_I,Complex.conj_ofReal]
      congr 1
      ring
    rw [←BalancedShortMajor.phase_nat]
    change phase ((v:ℝ)*((a:ℝ)/q))=(starRingEnd ℂ) (GoldbachDensity.rationalPhase a q v)
    rw [he,phase]
    congr 1
    push_cast
    ring
  change (∑ v∈P,(phase ((a:ℝ)/q))^v.val)=_
  rw [←sum_image (f:=fun v => (phase ((a:ℝ)/q))^v) (ZMod.val_injective q).injOn,hP]
  simp_rw [hphase]
  rw [←map_sum,GoldbachDensity.coprime_ramanujan_eq_moebius (NeZero.pos q) ha]
  exact map_intCast (starRingEnd ℂ) _

/-- The twisted prime window minus its pole term. -/
def twWin (q a : ℕ) (T : ℝ) (y u : ℕ) : ℂ :=
  (∑ n ∈ Ioc y (y+u), (primeWeight n:ℂ) * (phase ((a:ℝ)/q))^n * (n:ℂ)^((T:ℂ)*Complex.I)) -
    arithmeticAmplitude q * (polePrimitive T ((y:ℝ)+u) - polePrimitive T y)

-- the proof follows prime_prefix_at_rational of Conjectures.Cuts.Task880472fb0b5daadb04b588fa (wangxuanran), with a general twist and in square norm
theorem twWin_sq_le {q a : ℕ} [NeZero q] (ha : a.Coprime q) (T : ℝ) {y u : ℕ} (hq : q ≤ y)
    (hy : 1 ≤ y) :
    ‖twWin q a T y u‖^2 ≤ 2*(q:ℝ)*(∑ v : ZMod q, ‖residueWindow q T y u v‖^2) +
      2*((((u / y.sqrt + 1)*(Nat.log 2 (y+u)+1):ℕ):ℝ)*Real.log (y+u))^2 := by
  set w := phase ((a:ℝ)/q) with hwdef
  have hw : ‖w‖=1 := norm_phase _
  have hwq : w^q = 1 := root_at_rat (NeZero.pos q) a
  let P := (univ : Finset (ZMod q)).filter IsUnit
  let f := fun n : ℕ => if IsUnit (n:ZMod q) then w^n * (n:ℂ)^((T:ℂ)*Complex.I) else 0
  have hf (n : ℕ) (hn : n∈Ioc y (y+u)) : ‖f n‖≤1 := by
    have hnp : (0:ℝ)<n := by exact_mod_cast (Nat.zero_le y).trans_lt (mem_Ioc.mp hn).1
    unfold f
    split
    · rw [norm_mul,norm_pow,hw,one_pow,one_mul,
        show ‖(n:ℂ)^((T:ℂ)*Complex.I)‖=1 by
          simpa only [Complex.ofReal_natCast] using BalancedShiftedFixedSharp.norm_phase hnp T]
    · simp
  have hθ : (∑ n∈Ioc y (y+u),(primeWeight n:ℂ)*w^n*(n:ℂ)^((T:ℂ)*Complex.I)) =
      ∑ n∈Ioc y (y+u),(primeWeight n:ℂ)*f n := by
    apply sum_congr rfl
    intro n hn
    by_cases hp : n.Prime
    · have hUnit : IsUnit (n:ZMod q) := by
        rw [ZMod.isUnit_iff_coprime,Nat.Prime.coprime_iff_not_dvd hp]
        intro hDiv
        exact (not_le.mpr (hq.trans_lt (mem_Ioc.mp hn).1)) (Nat.le_of_dvd (NeZero.pos q) hDiv)
      simp only [f,hUnit,ite_true,mul_assoc]
    · simp only [primeWeight,hp,ite_false,Complex.ofReal_zero,zero_mul]
  set A := polePrimitive T ((y:ℝ)+u) - polePrimitive T y with hA
  have hΛ : (∑ n∈Ioc y (y+u),(ArithmeticFunction.vonMangoldt n:ℂ)*f n) =
      ∑ v∈P,(residueWindow q T y u v + A/(q.totient:ℂ))*w^v.val := by
    have h := BalancedGoldbach.mellin_rational_prefix_decompose y u T hwq
    change _ = ∑ v∈P,_
    rw [← h, sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases hu : IsUnit (n:ZMod q)
    · simp only [f,hu,ite_true]; ring
    · simp only [f,hu,ite_false,mul_zero]
  have hc : (∑ n∈Ioc y (y+u),(ArithmeticFunction.vonMangoldt n:ℂ)*f n) - arithmeticAmplitude q * A =
      ∑ v∈P, residueWindow q T y u v * w^v.val := by
    rw [hΛ]
    simp only [add_mul,sum_add_distrib,←mul_sum]
    rw [ramanujan_positive ha]
    unfold arithmeticAmplitude
    ring
  have hPow := ShortLinnikCells.prime_weight_error y u hy f hf
  have hsplit : twWin q a T y u = ((∑ n∈Ioc y (y+u),(primeWeight n:ℂ)*f n) -
      (∑ n∈Ioc y (y+u),(ArithmeticFunction.vonMangoldt n:ℂ)*f n)) +
      ∑ v∈P, residueWindow q T y u v * w^v.val := by
    rw [← hc, twWin, hθ]; ring
  have hLc : ‖(∑ n∈Ioc y (y+u),(primeWeight n:ℂ)*f n) -
      (∑ n∈Ioc y (y+u),(ArithmeticFunction.vonMangoldt n:ℂ)*f n)‖ ≤
      (((u / y.sqrt + 1)*(Nat.log 2 (y+u)+1):ℕ):ℝ)*Real.log (y+u) := by
    rw [norm_sub_rev]; exact hPow
  have hR : ‖∑ v∈P, residueWindow q T y u v * w^v.val‖ ≤ ∑ v∈P, ‖residueWindow q T y u v‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    apply sum_congr rfl
    intro v _
    rw [norm_mul,norm_pow,hw,one_pow,mul_one]
  have hCS : (∑ v∈P, ‖residueWindow q T y u v‖)^2 ≤
      (q:ℝ) * ∑ v : ZMod q, ‖residueWindow q T y u v‖^2 := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := P) (f := fun v => ‖residueWindow q T y u v‖)
    have hcard : (P.card:ℝ) ≤ q := by
      exact_mod_cast (card_filter_le _ _).trans_eq (ZMod.card q)
    have h2 : (∑ v∈P, ‖residueWindow q T y u v‖^2) ≤ ∑ v : ZMod q, ‖residueWindow q T y u v‖^2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    calc _ ≤ (P.card:ℝ) * ∑ v∈P, ‖residueWindow q T y u v‖^2 := h1
      _ ≤ (q:ℝ) * ∑ v : ZMod q, ‖residueWindow q T y u v‖^2 :=
          mul_le_mul hcard h2 (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  rw [hsplit]
  have hn := norm_add_le ((∑ n∈Ioc y (y+u),(primeWeight n:ℂ)*f n) -
      (∑ n∈Ioc y (y+u),(ArithmeticFunction.vonMangoldt n:ℂ)*f n))
      (∑ v∈P, residueWindow q T y u v * w^v.val)
  have hLc0 := (norm_nonneg _).trans hLc
  have hR0 : 0 ≤ ∑ v∈P, ‖residueWindow q T y u v‖ := sum_nonneg fun _ _ => norm_nonneg _
  have h3 := hn.trans (add_le_add hLc hR)
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  nlinarith [sq_nonneg (((((u / y.sqrt + 1)*(Nat.log 2 (y+u)+1):ℕ):ℝ)*Real.log (y+u)) -
    ∑ v∈P, ‖residueWindow q T y u v‖), hCS, h4]

theorem twWin_variance (hGRH : Goldbach.GRH) : ∃ C : ℝ, 0 < C ∧ ∀ (q a : ℕ) [NeZero q] (T : ℝ) (X u : ℕ),
    a.Coprime q → 3 ≤ X → q ≤ X → |T| ≤ (X:ℝ)^2 → 1 ≤ u → 3*u ≤ X →
    (∑ y ∈ Ico X (2*X), ‖twWin q a T y u‖^2) ≤
      2*(q:ℝ)*(2*(C*(u:ℝ)*(X:ℝ)*Real.log (24*(q:ℝ)*(X:ℝ))^2) +
        2*(q:ℝ)*X*(2*Real.log (4*(X:ℝ))+2)^2) + 2*(X:ℝ)*((↑(u / X.sqrt + 1):ℝ)*70*(Real.log X)^2)^2 := by
  obtain ⟨C, hC, hmean⟩ := BalancedGoldbach.discrete_residue_mellin_mean hGRH
  refine ⟨C, hC, ?_⟩
  intro q a _ T X u ha hX hqX hT hu1 hu3
  have hu3' : (u:ℝ) ≤ (X:ℝ)/3 := by
    have : (3:ℝ)*(u:ℝ) ≤ X := by exact_mod_cast hu3
    linarith
  have hm := hmean q T X u (by omega) hqX hT hu1 hu3'
  have hpoint : ∀ y ∈ Ico X (2*X), ‖twWin q a T y u‖^2 ≤
      2*(q:ℝ)*(∑ v : ZMod q, ‖residueWindow q T y u v‖^2) + 2*((↑(u / X.sqrt + 1):ℝ)*70*(Real.log X)^2)^2 := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := mem_Ico.mp hy
    have h1 := twWin_sq_le ha T (y := y) (u := u) (hqX.trans hy1) (by omega)
    have hlog := BalancedGoldbach.log_power_cost X (y+u) hX (by omega)
    have hb : (↑(Nat.log 2 (y+u)+1):ℝ)*Real.log (y+u) ≤ 70*(Real.log X)^2 := by
      push_cast at hlog ⊢
      have hl : 0 ≤ Real.log ((y:ℝ)+u) := by simpa only [←Nat.cast_add] using Real.log_natCast_nonneg (y+u)
      nlinarith only [hlog, mul_nonneg (by positivity : 0 ≤ ((Nat.log 2 (y+u):ℕ):ℝ)+1) hl]
    have hdiv : u/y.sqrt ≤ u/X.sqrt := Nat.div_le_div_left (Nat.sqrt_le_sqrt hy1)
      (Nat.le_sqrt'.2 (by norm_num; omega))
    have hscale : (↑(u/y.sqrt+1):ℝ) ≤ ↑(u/X.sqrt+1) := by exact_mod_cast Nat.add_le_add_right hdiv 1
    have hlog' : (↑((u / y.sqrt + 1)*(Nat.log 2 (y+u)+1)):ℝ)*Real.log (y+u) ≤
        (↑(u / X.sqrt + 1):ℝ)*70*(Real.log X)^2 := by
      rw [Nat.cast_mul,mul_assoc,mul_assoc]
      exact mul_le_mul hscale hb (mul_nonneg (Nat.cast_nonneg _) (by simpa only [←Nat.cast_add] using Real.log_natCast_nonneg (y+u))) (Nat.cast_nonneg _)
    have h0 : 0 ≤ (((u / y.sqrt + 1)*(Nat.log 2 (y+u)+1):ℕ):ℝ)*Real.log (y+u) := by
      have : (0:ℝ) ≤ Real.log ((y:ℝ)+(u:ℝ)) := by
        rw [← Nat.cast_add]; exact Real.log_natCast_nonneg _
      positivity
    have h2 := pow_le_pow_left₀ h0 hlog' 2
    linarith
  have hre : (∑ y ∈ Ico X (2*X), ∑ v : ZMod q, ‖residueWindow q T y u v‖^2) =
      ∑ v : ZMod q, ∑ j ∈ range X, ‖residueWindow q T ((X:ℝ)+j) u v‖^2 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro v _
    rw [Finset.sum_Ico_eq_sum_range, show 2*X - X = X by omega]
    apply sum_congr rfl
    intro j _
    rw [Nat.cast_add]
  calc (∑ y ∈ Ico X (2*X), ‖twWin q a T y u‖^2)
      ≤ ∑ y ∈ Ico X (2*X), (2*(q:ℝ)*(∑ v : ZMod q, ‖residueWindow q T y u v‖^2) +
          2*((↑(u / X.sqrt + 1):ℝ)*70*(Real.log X)^2)^2) := sum_le_sum hpoint
    _ = 2*(q:ℝ)*(∑ v : ZMod q, ∑ j ∈ range X, ‖residueWindow q T ((X:ℝ)+j) u v‖^2) +
          2*(X:ℝ)*((↑(u / X.sqrt + 1):ℝ)*70*(Real.log X)^2)^2 := by
        rw [sum_add_distrib, ← mul_sum, hre, sum_const, Nat.card_Ico, nsmul_eq_mul,
          show 2*X - X = X by omega]
        ring
    _ ≤ _ := by
        have hq0 : (0:ℝ) ≤ 2*(q:ℝ) := by positivity
        linarith [mul_le_mul_of_nonneg_left hm hq0]
end
end ShortLinnikPrimeWindow
end

section
open Finset MeasureTheory
namespace ShortLinnikLocal
noncomputable section
open BalancedShortMajor (arithmeticAmplitude)
open ShortLinnikSmoothing
open ShortLinnikMesh

def c (q a n : ℕ) : ℂ := (pw n:ℂ)*(E ((a:ℝ)/q))^n-arithmeticAmplitude q
def S (N D : ℕ) := poly N (fun n => weight N D n*pw n)
def model (N D q a : ℕ) (t : ℝ) :=
  arithmeticAmplitude q * ShortLinnikProfiles.kernel N D (t-(a:ℝ)/q)

theorem csum (q a y u : ℕ) :
    (∑ n ∈ Ioc y (y+u), c q a n) = ShortLinnikPrimeWindow.twWin q a 0 y u := by
  unfold c ShortLinnikPrimeWindow.twWin
  simp only [Complex.ofReal_zero,zero_mul,Complex.cpow_zero,mul_one,sum_sub_distrib,
    sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.add_sub_cancel_left]
  simp only [BalancedShiftedFixedSharp.polePrimitive,BalancedShiftedSmoothed.pole,Complex.ofReal_zero,
    zero_mul,add_zero,Complex.cpow_one,div_one,Complex.ofReal_add,add_sub_cancel_left]
  change ((∑ n ∈ Ioc y (y+u), (pw n:ℂ)*(E ((a:ℝ)/q))^n)-_) = _ - _
  congr 1 <;> first | rfl | simp only [Complex.ofReal_natCast,mul_comm]

theorem weight_above {N D n : ℕ} (hD : 0 < D) (hDN : 2*D≤N) (hn : N≤n) :
    weight N D n=0 := by
  have hd : (0:ℝ)<D := by exact_mod_cast hD
  have h1 : 2*(D:ℝ)≤N := by exact_mod_cast hDN
  have h2 : (N:ℝ)≤n := by exact_mod_cast hn
  have l1 : (1:ℝ) ≤ ((n:ℝ)-D)/D := (le_div_iff₀ hd).mpr (by linarith)
  have l2 : (1:ℝ) ≤ ((n:ℝ)-((N:ℝ)-D))/D := (le_div_iff₀ hd).mpr (by linarith)
  simp only [weight,ramp,min_eq_left (l1.trans (le_max_right ..)),min_eq_left (l2.trans (le_max_right ..)), sub_self]

set_option maxHeartbeats 600000 in
theorem residual (q a N D h : ℕ) (hd : 0<D) (hDN : 2*D≤N) (t : ℝ) :
    Vcr.poly (N+h+1) (fun n => c q a n*(weight N D n:ℂ)) (t-(a:ℝ)/q) =
      S N D t-model N D q a t := by
  let r := (a:ℝ)/q
  let b := fun n => c q a n*(weight N D n:ℂ)
  have hsub : range (N+1) ⊆ range (N+h+1) := range_mono (by omega)
  unfold Vcr.poly
  rw [←sum_subset hsub]
  · unfold S poly model ShortLinnikProfiles.kernel
    rw [mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro n _
    have add : E ((n:ℝ)*t) = (E r)^n * (E (t-r))^n := by
      have hEt : E t = E r * E (t-r) := by
        calc E t = E (r+(t-r)) := congrArg E (by ring)
             _ = _ := BalancedShortMajor.phase_additive _ _
      calc E ((n:ℝ)*t) = (E t)^n := BalancedShortMajor.phase_nat n t
           _ = _ := by rw [hEt,mul_pow]
    have single : V31.phase ((n:ℝ)*(t-(a:ℝ)/q)) = (E (t-r))^n := BalancedShortMajor.phase_nat _ _
    dsimp only [c]
    rw [add,single]
    change (((pw n:ℂ)*E r^n-arithmeticAmplitude q)*(weight N D n:ℂ))*(E (t-r))^n = _
    push_cast
    ring
  · intro n _ hn
    simp [weight_above hd hDN (show N≤n by have hh := Nat.not_lt.mp (fun h => hn (mem_range.mpr h)); omega)]

theorem cell_cost (hGRH : Goldbach.GRH) : ∃ K : ℝ, 0<K ∧
    ∀ N L D q a : ℕ, 4≤N → 16*M L≤D → 2*D≤N → 1≤q → q≤Q L → a.Coprime q →
    let δ := 2/((q:ℝ)*(Q L:ℝ))
    (∫ β in (-δ)..δ, ‖S N D (β+(a:ℝ)/q)-model N D q a (β+(a:ℝ)/q)‖^2) ≤
      K*(N:ℝ)*((Nat.log 2 N:ℝ)+1)*(10*Real.log N)^4/(Q L:ℝ) := by
  obtain ⟨C,hC,H⟩ := ShortLinnikPrimeWindow.twWin_variance hGRH
  let C' := max C 1
  refine ⟨19200000*C',by dsimp [C']; positivity,?_⟩
  intro N L D q a hN hD hDN hq hqq ha δ
  obtain ⟨hQ2,_,hQ3⟩ := size L
  have hQ : 1≤Q L := by omega
  have hQM : Q L≤M L := (Nat.le_self_pow (by decide : 2≠0) (Q L)).trans hQ2
  have hQN : Q L≤N := by omega
  have hd : 0<D := by omega
  let h := q*(Q L)/24
  obtain ⟨hh,hhd,hscale,hwidth,hj⟩ := window hD hDN hq hqq
  haveI : NeZero q := ⟨by omega⟩
  let B := (1200000*C'*(N:ℝ)*(h:ℝ)^2*(10*Real.log N)^4)/(Q L:ℝ)
  have hB : 0≤B := by dsimp [B,C']; positivity
  have bounds (j : ℕ) (hm : j ∈ ShortLinnikGallagher.blocks (D-h) N) (u : ℕ) (hu : 1≤u) (huh : u≤h) :
      ∑ y ∈ Ico (2^j) (2*2^j), ‖∑ n ∈ Ioc y (y+u), c q a n‖^2 ≤ B := by
    obtain ⟨hX,hqX,h3,hXN⟩ := hj j hm
    simp only [csum]
    have hvar := H q a 0 (2^j) u ha hX hqX (by positivity) hu (by omega)
    change _ ≤ ShortLinnikPrimeBudget.V C q (2^j) u at hvar
    refine hvar.trans (le_trans ?_ (ShortLinnikPrimeBudget.V_le C' (le_max_right ..) hN hQN hQ hqq hq
      (by omega) hXN huh hh hscale))
    unfold ShortLinnikPrimeBudget.V
    gcongr; exact le_max_left .. 
  have hg := ShortLinnikGallagher.smoothed_cell (δ:=δ) hd hh hhd hDN
    (by dsimp [δ]; positivity) hwidth (c q a) B hB bounds
  have eq (β : ℝ) := residual q a N D h hd hDN (β+(a:ℝ)/q)
  simp only [add_sub_cancel_right] at eq
  change (h:ℝ)^2/4*(∫ t in (-δ)..δ, ‖Vcr.poly (N+h+1) (fun n => c q a n*(weight N D n:ℂ)) t‖^2) ≤ _ at hg
  simp_rw [eq] at hg
  have hhr : (0:ℝ) < h := by exact_mod_cast hh
  have hQr : (0:ℝ) < Q L := by exact_mod_cast hQ
  dsimp only [B] at hg
  refine (le_of_mul_le_mul_left ?_ (by positivity : 0<(h:ℝ)^2/4))
  refine hg.trans_eq ?_
  ring

end
end ShortLinnikLocal
end

section
open Filter
open scoped Topology
namespace ShortLinnikChoice
open ShortLinnikMesh
noncomputable def x (N : ℕ) := Real.logb 2 (N:ℝ)
noncomputable def width (N : ℕ) := ⌊(N:ℝ)/(Real.log N)^4⌋₊

set_option maxHeartbeats 1500000 in
theorem bounds {κ ε : ℝ} (hκ : 0<κ) (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ∀ L : ℕ, 1≤L → Nat.log 2 N/20 ≤ L → L ≤ ⌊x N-Real.sqrt (x N)⌋₊ →
    4≤N ∧ 100000≤L ∧ 16*M L≤width N ∧ 2*width N≤N ∧
    ⌊(N:ℝ)^(1-κ)⌋₊ ≤ width N ∧
    (3*(width N:ℝ)+1)*(Real.log N)^2 ≤ ε*N ∧
    (Q L:ℝ) ≤ Real.sqrt N/((Nat.log 2 N:ℝ)^8) ∧
    Real.sqrt N*(Q L:ℝ)*(Real.log (((Q L)+2:ℕ):ℝ))^2 ≤ ε*N := by
  have hln := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hk := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (4:ℝ) κ hκ).comp hln).eventually
    (gt_mem_nhds zero_lt_one)
  have he := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2:ℝ) 1 zero_lt_one).comp hln).eventually
    (gt_mem_nhds (half_pos hε))
  have hG := ShortLinnikScales.upper_saving 16 (show (0:ℝ) < 1/1048576 by norm_num)
  have hD := ShortLinnikScales.upper_saving 4 (show (0:ℝ) < 1/(16*1048576) by norm_num)
  have heQ := ShortLinnikScales.upper_saving 4 (show (0:ℝ)<(ε/4)^2/1048576 by positivity)
  have heL := hln.eventually_ge_atTop (max 3000000 (max 2 (6/ε)))
  filter_upwards [hk,he,hG,hD,heQ,heL,eventually_ge_atTop (4:ℕ)] with N hk' he' hG' hD' hQ' hL' hN
  change max 3000000 (max 2 (6/ε)) ≤ Real.log N at hL'
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hz : (2:ℝ) ≤ Real.log N := (le_max_left _ _).trans ((le_max_right _ _).trans hL')
  have hzpos : 0 < Real.log N := by linarith
  have hez : (6:ℝ)/ε ≤ Real.log N := (le_max_right _ _).trans ((le_max_right _ _).trans hL')
  have h2 : (0:ℝ)<Real.log 2 := Real.log_pos (by norm_num)
  have hlogx : Real.log N ≤ x N := by
    apply (le_div_iff₀ h2).mpr
    exact (mul_le_mul_of_nonneg_left (le_of_lt (by linarith only [Real.log_two_lt_d9] : Real.log 2<1)) hzpos.le).trans_eq (mul_one _)
  have hxp : 0 < x N := hzpos.trans_le hlogx
  have hwidth := Nat.floor_le (show 0≤(N:ℝ)/(Real.log N)^4 by positivity)
  change (width N:ℝ) ≤ _ at hwidth
  intro L hl hlo hhi
  have hlen := ShortLinnikScales.lower_length N L hlo
  have hLbig := (le_max_left _ _).trans hL'
  have hmass := hD' L hl hhi
  have hmassQ := hQ' L hl hhi
  have hmassG := hG' L hl hhi
  change (2:ℝ)^L/(N:ℝ)*(x N)^4 ≤ _ at hmass hmassQ
  change (2:ℝ)^L/(N:ℝ)*(x N)^16 ≤ _ at hmassG
  have hM : (M L:ℝ) = 1048576*(2:ℝ)^L := by unfold M; push_cast; rw [pow_add]; norm_num; ring
  have hQsq : (Q L:ℝ)^2 ≤ (M L:ℝ) := by exact_mod_cast (size L).1
  have h4 : (Real.log N)^4 ≤ (x N)^4 := pow_le_pow_left₀ hzpos.le hlogx _
  have hDsmall : 16*M L ≤ width N := by
    apply Nat.le_floor
    rw [Nat.cast_mul,Nat.cast_ofNat,hM,le_div_iff₀ (by positivity)]
    rw [div_mul_eq_mul_div,div_le_div_iff₀ hn (by norm_num)] at hmass
    nlinarith only [hmass,mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ (2:ℝ)^L)]
  have h2D : 2*width N≤N := by
    have hh := (le_div_iff₀ (by positivity)).mp hwidth
    have hz4 : (2:ℝ)≤(Real.log N)^4 := (by norm_num : (2:ℝ) ≤ 2^4).trans (pow_le_pow_left₀ (by norm_num) hz _)
    exact_mod_cast (show 2*(width N:ℝ) ≤ N by nlinarith only [hh,mul_le_mul_of_nonneg_left hz4 (Nat.cast_nonneg (width N))])
  have hcut : ⌊(N:ℝ)^(1-κ)⌋₊ ≤ width N := by
    apply Nat.floor_mono
    rw [le_div_iff₀ (by positivity)]
    have hk'' : (Real.log N)^4 * Real.exp (-(κ*Real.log N)) < 1 := by
      simpa only [Function.comp_apply,neg_mul, Real.rpow_ofNat] using hk'
    have hpow : (N:ℝ)^(1-κ) = (N:ℝ)*Real.exp (-(κ*Real.log N)) := by
      rw [Real.rpow_def_of_pos hn,mul_sub,mul_one,Real.exp_sub,Real.exp_log hn,Real.exp_neg,mul_comm κ,div_eq_mul_inv]
    rw [hpow]
    nlinarith only [mul_le_mul_of_nonneg_right hk''.le hn.le]
  have hcuterr : (3*(width N:ℝ)+1)*(Real.log N)^2 ≤ ε*N := by
    have hh := (le_div_iff₀ (by positivity)).mp hwidth
    have hNexp : Real.exp (-(Real.log N)) = 1/(N:ℝ) := by rw [Real.exp_neg,Real.exp_log hn,one_div]
    have he'' : (Real.log N)^2 / (N:ℝ) < ε/2 := by
      simpa only [Function.comp_apply,Real.rpow_ofNat,neg_one_mul,hNexp,mul_one_div] using he'
    have hzε := (div_le_iff₀ hε).mp hez
    have hw' : 3*(width N:ℝ)*(Real.log N)^2 ≤ (ε/2)*(N:ℝ) := by
      have hh' : 6 ≤ ε*(Real.log N)^2 := by
        nlinarith only [hzε,mul_nonneg (mul_nonneg hε.le hzpos.le) (show 0 ≤ Real.log N-1 by linarith)]
      nlinarith only [mul_le_mul_of_nonneg_left hh' (mul_nonneg (Nat.cast_nonneg (width N)) (sq_nonneg (Real.log N))),
        mul_le_mul_of_nonneg_left hh hε.le]
    nlinarith only [hw',(div_lt_iff₀ hn).mp he'']
  have hsep : (Q L:ℝ)*(x N)^8 ≤ Real.sqrt N := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ hn (by norm_num)] at hmassG
    have hsq : ((Q L:ℝ)*(x N)^8)^2 ≤ (Real.sqrt N)^2 := by
      rw [Real.sq_sqrt hn.le,mul_pow,←pow_mul]
      norm_num only [Nat.reduceMul] at *
      rw [hM] at hQsq
      nlinarith only [hmassG,mul_le_mul_of_nonneg_right hQsq (pow_nonneg hxp.le 16)]
    exact (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp hsq
  have hNat : (Nat.log 2 N:ℝ) ≤ x N := Real.natLog_le_logb N 2
  have hNat1 : 0 < Nat.log 2 N := Nat.log_pos (by decide) (by omega)
  have hQP : (Q L:ℝ) ≤ Real.sqrt N/(Nat.log 2 N:ℝ)^8 := by
    apply (le_div_iff₀ (by positivity)).mpr
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hNat 8) (Nat.cast_nonneg _)).trans hsep
  have hQN : Q L ≤ N := by
    have hh := (Nat.le_self_pow (by decide : 2≠0) (Q L)).trans (size L).1
    omega
  have hlQ : Real.log (((Q L)+2:ℕ):ℝ) ≤ 2*x N := by
    have hh : (((Q L)+2:ℕ):ℝ) ≤ (N:ℝ)^2 := by
      have h := (show (Q L:ℝ) ≤ N by exact_mod_cast hQN)
      push_cast; nlinarith only [h, show (4:ℝ) ≤ N by exact_mod_cast hN, sq_nonneg ((N:ℝ)-2)]
    have hh' := Real.log_le_log (by positivity) hh
    rw [Real.log_pow] at hh'; norm_num only [Nat.cast_ofNat] at hh'
    linarith
  have htail : (Q L:ℝ)*(x N)^2 ≤ (ε/4)*Real.sqrt N := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ hn (by norm_num)] at hmassQ
    have hh : ((Q L:ℝ)*(x N)^2)^2 ≤ ((ε/4)*Real.sqrt N)^2 := by
      rw [mul_pow,mul_pow,Real.sq_sqrt hn.le,←pow_mul]
      norm_num only [Nat.reduceMul] at *
      rw [hM] at hQsq
      nlinarith only [hmassQ,mul_le_mul_of_nonneg_right hQsq (pow_nonneg hxp.le 4)]
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hh
  refine ⟨hN,?_,hDsmall,h2D,hcut,hcuterr,hQP,?_⟩
  · have hh := mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by linarith only [Real.log_two_lt_d9])
        (show 0 ≤ 20*((L:ℝ)+1)+1 by positivity)
    exact_mod_cast (show (100000:ℝ) ≤ L by linarith)
  · have hh := pow_le_pow_left₀ (Real.log_natCast_nonneg _) hlQ 2
    have h1 := mul_le_mul_of_nonneg_left hh (show 0≤Real.sqrt N*(Q L:ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_left htail (Real.sqrt_nonneg (N:ℝ))
    nlinarith only [h1,h2,Real.sq_sqrt hn.le,
      show (ε/4)*(Real.sqrt N)^2 = (ε/4)*(N:ℝ) by rw [Real.sq_sqrt hn.le]]

end ShortLinnikChoice
end

section
open MeasureTheory Finset
namespace ShortLinnikCover
noncomputable section
open ShortLinnikLocal ShortLinnikGrid ShortLinnikProfiles ShortLinnikSmoothing ShortLinnikMesh
def r (k : ℕ×ℕ) : ℝ := (k.2:ℝ)/k.1
def omegaR (R : ℝ) (k : ℕ×ℕ) := 1/((k.1:ℝ)*R)
def tail (R : ℝ) (k : ℕ×ℕ) := {t : ℝ | omegaR R k < |t-r k| ∧ |t-r k| ≤ 1/2}
def exceptional (P R : ℝ) (L : ℕ) := {t : ℝ | t ∉ major P R ∧ (25/32:ℝ)*L ≤ ‖ShortLinnikCells.G L t‖}
theorem meas_major (P R : ℝ) : MeasurableSet (major P R) := by
  classical
  have he : major P R = ⋃ q : ℕ, ⋃ a : ℕ, (if 1≤q ∧ (q:ℝ)≤P ∧ a≤q ∧ a.Coprime q then
      {t : ℝ | |t-(a:ℝ)/q|≤1/((q:ℝ)*R)} else ∅) := by
    ext t
    simp only [major,Set.mem_setOf_eq,Set.mem_iUnion]
    constructor
    · rintro ⟨q,a,hq,hp,ha,hc,ht⟩
      exact ⟨q,a,by simpa only [Set.mem_setOf_eq,if_pos (show 1≤q ∧ (q:ℝ)≤P ∧ a≤q ∧ a.Coprime q from ⟨hq,hp,ha,hc⟩)] using ht⟩
    · rintro ⟨q,a,h⟩
      split_ifs at h with hc
      · exact ⟨q,a,hc.1,hc.2.1,hc.2.2.1,hc.2.2.2,h⟩
      · exact False.elim h
  rw [he]
  apply MeasurableSet.iUnion; intro q
  apply MeasurableSet.iUnion; intro a
  split_ifs
  · exact measurableSet_le (by fun_prop) measurable_const
  · exact MeasurableSet.empty

theorem meas_exceptional (P R : ℝ) (L : ℕ) : MeasurableSet (exceptional P R L) := by
  have hc : Continuous (ShortLinnikCells.G L) := by unfold ShortLinnikCells.G ShortLinnikCells.e; fun_prop
  exact (meas_major P R).compl.inter (measurableSet_le measurable_const hc.norm.measurable)
theorem meas_tail (R : ℝ) (k : ℕ×ℕ) : MeasurableSet (tail R k) :=
  (measurableSet_lt (measurable_const (a:=omegaR R k)) (by fun_prop : Measurable (fun t : ℝ => |t-r k|))).inter
    (measurableSet_le (by fun_prop : Measurable (fun t : ℝ => |t-r k|)) (measurable_const (a:=(1/2:ℝ))))
theorem contS (N D : ℕ) : Continuous (S N D) := by unfold S poly E; fun_prop
theorem contT (N D q a : ℕ) : Continuous (model N D q a) := by unfold model kernel E; fun_prop
theorem ind_int {U : Set ℝ} (hu : MeasurableSet U) {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    IntervalIntegrable (U.indicator f) volume a b :=
  ⟨(hf.intervalIntegrable a b).1.indicator hu,(hf.intervalIntegrable a b).2.indicator hu⟩

theorem tail_cost (N D : ℕ) (R : ℝ) (hR : 2≤R) (hD : 2*D≤N) (k : ℕ×ℕ) (hq : 1≤k.1) :
    (∫ t in (0:ℝ)..1, (tail R k).indicator (fun t => ‖model N D k.1 k.2 t‖^2) t) ≤
      2*(k.1:ℝ)*R/(k.1.totient:ℝ)^2 := by
  classical
  let ω := omegaR R k
  let A := ‖BalancedShortMajor.arithmeticAmplitude k.1‖^2
  let F := fun β : ℝ => if ω < |β| then ‖kernel N D β‖^2 else 0
  have hqr : (1:ℝ)≤k.1 := by exact_mod_cast hq
  have hrp : 0<R := by linarith
  have hw : 0<ω := by dsimp [ω,omegaR]; positivity
  have hw2 : ω ≤ 1/2 := by
    apply (div_le_div_iff₀ (by positivity : 0<(k.1:ℝ)*R) (by norm_num : (0:ℝ)<2)).mpr
    nlinarith only [hR,mul_le_mul_of_nonneg_right hqr hrp.le]
  have F0 : 0≤F := by intro β; dsimp [F]; split_ifs <;> positivity
  have hfi (a b : ℝ) : IntervalIntegrable (fun t => F (t-r k)) volume a b := by
    have e : (fun t => F (t-r k)) = ({t : ℝ | ω < |t-r k|} : Set ℝ).indicator (fun t => ‖kernel N D (t-r k)‖^2) := by rfl
    rw [e]
    apply ind_int (measurableSet_lt measurable_const (by fun_prop))
    unfold kernel E; fun_prop
  have H := shift_bound (meas_tail R k) (r k) (-(1/2)) (1/2) (by norm_num) F F0 (hfi _ _) (by
    intro t ht; exact abs_le.mp ht.2)
  have he (t : ℝ) : (tail R k).indicator (fun t => ‖model N D k.1 k.2 t‖^2) t =
      A*(tail R k).indicator (fun t => F (t-r k)) t := by
    by_cases h : t ∈ tail R k
    · simp only [Set.indicator_of_mem h,model,norm_mul,mul_pow,A,F,r,if_pos (show ω < |t-(k.2:ℝ)/k.1| from h.1)]
    · simp only [Set.indicator_of_notMem h,mul_zero]
  have hA : 0≤A := sq_nonneg _
  have hφ : (0:ℝ)<k.1.totient := by exact_mod_cast Nat.totient_pos.mpr (show 0<k.1 by omega)
  have ha : ‖BalancedShortMajor.arithmeticAmplitude k.1‖ ≤ 1/(k.1.totient:ℝ) := by
    unfold BalancedShortMajor.arithmeticAmplitude
    rw [norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (GoldbachDensity.norm_moebius_le _) hφ.le
  have hA' := pow_le_pow_left₀ (norm_nonneg _) ha 2
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul]
  have ht := tail_integral N D hD hw hw2 (le_refl _) (by norm_num : -(1/2:ℝ) ≤ 1/2) (le_refl _)
  calc _ ≤ A*(2/ω) := mul_le_mul_of_nonneg_left (H.trans ht) hA
       _ ≤ (1/(k.1.totient:ℝ))^2*(2/ω) := mul_le_mul_of_nonneg_right hA' (by positivity)
       _ = _ := by dsimp [ω,omegaR]; ring_nf; simp

end
end ShortLinnikCover
end

section
open Finset MeasureTheory
namespace ShortLinnikCover
open ShortLinnikLocal ShortLinnikGrid ShortLinnikMesh
theorem lift_res (N D L j q a : ℕ) {B : ℝ} (hd : ∀ t ∈ cell (M L) j, |t-(a:ℝ)/q| ≤ 2/((q:ℝ)*(Q L:ℝ)))
    (hb : let δ := 2/((q:ℝ)*(Q L:ℝ))
          (∫ β in (-δ)..δ, ‖S N D (β+(a:ℝ)/q)-model N D q a (β+(a:ℝ)/q)‖^2) ≤ B) :
    (∫ t in (0:ℝ)..1, (cell (M L) j).indicator (fun t => ‖S N D t-model N D q a t‖^2) t) ≤ B := by
  let rj := (a:ℝ)/q
  let δ := 2/((q:ℝ)*(Q L:ℝ))
  let F := fun β => ‖S N D (β+rj)-model N D q a (β+rj)‖^2
  have e (t : ℝ) : F (t-rj) = ‖S N D t-model N D q a t‖^2 := by dsimp only [F]; rw [sub_add_cancel]
  have hδ : 0≤δ := by dsimp [δ]; positivity
  have hs := shift_bound (U:=cell (M L) j) measurableSet_Icc rj (-δ) δ (by linarith) F (fun _ => sq_nonneg _) (by
    simp only [e]
    exact (((contS N D).sub (contT N D q a)).norm.pow 2).intervalIntegrable _ _)
    (by intro t h; exact abs_le.mp (hd t h))
  simp only [e] at hs
  exact hs.trans hb
end ShortLinnikCover
end

section
open Finset MeasureTheory
namespace ShortLinnikSharp
noncomputable section
open ShortLinnikSmoothing ShortLinnikLocal ShortLinnikCover
def original (N cut : ℕ) := poly N (fun n => sharp cut n*pw n)
theorem as_primes (N cut : ℕ) (t : ℝ) :
    original N cut t = ∑ p ∈ (Ioc cut N).filter Nat.Prime, (Real.log p:ℂ)*E ((p:ℝ)*t) := by
  classical
  have he : (Ioc cut N).filter Nat.Prime = (range (N+1)).filter (fun n => cut<n ∧ n.Prime) := by
    ext n; simp only [mem_filter,mem_Ioc,mem_range,Nat.lt_succ_iff]; tauto
  rw [he,sum_filter]
  unfold original poly
  apply sum_congr rfl
  intro n _
  by_cases h : cut<n <;> by_cases hp : n.Prime <;> simp [sharp,pw,h,hp]

theorem as_dyadic (L : ℕ) (t : ℝ) :
    (∑ j ∈ Icc 1 L, E (((2:ℕ)^j:ℕ)*t)) = ShortLinnikCells.G L t := by
  rw [← Finset.Ico_succ_right_eq_Icc,Finset.sum_Ico_eq_sum_range]
  simp [ShortLinnikCells.G,E,ShortLinnikCells.e,add_comm]
theorem sharp_transfer (N D cut : ℕ) (hD : 0<D) (hDN : 2*D≤N) (hc : cut≤D)
    (A : Set ℝ) (hA : MeasurableSet A) :
    (∫ t in (0:ℝ)..1, A.indicator (fun t => ‖original N cut t‖^2) t) ≤
      2*((3*(D:ℝ)+1)*(Real.log N)^2)+2*(∫ t in (0:ℝ)..1, A.indicator (fun t => ‖S N D t‖^2) t) := by
  have ho : Continuous (original N cut) := by unfold original poly E; fun_prop
  have hi := ((ho.sub (contS N D)).norm.pow 2).intervalIntegrable (μ:=volume) 0 1
  have hj := ind_int hA ((contS N D).norm.pow 2) 0 1
  have hm := intervalIntegral.integral_mono_on (μ:=volume) zero_le_one
    (ind_int hA (ho.norm.pow 2) 0 1) ((hi.const_mul 2).add (hj.const_mul 2)) (by
      intro t _
      by_cases ht : t∈A
      · simp only [Set.indicator_of_mem ht,Pi.pow_apply,Pi.sub_apply]
        have h := norm_add_le (original N cut t-S N D t) (S N D t)
        rw [sub_add_cancel] at h
        nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2,sq_nonneg (‖original N cut t-S N D t‖-‖S N D t‖)]
      · simp only [Set.indicator_of_notMem ht,mul_zero,add_zero,Pi.pow_apply,Pi.sub_apply]
        positivity)
  rw [intervalIntegral.integral_add (hi.const_mul 2) (hj.const_mul 2),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hm
  have he := cutoff_error hD hDN hc
  change (∫ t in (0:ℝ)..1, ‖original N cut t-S N D t‖^2) ≤ _ at he
  exact hm.trans (add_le_add (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ)≤2)) le_rfl)
end
end ShortLinnikSharp
end

section
open Filter Finset
namespace ShortLinnikTotal
open ShortLinnikGrid ShortLinnikMesh
theorem count_cost (K : ℝ) (hK : 0<K) {ε : ℝ} (hε : 0<ε) : ∀ᶠ N : ℕ in atTop,
    ∀ L : ℕ, 100000≤L → Nat.log 2 N/20≤L →
    4*((marked (M L) L).card:ℝ)*(K*N*((Nat.log 2 N:ℝ)+1)*(10*Real.log N)^4/(Q L:ℝ)) ≤ ε/2*N := by
  obtain ⟨C,hC,hcnt⟩ := ShortLinnikCount.marked_ratio
  have H := ShortLinnikScales.error_rate 5 (show 0<ε/(240000*K*C) by positivity)
  have hz := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1
  filter_upwards [H,hz] with N hN h1
  change 1≤Real.log N at h1
  have hz0 : 0≤Real.log N := by linarith
  have hl : (Nat.log 2 N:ℝ)+1 ≤ 3*Real.log N := by
    have hh := Real.natLog_le_logb N 2
    rw [Real.logb] at hh
    have h := (le_div_iff₀ (show 0<Real.log 2 by linarith only [Real.log_two_gt_d9])).mp hh
    nlinarith only [h,h1,mul_le_mul_of_nonneg_left (show 1/2≤Real.log 2 by linarith only [Real.log_two_gt_d9]) (Nat.cast_nonneg (Nat.log 2 N))]
  intro L hL hlo
  let j := ((marked (M L) L).card:ℝ)
  let q := (Q L:ℝ)
  let z := Real.log N
  let e := Real.exp (-(L:ℝ)/2000)
  have he : z^5*e≤ε/(240000*K*C) := hN L hlo
  have hj : j/q≤C*e := hcnt L hL
  have hl' : 0 ≤ (Nat.log 2 N:ℝ)+1 := by positivity
  have hB : 0≤4*K*(N:ℝ)*(10*z)^4 := by positivity
  have eq : 4*j*(K*(N:ℝ)*((Nat.log 2 N:ℝ)+1)*(10*z)^4/q) =
      (j/q)*((Nat.log 2 N:ℝ)+1)*(4*K*N*(10*z)^4) := by ring
  change 4*j*(K*(N:ℝ)*((Nat.log 2 N:ℝ)+1)*(10*z)^4/q) ≤ _
  rw [eq]
  calc _ ≤ (C*e)*(3*z)*(4*K*N*(10*z)^4) := mul_le_mul_of_nonneg_right
            (mul_le_mul hj hl hl' (mul_nonneg hC.le (Real.exp_pos _).le)) hB
       _ = (120000*K*C*(N:ℝ))*(z^5*e) := by ring
       _ ≤ (120000*K*C*(N:ℝ))*(ε/(240000*K*C)) := mul_le_mul_of_nonneg_left he (by positivity)
       _ = _ := by field_simp; ring
end ShortLinnikTotal
end

section
open MeasureTheory Finset
namespace ShortLinnikFinite
noncomputable section
open ShortLinnikLocal ShortLinnikGrid ShortLinnikMesh ShortLinnikCover
set_option maxHeartbeats 2400000 in
theorem finite_cost (hGRH : Goldbach.GRH) : ∃ K : ℝ, 0<K ∧ ∀ N D L : ℕ, 4≤N → 16*M L≤D → 2*D≤N →
    ∀ P : ℝ, (Q L:ℝ)≤P →
    (∫ t in (0:ℝ)..1, (exceptional P (Real.sqrt N) L).indicator (fun t => ‖S N D t‖^2) t) ≤
      2*((marked (M L) L).card:ℝ)*(K*N*((Nat.log 2 N:ℝ)+1)*(10*Real.log N)^4/(Q L:ℝ)) +
      128*Real.sqrt N*(Q L:ℝ)*(Real.log (((Q L)+2:ℕ):ℝ))^2 := by
  classical
  obtain ⟨K,hK,hloc⟩ := cell_cost hGRH
  refine ⟨K,hK,?_⟩
  intro N D L hN hd hDN P hP
  let R := Real.sqrt N
  let J := marked (M L) L
  let I : Finset (Σ _ : ℕ, ℕ) := (Icc 1 (Q L)).sigma (fun q => range (q+1))
  let pair := fun k : (Σ _ : ℕ, ℕ) => (k.1,k.2)
  let T := fun (k : (Σ _ : ℕ, ℕ)) => model N D k.1 k.2
  obtain ⟨hs,_,hQ⟩ := size L
  obtain ⟨idx,hi,hcover⟩ := parameterized_cover (show 4≤Q L by omega) hs hP (R:=R) (L:=L)
  let i := fun j => (⟨(idx j).1,(idx j).2⟩ : Σ _ : ℕ, ℕ)
  let U := cell (M L)
  let V := fun k => tail R (pair k)
  have hc := ShortLinnikAssembly.cover_energy J I (exceptional P R L) (meas_exceptional P R L)
    (S N D) (contS N D) T i U V (by
      intro t ht hat
      obtain ⟨j,hj,hcell,hv⟩ := hcover t ht hat.1 hat.2
      obtain ⟨hq,hQj,ha,_,_⟩ := hi j hj
      exact ⟨j,hj,hcell,mem_sigma.mpr ⟨mem_Icc.mpr ⟨hq,hQj⟩,mem_range.mpr (Nat.lt_succ_of_le ha)⟩,hv⟩)
    (by intro j _; exact ind_int measurableSet_Icc (((contS N D).sub (contT N D (idx j).1 (idx j).2)).norm.pow 2) _ _)
    (by intro k _; exact ind_int (meas_tail R (pair k)) ((contT N D k.1 k.2).norm.pow 2) _ _)
  let B := K*(N:ℝ)*((Nat.log 2 N:ℝ)+1)*(10*Real.log N)^4/(Q L:ℝ)
  have hres (j : ℕ) (hj : j ∈ J) : (∫ t in (0:ℝ)..1, (U j).indicator (fun t => ‖S N D t-T (i j) t‖^2) t) ≤ B := by
    obtain ⟨hq,hqq,ha,hcop,ht⟩ := hi j hj
    exact lift_res N D L j (idx j).1 (idx j).2 ht (hloc N L D _ _ hN hd hDN hq hqq hcop)
  have hr := Finset.sum_le_sum (s:=J) hres
  simp only [sum_const,nsmul_eq_mul] at hr
  have hR : 2≤R := by calc (2:ℝ) = Real.sqrt 4 := by norm_num
                       _ ≤ R := Real.sqrt_le_sqrt (by exact_mod_cast hN)
  have ht (k : Σ _ : ℕ, ℕ) (hk : k∈I) :
      (∫ t in (0:ℝ)..1, (V k).indicator (fun t => ‖T k t‖^2) t) ≤ 2*(k.1:ℝ)*R/(k.1.totient:ℝ)^2 :=
    tail_cost N D R hR hDN (pair k) (mem_Icc.mp (mem_sigma.mp hk).1).1
  have hm := Finset.sum_le_sum (s:=I) ht
  have heq := Finset.sum_sigma (Icc 1 (Q L)) (fun q => range (q+1))
    (fun k : (Σ _ : ℕ, ℕ) => 2*(k.1:ℝ)*R/(k.1.totient:ℝ)^2)
  have hn := (hm.trans_eq heq).trans (ShortLinnikRationals.all_models (Q L) R (Real.sqrt_nonneg (N:ℝ)))
  change _ ≤ 2*(J.card:ℝ)*B+128*R*(Q L:ℝ)*(Real.log (((Q L)+2:ℕ):ℝ))^2
  refine hc.trans ((add_le_add (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ)≤2)) (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ)≤2))).trans_eq ?_)
  ring
end
end ShortLinnikFinite
end

section
open MeasureTheory Filter Finset

theorem Conjectures.Goldbach.BlueLinnikShortLargeValueEnergy : (by
  classical
  exact
    let GRH : Prop :=
      ∀ (d : ℕ) (_ : NeZero d), ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2
    let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
    GRH → ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∀ ε : ℝ, 0 < ε →
      ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
        let R := Real.sqrt N
        let P := R / (Nat.log 2 N : ℝ)^8
        let M := {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ (q:ℝ) ≤ P ∧ a ≤ q ∧ a.Coprime q ∧
          |t - (a:ℝ)/q| ≤ 1/((q:ℝ)*R)}
        let S := fun t : ℝ => ∑ p ∈ (Finset.Ioc ⌊(N:ℝ)^(1-κ)⌋₊ N).filter Nat.Prime,
          (Real.log p : ℂ) * E ((p:ℝ)*t)
        let log₂ := Real.log N / Real.log 2
        ∀ L : ℕ, 1 ≤ L → Nat.log 2 N / 20 ≤ L → L ≤ ⌊log₂-Real.sqrt log₂⌋₊ →
          let G := fun t : ℝ => ∑ j ∈ Finset.Icc 1 L, E (((2:ℕ)^j : ℕ)*t)
          intervalIntegral
            ({t : ℝ | t ∉ M ∧ (25/32:ℝ)*(L:ℝ) ≤ ‖G t‖}.indicator (fun t => ‖S t‖^2))
            (0:ℝ) 1 MeasureTheory.volume ≤ ε * (N:ℝ)) := by
  classical
  dsimp only
  intro _ κ hκ _ ε hε
  obtain ⟨K,hK,hfinite⟩ := ShortLinnikFinite.finite_cost LFunction_eq_zero_re
  have H := ShortLinnikChoice.bounds hκ (show 0<ε/1024 by positivity)
  have hc := ShortLinnikTotal.count_cost K hK hε
  obtain ⟨T,hT⟩ := eventually_atTop.mp (H.and hc)
  refine ⟨max 4 T, le_max_left ..,?_⟩
  intro N hN _
  obtain ⟨hb,hr⟩ := hT N ((le_max_right ..).trans hN)
  intro L hl hlo hhi
  obtain ⟨hN4,hlen,hm,hDN,hcut,hce,hQP,htail⟩ := hb L hl hlo hhi
  let D := ShortLinnikChoice.width N
  let P := Real.sqrt N / (Nat.log 2 N:ℝ)^8
  let A := ShortLinnikCover.exceptional P (Real.sqrt N) L
  let cut := ⌊(N:ℝ)^(1-κ)⌋₊
  let J := ((ShortLinnikGrid.marked (ShortLinnikMesh.M L) L).card:ℝ)
  let B := K*(N:ℝ)*((Nat.log 2 N:ℝ)+1)*(10*Real.log N)^4/(ShortLinnikMesh.Q L:ℝ)
  let Z := Real.sqrt N*(ShortLinnikMesh.Q L:ℝ)*(Real.log (((ShortLinnikMesh.Q L)+2:ℕ):ℝ))^2
  have hD : 0<D := by
    have h : 0 < ShortLinnikMesh.M L := by unfold ShortLinnikMesh.M; positivity
    dsimp [D]; omega
  have ht := ShortLinnikSharp.sharp_transfer N D cut hD hDN hcut A (ShortLinnikCover.meas_exceptional ..)
  have hf := hfinite N D L hN4 hm hDN P hQP
  have hcount := hr L hlen hlo
  change 4*J*B ≤ ε/2*N at hcount
  change Z ≤ ε/1024*N at htail
  have hf' : (∫ t in (0:ℝ)..1, A.indicator (fun t => ‖ShortLinnikLocal.S N D t‖^2) t) ≤ 2*J*B+128*Z := by
    refine hf.trans_eq ?_; dsimp only [Z]; ring
  have Hmain : (∫ t in (0:ℝ)..1, A.indicator (fun t => ‖ShortLinnikSharp.original N cut t‖^2) t) ≤ ε*N := by
    change (3*(D:ℝ)+1)*(Real.log N)^2 ≤ ε/1024*N at hce
    linarith only [ht,hf',hcount,htail,hce,mul_nonneg hε.le (Nat.cast_nonneg N)]
  change (∫ t in (0:ℝ)..1, ({t : ℝ | t ∉ ShortLinnikGrid.major P (Real.sqrt N) ∧
    (25/32:ℝ)*L ≤ ‖∑ j ∈ Icc 1 L, ShortLinnikSmoothing.E (((2:ℕ)^j:ℕ)*t)‖}).indicator
    (fun t => ‖∑ p ∈ (Ioc cut N).filter Nat.Prime, (Real.log p:ℂ)*ShortLinnikSmoothing.E ((p:ℝ)*t)‖^2) t) ≤ ε*N
  simp_rw [ShortLinnikSharp.as_dyadic,←ShortLinnikSharp.as_primes]
  exact Hmain
end
