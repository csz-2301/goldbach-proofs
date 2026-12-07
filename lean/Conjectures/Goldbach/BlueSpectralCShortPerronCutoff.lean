import Mathlib
import Conjectures.Goldbach.LiLiuHypothesisSRefutation
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.LiLiuOddCharacterProjection

open ConditionalGoldbach GoldbachSpectral435 MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace BPC

/-! ### The objects of the statement -/

def yv (u : ℝ) : ℝ := 8 * (u - 1 / 2)

def bfun : ℝ → ℝ := by
  classical
  exact fun u => if |yv u| < 1 then Real.exp (-1 / (1 - yv u ^ 2)) else 0

def bMass : ℝ := ∫ u : ℝ, bfun u ^ 2

def bmean : ℝ := (∫ u : ℝ, yv u ^ 2 * bfun u ^ 2) / bMass

def gfun (u : ℝ) : ℝ := (yv u ^ 2 - bmean) * bfun u

def gMass : ℝ := ∫ u : ℝ, gfun u ^ 2

def f0 (u : ℝ) : ℝ := bfun u / Real.sqrt bMass

def f1 (u : ℝ) : ℝ := gfun u / Real.sqrt gMass

def Dop (f : ℝ → ℝ) (u : ℝ) : ℝ := f u / 2 - u * deriv f u

def Uc : ℝ := Real.exp 2 / (2 * Real.pi) *
  ((∫ u in Set.Ioi (0 : ℝ), Dop f0 u ^ 2) + ∫ u in Set.Ioi (0 : ℝ), Dop f1 u ^ 2)

def XX (N m : ℕ) : ℝ := ((N : ℝ) ^ m) ^ 2

def taper : ℝ → ℕ → ℝ := by
  classical
  exact fun X n =>
    if (n : ℝ) ≤ Real.sqrt X then 1
    else if (n : ℝ) ≤ X then Real.log (X / n) / Real.log (Real.sqrt X)
    else 0

def gramColumn (N : ℕ) [NeZero N] (m : ℕ) (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊XX N m⌋₊,
    (↑(ArithmeticFunction.vonMangoldt n) : ℂ) * χ n * (n : ℂ) ^ (-(1 / 2 + s)) *
      (↑(taper (XX N m) n) : ℂ)

def twin : ℕ → ℝ := by
  classical
  exact fun p => if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

def sigma : ℕ → ℝ := by
  classical
  exact fun N => 2 * (∏' p : ℕ, twin p) *
    ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))

def diagonal : ℕ → ℂ → ℕ → ℂ := by
  classical
  exact fun N w n =>
    if 0 < n ∧ Nat.Coprime n N then
      (↑(ArithmeticFunction.vonMangoldt n) : ℂ) ^ 2 / (n : ℂ) ^ (1 + w) else 0

def euler : ℕ → ℂ → ℕ → ℂ := by
  classical
  exact fun N w p =>
    if p.Prime ∧ 2 < p ∧ ¬ p ∣ N then 1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2) else 1

def gammaRatio : ℂ → ℂ := fun s =>
  Complex.Gamma ((3 / 2 - s) / 2) / Complex.Gamma ((3 / 2 + s) / 2)

def logDerivL (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  deriv χ.LFunction (1 / 2 + s) / χ.LFunction (1 / 2 + s)

def fullKernel (N : ℕ) [NeZero N] (s z : ℂ) : ℂ := by
  classical
  exact
    let w := s + star z
    let P := (2 / (N.totient : ℂ)) *
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ (-1) = -1),
        logDerivL N χ s * star (logDerivL N χ z)
    let M := (↑(sigma N) : ℂ) * ((Real.pi : ℂ) / N) ^ w *
      (∏' p : ℕ, euler N w p) * riemannZeta (1 - w) * gammaRatio s * gammaRatio (star z)
    (P - (∑' n : ℕ, diagonal N w n) - M) / ((1 + s) * (1 + star z))

def cutKernel (N : ℕ) [NeZero N] (m : ℕ) (s z : ℂ) : ℂ := by
  classical
  exact
    let w := s + star z
    let P := (2 / (N.totient : ℂ)) *
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ (-1) = -1),
        gramColumn N m χ s * star (gramColumn N m χ z)
    let diag := ∑ n ∈ Finset.Icc 1 ⌊XX N m⌋₊,
      (↑(taper (XX N m) n) : ℂ) ^ 2 * diagonal N w n
    let M := (↑(sigma N) : ℂ) * ((Real.pi : ℂ) / N) ^ w *
      (∏' p : ℕ, euler N w p) * riemannZeta (1 - w) * gammaRatio s * gammaRatio (star z)
    (P - diag - M) / ((1 + s) * (1 + star z))

def rieszP (N : ℕ) (f : ℝ → ℝ) (v : HardySpace (alpha N) beta) : Prop :=
  Filter.EventuallyEq (MeasureTheory.ae (hardyMeasure (alpha N) beta)) (fun τ : ℝ => v τ)
    (fun τ : ℝ =>
      let u := Real.exp (-τ) / N
      (↑(Real.sqrt u * Dop f u / (Real.sqrt (2 * Real.pi) * hardyWeight (alpha N) beta τ)) : ℂ))

/-! ### Generic lemmas on the Hardy space -/

theorem line_re_im (s : ℂ) : line s.re s.im = s := by
  unfold line
  exact Complex.re_add_im s

theorem line_re (x t : ℝ) : (line x t).re = x := by simp [line]

theorem line_im (x t : ℝ) : (line x t).im = t := by simp [line]

theorem one_add_ne_zero {s : ℂ} (hs : 0 ≤ s.re) : (1 : ℂ) + s ≠ 0 := by
  intro h
  have h2 := congrArg Complex.re h
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at h2
  linarith

theorem inner_eval {a b : ℝ} {s : ℂ} (hs : s ∈ strip a b) (ψ : HardySpace a b) :
    inner ℂ (evaluationVector s) ψ = fourierLaplace ψ s :=
  (evaluationVector_spec hs ψ).symm

theorem quarter_bound {a b : ℝ} (ha0 : 0 < a) (g : ℂ → ℂ) (B : ℝ)
    (hbound : ∀ s : ℂ, s.re ∈ Icc a b → ‖g s‖ ≤ B * (1 + |s.im|) ^ (1 / 4 : ℝ)) :
    ∀ x ∈ Icc a b, ∀ t : ℝ,
      ‖g (line x t) / (1 + line x t)‖ ^ 2 ≤ 4 * B ^ 2 * (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
  intro x hx t
  have h1 := hbound (line x t) (by rw [line_re]; exact hx)
  rw [line_im] at h1
  have h2 := one_add_line_norm_lower (lt_of_lt_of_le ha0 hx.1).le t
  have hpos : 0 < 1 + |t| := by positivity
  have h3 : 0 < ‖1 + line x t‖ := lt_of_lt_of_le (by positivity) h2
  change ‖g (line x t) / (1 + line x t)‖ ^ 2 ≤ _
  rw [norm_div, div_pow, div_le_iff₀ (by positivity)]
  have h4 : ‖g (line x t)‖ ^ 2 ≤ B ^ 2 * (1 + |t|) ^ (1 / 2 : ℝ) := by
    have h5 : ‖g (line x t)‖ ^ 2 ≤ (B * (1 + |t|) ^ (1 / 4 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h6 : ((1 + |t|) ^ (1 / 4 : ℝ)) ^ 2 = (1 + |t|) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
      norm_num
    rw [mul_pow, h6] at h5
    exact h5
  have h5 : ((1 + |t|) / 2) ^ 2 ≤ ‖1 + line x t‖ ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  have h6 : (1 + |t|) ^ (-(3 / 2 : ℝ)) * (1 + |t|) ^ 2 = (1 + |t|) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast (1 + |t|) 2, ← Real.rpow_add hpos]
    norm_num
  calc ‖g (line x t)‖ ^ 2 ≤ B ^ 2 * (1 + |t|) ^ (1 / 2 : ℝ) := h4
    _ = 4 * B ^ 2 * (1 + |t|) ^ (-(3 / 2 : ℝ)) * ((1 + |t|) / 2) ^ 2 := by
      rw [← h6]
      ring
    _ ≤ 4 * B ^ 2 * (1 + |t|) ^ (-(3 / 2 : ℝ)) * ‖1 + line x t‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left h5
      positivity

theorem colvec_exists {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g {s : ℂ | 0 < s.re}) (B : ℝ)
    (hbound : ∀ s : ℂ, s.re ∈ Icc a b → ‖g s‖ ≤ B * (1 + |s.im|) ^ (1 / 4 : ℝ)) :
    ∃ ψ : HardySpace a b, (∀ s ∈ strip a b, fourierLaplace ψ s = g s / (1 + s)) ∧
      ‖ψ‖ ^ 2 = (∫ t : ℝ, ‖g (line a t) / (1 + line a t)‖ ^ 2) +
        ∫ t : ℝ, ‖g (line b t) / (1 + line b t)‖ ^ 2 := by
  have hdiff : DifferentiableOn ℂ (fun s => g s / (1 + s)) {s : ℂ | 0 < s.re} := by
    apply hg.div
    · exact (differentiableOn_const _).add differentiableOn_id
    · exact fun s hs => one_add_ne_zero (le_of_lt hs)
  have hhol : DifferentiableOn ℂ (fun s => g s / (1 + s)) (strip a b) :=
    hdiff.mono (fun s hs => lt_trans ha0 hs.1)
  have hc : ContinuousOn (fun s => g s / (1 + s)) {s : ℂ | s.re ∈ Icc a b} :=
    hdiff.continuousOn.mono (fun s hs => lt_of_lt_of_le ha0 hs.1)
  have hM : Integrable (fun t : ℝ => 4 * B ^ 2 * (1 + |t|) ^ (-(3 / 2 : ℝ))) :=
    hardy_decay_integrable.const_mul _
  have hbd : ∀ x ∈ Icc a b, ∀ t : ℝ,
      ‖(fun s => g s / (1 + s)) (line x t)‖ ^ 2 ≤ 4 * B ^ 2 * (1 + |t|) ^ (-(3 / 2 : ℝ)) :=
    quarter_bound ha0 g B hbound
  obtain ⟨ψ, hψ, h1, h2⟩ := hardy_column_of_closedStrip_majorant hab hhol hc hM hbd
  refine ⟨ψ, hψ, ?_⟩
  rw [boundaryTraces_norm_sq hab ψ, l2_norm_sq_integral, l2_norm_sq_integral]
  congr 1
  · apply integral_congr_ae
    filter_upwards [h1] with t ht
    rw [ht]
  · apply integral_congr_ae
    filter_upwards [h2] with t ht
    rw [ht]

def colvec (a b : ℝ) (g : ℂ → ℂ) : HardySpace a b := by
  classical
  exact if h : ∃ ψ : HardySpace a b, (∀ s ∈ strip a b, fourierLaplace ψ s = g s / (1 + s)) ∧
      ‖ψ‖ ^ 2 = (∫ t : ℝ, ‖g (line a t) / (1 + line a t)‖ ^ 2) +
        ∫ t : ℝ, ‖g (line b t) / (1 + line b t)‖ ^ 2
    then Classical.choose h else 0

theorem colvec_spec {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g {s : ℂ | 0 < s.re}) (B : ℝ)
    (hbound : ∀ s : ℂ, s.re ∈ Icc a b → ‖g s‖ ≤ B * (1 + |s.im|) ^ (1 / 4 : ℝ)) :
    (∀ s ∈ strip a b, fourierLaplace (colvec a b g) s = g s / (1 + s)) ∧
      ‖colvec a b g‖ ^ 2 = (∫ t : ℝ, ‖g (line a t) / (1 + line a t)‖ ^ 2) +
        ∫ t : ℝ, ‖g (line b t) / (1 + line b t)‖ ^ 2 := by
  have h := colvec_exists ha0 hab g hg B hbound
  unfold colvec
  rw [dite_eq_left h]
  exact Classical.choose_spec h

def Jdecay : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-(3 / 2 : ℝ))

theorem Jdecay_nonneg : 0 ≤ Jdecay := integral_nonneg (fun t => by positivity)

theorem colvec_norm_le {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g {s : ℂ | 0 < s.re}) (B : ℝ)
    (hbound : ∀ s : ℂ, s.re ∈ Icc a b → ‖g s‖ ≤ B * (1 + |s.im|) ^ (1 / 4 : ℝ)) :
    ‖colvec a b g‖ ^ 2 ≤ 8 * B ^ 2 * Jdecay := by
  rw [(colvec_spec ha0 hab g hg B hbound).2]
  have hq := quarter_bound ha0 g B hbound
  have hi : Integrable (fun t : ℝ => 4 * B ^ 2 * (1 + |t|) ^ (-(3 / 2 : ℝ))) :=
    hardy_decay_integrable.const_mul _
  have h1 : (∫ t : ℝ, ‖g (line a t) / (1 + line a t)‖ ^ 2) ≤ 4 * B ^ 2 * Jdecay := by
    rw [Jdecay, ← integral_const_mul]
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall (fun t => by positivity)) hi
      (Filter.Eventually.of_forall (hq a ⟨le_rfl, hab.le⟩))
  have h2 : (∫ t : ℝ, ‖g (line b t) / (1 + line b t)‖ ^ 2) ≤ 4 * B ^ 2 * Jdecay := by
    rw [Jdecay, ← integral_const_mul]
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall (fun t => by positivity)) hi
      (Filter.Eventually.of_forall (hq b ⟨hab.le, le_rfl⟩))
  linarith

theorem logDeriv_quarter (N : ℕ) [NeZero N] (hN4 : 4 ≤ N) (grh : GRH N) {a b : ℝ}
    (ha0 : 0 < a) (hab : a ≤ b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ χ : Character N, χ ≠ 1 → ∀ s : ℂ, s.re ∈ Icc a b →
      ‖logDerivative χ s‖ ≤ B * (1 + |s.im|) ^ (1 / 4 : ℝ) := by
  obtain ⟨C, hC, h⟩ := logDerivative_uniform_bound a b ha0 hab
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  refine ⟨C * (64 * (2 * (N : ℝ)) ^ (1 / 4 : ℝ)), by positivity, ?_⟩
  intro χ hχ s hs
  have h1 := h N inferInstance hN4 grh χ hχ s.re hs s.im
  rw [line_re_im] at h1
  calc ‖logDerivative χ s‖ ≤ C * Real.log (N * (|s.im| + 2)) ^ 2 := h1
    _ ≤ C * ((64 * (2 * (N : ℝ)) ^ (1 / 4 : ℝ)) * (1 + |s.im|) ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (logarithm_square_le_quarter_power hN1 s.im) hC.le
    _ = _ := by ring

theorem logDeriv_diffOn (N : ℕ) [NeZero N] (grh : GRH N) (χ : Character N) (hχ : χ ≠ 1) :
    DifferentiableOn ℂ (logDerivative χ) {s : ℂ | 0 < s.re} := fun s hs =>
  (logDerivative_analyticAt_of_GRH grh χ hχ hs).differentiableAt.differentiableWithinAt

/-! ### The frozen kernel and uniqueness of the realizing operator -/

theorem fullKernel_eq (N : ℕ) [NeZero N] (s z : ℂ) : fullKernel N s z = weightedKernel N s z := by
  have hzeta : (1 : ℂ) - s - starRingEnd ℂ z = 1 - (s + starRingEnd ℂ z) := sub_sub ..
  rw [weightedKernel, ConditionalGoldbach.residual, characterKernel, continuedModel,
    GoldbachSpectral435.original_series, starRingEnd_self_apply, hzeta]
  rfl

theorem T_unique (N : ℕ) [NeZero N] (even : Even N) (big : Real.exp 10 < (N : ℝ)) (grh : GRH N)
    (ha : alpha N < beta) (T : HardySpace (alpha N) beta →L[ℂ] HardySpace (alpha N) beta)
    (hT : ∀ s z : ℂ, s ∈ strip (alpha N) beta → z ∈ strip (alpha N) beta →
      ∃ k : HardySpace (alpha N) beta, (∀ v, fourierLaplace v z = inner ℂ k v) ∧
        fourierLaplace (T k) s = fullKernel N s z) (hTsa : IsSelfAdjoint T) :
    T = residualOperator ha N := by
  have hR : IsSelfAdjoint (residualOperator ha N) := (proposition_5_3 N even big grh ha).2.2.2.1
  have key : ∀ z ∈ strip (alpha N) beta,
      T (evaluationVector z) = residualOperator ha N (evaluationVector z) := by
    intro z hz
    apply fourierLaplace_injective_strip ha
    intro s hs
    obtain ⟨k, hk, hTk⟩ := hT s z hs hz
    have hkz : k = evaluationVector z := by
      apply ext_inner_right ℂ
      intro v
      exact (hk v).symm.trans (inner_eval hz v).symm
    rw [hkz] at hTk
    rw [hTk, fullKernel_eq, proposition_5_4_kernel_pairing N even big grh ha s z hs hz]
    exact (evaluationVector_spec hs _).symm
  have symm : ∀ (S : HardySpace (alpha N) beta →L[ℂ] HardySpace (alpha N) beta),
      IsSelfAdjoint S → ∀ x y, inner ℂ x (S y) = inner ℂ (S x) y := by
    intro S hS x y
    have h := ContinuousLinearMap.adjoint_inner_left S y x
    rw [hS.adjoint_eq] at h
    exact h.symm
  apply ContinuousLinearMap.ext
  intro h
  apply fourierLaplace_injective_strip ha
  intro s hs
  rw [← inner_eval hs, ← inner_eval hs, symm T hTsa, symm _ hR, key s hs]

/-! ### The taper -/

theorem XX_sqrt (N m : ℕ) : Real.sqrt (XX N m) = (N : ℝ) ^ m := by
  unfold XX
  exact Real.sqrt_sq (by positivity)

theorem XX_floor (N m : ℕ) : ⌊XX N m⌋₊ = (N ^ m) ^ 2 := by
  have h : XX N m = (((N ^ m) ^ 2 : ℕ) : ℝ) := by
    unfold XX
    push_cast
    ring
  rw [h, Nat.floor_natCast]

theorem XX_gt_one {N m : ℕ} (hN : 2 ≤ N) (hm : 1 ≤ m) : 1 < XX N m := by
  have h2 : (2 : ℝ) ≤ (N : ℝ) ^ m := by
    have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
    calc (2 : ℝ) ≤ N := hN'
      _ = (N : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (N : ℝ) ^ m := pow_le_pow_right₀ (by linarith) hm
  unfold XX
  nlinarith

theorem taper_of_le {X : ℝ} {n : ℕ} (h : (n : ℝ) ≤ Real.sqrt X) : taper X n = 1 := by
  unfold taper
  rw [if_pos h]

theorem taper_of_gt {X : ℝ} (hX : 1 < X) {n : ℕ} (h : X < (n : ℝ)) : taper X n = 0 := by
  have hs : Real.sqrt X ≤ X := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  unfold taper
  rw [if_neg (not_le.mpr (lt_of_le_of_lt hs h)), if_neg (not_le.mpr h)]

theorem taper_mem {X : ℝ} (hX : 1 < X) (n : ℕ) : 0 ≤ taper X n ∧ taper X n ≤ 1 := by
  have hs1 : 1 < Real.sqrt X := (Real.lt_sqrt (by norm_num)).mpr (by simpa using hX)
  unfold taper
  by_cases h1 : (n : ℝ) ≤ Real.sqrt X
  · rw [if_pos h1]
    exact ⟨zero_le_one, le_rfl⟩
  · rw [if_neg h1]
    by_cases h2 : (n : ℝ) ≤ X
    · rw [if_pos h2]
      have hn : Real.sqrt X < n := not_le.mp h1
      have hnpos : (0 : ℝ) < n := lt_trans (by positivity) hn
      have hlogpos : 0 < Real.log (Real.sqrt X) := Real.log_pos hs1
      have hXn : 1 ≤ X / n := by
        rw [le_div_iff₀ hnpos]
        linarith
      have hXn2 : X / n ≤ Real.sqrt X := by
        rw [div_le_iff₀ hnpos]
        calc X = Real.sqrt X * Real.sqrt X := (Real.mul_self_sqrt (by linarith)).symm
          _ ≤ Real.sqrt X * n := mul_le_mul_of_nonneg_left hn.le (Real.sqrt_nonneg _)
      constructor
      · exact div_nonneg (Real.log_nonneg hXn) hlogpos.le
      · rw [div_le_one hlogpos]
        exact Real.log_le_log (by linarith) hXn2
    · rw [if_neg h2]
      exact ⟨le_rfl, zero_le_one⟩

/-! ### Column vectors -/

def cpowg (n : ℕ) (s : ℂ) : ℂ := (n : ℂ) ^ (-(1 / 2 + s))

theorem cpowg_diff (n : ℕ) (hn : 0 < n) : Differentiable ℂ (cpowg n) := by
  unfold cpowg
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  exact Differentiable.const_cpow (by fun_prop) (Or.inl hn0)

theorem cpowg_norm (n : ℕ) (hn : 0 < n) (s : ℂ) : ‖cpowg n s‖ = (n : ℝ) ^ (-(1 / 2 + s.re)) := by
  unfold cpowg
  rw [Complex.norm_natCast_cpow_of_pos hn]
  congr 1
  simp

theorem cpowg_bound (n : ℕ) (hn : 0 < n) {a : ℝ} (s : ℂ) (hs : a ≤ s.re) :
    ‖cpowg n s‖ ≤ (n : ℝ) ^ (-(1 / 2 + a)) * (1 + |s.im|) ^ (1 / 4 : ℝ) := by
  rw [cpowg_norm n hn]
  have h1 : (n : ℝ) ^ (-(1 / 2 + s.re)) ≤ (n : ℝ) ^ (-(1 / 2 + a)) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
  have h2 : (1 : ℝ) ≤ (1 + |s.im|) ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow (by linarith [abs_nonneg s.im]) (by norm_num)
  have h3 : (0 : ℝ) ≤ (n : ℝ) ^ (-(1 / 2 + a)) := by positivity
  nlinarith

def cvec (N n : ℕ) : HardySpace (alpha N) beta := colvec (alpha N) beta (cpowg n)

theorem cvec_spec (N : ℕ) (big : Real.exp 10 < (N : ℝ)) (n : ℕ) (hn : 0 < n) :
    (∀ s ∈ strip (alpha N) beta, fourierLaplace (cvec N n) s = cpowg n s / (1 + s)) ∧
      ‖cvec N n‖ ^ 2 ≤ 8 * ((n : ℝ) ^ (-(1 / 2 + alpha N))) ^ 2 * Jdecay := by
  have ha0 := large_alpha_pos big
  have ha := (large_parameters big).2.2
  have hb : ∀ s : ℂ, s.re ∈ Icc (alpha N) beta →
      ‖cpowg n s‖ ≤ (n : ℝ) ^ (-(1 / 2 + alpha N)) * (1 + |s.im|) ^ (1 / 4 : ℝ) :=
    fun s hs => cpowg_bound n hn s hs.1
  exact ⟨(colvec_spec ha0 ha _ (cpowg_diff n hn).differentiableOn _ hb).1,
    colvec_norm_le ha0 ha _ (cpowg_diff n hn).differentiableOn _ hb⟩

def avec (N : ℕ) [NeZero N] (χ : Character N) : HardySpace (alpha N) beta :=
  colvec (alpha N) beta (logDerivative χ)

theorem avec_spec (N : ℕ) [NeZero N] (big : Real.exp 10 < (N : ℝ)) (grh : GRH N)
    (χ : Character N) (hχ : χ ≠ 1) :
    ∀ s ∈ strip (alpha N) beta, fourierLaplace (avec N χ) s = logDerivative χ s / (1 + s) := by
  have ha0 := large_alpha_pos big
  have ha := (large_parameters big).2.2
  obtain ⟨B, _, hB⟩ := logDeriv_quarter N (large_parameters big).1 grh ha0 ha.le
  exact (colvec_spec ha0 ha _ (logDeriv_diffOn N grh χ hχ) B (hB χ hχ)).1

def bvec (N : ℕ) [NeZero N] (m : ℕ) (χ : Character N) : HardySpace (alpha N) beta :=
  ∑ n ∈ Finset.Icc 1 ⌊XX N m⌋₊,
    ((↑(ArithmeticFunction.vonMangoldt n) : ℂ) * χ n * (↑(taper (XX N m) n) : ℂ)) • cvec N n

theorem bvec_spec (N : ℕ) [NeZero N] (big : Real.exp 10 < (N : ℝ)) (m : ℕ) (χ : Character N) :
    ∀ s ∈ strip (alpha N) beta,
      fourierLaplace (bvec N m χ) s = gramColumn N m χ s / (1 + s) := by
  intro s hs
  rw [← inner_eval hs]
  unfold bvec gramColumn
  rw [inner_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro n hn
  have hn0 : 0 < n := (Finset.mem_Icc.mp hn).1
  rw [inner_smul_right, inner_eval hs, (cvec_spec N big n hn0).1 s hs]
  unfold cpowg
  ring

/-! ### The difference operator: rank-one pieces -/

def Dp (N : ℕ) [NeZero N] (m : ℕ) : HardySpace (alpha N) beta →L[ℂ] HardySpace (alpha N) beta :=
  ∑ χ ∈ oddCharacters N, (((2 / (N.totient : ℝ) : ℝ)) : ℂ) •
    (InnerProductSpace.rankOne ℂ (avec N χ) (avec N χ) -
      InnerProductSpace.rankOne ℂ (bvec N m χ) (bvec N m χ))

def tw (N m n : ℕ) : ℝ := by
  classical
  exact (1 - taper (XX N m) n ^ 2) *
    (if 0 < n ∧ Nat.Coprime n N then ArithmeticFunction.vonMangoldt n ^ 2 else 0)

def Dd (N m : ℕ) : HardySpace (alpha N) beta →L[ℂ] HardySpace (alpha N) beta :=
  ∑' n : ℕ, ((tw N m n : ℝ) : ℂ) • InnerProductSpace.rankOne ℂ (cvec N n) (cvec N n)

def Aop (N : ℕ) [NeZero N] (m : ℕ) (ha : alpha N < beta) :
    HardySpace (alpha N) beta →L[ℂ] HardySpace (alpha N) beta :=
  residualOperator ha N - Dp N m + Dd N m

theorem sa_ofReal (r : ℝ) : IsSelfAdjoint ((r : ℝ) : ℂ) := by
  rw [isSelfAdjoint_iff]
  exact Complex.conj_ofReal r

theorem sa_rank {a b : ℝ} (x : HardySpace a b) :
    IsSelfAdjoint (InnerProductSpace.rankOne ℂ x x) :=
  (InnerProductSpace.isPositive_rankOne_self x).isSelfAdjoint

theorem Dp_sa (N : ℕ) [NeZero N] (m : ℕ) : IsSelfAdjoint (Dp N m) := by
  unfold Dp
  refine isSelfAdjoint_sum
    (R := HardySpace (alpha N) beta →L[ℂ] HardySpace (alpha N) beta) _ ?_
  intro χ _
  exact (sa_ofReal _).smul ((sa_rank _).sub (sa_rank _))

theorem Dd_sa (N m : ℕ) : IsSelfAdjoint (Dd N m) := by
  unfold Dd
  rw [isSelfAdjoint_iff]
  have h := tsum_star (α := HardySpace (alpha N) beta →L[ℂ] HardySpace (alpha N) beta)
    (L := SummationFilter.unconditional ℕ) (f := fun n : ℕ => ((tw N m n : ℝ) : ℂ) •
      InnerProductSpace.rankOne ℂ (cvec N n) (cvec N n))
  rw [h]
  congr 1
  funext n
  exact ((sa_ofReal _).smul (sa_rank _)).star_eq

theorem tw_nonneg {N m : ℕ} (hN : 2 ≤ N) (hm : 1 ≤ m) (n : ℕ) : 0 ≤ tw N m n := by
  obtain ⟨h0, h1⟩ := taper_mem (XX_gt_one hN hm) n
  unfold tw
  apply mul_nonneg
  · nlinarith
  · split_ifs
    · positivity
    · exact le_rfl

theorem tw_le {N m : ℕ} (hN : 2 ≤ N) (hm : 1 ≤ m) (n : ℕ) :
    tw N m n ≤ ArithmeticFunction.vonMangoldt n ^ 2 := by
  obtain ⟨h0, h1⟩ := taper_mem (XX_gt_one hN hm) n
  have hL : 0 ≤ ArithmeticFunction.vonMangoldt n ^ 2 := by positivity
  unfold tw
  split_ifs
  · nlinarith
  · simp only [mul_zero]
    exact hL

theorem tw_eq_zero_of_not {N m n : ℕ} (h : ¬ (0 < n ∧ Nat.Coprime n N)) : tw N m n = 0 := by
  unfold tw
  rw [ite_eq_right h, mul_zero]

theorem tw_eq_zero_of_le {N m n : ℕ} (h : (n : ℝ) ≤ (N : ℝ) ^ m) : tw N m n = 0 := by
  unfold tw
  rw [taper_of_le (by rw [XX_sqrt]; exact h)]
  norm_num

theorem diag_norm (N : ℕ) (w : ℂ) (n : ℕ) :
    ‖diagonal N w n‖ = if 0 < n ∧ Nat.Coprime n N then
      ‖(mangoldt n : ℂ) ^ 2 / (n : ℂ) ^ (1 + w)‖ else 0 := by
  unfold diagonal
  split_ifs
  · rfl
  · exact norm_zero

theorem diag_summable (N : ℕ) {w : ℂ} (hw : 0 < w.re) : Summable (diagonal N w) := by
  apply Summable.of_norm
  simp only [diag_norm]
  exact diagonalSeries_summable N hw

theorem Dd_summable (N : ℕ) (big : Real.exp 10 < (N : ℝ)) (m : ℕ) (hm : 1 ≤ m) :
    Summable (fun n : ℕ => ((tw N m n : ℝ) : ℂ) •
      InnerProductSpace.rankOne ℂ (cvec N n) (cvec N n)) := by
  have hN4 := (large_parameters big).1
  have ha0 := large_alpha_pos big
  apply Summable.of_norm
  have hw : 0 < (((2 * alpha N : ℝ)) : ℂ).re := by
    rw [Complex.ofReal_re]
    linarith
  have hs := (diagonalSeries_summable N hw).mul_left (8 * Jdecay)
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hs
  rw [norm_smul, InnerProductSpace.norm_rankOne, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (tw_nonneg (by omega) hm n)]
  by_cases hc : 0 < n ∧ Nat.Coprime n N
  · rw [ite_eq_left hc]
    have hn := hc.1
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 := (cvec_spec N big n hn).2
    have h2 := tw_le (N := N) (by omega) hm n
    have h3 := tw_nonneg (N := N) (by omega) hm n
    have hnorm : ‖(mangoldt n : ℂ) ^ 2 / (n : ℂ) ^ (1 + ((2 * alpha N : ℝ) : ℂ))‖ =
        ArithmeticFunction.vonMangoldt n ^ 2 * ((n : ℝ) ^ (-(1 / 2 + alpha N))) ^ 2 := by
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Complex.norm_natCast_cpow_of_pos hn, ← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 2 + alpha N))) 2,
        ← Real.rpow_mul hnR.le, div_eq_mul_inv, ← Real.rpow_neg hnR.le]
      congr 2
      simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re]
      push_cast
      ring
    rw [hnorm]
    have h4 : 0 ≤ ((n : ℝ) ^ (-(1 / 2 + alpha N))) ^ 2 := by positivity
    have h5 : 0 ≤ ‖cvec N n‖ := norm_nonneg _
    have h6 := Jdecay_nonneg
    calc tw N m n * (‖cvec N n‖ * ‖cvec N n‖) = tw N m n * ‖cvec N n‖ ^ 2 := by ring
      _ ≤ tw N m n * (8 * ((n : ℝ) ^ (-(1 / 2 + alpha N))) ^ 2 * Jdecay) :=
        mul_le_mul_of_nonneg_left h1 h3
      _ ≤ ArithmeticFunction.vonMangoldt n ^ 2 *
          (8 * ((n : ℝ) ^ (-(1 / 2 + alpha N))) ^ 2 * Jdecay) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by ring
  · rw [ite_eq_right hc, tw_eq_zero_of_not hc]
    simp

theorem Dd_hasSum (N : ℕ) (big : Real.exp 10 < (N : ℝ)) (m : ℕ) (hm : 1 ≤ m)
    (x : HardySpace (alpha N) beta) :
    HasSum (fun n : ℕ => ((tw N m n : ℝ) : ℂ) • (inner ℂ (cvec N n) x • cvec N n))
      (Dd N m x) := by
  have h := (Dd_summable N big m hm).hasSum
  have h2 := (ContinuousLinearMap.apply ℂ (HardySpace (alpha N) beta) x).hasSum h
  simp only [ContinuousLinearMap.apply_apply, smul_apply,
    InnerProductSpace.rankOne_apply] at h2
  exact h2

/-! ### Kernels of the rank-one pieces -/

def Mterm (N : ℕ) (s z : ℂ) : ℂ :=
  (↑(sigma N) : ℂ) * ((Real.pi : ℂ) / N) ^ (s + star z) *
    (∏' p : ℕ, euler N (s + star z) p) * riemannZeta (1 - (s + star z)) *
    gammaRatio s * gammaRatio (star z)

theorem fullKernel_form (N : ℕ) [NeZero N] (s z : ℂ) :
    fullKernel N s z = ((2 / (N.totient : ℂ)) *
        ∑ χ ∈ oddCharacters N, logDerivative χ s * star (logDerivative χ z) -
      (∑' n : ℕ, diagonal N (s + star z) n) - Mterm N s z) / ((1 + s) * (1 + star z)) := rfl

theorem cutKernel_form (N : ℕ) [NeZero N] (m : ℕ) (s z : ℂ) :
    cutKernel N m s z = ((2 / (N.totient : ℂ)) *
        ∑ χ ∈ oddCharacters N, gramColumn N m χ s * star (gramColumn N m χ z) -
      (∑ n ∈ Finset.Icc 1 ⌊XX N m⌋₊, (↑(taper (XX N m) n) : ℂ) ^ 2 * diagonal N (s + star z) n) -
      Mterm N s z) / ((1 + s) * (1 + star z)) := rfl

theorem inner_col_eval {a b : ℝ} {z : ℂ} (hz : z ∈ strip a b) (ψ : HardySpace a b) :
    inner ℂ ψ (evaluationVector z) = star (fourierLaplace ψ z) := by
  rw [← inner_eval hz, ← inner_conj_symm ψ (evaluationVector z)]
  rfl

theorem Dp_eval (N : ℕ) [NeZero N] (big : Real.exp 10 < (N : ℝ)) (grh : GRH N) (m : ℕ)
    (s z : ℂ) (hs : s ∈ strip (alpha N) beta) (hz : z ∈ strip (alpha N) beta) :
    fourierLaplace (Dp N m (evaluationVector z)) s =
      ((2 / (N.totient : ℂ)) *
          ∑ χ ∈ oddCharacters N, logDerivative χ s * star (logDerivative χ z) -
        (2 / (N.totient : ℂ)) *
          ∑ χ ∈ oddCharacters N, gramColumn N m χ s * star (gramColumn N m χ z)) /
        ((1 + s) * (1 + star z)) := by
  rw [← inner_eval hs]
  unfold Dp
  rw [ContinuousLinearMap.sum_apply, inner_sum]
  have hterm : ∀ χ ∈ oddCharacters N,
      inner ℂ (evaluationVector s) (((((2 / (N.totient : ℝ) : ℝ)) : ℂ) •
        (InnerProductSpace.rankOne ℂ (avec N χ) (avec N χ) -
          InnerProductSpace.rankOne ℂ (bvec N m χ) (bvec N m χ))) (evaluationVector z)) =
      (2 / (N.totient : ℂ)) * (logDerivative χ s * star (logDerivative χ z) -
        gramColumn N m χ s * star (gramColumn N m χ z)) / ((1 + s) * (1 + star z)) := by
    intro χ hχ
    have hχ1 : χ ≠ 1 := odd_character_ne_one χ (Finset.mem_filter.mp hχ).2
    rw [smul_apply, sub_apply, InnerProductSpace.rankOne_apply,
      InnerProductSpace.rankOne_apply, inner_smul_right, inner_sub_right, inner_smul_right,
      inner_smul_right, inner_eval hs, inner_eval hs, inner_col_eval hz, inner_col_eval hz,
      avec_spec N big grh χ hχ1 s hs, avec_spec N big grh χ hχ1 z hz,
      bvec_spec N big m χ s hs, bvec_spec N big m χ z hz, star_div₀, star_div₀, star_add,
      star_one, div_mul_div_comm, div_mul_div_comm]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_sub_distrib,
    mul_sub]

theorem cpowg_mul_star (n : ℕ) (hn : 0 < n) (s z : ℂ) :
    cpowg n s * star (cpowg n z) = 1 / (n : ℂ) ^ (1 + (s + star z)) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold cpowg
  have h1 : star ((n : ℂ) ^ (-(1 / 2 + z))) = (n : ℂ) ^ (-(1 / 2 + star z)) := by
    have h := conj_natCast_cpow n (-(1 / 2 + z))
    rw [starRingEnd_apply, starRingEnd_apply] at h
    rw [h]
    congr 1
    simp only [star_neg, star_add, star_div₀, star_one, star_ofNat]
  have h2 : (1 : ℂ) / (n : ℂ) ^ (1 + (s + star z)) = (n : ℂ) ^ (-(1 + (s + star z))) := by
    rw [Complex.cpow_neg, one_div]
  rw [h1, ← Complex.cpow_add _ _ hn0, h2]
  congr 1
  ring

theorem Dd_eval (N : ℕ) [NeZero N] (big : Real.exp 10 < (N : ℝ)) (m : ℕ) (hm : 1 ≤ m)
    (s z : ℂ) (hs : s ∈ strip (alpha N) beta) (hz : z ∈ strip (alpha N) beta) :
    fourierLaplace (Dd N m (evaluationVector z)) s =
      ((∑' n : ℕ, diagonal N (s + star z) n) -
        ∑ n ∈ Finset.Icc 1 ⌊XX N m⌋₊,
          (↑(taper (XX N m) n) : ℂ) ^ 2 * diagonal N (s + star z) n) /
        ((1 + s) * (1 + star z)) := by
  have hN2 : 2 ≤ N := by have := (large_parameters big).1; omega
  have hX := XX_gt_one hN2 hm
  have ha0 := large_alpha_pos big
  have hw : 0 < (s + star z).re := by
    have hzRe : (star z).re = z.re := rfl
    rw [Complex.add_re, hzRe]
    linarith [hs.1, hz.1]
  have h1 := Dd_hasSum N big m hm (evaluationVector z)
  have h2 := (innerSL ℂ (evaluationVector s)).hasSum h1
  simp only [innerSL_apply_apply, inner_smul_right] at h2
  simp only [inner_eval hs] at h2
  have hterm : ∀ n : ℕ, (↑(tw N m n) : ℂ) *
      (inner ℂ (cvec N n) (evaluationVector z) * fourierLaplace (cvec N n) s) =
      ((1 - (↑(taper (XX N m) n) : ℂ) ^ 2) * diagonal N (s + star z) n) /
        ((1 + s) * (1 + star z)) := by
    intro n
    by_cases hc : 0 < n ∧ Nat.Coprime n N
    · have hn := hc.1
      rw [inner_col_eval hz, (cvec_spec N big n hn).1 s hs, (cvec_spec N big n hn).1 z hz,
        star_div₀, star_add, star_one]
      have h3 := cpowg_mul_star n hn s z
      have h4 : diagonal N (s + star z) n =
          (↑(ArithmeticFunction.vonMangoldt n) : ℂ) ^ 2 / (n : ℂ) ^ (1 + (s + star z)) := by
        unfold diagonal
        rw [ite_eq_left hc]
      have h5 : (↑(tw N m n) : ℂ) = (1 - (↑(taper (XX N m) n) : ℂ) ^ 2) *
          (↑(ArithmeticFunction.vonMangoldt n) : ℂ) ^ 2 := by
        unfold tw
        rw [ite_eq_left hc]
        push_cast
        ring
      rw [h4, h5, div_mul_div_comm, mul_comm (star (cpowg n z)) (cpowg n s), h3]
      ring
    · have h4 : diagonal N (s + star z) n = 0 := by
        unfold diagonal
        rw [ite_eq_right hc]
      rw [tw_eq_zero_of_not hc, h4]
      simp
  simp only [hterm] at h2
  have hsd := diag_summable N hw
  have hfin : ∀ n ∉ Finset.Icc 1 ⌊XX N m⌋₊,
      (↑(taper (XX N m) n) : ℂ) ^ 2 * diagonal N (s + star z) n = 0 := by
    intro n hn
    rw [Finset.mem_Icc, not_and_or] at hn
    rcases hn with hn | hn
    · have hn0 : n = 0 := by omega
      have h4 : diagonal N (s + star z) n = 0 := by
        unfold diagonal
        rw [ite_eq_right (by rw [hn0]; simp)]
      rw [h4, mul_zero]
    · have hgt : XX N m < (n : ℝ) := by
        have := Nat.lt_of_floor_lt (not_le.mp hn)
        exact this
      rw [taper_of_gt hX hgt]
      simp
  have hst : Summable (fun n : ℕ => (↑(taper (XX N m) n) : ℂ) ^ 2 * diagonal N (s + star z) n) :=
    summable_of_ne_finset_zero hfin
  have hsum : (∑' n : ℕ, (1 - (↑(taper (XX N m) n) : ℂ) ^ 2) * diagonal N (s + star z) n) =
      (∑' n : ℕ, diagonal N (s + star z) n) -
        ∑ n ∈ Finset.Icc 1 ⌊XX N m⌋₊,
          (↑(taper (XX N m) n) : ℂ) ^ 2 * diagonal N (s + star z) n := by
    rw [← tsum_eq_sum (L := SummationFilter.unconditional ℕ) hfin, ← hsd.tsum_sub hst]
    congr 1
    funext n
    ring
  rw [← hsum, ← tsum_div_const]
  exact h2.tsum_eq.symm

theorem Aop_realizes (N : ℕ) [NeZero N] (even : Even N) (big : Real.exp 10 < (N : ℝ))
    (grh : GRH N) (m : ℕ) (hm : 1 ≤ m) (ha : alpha N < beta) (s z : ℂ)
    (hs : s ∈ strip (alpha N) beta) (hz : z ∈ strip (alpha N) beta) :
    fourierLaplace (Aop N m ha (evaluationVector z)) s = cutKernel N m s z := by
  have hR : fourierLaplace (residualOperator ha N (evaluationVector z)) s = fullKernel N s z := by
    rw [fullKernel_eq, proposition_5_4_kernel_pairing N even big grh ha s z hs hz]
    exact evaluationVector_spec hs _
  rw [← inner_eval hs]
  unfold Aop
  rw [add_apply, sub_apply, inner_add_right,
    inner_sub_right, inner_eval hs, inner_eval hs, inner_eval hs, Dp_eval N big grh m s z hs hz,
    Dd_eval N big m hm s z hs hz, hR, fullKernel_form, cutKernel_form]
  ring

theorem Aop_sa (N : ℕ) [NeZero N] (even : Even N) (big : Real.exp 10 < (N : ℝ))
    (grh : GRH N) (m : ℕ) (ha : alpha N < beta) : IsSelfAdjoint (Aop N m ha) := by
  have hR : IsSelfAdjoint (residualOperator ha N) := (proposition_5_3 N even big grh ha).2.2.2.1
  have h1 : IsSelfAdjoint (residualOperator ha N - Dp N m) :=
    IsSelfAdjoint.sub (R := HardySpace (alpha N) beta →L[ℂ] HardySpace (alpha N) beta)
      hR (Dp_sa N m)
  unfold Aop
  exact IsSelfAdjoint.add (R := HardySpace (alpha N) beta →L[ℂ] HardySpace (alpha N) beta)
    h1 (Dd_sa N m)

/-! ### The fixed weights -/

theorem bfun_eq (u : ℝ) : bfun u = expNegInvGlue (1 - yv u ^ 2) := by
  unfold bfun
  by_cases h : |yv u| < 1
  · rw [ite_eq_left h]
    have hp : 0 < 1 - yv u ^ 2 := by
      have := (sq_lt_one_iff_abs_lt_one (yv u)).mpr h
      linarith
    rw [expNegInvGlue, ite_eq_right (not_le.mpr hp)]
    congr 1
    rw [neg_div, one_div]
  · rw [ite_eq_right h]
    have hp : 1 - yv u ^ 2 ≤ 0 := by
      have := (sq_lt_one_iff_abs_lt_one (yv u)).not.mpr h
      linarith
    rw [expNegInvGlue.zero_of_nonpos hp]

theorem yv_contDiff : ContDiff ℝ ∞ yv := by
  unfold yv
  fun_prop

theorem bfun_contDiff : ContDiff ℝ ∞ bfun := by
  have h : bfun = fun u => expNegInvGlue (1 - yv u ^ 2) := funext bfun_eq
  rw [h]
  exact expNegInvGlue.contDiff.comp (contDiff_const.sub (yv_contDiff.pow 2))

theorem bfun_nonneg (u : ℝ) : 0 ≤ bfun u := by
  rw [bfun_eq]
  exact expNegInvGlue.nonneg _

theorem bfun_supp {u : ℝ} (h : bfun u ≠ 0) : u ∈ Ioo (3 / 8 : ℝ) (5 / 8) := by
  by_contra hc
  apply h
  unfold bfun
  apply ite_eq_right
  intro habs
  apply hc
  have h2 := abs_lt.mp habs
  unfold yv at h2
  constructor <;> linarith [h2.1, h2.2]

theorem bfun_pos_of {u : ℝ} (h : |yv u| < 1) : 0 < bfun u := by
  rw [bfun_eq]
  apply expNegInvGlue.pos_of_pos
  have := (sq_lt_one_iff_abs_lt_one (yv u)).mpr h
  linarith

theorem yv_symm (u : ℝ) : yv (1 - u) = -yv u := by
  unfold yv
  ring

theorem bfun_symm (u : ℝ) : bfun (1 - u) = bfun u := by
  rw [bfun_eq, bfun_eq, yv_symm]
  congr 1
  ring

theorem gfun_contDiff : ContDiff ℝ ∞ gfun := by
  unfold gfun
  exact ((yv_contDiff.pow 2).sub contDiff_const).mul bfun_contDiff

theorem gfun_supp {u : ℝ} (h : gfun u ≠ 0) : u ∈ Ioo (3 / 8 : ℝ) (5 / 8) := by
  unfold gfun at h
  exact bfun_supp (mul_ne_zero_iff.mp h).2

theorem gfun_symm (u : ℝ) : gfun (1 - u) = gfun u := by
  unfold gfun
  rw [bfun_symm, yv_symm]
  ring

theorem cs_of_supp {f : ℝ → ℝ} (hs : ∀ u, f u ≠ 0 → u ∈ Ioo (3 / 8 : ℝ) (5 / 8)) :
    HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (3 / 8 : ℝ)) (b := 5 / 8))
    (fun _ hu => ⟨(hs _ hu).1.le, (hs _ hu).2.le⟩)

theorem sq_int_pos {f : ℝ → ℝ} (hc : Continuous f)
    (hs : ∀ u, f u ≠ 0 → u ∈ Ioo (3 / 8 : ℝ) (5 / 8)) (x : ℝ) (hx : f x ≠ 0) :
    0 < ∫ u : ℝ, f u ^ 2 := by
  apply Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := x)
    (hc.pow 2) (by simp only [pow_two]; exact (cs_of_supp hs).mul_right)
    (fun u => sq_nonneg (f u))
  exact pow_ne_zero 2 hx

theorem half_abs : |yv (1 / 2)| < 1 := by
  unfold yv
  norm_num

theorem bMass_pos : 0 < bMass :=
  sq_int_pos bfun_contDiff.continuous (fun _ h => bfun_supp h) (1 / 2) (bfun_pos_of half_abs).ne'

theorem gMass_pos : 0 < gMass := by
  by_cases hm : bmean = 0
  · have h9 : |yv (9 / 16)| < 1 := by
      unfold yv
      rw [abs_lt]
      constructor <;> norm_num
    refine sq_int_pos gfun_contDiff.continuous (fun _ h => gfun_supp h) (9 / 16) ?_
    unfold gfun
    rw [hm]
    apply mul_ne_zero
    · unfold yv
      norm_num
    · exact (bfun_pos_of h9).ne'
  · refine sq_int_pos gfun_contDiff.continuous (fun _ h => gfun_supp h) (1 / 2) ?_
    unfold gfun
    apply mul_ne_zero
    · unfold yv
      simpa using hm
    · exact (bfun_pos_of half_abs).ne'

theorem f0_contDiff : ContDiff ℝ ∞ f0 := by
  unfold f0
  exact bfun_contDiff.div_const _

theorem f1_contDiff : ContDiff ℝ ∞ f1 := by
  unfold f1
  exact gfun_contDiff.div_const _

theorem f0_supp {u : ℝ} (h : f0 u ≠ 0) : u ∈ Ioo (3 / 8 : ℝ) (5 / 8) := by
  unfold f0 at h
  exact bfun_supp (div_ne_zero_iff.mp h).1

theorem f1_supp {u : ℝ} (h : f1 u ≠ 0) : u ∈ Ioo (3 / 8 : ℝ) (5 / 8) := by
  unfold f1 at h
  exact gfun_supp (div_ne_zero_iff.mp h).1

theorem f0_symm (u : ℝ) : f0 (1 - u) = f0 u := by
  unfold f0
  rw [bfun_symm]

theorem f1_symm (u : ℝ) : f1 (1 - u) = f1 u := by
  unfold f1
  rw [gfun_symm]

def mkW (f : ℝ → ℝ) (h : ContDiff ℝ ∞ f) (hs : ∀ u, f u ≠ 0 → u ∈ Ioo (3 / 8 : ℝ) (5 / 8)) :
    FiniteModelWeight f :=
  ⟨h.of_le (by norm_num), 3 / 8, 5 / 8, by norm_num, by norm_num, by norm_num,
    fun u hu => ⟨(hs u hu).1.le, (hs u hu).2.le⟩⟩

def w0 : FiniteModelWeight f0 := mkW f0 f0_contDiff (fun _ h => f0_supp h)

def w1 : FiniteModelWeight f1 := mkW f1 f1_contDiff (fun _ h => f1_supp h)

theorem Dop_zero_off {f : ℝ → ℝ} (hs : ∀ u, f u ≠ 0 → u ∈ Ioo (3 / 8 : ℝ) (5 / 8)) {u : ℝ}
    (hu : u ∉ Icc (3 / 8 : ℝ) (5 / 8)) : Dop f u = 0 := by
  have hopen : IsOpen (Icc (3 / 8 : ℝ) (5 / 8))ᶜ := isClosed_Icc.isOpen_compl
  have hev : f =ᶠ[nhds u] fun _ => (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds hu] with v hv
    by_contra hne
    exact hv ⟨(hs v hne).1.le, (hs v hne).2.le⟩
  unfold Dop
  rw [hev.deriv_eq, hev.eq_of_nhds]
  simp

theorem Dop_continuous {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) : Continuous (Dop f) := by
  unfold Dop
  exact (h.continuous.div_const 2).sub (continuous_id.mul (h.continuous_deriv (by simp)))

theorem Dop_int_nonneg (f : ℝ → ℝ) : 0 ≤ ∫ u in Set.Ioi (0 : ℝ), Dop f u ^ 2 :=
  setIntegral_nonneg measurableSet_Ioi (fun _ _ => sq_nonneg _)

theorem deriv_symm_half {f : ℝ → ℝ} (hsym : ∀ u, f (1 - u) = f u) : deriv f (1 / 2) = 0 := by
  have h1 : deriv (fun u => f (1 - u)) (1 / 2) = deriv f (1 / 2) := by
    congr 1
    funext u
    exact hsym u
  rw [deriv_comp_const_sub] at h1
  norm_num at h1
  linarith

theorem Uc_pos : 0 < Uc := by
  have hf0 : f0 (1 / 2) ≠ 0 := by
    unfold f0
    exact div_ne_zero (bfun_pos_of half_abs).ne' (Real.sqrt_pos.mpr bMass_pos).ne'
  have hD : Dop f0 (1 / 2) ≠ 0 := by
    unfold Dop
    rw [deriv_symm_half f0_symm]
    simpa using hf0
  have hsupp : ∀ u, Dop f0 u ^ 2 ≠ 0 → u ∈ Icc (3 / 8 : ℝ) (5 / 8) := by
    intro u hu
    by_contra hc
    exact hu (by rw [Dop_zero_off (fun _ h => f0_supp h) hc]; norm_num)
  have hset : (∫ u in Set.Ioi (0 : ℝ), Dop f0 u ^ 2) = ∫ u : ℝ, Dop f0 u ^ 2 := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro u hu
    by_contra hne
    have h1 := (hsupp u hne).1
    exact hu (by rw [Set.mem_Ioi]; linarith)
  have hpos : 0 < ∫ u in Set.Ioi (0 : ℝ), Dop f0 u ^ 2 := by
    rw [hset]
    apply Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := (1 / 2 : ℝ))
      ((Dop_continuous f0_contDiff).pow 2)
      (HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := (3 / 8 : ℝ)) (b := 5 / 8)) (fun u hu => hsupp u hu))
      (fun u => sq_nonneg _)
    exact pow_ne_zero 2 hD
  unfold Uc
  have h1 := Dop_int_nonneg f1
  have h2 : 0 < Real.exp 2 / (2 * Real.pi) := by positivity
  exact mul_pos h2 (by linarith)

/-! ### Riesz vectors of the fixed weights -/

def tvec (N : ℕ) [NeZero N] (f : ℝ → ℝ) (sf : FiniteModelWeight f) : HardySpace (alpha N) beta :=
  testVector N N (NeZero.pos N) f sf

theorem line_mem (N : ℕ) (lar : Real.exp 10 < (N : ℝ)) : sigmaStar ∈ Ioo (alpha N) beta := by
  have log10 : 10 < Real.log (N : ℝ) := by simpa using Real.log_lt_log (Real.exp_pos _) lar
  unfold sigmaStar alpha beta
  constructor
  · exact (one_div_lt_one_div_of_lt (by norm_num) (by linarith))
  · norm_num

theorem line_strip (N : ℕ) (lar : Real.exp 10 < (N : ℝ)) (t : ℝ) :
    line sigmaStar t ∈ strip (alpha N) beta := by
  have hl := line_mem N lar
  constructor
  · rw [line_re]
    exact hl.1
  · rw [line_re]
    exact hl.2

theorem density_companion' {f : ℝ → ℝ} (hf : Differentiable ℝ f) {u : ℝ} (hu : 0 < u) :
    mellinD (companion f) u = Real.sqrt u * Dop f u := by
  have de := (Real.hasDerivAt_sqrt hu.ne').mul (hf u).hasDerivAt
  have sq := Real.sq_sqrt hu.le
  have nz := (Real.sqrt_pos.mpr hu).ne'
  unfold mellinD Dop companion
  have d : deriv (fun v => Real.sqrt v * f v) u =
      1 / (2 * Real.sqrt u) * f u + Real.sqrt u * deriv f u := de.deriv
  rw [d]
  field_simp
  nlinarith only [sq,
    show (Real.sqrt u) ^ 2 * f u = u * f u by rw [sq],
    show (Real.sqrt u) ^ 2 * u * deriv f u = u * u * deriv f u by rw [sq]]

theorem riesz_tvec (N : ℕ) [NeZero N] (big : Real.exp 10 < (N : ℝ)) (f : ℝ → ℝ)
    (sf : FiniteModelWeight f) (v : HardySpace (alpha N) beta) (hv : rieszP N f v) :
    v = tvec N f sf := by
  have np := NeZero.pos N
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  let g : ℝ → ℝ := fun t => c * mellinD (companion f) (Real.exp (-t) / (N : ℝ))
  have cf : ContDiff ℝ 3 (companion f) := (FiniteModel.companion_contDiff sf).of_le (by norm_num)
  have support := FiniteModel.companion_support_subset sf
  have cg : Continuous g := by
    apply Continuous.const_mul
    apply (mellinD_contDiff_finite 2 cf).continuous.comp
    fun_prop
  have gs : HasCompactSupport g :=
    (finite_derivativeDensity_hasCompactSupport N np _ _ _ sf.lower_pos support).mul_left
  have htv : tvec N f sf = weightedTestVector (alpha N) beta g cg gs := by
    apply ext_inner_right ℂ
    intro ψ
    have rep := testVector_rep N N np f sf sigmaStar (by norm_num [sigmaStar]) (line_mem N big) ψ
    change paperInner ψ (testVector N N np f sf) =
      paperInner ψ (weightedTestVector (alpha N) beta g cg gs)
    rw [← rep, finiteFunctionalValue_density N np _ cf _ _ support sigmaStar
      (by norm_num [sigmaStar]) (line_mem N big), weightedTestVector_pairing]
    dsimp [g, c]
    push_cast
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with t
    ring
  rw [htv]
  apply Lp.ext
  have hcoe := (weighted_test_memLp (alpha N) beta g cg gs).coeFn_toLp
  refine Filter.EventuallyEq.trans hv ?_
  unfold weightedTestVector
  refine Filter.EventuallyEq.trans ?_ hcoe.symm
  filter_upwards [] with τ
  have hu : 0 < Real.exp (-τ) / (N : ℝ) := div_pos (Real.exp_pos _) (by exact_mod_cast np)
  have hd := density_companion' (f := f) (sf.smooth.differentiable (by norm_num)) hu
  have hw := (hardyWeight_pos (alpha N) beta τ).ne'
  have h2 := (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)).ne'
  dsimp only [g, c]
  rw [hd]
  congr 1
  field_simp

theorem pair_tvec (N : ℕ) [NeZero N] (big : Real.exp 10 < (N : ℝ)) (f : ℝ → ℝ)
    (sf : FiniteModelWeight f) (ψ : HardySpace (alpha N) beta) (g : ℂ → ℂ)
    (hψ : ∀ s ∈ strip (alpha N) beta, fourierLaplace ψ s = g s / (1 + s)) :
    inner ℂ (tvec N f sf) ψ = verticalMellin sigmaStar
      (fun s => (N : ℂ) ^ s * mellin (fun u => (companion f u : ℂ)) s * g s) := by
  have rep := testVector_rep N N (NeZero.pos N) f sf sigmaStar (by norm_num [sigmaStar])
    (line_mem N big) ψ
  have h1 : inner ℂ (tvec N f sf) ψ = finiteFunctionalValue N (companion f) sigmaStar ψ :=
    rep.symm
  rw [h1]
  unfold finiteFunctionalValue verticalMellin
  congr 1
  apply integral_congr_ae
  filter_upwards [] with t
  have hne : (1 : ℂ) + line sigmaStar t ≠ 0 :=
    one_add_ne_zero (by rw [line_re]; norm_num [sigmaStar])
  rw [hψ _ (line_strip N big t)]
  field_simp

theorem pair_a (N : ℕ) [NeZero N] (big : Real.exp 10 < (N : ℝ)) (grh : GRH N) (f : ℝ → ℝ)
    (sf : FiniteModelWeight f) (χ : Character N) (hχ : χ ≠ 1) :
    inner ℂ (tvec N f sf) (avec N χ) = -characterSample χ N (companion f) := by
  rw [pair_tvec N big f sf _ _ (avec_spec N big grh χ hχ)]
  have h := nonprincipal_sampling (large_parameters big).1 grh χ hχ N le_rfl (companion f)
    ((FiniteModel.companion_contDiff sf).of_le (by norm_num))
    (FiniteModel.companion_support_subset sf) sigmaStar (by norm_num [sigmaStar])
    (by norm_num [sigmaStar])
  exact h.2

theorem comp_zero {f : ℝ → ℝ} (sf : FiniteModelWeight f) {x : ℝ} (hx : 1 ≤ x) :
    companion f x = 0 := by
  by_contra h
  have h2 := FiniteModel.companion_support_subset sf (Function.mem_support.mpr h)
  linarith [h2.2, sf.upper_lt_one]

theorem pair_c (N : ℕ) [NeZero N] (big : Real.exp 10 < (N : ℝ)) (f : ℝ → ℝ)
    (sf : FiniteModelWeight f) (n : ℕ) (hn : 0 < n) :
    inner ℂ (tvec N f sf) (cvec N n) =
      (companion f ((n : ℝ) / N) : ℂ) / (n : ℂ) ^ (1 / 2 : ℂ) := by
  have np := NeZero.pos N
  rw [pair_tvec N big f sf _ _ (cvec_spec N big n hn).1]
  have hfun : (fun s : ℂ => (N : ℂ) ^ s * mellin (fun u => (companion f u : ℂ)) s * cpowg n s) =
      (fun s : ℂ => mellin (fun u => (companion f u : ℂ)) s *
        ((((n : ℝ) / N : ℝ)) : ℂ) ^ (-s) * (1 / (n : ℂ) ^ (1 / 2 : ℂ))) := by
    funext s
    have h := mellin_dirichlet_rescale n N hn np s 1
    unfold cpowg
    rw [Complex.cpow_neg]
    set Mf := mellin (fun u => (companion f u : ℂ)) s
    calc (N : ℂ) ^ s * Mf * ((n : ℂ) ^ (1 / 2 + s))⁻¹
        = Mf * ((N : ℂ) ^ s * (1 / (n : ℂ) ^ (1 / 2 + s))) := by ring
      _ = Mf * (1 / (n : ℂ) ^ (1 / 2 : ℂ) * ((((n : ℝ) / N : ℝ)) : ℂ) ^ (-s)) := by rw [h]
      _ = _ := by ring
  have hpos : 0 < (n : ℝ) / N := div_pos (by exact_mod_cast hn) (by exact_mod_cast np)
  rw [hfun, verticalMellin_mul_const,
    ← compact_mellin_finite_inversion (companion f)
      ((FiniteModel.companion_contDiff sf).of_le (by norm_num)) _ _
      (FiniteModel.companion_support_subset sf) sigmaStar (by norm_num [sigmaStar]) _ hpos]
  ring

theorem sum_Icc_one (K : ℕ) (g : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc 1 K, g n = ∑ i ∈ Finset.range K, g (i + 1) := by
  have h : Finset.Icc 1 K = Finset.Ico 1 (K + 1) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [h, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  apply Finset.sum_congr rfl
  intro i _
  rw [add_comm]

theorem N_le_floor {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) : N ≤ ⌊XX N m⌋₊ := by
  rw [XX_floor]
  have h1 : N ≤ N ^ m := Nat.le_self_pow (by omega) N
  have h2 : N ^ m ≤ (N ^ m) ^ 2 := Nat.le_self_pow (by norm_num) _
  omega

theorem cast_lt_pow {N m n : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (h : n < N) :
    (n : ℝ) ≤ (N : ℝ) ^ m := by
  have h1 : N ≤ N ^ m := Nat.le_self_pow (by omega) N
  have h2 : n ≤ N ^ m := by omega
  exact_mod_cast h2

theorem pair_b (N : ℕ) [NeZero N] (big : Real.exp 10 < (N : ℝ)) (m : ℕ) (hm : 1 ≤ m)
    (f : ℝ → ℝ) (sf : FiniteModelWeight f) (χ : Character N) :
    inner ℂ (tvec N f sf) (bvec N m χ) = characterSample χ N (companion f) := by
  have np := NeZero.pos N
  let h : ℕ → ℂ := fun n => (↑(ArithmeticFunction.vonMangoldt n) : ℂ) * χ n /
    (n : ℂ) ^ (1 / 2 : ℂ) * (companion f ((n : ℝ) / N) : ℂ)
  have hzero : ∀ n : ℕ, N ≤ n → h n = 0 := by
    intro n hn
    have hx : (1 : ℝ) ≤ (n : ℝ) / N := by
      rw [le_div_iff₀ (by exact_mod_cast np)]
      simpa using (show (N : ℝ) ≤ n by exact_mod_cast hn)
    simp only [h, comp_zero sf hx, Complex.ofReal_zero, mul_zero]
  have hcs : characterSample χ N (companion f) = ∑' i : ℕ, h (i + 1) := by
    unfold characterSample
    apply tsum_congr
    intro i
    simp only [h, mangoldt]
    push_cast
    ring
  have hK := N_le_floor (N := N) (m := m) (by omega) hm
  have htsum : (∑' i : ℕ, h (i + 1)) = ∑ i ∈ Finset.range ⌊XX N m⌋₊, h (i + 1) := by
    apply tsum_eq_sum
    intro i hi
    rw [Finset.mem_range, not_lt] at hi
    exact hzero (i + 1) (by omega)
  rw [hcs, htsum, ← sum_Icc_one]
  unfold bvec
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hn0 : 0 < n := (Finset.mem_Icc.mp hn).1
  rw [inner_smul_right, pair_c N big f sf n hn0]
  by_cases hnN : n < N
  · rw [taper_of_le (by rw [XX_sqrt]; exact cast_lt_pow (by omega) hm hnN)]
    simp only [h]
    push_cast
    ring
  · have hx : (1 : ℝ) ≤ (n : ℝ) / N := by
      rw [le_div_iff₀ (by exact_mod_cast np)]
      simpa using (show (N : ℝ) ≤ n by exact_mod_cast (not_lt.mp hnN))
    rw [hzero n (not_lt.mp hnN), comp_zero sf hx]
    simp

/-! ### The difference operator on a Riesz vector -/

theorem Dd_tvec (N : ℕ) [NeZero N] (big : Real.exp 10 < (N : ℝ)) (m : ℕ) (hm : 1 ≤ m)
    (f : ℝ → ℝ) (sf : FiniteModelWeight f) : Dd N m (tvec N f sf) = 0 := by
  have np := NeZero.pos N
  have h := Dd_hasSum N big m hm (tvec N f sf)
  have hz : ∀ n : ℕ, ((tw N m n : ℝ) : ℂ) •
      (inner ℂ (cvec N n) (tvec N f sf) • cvec N n) = 0 := by
    intro n
    by_cases hle : (n : ℝ) ≤ (N : ℝ) ^ m
    · rw [tw_eq_zero_of_le hle]
      simp
    · have hn : N ≤ n := by
        by_contra hc
        exact hle (cast_lt_pow (by omega) hm (not_le.mp hc))
      have hx : (1 : ℝ) ≤ (n : ℝ) / N := by
        rw [le_div_iff₀ (by exact_mod_cast np)]
        simpa using (show (N : ℝ) ≤ n by exact_mod_cast hn)
      have h0 : inner ℂ (cvec N n) (tvec N f sf) = 0 := by
        rw [← inner_conj_symm, pair_c N big f sf n (by omega), comp_zero sf hx]
        simp
      rw [h0]
      simp
  simp only [hz] at h
  exact h.unique hasSum_zero

theorem Dp_tvec (N : ℕ) [NeZero N] (big : Real.exp 10 < (N : ℝ)) (grh : GRH N) (m : ℕ)
    (hm : 1 ≤ m) (f : ℝ → ℝ) (sf : FiniteModelWeight f) :
    Dp N m (tvec N f sf) = -∑ χ ∈ oddCharacters N,
      ((((2 / (N.totient : ℝ) : ℝ)) : ℂ) * star (characterSample χ N (companion f))) •
        (avec N χ + bvec N m χ) := by
  unfold Dp
  rw [ContinuousLinearMap.sum_apply, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro χ hχ
  have hχ1 := odd_character_ne_one χ (Finset.mem_filter.mp hχ).2
  have ha : inner ℂ (avec N χ) (tvec N f sf) = -star (characterSample χ N (companion f)) := by
    rw [← inner_conj_symm, pair_a N big grh f sf χ hχ1, map_neg]
    rfl
  have hb : inner ℂ (bvec N m χ) (tvec N f sf) = star (characterSample χ N (companion f)) := by
    rw [← inner_conj_symm, pair_b N big m hm f sf χ]
    rfl
  rw [smul_apply, sub_apply, InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
    ha, hb]
  module

theorem odd_count (N : ℕ) [NeZero N] (even : Even N) (hN4 : 4 ≤ N) :
    ∑ _χ ∈ oddCharacters N, (2 / (N.totient : ℝ)) = 1 := by
  have h := lemma_3_1_odd_orthogonality N even hN4 1 1
  have hcop : Nat.Coprime (1 * 1) N := by simp
  have h1 : ((1 : ℕ) : ZMod N) = ((1 : ℕ) : ZMod N) := rfl
  have h2 : ¬ (((1 : ℕ) : ZMod N) = -((1 : ℕ) : ZMod N)) := by
    intro hc
    have h3 : ((2 : ℕ) : ZMod N) = 0 := by
      have h4 : ((1 : ℕ) : ZMod N) + ((1 : ℕ) : ZMod N) = 0 := by
        nth_rewrite 1 [hc]
        exact neg_add_cancel _
      have h5 : ((2 : ℕ) : ZMod N) = ((1 : ℕ) : ZMod N) + ((1 : ℕ) : ZMod N) := by
        push_cast
        norm_num
      rw [h5, h4]
    have h6 := (ZMod.natCast_eq_zero_iff 2 N).mp h3
    have h7 := Nat.le_of_dvd (by norm_num) h6
    omega
  rw [ite_eq_left hcop, ite_eq_left h1, ite_eq_right h2, sub_zero] at h
  have h8 : ∀ χ ∈ oddCharacters N, χ ((1 : ℕ) : ZMod N) * (starRingEnd ℂ) (χ ((1 : ℕ) : ZMod N)) = 1 := by
    intro χ _
    simp
  rw [Finset.sum_congr rfl h8, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  rw [Finset.sum_const, nsmul_eq_mul]
  have h9 : ((((oddCharacters N).card : ℝ) * (2 / (N.totient : ℝ)) : ℝ) : ℂ) = 1 := by
    push_cast
    rw [← h]
    ring
  exact_mod_cast h9

theorem characterSample_eq (N : ℕ) [NeZero N] (f : ℝ → ℝ) (sf : FiniteModelWeight f)
    (χ : Character N) :
    characterSample χ N (companion f) = (1 / Real.sqrt (N : ℝ)) *
      ∑ n ∈ Finset.Icc 1 N, (↑(ArithmeticFunction.vonMangoldt n) : ℂ) * χ (n : ZMod N) *
        ((f ((n : ℝ) / N) : ℝ) : ℂ) := by
  have np := NeZero.pos N
  rw [finite_character_sample χ N np f sf, Finset.mul_sum, sum_Icc_one]
  have hlast : f ((N : ℝ) / N) = 0 := by
    have h1 : (N : ℝ) / N = 1 := div_self (by exact_mod_cast np.ne')
    rw [h1]
    by_contra hne
    have h2 := sf.support_subset (Function.mem_support.mpr hne)
    linarith [h2.2, sf.upper_lt_one]
  have hstep : ∀ K : ℕ, ∑ n ∈ Finset.range K, (sampleValue N n f : ℂ) * χ n =
      (∑ i ∈ Finset.range K, (1 / (Real.sqrt (N : ℝ)) : ℂ) *
        ((↑(ArithmeticFunction.vonMangoldt (i + 1)) : ℂ) * χ ((i + 1 : ℕ) : ZMod N) *
          ((f (((i + 1 : ℕ) : ℝ) / N) : ℝ) : ℂ))) -
      (sampleValue N K f : ℂ) * χ K := by
    intro K
    induction K with
    | zero => simp [sampleValue, mangoldt]
    | succ K ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      simp only [sampleValue, mangoldt]
      push_cast
      ring
  rw [hstep N]
  have hz : (sampleValue N N f : ℂ) = 0 := by
    simp only [sampleValue, hlast]
    simp
  rw [hz, zero_mul, sub_zero]

theorem sample_bound (N : ℕ) [NeZero N] (even : Even N) (big : Real.exp 10 < (N : ℝ))
    (f : ℝ → ℝ) (sf : FiniteModelWeight f) (hs : ∀ u, f u ≠ 0 → u ∈ Ioo (3 / 8 : ℝ) (5 / 8))
    (hsym : ∀ u, f (1 - u) = f u) (B : ℝ) (hB : ∀ u, |f u| ≤ B) :
    ∑ χ ∈ oddCharacters N, (2 / (N.totient : ℝ)) * ‖characterSample χ N (companion f)‖ ^ 2 ≤
      B ^ 2 * (Real.log 4 + 4) * Real.log N := by
  classical
  have hN4 := (large_parameters big).1
  have np := NeZero.pos N
  have hNR : (0 : ℝ) < N := by exact_mod_cast np
  have hlogN : 0 < Real.log (N : ℝ) := (large_parameters big).2.1
  let w : ℕ → ℝ := fun n => f ((n : ℝ) / N)
  have hw : ∀ n : ℕ, w n ≠ 0 → 3 * n ≥ N ∧ 3 * n ≤ 2 * N := by
    intro n hn
    have h1 := hs _ hn
    have h2 : (3 / 8 : ℝ) * N < n := by
      have := h1.1
      rwa [lt_div_iff₀ hNR] at this
    have h3 : (n : ℝ) < 5 / 8 * N := by
      have := h1.2
      rwa [div_lt_iff₀ hNR] at this
    constructor
    · have : (N : ℝ) ≤ 3 * n := by linarith
      exact_mod_cast this
    · have : (3 * n : ℝ) ≤ 2 * N := by linarith
      exact_mod_cast this
  have ocp := Conjectures.Goldbach.LiLiuOddCharacterProjection N w even hN4 hw
  have hlhs : ∑ χ ∈ oddCharacters N, (2 / (N.totient : ℝ)) *
      ‖characterSample χ N (companion f)‖ ^ 2 =
      (2 / (N.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ N, (if χ (-1 : ZMod N) = -1 then
          ‖(1 / Real.sqrt (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N,
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod N) * (w n : ℂ)‖ ^ 2 else 0) := by
    rw [← Finset.mul_sum]
    congr 1
    unfold oddCharacters
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro χ _
    split_ifs
    · rw [characterSample_eq N f sf χ]
    · rfl
  have hgold : 0 ≤ (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N,
      (if Nat.Coprime (n * (N - n)) N then
        (ArithmeticFunction.vonMangoldt n : ℝ) * (ArithmeticFunction.vonMangoldt (N - n) : ℝ) *
          w n * w (N - n) else 0) := by
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro n hn
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
    split_ifs
    · have hwn : w (N - n) = w n := by
        simp only [w]
        rw [Nat.cast_sub hnN, sub_div, div_self hNR.ne']
        exact hsym _
      rw [hwn]
      have h1 : (0 : ℝ) ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
      have h2 : (0 : ℝ) ≤ ArithmeticFunction.vonMangoldt (N - n) :=
        ArithmeticFunction.vonMangoldt_nonneg
      have h3 : 0 ≤ w n * w n := mul_self_nonneg _
      calc (0 : ℝ) ≤ ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (N - n) *
            (w n * w n) := by positivity
        _ = _ := by ring
    · exact le_rfl
  have hdiag : (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, (if Nat.Coprime n N then
      (ArithmeticFunction.vonMangoldt n : ℝ) ^ 2 * (w n) ^ 2 else 0) ≤
      B ^ 2 * (Real.log 4 + 4) * Real.log N := by
    have hterm : ∀ n ∈ Finset.Icc 1 N, (if Nat.Coprime n N then
        (ArithmeticFunction.vonMangoldt n : ℝ) ^ 2 * (w n) ^ 2 else 0) ≤
        (B ^ 2 * Real.log N) * ArithmeticFunction.vonMangoldt n := by
      intro n hn
      have hn1 := (Finset.mem_Icc.mp hn).1
      have hnN := (Finset.mem_Icc.mp hn).2
      have h1 : (0 : ℝ) ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
      have h2 : ArithmeticFunction.vonMangoldt n ≤ Real.log N :=
        ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hnN))
      have h3 : (w n) ^ 2 ≤ B ^ 2 := by
        have := hB ((n : ℝ) / N)
        exact sq_le_sq' (by linarith [abs_le.mp this]) (abs_le.mp this).2
      have h4 : (0 : ℝ) ≤ B ^ 2 := sq_nonneg _
      have h5 : (0 : ℝ) ≤ (w n) ^ 2 := sq_nonneg _
      split_ifs
      · calc (ArithmeticFunction.vonMangoldt n : ℝ) ^ 2 * (w n) ^ 2
            = ArithmeticFunction.vonMangoldt n * (w n) ^ 2 * ArithmeticFunction.vonMangoldt n := by ring
          _ ≤ Real.log N * B ^ 2 * ArithmeticFunction.vonMangoldt n := by
            apply mul_le_mul_of_nonneg_right _ h1
            exact mul_le_mul h2 h3 h5 hlogN.le
          _ = _ := by ring
      · positivity
    have hpsi : ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℝ) ≤
        (Real.log 4 + 4) * N := by
      have h1 := Chebyshev.psi_le_const_mul_self (x := (N : ℝ)) hNR.le
      rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast] at h1
      refine le_trans ?_ h1
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro n hn
        rw [Finset.mem_Icc] at hn ⊢
        exact ⟨by omega, hn.2⟩
      · intro n _ _
        exact ArithmeticFunction.vonMangoldt_nonneg
    calc (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, (if Nat.Coprime n N then
          (ArithmeticFunction.vonMangoldt n : ℝ) ^ 2 * (w n) ^ 2 else 0)
        ≤ (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N,
            (B ^ 2 * Real.log N) * ArithmeticFunction.vonMangoldt n :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
      _ = (1 / (N : ℝ)) * ((B ^ 2 * Real.log N) *
            ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ (1 / (N : ℝ)) * ((B ^ 2 * Real.log N) * ((Real.log 4 + 4) * N)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hpsi (by positivity)
      _ = B ^ 2 * (Real.log 4 + 4) * Real.log N := by
          field_simp
  rw [hlhs]
  linarith [ocp, hgold, hdiag]

/-! ### Mean square of the logarithmic derivative near the critical line -/

theorem cauchy_integrable {δ : ℝ} (hδ : 0 < δ) (γ : ℝ) :
    Integrable (fun t : ℝ => (δ ^ 2 + (t - γ) ^ 2)⁻¹) := by
  have h1 : Integrable (fun x : ℝ => (1 + (x / δ) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_div hδ.ne'
  have h2 := (h1.comp_sub_right γ).const_mul (δ ^ 2)⁻¹
  refine h2.congr (Filter.Eventually.of_forall (fun t => ?_))
  have hd : δ ^ 2 ≠ 0 := by positivity
  have hpos : 0 < δ ^ 2 + (t - γ) ^ 2 := by positivity
  field_simp

theorem cauchy_integral {δ : ℝ} (hδ : 0 < δ) (γ : ℝ) :
    ∫ t : ℝ, (δ ^ 2 + (t - γ) ^ 2)⁻¹ = Real.pi / δ := by
  have h0 : ∀ t : ℝ, (δ ^ 2 + (t - γ) ^ 2)⁻¹ =
      (δ ^ 2)⁻¹ * (fun x : ℝ => (1 + (x / δ) ^ 2)⁻¹) (t - γ) := by
    intro t
    have hd : δ ^ 2 ≠ 0 := by positivity
    have hpos : 0 < δ ^ 2 + (t - γ) ^ 2 := by positivity
    field_simp
  simp_rw [h0]
  rw [integral_const_mul, integral_sub_right_eq_self (fun x : ℝ => (1 + (x / δ) ^ 2)⁻¹) γ,
    MeasureTheory.Measure.integral_comp_div (fun x : ℝ => (1 + x ^ 2)⁻¹) δ, integral_univ_inv_one_add_sq,
    abs_of_pos hδ]
  simp only [smul_eq_mul]
  field_simp

theorem ws_cs {ι : Type*} (s : Finset ι) (w g : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * g i) ^ 2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * g i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (w i) * g i)
  have e1 : ∑ i ∈ s, Real.sqrt (w i) * (Real.sqrt (w i) * g i) = ∑ i ∈ s, w i * g i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [← mul_assoc, Real.mul_self_sqrt (hw i hi)]
  have e2 : ∑ i ∈ s, Real.sqrt (w i) ^ 2 = ∑ i ∈ s, w i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Real.sq_sqrt (hw i hi)]
  have e3 : ∑ i ∈ s, (Real.sqrt (w i) * g i) ^ 2 = ∑ i ∈ s, w i * g i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rw [e1, e2, e3] at h
  exact h

def logB (N : ℕ) (t₀ : ℝ) : ℝ := Real.log (100 * (N : ℝ) * (5 + |t₀|) ^ 2)

theorem logDeriv_line_cont (N : ℕ) [NeZero N] (grh : GRH N) (χ : Character N) (hχ : χ ≠ 1)
    {δ : ℝ} (hδ : 0 < δ) : Continuous (fun t : ℝ => logDerivative χ (line δ t)) := by
  apply (logDeriv_diffOn N grh χ hχ).continuousOn.comp_continuous
  · unfold line
    fun_prop
  · intro t
    change 0 < (line δ t).re
    rw [line_re]
    exact hδ

set_option maxHeartbeats 1000000 in
theorem window_bound : ∃ Cw : ℝ, 0 < Cw ∧ ∀ (N : ℕ) [NeZero N], 4 ≤ N → GRH N →
    ∀ χ : Character N, χ ≠ 1 → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 20 → ∀ t₀ : ℝ,
    ∫ t in Icc (t₀ - 2 / 5) (t₀ + 2 / 5), ‖logDerivative χ (line δ t)‖ ^ 2 ≤
      Cw * logB N t₀ ^ 2 / δ := by
  have hl : 0 < Real.log (12 / 11 : ℝ) := Real.log_pos (by norm_num)
  refine ⟨2 * Real.pi / Real.log (12 / 11) ^ 2 + 2 * (130200 / (15 / 8)) ^ 2, by positivity, ?_⟩
  intro N _ hN4 grh χ hχ δ hδ hδ20 t₀
  have hNR : (4 : ℝ) ≤ N := by exact_mod_cast hN4
  let c : ℂ := ⟨2, t₀⟩
  let f : ℂ → ℂ := χ.LFunction
  set B : ℝ := 100 * (N : ℝ) * (5 + |t₀|) ^ 2 with hBdef
  have hB2 : 2 ≤ B := by
    have h1 : (25 : ℝ) ≤ (5 + |t₀|) ^ 2 := by nlinarith [abs_nonneg t₀]
    nlinarith
  have hfan : AnalyticOnNhd ℂ f (Metric.closedBall c (15 / 8)) := fun z _ =>
    (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
  have hfc : (1 / 4 : ℝ) ≤ ‖f c‖ := Goldbach.one_fourth_le_norm_LFunction_anchor χ t₀
  have hf0 : f c ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hfc
    norm_num at hfc
  have hcn : ‖c‖ ≤ 2 + |t₀| := by
    have := Complex.norm_le_abs_re_add_abs_im c
    simpa [c] using this
  have hfB : ∀ w ∈ Metric.closedBall c (24 / 25 * (15 / 8)), ‖f w‖ ≤ B * ‖f c‖ := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have hre : (1 / 8 : ℝ) ≤ w.re := by
      have h1 : |(w - c).re| ≤ ‖w - c‖ := Complex.abs_re_le_norm _
      have h2 : (w - c).re = w.re - 2 := by simp [c]
      rw [h2] at h1
      have := (abs_le.mp h1).1
      linarith
    have hb := GoldbachGrhGrowth.norm_regularizedLFunction_le χ hre
    rw [ite_eq_right hχ] at hb
    have hwn : ‖w‖ ≤ 4 + |t₀| := by
      have := norm_add_le (w - c) c
      rw [sub_add_cancel] at this
      linarith
    have h3 : (1 + ‖w‖) ^ 2 ≤ (5 + |t₀|) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h4 : (0 : ℝ) ≤ 25 * N := by positivity
    calc ‖f w‖ ≤ 25 * (N : ℝ) * (1 + ‖w‖) ^ 2 := hb
      _ ≤ 25 * (N : ℝ) * (5 + |t₀|) ^ 2 := mul_le_mul_of_nonneg_left h3 h4
      _ = B * (1 / 4) := by rw [hBdef]; ring
      _ ≤ B * ‖f c‖ := mul_le_mul_of_nonneg_left hfc (by linarith)
  obtain ⟨Z, hZ, hcount, hpf⟩ := GoldbachGrhLogDerivative.logDeriv_partial_fraction_disk
    (by norm_num : (0 : ℝ) < 15 / 8) hfan hf0 hB2 hfB
  have hlogB : 0 < Real.log B := Real.log_pos (by linarith)
  set M : ℝ := Real.log B / Real.log (12 / 11) with hMdef
  set D : ℝ := 130200 / (15 / 8) * Real.log B with hDdef
  have hM0 : 0 ≤ M := by positivity
  have hZre : ∀ ρ ∈ Z, ρ.re ≤ 1 / 2 := by
    intro ρ hρ
    have h1 : ρ ∈ {ρ ∈ Metric.closedBall c (22 / 25 * (15 / 8)) | f ρ = 0} := by
      rw [← hZ]
      exact hρ
    by_contra hc
    exact LFunction_ne_zero_of_GRH grh χ hχ (not_le.mp hc) h1.2
  have hord : ∀ ρ ∈ Z, (0 : ℝ) ≤ (analyticOrderNatAt f ρ : ℝ) := fun ρ _ => Nat.cast_nonneg _
  have hpt : ∀ t ∈ Icc (t₀ - 2 / 5) (t₀ + 2 / 5), ‖logDerivative χ (line δ t)‖ ^ 2 ≤
      2 * M * (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * (δ ^ 2 + (t - ρ.im) ^ 2)⁻¹) +
        2 * D ^ 2 := by
    intro t ht
    set s : ℂ := 1 / 2 + line δ t with hsdef
    have hsre : s.re = 1 / 2 + δ := by
      rw [hsdef, Complex.add_re, line_re]
      norm_num
    have hsim : s.im = t := by
      rw [hsdef, Complex.add_im, line_im]
      norm_num
    have hmem : s ∈ Metric.closedBall c (83 / 100 * (15 / 8)) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hsre, hsim]
      have h1 : |t - t₀| ≤ 2 / 5 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h2 : (t - t₀) ^ 2 ≤ (2 / 5) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      simp only [c]
      nlinarith
    have hfs : f s ≠ 0 := LFunction_ne_zero_of_GRH grh χ hχ (by rw [hsre]; linarith)
    have h1 := hpf s hmem hfs
    have hld : logDerivative χ (line δ t) = logDeriv f s := rfl
    have hterm : ∀ ρ ∈ Z, ‖(analyticOrderNatAt f ρ : ℂ) / (s - ρ)‖ ≤
        (analyticOrderNatAt f ρ : ℝ) * Real.sqrt ((δ ^ 2 + (t - ρ.im) ^ 2)⁻¹) := by
      intro ρ hρ
      have hpos : 0 < δ ^ 2 + (t - ρ.im) ^ 2 := by positivity
      have h2 : Real.sqrt (δ ^ 2 + (t - ρ.im) ^ 2) ≤ ‖s - ρ‖ := by
        apply Real.sqrt_le_iff.mpr
        refine ⟨norm_nonneg _, ?_⟩
        rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hsre, hsim]
        have h3 := hZre ρ hρ
        nlinarith
      have h4 : 0 < Real.sqrt (δ ^ 2 + (t - ρ.im) ^ 2) := Real.sqrt_pos.mpr hpos
      rw [norm_div, Complex.norm_natCast, Real.sqrt_inv, div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact inv_anti₀ h4 h2
    have h5 : ‖logDeriv f s‖ ≤
        (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * Real.sqrt ((δ ^ 2 + (t - ρ.im) ^ 2)⁻¹)) + D := by
      have h6 := norm_sub_norm_le (logDeriv f s) (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ))
      have h7 := (norm_sum_le Z (fun ρ => (analyticOrderNatAt f ρ : ℂ) / (s - ρ))).trans
        (Finset.sum_le_sum hterm)
      linarith
    have h8 := ws_cs Z (fun ρ => (analyticOrderNatAt f ρ : ℝ))
      (fun ρ => Real.sqrt ((δ ^ 2 + (t - ρ.im) ^ 2)⁻¹)) hord
    have h9 : ∀ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * Real.sqrt ((δ ^ 2 + (t - ρ.im) ^ 2)⁻¹) ^ 2 =
        (analyticOrderNatAt f ρ : ℝ) * (δ ^ 2 + (t - ρ.im) ^ 2)⁻¹ := by
      intro ρ _
      rw [Real.sq_sqrt (by positivity)]
    rw [Finset.sum_congr rfl h9] at h8
    set S1 := ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * Real.sqrt ((δ ^ 2 + (t - ρ.im) ^ 2)⁻¹)
    set S2 := ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * (δ ^ 2 + (t - ρ.im) ^ 2)⁻¹
    have hS2 : 0 ≤ S2 := Finset.sum_nonneg (fun ρ hρ => mul_nonneg (hord ρ hρ) (by positivity))
    have hS1 : 0 ≤ S1 := Finset.sum_nonneg (fun ρ hρ => mul_nonneg (hord ρ hρ) (Real.sqrt_nonneg _))
    have h10 : S1 ^ 2 ≤ M * S2 := h8.trans (mul_le_mul_of_nonneg_right hcount hS2)
    rw [hld]
    have h11 : ‖logDeriv f s‖ ^ 2 ≤ (S1 + D) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h5 2
    nlinarith [sq_nonneg (S1 - D)]
  have hi1 : ∀ ρ ∈ Z, IntegrableOn (fun t : ℝ =>
      (analyticOrderNatAt f ρ : ℝ) * (δ ^ 2 + (t - ρ.im) ^ 2)⁻¹)
      (Icc (t₀ - 2 / 5) (t₀ + 2 / 5)) :=
    fun ρ _ => ((cauchy_integrable hδ ρ.im).const_mul _).integrableOn
  have hi2 : IntegrableOn (fun t : ℝ =>
      ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * (δ ^ 2 + (t - ρ.im) ^ 2)⁻¹)
      (Icc (t₀ - 2 / 5) (t₀ + 2 / 5)) := integrable_finsetSum Z hi1
  have hint : IntegrableOn (fun t : ℝ =>
      2 * M * (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * (δ ^ 2 + (t - ρ.im) ^ 2)⁻¹) + 2 * D ^ 2)
      (Icc (t₀ - 2 / 5) (t₀ + 2 / 5)) :=
    (hi2.const_mul _).add (integrableOn_const (by simp))
  have hstep1 : ∫ t in Icc (t₀ - 2 / 5) (t₀ + 2 / 5), ‖logDerivative χ (line δ t)‖ ^ 2 ≤
      ∫ t in Icc (t₀ - 2 / 5) (t₀ + 2 / 5),
        (2 * M * (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * (δ ^ 2 + (t - ρ.im) ^ 2)⁻¹) +
          2 * D ^ 2) := by
    apply integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall (fun t => sq_nonneg _)
    · exact hint
    · exact (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hpt)
  have hstep2 : ∫ t in Icc (t₀ - 2 / 5) (t₀ + 2 / 5),
      (2 * M * (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * (δ ^ 2 + (t - ρ.im) ^ 2)⁻¹) +
        2 * D ^ 2) ≤ 2 * M * (M * (Real.pi / δ)) + 2 * D ^ 2 := by
    rw [integral_add (hi2.const_mul _) (integrableOn_const (by simp)), integral_const_mul,
      integral_finsetSum Z hi1]
    have hvol : (∫ _t in Icc (t₀ - 2 / 5) (t₀ + 2 / 5), (2 * D ^ 2 : ℝ)) ≤ 2 * D ^ 2 := by
      rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      have h0 : 0 ≤ 2 * D ^ 2 := by positivity
      simp only [smul_eq_mul]
      nlinarith
    have hsum : ∑ ρ ∈ Z, ∫ t in Icc (t₀ - 2 / 5) (t₀ + 2 / 5),
        (analyticOrderNatAt f ρ : ℝ) * (δ ^ 2 + (t - ρ.im) ^ 2)⁻¹ ≤ M * (Real.pi / δ) := by
      have hle : ∀ ρ ∈ Z, ∫ t in Icc (t₀ - 2 / 5) (t₀ + 2 / 5),
          (analyticOrderNatAt f ρ : ℝ) * (δ ^ 2 + (t - ρ.im) ^ 2)⁻¹ ≤
          (analyticOrderNatAt f ρ : ℝ) * (Real.pi / δ) := by
        intro ρ hρ
        rw [integral_const_mul]
        apply mul_le_mul_of_nonneg_left _ (hord ρ hρ)
        rw [← cauchy_integral hδ ρ.im]
        exact setIntegral_le_integral (cauchy_integrable hδ ρ.im)
          (Filter.Eventually.of_forall (fun t => by positivity))
      refine (Finset.sum_le_sum hle).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hcount (by positivity)
    have h2M : 0 ≤ 2 * M := by positivity
    linarith [mul_le_mul_of_nonneg_left hsum h2M]
  refine (hstep1.trans hstep2).trans ?_
  have hlb : logB N t₀ = Real.log B := rfl
  rw [hlb, hMdef, hDdef]
  have hd1 : 1 ≤ 1 / δ := by
    rw [le_div_iff₀ hδ]
    linarith
  have hLB2 : 0 ≤ Real.log B ^ 2 := sq_nonneg _
  have e1 : 2 * (Real.log B / Real.log (12 / 11)) *
      (Real.log B / Real.log (12 / 11) * (Real.pi / δ)) =
      2 * Real.pi / Real.log (12 / 11) ^ 2 * Real.log B ^ 2 * (1 / δ) := by
    field_simp
  have e2 : 2 * (130200 / (15 / 8) * Real.log B) ^ 2 ≤
      2 * (130200 / (15 / 8)) ^ 2 * Real.log B ^ 2 * (1 / δ) := by
    have h0 : 0 ≤ 2 * (130200 / (15 / 8) : ℝ) ^ 2 * Real.log B ^ 2 := by positivity
    calc 2 * (130200 / (15 / 8) * Real.log B) ^ 2
        = 2 * (130200 / (15 / 8) : ℝ) ^ 2 * Real.log B ^ 2 * 1 := by ring
      _ ≤ 2 * (130200 / (15 / 8) : ℝ) ^ 2 * Real.log B ^ 2 * (1 / δ) :=
        mul_le_mul_of_nonneg_left hd1 h0
  rw [e1]
  have e3 : (2 * Real.pi / Real.log (12 / 11) ^ 2 + 2 * (130200 / (15 / 8)) ^ 2) *
      Real.log B ^ 2 / δ = 2 * Real.pi / Real.log (12 / 11) ^ 2 * Real.log B ^ 2 * (1 / δ) +
      2 * (130200 / (15 / 8)) ^ 2 * Real.log B ^ 2 * (1 / δ) := by ring
  rw [e3]
  linarith

theorem log_ge_one {N : ℕ} (hN4 : 4 ≤ N) : 1 ≤ Real.log (N : ℝ) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have h4 : (4 : ℝ) ≤ N := by exact_mod_cast hN4
  linarith [Real.exp_one_lt_three]

theorem logB_sq_le (N : ℕ) (hN4 : 4 ≤ N) (t : ℝ) :
    logB N t ^ 2 ≤ 16129 * Real.log N ^ 2 * (1 + |t|) ^ (1 / 4 : ℝ) := by
  have hNR : (4 : ℝ) ≤ N := by exact_mod_cast hN4
  have hL := log_ge_one hN4
  have habs := abs_nonneg t
  have hpos : 0 < 1 + |t| := by positivity
  have h1 : logB N t = Real.log 100 + Real.log N + 2 * Real.log (5 + |t|) := by
    unfold logB
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]
    push_cast
    ring
  have h100 : Real.log 100 ≤ 100 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100)
    linarith
  have h5 : Real.log (5 + |t|) ≤ 5 + Real.log (1 + |t|) := by
    have h6 : Real.log (5 + |t|) ≤ Real.log (5 * (1 + |t|)) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by norm_num) hpos.ne'] at h6
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)
    linarith
  have h7 : Real.log (1 + |t|) ≤ 8 * (1 + |t|) ^ (1 / 8 : ℝ) := by
    have := Real.log_le_rpow_div hpos.le (by norm_num : (0 : ℝ) < 1 / 8)
    calc Real.log (1 + |t|) ≤ (1 + |t|) ^ (1 / 8 : ℝ) / (1 / 8) := this
      _ = 8 * (1 + |t|) ^ (1 / 8 : ℝ) := by ring
  have h8 : (1 : ℝ) ≤ (1 + |t|) ^ (1 / 8 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have h9 : 0 ≤ logB N t := by
    unfold logB
    apply Real.log_nonneg
    have : (25 : ℝ) ≤ (5 + |t|) ^ 2 := by nlinarith
    nlinarith
  have h10 : logB N t ≤ 127 * Real.log N * (1 + |t|) ^ (1 / 8 : ℝ) := by
    rw [h1]
    have h11 : Real.log 100 + Real.log N + 2 * Real.log (5 + |t|) ≤
        111 * Real.log N + 16 * (1 + |t|) ^ (1 / 8 : ℝ) := by nlinarith
    have h12 : 0 ≤ Real.log (N : ℝ) * ((1 + |t|) ^ (1 / 8 : ℝ) - 1) :=
      mul_nonneg (by linarith) (by linarith)
    have h13 : 0 ≤ (Real.log (N : ℝ) - 1) * (1 + |t|) ^ (1 / 8 : ℝ) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have h14 : ((1 + |t|) ^ (1 / 8 : ℝ)) ^ 2 = (1 + |t|) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
    norm_num
  calc logB N t ^ 2 ≤ (127 * Real.log N * (1 + |t|) ^ (1 / 8 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ h9 h10 2
    _ = 16129 * Real.log N ^ 2 * (1 + |t|) ^ (1 / 4 : ℝ) := by
        rw [mul_pow, mul_pow, h14]
        norm_num

theorem line_ms : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N], 4 ≤ N → GRH N →
    ∀ χ : Character N, χ ≠ 1 → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 20 →
    ∫ t : ℝ, ‖logDerivative χ (line δ t) / (1 + line δ t)‖ ^ 2 ≤ C * Real.log N ^ 2 / δ := by
  obtain ⟨Cw, hCw, hwin⟩ := window_bound
  refine ⟨5 / 4 * (100 / 9 * Cw * 16129 * Jdecay) + 1, by
    have := Jdecay_nonneg
    positivity, ?_⟩
  intro N _ hN4 grh χ hχ δ hδ hδ20
  have hJ := Jdecay_nonneg
  have hL := log_ge_one hN4
  let W : ℝ → ℝ := fun t => ‖logDerivative χ (line δ t) / (1 + line δ t)‖ ^ 2
  have hlc := logDeriv_line_cont N grh χ hχ hδ
  have hne : ∀ t : ℝ, (1 : ℂ) + line δ t ≠ 0 := fun t =>
    one_add_ne_zero (by rw [line_re]; exact hδ.le)
  have hWc : Continuous W := by
    apply Continuous.pow
    apply Continuous.norm
    apply hlc.div
    · unfold line
      fun_prop
    · exact hne
  obtain ⟨Bq, _, hBq⟩ := logDeriv_quarter N hN4 grh (a := δ) (b := δ) hδ le_rfl
  have hWb := quarter_bound hδ (logDerivative χ) Bq (hBq χ hχ) δ ⟨le_rfl, le_rfl⟩
  have hWint : Integrable W := by
    refine Integrable.mono' (hardy_decay_integrable.const_mul (4 * Bq ^ 2))
      hWc.aestronglyMeasurable (Filter.Eventually.of_forall (fun t => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hWb t
  let k : ℝ → ℝ := Set.indicator (Icc (-(2 / 5 : ℝ)) (2 / 5)) (fun _ => (1 : ℝ))
  have hk : Integrable k :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  have hkint : ∫ x : ℝ, k x = 4 / 5 := by
    simp only [k]
    rw [integral_indicator measurableSet_Icc, setIntegral_const, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hconv := MeasureTheory.integral_convolution (L := ContinuousLinearMap.mul ℝ ℝ)
    (μ := volume) (ν := volume) hWint hk
  rw [hkint] at hconv
  have hcx : ∀ x : ℝ, (MeasureTheory.convolution W k (ContinuousLinearMap.mul ℝ ℝ) volume) x =
      ∫ t in Icc (x - 2 / 5) (x + 2 / 5), W t := by
    intro x
    rw [MeasureTheory.convolution_def, ← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards [] with t
    simp only [ContinuousLinearMap.mul_apply', k, Set.indicator]
    by_cases ht : t ∈ Icc (x - 2 / 5) (x + 2 / 5)
    · have h2 : x - t ∈ Icc (-(2 / 5 : ℝ)) (2 / 5) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [if_pos ht, if_pos h2, mul_one]
    · have h2 : x - t ∉ Icc (-(2 / 5 : ℝ)) (2 / 5) := by
        intro h3
        exact ht ⟨by linarith [h3.2], by linarith [h3.1]⟩
      rw [if_neg ht, if_neg h2, mul_zero]
  have hG : ∀ x : ℝ, (MeasureTheory.convolution W k (ContinuousLinearMap.mul ℝ ℝ) volume) x ≤
      (100 / 9 * Cw * 16129 * Real.log N ^ 2 / δ) * (1 + |x|) ^ (-(3 / 2 : ℝ)) := by
    intro x
    rw [hcx x]
    have hx : 0 < 1 + |x| := by positivity
    have hpt : ∀ t ∈ Icc (x - 2 / 5) (x + 2 / 5),
        W t ≤ (100 / 9) * ((1 + |x|) ^ 2)⁻¹ * ‖logDerivative χ (line δ t)‖ ^ 2 := by
      intro t ht
      have h1 := one_add_line_norm_lower hδ.le t
      have h2 : |x| - 2 / 5 ≤ |t| := by
        have h3 : |x| ≤ |t| + |x - t| := by
          have := abs_add_le t (x - t)
          rwa [add_sub_cancel] at this
        have h4 : |x - t| ≤ 2 / 5 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
        linarith
      have h5 : 3 / 10 * (1 + |x|) ≤ ‖1 + line δ t‖ := by linarith [abs_nonneg x]
      have h6 : 0 < ‖1 + line δ t‖ := lt_of_lt_of_le (by positivity) h5
      have h7 : (3 / 10 * (1 + |x|)) ^ 2 ≤ ‖1 + line δ t‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) h5 2
      simp only [W]
      rw [norm_div, div_pow, div_le_iff₀ (by positivity)]
      have h8 : 0 ≤ ‖logDerivative χ (line δ t)‖ ^ 2 := sq_nonneg _
      have h9 : (100 / 9 : ℝ) * ((1 + |x|) ^ 2)⁻¹ * (3 / 10 * (1 + |x|)) ^ 2 = 1 := by
        field_simp
        ring
      calc ‖logDerivative χ (line δ t)‖ ^ 2
          = (100 / 9 : ℝ) * ((1 + |x|) ^ 2)⁻¹ * (3 / 10 * (1 + |x|)) ^ 2 *
              ‖logDerivative χ (line δ t)‖ ^ 2 := by rw [h9, one_mul]
        _ ≤ (100 / 9 : ℝ) * ((1 + |x|) ^ 2)⁻¹ * ‖1 + line δ t‖ ^ 2 *
              ‖logDerivative χ (line δ t)‖ ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ h8
            apply mul_le_mul_of_nonneg_left h7
            positivity
        _ = _ := by ring
    have hci : IntegrableOn (fun t : ℝ => (100 / 9) * ((1 + |x|) ^ 2)⁻¹ *
        ‖logDerivative χ (line δ t)‖ ^ 2) (Icc (x - 2 / 5) (x + 2 / 5)) :=
      (Continuous.mul continuous_const (hlc.norm.pow 2)).integrableOn_Icc
    have h1 := setIntegral_mono_on hWint.integrableOn hci measurableSet_Icc hpt
    rw [integral_const_mul] at h1
    have h2 := hwin N hN4 grh χ hχ δ hδ hδ20 x
    have h3 := logB_sq_le N hN4 x
    have h4 : 0 ≤ (100 / 9 : ℝ) * ((1 + |x|) ^ 2)⁻¹ := by positivity
    have h5 : ((1 + |x|) ^ 2)⁻¹ * (1 + |x|) ^ (1 / 4 : ℝ) ≤ (1 + |x|) ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast (1 + |x|) 2, ← Real.rpow_neg hx.le, ← Real.rpow_add hx]
      apply Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg x])
      norm_num
    calc ∫ t in Icc (x - 2 / 5) (x + 2 / 5), W t
        ≤ (100 / 9) * ((1 + |x|) ^ 2)⁻¹ *
            ∫ t in Icc (x - 2 / 5) (x + 2 / 5), ‖logDerivative χ (line δ t)‖ ^ 2 := h1
      _ ≤ (100 / 9) * ((1 + |x|) ^ 2)⁻¹ * (Cw * logB N x ^ 2 / δ) :=
          mul_le_mul_of_nonneg_left h2 h4
      _ ≤ (100 / 9) * ((1 + |x|) ^ 2)⁻¹ *
            (Cw * (16129 * Real.log N ^ 2 * (1 + |x|) ^ (1 / 4 : ℝ)) / δ) := by
          apply mul_le_mul_of_nonneg_left _ h4
          apply div_le_div_of_nonneg_right _ hδ.le
          exact mul_le_mul_of_nonneg_left h3 hCw.le
      _ = (100 / 9 * Cw * 16129 * Real.log N ^ 2 / δ) *
            (((1 + |x|) ^ 2)⁻¹ * (1 + |x|) ^ (1 / 4 : ℝ)) := by ring
      _ ≤ (100 / 9 * Cw * 16129 * Real.log N ^ 2 / δ) * (1 + |x|) ^ (-(3 / 2 : ℝ)) := by
          apply mul_le_mul_of_nonneg_left h5
          positivity
  have hmono : ∫ x : ℝ, (MeasureTheory.convolution W k (ContinuousLinearMap.mul ℝ ℝ) volume) x ≤
      (100 / 9 * Cw * 16129 * Real.log N ^ 2 / δ) * Jdecay := by
    rw [Jdecay, ← integral_const_mul]
    apply integral_mono_of_nonneg
    · refine Filter.Eventually.of_forall (fun x => ?_)
      rw [hcx x]
      exact setIntegral_nonneg measurableSet_Icc (fun t _ => sq_nonneg _)
    · exact hardy_decay_integrable.const_mul _
    · exact Filter.Eventually.of_forall hG
  rw [hconv, ContinuousLinearMap.mul_apply'] at hmono
  have hW0 : 0 ≤ ∫ t : ℝ, W t := integral_nonneg (fun t => sq_nonneg _)
  have hfin : ∫ t : ℝ, W t ≤ 5 / 4 * (100 / 9 * Cw * 16129 * Jdecay) * (Real.log N ^ 2 / δ) := by
    have e : (100 / 9 * Cw * 16129 * Real.log N ^ 2 / δ) * Jdecay =
        (100 / 9 * Cw * 16129 * Jdecay) * (Real.log N ^ 2 / δ) := by ring
    rw [e] at hmono
    linarith
  have hpos : 0 ≤ Real.log (N : ℝ) ^ 2 / δ := by positivity
  calc ∫ t : ℝ, W t ≤ 5 / 4 * (100 / 9 * Cw * 16129 * Jdecay) * (Real.log N ^ 2 / δ) := hfin
    _ ≤ (5 / 4 * (100 / 9 * Cw * 16129 * Jdecay) + 1) * (Real.log N ^ 2 / δ) := by nlinarith
    _ = _ := by ring

/-! ### The same function in two Hardy spaces -/

theorem hardyWeight_le {a₁ a₂ b₂ b₁ : ℝ} (ha : a₁ ≤ a₂) (hab : a₂ ≤ b₂) (hb : b₂ ≤ b₁) (τ : ℝ) :
    hardyWeight a₂ b₂ τ ≤ 2 * hardyWeight a₁ b₁ τ := by
  unfold hardyWeight
  have p1 := Real.exp_pos (2 * a₁ * τ)
  have p2 := Real.exp_pos (2 * b₁ * τ)
  rcases le_total 0 τ with h | h
  · have h1 : Real.exp (2 * a₂ * τ) ≤ Real.exp (2 * b₁ * τ) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h2 : Real.exp (2 * b₂ * τ) ≤ Real.exp (2 * b₁ * τ) :=
      Real.exp_le_exp.mpr (by nlinarith)
    linarith
  · have h1 : Real.exp (2 * a₂ * τ) ≤ Real.exp (2 * a₁ * τ) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h2 : Real.exp (2 * b₂ * τ) ≤ Real.exp (2 * a₁ * τ) :=
      Real.exp_le_exp.mpr (by nlinarith)
    linarith

theorem hardyMeasure_le {a₁ a₂ b₂ b₁ : ℝ} (ha : a₁ ≤ a₂) (hab : a₂ ≤ b₂) (hb : b₂ ≤ b₁) :
    hardyMeasure a₂ b₂ ≤ (2 : ENNReal) • hardyMeasure a₁ b₁ := by
  unfold hardyMeasure
  rw [← withDensity_smul' _ _ (by norm_num)]
  apply withDensity_mono
  refine Filter.Eventually.of_forall (fun τ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (hardyWeight_le ha hab hb τ)

theorem hardyMeasure_ac (a b : ℝ) : hardyMeasure a b ≪ (volume : Measure ℝ) :=
  withDensity_absolutelyContinuous _ _

theorem fl_of_ae {a b : ℝ} (φ : HardySpace a b) (g : ℝ → ℂ) (h : (φ : ℝ → ℂ) =ᵐ[volume] g)
    (s : ℂ) : fourierLaplace φ s =
      (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * ∫ τ : ℝ, g τ * Complex.exp (s * τ) := by
  unfold fourierLaplace
  congr 1
  apply integral_congr_ae
  filter_upwards [h] with τ hτ
  rw [hτ]

theorem cross_space {a₁ a₂ b₂ b₁ : ℝ} (ha : a₁ ≤ a₂) (hab : a₂ < b₂) (hb : b₂ ≤ b₁)
    (ψ : HardySpace a₁ b₁) (g : ℝ → ℂ) (hg : MemLp g 2 (hardyMeasure a₂ b₂))
    (h : ∀ s ∈ strip a₂ b₂, fourierLaplace ψ s =
      (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * ∫ τ : ℝ, g τ * Complex.exp (s * τ)) :
    (ψ : ℝ → ℂ) =ᵐ[volume] g := by
  have hm : MemLp (ψ : ℝ → ℂ) 2 (hardyMeasure a₂ b₂) :=
    (Lp.memLp ψ).of_measure_le_smul (by norm_num) (hardyMeasure_le ha hab.le hb)
  have h1 := (volume_absolutelyContinuous_hardyMeasure a₂ b₂).ae_eq hm.coeFn_toLp
  have h2 := (volume_absolutelyContinuous_hardyMeasure a₂ b₂).ae_eq hg.coeFn_toLp
  have heq : hm.toLp (ψ : ℝ → ℂ) = hg.toLp g := by
    apply fourierLaplace_injective_strip hab
    intro s hs
    rw [fl_of_ae _ _ h1 s, fl_of_ae _ _ h2 s]
    exact h s hs
  have h3 : (hm.toLp (ψ : ℝ → ℂ) : ℝ → ℂ) =ᵐ[volume] (hg.toLp g : ℝ → ℂ) := by rw [heq]
  exact h1.symm.trans (h3.trans h2)

/-! ### Step functions -/

def stepF (c : ℕ → ℂ) (τ : ℝ) : ℂ :=
  (Real.exp τ : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊Real.exp (-τ)⌋₊, c n

theorem stepF_measurable (c : ℕ → ℂ) : Measurable (stepF c) := by
  unfold stepF
  apply Measurable.mul
  · exact Complex.measurable_ofReal.comp Real.measurable_exp
  · exact (measurable_from_nat (f := fun k : ℕ => ∑ n ∈ Finset.Icc 1 k, c n)).comp
      (Nat.measurable_floor.comp (Real.measurable_exp.comp measurable_neg))

theorem mem_step {τ : ℝ} {n : ℕ} :
    n ∈ Finset.Icc 1 ⌊Real.exp (-τ)⌋₊ ↔ 1 ≤ n ∧ (n : ℝ) ≤ Real.exp (-τ) := by
  rw [Finset.mem_Icc, Nat.le_floor_iff (Real.exp_pos _).le]

theorem stepF_zero_of_pos (c : ℕ → ℂ) {τ : ℝ} (hτ : 0 < τ) : stepF c τ = 0 := by
  have h : ⌊Real.exp (-τ)⌋₊ = 0 := by
    rw [Nat.floor_eq_zero]
    calc Real.exp (-τ) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  unfold stepF
  rw [h]
  simp

def stepTerm (c : ℕ → ℂ) (s : ℂ) (n : ℕ) (τ : ℝ) : ℂ := by
  classical
  exact if 1 ≤ n ∧ (n : ℝ) ≤ Real.exp (-τ) then c n * Complex.exp ((1 + s) * τ) else 0

theorem stepF_tsum (c : ℕ → ℂ) (s : ℂ) (τ : ℝ) :
    stepF c τ * Complex.exp (s * τ) = ∑' n : ℕ, stepTerm c s n τ := by
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊Real.exp (-τ)⌋₊) (fun n hn => by
    unfold stepTerm
    rw [if_neg (fun h => hn (mem_step.mpr h))])]
  unfold stepF
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n hn
  unfold stepTerm
  rw [if_pos (mem_step.mp hn), add_mul, one_mul, Complex.exp_add, Complex.ofReal_exp]
  ring

theorem stepTerm_eq (c : ℕ → ℂ) (s : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    stepTerm c s n = Set.indicator (Iic (-Real.log n))
      (fun τ : ℝ => c n * Complex.exp ((1 + s) * τ)) := by
  funext τ
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hiff : (n : ℝ) ≤ Real.exp (-τ) ↔ τ ∈ Iic (-Real.log n) := by
    rw [Set.mem_Iic, ← Real.log_le_iff_le_exp hnR]
    constructor <;> intro h <;> linarith
  unfold stepTerm
  by_cases h : (n : ℝ) ≤ Real.exp (-τ)
  · rw [if_pos ⟨hn, h⟩, Set.indicator_of_mem (hiff.mp h)]
  · rw [if_neg (fun h2 => h h2.2), Set.indicator_of_notMem (fun h2 => h (hiff.mpr h2))]

theorem stepTerm_zero (c : ℕ → ℂ) (s : ℂ) : stepTerm c s 0 = fun _ => 0 := by
  funext τ
  unfold stepTerm
  simp

theorem stepTerm_integrable (c : ℕ → ℂ) (s : ℂ) (hs : -1 < s.re) (n : ℕ) :
    Integrable (stepTerm c s n) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · rw [h, stepTerm_zero]
    exact integrable_zero _ _ _
  · rw [stepTerm_eq c s h]
    apply IntegrableOn.integrable_indicator _ measurableSet_Iic
    exact (integrableOn_exp_mul_complex_Iic (a := 1 + s)
      (by simp only [Complex.add_re, Complex.one_re]; linarith) _).const_mul (c n)

theorem stepTerm_integral (c : ℕ → ℂ) (s : ℂ) (hs : -1 < s.re) {n : ℕ} (hn : 1 ≤ n) :
    ∫ τ : ℝ, stepTerm c s n τ = c n * ((n : ℂ) ^ (-(1 + s)) / (1 + s)) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [stepTerm_eq c s hn, integral_indicator measurableSet_Iic, integral_const_mul,
    integral_exp_mul_complex_Iic (by simp only [Complex.add_re, Complex.one_re]; linarith)]
  congr 2
  rw [Complex.cpow_def_of_ne_zero hn0, ← Complex.ofReal_natCast n, ← Complex.ofReal_log hnR.le]
  congr 1
  push_cast
  ring

theorem stepTerm_norm_integral (c : ℕ → ℂ) (s : ℂ) (hs : -1 < s.re) {n : ℕ} (hn : 1 ≤ n) :
    ∫ τ : ℝ, ‖stepTerm c s n τ‖ = ‖c n‖ * ((n : ℝ) ^ (-(1 + s.re)) / (1 + s.re)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (fun τ : ℝ => ‖stepTerm c s n τ‖) = Set.indicator (Iic (-Real.log n))
      (fun τ : ℝ => ‖c n‖ * Real.exp ((1 + s.re) * τ)) := by
    funext τ
    rw [stepTerm_eq c s hn, norm_indicator_eq_indicator_norm]
    congr 1
    funext x
    rw [norm_mul, Complex.norm_exp]
    congr 2
    simp
  rw [h1, integral_indicator measurableSet_Iic, integral_const_mul,
    integral_exp_mul_Iic (by linarith)]
  congr 2
  rw [Real.rpow_def_of_pos hnR]
  congr 1
  ring

theorem stepF_transform (c : ℕ → ℂ) (s : ℂ) (hs : -1 < s.re)
    (hsum : Summable (fun n : ℕ => ‖c n‖ * ((n : ℝ) ^ (-(1 + s.re)) / (1 + s.re)))) :
    ∫ τ : ℝ, stepF c τ * Complex.exp (s * τ) =
      ∑' n : ℕ, (if 1 ≤ n then c n * ((n : ℂ) ^ (-(1 + s)) / (1 + s)) else 0) := by
  simp_rw [stepF_tsum c s]
  have hpos : (0 : ℝ) < 1 + s.re := by linarith
  have hsn : Summable (fun n : ℕ => ∫ τ : ℝ, ‖stepTerm c s n τ‖) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg (fun τ => norm_nonneg _))
      (fun n => ?_) hsum
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, stepTerm_zero]
      simp only [norm_zero, integral_zero]
      positivity
    · rw [stepTerm_norm_integral c s hs h]
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm (stepTerm_integrable c s hs) hsn]
  apply tsum_congr
  intro n
  by_cases hn : 1 ≤ n
  · rw [if_pos hn, stepTerm_integral c s hs hn]
  · have h0 : n = 0 := by omega
    rw [if_neg hn, h0, stepTerm_zero]
    simp

theorem stepF_memLp (c : ℕ → ℂ) (C p a b : ℝ) (hpa : p < a) (hab : a ≤ b)
    (hbound : ∀ τ : ℝ, τ ≤ 0 → ‖stepF c τ‖ ≤ C * Real.exp (-p * τ)) :
    MemLp (stepF c) 2 (hardyMeasure a b) := by
  have hm := (stepF_measurable c).aestronglyMeasurable (μ := hardyMeasure a b)
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  change Integrable (fun τ => ‖stepF c τ‖ ^ 2)
    (volume.withDensity (fun τ => ENNReal.ofReal (hardyWeight a b τ)))
  rw [integrable_withDensity_iff (hardyWeight_continuous a b).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (hardyWeight_pos a b _).le]
  have hdom : Integrable (Set.indicator (Iic (0 : ℝ)) (fun τ : ℝ =>
      C ^ 2 * (Real.exp ((2 * a - 2 * p) * τ) + Real.exp ((2 * b - 2 * p) * τ)))) := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Iic
    exact ((integrableOn_exp_mul_Iic (by linarith) 0).add
      (integrableOn_exp_mul_Iic (by linarith) 0)).const_mul _
  have hmeas : Measurable (fun τ : ℝ => ‖stepF c τ‖ ^ 2 * hardyWeight a b τ) :=
    ((stepF_measurable c).norm.pow_const 2).mul (hardyWeight_continuous a b).measurable
  refine Integrable.mono' hdom hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun τ => ?_))
  have hw := hardyWeight_pos a b τ
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  by_cases hτ : τ ≤ 0
  · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hτ)]
    have h1 := hbound τ hτ
    have h2 : ‖stepF c τ‖ ^ 2 ≤ C ^ 2 * Real.exp (-2 * p * τ) := by
      calc ‖stepF c τ‖ ^ 2 ≤ (C * Real.exp (-p * τ)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = C ^ 2 * Real.exp (-2 * p * τ) := by
            rw [mul_pow, ← Real.exp_nat_mul]
            push_cast
            ring_nf
    unfold hardyWeight
    calc ‖stepF c τ‖ ^ 2 * (Real.exp (2 * a * τ) + Real.exp (2 * b * τ))
        ≤ C ^ 2 * Real.exp (-2 * p * τ) * (Real.exp (2 * a * τ) + Real.exp (2 * b * τ)) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = C ^ 2 * (Real.exp ((2 * a - 2 * p) * τ) + Real.exp ((2 * b - 2 * p) * τ)) := by
          rw [mul_assoc, mul_add, ← Real.exp_add, ← Real.exp_add]
          ring_nf
  · rw [Set.indicator_of_notMem (fun h => hτ (Set.mem_Iic.mp h)),
      stepF_zero_of_pos c (not_le.mp hτ)]
    simp

/-! ### Explicit form of the two Hardy vectors -/

def cpsi (N : ℕ) [NeZero N] (χ : Character N) (n : ℕ) : ℂ :=
  -((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * ((↑(ArithmeticFunction.vonMangoldt n) : ℂ) * χ n) *
    (n : ℂ) ^ (1 / 2 : ℂ)

def ctap (N : ℕ) [NeZero N] (m : ℕ) (χ : Character N) (n : ℕ) : ℂ :=
  cpsi N χ n * (↑(taper (XX N m) n) : ℂ)

def ce (N : ℕ) [NeZero N] (m : ℕ) (χ : Character N) (n : ℕ) : ℂ :=
  cpsi N χ n - ctap N m χ n

theorem cpsi_zero (N : ℕ) [NeZero N] (χ : Character N) : cpsi N χ 0 = 0 := by
  unfold cpsi
  simp

theorem cpsi_norm_le (N : ℕ) [NeZero N] (χ : Character N) (n : ℕ) :
    ‖cpsi N χ n‖ ≤ Real.sqrt (2 * Real.pi) * (n : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · rw [h, cpsi_zero]
    simp
  · have hnR : (1 : ℝ) ≤ n := by exact_mod_cast h
    unfold cpsi
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Complex.norm_natCast_cpow_of_pos h]
    have h1 : ArithmeticFunction.vonMangoldt n ≤ (n : ℝ) :=
      ArithmeticFunction.vonMangoldt_le_log.trans
        ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))
    have h2 : ‖χ (n : ZMod N)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    have h3 : (n : ℝ) ^ ((1 / 2 : ℂ).re) ≤ n := by
      have h4 : ((1 / 2 : ℂ).re) = 1 / 2 := by norm_num
      rw [h4]
      calc (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
        _ = n := Real.rpow_one _
    have h5 : (0 : ℝ) ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    have h6 : 0 ≤ (n : ℝ) ^ ((1 / 2 : ℂ).re) := by positivity
    have h7 : 0 ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_nonneg _
    calc Real.sqrt (2 * Real.pi) * (ArithmeticFunction.vonMangoldt n * ‖χ (n : ZMod N)‖) *
          (n : ℝ) ^ ((1 / 2 : ℂ).re)
        ≤ Real.sqrt (2 * Real.pi) * ((n : ℝ) * 1) * n := by
          apply mul_le_mul _ h3 h6 (by positivity)
          apply mul_le_mul_of_nonneg_left _ h7
          exact mul_le_mul h1 h2 (norm_nonneg _) (by linarith)
      _ = Real.sqrt (2 * Real.pi) * (n : ℝ) ^ 2 := by ring

theorem stepF_cpsi_bound (N : ℕ) [NeZero N] (χ : Character N) (τ : ℝ) (_hτ : τ ≤ 0) :
    ‖stepF (cpsi N χ) τ‖ ≤ Real.sqrt (2 * Real.pi) * Real.exp (-2 * τ) := by
  set x := Real.exp (-τ) with hx
  have hxpos : 0 < x := Real.exp_pos _
  have hsum : ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, cpsi N χ n‖ ≤
      ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, Real.sqrt (2 * Real.pi) * x ^ 2 := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun n hn => ?_))
    have h1 := (mem_step.mp hn).2
    have h2 : (n : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg n) h1 2
    exact (cpsi_norm_le N χ n).trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hsum
  have hfl : ((⌊x⌋₊ + 1 - 1 : ℕ) : ℝ) ≤ x := by
    rw [Nat.add_sub_cancel]
    exact Nat.floor_le hxpos.le
  unfold stepF
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h3 : Real.exp τ * x = 1 := by
    rw [hx, ← Real.exp_add]
    simp
  have h4 : Real.exp (-2 * τ) = x ^ 2 := by
    rw [hx, ← Real.exp_nat_mul]
    push_cast
    ring_nf
  have h5 : 0 ≤ Real.sqrt (2 * Real.pi) * x ^ 2 := by positivity
  calc Real.exp τ * ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, cpsi N χ n‖
      ≤ Real.exp τ * (((⌊x⌋₊ + 1 - 1 : ℕ) : ℝ) * (Real.sqrt (2 * Real.pi) * x ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
    _ ≤ Real.exp τ * (x * (Real.sqrt (2 * Real.pi) * x ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_right hfl h5
    _ = (Real.exp τ * x) * (Real.sqrt (2 * Real.pi) * x ^ 2) := by ring
    _ = Real.sqrt (2 * Real.pi) * Real.exp (-2 * τ) := by rw [h3, h4, one_mul]

theorem sqrt2pi_ne : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ≠ 0 := by
  have h := (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)).ne'
  exact_mod_cast h

theorem cpsi_term (N : ℕ) [NeZero N] (χ : Character N) (s : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * (cpsi N χ n * ((n : ℂ) ^ (-(1 + s)) / (1 + s))) =
      -((↑(ArithmeticFunction.vonMangoldt n) : ℂ) * χ n / (n : ℂ) ^ (1 / 2 + s)) / (1 + s) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have h1 : (n : ℂ) ^ (1 / 2 : ℂ) * (n : ℂ) ^ (-(1 + s)) = ((n : ℂ) ^ (1 / 2 + s))⁻¹ := by
    rw [← Complex.cpow_add _ _ hn0, ← Complex.cpow_neg]
    congr 1
    ring
  have h2 := sqrt2pi_ne
  unfold cpsi
  calc (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * (-((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        ((↑(ArithmeticFunction.vonMangoldt n) : ℂ) * χ n) * (n : ℂ) ^ (1 / 2 : ℂ) *
        ((n : ℂ) ^ (-(1 + s)) / (1 + s)))
      = -(((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) *
        ((↑(ArithmeticFunction.vonMangoldt n) : ℂ) * χ n) *
        ((n : ℂ) ^ (1 / 2 : ℂ) * (n : ℂ) ^ (-(1 + s))) / (1 + s) := by ring
    _ = _ := by
      rw [inv_mul_cancel₀ h2, h1]
      ring

theorem psi_transform (N : ℕ) [NeZero N] (χ : Character N) (s : ℂ) (hs : 3 < s.re) :
    (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * ∫ τ : ℝ, stepF (cpsi N χ) τ * Complex.exp (s * τ) =
      logDerivative χ s / (1 + s) := by
  have hpos : (0 : ℝ) < 1 + s.re := by linarith
  have hsum : Summable (fun n : ℕ => ‖cpsi N χ n‖ * ((n : ℝ) ^ (-(1 + s.re)) / (1 + s.re))) := by
    have h2 : Summable (fun n : ℕ => Real.sqrt (2 * Real.pi) * (1 / (n : ℝ) ^ 2)) :=
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left _
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h2
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, cpsi_zero]
      simp
    · have hnR : (1 : ℝ) ≤ n := by exact_mod_cast h
      have h3 := cpsi_norm_le N χ n
      have h4 : (n : ℝ) ^ (-(1 + s.re)) ≤ (n : ℝ) ^ (-(4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hnR (by linarith)
      have h5 : (n : ℝ) ^ (-(4 : ℝ)) = 1 / (n : ℝ) ^ 4 := by
        rw [Real.rpow_neg (by linarith), one_div]
        norm_cast
      have h6 : (n : ℝ) ^ (-(1 + s.re)) / (1 + s.re) ≤ 1 / (n : ℝ) ^ 4 := by
        rw [← h5]
        calc (n : ℝ) ^ (-(1 + s.re)) / (1 + s.re) ≤ (n : ℝ) ^ (-(1 + s.re)) / 1 :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
          _ = (n : ℝ) ^ (-(1 + s.re)) := div_one _
          _ ≤ _ := h4
      have h7 : 0 ≤ (n : ℝ) ^ (-(1 + s.re)) / (1 + s.re) := by positivity
      calc ‖cpsi N χ n‖ * ((n : ℝ) ^ (-(1 + s.re)) / (1 + s.re))
          ≤ Real.sqrt (2 * Real.pi) * (n : ℝ) ^ 2 * (1 / (n : ℝ) ^ 4) :=
            mul_le_mul h3 h6 h7 (by positivity)
        _ = Real.sqrt (2 * Real.pi) * (1 / (n : ℝ) ^ 2) := by
            field_simp
  rw [stepF_transform (cpsi N χ) s (by linarith) hsum, ← tsum_mul_left,
    logDerivative_eq_neg_tsum χ (by linarith : 1 / 2 < s.re), neg_div, ← tsum_div_const,
    ← tsum_neg]
  apply tsum_congr
  intro n
  by_cases hn : 1 ≤ n
  · rw [if_pos hn, cpsi_term N χ s hn, neg_div]
  · have h0 : n = 0 := by omega
    rw [if_neg hn, h0]
    simp [mangoldt]

theorem ctap_zero_of (N : ℕ) [NeZero N] (m : ℕ) (hN : 2 ≤ N) (hm : 1 ≤ m) (χ : Character N)
    {n : ℕ} (hn : n ∉ Finset.Icc 1 ⌊XX N m⌋₊) : ctap N m χ n = 0 := by
  rw [Finset.mem_Icc, not_and_or] at hn
  rcases hn with h | h
  · have h0 : n = 0 := by omega
    unfold ctap
    rw [h0, cpsi_zero, zero_mul]
  · have hgt : XX N m < (n : ℝ) := Nat.lt_of_floor_lt (not_le.mp h)
    unfold ctap
    rw [taper_of_gt (XX_gt_one hN hm) hgt]
    simp

theorem tap_fun (N : ℕ) [NeZero N] (m : ℕ) (hN : 2 ≤ N) (hm : 1 ≤ m) (χ : Character N) (s : ℂ) :
    (fun τ : ℝ => stepF (ctap N m χ) τ * Complex.exp (s * τ)) =
      fun τ : ℝ => ∑ n ∈ Finset.Icc 1 ⌊XX N m⌋₊, stepTerm (ctap N m χ) s n τ := by
  funext τ
  rw [stepF_tsum]
  apply tsum_eq_sum
  intro n hn
  unfold stepTerm
  rw [ctap_zero_of N m hN hm χ hn]
  simp

theorem tap_transform (N : ℕ) [NeZero N] (m : ℕ) (hN : 2 ≤ N) (hm : 1 ≤ m) (χ : Character N)
    (s : ℂ) (hs : -1 < s.re) :
    Integrable (fun τ : ℝ => stepF (ctap N m χ) τ * Complex.exp (s * τ)) ∧
    (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * ∫ τ : ℝ, stepF (ctap N m χ) τ * Complex.exp (s * τ) =
      -(gramColumn N m χ s / (1 + s)) := by
  have hint : ∀ n ∈ Finset.Icc 1 ⌊XX N m⌋₊, Integrable (stepTerm (ctap N m χ) s n) :=
    fun n _ => stepTerm_integrable _ s hs n
  constructor
  · rw [tap_fun N m hN hm χ s]
    exact integrable_finsetSum _ hint
  · rw [tap_fun N m hN hm χ s, integral_finsetSum _ hint, Finset.mul_sum]
    unfold gramColumn
    rw [Finset.sum_div, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have h1 := cpsi_term N χ s hn1
    rw [stepTerm_integral _ s hs hn1]
    unfold ctap
    calc (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * (cpsi N χ n * (↑(taper (XX N m) n) : ℂ) *
          ((n : ℂ) ^ (-(1 + s)) / (1 + s)))
        = (↑(taper (XX N m) n) : ℂ) * ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
            (cpsi N χ n * ((n : ℂ) ^ (-(1 + s)) / (1 + s)))) := by ring
      _ = _ := by
        rw [h1, Complex.cpow_neg]
        ring

theorem tap_memLp (N : ℕ) [NeZero N] (m : ℕ) (hN : 2 ≤ N) (hm : 1 ≤ m) (χ : Character N)
    {a b : ℝ} (ha : -1 < a) (hab : a ≤ b) : MemLp (stepF (ctap N m χ)) 2 (hardyMeasure a b) := by
  have hsm : Summable (fun n : ℕ => ‖ctap N m χ n‖) :=
    summable_of_ne_finset_zero (s := Finset.Icc 1 ⌊XX N m⌋₊)
      (fun n hn => by rw [ctap_zero_of N m hN hm χ hn, norm_zero])
  apply stepF_memLp (ctap N m χ) (∑' n : ℕ, ‖ctap N m χ n‖) (-1) a b ha hab
  intro τ _
  unfold stepF
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h1 : ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp (-τ)⌋₊, ctap N m χ n‖ ≤ ∑' n : ℕ, ‖ctap N m χ n‖ :=
    (norm_sum_le _ _).trans (hsm.sum_le_tsum _ (fun n _ => norm_nonneg _))
  have h2 : Real.exp (-(-1) * τ) = Real.exp τ := by
    congr 1
    ring
  rw [h2, mul_comm]
  exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

theorem stepF_sub (N : ℕ) [NeZero N] (m : ℕ) (χ : Character N) (τ : ℝ) :
    stepF (ce N m χ) τ = stepF (cpsi N χ) τ - stepF (ctap N m χ) τ := by
  unfold stepF ce
  rw [Finset.sum_sub_distrib, mul_sub]

theorem ident (N : ℕ) [NeZero N] (big : Real.exp 10 < (N : ℝ)) (grh : GRH N) (m : ℕ)
    (hm : 1 ≤ m) (χ : Character N) (hχ : χ ≠ 1) (e : HardySpace (alpha N) beta)
    (he : ∀ s ∈ strip (alpha N) beta,
      fourierLaplace e s = (logDerivative χ s + gramColumn N m χ s) / (1 + s)) :
    (‖e‖ ^ 2 = ∫ τ : ℝ, ‖stepF (ce N m χ) τ‖ ^ 2 * hardyWeight (alpha N) beta τ) ∧
    Integrable (fun τ : ℝ => ‖stepF (cpsi N χ) τ‖ ^ 2 * hardyWeight (alpha N / m) 4 τ) ∧
    (∫ τ : ℝ, ‖stepF (cpsi N χ) τ‖ ^ 2 * hardyWeight (alpha N / m) 4 τ) =
      (∫ t : ℝ, ‖logDerivative χ (line (alpha N / m) t) / (1 + line (alpha N / m) t)‖ ^ 2) +
        ∫ t : ℝ, ‖logDerivative χ (line 4 t) / (1 + line 4 t)‖ ^ 2 := by
  have hN4 := (large_parameters big).1
  have hN2 : 2 ≤ N := by omega
  have ha0 := large_alpha_pos big
  have ha := (large_parameters big).2.2
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have ha'0 : 0 < alpha N / m := by positivity
  have ha'le : alpha N / m ≤ alpha N := div_le_self ha0.le hmR
  have hb4 : beta ≤ 4 := by
    unfold beta
    norm_num
  have hb1 : beta ≤ 1 := by
    unfold beta
    norm_num
  have ha'4 : alpha N / m < 4 := by
    have : alpha N < 4 := lt_of_lt_of_le ha hb4
    linarith
  obtain ⟨Bq, _, hBq⟩ := logDeriv_quarter N hN4 grh (a := alpha N / m) (b := 4) ha'0 ha'4.le
  have hspec := colvec_spec ha'0 ha'4 (logDerivative χ) (logDeriv_diffOn N grh χ hχ) Bq
    (hBq χ hχ)
  set ψ := colvec (alpha N / m) 4 (logDerivative χ) with hψdef
  have hC1 : (ψ : ℝ → ℂ) =ᵐ[volume] stepF (cpsi N χ) := by
    apply cross_space (a₂ := 3) (b₂ := 4) (by linarith [ha, hb1, ha'le]) (by norm_num) le_rfl ψ
    · exact stepF_memLp (cpsi N χ) (Real.sqrt (2 * Real.pi)) 2 3 4 (by norm_num) (by norm_num)
        (fun τ hτ => by
          have := stepF_cpsi_bound N χ τ hτ
          simpa using this)
    · intro s hs
      rw [psi_transform N χ s hs.1]
      exact hspec.1 s ⟨by linarith [hs.1, ha, hb1, ha'le], hs.2⟩
  have hψint := hardySpace_integrable_weighted_sq ψ
  have hcongr : (fun τ : ℝ => ‖ψ τ‖ ^ 2 * hardyWeight (alpha N / m) 4 τ) =ᵐ[volume]
      fun τ : ℝ => ‖stepF (cpsi N χ) τ‖ ^ 2 * hardyWeight (alpha N / m) 4 τ := by
    filter_upwards [hC1] with τ hτ
    rw [hτ]
  refine ⟨?_, hψint.congr hcongr, ?_⟩
  · have hmemψ : MemLp (stepF (cpsi N χ)) 2 (hardyMeasure (alpha N) beta) := by
      have h1 : MemLp (ψ : ℝ → ℂ) 2 (hardyMeasure (alpha N) beta) :=
        (Lp.memLp ψ).of_measure_le_smul (by norm_num) (hardyMeasure_le ha'le ha.le hb4)
      exact h1.ae_eq ((hardyMeasure_ac (alpha N) beta).ae_eq hC1)
    have hmem : MemLp (stepF (ce N m χ)) 2 (hardyMeasure (alpha N) beta) := by
      have h2 := hmemψ.sub (tap_memLp N m hN2 hm χ (a := alpha N) (b := beta) (by linarith) ha.le)
      refine h2.ae_eq (Filter.Eventually.of_forall (fun τ => ?_))
      simp only [Pi.sub_apply]
      rw [stepF_sub]
    have hC2 : (e : ℝ → ℂ) =ᵐ[volume] stepF (ce N m χ) := by
      apply cross_space le_rfl ha le_rfl e _ hmem
      intro s hs
      have hs' : s ∈ strip (alpha N / m) 4 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hi1 : Integrable (fun τ : ℝ => stepF (cpsi N χ) τ * Complex.exp (s * τ)) := by
        refine (fourierLaplace_integrable ψ hs').congr ?_
        filter_upwards [hC1] with τ hτ
        rw [hτ]
      obtain ⟨hi2, ht2⟩ := tap_transform N m hN2 hm χ s (by linarith [hs.1])
      have hfl : fourierLaplace ψ s = (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
          ∫ τ : ℝ, stepF (cpsi N χ) τ * Complex.exp (s * τ) := fl_of_ae ψ _ hC1 s
      have hsplit : (fun τ : ℝ => stepF (ce N m χ) τ * Complex.exp (s * τ)) =
          fun τ : ℝ => stepF (cpsi N χ) τ * Complex.exp (s * τ) -
            stepF (ctap N m χ) τ * Complex.exp (s * τ) := by
        funext τ
        rw [stepF_sub, sub_mul]
      rw [he s hs, hsplit, integral_sub hi1 hi2, mul_sub, ← hfl, hspec.1 s hs', ht2]
      ring
    rw [hardySpace_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [hC2] with τ hτ
    rw [hτ]
  · rw [← integral_congr_ae hcongr, ← hardySpace_norm_sq_integral, hspec.2]

/-! ### The taper as an average of sharp cutoffs -/

theorem vol_low {LX t : ℝ} (hL : 0 < LX) (ht : t < -(2 * LX)) :
    ∫ θ in Icc (-(2 * LX)) (-LX), (Ioi t).indicator (fun _ => (1 : ℝ)) θ = LX := by
  rw [setIntegral_indicator measurableSet_Ioi]
  have h : Icc (-(2 * LX)) (-LX) ∩ Ioi t = Icc (-(2 * LX)) (-LX) := by
    ext θ
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioi]
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, by linarith [h.1]⟩
  rw [h, setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
  simp only [smul_eq_mul]
  ring

theorem vol_mid {LX t : ℝ} (ht1 : -(2 * LX) ≤ t) (ht2 : t ≤ -LX) :
    ∫ θ in Icc (-(2 * LX)) (-LX), (Ioi t).indicator (fun _ => (1 : ℝ)) θ = -LX - t := by
  rw [setIntegral_indicator measurableSet_Ioi]
  have h : Icc (-(2 * LX)) (-LX) ∩ Ioi t = Ioc t (-LX) := by
    ext θ
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioi, Set.mem_Ioc]
    constructor
    · exact fun h => ⟨h.2, h.1.2⟩
    · exact fun h => ⟨⟨by linarith [h.1], h.2⟩, h.1⟩
  rw [h, setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
  simp only [smul_eq_mul, mul_one]

theorem vol_high {LX t : ℝ} (ht : -LX ≤ t) :
    ∫ θ in Icc (-(2 * LX)) (-LX), (Ioi t).indicator (fun _ => (1 : ℝ)) θ = 0 := by
  rw [setIntegral_indicator measurableSet_Ioi]
  have h : Icc (-(2 * LX)) (-LX) ∩ Ioi t = ∅ := by
    ext θ
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false]
    intro h
    linarith [h.1.2, h.2]
  rw [h]
  simp

def lam (LX τ : ℝ) : ℝ :=
  (1 / LX) * ∫ θ in Icc (-(2 * LX)) (-LX), (Ioi τ).indicator (fun _ => (1 : ℝ)) θ

theorem lam_zero {LX τ : ℝ} (hτ : -LX ≤ τ) : lam LX τ = 0 := by
  unfold lam
  rw [vol_high hτ, mul_zero]

theorem lam_bounds {LX τ : ℝ} (hL : 0 < LX) (hτ : τ ≤ -LX) :
    0 ≤ lam LX τ ∧ lam LX τ ≤ (-LX - τ) / LX := by
  unfold lam
  rcases lt_or_ge τ (-(2 * LX)) with h | h
  · rw [vol_low hL h]
    constructor
    · positivity
    · rw [le_div_iff₀ hL]
      have : 1 / LX * LX = 1 := by field_simp
      nlinarith
  · rw [vol_mid h hτ]
    constructor
    · have : 0 ≤ -LX - τ := by linarith
      positivity
    · exact le_of_eq (by ring)

theorem XX_log {N m : ℕ} (hN : 2 ≤ N) :
    Real.log (Real.sqrt (XX N m)) = m * Real.log N ∧ Real.log (XX N m) = 2 * (m * Real.log N) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  constructor
  · rw [XX_sqrt, Real.log_pow]
  · unfold XX
    rw [Real.log_pow, Real.log_pow]
    push_cast
    ring

theorem taper_lam {N m : ℕ} (hN : 2 ≤ N) (hm : 1 ≤ m) {n : ℕ} (hn : 1 ≤ n) :
    1 - taper (XX N m) n = lam (m * Real.log N) (-Real.log n) := by
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hL : 0 < (m : ℝ) * Real.log N := by positivity
  obtain ⟨hs, hx⟩ := XX_log (N := N) (m := m) hN
  have hX1 := XX_gt_one hN hm
  have hXpos : 0 < XX N m := by linarith
  have hsqpos : 0 < Real.sqrt (XX N m) := Real.sqrt_pos.mpr hXpos
  by_cases h1 : (n : ℝ) ≤ Real.sqrt (XX N m)
  · rw [taper_of_le h1, sub_self]
    have h2 : Real.log n ≤ m * Real.log N := by
      rw [← hs]
      exact Real.log_le_log hnR h1
    rw [lam_zero (by linarith)]
  · by_cases h2 : (n : ℝ) ≤ XX N m
    · have h3 : m * Real.log N < Real.log n := by
        rw [← hs]
        exact Real.log_lt_log hsqpos (not_le.mp h1)
      have h4 : Real.log n ≤ 2 * (m * Real.log N) := by
        rw [← hx]
        exact Real.log_le_log hnR h2
      have ht : taper (XX N m) n = Real.log (XX N m / n) / Real.log (Real.sqrt (XX N m)) := by
        unfold taper
        rw [if_neg h1, if_pos h2]
      rw [ht, Real.log_div hXpos.ne' hnR.ne', hs, hx]
      unfold lam
      rw [vol_mid (by linarith) (by linarith)]
      field_simp
      ring
    · have h3 : 2 * (m * Real.log N) < Real.log n := by
        rw [← hx]
        exact Real.log_lt_log hXpos (not_le.mp h2)
      rw [taper_of_gt hX1 (not_le.mp h2), sub_zero]
      unfold lam
      rw [vol_low hL (by linarith)]
      field_simp

/-! ### Decomposition of the tapered step function -/

def T2 (c : ℕ → ℂ) (LX τ : ℝ) : ℂ :=
  ((1 / LX : ℝ) : ℂ) * ∫ θ in Icc (-(2 * LX)) (-LX),
    (Ioi τ).indicator (fun θ : ℝ => (Real.exp (τ - θ) : ℂ) * stepF c θ) θ

theorem T2_zero (c : ℕ → ℂ) {LX τ : ℝ} (hτ : -LX ≤ τ) : T2 c LX τ = 0 := by
  unfold T2
  rw [setIntegral_indicator measurableSet_Ioi]
  have h : Icc (-(2 * LX)) (-LX) ∩ Ioi τ = ∅ := by
    ext θ
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false]
    intro h
    linarith [h.1.2, h.2]
  rw [h]
  simp

theorem psum_cut (c : ℕ → ℂ) (τ θ : ℝ) :
    (Real.exp τ : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊Real.exp (-τ)⌋₊,
        c n * (((Ioi (-Real.log n)).indicator (fun _ => (1 : ℝ)) θ : ℝ) : ℂ) =
      (Ioi τ).indicator (fun θ : ℝ => stepF c τ - (Real.exp (τ - θ) : ℂ) * stepF c θ) θ := by
  classical
  have hterm : ∀ n ∈ Finset.Icc 1 ⌊Real.exp (-τ)⌋₊,
      c n * (((Ioi (-Real.log n)).indicator (fun _ => (1 : ℝ)) θ : ℝ) : ℂ) =
        c n - (if n ∈ Finset.Icc 1 ⌊Real.exp (-θ)⌋₊ then c n else 0) := by
    intro n hn
    have hn1 := (mem_step.mp hn).1
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
    have hiff : n ∈ Finset.Icc 1 ⌊Real.exp (-θ)⌋₊ ↔ ¬ (θ ∈ Ioi (-Real.log n)) := by
      rw [mem_step, Set.mem_Ioi, not_lt, ← Real.log_le_iff_le_exp hnR]
      constructor
      · intro h
        linarith [h.2]
      · intro h
        exact ⟨hn1, by linarith⟩
    by_cases hθ : θ ∈ Ioi (-Real.log n)
    · rw [Set.indicator_of_mem hθ, if_neg (fun h => (hiff.mp h) hθ)]
      simp
    · rw [Set.indicator_of_notMem hθ, if_pos (hiff.mpr hθ)]
      simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_ite_mem]
  by_cases hτθ : θ ∈ Ioi τ
  · rw [Set.indicator_of_mem hτθ]
    have hsub : Finset.Icc 1 ⌊Real.exp (-τ)⌋₊ ∩ Finset.Icc 1 ⌊Real.exp (-θ)⌋₊ =
        Finset.Icc 1 ⌊Real.exp (-θ)⌋₊ := by
      apply Finset.inter_eq_right.mpr
      intro n hn
      rw [mem_step] at hn ⊢
      refine ⟨hn.1, hn.2.trans (Real.exp_le_exp.mpr ?_)⟩
      have := Set.mem_Ioi.mp hτθ
      linarith
    rw [hsub]
    unfold stepF
    have he : (Real.exp τ : ℂ) = (Real.exp (τ - θ) : ℂ) * (Real.exp θ : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      congr 2
      ring
    rw [mul_sub]
    congr 1
    rw [he]
    ring
  · rw [Set.indicator_of_notMem hτθ]
    have hsub : Finset.Icc 1 ⌊Real.exp (-τ)⌋₊ ∩ Finset.Icc 1 ⌊Real.exp (-θ)⌋₊ =
        Finset.Icc 1 ⌊Real.exp (-τ)⌋₊ := by
      apply Finset.inter_eq_left.mpr
      intro n hn
      rw [mem_step] at hn ⊢
      refine ⟨hn.1, hn.2.trans (Real.exp_le_exp.mpr ?_)⟩
      have := not_lt.mp (fun h => hτθ (Set.mem_Ioi.mpr h))
      linarith
    rw [hsub, sub_self, mul_zero]

theorem bdd_intC {f : ℝ → ℂ} (hf : Measurable f) {a b M : ℝ}
    (hM : ∀ θ ∈ Icc a b, ‖f θ‖ ≤ M) : IntegrableOn f (Icc a b) :=
  Integrable.of_bound hf.aestronglyMeasurable M
    ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hM))

theorem bdd_intR {f : ℝ → ℝ} (hf : Measurable f) {a b M : ℝ}
    (hM : ∀ θ ∈ Icc a b, ‖f θ‖ ≤ M) : IntegrableOn f (Icc a b) :=
  Integrable.of_bound hf.aestronglyMeasurable M
    ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hM))

theorem cs_const {a b : ℝ} (hab : a ≤ b) (v : ℝ → ℝ) (hv : IntegrableOn v (Icc a b))
    (hv2 : IntegrableOn (fun θ => v θ ^ 2) (Icc a b)) :
    (∫ θ in Icc a b, v θ) ^ 2 ≤ (b - a) * ∫ θ in Icc a b, v θ ^ 2 := by
  have h : ∀ x : ℝ, 0 ≤ (b - a) * (x * x) + (-2 * ∫ θ in Icc a b, v θ) * x +
      ∫ θ in Icc a b, v θ ^ 2 := by
    intro x
    have h1 : 0 ≤ ∫ θ in Icc a b, (v θ - x) ^ 2 := integral_nonneg (fun θ => sq_nonneg _)
    have h2 : (fun θ => (v θ - x) ^ 2) = fun θ => v θ ^ 2 - (2 * x) * v θ + x ^ 2 := by
      funext θ
      ring
    have hi2 : IntegrableOn (fun θ => (2 * x) * v θ) (Icc a b) := hv.const_mul _
    have hi1 : IntegrableOn (fun θ => v θ ^ 2 - (2 * x) * v θ) (Icc a b) := hv2.sub hi2
    have hi3 : IntegrableOn (fun _ : ℝ => x ^ 2) (Icc a b) := integrableOn_const (by simp)
    rw [h2, integral_add hi1 hi3, integral_sub hv2 hi2, integral_const_mul, setIntegral_const,
      Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at h1
    simp only [smul_eq_mul] at h1
    nlinarith
  have hd := discrim_le_zero h
  unfold discrim at hd
  nlinarith

theorem stepF_S_bound (N : ℕ) [NeZero N] (χ : Character N) {LX : ℝ} (hL : 0 < LX) :
    ∀ θ ∈ Icc (-(2 * LX)) (-LX),
      ‖stepF (cpsi N χ) θ‖ ≤ Real.sqrt (2 * Real.pi) * Real.exp (4 * LX) := by
  intro θ hθ
  refine (stepF_cpsi_bound N χ θ (by linarith [hθ.2])).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  exact Real.exp_le_exp.mpr (by linarith [hθ.1])

theorem T2_integrand_int (N : ℕ) [NeZero N] (χ : Character N) {LX : ℝ} (hL : 0 < LX) (τ : ℝ) :
    IntegrableOn (fun θ : ℝ => (Ioi τ).indicator
      (fun θ : ℝ => (Real.exp (τ - θ) : ℂ) * stepF (cpsi N χ) θ) θ) (Icc (-(2 * LX)) (-LX)) := by
  have hmeas : Measurable (fun θ : ℝ => (Ioi τ).indicator
      (fun θ : ℝ => (Real.exp (τ - θ) : ℂ) * stepF (cpsi N χ) θ) θ) := by
    apply Measurable.indicator _ measurableSet_Ioi
    apply Measurable.mul _ (stepF_measurable _)
    exact Complex.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.sub measurable_id))
  apply bdd_intC hmeas (M := Real.sqrt (2 * Real.pi) * Real.exp (4 * LX))
  intro θ hθ
  by_cases h : θ ∈ Ioi τ
  · rw [Set.indicator_of_mem h, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (τ - θ) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith [Set.mem_Ioi.mp h])
    have h2 := stepF_S_bound N χ hL θ hθ
    calc Real.exp (τ - θ) * ‖stepF (cpsi N χ) θ‖ ≤ 1 * ‖stepF (cpsi N χ) θ‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact h2
  · rw [Set.indicator_of_notMem h, norm_zero]
    positivity

theorem decomp (N : ℕ) [NeZero N] (m : ℕ) (hN : 2 ≤ N) (hm : 1 ≤ m) (χ : Character N) (τ : ℝ) :
    stepF (ce N m χ) τ = ((lam (m * Real.log N) τ : ℝ) : ℂ) * stepF (cpsi N χ) τ -
      T2 (cpsi N χ) (m * Real.log N) τ := by
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set LX : ℝ := m * Real.log N with hLX
  have hL : 0 < LX := by positivity
  have hindint : ∀ t : ℝ, IntegrableOn (fun θ : ℝ =>
      (((Ioi t).indicator (fun _ => (1 : ℝ)) θ : ℝ) : ℂ)) (Icc (-(2 * LX)) (-LX)) := by
    intro t
    have h1 : IntegrableOn (fun θ : ℝ => (Ioi t).indicator (fun _ => (1 : ℝ)) θ)
        (Icc (-(2 * LX)) (-LX)) :=
      (integrableOn_const (by simp)).indicator measurableSet_Ioi
    exact h1.ofReal
  have hA : stepF (ce N m χ) τ = (Real.exp τ : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊Real.exp (-τ)⌋₊,
      cpsi N χ n * (((1 / LX : ℝ) : ℂ) * ∫ θ in Icc (-(2 * LX)) (-LX),
        (((Ioi (-Real.log n)).indicator (fun _ => (1 : ℝ)) θ : ℝ) : ℂ)) := by
    unfold stepF
    congr 1
    apply Finset.sum_congr rfl
    intro n hn
    have hn1 := (mem_step.mp hn).1
    have h1 := taper_lam (N := N) (m := m) hN hm hn1
    rw [integral_complex_ofReal, ← Complex.ofReal_mul]
    have h2 : (1 / LX) * ∫ θ in Icc (-(2 * LX)) (-LX),
        (Ioi (-Real.log n)).indicator (fun _ => (1 : ℝ)) θ = 1 - taper (XX N m) n := by
      rw [h1]
      rfl
    rw [h2]
    unfold ce ctap
    push_cast
    ring
  have hB : (Real.exp τ : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊Real.exp (-τ)⌋₊,
      cpsi N χ n * (((1 / LX : ℝ) : ℂ) * ∫ θ in Icc (-(2 * LX)) (-LX),
        (((Ioi (-Real.log n)).indicator (fun _ => (1 : ℝ)) θ : ℝ) : ℂ)) =
      ((1 / LX : ℝ) : ℂ) * ∫ θ in Icc (-(2 * LX)) (-LX),
        (Real.exp τ : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊Real.exp (-τ)⌋₊,
          cpsi N χ n * (((Ioi (-Real.log n)).indicator (fun _ => (1 : ℝ)) θ : ℝ) : ℂ) := by
    rw [integral_const_mul, integral_finsetSum _ (fun n _ => (hindint _).const_mul _)]
    simp_rw [integral_const_mul]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    ring
  have hC : (fun θ : ℝ => (Real.exp τ : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊Real.exp (-τ)⌋₊,
      cpsi N χ n * (((Ioi (-Real.log n)).indicator (fun _ => (1 : ℝ)) θ : ℝ) : ℂ)) =
      fun θ : ℝ => stepF (cpsi N χ) τ * (((Ioi τ).indicator (fun _ => (1 : ℝ)) θ : ℝ) : ℂ) -
        (Ioi τ).indicator (fun θ : ℝ => (Real.exp (τ - θ) : ℂ) * stepF (cpsi N χ) θ) θ := by
    funext θ
    rw [psum_cut]
    by_cases h : θ ∈ Ioi τ
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, Set.indicator_of_mem h]
      simp
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, Set.indicator_of_notMem h]
      simp
  rw [hA, hB, hC, integral_sub ((hindint τ).const_mul _) (T2_integrand_int N χ hL τ),
    integral_const_mul, integral_complex_ofReal]
  unfold lam T2
  push_cast
  ring

theorem T2_bound (N : ℕ) [NeZero N] (χ : Character N) (m : ℕ) (hN : 2 ≤ N) (hm : 1 ≤ m)
    (a' : ℝ) (ha' : a' * (m * Real.log N) = 1) (Ipsi : ℝ)
    (hI : ∫ θ in Icc (-(2 * (m * Real.log N))) (-(m * Real.log N)),
      (‖stepF (cpsi N χ) θ‖ * Real.exp (a' * θ)) ^ 2 ≤ Ipsi) (τ : ℝ) :
    ‖T2 (cpsi N χ) (m * Real.log N) τ‖ ^ 2 ≤ Real.exp 4 / (m * Real.log N) * Ipsi := by
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set LX : ℝ := m * Real.log N with hLX
  have hL : 0 < LX := by positivity
  have ha'pos : 0 < a' := by
    by_contra hc
    have : a' * LX ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hc) hL.le
    linarith
  let v : ℝ → ℝ := fun θ => ‖stepF (cpsi N χ) θ‖ * Real.exp (a' * θ)
  have hvmeas : Measurable v :=
    (stepF_measurable _).norm.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id))
  have hvb : ∀ θ ∈ Icc (-(2 * LX)) (-LX), ‖v θ‖ ≤ Real.sqrt (2 * Real.pi) * Real.exp (4 * LX) := by
    intro θ hθ
    have h1 := stepF_S_bound N χ hL θ hθ
    have h2 : Real.exp (a' * θ) ≤ 1 := by
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      have : θ ≤ 0 := by linarith [hθ.2]
      exact mul_nonpos_of_nonneg_of_nonpos ha'pos.le this
    simp only [v]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ‖stepF (cpsi N χ) θ‖ * Real.exp (a' * θ) ≤ ‖stepF (cpsi N χ) θ‖ * 1 :=
          mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact h1
  have hvint : IntegrableOn v (Icc (-(2 * LX)) (-LX)) := bdd_intR hvmeas hvb
  have hv2int : IntegrableOn (fun θ => v θ ^ 2) (Icc (-(2 * LX)) (-LX)) := by
    apply bdd_intR (hvmeas.pow_const 2) (M := (Real.sqrt (2 * Real.pi) * Real.exp (4 * LX)) ^ 2)
    intro θ hθ
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hvb θ hθ) 2
  have hcs := cs_const (by linarith : -(2 * LX) ≤ -LX) v hvint hv2int
  have hstep : ‖T2 (cpsi N χ) LX τ‖ ≤
      (1 / LX) * (Real.exp 2 * ∫ θ in Icc (-(2 * LX)) (-LX), v θ) := by
    unfold T2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall (fun θ => norm_nonneg _)
    · exact hvint.const_mul _
    · refine (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall (fun θ hθ => ?_))
      have h3 : 1 ≤ Real.exp 2 * Real.exp (a' * θ) := by
        rw [← Real.exp_add, ← Real.exp_zero]
        apply Real.exp_le_exp.mpr
        have : a' * θ ≥ a' * (-(2 * LX)) := mul_le_mul_of_nonneg_left hθ.1 ha'pos.le
        nlinarith
      beta_reduce
      by_cases h : θ ∈ Ioi τ
      · rw [Set.indicator_of_mem h, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _)]
        have h1 : Real.exp (τ - θ) ≤ 1 := by
          rw [← Real.exp_zero]
          exact Real.exp_le_exp.mpr (by linarith [Set.mem_Ioi.mp h])
        simp only [v]
        have hn := norm_nonneg (stepF (cpsi N χ) θ)
        calc Real.exp (τ - θ) * ‖stepF (cpsi N χ) θ‖ ≤ 1 * ‖stepF (cpsi N χ) θ‖ :=
              mul_le_mul_of_nonneg_right h1 hn
          _ ≤ (Real.exp 2 * Real.exp (a' * θ)) * ‖stepF (cpsi N χ) θ‖ :=
              mul_le_mul_of_nonneg_right h3 hn
          _ = _ := by ring
      · rw [Set.indicator_of_notMem h, norm_zero]
        simp only [v]
        positivity
  have hint0 : 0 ≤ ∫ θ in Icc (-(2 * LX)) (-LX), v θ :=
    integral_nonneg (fun θ => by simp only [v]; positivity)
  have hsq : ‖T2 (cpsi N χ) LX τ‖ ^ 2 ≤
      ((1 / LX) * (Real.exp 2 * ∫ θ in Icc (-(2 * LX)) (-LX), v θ)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hstep 2
  have he4 : Real.exp 2 ^ 2 = Real.exp 4 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hlen : -LX - -(2 * LX) = LX := by ring
  rw [hlen] at hcs
  have hfin : ((1 / LX) * (Real.exp 2 * ∫ θ in Icc (-(2 * LX)) (-LX), v θ)) ^ 2 ≤
      Real.exp 4 / LX * Ipsi := by
    have e1 : ((1 / LX) * (Real.exp 2 * ∫ θ in Icc (-(2 * LX)) (-LX), v θ)) ^ 2 =
        Real.exp 4 / LX ^ 2 * (∫ θ in Icc (-(2 * LX)) (-LX), v θ) ^ 2 := by
      rw [mul_pow, mul_pow, he4]
      field_simp
    rw [e1]
    have e2 : Real.exp 4 / LX * Ipsi = Real.exp 4 / LX ^ 2 * (LX * Ipsi) := by
      field_simp
    rw [e2]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact hcs.trans (mul_le_mul_of_nonneg_left hI hL.le)
  exact hsq.trans hfin

/-! ### Weighted estimates and the interface lemma -/

theorem weight_ineq {a a' LX τ : ℝ} {m : ℕ} (hm : 2 ≤ m) (hL : 0 < LX) (haL : a * LX = m)
    (ha'L : a' * LX = 1) (hτ : τ < -LX) :
    lam LX τ ^ 2 * Real.exp (2 * a * τ) ≤
      Real.exp (-2 * (m : ℝ)) / ((m : ℝ) - 1) ^ 2 * Real.exp (2 * a' * τ) := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : 0 < (m : ℝ) - 1 := by linarith
  obtain ⟨hl0, hl1⟩ := lam_bounds hL hτ.le
  have hεL : (a - a') * LX = m - 1 := by
    rw [sub_mul, haL, ha'L]
  have hε : 0 < a - a' := by
    by_contra hc
    have : (a - a') * LX ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hc) hL.le
    linarith
  set y : ℝ := (a - a') * (-LX - τ) with hy
  have hy0 : 0 ≤ y := mul_nonneg hε.le (by linarith)
  have huL : (-LX - τ) / LX = y / ((m : ℝ) - 1) := by
    rw [hy, ← hεL]
    field_simp
  have hlam2 : lam LX τ ^ 2 ≤ (y / ((m : ℝ) - 1)) ^ 2 := by
    rw [← huL]
    exact pow_le_pow_left₀ hl0 hl1 2
  have hexp : Real.exp (2 * a * τ) =
      Real.exp (2 * a' * τ) * Real.exp (-2 * ((m : ℝ) - 1)) * Real.exp (-2 * y) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [hy]
    linear_combination (-2 : ℝ) * hεL
  have hy1 : y * Real.exp (1 - y) ≤ 1 := by
    have h1 := Real.add_one_le_exp (y - 1)
    have h2 : Real.exp (y - 1) * Real.exp (1 - y) = 1 := by
      rw [← Real.exp_add]
      simp
    have h3 : 0 ≤ Real.exp (1 - y) := (Real.exp_pos _).le
    nlinarith
  have hy2 : y ^ 2 * Real.exp (-2 * y) ≤ Real.exp (-2) := by
    have h1 : (y * Real.exp (1 - y)) ^ 2 ≤ 1 :=
      pow_le_one₀ (mul_nonneg hy0 (Real.exp_pos _).le) hy1
    have h2 : (y * Real.exp (1 - y)) ^ 2 = y ^ 2 * Real.exp (-2 * y) * Real.exp 2 := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      congr 2
      push_cast
      ring
    rw [h2] at h1
    have h3 : Real.exp (-2) * Real.exp 2 = 1 := by
      rw [← Real.exp_add]
      simp
    have h4 := Real.exp_pos 2
    nlinarith
  have hE1 := Real.exp_pos (2 * a' * τ)
  have hE2 := Real.exp_pos (-2 * ((m : ℝ) - 1))
  have hE3 := Real.exp_pos (-2 * y)
  have hmm : Real.exp (-2) * Real.exp (-2 * ((m : ℝ) - 1)) = Real.exp (-2 * (m : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc lam LX τ ^ 2 * Real.exp (2 * a * τ)
      ≤ (y / ((m : ℝ) - 1)) ^ 2 * Real.exp (2 * a * τ) :=
        mul_le_mul_of_nonneg_right hlam2 (Real.exp_pos _).le
    _ = (y ^ 2 * Real.exp (-2 * y)) *
          (Real.exp (-2 * ((m : ℝ) - 1)) * Real.exp (2 * a' * τ) / ((m : ℝ) - 1) ^ 2) := by
        rw [hexp, div_pow]
        field_simp
    _ ≤ Real.exp (-2) *
          (Real.exp (-2 * ((m : ℝ) - 1)) * Real.exp (2 * a' * τ) / ((m : ℝ) - 1) ^ 2) :=
        mul_le_mul_of_nonneg_right hy2 (by positivity)
    _ = Real.exp (-2 * (m : ℝ)) / ((m : ℝ) - 1) ^ 2 * Real.exp (2 * a' * τ) := by
        rw [← hmm]
        ring

theorem main_est (N : ℕ) [NeZero N] (χ : Character N) (m : ℕ) (hN : 2 ≤ N) (hm : 2 ≤ m)
    (a a' b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (haL : a * (m * Real.log N) = m) (ha'L : a' * (m * Real.log N) = 1)
    (hint : Integrable (fun τ : ℝ => ‖stepF (cpsi N χ) τ‖ ^ 2 * hardyWeight a' 4 τ)) :
    ∫ τ : ℝ, ‖stepF (ce N m χ) τ‖ ^ 2 * hardyWeight a b τ ≤
      Real.exp (-2 * (m : ℝ)) * (∫ τ : ℝ, ‖stepF (cpsi N χ) τ‖ ^ 2 * hardyWeight a' 4 τ) *
        (4 / ((m : ℝ) - 1) ^ 2 + 2 * Real.exp 4 / m) := by
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : 0 < (m : ℝ) - 1 := by linarith
  set LX : ℝ := m * Real.log N with hLX
  have hL : 0 < LX := by positivity
  set Ipsi : ℝ := ∫ τ : ℝ, ‖stepF (cpsi N χ) τ‖ ^ 2 * hardyWeight a' 4 τ with hIdef
  have hI0 : 0 ≤ Ipsi := integral_nonneg (fun τ => mul_nonneg (sq_nonneg _)
    (hardyWeight_pos a' 4 τ).le)
  have hwlow : ∀ τ : ℝ, Real.exp (2 * a' * τ) ≤ hardyWeight a' 4 τ := by
    intro τ
    unfold hardyWeight
    linarith [Real.exp_pos (2 * 4 * τ)]
  have hIset : ∫ θ in Icc (-(2 * LX)) (-LX), (‖stepF (cpsi N χ) θ‖ * Real.exp (a' * θ)) ^ 2 ≤
      Ipsi := by
    have h1 : ∫ θ in Icc (-(2 * LX)) (-LX), (‖stepF (cpsi N χ) θ‖ * Real.exp (a' * θ)) ^ 2 ≤
        ∫ θ in Icc (-(2 * LX)) (-LX), ‖stepF (cpsi N χ) θ‖ ^ 2 * hardyWeight a' 4 θ := by
      apply integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall (fun θ => sq_nonneg _)
      · exact hint.integrableOn
      · refine Filter.Eventually.of_forall (fun θ => ?_)
        have h2 : Real.exp (a' * θ) ^ 2 = Real.exp (2 * a' * θ) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
        beta_reduce
        rw [mul_pow, h2]
        exact mul_le_mul_of_nonneg_left (hwlow θ) (sq_nonneg _)
    exact h1.trans (setIntegral_le_integral hint (Filter.Eventually.of_forall
      (fun θ => mul_nonneg (sq_nonneg _) (hardyWeight_pos a' 4 θ).le)))
  have hT2 := T2_bound N χ m hN (by omega) a' ha'L Ipsi hIset
  set κ : ℝ := Real.exp (-2 * (m : ℝ)) / ((m : ℝ) - 1) ^ 2 with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set T : ℝ := Real.exp 4 / LX * Ipsi with hTdef
  have hT0 : 0 ≤ T := by positivity
  let Maj : ℝ → ℝ := fun τ => 4 * κ * (‖stepF (cpsi N χ) τ‖ ^ 2 * hardyWeight a' 4 τ) +
    (4 * T) * (Iic (-LX)).indicator (fun τ : ℝ => Real.exp ((2 * a) * τ)) τ
  have hexpint : Integrable ((Iic (-LX)).indicator (fun τ : ℝ => Real.exp ((2 * a) * τ))) :=
    (integrableOn_exp_mul_Iic (by positivity) _).integrable_indicator measurableSet_Iic
  have hMajInt : Integrable Maj := (hint.const_mul _).add (hexpint.const_mul _)
  have hpt : ∀ τ : ℝ, ‖stepF (ce N m χ) τ‖ ^ 2 * hardyWeight a b τ ≤ Maj τ := by
    intro τ
    have hF0 : 0 ≤ ‖stepF (cpsi N χ) τ‖ ^ 2 * hardyWeight a' 4 τ :=
      mul_nonneg (sq_nonneg _) (hardyWeight_pos a' 4 τ).le
    have hind0 : 0 ≤ (Iic (-LX)).indicator (fun τ : ℝ => Real.exp ((2 * a) * τ)) τ :=
      Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) τ
    have hdec := decomp N m hN (by omega) χ τ
    by_cases hτ : τ < -LX
    · have hτ0 : τ < 0 := by linarith
      obtain ⟨hl0, _⟩ := lam_bounds hL hτ.le
      have hw : hardyWeight a b τ ≤ 2 * Real.exp (2 * a * τ) := by
        unfold hardyWeight
        have : Real.exp (2 * b * τ) ≤ Real.exp (2 * a * τ) :=
          Real.exp_le_exp.mpr (by nlinarith)
        linarith
      have hn : ‖stepF (ce N m χ) τ‖ ≤ lam LX τ * ‖stepF (cpsi N χ) τ‖ + ‖T2 (cpsi N χ) LX τ‖ := by
        rw [hdec]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl0]
      have hsq : ‖stepF (ce N m χ) τ‖ ^ 2 ≤
          2 * (lam LX τ ^ 2 * ‖stepF (cpsi N χ) τ‖ ^ 2) + 2 * ‖T2 (cpsi N χ) LX τ‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) hn 2
        nlinarith [sq_nonneg (lam LX τ * ‖stepF (cpsi N χ) τ‖ - ‖T2 (cpsi N χ) LX τ‖)]
      have hwi := weight_ineq (a := a) (a' := a') hm hL haL ha'L hτ
      have hindv : (Iic (-LX)).indicator (fun τ : ℝ => Real.exp ((2 * a) * τ)) τ =
          Real.exp (2 * a * τ) := Set.indicator_of_mem (Set.mem_Iic.mpr hτ.le) _
      have hE := Real.exp_pos (2 * a * τ)
      have hFn : 0 ≤ ‖stepF (cpsi N χ) τ‖ ^ 2 := sq_nonneg _
      have h2 := hT2 τ
      simp only [Maj]
      rw [hindv]
      have hA : ‖stepF (ce N m χ) τ‖ ^ 2 * hardyWeight a b τ ≤
          (2 * (lam LX τ ^ 2 * ‖stepF (cpsi N χ) τ‖ ^ 2) + 2 * ‖T2 (cpsi N χ) LX τ‖ ^ 2) *
            (2 * Real.exp (2 * a * τ)) :=
        mul_le_mul hsq hw (hardyWeight_pos a b τ).le (by positivity)
      have hB : lam LX τ ^ 2 * Real.exp (2 * a * τ) * ‖stepF (cpsi N χ) τ‖ ^ 2 ≤
          κ * (‖stepF (cpsi N χ) τ‖ ^ 2 * hardyWeight a' 4 τ) := by
        calc lam LX τ ^ 2 * Real.exp (2 * a * τ) * ‖stepF (cpsi N χ) τ‖ ^ 2
            ≤ κ * Real.exp (2 * a' * τ) * ‖stepF (cpsi N χ) τ‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hwi hFn
          _ = κ * (‖stepF (cpsi N χ) τ‖ ^ 2 * Real.exp (2 * a' * τ)) := by ring
          _ ≤ κ * (‖stepF (cpsi N χ) τ‖ ^ 2 * hardyWeight a' 4 τ) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hwlow τ) hFn) hκ0
      have hC : ‖T2 (cpsi N χ) LX τ‖ ^ 2 * Real.exp (2 * a * τ) ≤ T * Real.exp (2 * a * τ) :=
        mul_le_mul_of_nonneg_right h2 hE.le
      nlinarith
    · have hτ' : -LX ≤ τ := not_lt.mp hτ
      have hz : stepF (ce N m χ) τ = 0 := by
        rw [hdec, lam_zero hτ', T2_zero _ hτ']
        simp
      rw [hz]
      simp only [Maj, norm_zero]
      have : 0 ≤ 4 * κ * (‖stepF (cpsi N χ) τ‖ ^ 2 * hardyWeight a' 4 τ) +
          4 * T * (Iic (-LX)).indicator (fun τ : ℝ => Real.exp ((2 * a) * τ)) τ := by positivity
      simpa using this
  have hmono : ∫ τ : ℝ, ‖stepF (ce N m χ) τ‖ ^ 2 * hardyWeight a b τ ≤ ∫ τ : ℝ, Maj τ :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall (fun τ =>
      mul_nonneg (sq_nonneg _) (hardyWeight_pos a b τ).le)) hMajInt
      (Filter.Eventually.of_forall hpt)
  have hMajEq : ∫ τ : ℝ, Maj τ = 4 * κ * Ipsi +
      (4 * T) * (Real.exp ((2 * a) * (-LX)) / (2 * a)) := by
    simp only [Maj]
    rw [integral_add (hint.const_mul _) (hexpint.const_mul _), integral_const_mul,
      integral_const_mul, integral_indicator measurableSet_Iic,
      integral_exp_mul_Iic (by positivity)]
  rw [hMajEq] at hmono
  refine hmono.trans (le_of_eq ?_)
  have he : Real.exp ((2 * a) * (-LX)) = Real.exp (-2 * (m : ℝ)) := by
    congr 1
    linear_combination (-2 : ℝ) * haL
  have hmne : (m : ℝ) ≠ 0 := by linarith
  have hLXa : LX * a = m := by linarith
  rw [he, hκ, hTdef]
  have hane : a ≠ 0 := ha.ne'
  have hLne : LX ≠ 0 := hL.ne'
  have hm1ne : (m : ℝ) - 1 ≠ 0 := hm1.ne'
  have key : Real.exp 4 / LX * Ipsi * (Real.exp (-2 * (m : ℝ)) / (2 * a)) =
      Real.exp (-2 * (m : ℝ)) * Ipsi * (Real.exp 4 / (2 * m)) := by
    rw [← hLXa]
    field_simp
  calc 4 * (Real.exp (-2 * (m : ℝ)) / ((m : ℝ) - 1) ^ 2) * Ipsi +
        4 * (Real.exp 4 / LX * Ipsi) * (Real.exp (-2 * (m : ℝ)) / (2 * a))
      = 4 * (Real.exp (-2 * (m : ℝ)) / ((m : ℝ) - 1) ^ 2) * Ipsi +
        4 * (Real.exp 4 / LX * Ipsi * (Real.exp (-2 * (m : ℝ)) / (2 * a))) := by ring
    _ = _ := by
        rw [key]
        field_simp
        ring

theorem far_line : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (χ : Character N),
    ∫ t : ℝ, ‖logDerivative χ (line 4 t) / (1 + line 4 t)‖ ^ 2 ≤ C := by
  have hs2 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  set Z : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ 2 with hZ
  have hZ0 : 0 ≤ Z := tsum_nonneg (fun n => by positivity)
  refine ⟨4 * Z ^ 2 * Jdecay, by
    have := Jdecay_nonneg
    positivity, ?_⟩
  intro N _ χ
  have hbound : ∀ s : ℂ, s.re ∈ Icc (4 : ℝ) 4 →
      ‖logDerivative χ s‖ ≤ Z * (1 + |s.im|) ^ (1 / 4 : ℝ) := by
    intro s hs
    have hre : s.re = 4 := le_antisymm hs.2 hs.1
    have hs' : 1 / 2 < s.re := by rw [hre]; norm_num
    have h1 : ‖logDerivative χ s‖ ≤ Z := by
      rw [logDerivative_eq_neg_tsum χ hs', norm_neg]
      refine (norm_tsum_le_tsum_norm (summable_logDerivative_terms χ hs').norm).trans ?_
      refine (summable_logDerivative_terms χ hs').norm.tsum_le_tsum (fun n => ?_) hs2
      rcases Nat.eq_zero_or_pos n with h | h
      · rw [h]
        simp [mangoldt]
      · have hnR : (1 : ℝ) ≤ n := by exact_mod_cast h
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Complex.norm_natCast_cpow_of_pos h]
        have hexp : (1 / 2 + s).re = 9 / 2 := by
          rw [Complex.add_re, hre]
          norm_num
        rw [hexp]
        have h2 : mangoldt n ≤ (n : ℝ) :=
          ArithmeticFunction.vonMangoldt_le_log.trans
            ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))
        have h3 : ‖χ (n : ZMod N)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
        have h4 : (n : ℝ) ^ (3 : ℝ) ≤ (n : ℝ) ^ (9 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
        have h5 : (n : ℝ) ^ (3 : ℝ) = (n : ℝ) ^ 3 := by
          rw [← Real.rpow_natCast]
          norm_num
        rw [h5] at h4
        have h6 : 0 < (n : ℝ) ^ (9 / 2 : ℝ) := by positivity
        rw [div_le_div_iff₀ h6 (by positivity)]
        have h7 : mangoldt n * ‖χ (n : ZMod N)‖ ≤ (n : ℝ) :=
          (mul_le_mul h2 h3 (norm_nonneg _) (by linarith)).trans (by linarith)
        calc mangoldt n * ‖χ (n : ZMod N)‖ * (n : ℝ) ^ 2 ≤ (n : ℝ) * (n : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right h7 (by positivity)
          _ = (n : ℝ) ^ 3 := by ring
          _ ≤ (n : ℝ) ^ (9 / 2 : ℝ) := h4
          _ = 1 * (n : ℝ) ^ (9 / 2 : ℝ) := (one_mul _).symm
    have h8 : (1 : ℝ) ≤ (1 + |s.im|) ^ (1 / 4 : ℝ) :=
      Real.one_le_rpow (by linarith [abs_nonneg s.im]) (by norm_num)
    nlinarith
  have hq := quarter_bound (a := 4) (b := 4) (by norm_num) (logDerivative χ) Z hbound 4
    ⟨le_rfl, le_rfl⟩
  rw [Jdecay, ← integral_const_mul]
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall (fun t => sq_nonneg _))
    (hardy_decay_integrable.const_mul _) (Filter.Eventually.of_forall hq)

theorem interface : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N], Even N → Real.exp 10 < (N : ℝ) →
    GRH N → ∀ m : ℕ, 1 ≤ m → 18 * Real.log (Real.log N) ≤ (m : ℝ) → ∀ χ ∈ oddCharacters N,
    ∀ e : HardySpace (alpha N) beta,
      (∀ s ∈ strip (alpha N) beta,
        fourierLaplace e s = (logDerivative χ s + gramColumn N m χ s) / (1 + s)) →
      ‖e‖ ^ 2 ≤ C * Real.exp (-2 * (m : ℝ)) * Real.log N ^ 3 := by
  obtain ⟨C1, hC1, hline⟩ := line_ms
  obtain ⟨C2, hC2, hfar⟩ := far_line
  have he4 := Real.exp_pos 4
  refine ⟨(C1 + C2 + 1) * (8 + 2 * Real.exp 4), by positivity, ?_⟩
  intro N _ _even big grh m hm h18 χ hχodd e he
  have hχ : χ ≠ 1 := odd_character_ne_one χ (Finset.mem_filter.mp hχodd).2
  have hN4 := (large_parameters big).1
  have hlog10 : 10 < Real.log (N : ℝ) := by
    simpa using Real.log_lt_log (Real.exp_pos _) big
  have hLpos : 0 < Real.log (N : ℝ) := by linarith
  have hmR2 : (2 : ℝ) ≤ m := by
    have h1 : 1 ≤ Real.log (Real.log N) := by
      rw [Real.le_log_iff_exp_le hLpos]
      linarith [Real.exp_one_lt_three]
    linarith
  have hm2 : 2 ≤ m := by exact_mod_cast hmR2
  have hmpos : (0 : ℝ) < m := by linarith
  have ha : alpha N = 1 / Real.log (N : ℝ) := rfl
  obtain ⟨hnorm, hint, hIeq⟩ := ident N big grh m hm χ hχ e he
  have haL : alpha N * (m * Real.log N) = m := by
    rw [ha]
    field_simp
  have ha'L : alpha N / m * (m * Real.log N) = 1 := by
    rw [ha]
    field_simp
  have hmain := main_est N χ m (by omega) hm2 (alpha N) (alpha N / m) beta (large_alpha_pos big)
    (large_parameters big).2.2.le haL ha'L hint
  rw [← hnorm, hIeq] at hmain
  have hδpos : 0 < alpha N / m := div_pos (large_alpha_pos big) hmpos
  have hδ : alpha N / m ≤ 1 / 20 := by
    rw [ha, div_div, one_div, one_div]
    apply inv_anti₀ (by norm_num)
    nlinarith
  have h1 := hline N hN4 grh χ hχ (alpha N / m) hδpos hδ
  have h2 := hfar N χ
  have h1' : C1 * Real.log N ^ 2 / (alpha N / m) = C1 * (m * Real.log N ^ 3) := by
    rw [ha]
    field_simp
  rw [h1'] at h1
  set L := Real.log (N : ℝ) with hLdef
  set A : ℝ := 4 / ((m : ℝ) - 1) ^ 2 + 2 * Real.exp 4 / m with hA
  have hm1 : 0 < (m : ℝ) - 1 := by linarith
  have hA0 : 0 ≤ A := by positivity
  have hmA : (m : ℝ) * A ≤ 8 + 2 * Real.exp 4 := by
    have h3 : (m : ℝ) * (4 / ((m : ℝ) - 1) ^ 2) ≤ 8 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    have h4 : (m : ℝ) * (2 * Real.exp 4 / m) = 2 * Real.exp 4 := by
      field_simp
    rw [hA, mul_add, h4]
    linarith
  have hmL : (1 : ℝ) ≤ m * L ^ 3 := by
    have : (1 : ℝ) ≤ L ^ 3 := one_le_pow₀ (by linarith)
    nlinarith
  have hI : (∫ t : ℝ, ‖logDerivative χ (line (alpha N / m) t) / (1 + line (alpha N / m) t)‖ ^ 2) +
      ∫ t : ℝ, ‖logDerivative χ (line 4 t) / (1 + line 4 t)‖ ^ 2 ≤ (C1 + C2) * (m * L ^ 3) := by
    nlinarith
  have hexp0 := Real.exp_pos (-2 * (m : ℝ))
  have hL3 : 0 ≤ L ^ 3 := by positivity
  calc ‖e‖ ^ 2 ≤ Real.exp (-2 * (m : ℝ)) *
        ((∫ t : ℝ, ‖logDerivative χ (line (alpha N / m) t) / (1 + line (alpha N / m) t)‖ ^ 2) +
          ∫ t : ℝ, ‖logDerivative χ (line 4 t) / (1 + line 4 t)‖ ^ 2) * A := hmain
    _ ≤ Real.exp (-2 * (m : ℝ)) * ((C1 + C2) * (m * L ^ 3)) * A := by
        apply mul_le_mul_of_nonneg_right _ hA0
        exact mul_le_mul_of_nonneg_left hI hexp0.le
    _ = Real.exp (-2 * (m : ℝ)) * (C1 + C2) * L ^ 3 * (m * A) := by ring
    _ ≤ Real.exp (-2 * (m : ℝ)) * (C1 + C2) * L ^ 3 * (8 + 2 * Real.exp 4) :=
        mul_le_mul_of_nonneg_left hmA (by positivity)
    _ ≤ (C1 + C2 + 1) * (8 + 2 * Real.exp 4) * Real.exp (-2 * (m : ℝ)) * L ^ 3 := by
        have h5 : 0 ≤ Real.exp (-2 * (m : ℝ)) * L ^ 3 * (8 + 2 * Real.exp 4) := by positivity
        nlinarith

/-! ### Assembly -/

theorem diff_bound (N : ℕ) [NeZero N] (even : Even N) (big : Real.exp 10 < (N : ℝ)) (grh : GRH N)
    (m : ℕ) (hm : 1 ≤ m) (ha : alpha N < beta) (f : ℝ → ℝ) (sf : FiniteModelWeight f)
    (E Q : ℝ) (hE0 : 0 ≤ E) (hQ : 0 < Q)
    (hE : ∀ χ ∈ oddCharacters N, ‖avec N χ + bvec N m χ‖ ≤ E)
    (hS : ∑ χ ∈ oddCharacters N,
      (2 / (N.totient : ℝ)) * ‖characterSample χ N (companion f)‖ ^ 2 ≤ Q ^ 2) :
    ‖(residualOperator ha N - Aop N m ha) (tvec N f sf)‖ ≤ E * Q := by
  have hN4 := (large_parameters big).1
  have hφ : (0 : ℝ) < N.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos N)
  have hc : (0 : ℝ) ≤ 2 / (N.totient : ℝ) := by positivity
  have hop : residualOperator ha N - Aop N m ha = Dp N m - Dd N m := by
    unfold Aop
    abel
  rw [hop, sub_apply, Dd_tvec N big m hm f sf, sub_zero, Dp_tvec N big grh m hm f sf, norm_neg]
  have hpt : ∀ χ ∈ oddCharacters N,
      ‖((((2 / (N.totient : ℝ) : ℝ)) : ℂ) * star (characterSample χ N (companion f))) •
        (avec N χ + bvec N m χ)‖ ≤
      (E / (2 * Q)) * ((2 / (N.totient : ℝ)) * ‖characterSample χ N (companion f)‖ ^ 2) +
        (E * Q / 2) * (2 / (N.totient : ℝ)) := by
    intro χ hχ
    rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc, norm_star]
    set x := ‖characterSample χ N (companion f)‖
    have hx : 0 ≤ x := norm_nonneg _
    have h1 := hE χ hχ
    have h2 : 0 ≤ (E / (2 * Q)) * (x - Q) ^ 2 := by positivity
    have key : (E / (2 * Q)) * (x - Q) ^ 2 = (E / (2 * Q)) * x ^ 2 + E * Q / 2 - x * E := by
      field_simp
      ring
    have h3 : x * E ≤ (E / (2 * Q)) * x ^ 2 + E * Q / 2 := by linarith
    calc 2 / (N.totient : ℝ) * x * ‖avec N χ + bvec N m χ‖
        ≤ 2 / (N.totient : ℝ) * x * E := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 / (N.totient : ℝ) * (x * E) := by ring
      _ ≤ 2 / (N.totient : ℝ) * ((E / (2 * Q)) * x ^ 2 + E * Q / 2) :=
          mul_le_mul_of_nonneg_left h3 hc
      _ = _ := by ring
  calc ‖∑ χ ∈ oddCharacters N,
        ((((2 / (N.totient : ℝ) : ℝ)) : ℂ) * star (characterSample χ N (companion f))) •
          (avec N χ + bvec N m χ)‖
      ≤ ∑ χ ∈ oddCharacters N,
          ‖((((2 / (N.totient : ℝ) : ℝ)) : ℂ) * star (characterSample χ N (companion f))) •
            (avec N χ + bvec N m χ)‖ := norm_sum_le _ _
    _ ≤ ∑ χ ∈ oddCharacters N,
          ((E / (2 * Q)) * ((2 / (N.totient : ℝ)) * ‖characterSample χ N (companion f)‖ ^ 2) +
            (E * Q / 2) * (2 / (N.totient : ℝ))) := Finset.sum_le_sum hpt
    _ = (E / (2 * Q)) * (∑ χ ∈ oddCharacters N,
          (2 / (N.totient : ℝ)) * ‖characterSample χ N (companion f)‖ ^ 2) +
          (E * Q / 2) * ∑ _χ ∈ oddCharacters N, (2 / (N.totient : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ (E / (2 * Q)) * Q ^ 2 + (E * Q / 2) * 1 := by
        rw [odd_count N even hN4]
        have h4 : 0 ≤ E / (2 * Q) := by positivity
        linarith [mul_le_mul_of_nonneg_left hS h4]
    _ = E * Q := by
        field_simp
        ring

theorem exp_bound {L : ℝ} (hL : 0 < L) {m : ℕ} (h18 : 18 * Real.log L ≤ (m : ℝ)) :
    Real.exp (-2 * (m : ℝ)) * L ^ 36 ≤ 1 := by
  have h1 : L ^ 36 = Real.exp (((36 : ℕ) : ℝ) * Real.log L) := by
    rw [Real.exp_nat_mul, Real.exp_log hL]
  rw [h1, ← Real.exp_add]
  apply Real.exp_le_one_iff.mpr
  push_cast
  linarith

theorem weight_sup {f : ℝ → ℝ} (sf : FiniteModelWeight f) : ∃ B : ℝ, 0 < B ∧ ∀ u, |f u| ≤ B := by
  obtain ⟨B, hB⟩ := sf.norm_bounded
  refine ⟨|B| + 1, by positivity, fun u => ?_⟩
  have h := hB u
  rw [Complex.norm_real, Real.norm_eq_abs] at h
  linarith [le_abs_self B]

theorem weight_bound (C : ℝ) (hC : 0 < C)
    (hI : ∀ (N : ℕ) [NeZero N], Even N → Real.exp 10 < (N : ℝ) →
      GRH N → ∀ m : ℕ, 1 ≤ m → 18 * Real.log (Real.log N) ≤ (m : ℝ) → ∀ χ ∈ oddCharacters N,
      ∀ e : HardySpace (alpha N) beta,
        (∀ s ∈ strip (alpha N) beta,
          fourierLaplace e s = (logDerivative χ s + gramColumn N m χ s) / (1 + s)) →
        ‖e‖ ^ 2 ≤ C * Real.exp (-2 * (m : ℝ)) * Real.log N ^ 3)
    (f : ℝ → ℝ) (sf : FiniteModelWeight f) (hs : ∀ u, f u ≠ 0 → u ∈ Ioo (3 / 8 : ℝ) (5 / 8))
    (hsym : ∀ u, f (1 - u) = f u) (B : ℝ) (hB0 : 0 < B) (hB : ∀ u, |f u| ≤ B)
    (N : ℕ) [NeZero N] (even : Even N) (big : Real.exp 10 < (N : ℝ)) (grh : GRH N) (m : ℕ)
    (hm : 1 ≤ m) (h18 : 18 * Real.log (Real.log N) ≤ (m : ℝ)) (ha : alpha N < beta) :
    ‖(residualOperator ha N - Aop N m ha) (tvec N f sf)‖ ≤
      Real.sqrt (C * (B ^ 2 * (Real.log 4 + 4))) / Real.log N ^ 16 := by
  have hL : 0 < Real.log (N : ℝ) := (large_parameters big).2.1
  have hc4 : 0 < Real.log 4 + 4 := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 4)
    linarith
  have hQ : 0 < Real.sqrt (B ^ 2 * (Real.log 4 + 4) * Real.log N) :=
    Real.sqrt_pos.mpr (by positivity)
  have hE : ∀ χ ∈ oddCharacters N, ‖avec N χ + bvec N m χ‖ ≤
      Real.sqrt (C * Real.exp (-2 * (m : ℝ)) * Real.log N ^ 3) := by
    intro χ hχ
    have hχ1 := odd_character_ne_one χ (Finset.mem_filter.mp hχ).2
    have h1 := hI N even big grh m hm h18 χ hχ (avec N χ + bvec N m χ) (by
      intro s hs
      rw [fourierLaplace_add _ _ hs, avec_spec N big grh χ hχ1 s hs,
        bvec_spec N big m χ s hs, add_div])
    have h2 := Real.abs_le_sqrt h1
    rwa [abs_of_nonneg (norm_nonneg _)] at h2
  have hS : ∑ χ ∈ oddCharacters N,
      (2 / (N.totient : ℝ)) * ‖characterSample χ N (companion f)‖ ^ 2 ≤
      Real.sqrt (B ^ 2 * (Real.log 4 + 4) * Real.log N) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    exact sample_bound N even big f sf hs hsym B hB
  have h := diff_bound N even big grh m hm ha f sf _ _ (Real.sqrt_nonneg _) hQ hE hS
  refine h.trans ?_
  have hexp := exp_bound hL h18
  have h16 : Real.log (N : ℝ) ^ 16 = Real.sqrt (Real.log (N : ℝ) ^ 32) := by
    rw [show Real.log (N : ℝ) ^ 32 = (Real.log (N : ℝ) ^ 16) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  rw [← Real.sqrt_mul (by positivity), le_div_iff₀ (by positivity), h16,
    ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  have hre : C * Real.exp (-2 * (m : ℝ)) * Real.log N ^ 3 *
      (B ^ 2 * (Real.log 4 + 4) * Real.log N) * Real.log N ^ 32 =
      C * (B ^ 2 * (Real.log 4 + 4)) * (Real.exp (-2 * (m : ℝ)) * Real.log N ^ 36) := by ring
  rw [hre]
  exact mul_le_of_le_one_right (by positivity) hexp

theorem core : ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) [NeZero N], Even N → Real.exp 10 < (N : ℝ) → GRH N →
    ∀ m : ℕ, 1 ≤ m → 18 * Real.log (Real.log N) ≤ (m : ℝ) →
    ∃ A : HardySpace (alpha N) beta →L[ℂ] HardySpace (alpha N) beta,
      (∀ s z : ℂ, s ∈ strip (alpha N) beta → z ∈ strip (alpha N) beta →
        fourierLaplace (A (evaluationVector z)) s = cutKernel N m s z) ∧ IsSelfAdjoint A ∧
      ∀ T : HardySpace (alpha N) beta →L[ℂ] HardySpace (alpha N) beta,
        (∀ s z : ℂ, s ∈ strip (alpha N) beta → z ∈ strip (alpha N) beta →
          ∃ k : HardySpace (alpha N) beta, (∀ v, fourierLaplace v z = inner ℂ k v) ∧
            fourierLaplace (T k) s = fullKernel N s z) → IsSelfAdjoint T →
        ∀ v₀ v₁ : HardySpace (alpha N) beta, rieszP N f0 v₀ → rieszP N f1 v₁ →
          ‖(T - A) v₀‖ + ‖(T - A) v₁‖ ≤ K / Real.log N ^ 16 := by
  obtain ⟨C, hC, hI⟩ := interface
  obtain ⟨B0, hB0p, hB0⟩ := weight_sup w0
  obtain ⟨B1, hB1p, hB1⟩ := weight_sup w1
  have hc4 : 0 < Real.log 4 + 4 := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 4)
    linarith
  have hK0 : 0 < Real.sqrt (C * (B0 ^ 2 * (Real.log 4 + 4))) :=
    Real.sqrt_pos.mpr (by positivity)
  have hK1 : 0 < Real.sqrt (C * (B1 ^ 2 * (Real.log 4 + 4))) :=
    Real.sqrt_pos.mpr (by positivity)
  refine ⟨Real.sqrt (C * (B0 ^ 2 * (Real.log 4 + 4))) +
    Real.sqrt (C * (B1 ^ 2 * (Real.log 4 + 4))), by linarith, ?_⟩
  intro N inst even big grh m hm h18
  have ha := (large_parameters big).2.2
  refine ⟨Aop N m ha, fun s z hs hz => Aop_realizes N even big grh m hm ha s z hs hz,
    Aop_sa N even big grh m ha, ?_⟩
  intro T hT hTsa v₀ v₁ h0 h1
  rw [T_unique N even big grh ha T hT hTsa, riesz_tvec N big f0 w0 v₀ h0,
    riesz_tvec N big f1 w1 v₁ h1]
  have e0 := weight_bound C hC hI f0 w0 (fun _ h => f0_supp h) f0_symm B0 hB0p hB0 N even big
    grh m hm h18 ha
  have e1 := weight_bound C hC hI f1 w1 (fun _ h => f1_supp h) f1_symm B1 hB1p hB1 N even big
    grh m hm h18 ha
  rw [add_div]
  exact add_le_add e0 e1

end BPC

end

theorem Conjectures.Goldbach.BlueSpectralCShortPerronCutoff : (by
  classical
  exact
    let alpha : ℕ → ℝ := fun N => 1 / Real.log N
    let beta : ℝ := 1 / 8
    let strip : ℕ → Set ℂ := fun N => {s | alpha N < s.re ∧ s.re < beta}
    let hardyWeight : ℕ → ℝ → ℝ := fun N τ =>
      Real.exp (2 * alpha N * τ) + Real.exp (2 * beta * τ)
    let measure : ℕ → MeasureTheory.Measure ℝ := fun N =>
      MeasureTheory.Measure.withDensity MeasureTheory.volume
        (fun τ => ENNReal.ofReal (hardyWeight N τ))
    let H : ℕ → Type := fun N => MeasureTheory.Lp ℂ 2 (measure N)
    let evalIntegrand : (N : ℕ) → H N → ℂ → ℝ → ℂ :=
      fun N v s τ => v τ * Complex.exp (s * τ)
    let eval : (N : ℕ) → H N → ℂ → ℂ := fun N v s =>
      (↑(Real.sqrt (2 * Real.pi)) : ℂ)⁻¹ * ∫ τ : ℝ, evalIntegrand N v s τ
    let twin : ℕ → ℝ := fun p =>
      if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
    let sigma : ℕ → ℝ := fun N => 2 * (∏' p : ℕ, twin p) *
      ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))
    let localGRH : ℕ → Prop := fun N =>
      ∀ (d : ℕ) (_ : NeZero d), d ∣ N → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2
    let diagonal : ℕ → ℂ → ℕ → ℂ := fun N w n =>
      if 0 < n ∧ Nat.Coprime n N then
        (↑(ArithmeticFunction.vonMangoldt n) : ℂ) ^ 2 / (n : ℂ) ^ (1 + w) else 0
    let euler : ℕ → ℂ → ℕ → ℂ := fun N w p =>
      if p.Prime ∧ 2 < p ∧ ¬ p ∣ N then 1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2) else 1
    let gammaRatio : ℂ → ℂ := fun s =>
      Complex.Gamma ((3 / 2 - s) / 2) / Complex.Gamma ((3 / 2 + s) / 2)
    let logDeriv : (N : ℕ) → [NeZero N] → DirichletCharacter ℂ N → ℂ → ℂ :=
      fun _ _ χ s => deriv χ.LFunction (1 / 2 + s) / χ.LFunction (1 / 2 + s)
    let kernel : (N : ℕ) → [NeZero N] → ℂ → ℂ → ℂ := fun N _ s z =>
      let w := s + star z
      let P := (2 / (N.totient : ℂ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ (-1) = -1),
          logDeriv N χ s * star (logDeriv N χ z)
      let M := (↑(sigma N) : ℂ) * ((Real.pi : ℂ) / N) ^ w *
        (∏' p : ℕ, euler N w p) * riemannZeta (1 - w) * gammaRatio s * gammaRatio (star z)
      (P - (∑' n : ℕ, diagonal N w n) - M) / ((1 + s) * (1 + star z))
    let realizes : (N : ℕ) → [NeZero N] → (H N →L[ℂ] H N) → Prop :=
      fun N _ T => ∀ s z : ℂ, s ∈ strip N → z ∈ strip N →
        Summable (fun n => ‖diagonal N (s + star z) n‖) ∧
        Multipliable (euler N (s + star z)) ∧
        (∀ χ : DirichletCharacter ℂ N, χ (-1) = -1 →
          χ.LFunction (1 / 2 + s) ≠ 0 ∧ χ.LFunction (1 / 2 + z) ≠ 0) ∧
        (∀ v : H N, MeasureTheory.Integrable (evalIntegrand N v s) ∧
          MeasureTheory.Integrable (evalIntegrand N v z)) ∧
        ∃ k : H N, (∀ v : H N, eval N v z = inner ℂ k v) ∧ eval N (T k) s = kernel N s z
    let X : ℕ → ℕ → ℝ := fun N m => ((N : ℝ)^m)^2
    let taper : ℝ → ℕ → ℝ := fun X n =>
      if (n : ℝ) ≤ Real.sqrt X then 1
      else if (n : ℝ) ≤ X then Real.log (X / n) / Real.log (Real.sqrt X)
      else 0
    let gramColumn : (N : ℕ) → [NeZero N] → ℕ → DirichletCharacter ℂ N → ℂ → ℂ :=
      fun N _ m χ s =>
        ∑ n ∈ Finset.Icc 1 ⌊X N m⌋₊,
          (↑(ArithmeticFunction.vonMangoldt n) : ℂ)*χ n*(n : ℂ)^(-(1/2+s))*
            (↑(taper (X N m) n) : ℂ)
    let cutoffKernel : (N : ℕ) → [NeZero N] → ℕ → ℂ → ℂ → ℂ := fun N _ m s z =>
      let w := s + star z
      let P := (2 / (N.totient : ℂ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ (-1) = -1),
          gramColumn N m χ s * star (gramColumn N m χ z)
      let diag := ∑ n ∈ Finset.Icc 1 ⌊X N m⌋₊,
        (↑(taper (X N m) n) : ℂ)^2 * diagonal N w n
      let M := (↑(sigma N) : ℂ) * ((Real.pi : ℂ) / N) ^ w *
        (∏' p : ℕ, euler N w p) * riemannZeta (1 - w) * gammaRatio s * gammaRatio (star z)
      (P - diag - M) / ((1 + s) * (1 + star z))
    let cutoffRealizes : (N : ℕ) → [NeZero N] → ℕ → (H N →L[ℂ] H N) → Prop :=
      fun N _ m T => ∀ s z : ℂ, s ∈ strip N → z ∈ strip N →
        Multipliable (euler N (s + star z)) ∧
        (∀ v : H N, MeasureTheory.Integrable (evalIntegrand N v s) ∧
          MeasureTheory.Integrable (evalIntegrand N v z)) ∧
        ∃ k : H N, (∀ v : H N, eval N v z = inner ℂ k v) ∧ eval N (T k) s = cutoffKernel N m s z
    let y : ℝ → ℝ := fun u => 8 * (u - 1 / 2)
    let b : ℝ → ℝ := fun u => if |y u| < 1 then Real.exp (-1 / (1 - y u ^ 2)) else 0
    let bMass : ℝ := ∫ u : ℝ, b u ^ 2
    let mean : ℝ := (∫ u : ℝ, y u ^ 2 * b u ^ 2) / bMass
    let g : ℝ → ℝ := fun u => (y u ^ 2 - mean) * b u
    let gMass : ℝ := ∫ u : ℝ, g u ^ 2
    let f0 : ℝ → ℝ := fun u => b u / Real.sqrt bMass
    let f1 : ℝ → ℝ := fun u => g u / Real.sqrt gMass
    let D : (ℝ → ℝ) → ℝ → ℝ := fun f u => f u / 2 - u * deriv f u
    let U : ℝ := Real.exp 2 / (2 * Real.pi) *
      ((∫ u in Set.Ioi (0 : ℝ), D f0 u ^ 2) + ∫ u in Set.Ioi (0 : ℝ), D f1 u ^ 2)
    let riesz : (N : ℕ) → (ℝ → ℝ) → H N → Prop := fun N f v =>
      Filter.EventuallyEq (MeasureTheory.ae (measure N)) (fun τ : ℝ => v τ)
        (fun τ : ℝ =>
          let u := Real.exp (-τ) / N
          (↑(Real.sqrt u * D f u / (Real.sqrt (2 * Real.pi) * hardyWeight N τ)) : ℂ))
    Multipliable twin ∧ 0 < bMass ∧ 0 < gMass ∧ 0 < U ∧
      ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) [NeZero N], Even N →
        Real.exp 10 < (N:ℝ) → localGRH N →
        ∀ m : ℕ, 1 ≤ m → 18 * Real.log (Real.log N) ≤ (m:ℝ) →
          ∃ A : H N →L[ℂ] H N, cutoffRealizes N m A ∧ IsSelfAdjoint A ∧
            ∀ T : H N →L[ℂ] H N, realizes N T → IsSelfAdjoint T →
              ∀ v₀ v₁ : H N, riesz N f0 v₀ → riesz N f1 v₁ →
                ‖(T-A) v₀‖ + ‖(T-A) v₁‖ ≤ K/(Real.log N)^16) := by
  classical
  obtain ⟨K, hK, hcore⟩ := BPC.core
  refine ⟨GoldbachSpectral.twin_convergence.1, BPC.bMass_pos, BPC.gMass_pos, BPC.Uc_pos, K, hK, ?_⟩
  intro N inst even big grh m hm1 hm18
  obtain ⟨A, hA, hAsa, hrest⟩ := hcore N even big grh m hm1 hm18
  refine ⟨A, ?_, hAsa, ?_⟩
  · intro s z hs hz
    change s ∈ strip (alpha N) beta at hs
    change z ∈ strip (alpha N) beta at hz
    have hw : 0 < (s + star z).re := by
      have h1 := hs.1
      have h2 := hz.1
      have hzRe : (star z).re = z.re := rfl
      rw [Complex.add_re, hzRe]
      linarith [large_alpha_pos big]
    have hsubset : ({s + star z} : Set ℂ) ⊆ {w : ℂ | 0 < w.re} :=
      Set.singleton_subset_iff.mpr hw
    have heuler := (densityEulerProduct_hasProdUniformlyOn N {s + star z}
      isCompact_singleton hsubset).hasProd (Set.mem_singleton _)
    refine ⟨?_, ?_, evaluationVector z, evaluationVector_spec hz, hA s z hs hz⟩
    · convert heuler.multipliable using 1
      funext p
      by_cases hp : p.Prime ∧ 2 < p ∧ ¬ p ∣ N
      · simp only [densityEulerTerm, ite_eq_left hp]
      · simp only [densityEulerTerm, ite_eq_right hp, add_zero]
    · intro v
      exact ⟨fourierLaplace_integrable v hs, fourierLaplace_integrable v hz⟩
  · intro T hT hTsa v₀ v₁ h0 h1
    exact hrest T (fun s z hs hz => (hT s z hs hz).2.2.2.2) hTsa v₀ v₁ h0 h1
