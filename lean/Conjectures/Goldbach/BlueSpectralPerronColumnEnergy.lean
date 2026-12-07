import Mathlib
import Conjectures.Goldbach.LiLiuHypothesisSRefutation
import Conjectures.Goldbach.GrhProgressionError

open ConditionalGoldbach MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace BPE

/-! ### The objects of the statement -/

def XX (N m : ℕ) : ℝ := ((N : ℝ) ^ m) ^ 2

def taper : ℝ → ℕ → ℝ := by
  classical
  exact fun X n =>
    if (n : ℝ) ≤ Real.sqrt X then 1
    else if (n : ℝ) ≤ X then Real.log (X / n) / Real.log (Real.sqrt X)
    else 0

def column (N : ℕ) [NeZero N] (m : ℕ) (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊XX N m⌋₊,
    (↑(ArithmeticFunction.vonMangoldt n) : ℂ) * χ n * (n : ℂ) ^ (-(1 / 2 + s)) *
      (↑(taper (XX N m) n) : ℂ)

def errF (N : ℕ) [NeZero N] (m : ℕ) (χ : DirichletCharacter ℂ N) (σ t : ℝ) : ℝ :=
  ‖(-deriv χ.LFunction (1 / 2 + line σ t) / χ.LFunction (1 / 2 + line σ t) -
    column N m χ (line σ t)) / (1 + line σ t)‖ ^ 2

/-! ### Carried from the Perron cutoff file -/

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

def Jdecay : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-(3 / 2 : ℝ))

theorem Jdecay_nonneg : 0 ≤ Jdecay := integral_nonneg (fun t => by positivity)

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

/-! ### The Perron kernel of the taper -/

def Y2 (N m : ℕ) : ℝ := (N : ℝ) ^ m

def LXr (N m : ℕ) : ℝ := m * Real.log N

def f0 (N m : ℕ) (u : ℂ) : ℂ := ((XX N m : ℝ) : ℂ) ^ u - ((Y2 N m : ℝ) : ℂ) ^ u

def Kc (N m : ℕ) (u : ℂ) : ℂ := f0 N m u / (((LXr N m : ℝ) : ℂ) * u ^ 2)

def K1 (N m : ℕ) (w z : ℂ) : ℂ := dslope (f0 N m) 0 (z - w) / ((LXr N m : ℝ) : ℂ)

theorem Y2_ge {N m : ℕ} (hN : 2 ≤ N) (hm : 1 ≤ m) : (2 : ℝ) ≤ Y2 N m := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  unfold Y2
  calc (2 : ℝ) ≤ N := hN'
    _ = (N : ℝ) ^ 1 := (pow_one _).symm
    _ ≤ (N : ℝ) ^ m := pow_le_pow_right₀ (by linarith) hm

theorem XX_eq (N m : ℕ) : XX N m = Y2 N m ^ 2 := rfl

theorem XX_ge_Y2 {N m : ℕ} (hN : 2 ≤ N) (hm : 1 ≤ m) : Y2 N m ≤ XX N m := by
  have h := Y2_ge hN hm
  rw [XX_eq]
  nlinarith

theorem LXr_pos {N m : ℕ} (hN : 2 ≤ N) (hm : 1 ≤ m) : 0 < LXr N m := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  unfold LXr
  exact mul_pos hm' (Real.log_pos (by linarith))

theorem log_Y2 (N m : ℕ) : Real.log (Y2 N m) = LXr N m := by
  unfold Y2 LXr
  rw [Real.log_pow]

theorem log_XX (N m : ℕ) : Real.log (XX N m) = 2 * LXr N m := by
  rw [XX_eq, Real.log_pow, log_Y2]
  push_cast
  ring

theorem f0_zero (N m : ℕ) : f0 N m 0 = 0 := by
  unfold f0
  simp

theorem f0_differentiable {N m : ℕ} (hN : 2 ≤ N) (hm : 1 ≤ m) : Differentiable ℂ (f0 N m) := by
  have h2 := Y2_ge hN hm
  have hX := XX_ge_Y2 hN hm
  have hY : ((Y2 N m : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hXc : ((XX N m : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  unfold f0
  exact (differentiable_id.const_cpow (Or.inl hXc)).sub (differentiable_id.const_cpow (Or.inl hY))

theorem f0_deriv_zero {N m : ℕ} (hN : 2 ≤ N) (hm : 1 ≤ m) :
    deriv (f0 N m) 0 = ((LXr N m : ℝ) : ℂ) := by
  have h2 := Y2_ge hN hm
  have hX := XX_ge_Y2 hN hm
  have hY : ((Y2 N m : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hXc : ((XX N m : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have h1 := (hasDerivAt_id (0 : ℂ)).const_cpow (c := ((XX N m : ℝ) : ℂ)) (Or.inl hXc)
  have h3 := (hasDerivAt_id (0 : ℂ)).const_cpow (c := ((Y2 N m : ℝ) : ℂ)) (Or.inl hY)
  have h5 : HasDerivAt (f0 N m) (((XX N m : ℝ) : ℂ) ^ id (0 : ℂ) * Complex.log ((XX N m : ℝ) : ℂ) * 1 -
      ((Y2 N m : ℝ) : ℂ) ^ id (0 : ℂ) * Complex.log ((Y2 N m : ℝ) : ℂ) * 1) 0 := h1.sub h3
  rw [h5.deriv]
  simp only [id_eq, Complex.cpow_zero, one_mul, mul_one]
  rw [← Complex.ofReal_log (by linarith), ← Complex.ofReal_log (by linarith), log_XX, log_Y2]
  push_cast
  ring

theorem K1_analytic {N m : ℕ} (hN : 2 ≤ N) (hm : 1 ≤ m) (w : ℂ) (U : Set ℂ) :
    AnalyticOnNhd ℂ (K1 N m w) U := by
  intro z _
  have hf : AnalyticAt ℂ (f0 N m) (z - w) := (f0_differentiable hN hm).analyticAt _
  have h1 : AnalyticAt ℂ (dslope (f0 N m) 0) (z - w) := hf.dslope 0
  have h2 : AnalyticAt ℂ (fun z : ℂ => z - w) z := analyticAt_id.sub analyticAt_const
  have h3 : AnalyticAt ℂ (fun z : ℂ => dslope (f0 N m) 0 (z - w)) z :=
    AnalyticAt.comp (g := dslope (f0 N m) 0) (f := fun z : ℂ => z - w) h1 h2
  exact h3.div analyticAt_const
    (Complex.ofReal_ne_zero.mpr (LXr_pos hN hm).ne')

theorem K1_self {N m : ℕ} (hN : 2 ≤ N) (hm : 1 ≤ m) (w : ℂ) : K1 N m w w = 1 := by
  unfold K1
  rw [sub_self, dslope_same, f0_deriv_zero hN hm]
  exact div_self (Complex.ofReal_ne_zero.mpr (LXr_pos hN hm).ne')

theorem K1_div (N m : ℕ) (w z : ℂ) : K1 N m w z / (z - w) = Kc N m (z - w) := by
  by_cases h : z = w
  · rw [h, sub_self, div_zero]
    unfold Kc
    simp
  · have hu : z - w ≠ 0 := sub_ne_zero.mpr h
    unfold K1 Kc
    rw [dslope_of_ne _ hu, slope_def_field, f0_zero, sub_zero, sub_zero]
    field_simp

theorem f0_norm_le {N m : ℕ} (hN : 2 ≤ N) (hm : 1 ≤ m) (u : ℂ) :
    ‖f0 N m u‖ ≤ XX N m ^ u.re + Y2 N m ^ u.re := by
  have h2 := Y2_ge hN hm
  have hX := XX_ge_Y2 hN hm
  unfold f0
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), Complex.norm_cpow_eq_rpow_re_of_pos
    (by linarith)]

theorem Kc_norm (N m : ℕ) (u : ℂ) :
    ‖Kc N m u‖ = ‖f0 N m u‖ / (|LXr N m| * ‖u‖ ^ 2) := by
  unfold Kc
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]

theorem Kc_norm_left {N m : ℕ} (hN : 2 ≤ N) (hm : 1 ≤ m) (u : ℂ) (hu : u.re ≤ 0) :
    ‖Kc N m u‖ ≤ 2 * Y2 N m ^ u.re / (LXr N m * ‖u‖ ^ 2) := by
  have h2 := Y2_ge hN hm
  have hX := XX_ge_Y2 hN hm
  have hL := LXr_pos hN hm
  rw [Kc_norm, abs_of_pos hL]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h1 : XX N m ^ u.re ≤ Y2 N m ^ u.re :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hX hu
  linarith [f0_norm_le hN hm u]

theorem Kc_norm_gen {N m : ℕ} (hN : 2 ≤ N) (hm : 1 ≤ m) (u : ℂ) (hu : u.re ≤ 2) :
    ‖Kc N m u‖ ≤ 2 * XX N m ^ (2 : ℝ) / (LXr N m * ‖u‖ ^ 2) := by
  have h2 := Y2_ge hN hm
  have hX := XX_ge_Y2 hN hm
  have hL := LXr_pos hN hm
  rw [Kc_norm, abs_of_pos hL]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h1 : XX N m ^ u.re ≤ XX N m ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hu
  have h3 : Y2 N m ^ u.re ≤ Y2 N m ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hu
  have h4 : Y2 N m ^ (2 : ℝ) ≤ XX N m ^ (2 : ℝ) :=
    Real.rpow_le_rpow (by linarith) hX (by norm_num)
  linarith [f0_norm_le hN hm u]

/-! ### The taper as a difference of logarithmic ramps -/

def lrampC (Y t : ℝ) : ℂ := ((max (Real.log (Y / t)) 0 : ℝ) : ℂ)

def Tc (N m : ℕ) (t : ℝ) : ℂ :=
  (lrampC (XX N m) t - lrampC (Y2 N m) t) / ((LXr N m : ℝ) : ℂ)

theorem taper_eq_Tc {N m : ℕ} (hN : 2 ≤ N) (hm : 1 ≤ m) {n : ℕ} (hn : 1 ≤ n) :
    ((taper (XX N m) n : ℝ) : ℂ) = Tc N m n := by
  have h2 := Y2_ge hN hm
  have hX := XX_ge_Y2 hN hm
  have hL := LXr_pos hN hm
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : Real.sqrt (XX N m) = Y2 N m := XX_sqrt N m
  have hXpos : 0 < XX N m := by linarith
  have hYpos : 0 < Y2 N m := by linarith
  have hlx : Real.log (XX N m / n) = 2 * LXr N m - Real.log n := by
    rw [Real.log_div hXpos.ne' hnR.ne', log_XX]
  have hly : Real.log (Y2 N m / n) = LXr N m - Real.log n := by
    rw [Real.log_div hYpos.ne' hnR.ne', log_Y2]
  unfold Tc lrampC
  rw [← Complex.ofReal_sub, ← Complex.ofReal_div]
  congr 1
  rw [hlx, hly]
  by_cases h1 : (n : ℝ) ≤ Real.sqrt (XX N m)
  · rw [taper_of_le h1]
    have h3 : Real.log n ≤ LXr N m := by
      rw [← log_Y2, ← hsq]
      exact Real.log_le_log hnR h1
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    field_simp
    ring
  · by_cases h3 : (n : ℝ) ≤ XX N m
    · have h4 : LXr N m < Real.log n := by
        rw [← log_Y2, ← hsq]
        exact Real.log_lt_log (by rw [hsq]; exact hYpos) (not_le.mp h1)
      have h5 : Real.log n ≤ 2 * LXr N m := by
        rw [← log_XX]
        exact Real.log_le_log hnR h3
      have ht : taper (XX N m) n = Real.log (XX N m / n) / Real.log (Real.sqrt (XX N m)) := by
        unfold taper
        rw [ite_eq_right h1, ite_eq_left h3]
      rw [ht, hsq, log_Y2, hlx, max_eq_left (by linarith), max_eq_right (by linarith), sub_zero]
    · have h4 : 2 * LXr N m < Real.log n := by
        rw [← log_XX]
        exact Real.log_lt_log hXpos (not_le.mp h3)
      rw [taper_of_gt (by linarith) (not_le.mp h3), max_eq_right (by linarith),
        max_eq_right (by linarith)]
      simp

/-! ### Mellin transform of the ramps and inversion -/

def ind1 : ℝ → ℂ := Set.indicator (Ioc (0 : ℝ) 1) (fun _ => (1 : ℂ))

theorem lramp_one_eq : EqOn (lrampC 1) (fun t : ℝ => -(Real.log t • ind1 t)) (Ioi 0) := by
  intro t ht
  have ht0 : 0 < t := ht
  change lrampC 1 t = -(Real.log t • ind1 t)
  unfold lrampC ind1
  rw [Real.log_div one_ne_zero ht0.ne', Real.log_one, zero_sub]
  by_cases h1 : t ≤ 1
  · have hm : t ∈ Ioc (0 : ℝ) 1 := ⟨ht0, h1⟩
    have hl : Real.log t ≤ 0 := Real.log_nonpos ht0.le h1
    rw [Set.indicator_of_mem hm, max_eq_left (by linarith)]
    simp
  · have hm : t ∉ Ioc (0 : ℝ) 1 := fun h => h1 h.2
    have hl : 0 < Real.log t := Real.log_pos (not_le.mp h1)
    rw [Set.indicator_of_notMem hm, max_eq_right (by linarith)]
    simp

theorem mellin_log_ind1 {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (fun t : ℝ => Real.log t • ind1 t) s ∧
      mellin (fun t : ℝ => Real.log t • ind1 t) s = -(s ^ 2)⁻¹ := by
  have hint : Integrable ind1 := by
    unfold ind1
    exact (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc
  have hnorm : ∀ t : ℝ, ‖ind1 t‖ ≤ 1 := by
    intro t
    unfold ind1
    by_cases h : t ∈ Ioc (0 : ℝ) 1
    · rw [Set.indicator_of_mem h, norm_one]
    · rw [Set.indicator_of_notMem h, norm_zero]
      norm_num
  have htop : ind1 =O[Filter.atTop] (fun t : ℝ => t ^ (-(s.re + 1))) := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with t ht
    have hm : t ∉ Ioc (0 : ℝ) 1 := fun h => (not_le.mpr ht) h.2
    unfold ind1
    rw [Set.indicator_of_notMem hm, norm_zero]
    positivity
  have hbot : ind1 =O[nhdsWithin 0 (Ioi 0)] (fun t : ℝ => t ^ (-(0 : ℝ))) := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [] with t
    rw [neg_zero, Real.rpow_zero, norm_one, mul_one]
    exact hnorm t
  have hd := mellin_hasDerivAt_of_isBigO_rpow (f := ind1) (a := s.re + 1) (b := 0)
    (hint.locallyIntegrable.locallyIntegrableOn _) htop (by linarith) hbot hs
  refine ⟨hd.1, ?_⟩
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hs
    simp at hs
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hev : (fun z : ℂ => z⁻¹) =ᶠ[nhds s] mellin ind1 := by
    filter_upwards [hopen.mem_nhds hs] with z hz
    have h1 := (hasMellin_one_Ioc (s := z) hz).2
    change mellin ind1 z = 1 / z at h1
    rw [h1, one_div]
  exact (hd.2.congr_of_eventuallyEq hev).unique (hasDerivAt_inv hs0)

theorem lramp_one_hasMellin {s : ℂ} (hs : 0 < s.re) : HasMellin (lrampC 1) s (1 / s ^ 2) := by
  obtain ⟨hc, hv⟩ := mellin_log_ind1 hs
  have heqMul : EqOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • lrampC 1 t)
      (fun t : ℝ => (t : ℂ) ^ (s - 1) • (-(Real.log t • ind1 t))) (Ioi 0) :=
    fun t ht => congrArg (fun w : ℂ => (t : ℂ) ^ (s - 1) • w) (lramp_one_eq ht)
  have hneg : MellinConvergent (fun t : ℝ => -(Real.log t • ind1 t)) s := by
    have h := hc.neg
    unfold MellinConvergent at h ⊢
    refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp
  refine ⟨(integrableOn_congr_fun heqMul measurableSet_Ioi).2 hneg, ?_⟩
  calc mellin (lrampC 1) s
      = ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) • (-(Real.log t • ind1 t)) :=
        setIntegral_congr_fun measurableSet_Ioi heqMul
    _ = -mellin (fun t : ℝ => Real.log t • ind1 t) s := by
        unfold mellin
        rw [← integral_neg]
        congr 1
        funext t
        simp
    _ = 1 / s ^ 2 := by
        rw [hv, neg_neg, one_div]

theorem lramp_hasMellin {Y : ℝ} (hY : 0 < Y) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (lrampC Y) s ((Y : ℂ) ^ s / s ^ 2) := by
  have h1 := lramp_one_hasMellin hs
  have hYinv : 0 < Y⁻¹ := inv_pos.mpr hY
  have hscale : lrampC Y = fun t => lrampC 1 (Y⁻¹ * t) := by
    funext t
    unfold lrampC
    congr 3
    rw [one_div, mul_inv, inv_inv, div_eq_mul_inv]
  have hscaled := (MellinConvergent.comp_mul_left hYinv).mpr h1.1
  refine ⟨hscale ▸ hscaled, ?_⟩
  rw [hscale, mellin_comp_mul_left _ _ hYinv, h1.2, Complex.ofReal_inv,
    Complex.inv_cpow_ofReal_nonneg hY.le, Complex.cpow_neg, inv_inv]
  simp only [smul_eq_mul]
  ring

theorem Tc_hasMellin {N m : ℕ} (hN : 2 ≤ N) (hm : 1 ≤ m) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (Tc N m) s (Kc N m s) := by
  have h2 := Y2_ge hN hm
  have hX := XX_ge_Y2 hN hm
  have hA := lramp_hasMellin (Y := XX N m) (by linarith) hs
  have hB := lramp_hasMellin (Y := Y2 N m) (by linarith) hs
  have hsub := hasMellin_sub hA.1 hB.1
  refine ⟨hsub.1.div_const _, ?_⟩
  change mellin (fun t => (lrampC (XX N m) t - lrampC (Y2 N m) t) / ((LXr N m : ℝ) : ℂ)) s = _
  rw [mellin_div_const, hsub.2, hA.2, hB.2, ← sub_div, div_div]
  unfold Kc f0
  congr 1
  ring

theorem lramp_continuousAt (Y : ℝ) {t : ℝ} (ht : 0 < t) : ContinuousAt (lrampC Y) t := by
  unfold lrampC
  by_cases hY : Y = 0
  · have h : (fun t : ℝ => ((max (Real.log (Y / t)) 0 : ℝ) : ℂ)) = fun _ => (0 : ℂ) := by
      funext x
      rw [hY, zero_div, Real.log_zero]
      simp
    rw [h]
    exact continuousAt_const
  · have hmax : Continuous (fun x : ℝ => max x 0) := continuous_id.max continuous_const
    have hlog : ContinuousAt (fun t : ℝ => Real.log (Y / t)) t :=
      (Real.continuousAt_log (div_ne_zero hY ht.ne')).comp
        (continuousAt_const.div continuousAt_id ht.ne')
    exact Complex.continuous_ofReal.continuousAt.comp (hmax.continuousAt.comp hlog)

theorem Tc_continuousAt (N m : ℕ) {t : ℝ} (ht : 0 < t) : ContinuousAt (Tc N m) t := by
  unfold Tc
  exact ((lramp_continuousAt _ ht).sub (lramp_continuousAt _ ht)).div_const _

theorem Kc_line_continuous {N m : ℕ} (hN : 2 ≤ N) (hm : 1 ≤ m) (c : ℂ) (hc : c.re ≠ 0) :
    Continuous (fun y : ℝ => Kc N m (c + (y : ℂ) * Complex.I)) := by
  have hL := LXr_pos hN hm
  have hline : Continuous (fun y : ℝ => c + (y : ℂ) * Complex.I) := by fun_prop
  have hne : ∀ y : ℝ, c + (y : ℂ) * Complex.I ≠ 0 := by
    intro y h
    have h2 := congrArg Complex.re h
    simp at h2
    exact hc h2
  unfold Kc
  apply Continuous.div ((f0_differentiable hN hm).continuous.comp hline)
  · exact continuous_const.mul (hline.pow 2)
  · intro y
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hL.ne') (pow_ne_zero 2 (hne y))

theorem Kc_line_bound {N m : ℕ} (hN : 2 ≤ N) (hm : 1 ≤ m) (c : ℂ) (hc : c.re ≤ 2) (y : ℝ) :
    ‖Kc N m (c + (y : ℂ) * Complex.I)‖ ≤
      2 * XX N m ^ (2 : ℝ) / LXr N m * (c.re ^ 2 + (y + c.im) ^ 2)⁻¹ := by
  have hL := LXr_pos hN hm
  have hre : (c + (y : ℂ) * Complex.I).re = c.re := by simp
  have him : (c + (y : ℂ) * Complex.I).im = y + c.im := by
    simp
    ring
  have h := Kc_norm_gen hN hm (c + (y : ℂ) * Complex.I) (by rw [hre]; exact hc)
  have hsq : ‖c + (y : ℂ) * Complex.I‖ ^ 2 = c.re ^ 2 + (y + c.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    ring
  rw [hsq] at h
  refine h.trans (le_of_eq ?_)
  rw [div_mul_eq_div_div, div_eq_mul_inv (2 * XX N m ^ (2 : ℝ) / LXr N m)]

theorem Kc_line_integrable {N m : ℕ} (hN : 2 ≤ N) (hm : 1 ≤ m) (c : ℂ) (hc0 : c.re ≠ 0)
    (hc : c.re ≤ 2) : Integrable (fun y : ℝ => Kc N m (c + (y : ℂ) * Complex.I)) := by
  have hpos : 0 < |c.re| := abs_pos.mpr hc0
  have hb := (cauchy_integrable hpos (-c.im)).const_mul (2 * XX N m ^ (2 : ℝ) / LXr N m)
  refine hb.mono' (Kc_line_continuous hN hm c hc0).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun y => ?_))
  have h := Kc_line_bound hN hm c hc y
  rw [sq_abs, sub_neg_eq_add]
  exact h

theorem taper_inversion {N m : ℕ} (hN : 2 ≤ N) (hm : 1 ≤ m) {c : ℝ} (hc : 0 < c) (hc2 : c ≤ 2)
    {n : ℕ} (hn : 1 ≤ n) :
    (1 / (2 * Real.pi)) • ∫ y : ℝ, ((n : ℝ) : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I)) •
      Kc N m ((c : ℂ) + (y : ℂ) * Complex.I) = ((taper (XX N m) n : ℝ) : ℂ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hline (y : ℝ) : mellin (Tc N m) ((c : ℂ) + (y : ℂ) * Complex.I) =
      Kc N m ((c : ℂ) + (y : ℂ) * Complex.I) :=
    (Tc_hasMellin hN hm (by simpa using hc)).2
  have hvert : Complex.VerticalIntegrable (mellin (Tc N m)) c := by
    unfold Complex.VerticalIntegrable
    simp only [hline]
    exact Kc_line_integrable hN hm (c : ℂ) (by simpa using hc.ne') (by simpa using hc2)
  have hmc := (Tc_hasMellin hN hm (s := (c : ℂ)) (by simpa using hc)).1
  have hi := mellinInv_mellin_eq c (Tc N m) hnR hmc hvert (Tc_continuousAt N m hnR)
  rw [taper_eq_Tc hN hm hn]
  simpa only [mellinInv, hline] using hi

/-! ### The Perron formula for the tapered column -/

theorem logDeriv_analyticAt {N : ℕ} [NeZero N] (χ : Character N) (hχ : χ ≠ 1) {z : ℂ}
    (hz : χ.LFunction z ≠ 0) : AnalyticAt ℂ (logDeriv χ.LFunction) z := by
  have hF : AnalyticAt ℂ χ.LFunction z :=
    (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
  simpa only [logDeriv, Pi.div_apply] using hF.deriv.div hF hz

theorem neg_logDeriv_eq_tsum {N : ℕ} [NeZero N] (χ : Character N) {z : ℂ} (hz : 1 < z.re) :
    -logDeriv χ.LFunction z =
      ∑' n : ℕ, (↑(ArithmeticFunction.vonMangoldt n) : ℂ) * χ n / (n : ℂ) ^ z := by
  have h := logDerivative_eq_neg_tsum χ (s := z - 1 / 2)
    (by simp only [Complex.sub_re]; norm_num; linarith)
  have hz2 : (1 / 2 : ℂ) + (z - 1 / 2) = z := by ring
  rw [logDerivative, hz2] at h
  rw [logDeriv_apply, h, neg_neg]

theorem terms_summable {N : ℕ} [NeZero N] (χ : Character N) {z : ℂ} (hz : 1 < z.re) :
    Summable (fun n : ℕ => (↑(ArithmeticFunction.vonMangoldt n) : ℂ) * χ n / (n : ℂ) ^ z) := by
  have h := summable_logDerivative_terms χ (s := z - 1 / 2)
    (by simp only [Complex.sub_re]; norm_num; linarith)
  have hz2 : (1 / 2 : ℂ) + (z - 1 / 2) = z := by ring
  rw [hz2] at h
  exact h

theorem term_norm {N : ℕ} [NeZero N] (χ : Character N) (n : ℕ) (z : ℂ) :
    ‖(↑(ArithmeticFunction.vonMangoldt n) : ℂ) * χ n / (n : ℂ) ^ z‖ =
      ‖(↑(ArithmeticFunction.vonMangoldt n) : ℂ) * χ n‖ * ‖((n : ℂ) ^ z)⁻¹‖ := by
  rw [div_eq_mul_inv, norm_mul]

theorem cpow_inv_norm {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    ‖((n : ℂ) ^ z)⁻¹‖ = (n : ℝ) ^ (-z.re) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [norm_inv, Complex.norm_natCast_cpow_of_pos hn, Real.rpow_neg hnR.le]

set_option maxHeartbeats 1000000 in
theorem perron (N : ℕ) [NeZero N] (m : ℕ) (hN : 2 ≤ N) (hm : 1 ≤ m) (χ : Character N)
    (hχ : χ ≠ 1) (s : ℂ) (hs0 : 0 ≤ s.re) (hs1 : s.re ≤ 1) :
    Integrable (fun y : ℝ => -logDeriv χ.LFunction (2 + (y : ℂ) * Complex.I) *
      Kc N m (2 + (y : ℂ) * Complex.I - (1 / 2 + s))) ∧
    (1 / (2 * Real.pi)) • ∫ y : ℝ, (-logDeriv χ.LFunction (2 + (y : ℂ) * Complex.I) *
      Kc N m (2 + (y : ℂ) * Complex.I - (1 / 2 + s))) = column N m χ s := by
  set w : ℂ := 1 / 2 + s with hw
  have hwre : w.re = 1 / 2 + s.re := by
    rw [hw]
    simp
  set c : ℝ := 2 - w.re with hc
  have hc0 : 0 < c := by rw [hc, hwre]; linarith
  have hc2 : c ≤ 2 := by rw [hc, hwre]; linarith
  set t : ℝ := w.im with ht
  have hX1 := XX_gt_one hN hm
  let a : ℕ → ℂ := fun n => (↑(ArithmeticFunction.vonMangoldt n) : ℂ) * χ n
  have ha0 : a 0 = 0 := by simp [a]
  have hzre : ∀ y : ℝ, (2 + (y : ℂ) * Complex.I).re = 2 := fun y => by simp
  have hshift : ∀ y : ℝ, 2 + (y : ℂ) * Complex.I - w = (c : ℂ) + ((y - t : ℝ) : ℂ) * Complex.I := by
    intro y
    apply Complex.ext
    · simp [hc]
    · simp [ht]
  have hKint : Integrable (fun y : ℝ => Kc N m (2 + (y : ℂ) * Complex.I - w)) := by
    have h1 := Kc_line_integrable hN hm (c : ℂ) (by simpa using hc0.ne') (by simpa using hc2)
    have h2 := h1.comp_sub_right t
    refine h2.congr (Filter.Eventually.of_forall (fun y => ?_))
    simp only [hshift]
  let IK : ℝ := ∫ y : ℝ, ‖Kc N m (2 + (y : ℂ) * Complex.I - w)‖
  let Fn : ℕ → ℝ → ℂ := fun n y =>
    a n / (n : ℂ) ^ (2 + (y : ℂ) * Complex.I) * Kc N m (2 + (y : ℂ) * Complex.I - w)
  have hcont : ∀ n : ℕ, 1 ≤ n → Continuous (fun y : ℝ => a n / (n : ℂ) ^ (2 + (y : ℂ) * Complex.I)) := by
    intro n hn
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    apply Continuous.div continuous_const
    · exact Continuous.const_cpow (by fun_prop) (Or.inl hn0)
    · intro y
      exact (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by
        intro h
        have := congrArg Complex.re h
        simp at this)).mpr hn0
  have hnormn : ∀ n : ℕ, 1 ≤ n → ∀ y : ℝ,
      ‖a n / (n : ℂ) ^ (2 + (y : ℂ) * Complex.I)‖ = ‖a n‖ * (n : ℝ) ^ (-(2 : ℝ)) := by
    intro n hn y
    rw [div_eq_mul_inv, norm_mul, cpow_inv_norm hn, hzre]
  have hFint : ∀ n : ℕ, Integrable (Fn n) := by
    intro n
    rcases Nat.eq_zero_or_pos n with h | h
    · have hz : Fn n = fun _ => 0 := by
        funext y
        simp only [Fn, h, ha0, zero_div, zero_mul]
      rw [hz]
      exact integrable_zero _ _ _
    · exact hKint.bdd_mul (hcont n h).aestronglyMeasurable
        (Filter.Eventually.of_forall (fun y => le_of_eq (hnormn n h y)))
  have hFnorm : ∀ n : ℕ, ∫ y : ℝ, ‖Fn n y‖ = ‖a n‖ * (n : ℝ) ^ (-(2 : ℝ)) * IK := by
    intro n
    rcases Nat.eq_zero_or_pos n with h | h
    · simp only [Fn, h, ha0, zero_div, zero_mul, norm_zero, integral_zero]
    · simp only [Fn, norm_mul, hnormn n h]
      rw [integral_const_mul]
  have hsum2 : Summable (fun n : ℕ => ‖a n‖ * (n : ℝ) ^ (-(2 : ℝ))) := by
    have h := (terms_summable χ (z := 2) (by norm_num)).norm
    refine h.congr (fun n => ?_)
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · simp [h0, a]
    · rw [div_eq_mul_inv, norm_mul, cpow_inv_norm h0]
      simp [a]
  have hsumF : Summable (fun n : ℕ => ∫ y : ℝ, ‖Fn n y‖) := by
    simp only [hFnorm]
    exact hsum2.mul_right IK
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hFint hsumF
  have hpt : ∀ y : ℝ, (∑' n : ℕ, Fn n y) =
      -logDeriv χ.LFunction (2 + (y : ℂ) * Complex.I) *
        Kc N m (2 + (y : ℂ) * Complex.I - w) := by
    intro y
    rw [neg_logDeriv_eq_tsum χ (by rw [hzre]; norm_num), ← tsum_mul_right]
  have hmain : ∀ n : ℕ, ∫ y : ℝ, Fn n y =
      (2 * Real.pi : ℝ) • (if n ∈ Finset.Icc 1 ⌊XX N m⌋₊ then
        (↑(ArithmeticFunction.vonMangoldt n) : ℂ) * χ n * (n : ℂ) ^ (-(1 / 2 + s)) *
          (↑(taper (XX N m) n) : ℂ) else 0) := by
    intro n
    rcases Nat.eq_zero_or_pos n with h | h
    · have hmem : n ∉ Finset.Icc 1 ⌊XX N m⌋₊ := by
        rw [h]
        simp
      rw [ite_eq_right hmem, smul_zero]
      simp only [Fn, h, ha0, zero_div, zero_mul, integral_zero]
    · have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have hinv := taper_inversion hN hm hc0 hc2 h
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hint2 : ∫ y : ℝ, ((n : ℝ) : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I)) •
          Kc N m ((c : ℂ) + (y : ℂ) * Complex.I) =
          (2 * Real.pi : ℝ) • ((taper (XX N m) n : ℝ) : ℂ) := by
        rw [← hinv, smul_smul]
        have : (2 * Real.pi) * (1 / (2 * Real.pi)) = 1 := by field_simp
        rw [this, one_smul]
      have hstep : ∀ y : ℝ, Fn n y = a n * (n : ℂ) ^ (-w) *
          (((n : ℝ) : ℂ) ^ (-((c : ℂ) + ((y - t : ℝ) : ℂ) * Complex.I)) •
            Kc N m ((c : ℂ) + ((y - t : ℝ) : ℂ) * Complex.I)) := by
        intro y
        have hsplit : (2 : ℂ) + (y : ℂ) * Complex.I =
            w + ((c : ℂ) + ((y - t : ℝ) : ℂ) * Complex.I) := by
          rw [← hshift y]
          ring
        simp only [Fn]
        rw [hshift y, smul_eq_mul, Complex.ofReal_natCast, div_eq_mul_inv, ← Complex.cpow_neg,
          hsplit, neg_add, Complex.cpow_add _ _ hn0]
        ring
      simp only [hstep]
      rw [integral_const_mul, integral_sub_right_eq_self (fun y : ℝ =>
        ((n : ℝ) : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I)) •
          Kc N m ((c : ℂ) + (y : ℂ) * Complex.I)) t, hint2]
      by_cases hmem : n ∈ Finset.Icc 1 ⌊XX N m⌋₊
      · rw [ite_eq_left hmem]
        simp only [a, Complex.real_smul]
        ring
      · have hgt : XX N m < (n : ℝ) := by
          rw [Finset.mem_Icc, not_and_or] at hmem
          rcases hmem with h1 | h1
          · omega
          · exact Nat.lt_of_floor_lt (not_le.mp h1)
        rw [ite_eq_right hmem, taper_of_gt hX1 hgt]
        simp
  constructor
  · have hcl : Continuous (fun y : ℝ => -logDeriv χ.LFunction (2 + (y : ℂ) * Complex.I)) := by
      apply Continuous.neg
      apply continuous_iff_continuousAt.mpr
      intro y
      have hne : χ.LFunction (2 + (y : ℂ) * Complex.I) ≠ 0 :=
        DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by rw [hzre]; norm_num)
      have hline : Continuous (fun y : ℝ => (2 : ℂ) + (y : ℂ) * Complex.I) := by fun_prop
      exact ContinuousAt.comp (g := logDeriv χ.LFunction)
        (f := fun y : ℝ => (2 : ℂ) + (y : ℂ) * Complex.I)
        (logDeriv_analyticAt χ hχ hne).continuousAt hline.continuousAt
    have hbd : ∀ y : ℝ, ‖-logDeriv χ.LFunction (2 + (y : ℂ) * Complex.I)‖ ≤
        ∑' n : ℕ, ‖a n‖ * (n : ℝ) ^ (-(2 : ℝ)) := by
      intro y
      rw [neg_logDeriv_eq_tsum χ (by rw [hzre]; norm_num)]
      have hs3 : Summable (fun n : ℕ => ‖a n / (n : ℂ) ^ (2 + (y : ℂ) * Complex.I)‖) :=
        (terms_summable χ (by rw [hzre]; norm_num)).norm
      refine (norm_tsum_le_tsum_norm hs3).trans (le_of_eq ?_)
      apply tsum_congr
      intro n
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · simp [h0, a]
      · exact hnormn n h0 y
    exact hKint.bdd_mul hcl.aestronglyMeasurable (Filter.Eventually.of_forall hbd)
  · have h1 : (∫ y : ℝ, (-logDeriv χ.LFunction (2 + (y : ℂ) * Complex.I) *
        Kc N m (2 + (y : ℂ) * Complex.I - w))) = ∫ y : ℝ, ∑' n : ℕ, Fn n y := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun y => (hpt y).symm)
    rw [h1, ← hswap]
    simp only [hmain]
    rw [tsum_eq_sum (s := Finset.Icc 1 ⌊XX N m⌋₊) (fun n hn => by rw [ite_eq_right hn, smul_zero]),
      ← Finset.smul_sum, smul_smul]
    have hpi : (1 / (2 * Real.pi)) * (2 * Real.pi) = 1 := by
      field_simp
    rw [hpi, one_smul]
    unfold column
    apply Finset.sum_congr rfl
    intro n hn
    rw [ite_eq_left hn]

/-! ### Zeros of one L-function under local GRH -/

theorem regL_eq {N : ℕ} [NeZero N] (χ : Character N) (hχ : χ ≠ 1) :
    Goldbach.regularizedL χ = χ.LFunction := by
  funext z
  simp only [Goldbach.regularizedL, hχ, ite_false]

theorem zero_line {N : ℕ} [NeZero N] (grh : GRH N) (χ : Character N) (hχ : χ ≠ 1) :
    ∀ ρ : ℂ, 0 < ρ.re → χ.LFunction ρ = 0 → ρ.re = 1 / 2 := by
  intro ρ hρ hz
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · haveI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    have hprim : χ.primitiveCharacter ≠ 1 := primitiveCharacter_ne_one_of_ne_one χ hχ
    have hLprim : χ.primitiveCharacter.LFunction ρ ≠ 0 := by
      intro h0
      have h1 := grh χ.conductor inferInstance χ.conductor_dvd_level χ.primitiveCharacter
        χ.primitiveCharacter_isPrimitive ρ hρ (by linarith) h0
      linarith
    have hprod : ∏ p ∈ N.primeFactors, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-ρ)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro p hp
      exact eulerFactor_ne_zero χ.primitiveCharacter (Nat.prime_of_mem_primeFactors hp) hρ
    have key : χ.LFunction ρ ≠ 0 := by
      rw [← χ.changeLevel_primitiveCharacter,
        DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter
          (Or.inl hprim)]
      exact mul_ne_zero hLprim hprod
    exact key hz
  · exact LFunction_ne_zero_of_GRH grh χ hχ h hz

theorem zero_count : ∃ Kz : ℝ, 0 < Kz ∧ ∀ (N : ℕ) [NeZero N], GRH N → ∀ χ : Character N,
    χ ≠ 1 → ∀ t : ℝ, (Goldbach.criticalZeroSlice χ.LFunction t).Finite ∧
      (∑ᶠ z : ℂ, (Goldbach.criticalZeroSlice χ.LFunction t).indicator
        (fun z => (analyticOrderNatAt χ.LFunction z : ℝ)) z) ≤ Kz * Goldbach.logHeight N t := by
  obtain ⟨C, hC, hJensen⟩ :=
    Goldbach.jensen_criticalZeroSlice_bound (A := 25) (b := 1 / 4) (by norm_num) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro N _ grh χ hχ t
  exact hJensen N χ.LFunction t (Nat.pos_of_ne_zero (NeZero.ne N))
    (fun z _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt z)
    (fun s hs => by
      have hg := GoldbachGrhGrowth.norm_regularizedLFunction_le χ hs
      rwa [ite_eq_right hχ] at hg)
    (Goldbach.one_fourth_le_norm_LFunction_anchor χ t)
    (fun s hs _ hzero => zero_line grh χ hχ s hs hzero)

theorem left_logderiv : ∃ A : ℝ, 0 < A ∧ ∀ (N : ℕ) [NeZero N], GRH N → ∀ χ : Character N,
    χ ≠ 1 → ∀ y : ℝ, ‖logDeriv χ.LFunction (((9 / 20 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      A * Goldbach.logHeight N y := by
  obtain ⟨C, hC, hLog⟩ := Goldbach.uniform_dirichlet_log_control
  refine ⟨21 * C, by positivity, ?_⟩
  intro N _ grh χ hχ y
  have hreg := regL_eq χ hχ
  let z : ℂ := ((9 / 20 : ℝ) : ℂ) + (y : ℂ) * Complex.I
  have hzr : z.re = 9 / 20 := by simp [z]
  have hDist : ∀ ρ : ℂ, 0 < ρ.re → Goldbach.regularizedL χ ρ = 0 → (1 / 20 : ℝ) ≤ ‖z - ρ‖ := by
    intro ρ hρ hz
    rw [hreg] at hz
    have h := Complex.re_le_norm (ρ - z)
    rw [Complex.sub_re, zero_line grh χ hχ ρ hρ hz, hzr, norm_sub_rev] at h
    norm_num at h ⊢
    exact h
  have hld := hLog N χ (9 / 20) y (1 / 20) (by norm_num) (by norm_num) hDist
  rw [hreg] at hld
  have hl := Goldbach.logHeight_ge_one N y
  calc ‖logDeriv χ.LFunction z‖ ≤ C * Goldbach.logHeight N y * (1 + (1 / 20 : ℝ)⁻¹) := hld
    _ = 21 * C * Goldbach.logHeight N y := by norm_num; ring

theorem logHeight_compare {q : ℕ} [NeZero q] {t u : ℝ} (ht : |t| ≤ |u| + 1) :
    Goldbach.logHeight q t ≤ 2 * Goldbach.logHeight q u := by
  let v : ℝ := 2 * (q : ℝ) * (2 + |u|)
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
  have hv : 2 ≤ v := by
    have : (4 : ℝ) ≤ 2 * (q : ℝ) * (2 + |u|) := by nlinarith [abs_nonneg u]
    simp only [v]
    linarith
  have hx : 2 * (q : ℝ) * (2 + |t|) ≤ v ^ 2 := by
    have ht' : 2 + |t| ≤ 2 * (2 + |u|) := by linarith [abs_nonneg u]
    have h1 : 2 * (q : ℝ) * (2 + |t|) ≤ 2 * v := by
      simp only [v]
      nlinarith
    nlinarith
  have hh := Real.log_le_log (show 0 < 2 * (q : ℝ) * (2 + |t|) by positivity) hx
  rw [Real.log_pow] at hh
  simpa only [Goldbach.logHeight, v, Nat.cast_ofNat] using hh

set_option maxHeartbeats 1000000 in
theorem good_heights : ∃ B : ℝ, 0 < B ∧ ∀ (N : ℕ) [NeZero N], GRH N → ∀ χ : Character N,
    χ ≠ 1 → ∀ T : ℝ, (1 ≤ T ∨ T + 1 ≤ -1) → ∃ u ∈ Icc T (T + 1),
      (∀ ρ : ℂ, 0 < ρ.re → χ.LFunction ρ = 0 → ρ.im ≠ u) ∧
      ∀ x ∈ Icc (9 / 20 : ℝ) 2,
        ‖logDeriv χ.LFunction ((x : ℂ) + (u : ℂ) * Complex.I)‖ ≤
          B * Goldbach.logHeight N u ^ 2 := by
  obtain ⟨C, hC, hLog⟩ := Goldbach.uniform_dirichlet_log_control
  obtain ⟨K, hK, hCount⟩ := zero_count
  refine ⟨C * (3 + 4 * K), by positivity, ?_⟩
  intro N _ grh χ hχ T hT
  have hreg := regL_eq χ hχ
  have hzl := zero_line grh χ hχ
  let middle := T + 1 / 2
  let Cnt := K * Goldbach.logHeight N middle
  have hCnt : 0 ≤ Cnt :=
    mul_nonneg hK.le (zero_le_one.trans (Goldbach.logHeight_ge_one N middle))
  obtain ⟨hFinit, hN⟩ := hCount N grh χ hχ middle
  have hF : AnalyticOnNhd ℂ χ.LFunction {z : ℂ | 0 < z.re} :=
    fun z _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
  have hAn : χ.LFunction (⟨2, middle⟩ : ℂ) ≠ 0 := norm_pos_iff.mp
    ((by norm_num : (0 : ℝ) < 1 / 4).trans_le
      (Goldbach.one_fourth_le_norm_LFunction_anchor χ middle))
  obtain ⟨u, hu, hGap⟩ := Goldbach.exists_goodHeight_of_stripCount T Cnt hF hAn hFinit hN
  let d := 1 / (2 * (1 + Cnt))
  have hd : 0 < d := by dsimp [d]; positivity
  have sep : ∀ ρ : ℂ, 0 < ρ.re → χ.LFunction ρ = 0 → d ≤ |u - ρ.im| := fun ρ hρ hZ =>
    hGap ρ hρ (by rw [hzl ρ hρ hZ]; norm_num) hZ
  refine ⟨u, hu, ?_, ?_⟩
  · intro ρ hρ hZ hEq
    have e := sep ρ hρ hZ
    rw [hEq, sub_self, abs_zero] at e
    exact (not_le_of_gt hd) e
  · intro x hx
    let z : ℂ := (x : ℂ) + (u : ℂ) * Complex.I
    have hdist : ∀ ρ : ℂ, 0 < ρ.re → Goldbach.regularizedL χ ρ = 0 → d ≤ ‖z - ρ‖ := by
      intro ρ hρ hZ
      rw [hreg] at hZ
      exact (sep ρ hρ hZ).trans (by simpa [z] using Complex.abs_im_le_norm (z - ρ))
    have hdiff : |middle - u| ≤ 1 / 2 :=
      abs_le.mpr ⟨by dsimp [middle]; linarith [hu.2], by dsimp [middle]; linarith [hu.1]⟩
    have hmabs : |middle| ≤ |u| + 1 := calc
      |middle| = |(middle - u) + u| := by rw [sub_add_cancel]
      _ ≤ |middle - u| + |u| := abs_add_le _ _
      _ ≤ |u| + 1 := by linarith
    have hB : Cnt ≤ 2 * K * Goldbach.logHeight N u := calc
      Cnt ≤ K * (2 * Goldbach.logHeight N u) :=
        mul_le_mul_of_nonneg_left (logHeight_compare hmabs) hK.le
      _ = 2 * K * Goldbach.logHeight N u := by ring
    have hInv : 1 + d⁻¹ = 3 + 2 * Cnt := by
      dsimp [d]
      rw [one_div, inv_inv]
      ring
    have hl := Goldbach.logHeight_ge_one N u
    have hFactor : 1 + d⁻¹ ≤ (3 + 4 * K) * Goldbach.logHeight N u := by
      rw [hInv]
      nlinarith only [hB, hl]
    have hld := hLog N χ x u d hx hd hdist
    rw [hreg] at hld
    calc ‖logDeriv χ.LFunction z‖ ≤ C * Goldbach.logHeight N u * (1 + d⁻¹) := hld
      _ ≤ C * Goldbach.logHeight N u * ((3 + 4 * K) * Goldbach.logHeight N u) :=
        mul_le_mul_of_nonneg_left hFactor (mul_nonneg hC.le (zero_le_one.trans hl))
      _ = C * (3 + 4 * K) * Goldbach.logHeight N u ^ 2 := by ring

theorem rect_zeros {N : ℕ} [NeZero N] (grh : GRH N) (χ : Character N) (hχ : χ ≠ 1)
    (lower upper : ℝ)
    (hLower : ∀ z : ℂ, 0 < z.re → χ.LFunction z = 0 → z.im ≠ lower)
    (hUpper : ∀ z : ℂ, 0 < z.re → χ.LFunction z = 0 → z.im ≠ upper) :
    ∃ S : Finset ℂ,
      (∀ z : ℂ, z ∈ S ↔ z ∈ (Icc (9 / 20 : ℝ) 2 ×ℂ Icc lower upper) ∧ χ.LFunction z = 0) ∧
      (∀ z ∈ S, z ∈ (Ioo (9 / 20 : ℝ) 2 ×ℂ Ioo lower upper)) ∧
      (∀ z ∈ S, z.re = 1 / 2) := by
  classical
  have hreg := regL_eq χ hχ
  have hzl := zero_line grh χ hχ
  let rectangle : Set ℂ := Icc (9 / 20 : ℝ) 2 ×ℂ Icc lower upper
  let zeros : Set ℂ := {z | z ∈ rectangle ∧ χ.LFunction z = 0}
  have hCompact : IsCompact rectangle := isCompact_Icc.reProdIm isCompact_Icc
  have hSupportFinite :=
    (MeromorphicOn.divisor (Goldbach.regularizedL χ) rectangle).finiteSupport hCompact
  have hFinite : zeros.Finite := by
    apply hSupportFinite.subset
    intro z hz
    change MeromorphicOn.divisor (Goldbach.regularizedL χ) rectangle z ≠ 0
    rw [Goldbach.regularizedL_divisor_apply χ hz.1]
    have h0 : Goldbach.regularizedL χ z = 0 := by
      rw [hreg]
      exact hz.2
    exact_mod_cast ((Goldbach.regularizedL_analyticOrderNatAt_pos_iff χ z).mpr h0).ne'
  let S := hFinite.toFinset
  have hPos : ∀ z ∈ S, 0 < z.re ∧ χ.LFunction z = 0 := by
    intro z hz
    have hmem := hFinite.mem_toFinset.mp hz
    exact ⟨(by norm_num : (0 : ℝ) < 9 / 20).trans_le (Complex.mem_reProdIm.mp hmem.1).1.1, hmem.2⟩
  refine ⟨S, fun z => hFinite.mem_toFinset, ?_, fun z hz => hzl z (hPos z hz).1 (hPos z hz).2⟩
  intro z hz
  have hmem := hFinite.mem_toFinset.mp hz
  have him := (Complex.mem_reProdIm.mp hmem.1).2
  have hzPos := hPos z hz
  have hre := hzl z hzPos.1 hzPos.2
  apply Complex.mem_reProdIm.mpr
  refine ⟨?_, ?_⟩
  · change (9 / 20 : ℝ) < z.re ∧ z.re < 2
    rw [hre]
    norm_num
  · exact ⟨lt_of_le_of_ne him.1 (hLower z hzPos.1 hzPos.2).symm,
      lt_of_le_of_ne him.2 (hUpper z hzPos.1 hzPos.2)⟩

/-! ### Rectangle formula with the pole of the kernel -/

theorem rect_pole {a b c d : ℝ} (F K : ℂ → ℂ) (S : Finset ℂ) (w : ℂ)
    (hab : a ≤ b) (hcd : c ≤ d) (hw : a < w.re ∧ w.re < b ∧ c < w.im ∧ w.im < d)
    (hF : AnalyticOnNhd ℂ F (Icc a b ×ℂ Icc c d))
    (hK : AnalyticOnNhd ℂ K (Icc a b ×ℂ Icc c d))
    (hzeros : ∀ z ∈ Icc a b ×ℂ Icc c d, F z = 0 ↔ z ∈ S)
    (hinterior : ∀ p ∈ S, a < p.re ∧ p.re < b ∧ c < p.im ∧ p.im < d)
    (horder : ∀ p ∈ S, analyticOrderAt F p ≠ ⊤) (hFw : F w ≠ 0) :
    Goldbach.rectBoundaryIntegral (fun z => -logDeriv F z * (K z / (z - w))) a b c d =
      (2 * (Real.pi : ℂ) * Complex.I) *
        (-(logDeriv F w * K w) - ∑ p ∈ S, (analyticOrderNatAt F p : ℂ) * K p / (p - w)) := by
  classical
  let U := Icc a b ×ℂ Icc c d
  let T := insert w S
  let r : ℂ → ℂ := fun p => (analyticOrderNatAt F p : ℂ) * K p
  let coeff : ℂ → ℂ := fun p => if p = w then -(logDeriv F w * K w) else -(r p / (p - w))
  have hwU : w ∈ U :=
    Complex.mem_reProdIm.mpr ⟨⟨hw.1.le, hw.2.1.le⟩, ⟨hw.2.2.1.le, hw.2.2.2.le⟩⟩
  have hwS : w ∉ S := fun h => hFw ((hzeros w hwU).mpr h)
  have hSU : (S : Set ℂ) ⊆ U := by
    intro p hp
    obtain ⟨hpa, hpb, hpc, hpd⟩ := hinterior p hp
    exact Complex.mem_reProdIm.mpr ⟨⟨hpa.le, hpb.le⟩, ⟨hpc.le, hpd.le⟩⟩
  have hT : ∀ p ∈ T, a < p.re ∧ p.re < b ∧ c < p.im ∧ p.im < d := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hw
    · exact hinterior p hp
  have hcoeffw : coeff w = -(logDeriv F w * K w) := ite_eq_left rfl
  have hcoeff : ∀ p ∈ S, coeff p = -(r p / (p - w)) := by
    intro p hp
    have hpw : p ≠ w := fun heq => hwS (heq ▸ hp)
    exact ite_eq_right hpw
  have hsum : ∀ z : ℂ, (∑ p ∈ T, coeff p / (z - p)) =
      -(logDeriv F w * K w) / (z - w) - ∑ p ∈ S, r p / (p - w) / (z - p) := by
    intro z
    have hsumS : (∑ p ∈ S, coeff p / (z - p)) = -(∑ p ∈ S, r p / (p - w) / (z - p)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun p hp => by rw [hcoeff p hp, neg_div]
    change (∑ p ∈ insert w S, coeff p / (z - p)) = _
    rw [Finset.sum_insert hwS, hcoeffw, hsumS]
    exact (sub_eq_add_neg _ _).symm
  have hsum_coeff : (∑ p ∈ T, coeff p) = -(logDeriv F w * K w) - ∑ p ∈ S, r p / (p - w) := by
    have hsumS : (∑ p ∈ S, coeff p) = -(∑ p ∈ S, r p / (p - w)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl hcoeff
    change (∑ p ∈ insert w S, coeff p) = _
    rw [Finset.sum_insert hwS, hcoeffw, hsumS, sub_eq_add_neg]
  obtain ⟨G, hG, hG_eq⟩ := Goldbach.logDeriv_mul_exists_analytic_remainder S hSU hF hK
    (fun z hz => (hzeros z hz).mp) horder
  let J : ℂ → ℂ := fun z => -dslope G w z
  have hJ : AnalyticOnNhd ℂ J U := fun z hz => ((hG z hz).dslope w).neg
  have hJ_diff : ∀ z ∈ (Ioo a b ×ℂ Ioo c d) \ (T : Set ℂ), DifferentiableAt ℂ J z := by
    intro z hz
    obtain ⟨hr, hi⟩ := Complex.mem_reProdIm.mp hz.1
    exact (hJ z (Complex.mem_reProdIm.mpr
      ⟨Ioo_subset_Icc_self hr, Ioo_subset_Icc_self hi⟩)).differentiableAt
  have hGw : logDeriv F w * K w = G w + ∑ p ∈ S, r p / (w - p) := hG_eq ⟨hwU, hwS⟩
  have hEq : EqOn (fun z => -logDeriv F z * (K z / (z - w)))
      (fun z => J z + ∑ p ∈ T, coeff p / (z - p)) (U \ (T : Set ℂ)) := by
    intro z hz
    have hzT : z ∉ T := hz.2
    have hzS : z ∉ S := fun h => hzT (Finset.mem_insert_of_mem h)
    have hzw : z ≠ w := fun h => hzT (Finset.mem_insert.mpr (Or.inl h))
    have hzw' : z - w ≠ 0 := sub_ne_zero.mpr hzw
    have hGK : logDeriv F z * K z = G z + ∑ p ∈ S, r p / (z - p) := hG_eq ⟨hz.1, hzS⟩
    have hds : dslope G w z = (G z - G w) / (z - w) := by
      apply (eq_div_iff hzw').mpr
      simpa only [smul_eq_mul, mul_comm] using sub_smul_dslope G w z
    have hterm : ∀ p ∈ S, r p / (z - p) / (z - w) =
        r p / (w - p) / (z - w) + r p / (p - w) / (z - p) := by
      intro p hp
      have hzp : z - p ≠ 0 := sub_ne_zero.mpr (fun h => hzS (h ▸ hp))
      have hpw : p - w ≠ 0 := sub_ne_zero.mpr (fun h => hwS (h ▸ hp))
      have hwp : w - p ≠ 0 := sub_ne_zero.mpr (fun h => hwS (h ▸ hp))
      field_simp
      ring
    have hsumId : (∑ p ∈ S, r p / (z - p)) / (z - w) =
        (∑ p ∈ S, r p / (w - p)) / (z - w) + ∑ p ∈ S, r p / (p - w) / (z - p) := by
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hterm
    change -logDeriv F z * (K z / (z - w)) = -dslope G w z + ∑ p ∈ T, coeff p / (z - p)
    rw [hsum, hds, hGw]
    calc -logDeriv F z * (K z / (z - w)) = -(logDeriv F z * K z) / (z - w) := by ring
      _ = -(G z) / (z - w) - (∑ p ∈ S, r p / (z - p)) / (z - w) := by
        rw [hGK]
        ring
      _ = _ := by
        rw [hsumId]
        ring
  rw [Goldbach.rectBoundaryIntegral_eq_sum_residues hab hcd _ J T coeff hT hJ.continuousOn
    hJ_diff hEq, hsum_coeff]

/-! ### The explicit formula as a pointwise bound -/

theorem logHeight_sq_le (q : ℕ) [NeZero q] {u : ℝ} (hu : 1 ≤ |u|) :
    Goldbach.logHeight q u ^ 2 ≤ 24 * (q : ℝ) * |u| := by
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
  set y : ℝ := 2 * (q : ℝ) * (2 + |u|) with hy
  have hy4 : 4 ≤ y := by
    rw [hy]
    nlinarith
  have hypos : 0 < y := by linarith
  have hsq : 0 < Real.sqrt y := Real.sqrt_pos.mpr hypos
  have h1 : Real.log y = 2 * Real.log (Real.sqrt y) := by
    rw [Real.log_sqrt hypos.le]
    ring
  have h2 : Real.log (Real.sqrt y) ≤ Real.sqrt y - 1 := Real.log_le_sub_one_of_pos hsq
  have h3 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  have h4 : Real.log y ≤ 2 * Real.sqrt y := by linarith
  have h5 : Real.log y ^ 2 ≤ (2 * Real.sqrt y) ^ 2 := pow_le_pow_left₀ h3 h4 2
  have h6 : (2 * Real.sqrt y) ^ 2 = 4 * y := by
    rw [mul_pow, Real.sq_sqrt hypos.le]
    norm_num
  have h7 : 4 * y ≤ 24 * (q : ℝ) * |u| := by
    rw [hy]
    nlinarith
  unfold Goldbach.logHeight
  linarith

set_option maxHeartbeats 4000000 in
theorem ef_bound (N : ℕ) [NeZero N] (hN4 : 4 ≤ N) (grh : GRH N) (χ : Character N) (hχ : χ ≠ 1)
    (m : ℕ) (hm : 1 ≤ m) (s : ℂ) (hs0 : 0 < s.re) (hs1 : s.re ≤ 1) (Lb Zb : ℝ)
    (hLb : ∀ a b : ℝ, a ≤ b → ‖∫ y in a..b,
      (-logDeriv χ.LFunction (((9 / 20 : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
        Kc N m (((9 / 20 : ℝ) : ℂ) + (y : ℂ) * Complex.I - (1 / 2 + s)))‖ ≤ Lb)
    (hZb : ∀ S : Finset ℂ, (∀ ρ ∈ S, ρ.re = 1 / 2 ∧ χ.LFunction ρ = 0) →
      ‖∑ ρ ∈ S, (analyticOrderNatAt χ.LFunction ρ : ℂ) * Kc N m (ρ - (1 / 2 + s))‖ ≤ Zb) :
    ‖column N m χ s + logDeriv χ.LFunction (1 / 2 + s)‖ ≤ (1 / (2 * Real.pi)) * Lb + Zb := by
  classical
  have hN2 : 2 ≤ N := by omega
  have hXpos : 0 < XX N m := by linarith [XX_gt_one hN2 hm]
  have hL := LXr_pos hN2 hm
  set w : ℂ := 1 / 2 + s with hw
  have hwre : w.re = 1 / 2 + s.re := by
    rw [hw]
    simp
  let F : ℂ → ℂ := χ.LFunction
  let G : ℂ → ℂ := fun z => -logDeriv F z * (K1 N m w z / (z - w))
  have hG : ∀ z, G z = -logDeriv F z * Kc N m (z - w) := by
    intro z
    simp only [G]
    rw [K1_div]
  obtain ⟨B, hB, hgood⟩ := good_heights
  let P : ℝ → Prop := fun u => (∀ ρ : ℂ, 0 < ρ.re → F ρ = 0 → ρ.im ≠ u) ∧
    ∀ x ∈ Icc (9 / 20 : ℝ) 2,
      ‖logDeriv F ((x : ℂ) + (u : ℂ) * Complex.I)‖ ≤ B * Goldbach.logHeight N u ^ 2
  obtain ⟨lo, up, _, hSign, hGood, hLoLimit, hUpLimit, hLoAbs, hUpAbs⟩ :=
    Goldbach.exists_height_sequences P (hgood N grh χ hχ)
  choose S hZeros hInside hCrit using
    fun n : ℕ => rect_zeros grh χ hχ (lo n) (up n) (hGood n).1.1 (hGood n).2.1
  let zeros : ℕ → ℂ := fun n => ∑ ρ ∈ S n, (analyticOrderNatAt F ρ : ℂ) * Kc N m (ρ - w)
  let right : ℝ → ℂ := fun y => G (((2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)
  let leftInt : ℕ → ℂ := fun n =>
    ∫ y in lo n..up n, G (((9 / 20 : ℝ) : ℂ) + (y : ℂ) * Complex.I)
  let horizontal : ℝ → ℂ := fun u =>
    ∫ x in (9 / 20 : ℝ)..2, G ((x : ℂ) + (u : ℂ) * Complex.I)
  let err : ℕ → ℂ := fun n => Complex.I * (horizontal (lo n) - horizontal (up n))
  obtain ⟨hPint, hPval⟩ := perron N m hN2 hm χ hχ s hs0.le hs1
  have h2c : (((2 : ℝ) : ℂ)) = (2 : ℂ) := by norm_num
  have hright : ∀ y : ℝ, right y = -logDeriv χ.LFunction (2 + (y : ℂ) * Complex.I) *
      Kc N m (2 + (y : ℂ) * Complex.I - (1 / 2 + s)) := by
    intro y
    simp only [right]
    rw [hG, h2c]
  have hRint : Integrable right :=
    hPint.congr (Filter.Eventually.of_forall (fun y => (hright y).symm))
  have hRval : (1 / (2 * Real.pi)) • ∫ y : ℝ, right y = column N m χ s := by
    rw [← hPval]
    congr 1
    apply integral_congr_ae
    exact Filter.Eventually.of_forall hright
  have hHoriz : ∀ u : ℕ → ℝ, Filter.Tendsto (fun n => |u n|) Filter.atTop Filter.atTop →
      (∀ n, ∀ x ∈ Icc (9 / 20 : ℝ) 2,
        ‖logDeriv F ((x : ℂ) + (u n : ℂ) * Complex.I)‖ ≤ B * Goldbach.logHeight N (u n) ^ 2) →
      Filter.Tendsto (fun n => horizontal (u n)) Filter.atTop (nhds 0) := by
    intro u hu hbd
    let C1 : ℝ := B * (24 * (N : ℝ)) * (8 * XX N m ^ (2 : ℝ) / LXr N m)
    have hInv : Filter.Tendsto (fun n => (|u n|)⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp hu
    have hLimit : Filter.Tendsto (fun n => C1 * (|u n|)⁻¹ * |(2 : ℝ) - 9 / 20|) Filter.atTop
        (nhds (0 : ℝ)) := by
      have := (hInv.const_mul C1).mul_const |(2 : ℝ) - 9 / 20|
      simpa using this
    refine squeeze_zero_norm' ?_ hLimit
    filter_upwards [hu.eventually_ge_atTop (2 * |w.im| + 2)] with n hn
    have hu1 : 1 ≤ |u n| := by linarith [abs_nonneg w.im]
    have hupos : 0 < |u n| := by linarith
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [Set.uIoc_of_le (by norm_num : (9 / 20 : ℝ) ≤ 2)] at hx
    have hxI : x ∈ Icc (9 / 20 : ℝ) 2 := ⟨hx.1.le, hx.2⟩
    set z : ℂ := (x : ℂ) + (u n : ℂ) * Complex.I with hz
    have hzre : (z - w).re = x - w.re := by simp [hz]
    have hzim : (z - w).im = u n - w.im := by simp [hz]
    have hk := Kc_norm_gen hN2 hm (z - w) (by rw [hzre, hwre]; linarith [hx.2])
    have him : |u n| / 2 ≤ ‖z - w‖ := by
      have h1 := Complex.abs_im_le_norm (z - w)
      rw [hzim] at h1
      have h2 : |u n| - |w.im| ≤ |u n - w.im| := abs_sub_abs_le_abs_sub _ _
      linarith
    have hnz : 0 < ‖z - w‖ := lt_of_lt_of_le (by positivity) him
    have hsqz : (|u n| / 2) ^ 2 ≤ ‖z - w‖ ^ 2 := pow_le_pow_left₀ (by positivity) him 2
    have hk2 : ‖Kc N m (z - w)‖ ≤ 8 * XX N m ^ (2 : ℝ) / LXr N m * (|u n| ^ 2)⁻¹ := by
      refine hk.trans ?_
      rw [div_le_iff₀ (by positivity)]
      have hX2 : 0 ≤ XX N m ^ (2 : ℝ) := by positivity
      have e : 8 * XX N m ^ (2 : ℝ) / LXr N m * (|u n| ^ 2)⁻¹ * (LXr N m * ‖z - w‖ ^ 2) =
          2 * XX N m ^ (2 : ℝ) * (‖z - w‖ ^ 2 / (|u n| / 2) ^ 2) := by
        field_simp
        ring
      rw [e]
      have h3 : 1 ≤ ‖z - w‖ ^ 2 / (|u n| / 2) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      exact le_mul_of_one_le_right (by positivity) h3
    have hl := hbd n x hxI
    have hlog := logHeight_sq_le N hu1
    rw [hG, norm_mul, norm_neg]
    have hB0 : 0 ≤ B * Goldbach.logHeight N (u n) ^ 2 := by positivity
    calc ‖logDeriv F z‖ * ‖Kc N m (z - w)‖
        ≤ (B * Goldbach.logHeight N (u n) ^ 2) *
            (8 * XX N m ^ (2 : ℝ) / LXr N m * (|u n| ^ 2)⁻¹) :=
          mul_le_mul hl hk2 (norm_nonneg _) hB0
      _ ≤ (B * (24 * (N : ℝ) * |u n|)) * (8 * XX N m ^ (2 : ℝ) / LXr N m * (|u n| ^ 2)⁻¹) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hlog hB.le
      _ = C1 * (|u n|)⁻¹ := by
          simp only [C1]
          field_simp
  have hErr : Filter.Tendsto err Filter.atTop (nhds 0) := by
    have h1 := hHoriz lo hLoAbs (fun n => (hGood n).1.2)
    have h2 := hHoriz up hUpAbs (fun n => (hGood n).2.2)
    simpa only [err, sub_zero, mul_zero] using
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => Complex.I) Filter.atTop
        (nhds Complex.I)).mul (h1.sub h2)
  have hFw : F w ≠ 0 := LFunction_ne_zero_of_GRH grh χ hχ (by rw [hwre]; linarith)
  have hRect : ∀ᶠ n in Filter.atTop, (∫ y in lo n..up n, right y) =
      leftInt n + (2 * Real.pi) • (-logDeriv F w - zeros n) + err n := by
    filter_upwards [hLoLimit.eventually_lt_atBot w.im, hUpLimit.eventually_gt_atTop w.im]
      with n hlo hup
    have hFan : AnalyticOnNhd ℂ F (Icc (9 / 20 : ℝ) 2 ×ℂ Icc (lo n) (up n)) :=
      fun z _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
    have hr := rect_pole F (K1 N m w) (S n) w (a := 9 / 20) (b := 2) (c := lo n) (d := up n)
      (by norm_num) (by linarith)
      ⟨by rw [hwre]; linarith, by rw [hwre]; linarith, hlo, hup⟩ hFan
      (K1_analytic hN2 hm w _)
      (fun z hz => ⟨fun h => (hZeros n z).2 ⟨hz, h⟩, fun h => ((hZeros n z).1 h).2⟩)
      (fun z hz => ⟨(hInside n z hz).1.1, (hInside n z hz).1.2,
        (hInside n z hz).2.1, (hInside n z hz).2.2⟩)
      (fun z _ => by
        have h := Goldbach.regularizedL_analyticOrder_ne_top χ z
        rwa [regL_eq χ hχ] at h) hFw
    have hR : -(logDeriv F w * K1 N m w w) -
        ∑ p ∈ S n, (analyticOrderNatAt F p : ℂ) * K1 N m w p / (p - w) =
        -logDeriv F w - zeros n := by
      rw [K1_self hN2 hm, mul_one]
      congr 1
      apply Finset.sum_congr rfl
      intro p _
      rw [mul_div_assoc, K1_div]
    rw [hR] at hr
    have hr' := Goldbach.right_vertical_integral_of_rect hr
    change (∫ y in lo n..up n, G (((2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) = _
    rw [hr']
    simp only [leftInt, horizontal, err, Complex.real_smul]
    push_cast
    ring
  have hLeftBound : ∀ n : ℕ, ‖leftInt n‖ ≤ Lb := by
    intro n
    have h1 : leftInt n = ∫ y in lo n..up n,
        (-logDeriv χ.LFunction (((9 / 20 : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
          Kc N m (((9 / 20 : ℝ) : ℂ) + (y : ℂ) * Complex.I - (1 / 2 + s))) := by
      simp only [leftInt]
      apply intervalIntegral.integral_congr
      intro y _
      exact hG _
    rw [h1]
    exact hLb (lo n) (up n) (by linarith [(hSign n).1, (hSign n).2])
  have hZeroBound : ∀ n : ℕ, ‖zeros n‖ ≤ Zb := fun n =>
    hZb (S n) (fun ρ hρ => ⟨hCrit n ρ hρ, ((hZeros n ρ).1 hρ).2⟩)
  have hf := Goldbach.vertical_contour_error_le hRint hLoLimit hUpLimit hErr hRect
    (Filter.Eventually.of_forall hLeftBound) (Filter.Eventually.of_forall hZeroBound)
  rw [hRval, sub_neg_eq_add] at hf
  exact hf

/-! ### The left line -/

theorem logHeight_shift (q : ℕ) [NeZero q] (y t : ℝ) :
    Goldbach.logHeight q y ≤ Goldbach.logHeight q t + Real.log (1 + |y - t|) := by
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
  have h1 : |y| ≤ |t| + |y - t| := by
    have := abs_add_le t (y - t)
    rwa [add_sub_cancel] at this
  have h2 : 2 * (q : ℝ) * (2 + |y|) ≤ (2 * (q : ℝ) * (2 + |t|)) * (1 + |y - t|) := by
    have h3 : 2 + |y| ≤ (2 + |t|) * (1 + |y - t|) := by nlinarith [abs_nonneg t, abs_nonneg (y - t)]
    nlinarith
  unfold Goldbach.logHeight
  rw [← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity) h2

theorem log_one_add_le (v : ℝ) : Real.log (1 + |v|) ≤ 2 * (1 + |v|) ^ (1 / 2 : ℝ) := by
  have h := Real.log_le_rpow_div (x := 1 + |v|) (by positivity) (by norm_num : (0 : ℝ) < 1 / 2)
  calc Real.log (1 + |v|) ≤ (1 + |v|) ^ (1 / 2 : ℝ) / (1 / 2) := h
    _ = 2 * (1 + |v|) ^ (1 / 2 : ℝ) := by ring

theorem logHeight_weight (q : ℕ) [NeZero q] (y t : ℝ) :
    Goldbach.logHeight q y ≤ 3 * Goldbach.logHeight q t * (1 + |y - t|) ^ (1 / 2 : ℝ) := by
  have h1 := logHeight_shift q y t
  have h2 := log_one_add_le (y - t)
  have h3 := Goldbach.logHeight_ge_one q t
  have h4 : (1 : ℝ) ≤ (1 + |y - t|) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (by linarith [abs_nonneg (y - t)]) (by norm_num)
  nlinarith

theorem half_pow_mul (v : ℝ) :
    (1 + |v|) ^ (1 / 2 : ℝ) * ((1 + |v|) ^ 2)⁻¹ = (1 + |v|) ^ (-(3 / 2 : ℝ)) := by
  have hpos : 0 < 1 + |v| := by positivity
  rw [← Real.rpow_natCast (1 + |v|) 2, ← Real.rpow_neg hpos.le, ← Real.rpow_add hpos]
  norm_num

theorem left_bound : ∃ AL : ℝ, 0 < AL ∧ ∀ (N : ℕ) [NeZero N], 4 ≤ N → GRH N →
    ∀ χ : Character N, χ ≠ 1 → ∀ m : ℕ, 1 ≤ m → ∀ s : ℂ, 0 < s.re → s.re ≤ 1 →
    ∀ a b : ℝ, a ≤ b → ‖∫ y in a..b,
      (-logDeriv χ.LFunction (((9 / 20 : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
        Kc N m (((9 / 20 : ℝ) : ℂ) + (y : ℂ) * Complex.I - (1 / 2 + s)))‖ ≤
      AL * Y2 N m ^ (-s.re) * Goldbach.logHeight N s.im / LXr N m := by
  obtain ⟨A, hA, hleft⟩ := left_logderiv
  have hJ := Jdecay_nonneg
  refine ⟨4800 * A * (Jdecay + 1), by positivity, ?_⟩
  intro N _ hN4 grh χ hχ m hm s hs0 hs1 a b hab
  have hN2 : 2 ≤ N := by omega
  have hY := Y2_ge hN2 hm
  have hL := LXr_pos hN2 hm
  have hLH := Goldbach.logHeight_ge_one N s.im
  set c0 : ℝ := 4800 * A * Y2 N m ^ (-s.re) * Goldbach.logHeight N s.im / LXr N m with hc0
  have hc0nn : 0 ≤ c0 := by rw [hc0]; positivity
  let g : ℝ → ℝ := fun y => c0 * (1 + |y - s.im|) ^ (-(3 / 2 : ℝ))
  have hgint : Integrable g := (hardy_decay_integrable.comp_sub_right s.im).const_mul c0
  have hpt : ∀ y : ℝ, ‖-logDeriv χ.LFunction (((9 / 20 : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
      Kc N m (((9 / 20 : ℝ) : ℂ) + (y : ℂ) * Complex.I - (1 / 2 + s))‖ ≤ g y := by
    intro y
    set u : ℂ := ((9 / 20 : ℝ) : ℂ) + (y : ℂ) * Complex.I - (1 / 2 + s) with hu
    have hure : u.re = -(s.re + 1 / 20) := by
      rw [hu]
      simp
      ring
    have huim : u.im = y - s.im := by
      rw [hu]
      simp
    have hk := Kc_norm_left hN2 hm u (by rw [hure]; linarith)
    have hsq : ‖u‖ ^ 2 = (s.re + 1 / 20) ^ 2 + (y - s.im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hure, huim]
      ring
    have hY1 : Y2 N m ^ u.re ≤ Y2 N m ^ (-s.re) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by rw [hure]; linarith)
    have hden : (1 + |y - s.im|) ^ 2 ≤ 800 * ‖u‖ ^ 2 := by
      rw [hsq]
      have h1 : (1 / 400 : ℝ) ≤ (s.re + 1 / 20) ^ 2 := by nlinarith
      have h2 : |y - s.im| ^ 2 = (y - s.im) ^ 2 := sq_abs _
      nlinarith [abs_nonneg (y - s.im), sq_nonneg (|y - s.im| - 1)]
    have hupos : 0 < ‖u‖ ^ 2 := by
      rw [hsq]
      positivity
    have hk2 : ‖Kc N m u‖ ≤ 1600 * Y2 N m ^ (-s.re) / LXr N m * ((1 + |y - s.im|) ^ 2)⁻¹ := by
      refine hk.trans ?_
      rw [div_le_iff₀ (by positivity)]
      have hYn : 0 ≤ Y2 N m ^ (-s.re) := by positivity
      have e : 1600 * Y2 N m ^ (-s.re) / LXr N m * ((1 + |y - s.im|) ^ 2)⁻¹ *
          (LXr N m * ‖u‖ ^ 2) =
          2 * Y2 N m ^ (-s.re) * (800 * ‖u‖ ^ 2 / (1 + |y - s.im|) ^ 2) := by
        field_simp
        ring
      rw [e]
      have h3 : 1 ≤ 800 * ‖u‖ ^ 2 / (1 + |y - s.im|) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      calc 2 * Y2 N m ^ u.re ≤ 2 * Y2 N m ^ (-s.re) := by linarith
        _ ≤ 2 * Y2 N m ^ (-s.re) * (800 * ‖u‖ ^ 2 / (1 + |y - s.im|) ^ 2) :=
          le_mul_of_one_le_right (by positivity) h3
    have hl := (hleft N grh χ hχ y).trans
      (mul_le_mul_of_nonneg_left (logHeight_weight N y s.im) hA.le)
    rw [norm_mul, norm_neg]
    have hrhs : 0 ≤ A * (3 * Goldbach.logHeight N s.im * (1 + |y - s.im|) ^ (1 / 2 : ℝ)) := by
      positivity
    calc ‖logDeriv χ.LFunction (((9 / 20 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ * ‖Kc N m u‖
        ≤ (A * (3 * Goldbach.logHeight N s.im * (1 + |y - s.im|) ^ (1 / 2 : ℝ))) *
            (1600 * Y2 N m ^ (-s.re) / LXr N m * ((1 + |y - s.im|) ^ 2)⁻¹) :=
          mul_le_mul hl hk2 (norm_nonneg _) hrhs
      _ = c0 * ((1 + |y - s.im|) ^ (1 / 2 : ℝ) * ((1 + |y - s.im|) ^ 2)⁻¹) := by
          rw [hc0]
          ring
      _ = g y := by rw [half_pow_mul]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le hab
    (Filter.Eventually.of_forall (fun y _ => hpt y)) hgint.intervalIntegrable
  have h2 : ∫ y in a..b, g y ≤ ∫ y : ℝ, g y := by
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_le_integral hgint
      (Filter.Eventually.of_forall (fun y => mul_nonneg hc0nn (by positivity)))
  have h3 : ∫ y : ℝ, g y = c0 * Jdecay := by
    simp only [g]
    rw [integral_const_mul, integral_sub_right_eq_self (fun y : ℝ => (1 + |y|) ^ (-(3 / 2 : ℝ))) s.im]
    rfl
  refine (h1.trans (h2.trans (le_of_eq h3))).trans ?_
  have hpos : 0 ≤ Y2 N m ^ (-s.re) * Goldbach.logHeight N s.im / LXr N m := by positivity
  have e1 : c0 * Jdecay = 4800 * A * Jdecay *
      (Y2 N m ^ (-s.re) * Goldbach.logHeight N s.im / LXr N m) := by
    rw [hc0]
    ring
  have e2 : 4800 * A * (Jdecay + 1) * Y2 N m ^ (-s.re) * Goldbach.logHeight N s.im / LXr N m =
      4800 * A * (Jdecay + 1) * (Y2 N m ^ (-s.re) * Goldbach.logHeight N s.im / LXr N m) := by
    ring
  rw [e1, e2]
  apply mul_le_mul_of_nonneg_right _ hpos
  nlinarith

/-! ### Sums over zeros -/

def Psum {N : ℕ} [NeZero N] (χ : Character N) (S : Finset ℂ) (σ t : ℝ) : ℝ :=
  ∑ ρ ∈ S, (analyticOrderNatAt χ.LFunction ρ : ℝ) * (σ ^ 2 + (t - ρ.im) ^ 2)⁻¹

theorem Psum_nonneg {N : ℕ} [NeZero N] (χ : Character N) (S : Finset ℂ) (σ t : ℝ) :
    0 ≤ Psum χ S σ t :=
  Finset.sum_nonneg (fun ρ _ => mul_nonneg (Nat.cast_nonneg _) (by positivity))

theorem zero_sum_norm {N : ℕ} [NeZero N] (χ : Character N) (m : ℕ) (hN : 2 ≤ N) (hm : 1 ≤ m)
    (s : ℂ) (hs0 : 0 < s.re) (S : Finset ℂ) (hS : ∀ ρ ∈ S, ρ.re = 1 / 2) :
    ‖∑ ρ ∈ S, (analyticOrderNatAt χ.LFunction ρ : ℂ) * Kc N m (ρ - (1 / 2 + s))‖ ≤
      2 * Y2 N m ^ (-s.re) / LXr N m * Psum χ S s.re s.im := by
  have hL := LXr_pos hN hm
  unfold Psum
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun ρ hρ => ?_))
  set u : ℂ := ρ - (1 / 2 + s) with hu
  have hure : u.re = -s.re := by
    rw [hu]
    simp [hS ρ hρ]
  have huim : u.im = ρ.im - s.im := by
    rw [hu]
    simp
  have hsq : ‖u‖ ^ 2 = s.re ^ 2 + (s.im - ρ.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hure, huim]
    ring
  have hk := Kc_norm_left hN hm u (by rw [hure]; linarith)
  rw [hure, hsq] at hk
  rw [norm_mul, Complex.norm_natCast]
  calc (analyticOrderNatAt χ.LFunction ρ : ℝ) * ‖Kc N m u‖
      ≤ (analyticOrderNatAt χ.LFunction ρ : ℝ) *
          (2 * Y2 N m ^ (-s.re) / (LXr N m * (s.re ^ 2 + (s.im - ρ.im) ^ 2))) :=
        mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)
    _ = _ := by
        rw [div_mul_eq_div_div, div_eq_mul_inv (2 * Y2 N m ^ (-s.re) / LXr N m)]
        ring

theorem slice_mass {N : ℕ} [NeZero N] (χ : Character N) (u : ℝ) (T : Finset ℂ)
    (hfin : (Goldbach.criticalZeroSlice χ.LFunction u).Finite)
    (hT : ∀ ρ ∈ T, ρ ∈ Goldbach.criticalZeroSlice χ.LFunction u) :
    ∑ ρ ∈ T, (analyticOrderNatAt χ.LFunction ρ : ℝ) ≤
      ∑ᶠ z : ℂ, (Goldbach.criticalZeroSlice χ.LFunction u).indicator
        (fun z => (analyticOrderNatAt χ.LFunction z : ℝ)) z := by
  classical
  have hsupp : Function.support ((Goldbach.criticalZeroSlice χ.LFunction u).indicator
      (fun z => (analyticOrderNatAt χ.LFunction z : ℝ))) ⊆ ↑hfin.toFinset := by
    intro z hz
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    by_contra hc
    exact hz (Set.indicator_of_notMem hc _)
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  have hsub : T ⊆ hfin.toFinset := fun ρ hρ => (Set.Finite.mem_toFinset hfin).mpr (hT ρ hρ)
  calc ∑ ρ ∈ T, (analyticOrderNatAt χ.LFunction ρ : ℝ)
      = ∑ ρ ∈ T, (Goldbach.criticalZeroSlice χ.LFunction u).indicator
          (fun z => (analyticOrderNatAt χ.LFunction z : ℝ)) ρ := by
        apply Finset.sum_congr rfl
        intro ρ hρ
        rw [Set.indicator_of_mem (hT ρ hρ)]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun z _ _ => Set.indicator_nonneg (fun _ _ => Nat.cast_nonneg _) z)

theorem near_set : ∃ Kn : ℝ, 0 < Kn ∧ ∀ (N : ℕ) [NeZero N], GRH N → ∀ χ : Character N,
    χ ≠ 1 → ∀ x : ℝ, ∃ Z : Finset ℂ,
      (∀ ρ : ℂ, ρ.re = 1 / 2 → χ.LFunction ρ = 0 → |ρ.im - x| ≤ 2 → ρ ∈ Z) ∧
      ∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℝ) ≤ Kn * Goldbach.logHeight N x := by
  classical
  obtain ⟨Kz, hKz, hcount⟩ := zero_count
  refine ⟨4 * Kz, by positivity, ?_⟩
  intro N _ grh χ hχ x
  obtain ⟨hf1, hc1⟩ := hcount N grh χ hχ (x - 1)
  obtain ⟨hf2, hc2⟩ := hcount N grh χ hχ (x + 1)
  refine ⟨hf1.toFinset ∪ hf2.toFinset, ?_, ?_⟩
  · intro ρ hre hz hd
    rw [Finset.mem_union, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
    have hd' := abs_le.mp hd
    by_cases h : ρ.im ≤ x
    · left
      refine ⟨by rw [hre]; norm_num, by rw [hre]; norm_num, ?_, hz⟩
      exact abs_le.mpr ⟨by linarith [hd'.1], by linarith⟩
    · right
      refine ⟨by rw [hre]; norm_num, by rw [hre]; norm_num, ?_, hz⟩
      exact abs_le.mpr ⟨by linarith [not_le.mp h], by linarith [hd'.2]⟩
  · have hnn : ∀ ρ : ℂ, (0 : ℝ) ≤ (analyticOrderNatAt χ.LFunction ρ : ℝ) :=
      fun ρ => Nat.cast_nonneg _
    have h1 := slice_mass χ (x - 1) hf1.toFinset hf1
      (fun ρ hρ => (Set.Finite.mem_toFinset hf1).mp hρ)
    have h2 := slice_mass χ (x + 1) hf2.toFinset hf2
      (fun ρ hρ => (Set.Finite.mem_toFinset hf2).mp hρ)
    have hu := Finset.sum_union_inter (s₁ := hf1.toFinset) (s₂ := hf2.toFinset)
      (f := fun ρ => (analyticOrderNatAt χ.LFunction ρ : ℝ))
    have hinter : 0 ≤ ∑ ρ ∈ hf1.toFinset ∩ hf2.toFinset,
        (analyticOrderNatAt χ.LFunction ρ : ℝ) := Finset.sum_nonneg (fun ρ _ => hnn ρ)
    have hl1 : Goldbach.logHeight N (x - 1) ≤ 2 * Goldbach.logHeight N x :=
      logHeight_compare (by
        have := abs_sub x 1
        simpa using this)
    have hl2 : Goldbach.logHeight N (x + 1) ≤ 2 * Goldbach.logHeight N x :=
      logHeight_compare (by
        have := abs_add_le x 1
        simpa using this)
    nlinarith

theorem far_bound : ∃ Cf : ℝ, 0 < Cf ∧ ∀ (N : ℕ) [NeZero N], GRH N → ∀ χ : Character N,
    χ ≠ 1 → ∀ S : Finset ℂ, (∀ ρ ∈ S, ρ.re = 1 / 2 ∧ χ.LFunction ρ = 0) →
    ∀ x t σ : ℝ, |t - x| ≤ 1 / 2 →
      Psum χ (S.filter (fun ρ => 2 < |ρ.im - x|)) σ t ≤ Cf * Goldbach.logHeight N x := by
  classical
  obtain ⟨Kz, hKz, hcount⟩ := zero_count
  have hJ := Jdecay_nonneg
  refine ⟨40 / 3 * Kz * (Jdecay + 1), by positivity, ?_⟩
  intro N _ grh χ hχ S hS x t σ htx
  set Sf := S.filter (fun ρ => 2 < |ρ.im - x|) with hSf
  have hLH := Goldbach.logHeight_ge_one N x
  let k : ℝ → ℝ := fun u => (1 + (u - x) ^ 2)⁻¹
  have hden : Continuous (fun u : ℝ => 1 + (u - x) ^ 2) := by fun_prop
  have hdpos : ∀ u : ℝ, (1 : ℝ) + (u - x) ^ 2 ≠ 0 := fun u => by positivity
  have hkc : Continuous k := hden.inv₀ hdpos
  have hk0 : ∀ u, 0 ≤ k u := fun u => by simp only [k]; positivity
  have hterm : ∀ ρ ∈ Sf, (analyticOrderNatAt χ.LFunction ρ : ℝ) * (σ ^ 2 + (t - ρ.im) ^ 2)⁻¹ ≤
      20 / 9 * ∫ u : ℝ, (analyticOrderNatAt χ.LFunction ρ : ℝ) *
        (Icc (ρ.im - 1) (ρ.im + 1)).indicator k u := by
    intro ρ hρ
    have hd : 2 < |ρ.im - x| := (Finset.mem_filter.mp hρ).2
    set d : ℝ := |ρ.im - x| with hddef
    have h1 : 3 / 4 * d ≤ |t - ρ.im| := by
      have h2 : d ≤ |t - ρ.im| + |t - x| := by
        have := abs_sub_le ρ.im t x
        rw [abs_sub_comm ρ.im t] at this
        exact this
      linarith
    have h3 : (3 / 4 * d) ^ 2 ≤ (t - ρ.im) ^ 2 := by
      rw [← sq_abs (t - ρ.im)]
      exact pow_le_pow_left₀ (by positivity) h1 2
    have h4 : (σ ^ 2 + (t - ρ.im) ^ 2)⁻¹ ≤ ((3 / 4 * d) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (by nlinarith [sq_nonneg σ])
    have hc : ∀ u ∈ Icc (ρ.im - 1) (ρ.im + 1), (5 / 2 * d ^ 2)⁻¹ ≤ k u := by
      intro u hu
      simp only [k]
      apply inv_anti₀ (by positivity)
      have h5 : |u - x| ≤ d + 1 := by
        have h6 : |u - x| ≤ |u - ρ.im| + |ρ.im - x| := abs_sub_le u ρ.im x
        have h7 : |u - ρ.im| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
        linarith
      have h8 : (u - x) ^ 2 ≤ (d + 1) ^ 2 := by
        rw [← sq_abs (u - x)]
        exact pow_le_pow_left₀ (abs_nonneg _) h5 2
      nlinarith
    have hint : (5 / 2 * d ^ 2)⁻¹ * 2 ≤ ∫ u : ℝ, (Icc (ρ.im - 1) (ρ.im + 1)).indicator k u := by
      rw [integral_indicator measurableSet_Icc]
      have h9 : ∫ _u in Icc (ρ.im - 1) (ρ.im + 1), (5 / 2 * d ^ 2)⁻¹ = (5 / 2 * d ^ 2)⁻¹ * 2 := by
        rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
        simp only [smul_eq_mul]
        ring
      rw [← h9]
      exact setIntegral_mono_on (integrableOn_const (by simp)) hkc.integrableOn_Icc
        measurableSet_Icc hc
    rw [integral_const_mul]
    have hord : (0 : ℝ) ≤ (analyticOrderNatAt χ.LFunction ρ : ℝ) := Nat.cast_nonneg _
    have h10 : ((3 / 4 * d) ^ 2)⁻¹ = 20 / 9 * ((5 / 2 * d ^ 2)⁻¹ * 2) := by
      have hd0 : d ≠ 0 := by linarith
      field_simp
      ring
    calc (analyticOrderNatAt χ.LFunction ρ : ℝ) * (σ ^ 2 + (t - ρ.im) ^ 2)⁻¹
        ≤ (analyticOrderNatAt χ.LFunction ρ : ℝ) * ((3 / 4 * d) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left h4 hord
      _ = (analyticOrderNatAt χ.LFunction ρ : ℝ) * (20 / 9 * ((5 / 2 * d ^ 2)⁻¹ * 2)) := by
          rw [h10]
      _ ≤ (analyticOrderNatAt χ.LFunction ρ : ℝ) *
            (20 / 9 * ∫ u : ℝ, (Icc (ρ.im - 1) (ρ.im + 1)).indicator k u) := by
          apply mul_le_mul_of_nonneg_left _ hord
          linarith
      _ = _ := by ring
  have hii : ∀ ρ ∈ Sf, Integrable (fun u : ℝ => (analyticOrderNatAt χ.LFunction ρ : ℝ) *
      (Icc (ρ.im - 1) (ρ.im + 1)).indicator k u) := fun ρ _ =>
    (hkc.integrableOn_Icc.integrable_indicator measurableSet_Icc).const_mul _
  have hstep : Psum χ Sf σ t ≤ 20 / 9 * ∫ u : ℝ, ∑ ρ ∈ Sf,
      (analyticOrderNatAt χ.LFunction ρ : ℝ) * (Icc (ρ.im - 1) (ρ.im + 1)).indicator k u := by
    rw [integral_finsetSum _ hii, Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hpt : ∀ u : ℝ, ∑ ρ ∈ Sf, (analyticOrderNatAt χ.LFunction ρ : ℝ) *
      (Icc (ρ.im - 1) (ρ.im + 1)).indicator k u ≤
      6 * Kz * Goldbach.logHeight N x * (1 + |u - x|) ^ (-(3 / 2 : ℝ)) := by
    intro u
    obtain ⟨hfin, hc⟩ := hcount N grh χ hχ u
    have h1 : ∑ ρ ∈ Sf, (analyticOrderNatAt χ.LFunction ρ : ℝ) *
        (Icc (ρ.im - 1) (ρ.im + 1)).indicator k u =
        k u * ∑ ρ ∈ Sf.filter (fun ρ => u ∈ Icc (ρ.im - 1) (ρ.im + 1)),
          (analyticOrderNatAt χ.LFunction ρ : ℝ) := by
      have e1 : ∑ ρ ∈ Sf, (analyticOrderNatAt χ.LFunction ρ : ℝ) *
          (Icc (ρ.im - 1) (ρ.im + 1)).indicator k u =
          ∑ ρ ∈ Sf, (if u ∈ Icc (ρ.im - 1) (ρ.im + 1) then
            k u * (analyticOrderNatAt χ.LFunction ρ : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro ρ _
        by_cases hu : u ∈ Icc (ρ.im - 1) (ρ.im + 1)
        · rw [Set.indicator_of_mem hu, ite_eq_left hu]
          ring
        · rw [Set.indicator_of_notMem hu, ite_eq_right hu, mul_zero]
      have e2 := Finset.sum_filter (s := Sf) (fun ρ : ℂ => u ∈ Icc (ρ.im - 1) (ρ.im + 1))
        (fun ρ => k u * (analyticOrderNatAt χ.LFunction ρ : ℝ))
      rw [e1, ← e2, Finset.mul_sum]
    have h2 := slice_mass χ u (Sf.filter (fun ρ => u ∈ Icc (ρ.im - 1) (ρ.im + 1))) hfin (by
      intro ρ hρ
      have hm := Finset.mem_filter.mp hρ
      have hρS : ρ ∈ S := (Finset.mem_filter.mp hm.1).1
      obtain ⟨hre, hz⟩ := hS ρ hρS
      refine ⟨by rw [hre]; norm_num, by rw [hre]; norm_num, ?_, hz⟩
      exact abs_le.mpr ⟨by linarith [hm.2.2], by linarith [hm.2.1]⟩)
    have h3 := logHeight_weight N u x
    have h4 : k u ≤ 2 * ((1 + |u - x|) ^ 2)⁻¹ := by
      simp only [k]
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : |u - x| ^ 2 = (u - x) ^ 2 := sq_abs _
      nlinarith [sq_nonneg (|u - x| - 1), abs_nonneg (u - x)]
    rw [h1]
    have hsum0 : 0 ≤ ∑ ρ ∈ Sf.filter (fun ρ => u ∈ Icc (ρ.im - 1) (ρ.im + 1)),
        (analyticOrderNatAt χ.LFunction ρ : ℝ) := Finset.sum_nonneg (fun ρ _ => Nat.cast_nonneg _)
    have hpw : 0 ≤ (1 + |u - x|) ^ (1 / 2 : ℝ) := by positivity
    have hinv : 0 ≤ ((1 + |u - x|) ^ 2)⁻¹ := by positivity
    calc k u * ∑ ρ ∈ Sf.filter (fun ρ => u ∈ Icc (ρ.im - 1) (ρ.im + 1)),
          (analyticOrderNatAt χ.LFunction ρ : ℝ)
        ≤ (2 * ((1 + |u - x|) ^ 2)⁻¹) *
            (Kz * (3 * Goldbach.logHeight N x * (1 + |u - x|) ^ (1 / 2 : ℝ))) := by
          apply mul_le_mul h4 _ hsum0 (by positivity)
          exact (h2.trans hc).trans (mul_le_mul_of_nonneg_left h3 hKz.le)
      _ = 6 * Kz * Goldbach.logHeight N x *
            ((1 + |u - x|) ^ (1 / 2 : ℝ) * ((1 + |u - x|) ^ 2)⁻¹) := by ring
      _ = _ := by rw [half_pow_mul]
  have hG : Integrable (fun u : ℝ => 6 * Kz * Goldbach.logHeight N x *
      (1 + |u - x|) ^ (-(3 / 2 : ℝ))) := (hardy_decay_integrable.comp_sub_right x).const_mul _
  have hmono : ∫ u : ℝ, ∑ ρ ∈ Sf, (analyticOrderNatAt χ.LFunction ρ : ℝ) *
      (Icc (ρ.im - 1) (ρ.im + 1)).indicator k u ≤ 6 * Kz * Goldbach.logHeight N x * Jdecay := by
    have h5 : ∫ u : ℝ, 6 * Kz * Goldbach.logHeight N x * (1 + |u - x|) ^ (-(3 / 2 : ℝ)) =
        6 * Kz * Goldbach.logHeight N x * Jdecay := by
      rw [integral_const_mul,
        integral_sub_right_eq_self (fun u : ℝ => (1 + |u|) ^ (-(3 / 2 : ℝ))) x]
      rfl
    rw [← h5]
    apply integral_mono_of_nonneg
    · refine Filter.Eventually.of_forall (fun u => Finset.sum_nonneg (fun ρ _ => ?_))
      exact mul_nonneg (Nat.cast_nonneg _) (Set.indicator_nonneg (fun u _ => hk0 u) u)
    · exact hG
    · exact Filter.Eventually.of_forall hpt
  have hKL : 0 ≤ Kz * Goldbach.logHeight N x := by positivity
  nlinarith

theorem psum_sq_int {N : ℕ} [NeZero N] (χ : Character N) (Z : Finset ℂ) (σ : ℝ) (hσ : 0 < σ)
    (x M : ℝ) (hM : ∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℝ) ≤ M) :
    ∫ t in Icc (x - 1 / 2) (x + 1 / 2), Psum χ Z σ t ^ 2 ≤ Real.pi * M ^ 2 / σ ^ 3 := by
  have hM0 : 0 ≤ ∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℝ) :=
    Finset.sum_nonneg (fun ρ _ => Nat.cast_nonneg _)
  have hMn : 0 ≤ M := hM0.trans hM
  have hii : ∀ ρ ∈ Z, Integrable (fun t : ℝ => (analyticOrderNatAt χ.LFunction ρ : ℝ) *
      (σ ^ 2 + (t - ρ.im) ^ 2)⁻¹) := fun ρ _ => (cauchy_integrable hσ ρ.im).const_mul _
  have hPint : Integrable (fun t : ℝ => Psum χ Z σ t) := by
    unfold Psum
    exact integrable_finsetSum Z hii
  have hPtot : ∫ t : ℝ, Psum χ Z σ t ≤ M * (Real.pi / σ) := by
    unfold Psum
    rw [integral_finsetSum Z hii]
    simp_rw [integral_const_mul, cauchy_integral hσ]
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hM (by positivity)
  have hsup : ∀ t : ℝ, Psum χ Z σ t ≤ M / σ ^ 2 := by
    intro t
    unfold Psum
    have h1 : ∀ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℝ) * (σ ^ 2 + (t - ρ.im) ^ 2)⁻¹ ≤
        (analyticOrderNatAt χ.LFunction ρ : ℝ) * (σ ^ 2)⁻¹ := by
      intro ρ _
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact inv_anti₀ (by positivity) (by nlinarith [sq_nonneg (t - ρ.im)])
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.sum_mul, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hM (by positivity)
  have hpt : ∀ t : ℝ, Psum χ Z σ t ^ 2 ≤ M / σ ^ 2 * Psum χ Z σ t := by
    intro t
    have h0 := Psum_nonneg χ Z σ t
    have h1 := hsup t
    nlinarith
  have hstep : ∫ t in Icc (x - 1 / 2) (x + 1 / 2), Psum χ Z σ t ^ 2 ≤
      ∫ t in Icc (x - 1 / 2) (x + 1 / 2), M / σ ^ 2 * Psum χ Z σ t := by
    apply integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall (fun t => sq_nonneg _)
    · exact (hPint.const_mul _).integrableOn
    · exact Filter.Eventually.of_forall hpt
  have hstep2 : ∫ t in Icc (x - 1 / 2) (x + 1 / 2), M / σ ^ 2 * Psum χ Z σ t ≤
      M / σ ^ 2 * (M * (Real.pi / σ)) := by
    rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (setIntegral_le_integral hPint
      (Filter.Eventually.of_forall (fun t => Psum_nonneg χ Z σ t))).trans hPtot
  refine (hstep.trans hstep2).trans (le_of_eq ?_)
  field_simp

/-! ### Window bound and assembly -/

def Ecol (N : ℕ) [NeZero N] (m : ℕ) (χ : Character N) (s : ℂ) : ℂ :=
  column N m χ s + logDeriv χ.LFunction (1 / 2 + s)

theorem errF_eq (N : ℕ) [NeZero N] (m : ℕ) (χ : Character N) (σ t : ℝ) :
    errF N m χ σ t = ‖Ecol N m χ (line σ t)‖ ^ 2 / ‖1 + line σ t‖ ^ 2 := by
  unfold errF Ecol
  rw [norm_div, div_pow, logDeriv_apply]
  congr 2
  rw [neg_div, ← neg_add', norm_neg, add_comm]

theorem column_continuous (N : ℕ) [NeZero N] (m : ℕ) (χ : Character N) :
    Continuous (column N m χ) := by
  unfold column
  apply continuous_finsetSum
  intro n hn
  have hn0 : (n : ℂ) ≠ 0 := by
    have := (Finset.mem_Icc.mp hn).1
    exact_mod_cast (by omega : n ≠ 0)
  apply Continuous.mul _ continuous_const
  apply Continuous.mul continuous_const
  exact Continuous.const_cpow (by fun_prop) (Or.inl hn0)

theorem column_norm_le (N : ℕ) [NeZero N] (m : ℕ) (hN : 2 ≤ N) (hm : 1 ≤ m) (χ : Character N)
    (s : ℂ) (hs : 0 ≤ s.re) :
    ‖column N m χ s‖ ≤ ∑ n ∈ Finset.Icc 1 ⌊XX N m⌋₊, ArithmeticFunction.vonMangoldt n := by
  unfold column
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun n hn => ?_))
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  obtain ⟨ht0, ht1⟩ := taper_mem (XX_gt_one hN hm) n
  have hL : (0 : ℝ) ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0, Complex.norm_natCast_cpow_of_pos hn1]
  have h1 : ‖χ (n : ZMod N)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
  have h2 : (n : ℝ) ^ (-(1 / 2 + s)).re ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos hnR
    simp
    linarith
  have h3 : 0 ≤ (n : ℝ) ^ (-(1 / 2 + s)).re := by positivity
  calc ArithmeticFunction.vonMangoldt n * ‖χ (n : ZMod N)‖ * (n : ℝ) ^ (-(1 / 2 + s)).re *
        taper (XX N m) n
      ≤ ArithmeticFunction.vonMangoldt n * 1 * 1 * 1 := by
        apply mul_le_mul _ ht1 ht0 (by positivity)
        apply mul_le_mul _ h2 h3 (by positivity)
        exact mul_le_mul_of_nonneg_left h1 hL
    _ = ArithmeticFunction.vonMangoldt n := by ring

theorem Psum_continuous {N : ℕ} [NeZero N] (χ : Character N) (Z : Finset ℂ) {σ : ℝ}
    (hσ : 0 < σ) : Continuous (fun t : ℝ => Psum χ Z σ t) := by
  unfold Psum
  apply continuous_finsetSum
  intro ρ _
  have hden : Continuous (fun t : ℝ => σ ^ 2 + (t - ρ.im) ^ 2) := by fun_prop
  have hpos : ∀ t : ℝ, σ ^ 2 + (t - ρ.im) ^ 2 ≠ 0 := fun t => by positivity
  exact continuous_const.mul (hden.inv₀ hpos)

set_option maxHeartbeats 1000000 in
theorem E_pointwise : ∃ c1 : ℝ, 0 < c1 ∧ ∀ (N : ℕ) [NeZero N], 4 ≤ N → GRH N →
    ∀ χ : Character N, χ ≠ 1 → ∀ m : ℕ, 1 ≤ m → ∀ σ : ℝ, 0 < σ → σ ≤ 1 → ∀ x : ℝ,
    ∀ Z : Finset ℂ, (∀ ρ : ℂ, ρ.re = 1 / 2 → χ.LFunction ρ = 0 → |ρ.im - x| ≤ 2 → ρ ∈ Z) →
    ∀ t : ℝ, |t - x| ≤ 1 / 2 →
      ‖Ecol N m χ (line σ t)‖ ≤ Y2 N m ^ (-σ) / LXr N m *
        (c1 * Goldbach.logHeight N x + 2 * Psum χ Z σ t) := by
  classical
  obtain ⟨AL, hAL, hleft⟩ := left_bound
  obtain ⟨Cf, hCf, hfar⟩ := far_bound
  refine ⟨AL + 2 * Cf, by positivity, ?_⟩
  intro N _ hN4 grh χ hχ m hm σ hσ hσ1 x Z hZ t htx
  have hN2 : 2 ≤ N := by omega
  have hY := Y2_ge hN2 hm
  have hL := LXr_pos hN2 hm
  set s : ℂ := line σ t with hs
  have hsre : s.re = σ := line_re σ t
  have hsim : s.im = t := line_im σ t
  have hLb := hleft N hN4 grh χ hχ m hm s (by rw [hsre]; exact hσ) (by rw [hsre]; exact hσ1)
  rw [hsre, hsim] at hLb
  have hZb : ∀ S : Finset ℂ, (∀ ρ ∈ S, ρ.re = 1 / 2 ∧ χ.LFunction ρ = 0) →
      ‖∑ ρ ∈ S, (analyticOrderNatAt χ.LFunction ρ : ℂ) * Kc N m (ρ - (1 / 2 + s))‖ ≤
        2 * Y2 N m ^ (-σ) / LXr N m * (Psum χ Z σ t + Cf * Goldbach.logHeight N x) := by
    intro S hS
    have h1 := zero_sum_norm χ m hN2 hm s (by rw [hsre]; exact hσ) S (fun ρ hρ => (hS ρ hρ).1)
    rw [hsre, hsim] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hsplit : Psum χ S σ t = Psum χ (S.filter (fun ρ => 2 < |ρ.im - x|)) σ t +
        Psum χ (S.filter (fun ρ => ¬ 2 < |ρ.im - x|)) σ t := by
      unfold Psum
      rw [Finset.sum_filter_add_sum_filter_not]
    have hnear : Psum χ (S.filter (fun ρ => ¬ 2 < |ρ.im - x|)) σ t ≤ Psum χ Z σ t := by
      unfold Psum
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro ρ hρ
        have hm' := Finset.mem_filter.mp hρ
        exact hZ ρ (hS ρ hm'.1).1 (hS ρ hm'.1).2 (not_lt.mp hm'.2)
      · intro ρ _ _
        exact mul_nonneg (Nat.cast_nonneg _) (by positivity)
    have hfar' := hfar N grh χ hχ S hS x t σ htx
    linarith
  have hef := ef_bound N hN4 grh χ hχ m hm s (by rw [hsre]; exact hσ) (by rw [hsre]; exact hσ1)
    _ _ hLb hZb
  have hLHt : Goldbach.logHeight N t ≤ 2 * Goldbach.logHeight N x := by
    apply logHeight_compare
    have h1 : |t| ≤ |x| + |t - x| := by
      have := abs_add_le x (t - x)
      rwa [add_sub_cancel] at this
    linarith
  have hLHx := Goldbach.logHeight_ge_one N x
  have hpi : (1 : ℝ) / (2 * Real.pi) ≤ 1 / 6 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith [Real.pi_gt_three]
  have hq : 0 ≤ Y2 N m ^ (-σ) / LXr N m := by positivity
  have hP := Psum_nonneg χ Z σ t
  have hLbterm : (1 / (2 * Real.pi)) * (AL * Y2 N m ^ (-σ) * Goldbach.logHeight N t / LXr N m) ≤
      Y2 N m ^ (-σ) / LXr N m * (AL * Goldbach.logHeight N x) := by
    have e : AL * Y2 N m ^ (-σ) * Goldbach.logHeight N t / LXr N m =
        Y2 N m ^ (-σ) / LXr N m * (AL * Goldbach.logHeight N t) := by ring
    rw [e]
    have h2 : 0 ≤ Y2 N m ^ (-σ) / LXr N m * (AL * Goldbach.logHeight N t) := by
      have := Goldbach.logHeight_ge_one N t
      positivity
    have h3 : Y2 N m ^ (-σ) / LXr N m * (AL * Goldbach.logHeight N t) ≤
        Y2 N m ^ (-σ) / LXr N m * (AL * (2 * Goldbach.logHeight N x)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLHt hAL.le) hq
    nlinarith
  change ‖column N m χ s + logDeriv χ.LFunction (1 / 2 + s)‖ ≤ _
  refine hef.trans ?_
  have e2 : Y2 N m ^ (-σ) / LXr N m * ((AL + 2 * Cf) * Goldbach.logHeight N x + 2 * Psum χ Z σ t) =
      Y2 N m ^ (-σ) / LXr N m * (AL * Goldbach.logHeight N x) +
      2 * Y2 N m ^ (-σ) / LXr N m * (Psum χ Z σ t + Cf * Goldbach.logHeight N x) := by ring
  rw [e2]
  linarith

set_option maxHeartbeats 1000000 in
theorem E_window : ∃ CW : ℝ, 0 < CW ∧ ∀ (N : ℕ) [NeZero N], 4 ≤ N → GRH N →
    ∀ χ : Character N, χ ≠ 1 → ∀ m : ℕ, 1 ≤ m → ∀ σ : ℝ, 0 < σ → σ ≤ 1 → ∀ x : ℝ,
    ∫ t in Icc (x - 1 / 2) (x + 1 / 2), ‖Ecol N m χ (line σ t)‖ ^ 2 ≤
      CW * (Y2 N m ^ (-σ) / LXr N m) ^ 2 * Goldbach.logHeight N x ^ 2 / σ ^ 3 := by
  obtain ⟨c1, hc1, hpw⟩ := E_pointwise
  obtain ⟨Kn, hKn, hnear⟩ := near_set
  refine ⟨2 * c1 ^ 2 + 8 * Real.pi * Kn ^ 2, by positivity, ?_⟩
  intro N _ hN4 grh χ hχ m hm σ hσ hσ1 x
  have hN2 : 2 ≤ N := by omega
  have hY := Y2_ge hN2 hm
  have hL := LXr_pos hN2 hm
  obtain ⟨Z, hZ, hZm⟩ := hnear N grh χ hχ x
  set q : ℝ := Y2 N m ^ (-σ) / LXr N m with hq
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  set LH : ℝ := Goldbach.logHeight N x with hLH
  have hLH1 : 1 ≤ LH := Goldbach.logHeight_ge_one N x
  have hpt : ∀ t ∈ Icc (x - 1 / 2) (x + 1 / 2), ‖Ecol N m χ (line σ t)‖ ^ 2 ≤
      q ^ 2 * (2 * c1 ^ 2 * LH ^ 2 + 8 * Psum χ Z σ t ^ 2) := by
    intro t ht
    have htx : |t - x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1 := hpw N hN4 grh χ hχ m hm σ hσ hσ1 x Z hZ t htx
    have hP := Psum_nonneg χ Z σ t
    have h2 : ‖Ecol N m χ (line σ t)‖ ^ 2 ≤ (q * (c1 * LH + 2 * Psum χ Z σ t)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : (c1 * LH + 2 * Psum χ Z σ t) ^ 2 ≤ 2 * c1 ^ 2 * LH ^ 2 + 8 * Psum χ Z σ t ^ 2 := by
      nlinarith [sq_nonneg (c1 * LH - 2 * Psum χ Z σ t)]
    calc ‖Ecol N m χ (line σ t)‖ ^ 2 ≤ (q * (c1 * LH + 2 * Psum χ Z σ t)) ^ 2 := h2
      _ = q ^ 2 * (c1 * LH + 2 * Psum χ Z σ t) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (sq_nonneg q)
  have hP2int : IntegrableOn (fun t : ℝ => Psum χ Z σ t ^ 2) (Icc (x - 1 / 2) (x + 1 / 2)) :=
    ((Psum_continuous χ Z hσ).pow 2).integrableOn_Icc
  have hci : IntegrableOn (fun _ : ℝ => 2 * c1 ^ 2 * LH ^ 2) (Icc (x - 1 / 2) (x + 1 / 2)) :=
    integrableOn_const (by simp)
  have hRint : IntegrableOn (fun t : ℝ => q ^ 2 * (2 * c1 ^ 2 * LH ^ 2 + 8 * Psum χ Z σ t ^ 2))
      (Icc (x - 1 / 2) (x + 1 / 2)) := (hci.add (hP2int.const_mul 8)).const_mul _
  have hstep : ∫ t in Icc (x - 1 / 2) (x + 1 / 2), ‖Ecol N m χ (line σ t)‖ ^ 2 ≤
      ∫ t in Icc (x - 1 / 2) (x + 1 / 2),
        q ^ 2 * (2 * c1 ^ 2 * LH ^ 2 + 8 * Psum χ Z σ t ^ 2) := by
    apply integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall (fun t => sq_nonneg _)
    · exact hRint
    · exact (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hpt)
  have hps := psum_sq_int χ Z σ hσ x (Kn * LH) hZm
  have hval : ∫ t in Icc (x - 1 / 2) (x + 1 / 2),
      q ^ 2 * (2 * c1 ^ 2 * LH ^ 2 + 8 * Psum χ Z σ t ^ 2) =
      q ^ 2 * (2 * c1 ^ 2 * LH ^ 2 + 8 * ∫ t in Icc (x - 1 / 2) (x + 1 / 2), Psum χ Z σ t ^ 2) := by
    have h8 : ∫ t in Icc (x - 1 / 2) (x + 1 / 2), 8 * Psum χ Z σ t ^ 2 =
        8 * ∫ t in Icc (x - 1 / 2) (x + 1 / 2), Psum χ Z σ t ^ 2 := integral_const_mul _ _
    have hvol : x + 1 / 2 - (x - 1 / 2) = 1 := by ring
    rw [integral_const_mul, integral_add hci (hP2int.const_mul 8), h8,
      setIntegral_const, Measure.real, Real.volume_Icc, hvol]
    simp
  rw [hval] at hstep
  refine hstep.trans ?_
  have hs3 : 0 < σ ^ 3 := by positivity
  have hinv : 1 ≤ 1 / σ ^ 3 := by
    rw [le_div_iff₀ hs3]
    have : σ ^ 3 ≤ 1 := pow_le_one₀ hσ.le hσ1
    linarith
  have hfin : 2 * c1 ^ 2 * LH ^ 2 + 8 * (Real.pi * (Kn * LH) ^ 2 / σ ^ 3) ≤
      (2 * c1 ^ 2 + 8 * Real.pi * Kn ^ 2) * LH ^ 2 * (1 / σ ^ 3) := by
    have e : 8 * (Real.pi * (Kn * LH) ^ 2 / σ ^ 3) = 8 * Real.pi * Kn ^ 2 * LH ^ 2 * (1 / σ ^ 3) := by
      ring
    rw [e]
    have h0 : 0 ≤ 2 * c1 ^ 2 * LH ^ 2 := by positivity
    nlinarith
  calc q ^ 2 * (2 * c1 ^ 2 * LH ^ 2 + 8 * ∫ t in Icc (x - 1 / 2) (x + 1 / 2), Psum χ Z σ t ^ 2)
      ≤ q ^ 2 * (2 * c1 ^ 2 * LH ^ 2 + 8 * (Real.pi * (Kn * LH) ^ 2 / σ ^ 3)) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg q)
        linarith
    _ ≤ q ^ 2 * ((2 * c1 ^ 2 + 8 * Real.pi * Kn ^ 2) * LH ^ 2 * (1 / σ ^ 3)) :=
        mul_le_mul_of_nonneg_left hfin (sq_nonneg q)
    _ = _ := by ring

/-! ### Averaging over windows and the three conjuncts -/

theorem logHeight_le_logB (N : ℕ) [NeZero N] (x : ℝ) : Goldbach.logHeight N x ≤ logB N x := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne N))
  unfold Goldbach.logHeight logB
  apply Real.log_le_log (by positivity)
  have h : 2 * (2 + |x|) ≤ 100 * (5 + |x|) ^ 2 := by nlinarith [abs_nonneg x]
  nlinarith [mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ N)]

theorem Ecol_line_eq (N : ℕ) [NeZero N] (m : ℕ) (χ : Character N) (σ t : ℝ) :
    Ecol N m χ (line σ t) = column N m χ (line σ t) + logDerivative χ (line σ t) := by
  unfold Ecol logDerivative
  rw [logDeriv_apply]

theorem Ecol_line_cont (N : ℕ) [NeZero N] (grh : GRH N) (m : ℕ) (χ : Character N) (hχ : χ ≠ 1)
    {σ : ℝ} (hσ : 0 < σ) : Continuous (fun t : ℝ => Ecol N m χ (line σ t)) := by
  have hl : Continuous (fun t : ℝ => line σ t) := by
    unfold line
    fun_prop
  have h1 : Continuous (fun t : ℝ => column N m χ (line σ t)) :=
    (column_continuous N m χ).comp hl
  have h2 := logDeriv_line_cont N grh χ hχ hσ
  have h3 : (fun t : ℝ => Ecol N m χ (line σ t)) =
      fun t : ℝ => column N m χ (line σ t) + logDerivative χ (line σ t) :=
    funext (Ecol_line_eq N m χ σ)
  rw [h3]
  exact h1.add h2

theorem errF_continuous (N : ℕ) [NeZero N] (grh : GRH N) (m : ℕ) (χ : Character N)
    (hχ : χ ≠ 1) {σ : ℝ} (hσ : 0 < σ) : Continuous (errF N m χ σ) := by
  have hl : Continuous (fun t : ℝ => (1 : ℂ) + line σ t) := by
    unfold line
    fun_prop
  have h : errF N m χ σ = fun t => ‖Ecol N m χ (line σ t)‖ ^ 2 / ‖1 + line σ t‖ ^ 2 :=
    funext (errF_eq N m χ σ)
  rw [h]
  apply Continuous.div ((Ecol_line_cont N grh m χ hχ hσ).norm.pow 2) (hl.norm.pow 2)
  intro t
  exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (one_add_ne_zero (by rw [line_re]; exact hσ.le)))

theorem errF_integrable (N : ℕ) [NeZero N] (hN4 : 4 ≤ N) (grh : GRH N) (χ : Character N)
    (hχ : χ ≠ 1) (m : ℕ) (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ) : Integrable (errF N m χ σ) := by
  have hN2 : 2 ≤ N := by omega
  obtain ⟨Bq, hBq0, hBq⟩ := logDeriv_quarter N hN4 grh (a := σ) (b := σ) hσ le_rfl
  set Bc : ℝ := ∑ n ∈ Finset.Icc 1 ⌊XX N m⌋₊, ArithmeticFunction.vonMangoldt n with hBc
  have hBc0 : 0 ≤ Bc := Finset.sum_nonneg (fun n _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hg : ∀ s : ℂ, s.re ∈ Icc σ σ →
      ‖column N m χ s + logDerivative χ s‖ ≤ (Bc + Bq) * (1 + |s.im|) ^ (1 / 4 : ℝ) := by
    intro s hs
    have h1 := column_norm_le N m hN2 hm χ s (by linarith [hs.1])
    have h2 := hBq χ hχ s hs
    have h3 : (1 : ℝ) ≤ (1 + |s.im|) ^ (1 / 4 : ℝ) :=
      Real.one_le_rpow (by linarith [abs_nonneg s.im]) (by norm_num)
    calc ‖column N m χ s + logDerivative χ s‖ ≤ ‖column N m χ s‖ + ‖logDerivative χ s‖ :=
          norm_add_le _ _
      _ ≤ Bc + Bq * (1 + |s.im|) ^ (1 / 4 : ℝ) := add_le_add h1 h2
      _ ≤ (Bc + Bq) * (1 + |s.im|) ^ (1 / 4 : ℝ) := by nlinarith
  have hq := quarter_bound hσ (fun s => column N m χ s + logDerivative χ s) (Bc + Bq) hg σ
    ⟨le_rfl, le_rfl⟩
  have heq : ∀ t : ℝ, errF N m χ σ t =
      ‖(column N m χ (line σ t) + logDerivative χ (line σ t)) / (1 + line σ t)‖ ^ 2 := by
    intro t
    rw [errF_eq, Ecol_line_eq, norm_div, div_pow]
  refine Integrable.mono' (hardy_decay_integrable.const_mul (4 * (Bc + Bq) ^ 2))
    (errF_continuous N grh m χ hχ hσ).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun t => ?_))
  rw [heq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact hq t

set_option maxHeartbeats 1000000 in
theorem err_integral_bound : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N], 4 ≤ N → GRH N →
    ∀ χ : Character N, χ ≠ 1 → ∀ m : ℕ, 1 ≤ m → ∀ σ : ℝ, 0 < σ → σ ≤ 1 →
    ∫ t : ℝ, errF N m χ σ t ≤
      C * ((Y2 N m ^ (-σ) / LXr N m) ^ 2 * Real.log N ^ 2 / σ ^ 3) := by
  obtain ⟨CW, hCW, hwin⟩ := E_window
  have hJ := Jdecay_nonneg
  refine ⟨16 * CW * 16129 * (Jdecay + 1), by positivity, ?_⟩
  intro N _ hN4 grh χ hχ m hm σ hσ hσ1
  have hN2 : 2 ≤ N := by omega
  have hY := Y2_ge hN2 hm
  have hL := LXr_pos hN2 hm
  have hlogN := log_ge_one hN4
  set q : ℝ := Y2 N m ^ (-σ) / LXr N m with hq
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hs3 : 0 < σ ^ 3 := by positivity
  set D : ℝ := 16 * CW * 16129 * (q ^ 2 * Real.log N ^ 2 / σ ^ 3) with hD
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  let W : ℝ → ℝ := errF N m χ σ
  have hWint : Integrable W := errF_integrable N hN4 grh χ hχ m hm hσ
  have hEc := Ecol_line_cont N grh m χ hχ hσ
  let k : ℝ → ℝ := Set.indicator (Icc (-(1 / 2 : ℝ)) (1 / 2)) (fun _ => (1 : ℝ))
  have hk : Integrable k :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  have hkint : ∫ x : ℝ, k x = 1 := by
    simp only [k]
    rw [integral_indicator measurableSet_Icc, setIntegral_const, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hconv := MeasureTheory.integral_convolution (L := ContinuousLinearMap.mul ℝ ℝ)
    (μ := volume) (ν := volume) hWint hk
  rw [hkint, ContinuousLinearMap.mul_apply', mul_one] at hconv
  have hcx : ∀ x : ℝ, (MeasureTheory.convolution W k (ContinuousLinearMap.mul ℝ ℝ) volume) x =
      ∫ t in Icc (x - 1 / 2) (x + 1 / 2), W t := by
    intro x
    rw [MeasureTheory.convolution_def, ← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards [] with t
    simp only [ContinuousLinearMap.mul_apply', k, Set.indicator]
    by_cases ht : t ∈ Icc (x - 1 / 2) (x + 1 / 2)
    · have h2 : x - t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [ite_eq_left ht, ite_eq_left h2, mul_one]
    · have h2 : x - t ∉ Icc (-(1 / 2 : ℝ)) (1 / 2) := by
        intro h3
        exact ht ⟨by linarith [h3.2], by linarith [h3.1]⟩
      rw [ite_eq_right ht, ite_eq_right h2, mul_zero]
  have hG : ∀ x : ℝ, (MeasureTheory.convolution W k (ContinuousLinearMap.mul ℝ ℝ) volume) x ≤
      D * (1 + |x|) ^ (-(3 / 2 : ℝ)) := by
    intro x
    rw [hcx x]
    have hx : 0 < 1 + |x| := by positivity
    have hpt : ∀ t ∈ Icc (x - 1 / 2) (x + 1 / 2),
        W t ≤ 16 * ((1 + |x|) ^ 2)⁻¹ * ‖Ecol N m χ (line σ t)‖ ^ 2 := by
      intro t ht
      have h1 := one_add_line_norm_lower hσ.le t
      have h2 : |x| - 1 / 2 ≤ |t| := by
        have h3 : |x| ≤ |t| + |x - t| := by
          have := abs_add_le t (x - t)
          rwa [add_sub_cancel] at this
        have h4 : |x - t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
        linarith
      have h5 : 1 / 4 * (1 + |x|) ≤ ‖1 + line σ t‖ := by linarith [abs_nonneg x]
      have h6 : 0 < ‖1 + line σ t‖ := lt_of_lt_of_le (by positivity) h5
      have h7 : (1 / 4 * (1 + |x|)) ^ 2 ≤ ‖1 + line σ t‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) h5 2
      simp only [W]
      rw [errF_eq, div_le_iff₀ (by positivity)]
      have h8 : 0 ≤ ‖Ecol N m χ (line σ t)‖ ^ 2 := sq_nonneg _
      have h9 : (16 : ℝ) * ((1 + |x|) ^ 2)⁻¹ * (1 / 4 * (1 + |x|)) ^ 2 = 1 := by
        field_simp
        ring
      calc ‖Ecol N m χ (line σ t)‖ ^ 2
          = (16 : ℝ) * ((1 + |x|) ^ 2)⁻¹ * (1 / 4 * (1 + |x|)) ^ 2 *
              ‖Ecol N m χ (line σ t)‖ ^ 2 := by rw [h9, one_mul]
        _ ≤ (16 : ℝ) * ((1 + |x|) ^ 2)⁻¹ * ‖1 + line σ t‖ ^ 2 *
              ‖Ecol N m χ (line σ t)‖ ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ h8
            apply mul_le_mul_of_nonneg_left h7
            positivity
        _ = _ := by ring
    have hci : IntegrableOn (fun t : ℝ => 16 * ((1 + |x|) ^ 2)⁻¹ *
        ‖Ecol N m χ (line σ t)‖ ^ 2) (Icc (x - 1 / 2) (x + 1 / 2)) :=
      (Continuous.mul continuous_const (hEc.norm.pow 2)).integrableOn_Icc
    have h1 := setIntegral_mono_on hWint.integrableOn hci measurableSet_Icc hpt
    rw [integral_const_mul] at h1
    have h2 := hwin N hN4 grh χ hχ m hm σ hσ hσ1 x
    have hLH1 := Goldbach.logHeight_ge_one N x
    have h3 : Goldbach.logHeight N x ^ 2 ≤ 16129 * Real.log N ^ 2 * (1 + |x|) ^ (1 / 4 : ℝ) :=
      (pow_le_pow_left₀ (by linarith) (logHeight_le_logB N x) 2).trans (logB_sq_le N hN4 x)
    have h4 : 0 ≤ (16 : ℝ) * ((1 + |x|) ^ 2)⁻¹ := by positivity
    have h5 : ((1 + |x|) ^ 2)⁻¹ * (1 + |x|) ^ (1 / 4 : ℝ) ≤ (1 + |x|) ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast (1 + |x|) 2, ← Real.rpow_neg hx.le, ← Real.rpow_add hx]
      apply Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg x])
      norm_num
    have hcq : 0 ≤ CW * q ^ 2 / σ ^ 3 := by positivity
    calc ∫ t in Icc (x - 1 / 2) (x + 1 / 2), W t
        ≤ 16 * ((1 + |x|) ^ 2)⁻¹ *
            ∫ t in Icc (x - 1 / 2) (x + 1 / 2), ‖Ecol N m χ (line σ t)‖ ^ 2 := h1
      _ ≤ 16 * ((1 + |x|) ^ 2)⁻¹ * (CW * q ^ 2 * Goldbach.logHeight N x ^ 2 / σ ^ 3) :=
          mul_le_mul_of_nonneg_left h2 h4
      _ = 16 * ((1 + |x|) ^ 2)⁻¹ * (CW * q ^ 2 / σ ^ 3 * Goldbach.logHeight N x ^ 2) := by ring
      _ ≤ 16 * ((1 + |x|) ^ 2)⁻¹ *
            (CW * q ^ 2 / σ ^ 3 * (16129 * Real.log N ^ 2 * (1 + |x|) ^ (1 / 4 : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ h4
          exact mul_le_mul_of_nonneg_left h3 hcq
      _ = D * (((1 + |x|) ^ 2)⁻¹ * (1 + |x|) ^ (1 / 4 : ℝ)) := by
          rw [hD]
          ring
      _ ≤ D * (1 + |x|) ^ (-(3 / 2 : ℝ)) := mul_le_mul_of_nonneg_left h5 hD0
  have hmono : ∫ x : ℝ, (MeasureTheory.convolution W k (ContinuousLinearMap.mul ℝ ℝ) volume) x ≤
      D * Jdecay := by
    rw [Jdecay, ← integral_const_mul]
    apply integral_mono_of_nonneg
    · refine Filter.Eventually.of_forall (fun x => ?_)
      rw [hcx x]
      exact setIntegral_nonneg measurableSet_Icc (fun t _ => sq_nonneg _)
    · exact hardy_decay_integrable.const_mul _
    · exact Filter.Eventually.of_forall hG
  rw [hconv] at hmono
  refine hmono.trans ?_
  have hpos : 0 ≤ q ^ 2 * Real.log N ^ 2 / σ ^ 3 := by positivity
  rw [hD]
  nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 16 * CW * 16129) hpos) hJ]

theorem rate_final {N m : ℕ} (hN4 : 4 ≤ N) (hm : 1 ≤ m) {σ : ℝ}
    (hσ1 : 1 / Real.log N ≤ σ) :
    (Y2 N m ^ (-σ) / LXr N m) ^ 2 * Real.log N ^ 2 / σ ^ 3 ≤
      Real.exp (-2 * (m : ℝ)) * Real.log N ^ 3 / (m : ℝ) ^ 2 := by
  have hN2 : 2 ≤ N := by omega
  have hY := Y2_ge hN2 hm
  have hL1 := log_ge_one hN4
  have hLpos : 0 < Real.log (N : ℝ) := by linarith
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hσ : 0 < σ := lt_of_lt_of_le (by positivity) hσ1
  have hy : 1 ≤ σ * Real.log N := by
    rw [div_le_iff₀ hLpos] at hσ1
    exact hσ1
  have hpow : Y2 N m ^ (-σ) = Real.exp (-(m * (σ * Real.log N))) := by
    rw [Real.rpow_def_of_pos (by linarith), log_Y2]
    unfold LXr
    congr 1
    ring
  have hexp : (Y2 N m ^ (-σ)) ^ 2 ≤ Real.exp (-2 * (m : ℝ)) := by
    rw [hpow, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith
  have hinv : 1 / σ ≤ Real.log N := by
    rw [div_le_iff₀ hσ]
    linarith
  have hinv3 : (1 / σ) ^ 3 ≤ Real.log N ^ 3 := pow_le_pow_left₀ (by positivity) hinv 3
  have e : (Y2 N m ^ (-σ) / LXr N m) ^ 2 * Real.log N ^ 2 / σ ^ 3 =
      (Y2 N m ^ (-σ)) ^ 2 * (1 / σ) ^ 3 / (m : ℝ) ^ 2 := by
    unfold LXr
    field_simp
  rw [e]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul hexp hinv3 (by positivity) (Real.exp_pos _).le

theorem core : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N], Even N → Real.exp 10 < (N : ℝ) → GRH N →
    ∀ (χ : DirichletCharacter ℂ N), χ (-1) = -1 → ∀ m : ℕ, 1 ≤ m →
    ∀ σ : ℝ, 1 / Real.log N ≤ σ → σ ≤ 1 →
      (∀ t : ℝ, χ.LFunction (1 / 2 + line σ t) ≠ 0) ∧
      MeasureTheory.Integrable (errF N m χ σ) ∧
      (∫ t : ℝ, errF N m χ σ t) ≤ C * Real.exp (-2 * (m : ℝ)) * (Real.log N) ^ 3 / (m : ℝ) ^ 2 := by
  obtain ⟨C, hC, hint⟩ := err_integral_bound
  refine ⟨C, hC, ?_⟩
  intro N _ _even big grh χ hodd m hm σ hσ1 hσ2
  have hχ : χ ≠ 1 := odd_character_ne_one χ hodd
  have hN4 := (large_parameters big).1
  have hLpos : 0 < Real.log (N : ℝ) := (large_parameters big).2.1
  have hσ : 0 < σ := lt_of_lt_of_le (by positivity) hσ1
  refine ⟨?_, errF_integrable N hN4 grh χ hχ m hm hσ, ?_⟩
  · intro t
    apply LFunction_ne_zero_of_GRH grh χ hχ
    rw [Complex.add_re, line_re]
    norm_num
    exact hσ
  · refine (hint N hN4 grh χ hχ m hm σ hσ hσ2).trans ?_
    have h := mul_le_mul_of_nonneg_left (rate_final hN4 hm hσ1) hC.le
    refine h.trans (le_of_eq ?_)
    ring

end BPE

end

theorem Conjectures.Goldbach.BlueSpectralPerronColumnEnergy : (by
  classical
  exact
    let localGRH : ℕ → Prop := fun N =>
      ∀ (d : ℕ) (_ : NeZero d), d ∣ N → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1 / 2
    let X : ℕ → ℕ → ℝ := fun N m => ((N : ℝ)^m)^2
    let taper : ℝ → ℕ → ℝ := fun X n =>
      if (n : ℝ) ≤ Real.sqrt X then 1
      else if (n : ℝ) ≤ X then Real.log (X / n) / Real.log (Real.sqrt X)
      else 0
    let column : (N : ℕ) → [NeZero N] → ℕ → DirichletCharacter ℂ N → ℂ → ℂ :=
      fun N _ m χ s =>
        ∑ n ∈ Finset.Icc 1 ⌊X N m⌋₊,
          (↑(ArithmeticFunction.vonMangoldt n) : ℂ) * χ n * (n : ℂ)^(-(1/2+s)) *
            (↑(taper (X N m) n) : ℂ)
    let line : ℝ → ℝ → ℂ := fun σ t => (σ : ℂ) + (t : ℂ) * Complex.I
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N], Even N →
      Real.exp 10 < (N : ℝ) → localGRH N →
      ∀ (χ : DirichletCharacter ℂ N), χ (-1) = -1 →
        ∀ (m : ℕ), 1 ≤ m → ∀ σ : ℝ, 1 / Real.log N ≤ σ → σ ≤ 1 →
          let err : ℝ → ℝ := fun t =>
            let s := line σ t
            ‖(-deriv χ.LFunction (1/2+s) / χ.LFunction (1/2+s) - column N m χ s) /
              (1+s)‖^2
          (∀ t : ℝ, χ.LFunction (1/2+line σ t) ≠ 0) ∧ MeasureTheory.Integrable err ∧
            (∫ t : ℝ, err t) ≤ C * Real.exp (-2*(m : ℝ)) * (Real.log N)^3 / (m : ℝ)^2) := by
  classical
  obtain ⟨C, hC, hcore⟩ := BPE.core
  refine ⟨C, hC, ?_⟩
  intro N inst even big grh χ hodd m hm σ hσ1 hσ2
  obtain ⟨h1, h2, h3⟩ := hcore N even big grh χ hodd m hm σ hσ1 hσ2
  exact ⟨h1, h2, h3⟩
