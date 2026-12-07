import Mathlib
import Main
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae
import Conjectures.Cuts.Taskc98e29c7c40440bfed306184
import Conjectures.Cuts.Task784adf3ee775545957178eba.M01LogSplit

noncomputable section

namespace T784.TailTransfer

section SZM

open Filter Real Finset
open scoped Topology

noncomputable def harmonicUpper (n : ℕ) : ℝ :=
  (harmonic n : ℝ) - Real.log n - 1 / (2 * ((n : ℝ) + 1))

theorem harmonicUpper_step {n : ℕ} (hn : 0 < n) :
    harmonicUpper (n + 1) ≤ harmonicUpper n := by
  let r : ℝ := n
  have hr : 0 < r := by
    dsimp [r]
    exact_mod_cast hn
  have hs := Real.hasSum_log_one_add_inv hr
  have h := hs.summable.sum_le_tsum (Finset.range 1) (fun k _ => by positivity)
  rw [hs.tsum_eq] at h
  have hlog : 2 / (2 * r + 1) ≤ Real.log (1 + r⁻¹) := by
    simpa [Finset.sum_range_one, div_eq_mul_inv, mul_assoc] using h
  have heq : Real.log (1 + r⁻¹) = Real.log (r + 1) - Real.log r := by
    rw [← Real.log_div (by positivity : r + 1 ≠ 0) hr.ne']
    congr 1
    field_simp
  rw [heq] at hlog
  have hb : 1 / (r + 1) + 1 / (2 * (r + 1)) - 1 / (2 * (r + 2))
      ≤ 2 / (2 * r + 1) := by
    have hp : 0 < (2 * r + 1) * (r + 1) * (r + 2) := by positivity
    refine le_of_mul_le_mul_right ?_ hp
    field_simp
    nlinarith only [hr]
  unfold harmonicUpper
  rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
  push_cast
  change (harmonic n : ℝ) + (r + 1)⁻¹ - Real.log (r + 1) - 1 / (2 * (r + 1 + 1)) ≤
    (harmonic n : ℝ) - Real.log r - 1 / (2 * (r + 1))
  rw [show r + 1 + 1 = r + 2 by ring, ← one_div]
  linarith only [hlog, hb]

theorem gamma_le_harmonicUpper {n : ℕ} (hn : 0 < n) :
    Real.eulerMascheroniConstant ≤ harmonicUpper n := by
  have hzero : Tendsto (fun k : ℕ => 1 / (2 * ((k : ℝ) + 1))) atTop (𝓝 0) := by
    have hcast : Tendsto (fun k : ℕ => ((k : ℝ) + 1)) atTop atTop := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
        (tendsto_natCast_atTop_atTop (R := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
    have ht : Tendsto (fun k : ℕ => 2 * ((k : ℝ) + 1)) atTop atTop :=
      hcast.const_mul_atTop (by norm_num)
    exact tendsto_const_nhds.div_atTop ht
  have ht : Tendsto harmonicUpper atTop (𝓝 Real.eulerMascheroniConstant) := by
    unfold harmonicUpper
    simpa only [sub_zero] using Real.tendsto_harmonic_sub_log.sub hzero
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop n] with k hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction j with
  | zero => simp
  | succ j ih =>
      exact (harmonicUpper_step (n := n + j) (by omega)).trans (ih (by omega))

set_option maxRecDepth 8192 in
theorem gamma_le : Real.eulerMascheroniConstant ≤ 0.57722201 := by
  have hn := gamma_le_harmonicUpper (n := 256) (by norm_num)
  have hrat : harmonic 256 ≤ (612434497 : ℚ) / 100000000 := by
    rw [harmonic]
    decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).2 hrat
  push_cast at hr
  have hlog : Real.log (256 : ℝ) = 8 * Real.log 2 := by
    rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]
    norm_num
  norm_num only [harmonicUpper, Nat.cast_ofNat] at hn
  rw [hlog] at hn
  linarith only [hr, hn, Real.log_two_gt_d9]

theorem log_four_pi_ge : 2.5310239 ≤ Real.log (4 * Real.pi) := by
  let a : ℝ := 3.14159265358979323846 / 2 - 1
  have ha : 0 ≤ a := by norm_num [a]
  have hs := Real.hasSum_log_one_add ha
  have h := hs.summable.sum_le_tsum (Finset.range 4) (fun k _ => by positivity)
  rw [hs.tsum_eq] at h
  have hr : 0.4515824 ≤ Real.log (1 + a) := by
    refine le_trans ?_ h
    norm_num [a, Finset.sum_range_succ]
  have ht : Real.log (1 + a) ≤ Real.log (Real.pi / 2) := by
    apply Real.log_le_log (by positivity)
    dsimp [a]
    linarith only [Real.pi_gt_d20]
  have heq : Real.log (4 * Real.pi) = 3 * Real.log 2 + Real.log (Real.pi / 2) := by
    rw [show 4 * Real.pi = (2 : ℝ) ^ 3 * (Real.pi / 2) by ring, Real.log_mul (by norm_num)
      (ne_of_gt (by positivity)), Real.log_pow]
    norm_num
  linarith only [heq, hr, ht, Real.log_two_gt_d9]

theorem xiConst_bound : 2 * SchoenfeldRH.xiConst ≤ 0.0462 := by
  unfold SchoenfeldRH.xiConst
  linarith only [gamma_le, log_four_pi_ge]

theorem zeroMass_bound (hRH : RiemannHypothesis) :
    (∑' ρ : {ρ : ℂ // Complex.riemannXi ρ = 0},
      (analyticOrderNatAt Complex.riemannXi ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) ≤ 0.0462 := by
  rw [(SchoenfeldRH.hasSum_zero_inv_norm_sq hRH).tsum_eq]
  exact xiConst_bound

end SZM

section SZL

open Set MeasureTheory Real Complex

noncomputable def weight (L u : ℝ) : ℝ := (1 + u) * Real.exp (-L * u)

noncomputable def logWeight (L : ℝ) : ℝ := 1 / L + 1 / L ^ 2

theorem weight_nonneg (L : ℝ) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ weight L u := by
  unfold weight
  positivity

theorem weight_integrable {L : ℝ} (hL : 0 < L) :
    IntegrableOn (weight L) (Ioi 0) := by
  have he := integrableOn_exp_mul_Ioi (a := -L) (neg_neg_of_pos hL) 0
  have hp := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (1 : ℝ)) (p := (1 : ℝ))
    (b := L) (by norm_num) (by norm_num) hL
  have hfun : weight L = (fun u : ℝ => Real.exp (-L * u)) +
      (fun u : ℝ => u * Real.exp (-L * u)) := by
    funext u
    simp [weight, add_mul]
  rw [hfun]
  exact he.add (by simpa only [Real.rpow_one, neg_mul] using hp)

theorem weight_integral {L : ℝ} (hL : 0 < L) :
    (∫ u : ℝ in Ioi 0, weight L u) = logWeight L := by
  have he := integrableOn_exp_mul_Ioi (a := -L) (neg_neg_of_pos hL) 0
  have hp := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (1 : ℝ)) (p := (1 : ℝ))
    (b := L) (by norm_num) (by norm_num) hL
  simp only [Real.rpow_one, neg_mul] at hp
  have hpow := integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) hL
  norm_num [Real.Gamma_two, Real.rpow_two, neg_mul] at hpow
  simp only [weight, logWeight, add_mul, one_mul, neg_mul]
  have he' : IntegrableOn (fun u : ℝ => Real.exp (-(L * u))) (Ioi 0) := by
    simpa only [neg_mul] using he
  rw [integral_add he' hp, hpow]
  have hi := integral_exp_mul_Ioi (a := -L) (neg_neg_of_pos hL) 0
  simp only [neg_mul, mul_zero, Real.exp_zero, neg_div_neg_eq] at hi
  simp only [hi, one_div]

theorem norm_le_norm_add_real {z : ℂ} (hz : 0 ≤ z.re) {u : ℝ} (hu : 0 ≤ u) :
    ‖z‖ ≤ ‖z + (u : ℂ)‖ := by
  have hs : ‖z‖ ^ 2 ≤ ‖z + (u : ℂ)‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.ofReal_re,
      Complex.add_im, Complex.ofReal_im, add_zero]
    nlinarith only [mul_nonneg hz hu, sq_nonneg u]
  exact le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (norm_nonneg _) hs

noncomputable def kernel (L : ℝ) (z : ℂ) (u v : ℝ) : ℂ :=
  (weight L u : ℂ) * Complex.exp (-(z + (u : ℂ)) * (v : ℂ))

theorem kernel_integrable {L : ℝ} (hL : 0 < L) {z : ℂ} (hz : 0 < z.re) :
    Integrable (Function.uncurry (kernel L z))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hf := (weight_integrable hL).mul_prod
    (integrableOn_exp_mul_Ioi (a := -z.re) (neg_neg_of_pos hz) 0)
  refine hf.mono' (Continuous.aestronglyMeasurable ?_) ?_
  · unfold Function.uncurry kernel weight
    fun_prop
  · apply (Measure.ae_prod_iff_ae_ae ?_).2
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hule : 0 ≤ u := hu.le
      have hvle : 0 ≤ v := hv.le
      change ‖kernel L z u v‖ ≤ weight L u * Real.exp ((-z.re) * v)
      rw [kernel, norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg L hule),
        Complex.norm_exp]
      apply mul_le_mul_of_nonneg_left _ (weight_nonneg L hule)
      apply Real.exp_le_exp.mpr
      simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
      nlinarith only [mul_nonneg hule hvle]
    · apply measurableSet_le
      · unfold Function.uncurry kernel weight
        fun_prop
      · unfold weight
        fun_prop

theorem kernel_sum_u {L : ℝ} (hL : 0 < L) (z : ℂ) {v : ℝ} (hv : 0 < v) :
    (∫ u : ℝ in Ioi 0, kernel L z u v) =
      (logWeight (L + v) : ℂ) * Complex.exp (-z * (v : ℂ)) := by
  have hfun : ∀ u : ℝ, kernel L z u v = (weight (L + v) u : ℂ) * Complex.exp (-z * (v : ℂ)) := by
    intro u
    simp only [kernel, weight, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg,
      Complex.ofReal_add, Complex.ofReal_one, mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  simp_rw [hfun]
  rw [integral_mul_const, integral_complex_ofReal, weight_integral (add_pos hL hv)]

theorem kernel_sum_v (L : ℝ) {z : ℂ} (hz : 0 < z.re) {u : ℝ} (hu : 0 < u) :
    (∫ v : ℝ in Ioi 0, kernel L z u v) = (weight L u : ℂ) / (z + (u : ℂ)) := by
  have hre : (-(z + (u : ℂ))).re < 0 := by
    simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re]
    linarith only [hu, hz]
  unfold kernel
  rw [integral_const_mul, integral_exp_mul_complex_Ioi hre]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq]
  simp [div_eq_mul_inv]

theorem norm_shifted_integral_le {L : ℝ} (hL : 0 < L) {z : ℂ} (hz : 0 < z.re) :
    ‖∫ v : ℝ in Ioi 0, (logWeight (L + v) : ℂ) * Complex.exp (-z * (v : ℂ))‖
      ≤ logWeight L / ‖z‖ := by
  have hfub := integral_integral_swap (kernel_integrable hL hz)
  have hu : (∫ u : ℝ in Ioi 0, ∫ v : ℝ in Ioi 0, kernel L z u v) =
      ∫ u : ℝ in Ioi 0, (weight L u : ℂ) / (z + (u : ℂ)) :=
    setIntegral_congr_fun measurableSet_Ioi (fun _ hu => kernel_sum_v L hz hu)
  have hv : (∫ v : ℝ in Ioi 0, ∫ u : ℝ in Ioi 0, kernel L z u v) =
      ∫ v : ℝ in Ioi 0, (logWeight (L + v) : ℂ) * Complex.exp (-z * (v : ℂ)) :=
    setIntegral_congr_fun measurableSet_Ioi (fun _ hv => kernel_sum_u hL z hv)
  rw [← hv, ← hfub, hu, ← weight_integral hL, ← integral_div]
  refine norm_integral_le_of_norm_le ((weight_integrable hL).div_const _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr (fun h => by rw [h, Complex.zero_re] at hz; exact (lt_irrefl 0) hz)
  have hmono := norm_le_norm_add_real hz.le hu.le
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg L hu.le)]
  exact div_le_div_of_nonneg_left (weight_nonneg L hu.le) hzn hmono

noncomputable def zeroTerm (X : ℝ) (ρ : ℂ) : ℂ :=
  ∫ t : ℝ in Ioi X, (((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2) : ℝ) : ℂ) *
    (t : ℂ) ^ ρ / ρ

theorem exponential_change {X : ℝ} (hX : 1 < X) (ρ : ℂ) :
    zeroTerm X ρ = (Complex.exp ((ρ - 1) * (Real.log X : ℂ)) / ρ) *
      (∫ v : ℝ in Ioi 0, (logWeight (Real.log X + v) : ℂ) *
        Complex.exp (-(1 - ρ) * (v : ℂ))) := by
  let L : ℝ := Real.log X
  let F : ℝ → ℝ := fun v => Real.exp (L + v)
  let g : ℝ → ℂ := fun t => (((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2) : ℝ) : ℂ) *
    (t : ℂ) ^ ρ / ρ
  have hXp := zero_lt_one.trans hX
  have hLp : 0 < L := Real.log_pos hX
  have himg : F '' Ioi 0 = Ioi X := by
    ext t
    constructor
    · rintro ⟨v, hv, rfl⟩
      change X < Real.exp (L + v)
      rw [← Real.exp_log hXp]
      exact Real.exp_lt_exp.mpr (lt_add_of_pos_right _ hv)
    · intro ht
      have htp : 0 < t := hXp.trans ht
      have h := Real.log_lt_log hXp ht
      refine ⟨Real.log t - L, sub_pos.mpr h, ?_⟩
      change Real.exp (L + (Real.log t - L)) = t
      rw [show L + (Real.log t - L) = Real.log t by ring, Real.exp_log htp]
  have hd (v : ℝ) : HasDerivAt F (F v) v := by
    simpa only [F, id_eq, mul_one] using ((hasDerivAt_id v).const_add L).exp
  have hinj : InjOn F (Ioi 0) := by
    intro a _ b _ hab
    change Real.exp (L + a) = Real.exp (L + b) at hab
    exact add_left_cancel (Real.exp_injective hab)
  change (∫ t in Ioi X, g t) = _
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun v _ => (hd v).hasDerivWithinAt) hinj, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
  change 0 < v at hv
  let w : ℝ := L + v
  have hw : 0 < w := add_pos hLp hv
  have he : Real.exp w ≠ 0 := (Real.exp_pos _).ne'
  have hce : (↑(Real.exp w) : ℂ) ≠ 0 := by exact_mod_cast he
  have hker : Real.exp w * ((w + 1) / (Real.exp w ^ 2 * w ^ 2)) = logWeight w / Real.exp w := by
    unfold logWeight
    field_simp [he, hw.ne']
  change |Real.exp w| • g (Real.exp w) =
    (Complex.exp ((ρ - 1) * (L : ℂ)) / ρ) *
      ((logWeight w : ℂ) * Complex.exp (-(1 - ρ) * (v : ℂ)))
  have hcpow : (↑(Real.exp w) : ℂ) ^ ρ = Complex.exp ((w : ℂ) * ρ) := by
    rw [Complex.cpow_def_of_ne_zero hce, ← Complex.ofReal_log (Real.exp_pos w).le, Real.log_exp]
  have hcombine : (Complex.exp (w : ℂ))⁻¹ * Complex.exp ((w : ℂ) * ρ) =
      Complex.exp ((ρ - 1) * (L : ℂ)) * Complex.exp (-(1 - ρ) * (v : ℂ)) := by
    rw [← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast [w]
    ring
  rw [abs_of_pos (Real.exp_pos _), Complex.real_smul]
  simp only [g, Real.log_exp, hcpow]
  calc
    _ = Complex.ofReal (Real.exp w * ((w + 1) / (Real.exp w ^ 2 * w ^ 2))) *
        Complex.exp ((w : ℂ) * ρ) / ρ := by rw [Complex.ofReal_mul]; ring
    _ = (logWeight w : ℂ) * ((Complex.exp (w : ℂ))⁻¹ * Complex.exp ((w : ℂ) * ρ)) / ρ := by
      rw [congrArg Complex.ofReal hker, Complex.ofReal_div, Complex.ofReal_exp]
      ring
    _ = _ := by rw [hcombine]; ring

theorem norm_zeroTerm_le {X : ℝ} (hX : 1 < X) {ρ : ℂ} (hre : ρ.re < 1) :
    ‖zeroTerm X ρ‖ ≤ Real.exp ((ρ.re - 1) * Real.log X) * logWeight (Real.log X) /
      (‖ρ‖ * ‖1 - ρ‖) := by
  have hz : 0 < (1 - ρ).re := by simpa only [Complex.sub_re, Complex.one_re, sub_pos] using hre
  rw [exponential_change hX ρ, norm_mul, norm_div, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  calc
    _ ≤ (Real.exp ((ρ.re - 1) * Real.log X) / ‖ρ‖) *
        (logWeight (Real.log X) / ‖1 - ρ‖) :=
      mul_le_mul_of_nonneg_left (norm_shifted_integral_le (Real.log_pos hX) hz) (by positivity)
    _ = _ := by rw [div_mul_div_comm]

noncomputable def envelope (X : ℝ) : ℝ := logWeight (Real.log X) / Real.sqrt X

end SZL

section TailHelpers

open Filter Finset MeasureTheory Real Set Topology Asymptotics
open scoped Interval
open GoldbachMertensSum (w g)

lemma tendsto_envelope :
    Tendsto envelope atTop (𝓝 0) := by
  have h1 : Tendsto (fun b : ℝ => 1 / Real.sqrt b) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have h2 : Tendsto (fun b : ℝ => 1 / Real.log b) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have h3 : Tendsto (fun b : ℝ => 1 / (Real.log b) ^ 2) atTop (𝓝 0) := by
    have := h2.mul h2
    simp only [mul_zero] at this
    refine this.congr fun b => by ring
  have h := (h2.add h3).mul h1
  simp only [add_zero, mul_zero] at h
  refine h.congr fun b => ?_
  unfold envelope logWeight
  ring

noncomputable def primeSum (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / p

lemma rpow_lb {x₀ x q : ℝ} {a b : ℕ} (hx₀ : 0 ≤ x₀) (hx : x₀ ≤ x) (hq : 0 ≤ q)
    (hb : 0 < b) (h : q ^ b ≤ x₀ ^ a) : q ≤ x ^ ((a : ℝ) / b) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hx0 : 0 ≤ x := hx₀.trans hx
  rw [← Real.rpow_le_rpow_iff hq (Real.rpow_nonneg hx0 _) hb',
    ← Real.rpow_mul hx0, div_mul_cancel₀ _ hb'.ne', Real.rpow_natCast, Real.rpow_natCast]
  exact h.trans (pow_le_pow_left₀ hx₀ hx a)

lemma log_four_le : Real.log 4 ≤ 1.39 := by
  rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [Real.log_two_lt_d9]

lemma log_ten_bounds : (2.302585 : ℝ) ≤ Real.log 10 ∧ Real.log 10 ≤ 2.302586 := by
  have h10 : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [h10]
  constructor <;> linarith only [Real.log_two_gt_d9, Real.log_two_lt_d9,
    Real.log_five_gt_d9, Real.log_five_lt_d9]

lemma schoenfeld_psi_large (hRH : RiemannHypothesis) {t : ℝ} (ht : 30000 ≤ t) :
    |Chebyshev.psi t - t| ≤ Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi) :=
  (SchoenfeldRH.schoenfeld_large_of_RH hRH t ht).le

noncomputable def oddTail (K : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ (Finset.Icc K ⌊Real.log t / Real.log 2⌋₊).filter Odd,
    Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ)))

lemma card_Icc_odd_mul_two_le (K N : ℕ) (hK : 3 ≤ K) :
    ((Finset.Icc K N).filter Odd).card * 2 ≤ N := by
  let A := (Finset.Icc K N).filter Odd
  let B := (Finset.Icc 2 N).filter Even
  have hsubA : A ⊆ Finset.Icc 2 N := by
    intro k hk
    have h := (Finset.mem_filter.mp hk).1
    simp only [Finset.mem_Icc] at h ⊢
    omega
  have hsubB : B ⊆ Finset.Icc 2 N := Finset.filter_subset _ _
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro k hkA hkB
    exact (Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp hkA).2) (Finset.mem_filter.mp hkB).2
  have hle : A.card ≤ B.card := by
    refine Finset.card_le_card_of_injOn (fun k => k - 1) ?_ ?_
    · intro k hk
      obtain ⟨hI, hodd⟩ := Finset.mem_filter.mp hk
      obtain ⟨hkK, hkN⟩ := Finset.mem_Icc.mp hI
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
      obtain ⟨m, rfl⟩ := hodd
      exact ⟨m, by dsimp only; omega⟩
    · intro a ha b hb hab
      have ha' := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
      have hb' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
      dsimp only at hab
      omega
  have hunion : A.card + B.card ≤ (Finset.Icc 2 N).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset hsubA hsubB)
  have hcard : (Finset.Icc 2 N).card ≤ N := by
    rw [Nat.card_Icc]; omega
  dsimp only [A, B] at hle hunion
  omega

lemma psi_sub_theta_split {t : ℝ} (ht : 8 ≤ t) :
    Chebyshev.psi t - Chebyshev.theta t =
      Chebyshev.psi (Real.sqrt t) + Chebyshev.theta (t ^ (1 / 3 : ℝ)) + oddTail 5 t := by
  have ht0 : 0 < t := by linarith
  have ht2 : 2 ≤ t := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hst2 : 2 ≤ Real.sqrt t := by
    rw [Real.le_sqrt (by norm_num) ht0.le]; linarith
  have hN3 : 3 ≤ ⌊Real.log t / Real.log 2⌋₊ := by
    rw [Nat.le_floor_iff (div_nonneg (Real.log_nonneg (by linarith)) hlog2.le), le_div_iff₀ hlog2]
    have hlog := Real.log_le_log (by positivity) (show (2 : ℝ) ^ (3 : ℕ) ≤ t by linarith)
    rw [Real.log_pow] at hlog
    simpa [mul_comm] using hlog
  set N : ℕ := ⌊Real.log t / Real.log 2⌋₊
  set M : ℕ := ⌊Real.log (Real.sqrt t) / Real.log 2⌋₊
  have hM1 : 1 ≤ M := by
    rw [Nat.le_floor_iff (div_nonneg (Real.log_nonneg (by linarith)) hlog2.le), le_div_iff₀ hlog2]
    norm_num
    exact Real.log_le_log (by norm_num) hst2
  have hM_iff : ∀ m : ℕ, m ≤ M ↔ 2 * m ≤ N := by
    intro m
    have hdiv_nn : 0 ≤ Real.log t / Real.log 2 :=
      div_nonneg (Real.log_nonneg (by linarith)) hlog2.le
    have hdiv_s : Real.log (Real.sqrt t) / Real.log 2 = (Real.log t / Real.log 2) / 2 := by
      rw [Real.log_sqrt ht0.le]; ring
    rw [Nat.le_floor_iff (by rw [hdiv_s]; positivity),
      Nat.le_floor_iff hdiv_nn, hdiv_s, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    push_cast
    constructor <;> intro h <;> linarith
  have hdiff : Chebyshev.psi t - Chebyshev.theta t =
      ∑ k ∈ Finset.Icc 2 N, Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ))) := by
    rw [Chebyshev.psi_eq_theta_add_sum_theta ht2]; ring
  have hsplit_par : (∑ k ∈ Finset.Icc 2 N, Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ)))) =
      (∑ k ∈ (Finset.Icc 2 N).filter Even, Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ)))) +
        (∑ k ∈ (Finset.Icc 2 N).filter Odd, Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ)))) := by
    have hnot : (Finset.Icc 2 N).filter (fun k => ¬ Even k) = (Finset.Icc 2 N).filter Odd := by
      ext k; simp [Nat.not_even_iff_odd]
    rw [← hnot, Finset.sum_filter_add_sum_filter_not]
  have heven : (∑ k ∈ (Finset.Icc 2 N).filter Even, Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ)))) =
      Chebyshev.psi (Real.sqrt t) := by
    have hpsi_s : Chebyshev.psi (Real.sqrt t) =
        ∑ m ∈ Finset.Icc 1 M, Chebyshev.theta ((Real.sqrt t) ^ ((1 : ℝ) / (m : ℝ))) := by
      rw [Chebyshev.psi_eq_theta_add_sum_theta hst2]
      have hIcc : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      simp [M]
    rw [hpsi_s]; symm
    refine Finset.sum_bij (fun m _ => 2 * m) ?_ ?_ ?_ ?_
    · intro m hm
      obtain ⟨hm1, hmM⟩ := Finset.mem_Icc.mp hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, (hM_iff m).mp hmM⟩, even_two_mul m⟩
    · intro a _ b _ hab; omega
    · intro k hk
      obtain ⟨hkI, ⟨m, rfl⟩⟩ := Finset.mem_filter.mp hk
      obtain ⟨hk2, hkN⟩ := Finset.mem_Icc.mp hkI
      exact ⟨m, Finset.mem_Icc.mpr ⟨by omega, (hM_iff m).mpr (by omega)⟩, by omega⟩
    · intro m _
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le]
      congr 1; push_cast; ring
  have hodd : (∑ k ∈ (Finset.Icc 2 N).filter Odd, Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ)))) =
      Chebyshev.theta (t ^ (1 / 3 : ℝ)) + oddTail 5 t := by
    have hset : (Finset.Icc 2 N).filter Odd = insert 3 ((Finset.Icc 5 N).filter Odd) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
      constructor
      · rintro ⟨⟨hk2, hkN⟩, hodd_k⟩
        by_cases h3 : k = 3
        · exact Or.inl h3
        · refine Or.inr ⟨⟨?_, hkN⟩, hodd_k⟩
          by_contra hklt
          have : k = 2 ∨ k = 4 := by omega
          rcases this with rfl | rfl <;> exact absurd hodd_k (by decide)
      · rintro (rfl | ⟨⟨hk5, hkN⟩, hodd_k⟩)
        · exact ⟨⟨by omega, hN3⟩, by decide⟩
        · exact ⟨⟨by omega, hkN⟩, hodd_k⟩
    rw [hset, Finset.sum_insert (by simp)]
    unfold oddTail; simp [N]
  rw [hdiff, hsplit_par, heven, hodd]; ring

lemma oddTail_nonneg (K : ℕ) (t : ℝ) : 0 ≤ oddTail K t :=
  Finset.sum_nonneg fun _ _ => Chebyshev.theta_nonneg _

lemma oddTail_five_le {t : ℝ} (ht : 2 ≤ t) :
    oddTail 5 t ≤ t ^ (1 / 5 : ℝ) * Real.log t := by
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
  set N : ℕ := ⌊Real.log t / Real.log 2⌋₊
  have hNle : (N : ℝ) ≤ Real.log t / Real.log 2 :=
    Nat.floor_le (div_nonneg (Real.log_nonneg ht1) hlog2.le)
  have hterm : ∀ k ∈ (Finset.Icc 5 N).filter Odd,
      Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ))) ≤ Real.log 4 * t ^ (1 / 5 : ℝ) := by
    intro k hk
    have hk5r : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
    have hexp : (1 : ℝ) / (k : ℝ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hk5r
    calc Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ)))
        ≤ Real.log 4 * t ^ ((1 : ℝ) / (k : ℝ)) := Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg ht0.le _)
      _ ≤ Real.log 4 * t ^ (1 / 5 : ℝ) := by gcongr
  have hcard : (((Finset.Icc 5 N).filter Odd).card : ℝ) ≤ Real.log t / (2 * Real.log 2) := by
    have hcr : (((Finset.Icc 5 N).filter Odd).card : ℝ) * 2 ≤ (N : ℝ) := by
      exact_mod_cast card_Icc_odd_mul_two_le 5 N (by decide)
    rw [le_div_iff₀ (by positivity)]
    calc (((Finset.Icc 5 N).filter Odd).card : ℝ) * (2 * Real.log 2)
        = ((((Finset.Icc 5 N).filter Odd).card : ℝ) * 2) * Real.log 2 := by ring
      _ ≤ (N : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_right hcr hlog2.le
      _ ≤ (Real.log t / Real.log 2) * Real.log 2 := mul_le_mul_of_nonneg_right hNle hlog2.le
      _ = Real.log t := div_mul_cancel₀ _ hlog2.ne'
  unfold oddTail
  calc (∑ k ∈ (Finset.Icc 5 N).filter Odd, Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ))))
      ≤ ∑ _k ∈ (Finset.Icc 5 N).filter Odd, Real.log 4 * t ^ (1 / 5 : ℝ) := Finset.sum_le_sum hterm
    _ = (((Finset.Icc 5 N).filter Odd).card : ℝ) * (Real.log 4 * t ^ (1 / 5 : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Real.log t / (2 * Real.log 2)) * (Real.log 4 * t ^ (1 / 5 : ℝ)) := by gcongr
    _ = t ^ (1 / 5 : ℝ) * Real.log t := by rw [hlog4]; field_simp [hlog2.ne']

lemma log_lower_12 {x : ℝ} (hx : (10 : ℝ) ^ (12 : ℕ) ≤ x) : 27.6 ≤ Real.log x := by
  have hlow := Real.log_le_log (by positivity : (0 : ℝ) < 10 ^ (12 : ℕ)) hx
  rw [Real.log_pow] at hlow
  norm_num only [Nat.cast_ofNat] at hlow
  linarith only [hlow, log_ten_bounds.1]

lemma sqrt_lower_12 {x : ℝ} (hx : (10 : ℝ) ^ (12 : ℕ) ≤ x) : (1000000 : ℝ) ≤ Real.sqrt x := by
  rw [Real.le_sqrt (by norm_num) (by linarith [show (0 : ℝ) < 10 ^ (12 : ℕ) by positivity])]
  exact (by norm_num : (1000000 : ℝ) ^ 2 ≤ 10 ^ (12 : ℕ)).trans hx

lemma psi_sqrt_relative_12 (hRH : RiemannHypothesis) {t : ℝ} (ht : (10 : ℝ) ^ (12 : ℕ) ≤ t) :
    |Chebyshev.psi (Real.sqrt t) - Real.sqrt t| ≤ 0.009 * Real.sqrt t := by
  have ht0 : 0 < t := (by positivity : (0 : ℝ) < 10 ^ (12 : ℕ)).trans_le ht
  have ht1 : 1 < t := (by norm_num : (1 : ℝ) < 10 ^ (12 : ℕ)).trans_le ht
  have hL : 0 ≤ Real.log t := (Real.log_pos ht1).le
  have hAlog : Real.log ((10 : ℝ) ^ (12 : ℕ)) ≤ 27.7 := by
    rw [Real.log_pow]; norm_num only [Nat.cast_ofNat]; linarith only [log_ten_bounds.2]
  have hAexp : Real.exp ((1 / 8 : ℝ)⁻¹) ≤ (10 : ℝ) ^ (12 : ℕ) := by
    rw [← Real.le_log_iff_exp_le (by positivity), Real.log_pow]
    norm_num only [Nat.cast_ofNat]; linarith only [log_ten_bounds.1]
  have hAroot : (31 : ℝ) ≤ ((10 : ℝ) ^ (12 : ℕ)) ^ (1 / 8 : ℝ) :=
    rpow_lb (by positivity) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have hratio : Real.log t / t ^ (1 / 8 : ℝ) ≤ 27.7 / 31 := by
    calc Real.log t / t ^ (1 / 8 : ℝ)
        ≤ Real.log ((10 : ℝ) ^ (12 : ℕ)) / ((10 : ℝ) ^ (12 : ℕ)) ^ (1 / 8 : ℝ) :=
          Real.log_div_self_rpow_antitoneOn (by norm_num : (0 : ℝ) < 1 / 8)
            hAexp (hAexp.trans ht) ht
      _ ≤ 27.7 / ((10 : ℝ) ^ (12 : ℕ)) ^ (1 / 8 : ℝ) :=
          div_le_div_of_nonneg_right hAlog (by positivity)
      _ ≤ 27.7 / 31 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hAroot
  have hroot8 : 0 < t ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos ht0 _
  have hroot4 : 0 < t ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos ht0 _
  have hlog : Real.log t ≤ (27.7 / 31 : ℝ) * t ^ (1 / 8 : ℝ) := (div_le_iff₀ hroot8).mp hratio
  have hsq8 : (t ^ (1 / 8 : ℝ)) ^ (2 : ℕ) = t ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; norm_num
  have hsq4 : (t ^ (1 / 4 : ℝ)) ^ (2 : ℕ) = Real.sqrt t := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le, Real.sqrt_eq_rpow]; norm_num
  have hlogsq : (Real.log t) ^ 2 ≤ (0.8 : ℝ) * t ^ (1 / 4 : ℝ) := by
    have h := pow_le_pow_left₀ hL hlog 2
    rw [mul_pow, hsq8] at h
    nlinarith only [h, hroot4]
  have hmul := mul_le_mul_of_nonneg_left hlogsq hroot4.le
  have hss : Real.sqrt (Real.sqrt t) = t ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le]; norm_num
  have hschoenfeld := schoenfeld_psi_large hRH (t := Real.sqrt t)
    ((by norm_num : (30000 : ℝ) ≤ 1000000).trans (sqrt_lower_12 ht))
  rw [hss, Real.log_sqrt ht0.le] at hschoenfeld
  apply hschoenfeld.trans
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8 * Real.pi)]
  have hpi := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (Real.sqrt_nonneg t)
  nlinarith only [hmul, hsq4, hpi, Real.sqrt_nonneg t]

lemma prime_power_bounds_12 (hRH : RiemannHypothesis) {t : ℝ} (ht : (10 : ℝ) ^ (12 : ℕ) ≤ t) :
    0.991 * Real.sqrt t ≤ Chebyshev.psi t - Chebyshev.theta t ∧
      Chebyshev.psi t - Chebyshev.theta t ≤
        1.009 * Real.sqrt t + 1.39 * t ^ (1 / 3 : ℝ) + t ^ (1 / 5 : ℝ) * Real.log t := by
  have ht8 : 8 ≤ t := (by norm_num : (8 : ℝ) ≤ 10 ^ (12 : ℕ)).trans ht
  have ht2 : 2 ≤ t := by linarith
  have ht0 : 0 ≤ t := by linarith
  obtain ⟨hl, hu⟩ := abs_le.mp (psi_sqrt_relative_12 hRH ht)
  have hsplit := psi_sub_theta_split ht8
  have hodd := oddTail_five_le ht2
  have htheta : Chebyshev.theta (t ^ (1 / 3 : ℝ)) ≤ 1.39 * t ^ (1 / 3 : ℝ) :=
    (Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg ht0 _)).trans
      (mul_le_mul_of_nonneg_right log_four_le (Real.rpow_nonneg ht0 _))
  constructor
  · linarith only [hsplit, hl, Chebyshev.theta_nonneg (t ^ (1 / 3 : ℝ)), oddTail_nonneg 5 t]
  · linarith only [hsplit, hu, hodd, htheta]

lemma prime_power_upper_12 (hRH : RiemannHypothesis) {t : ℝ} (ht : (10 : ℝ) ^ (12 : ℕ) ≤ t) :
    Chebyshev.psi t - Chebyshev.theta t ≤ 1.031 * Real.sqrt t := by
  have ht0 : 0 < t := (by positivity : (0 : ℝ) < 10 ^ (12 : ℕ)).trans_le ht
  have hc : 0 ≤ t ^ (1 / 3 : ℝ) := Real.rpow_nonneg ht0.le _
  have ho : 0 ≤ t ^ (1 / 5 : ℝ) := Real.rpow_nonneg ht0.le _
  have hroot6 : (100 : ℝ) ≤ t ^ (1 / 6 : ℝ) :=
    rpow_lb (by positivity) ht (by norm_num) (by norm_num) (by norm_num)
  have hAexp : Real.exp ((3 / 10 : ℝ)⁻¹) ≤ (10 : ℝ) ^ (12 : ℕ) := by
    rw [← Real.le_log_iff_exp_le (by positivity), Real.log_pow]
    norm_num only [Nat.cast_ofNat]; linarith only [log_ten_bounds.1]
  have hAlog : Real.log ((10 : ℝ) ^ (12 : ℕ)) ≤ 27.7 := by
    rw [Real.log_pow]; norm_num only [Nat.cast_ofNat]; linarith only [log_ten_bounds.2]
  have hAroot : (3900 : ℝ) ≤ ((10 : ℝ) ^ (12 : ℕ)) ^ (3 / 10 : ℝ) :=
    rpow_lb (by positivity) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have hratio : Real.log t / t ^ (3 / 10 : ℝ) ≤ 27.7 / 3900 := by
    calc Real.log t / t ^ (3 / 10 : ℝ)
        ≤ Real.log ((10 : ℝ) ^ (12 : ℕ)) / ((10 : ℝ) ^ (12 : ℕ)) ^ (3 / 10 : ℝ) :=
          Real.log_div_self_rpow_antitoneOn (by norm_num : (0 : ℝ) < 3 / 10)
            hAexp (hAexp.trans ht) ht
      _ ≤ 27.7 / ((10 : ℝ) ^ (12 : ℕ)) ^ (3 / 10 : ℝ) :=
          div_le_div_of_nonneg_right hAlog (by positivity)
      _ ≤ 27.7 / 3900 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hAroot
  have hlog : Real.log t ≤ (27.7 / 3900) * t ^ (3 / 10 : ℝ) :=
    (div_le_iff₀ (Real.rpow_pos_of_pos ht0 _)).mp hratio
  have hpc : t ^ (1 / 3 : ℝ) * t ^ (1 / 6 : ℝ) = Real.sqrt t := by
    rw [← Real.rpow_add ht0, Real.sqrt_eq_rpow]; norm_num
  have hpo : t ^ (1 / 5 : ℝ) * t ^ (3 / 10 : ℝ) = Real.sqrt t := by
    rw [← Real.rpow_add ht0, Real.sqrt_eq_rpow]; norm_num
  have hcbd := mul_le_mul_of_nonneg_left hroot6 hc
  rw [hpc] at hcbd
  have hobd : t ^ (1 / 5 : ℝ) * Real.log t ≤ (27.7 / 3900) * Real.sqrt t := by
    calc t ^ (1 / 5 : ℝ) * Real.log t ≤ t ^ (1 / 5 : ℝ) * ((27.7 / 3900) * t ^ (3 / 10 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog ho
      _ = (27.7 / 3900) * (t ^ (1 / 5 : ℝ) * t ^ (3 / 10 : ℝ)) := by ring
      _ = (27.7 / 3900) * Real.sqrt t := by rw [hpo]
  have hP := (prime_power_bounds_12 hRH ht).2
  linarith only [hP, hcbd, hobd, Real.sqrt_nonneg t]

lemma g_nonneg {t : ℝ} (ht : 1 < t) : 0 ≤ g t := by
  have hl := Real.log_pos ht; unfold g; positivity

lemma integrable_mono_mul_g {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Ici 0))
    {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => f t * g t) volume a b := by
  have hGc := GoldbachMertensSum.g_continuousOn (b := b) ha
  rw [← Set.uIcc_of_le hab] at hGc
  have hmono : MonotoneOn f (Set.uIcc a b) := hf.mono (by
    rw [Set.uIcc_of_le hab]; intro t ht; exact (by linarith : (0 : ℝ) ≤ a).trans ht.1)
  exact hmono.intervalIntegrable.mul_continuousOn hGc

lemma abel_error {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    Mertens.E₂p b - Mertens.E₂p a =
      (Chebyshev.theta b - b) * w b - (Chebyshev.theta a - a) * w a +
        ∫ t in a..b, (Chebyshev.theta t - t) * g t := by
  have hθeq : GoldbachMertensSum.theta = Chebyshev.theta :=
    funext Conjectures.Goldbach.ExplicitPsiSubTheta_aux.theta_sum_eq_chebyshev
  have hdiff : (∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / p) =
      primeSum b - primeSum a := by
    unfold primeSum
    have heq : (Finset.Ioc 0 ⌊b⌋₊).filter Nat.Prime =
        (Finset.Ioc 0 ⌊a⌋₊).filter Nat.Prime ∪ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
      rw [← Finset.filter_union, Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.floor_mono hab)]
    have hd := (Finset.Ioc_disjoint_Ioc_of_le (le_refl ⌊a⌋₊)).mono
      (Finset.filter_subset Nat.Prime (Finset.Ioc 0 ⌊a⌋₊))
      (Finset.filter_subset Nat.Prime (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊))
    rw [heq, Finset.sum_union hd]; ring
  have hs := GoldbachMertensSum.abel_reciprocal_sum ha hab
  rw [hθeq, hdiff] at hs
  have hB := GoldbachMertensSmooth.baseline ha hab
  change b * w b - a * w a + (∫ t in a..b, t * g t) =
    Real.log (Real.log b) - Real.log (Real.log a) at hB
  have hθ := GoldbachMertensSum.theta_mul_g_integrable ha hab
  rw [hθeq] at hθ
  have ht := GoldbachMertensSmooth.baseline_integrable ha hab
  change IntervalIntegrable (fun t => t * g t) volume a b at ht
  have hI := intervalIntegral.integral_sub hθ ht
  change primeSum b - Real.log (Real.log b) - Mertens.M -
    (primeSum a - Real.log (Real.log a) - Mertens.M) = _
  simp only [sub_mul, hI]
  linarith only [hs, hB]

lemma tendsto_theta_boundary (hRH : RiemannHypothesis) :
    Tendsto (fun b : ℝ => (Chebyshev.theta b - b) * w b) atTop (𝓝 0) := by
  have hzero : Tendsto (fun b : ℝ => (10 : ℝ) / b ^ (1 / 4 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num))
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [eventually_ge_atTop ((10 : ℝ) ^ (8 : ℕ))] with b hb
  have hb0 : 0 < b := by linarith [show (0 : ℝ) < 10 ^ (8 : ℕ) by positivity]
  have hb1 : 1 < b := by linarith [show (1 : ℝ) < 10 ^ (8 : ℕ) by norm_num]
  have hb2 : 2 ≤ b := by linarith [show (2 : ℝ) ≤ 10 ^ (8 : ℕ) by norm_num]
  have hbLarge : (30000 : ℝ) ≤ b := (by norm_num : (30000 : ℝ) ≤ 10 ^ (8 : ℕ)).trans hb
  have hLb : 0 < Real.log b := Real.log_pos hb1
  have hLb1 : 1 ≤ Real.log b := (Real.le_log_iff_exp_le hb0).mpr
    (Real.exp_one_lt_d9.le.trans ((by norm_num : (2.7182818286 : ℝ) ≤ 10 ^ (8 : ℕ)).trans hb))
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb0
  have hsch := schoenfeld_psi_large hRH hbLarge
  have hsub := Conjectures.Goldbach.ExplicitPsiSubTheta_aux.bound hb2
  have hlog6 : Real.log b ≤ 6 * b ^ (1 / 6 : ℝ) := by
    have he := Real.add_one_le_exp (Real.log b / 6)
    rw [Real.rpow_def_of_pos hb0, mul_one_div]; linarith only [he]
  have hlog4 : Real.log b ≤ 4 * b ^ (1 / 4 : ℝ) := by
    have he := Real.add_one_le_exp (Real.log b / 4)
    rw [Real.rpow_def_of_pos hb0, mul_one_div]; linarith only [he]
  have hpp : Chebyshev.psi b - Chebyshev.theta b ≤ 14 * Real.sqrt b := by
    have h1 : Real.log 4 * Real.sqrt b ≤ 2 * Real.sqrt b :=
      mul_le_mul_of_nonneg_right (log_four_le.trans (by norm_num)) hsb.le
    have h2 : 2 * b ^ (1 / 3 : ℝ) * Real.log b ≤ 2 * b ^ (1 / 3 : ℝ) * (6 * b ^ (1 / 6 : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog6 (by positivity)
    have h3 : b ^ (1 / 3 : ℝ) * b ^ (1 / 6 : ℝ) = Real.sqrt b := by
      rw [← Real.rpow_add hb0, Real.sqrt_eq_rpow]; norm_num
    linarith only [hsub.2, h1, h2, h3]
  have hθ_abs : |Chebyshev.theta b - b| ≤
      Real.sqrt b * (Real.log b) ^ 2 / 24 + 14 * Real.sqrt b := by
    have hpi : (24 : ℝ) ≤ 8 * Real.pi := by linarith only [Real.pi_gt_three]
    have hpsi24 : |Chebyshev.psi b - b| ≤ Real.sqrt b * (Real.log b) ^ 2 / 24 :=
      hsch.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) hpi)
    rw [abs_le]
    obtain ⟨hl, hu⟩ := abs_le.mp hpsi24
    constructor <;> linarith only [hl, hu, hpp, hsub.1]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ w b by unfold w; positivity)]
  have hq : b ^ (1 / 4 : ℝ) * b ^ (1 / 4 : ℝ) = Real.sqrt b := by
    rw [← Real.rpow_add hb0, Real.sqrt_eq_rpow]; norm_num
  have h1 : (Real.sqrt b * (Real.log b) ^ 2 / 24 + 14 * Real.sqrt b) * w b ≤
      10 / b ^ (1 / 4 : ℝ) := by
    have hw_rew : (Real.sqrt b * (Real.log b) ^ 2 / 24 + 14 * Real.sqrt b) * w b =
        Real.log b / (24 * Real.sqrt b) + 14 / (Real.sqrt b * Real.log b) := by
      unfold w; field_simp [hb0.ne', hLb.ne', hsb.ne']; nlinarith only [Real.sq_sqrt hb0.le]
    rw [hw_rew]
    have ht1 : Real.log b / (24 * Real.sqrt b) ≤ 1 / b ^ (1 / 4 : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hb0 _)]
      nlinarith only [hlog4, hq, Real.rpow_pos_of_pos hb0 (1 / 4 : ℝ)]
    have hb4_le : (100 : ℝ) ≤ b ^ (1 / 4 : ℝ) :=
      rpow_lb (by positivity) hb (by norm_num) (by norm_num) (by norm_num)
    have ht2 : 14 / (Real.sqrt b * Real.log b) ≤ 9 / b ^ (1 / 4 : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hb0 _)]
      have hs1 : Real.sqrt b ≤ Real.sqrt b * Real.log b := le_mul_of_one_le_right hsb.le hLb1
      have h9 : 14 * b ^ (1 / 4 : ℝ) ≤ 9 * Real.sqrt b := by
        nlinarith only [hq, hb4_le, Real.rpow_pos_of_pos hb0 (1 / 4 : ℝ)]
      nlinarith only [h9, hs1]
    have h10 : (1 : ℝ) / b ^ (1 / 4 : ℝ) + 9 / b ^ (1 / 4 : ℝ) = 10 / b ^ (1 / 4 : ℝ) := by ring
    linarith only [ht1, ht2, h10]
  exact (mul_le_mul_of_nonneg_right hθ_abs (by unfold w; positivity)).trans h1

end TailHelpers

section MainTransfer

open Filter Finset MeasureTheory Real Set Topology Asymptotics
open scoped Interval
open GoldbachMertensSum (w g)
open Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux (K m x1 ker gker Tf ker' main_identity norm_E_le)

theorem xiForm : ∀ s : ℂ, s ≠ 0 → s ≠ 1 →
    Complex.riemannXi s = s * (s - 1) * completedRiemannZeta s / 2 :=
  fun _ hs0 hs1 => Complex.riemannXi_eq_mul_completedRiemannZeta hs0 hs1

noncomputable def zerosEquiv : {ρ : ℂ // Complex.riemannXi ρ = 0} ≃ K :=
  XiZetaOrder.zeroEquiv Complex.riemannXi xiForm SchoenfeldRH.riemannXi_zero_re_mem

noncomputable def invWeight (ρ : K) : ℝ :=
  (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ 2

theorem invWeight_eq (ρ : {ρ : ℂ // Complex.riemannXi ρ = 0}) :
    invWeight (zerosEquiv ρ) = (analyticOrderNatAt Complex.riemannXi (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ 2 := by
  have h : ((zerosEquiv ρ : K) : ℂ) = (ρ : ℂ) := rfl
  unfold invWeight
  rw [h, XiZetaOrder.order_eq Complex.riemannXi xiForm Complex.differentiable_riemannXi (ρ : ℂ)
    (SchoenfeldRH.riemannXi_zero_re_mem ρ.property)]

theorem invWeight_summable (hRH : RiemannHypothesis) : Summable invWeight := by
  apply (zerosEquiv.summable_iff (f := invWeight)).mp
  simpa only [Function.comp_def, invWeight_eq] using SchoenfeldRH.summable_zero_inv_norm_sq hRH

theorem invWeight_tsum_le (hRH : RiemannHypothesis) : (∑' ρ : K, invWeight ρ) ≤ 0.0462 := by
  rw [← zerosEquiv.tsum_eq invWeight]
  simpa only [invWeight_eq] using zeroMass_bound hRH

theorem envelope_nonneg {X : ℝ} (hX : 1 < X) : 0 ≤ envelope X := by
  have := Real.log_pos hX
  unfold envelope logWeight
  positivity

theorem zeroTerm_le (hRH : RiemannHypothesis) {X : ℝ} (hX : 1 < X) (ρ : K) :
    ‖m ρ * x1 X (ρ : ℂ)‖ ≤ envelope X * invWeight ρ := by
  have hhalf : (ρ : ℂ).re = 1 / 2 := by
    obtain ⟨s, hs⟩ := zerosEquiv.surjective ρ
    subst ρ
    exact SchoenfeldRH.riemannXi_zero_re_of_RH hRH s.property
  have hnormsq : ‖1 - (ρ : ℂ)‖ ^ 2 = ‖(ρ : ℂ)‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, hhalf]
    ring
  have hnorm : ‖1 - (ρ : ℂ)‖ = ‖(ρ : ℂ)‖ := by
    apply le_antisymm <;> apply le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0)
    · exact norm_nonneg _
    · exact hnormsq.le
    · exact norm_nonneg _
    · exact hnormsq.ge
  have hexp : Real.exp (((ρ : ℂ).re - 1) * Real.log X) = 1 / Real.sqrt X := by
    rw [hhalf, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (zero_lt_one.trans hX)]
    rw [show (1 / 2 - 1 : ℝ) * Real.log X = -(Real.log X * (1 / 2)) by ring]
    simp only [Real.exp_neg, one_div]
  have h := norm_zeroTerm_le hX (ρ := (ρ : ℂ)) (by linarith only [hhalf])
  change ‖x1 X (ρ : ℂ)‖ ≤ _ at h
  rw [hexp, hnorm, ← pow_two] at h
  rw [norm_mul, m, Complex.norm_natCast]
  calc
    _ ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
        (1 / Real.sqrt X * logWeight (Real.log X) / ‖(ρ : ℂ)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by unfold envelope invWeight; ring

noncomputable def zeroSum (X : ℝ) : ℂ := ∑' ρ : K, m ρ * x1 X (ρ : ℂ)

theorem zeroSum_summable_norm (hRH : RiemannHypothesis) {X : ℝ} (hX : 1 < X) :
    Summable fun ρ : K => ‖m ρ * x1 X (ρ : ℂ)‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (zeroTerm_le hRH hX)
    ((invWeight_summable hRH).mul_left (envelope X))

theorem zeroSum_bound (hRH : RiemannHypothesis) {X : ℝ} (hX : 1 < X) :
    ‖zeroSum X‖ ≤ 0.0462 * envelope X := by
  have hs := zeroSum_summable_norm hRH hX
  unfold zeroSum
  calc
    _ ≤ ∑' ρ : K, ‖m ρ * x1 X (ρ : ℂ)‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' ρ : K, envelope X * invWeight ρ :=
      hs.tsum_le_tsum (zeroTerm_le hRH hX) ((invWeight_summable hRH).mul_left _)
    _ = envelope X * ∑' ρ : K, invWeight ρ := tsum_mul_left
    _ ≤ _ := by
      rw [mul_comm (0.0462 : ℝ)]
      exact mul_le_mul_of_nonneg_left (invWeight_tsum_le hRH) (envelope_nonneg hX)

theorem finite_lower_bound (hRH : RiemannHypothesis) {X Y : ℝ} (hX : (90000000000 : ℝ) ≤ X) (hXY : X ≤ Y) :
    -(0.0462 * (envelope X + envelope Y) + 2 * ker X) ≤
      -(∫ t in X..Y, (Chebyshev.psi t - t) * ker t) := by
  have hX3 : 3 ≤ X := by linarith only [hX]
  have hXp : 1 < X := by linarith only [hX]
  have hYp : 1 < Y := hXp.trans_le hXY
  have hsX := (zeroSum_summable_norm hRH hXp).of_norm
  have hsY := (zeroSum_summable_norm hRH hYp).of_norm
  have hsum : (∑' ρ : K, m ρ * (x1 X (ρ : ℂ) - x1 Y (ρ : ℂ))) = zeroSum X - zeroSum Y := by
    simp_rw [mul_sub]
    exact hsX.tsum_sub hsY
  have hid := congrArg Complex.re (main_identity hX3 hXY)
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero] at hid
  rw [hsum] at hid
  have hlogpi : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith only [Real.pi_gt_three])
  have hgker : 0 ≤ gker X - gker Y := by
    unfold gker
    have hLX : 0 < Real.log X := Real.log_pos hXp
    have hLY : 0 < Real.log Y := Real.log_pos hYp
    have hLle : Real.log X ≤ Real.log Y := Real.log_le_log (by linarith) hXY
    have hmul : X * Real.log X ≤ Y * Real.log Y :=
      mul_le_mul hXY hLle hLX.le (by linarith)
    have hdiv : 1 / (Y * Real.log Y) ≤ 1 / (X * Real.log X) :=
      one_div_le_one_div_of_le (by positivity) hmul
    linarith
  have hpi_term : 0 ≤ Real.log (2 * Real.pi) * (gker X - gker Y) := mul_nonneg hlogpi hgker
  have hZre : -(‖zeroSum X - zeroSum Y‖) ≤ (zeroSum X - zeroSum Y).re :=
    (abs_le.mp (Complex.abs_re_le_norm _)).1
  have hZbd : ‖zeroSum X - zeroSum Y‖ ≤ 0.0462 * (envelope X + envelope Y) := by
    have h1 := norm_sub_le (zeroSum X) (zeroSum Y)
    have h2 := zeroSum_bound hRH hXp
    have h3 := zeroSum_bound hRH hYp
    linarith
  have hEre : -(2 * ker X) ≤ (Tf Y * (ker Y : ℂ) - Tf X * (ker X : ℂ) - ∫ t in X..Y, Tf t * (ker' t : ℂ)).re := by
    have h1 := norm_E_le hX3 hXY
    have h2 := (abs_le.mp (Complex.abs_re_le_norm
      (Tf Y * (ker Y : ℂ) - Tf X * (ker X : ℂ) - ∫ t in X..Y, Tf t * (ker' t : ℂ)))).1
    linarith
  linarith

lemma integral_sqrt_mul_g_lower {x b : ℝ} (hx : 2 ≤ x) (hxb : x ≤ b) :
    2 / (Real.sqrt x * (Real.log x + 1)) - 2 / (Real.sqrt b * (Real.log b + 1)) ≤
      ∫ t in x..b, Real.sqrt t * g t := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  let H : ℝ → ℝ := fun t => 2 * (t ^ (-1 / 2 : ℝ) / (Real.log t + 1))
  let D : ℝ → ℝ := fun t => t ^ (-3 / 2 : ℝ) * (1 / (Real.log t + 1) + 2 / (Real.log t + 1) ^ 2)
  have hderiv : ∀ t ∈ Set.uIcc x b, HasDerivAt H (-D t) t := by
    intro t ht
    rw [Set.uIcc_of_le hxb] at ht
    have ht0 : 0 < t := hx0.trans_le ht.1
    have hL : 0 < Real.log t := Real.log_pos (hx1.trans_le ht.1)
    have hL1 : 0 < Real.log t + 1 := by linarith
    have h1 : HasDerivAt (fun y : ℝ => y ^ (-1 / 2 : ℝ))
        ((-1 / 2 : ℝ) * t ^ ((-1 / 2 : ℝ) - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht0.ne')
    have h2 : HasDerivAt (fun y : ℝ => Real.log y + 1) t⁻¹ t :=
      (Real.hasDerivAt_log ht0.ne').add_const 1
    have hq := (h1.div h2 hL1.ne').const_mul (2 : ℝ)
    convert hq using 1
    dsimp only [D]
    have hexp : t ^ (-1 / 2 : ℝ) * t⁻¹ = t ^ (-3 / 2 : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht0]; norm_num
    rw [hexp]
    norm_num only [show (-1 / 2 : ℝ) - 1 = -3 / 2 by norm_num]
    field_simp [hL1.ne']; ring
  have hDcont : ContinuousOn D (Set.uIcc x b) := by
    rw [Set.uIcc_of_le hxb]
    intro t ht
    have ht0 : 0 < t := hx0.trans_le ht.1
    have hL : 0 < Real.log t := Real.log_pos (hx1.trans_le ht.1)
    have hL1 : 0 < Real.log t + 1 := by linarith
    have hl := (Real.continuousAt_log ht0.ne').add (continuousAt_const (y := (1 : ℝ)))
    have hp := Real.continuousAt_rpow_const t (-3 / 2 : ℝ) (Or.inl ht0.ne')
    dsimp only [D]
    exact (hp.mul ((continuousAt_const.div hl hL1.ne').add
      (continuousAt_const.div (hl.pow 2) (pow_ne_zero 2 hL1.ne')))).continuousWithinAt
  have hDint : IntervalIntegrable D volume x b := hDcont.intervalIntegrable
  have hftc : (∫ t in x..b, D t) = H x - H b := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hDint.neg
    rw [intervalIntegral.integral_neg] at h
    linarith only [h]
  have hIs : IntervalIntegrable (fun t => Real.sqrt t * g t) volume x b :=
    integrable_mono_mul_g (fun _ _ _ _ h => Real.sqrt_le_sqrt h) hx hxb
  have hmono : (∫ t in x..b, D t) ≤ ∫ t in x..b, Real.sqrt t * g t := by
    apply intervalIntegral.integral_mono_on hxb hDint hIs
    intro t ht
    have ht0 : 0 < t := hx0.trans_le ht.1
    have hL : 0 < Real.log t := Real.log_pos (hx1.trans_le ht.1)
    have hL1 : 0 < Real.log t + 1 := by linarith
    have hrw : Real.sqrt t * g t = t ^ (-3 / 2 : ℝ) * (1 / Real.log t + 1 / (Real.log t) ^ 2) := by
      unfold g
      have hp : Real.sqrt t / t ^ (2 : ℕ) = t ^ (-3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast t 2, ← Real.rpow_sub ht0]; norm_num
      calc Real.sqrt t * ((Real.log t + 1) / (t ^ (2 : ℕ) * Real.log t ^ (2 : ℕ)))
          = (Real.sqrt t / t ^ (2 : ℕ)) * ((Real.log t + 1) / Real.log t ^ (2 : ℕ)) := by ring
        _ = _ := by rw [hp]; congr 1; field_simp [hL.ne']
    rw [hrw]; dsimp only [D]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht0.le _)
    have hdiff : (1 / Real.log t + 1 / Real.log t ^ 2) -
        (1 / (Real.log t + 1) + 2 / (Real.log t + 1) ^ 2) =
        (3 * Real.log t + 1) / (Real.log t ^ 2 * (Real.log t + 1) ^ 2) := by
      field_simp [hL.ne', hL1.ne']; ring
    have hnn : 0 ≤ (3 * Real.log t + 1) / (Real.log t ^ 2 * (Real.log t + 1) ^ 2) := by positivity
    linarith
  have hH : ∀ t, 0 < t → H t = 2 / (Real.sqrt t * (Real.log t + 1)) := by
    intro t ht; dsimp only [H]
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
    field_simp
  have hb0 : 0 < b := hx0.trans_le hxb
  rw [hftc, hH x hx0, hH b hb0] at hmono
  exact hmono

lemma tendsto_inv_sqrt_log_add_one :
    Tendsto (fun b : ℝ => 2 / (Real.sqrt b * (Real.log b + 1))) atTop (𝓝 0) := by
  have hzero : Tendsto (fun b : ℝ => (2 : ℝ) / Real.sqrt b) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_id)
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with b hb
  have hb0 : 0 < b := by linarith
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb0
  have hL : 0 < Real.log b := Real.log_pos (by linarith)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply div_le_div_of_nonneg_left (by norm_num) hsb
  nlinarith

theorem mertens_E2p_lower_12 (hRH : RiemannHypothesis) {x : ℝ} (hx : (10 : ℝ) ^ (12 : ℕ) ≤ x) :
    (Chebyshev.psi x - x) * w x + 0.833 / (Real.sqrt x * Real.log x) ≤ Mertens.E₂p x := by
  have hx2 : 2 ≤ x := (by norm_num : (2 : ℝ) ≤ 10 ^ (12 : ℕ)).trans hx
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hL := log_lower_12 hx
  have hLp : 0 < Real.log x := by linarith
  have hs := sqrt_lower_12 hx
  have hsp : 0 < Real.sqrt x := by linarith
  have hE : Tendsto Mertens.E₂p atTop (𝓝 0) := (isLittleO_one_iff ℝ).mp Mertens.E₂p.bound'
  set K0 : ℝ := (Chebyshev.psi x - x) * w x + 0.833 / (Real.sqrt x * Real.log x) with hK0
  have htend : Tendsto (fun b : ℝ => Mertens.E₂p b - (Chebyshev.theta b - b) * w b -
      0.0462 * envelope b - 0.991 * (2 / (Real.sqrt b * (Real.log b + 1))) + K0)
      atTop (𝓝 K0) := by
    have h1 := ((hE.sub (tendsto_theta_boundary hRH)).sub
      (tendsto_envelope.const_mul (0.0462 : ℝ))).sub
      (tendsto_inv_sqrt_log_add_one.const_mul (0.991 : ℝ))
    simpa using h1.add (tendsto_const_nhds (x := K0))
  apply le_of_tendsto htend
  filter_upwards [eventually_ge_atTop x] with b hxb
  have hA := abel_error hx2 hxb
  have hIψ : IntervalIntegrable (fun t => Chebyshev.psi t * g t) volume x b :=
    integrable_mono_mul_g (fun _ _ _ _ h => Chebyshev.psi_mono h) hx2 hxb
  have hIθ : IntervalIntegrable (fun t => Chebyshev.theta t * g t) volume x b :=
    integrable_mono_mul_g (fun _ _ _ _ h => Chebyshev.theta_mono h) hx2 hxb
  have hIt : IntervalIntegrable (fun t => t * g t) volume x b :=
    integrable_mono_mul_g (fun _ _ _ _ h => h) hx2 hxb
  have hIs : IntervalIntegrable (fun t => Real.sqrt t * g t) volume x b :=
    integrable_mono_mul_g (fun _ _ _ _ h => Real.sqrt_le_sqrt h) hx2 hxb
  have hL2 : IntervalIntegrable (fun t => (Chebyshev.psi t - Chebyshev.theta t) * g t) volume x b := by
    simpa only [sub_mul] using hIψ.sub hIθ
  have hdecomp : (∫ t in x..b, (Chebyshev.theta t - t) * g t) =
      (∫ t in x..b, (Chebyshev.psi t - t) * g t) -
        (∫ t in x..b, (Chebyshev.psi t - Chebyshev.theta t) * g t) := by
    have hL1 : IntervalIntegrable (fun t => (Chebyshev.psi t - t) * g t) volume x b := by
      simpa only [sub_mul] using hIψ.sub hIt
    rw [← intervalIntegral.integral_sub hL1 hL2]
    exact intervalIntegral.integral_congr fun _ _ => by ring
  have hIbound : 0.991 * (∫ t in x..b, Real.sqrt t * g t) ≤
      ∫ t in x..b, (Chebyshev.psi t - Chebyshev.theta t) * g t := by
    have hmono := intervalIntegral.integral_mono_on hxb (hIs.const_mul (0.991 : ℝ)) hL2
      (fun t ht => by
        have h := mul_le_mul_of_nonneg_right (prime_power_bounds_12 hRH (hx.trans ht.1)).1
          (g_nonneg (hx1.trans_le ht.1))
        simpa only [mul_assoc] using h)
    simpa only [intervalIntegral.integral_const_mul] using hmono
  have hS := integral_sqrt_mul_g_lower hx2 hxb
  have hSb : 0.991 * (2 / (Real.sqrt x * (Real.log x + 1)) - 2 / (Real.sqrt b * (Real.log b + 1))) ≤
      0.991 * (∫ t in x..b, Real.sqrt t * g t) :=
    mul_le_mul_of_nonneg_left hS (by norm_num)
  have hSmain : 1.912 / (Real.sqrt x * Real.log x) ≤ 0.991 * (2 / (Real.sqrt x * (Real.log x + 1))) := by
    have hL1p : 0 < Real.log x + 1 := by linarith
    have heq : 0.991 * (2 / (Real.sqrt x * (Real.log x + 1))) =
        (1.982 * Real.log x / (Real.log x + 1)) / (Real.sqrt x * Real.log x) := by
      field_simp [hsp.ne', hLp.ne', hL1p.ne']; ring
    rw [heq]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [le_div_iff₀ hL1p]
    linarith
  have hDx := prime_power_upper_12 hRH hx
  have hDw : (Chebyshev.psi x - Chebyshev.theta x) * w x ≤ 1.031 / (Real.sqrt x * Real.log x) := by
    have h := mul_le_mul_of_nonneg_right hDx (show 0 ≤ w x by unfold w; positivity)
    have heq : (1.031 * Real.sqrt x) * w x = 1.031 / (Real.sqrt x * Real.log x) := by
      unfold w; field_simp [hx0.ne', hLp.ne', hsp.ne']; nlinarith only [Real.sq_sqrt hx0.le]
    linarith
  have hker : (∫ t in x..b, (Chebyshev.psi t - t) * Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.ker t) =
      ∫ t in x..b, (Chebyshev.psi t - t) * g t := rfl
  have hfin := finite_lower_bound hRH ((by norm_num : (90000000000 : ℝ) ≤ 10 ^ (12 : ℕ)).trans hx) hxb
  rw [hker] at hfin
  have henvx : 0.0462 * envelope x + 2 * Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.ker x ≤
      0.048 / (Real.sqrt x * Real.log x) := by
    unfold envelope logWeight Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.ker
    have e1 : 0.0462 * ((1 / Real.log x + 1 / Real.log x ^ 2) / Real.sqrt x) =
        (0.0462 * (1 + 1 / Real.log x)) / (Real.sqrt x * Real.log x) := by field_simp
    have e2 : 2 * ((Real.log x + 1) / (x ^ (2 : ℕ) * Real.log x ^ (2 : ℕ))) =
        (2 * (1 + 1 / Real.log x) / (x * Real.sqrt x)) / (Real.sqrt x * Real.log x) := by
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
      field_simp [hx0.ne', hLp.ne', hsp.ne']
      nlinarith [hsq]
    rw [e1, e2, ← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h1 : 1 / Real.log x ≤ 1 / 27.6 := one_div_le_one_div_of_le (by norm_num) hL
    have h2 : 2 * (1 + 1 / Real.log x) / (x * Real.sqrt x) ≤ 0.0001 := by
      rw [div_le_iff₀ (by positivity)]
      have hxs : (10 : ℝ) ^ (12 : ℕ) * 1000000 ≤ x * Real.sqrt x :=
        mul_le_mul hx hs (by norm_num) (by positivity)
      nlinarith
    linarith
  have hEndpoint : (Chebyshev.theta x - x) * w x =
      (Chebyshev.psi x - x) * w x - (Chebyshev.psi x - Chebyshev.theta x) * w x := by ring
  have hfinal : 0.833 / (Real.sqrt x * Real.log x) =
      1.912 / (Real.sqrt x * Real.log x) - 1.031 / (Real.sqrt x * Real.log x) -
        0.048 / (Real.sqrt x * Real.log x) := by ring
  rw [hK0]
  linarith only [hA, hdecomp, hIbound, hSb, hSmain, hDw, hfin, henvx, hEndpoint, hfinal]

theorem lower_1e12_1e13_of_psi
    (hpsi : ∀ n : ℕ, 10 ^ 12 ≤ n → n ≤ 10 ^ 13 →
      (1 - 2964e-9 : ℝ) * (n : ℝ) - 0.83 * Real.sqrt (n : ℝ) ≤ Chebyshev.psi (n : ℝ)) :
    have x1 : ℝ := Real.eulerMascheroniConstant +
      ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1);
    ∀ (x2 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (13 : ℕ) →
      Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤
        ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / ↑x5 := by
  dsimp only
  intro x hlo hhi
  have hx0 : 0 < x := lt_trans (by positivity) hlo
  have hceil_gt : 10 ^ 12 < ⌈x⌉₊ := Nat.lt_ceil.mpr (by norm_num at hlo ⊢; exact hlo)
  have hceil_le : ⌈x⌉₊ ≤ 10 ^ 13 := Nat.ceil_le.mpr (by norm_num at hhi ⊢; exact hhi)
  set n : ℕ := ⌈x⌉₊ - 1 with hn_def
  have hn_succ : n + 1 = ⌈x⌉₊ := by omega
  have hn1_nat : 10 ^ 12 ≤ n := by omega
  have hn2_nat : n ≤ 10 ^ 13 := by omega
  have hn1 : (10 : ℝ) ^ (12 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn1_nat
  have hn0 : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn1
  have hnx : (n : ℝ) < x := by
    have h1 := Nat.ceil_lt_add_one hx0.le
    have hcast : ((⌈x⌉₊ : ℕ) : ℝ) = (n : ℝ) + 1 := by rw [← hn_succ]; push_cast; rfl
    linarith
  have hxn1 : x ≤ (n : ℝ) + 1 := by
    have h1 := Nat.le_ceil x
    have hcast : ((⌈x⌉₊ : ℕ) : ℝ) = (n : ℝ) + 1 := by rw [← hn_succ]; push_cast; rfl
    linarith
  have hLn : 27.6 ≤ Real.log (n : ℝ) := log_lower_12 hn1
  have hLn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hLx_ge : Real.log (n : ℝ) ≤ Real.log x := Real.log_le_log hn0 hnx.le
  have hLx_pos : 0 < Real.log x := lt_of_lt_of_le hLn_pos hLx_ge
  have hsn : (1000000 : ℝ) ≤ Real.sqrt (n : ℝ) := sqrt_lower_12 hn1
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := by linarith
  have hE := mertens_E2p_lower_12 riemannHypothesis hn1
  have hpsi_n := hpsi n hn1_nat hn2_nat
  have hw_nn : 0 ≤ w (n : ℝ) := by unfold w; positivity
  have hpsi_w : (-2964e-9 * (n : ℝ) - 0.83 * Real.sqrt (n : ℝ)) * w (n : ℝ) ≤
      (Chebyshev.psi (n : ℝ) - (n : ℝ)) * w (n : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) hw_nn
  have hw_eq : (-2964e-9 * (n : ℝ) - 0.83 * Real.sqrt (n : ℝ)) * w (n : ℝ) =
      -2964e-9 / Real.log (n : ℝ) - 0.83 / (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) := by
    unfold w
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn0.le
    field_simp [hn0.ne', hLn_pos.ne', hsn_pos.ne']
    nlinarith [hsq]
  have hEn : -2964e-9 / Real.log (n : ℝ) + 0.003 / (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) ≤
      Mertens.E₂p (n : ℝ) := by
    have hdiff : 0.833 / (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) -
        0.83 / (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) =
        0.003 / (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) := by ring
    linarith
  have hlog_step : Real.log x - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
    have hdiv : x / (n : ℝ) ≤ 1 + 1 / (n : ℝ) := by
      rw [div_le_iff₀ hn0]; field_simp [hn0.ne']; linarith
    have h1 := Real.log_le_sub_one_of_pos (show 0 < x / (n : ℝ) by positivity)
    rw [Real.log_div hx0.ne' hn0.ne'] at h1
    linarith
  have hloglog_step : Real.log (Real.log x) - Real.log (Real.log (n : ℝ)) ≤ 1 / ((n : ℝ) * Real.log (n : ℝ)) := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < Real.log x / Real.log (n : ℝ) by positivity)
    rw [Real.log_div hLx_pos.ne' hLn_pos.ne'] at h1
    have h2 : Real.log x / Real.log (n : ℝ) - 1 = (Real.log x - Real.log (n : ℝ)) / Real.log (n : ℝ) := by
      field_simp [hLn_pos.ne']
    have h3 : (Real.log x - Real.log (n : ℝ)) / Real.log (n : ℝ) ≤ (1 / (n : ℝ)) / Real.log (n : ℝ) :=
      div_le_div_of_nonneg_right hlog_step hLn_pos.le
    have h4 : (1 / (n : ℝ)) / Real.log (n : ℝ) = 1 / ((n : ℝ) * Real.log (n : ℝ)) := by ring
    linarith
  have hinvlog_step : 2964e-9 / Real.log (n : ℝ) - 2964e-9 / Real.log x ≤ 1 / ((n : ℝ) * Real.log (n : ℝ)) := by
    have h1 : 2964e-9 / Real.log (n : ℝ) - 2964e-9 / Real.log x =
        2964e-9 * (Real.log x - Real.log (n : ℝ)) / (Real.log (n : ℝ) * Real.log x) := by
      field_simp [hLn_pos.ne', hLx_pos.ne']
    rw [h1]
    have hnum : 2964e-9 * (Real.log x - Real.log (n : ℝ)) ≤ 1 * (1 / (n : ℝ)) := by
      have hnn : 0 ≤ Real.log x - Real.log (n : ℝ) := by linarith
      nlinarith
    have hden : Real.log (n : ℝ) ≤ Real.log (n : ℝ) * Real.log x := by nlinarith
    calc 2964e-9 * (Real.log x - Real.log (n : ℝ)) / (Real.log (n : ℝ) * Real.log x)
        ≤ (1 * (1 / (n : ℝ))) / (Real.log (n : ℝ) * Real.log x) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (1 * (1 / (n : ℝ))) / Real.log (n : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hLn_pos hden
      _ = 1 / ((n : ℝ) * Real.log (n : ℝ)) := by ring
  have htwo_le : 2 / ((n : ℝ) * Real.log (n : ℝ)) ≤ 0.003 / (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) := by
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn0.le
    have hmul : (1000000 : ℝ) * (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * Real.log (n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hsn (mul_nonneg hsn_pos.le hLn_pos.le)
      calc (1000000 : ℝ) * (Real.sqrt (n : ℝ) * Real.log (n : ℝ))
          ≤ Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) := h1
        _ = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * Real.log (n : ℝ) := by ring
        _ = (n : ℝ) * Real.log (n : ℝ) := by rw [hsq]
    have hnn : 0 ≤ Real.sqrt (n : ℝ) * Real.log (n : ℝ) := mul_nonneg hsn_pos.le hLn_pos.le
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hmul, hnn]
  have hsum_eq : (∑ p ∈ (Finset.range ⌈x⌉₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
      Mertens.E₂p (n : ℝ) + Real.log (Real.log (n : ℝ)) + Mertens.M := by
    have hset : (Finset.range ⌈x⌉₊).filter Nat.Prime = (Finset.Ioc 0 n).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
      constructor
      · rintro ⟨hp1, hp2⟩; exact ⟨⟨hp2.pos, by omega⟩, hp2⟩
      · rintro ⟨⟨_, hp1⟩, hp2⟩; exact ⟨by omega, hp2⟩
    rw [hset]
    unfold Mertens.E₂p
    rw [Nat.floor_natCast]
    ring
  have hM := MertensLowerTransfer.constant_eq
  have hadd : 1 / ((n : ℝ) * Real.log (n : ℝ)) + 1 / ((n : ℝ) * Real.log (n : ℝ)) =
      2 / ((n : ℝ) * Real.log (n : ℝ)) := by ring
  rw [neg_div] at hEn
  change Real.log (Real.log x) + MertensLowerTransfer.mertensConstant - 2964e-9 / Real.log x ≤
    ∑ p ∈ (Finset.range ⌈x⌉₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
  rw [hM, hsum_eq]
  linarith only [hEn, hloglog_step, hinvlog_step, htwo_le, hadd]

end MainTransfer

end T784.TailTransfer

end
