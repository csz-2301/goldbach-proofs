import Mathlib
import Conjectures.Goldbach.BlueLinnikShortLargeValueEnergy
import Conjectures.Goldbach.BlueLinnikFiveShiftSecondMoment

/-
The region, entropy and Chernoff-product lemmas below are adapted from the five-power proof
in Conjectures.Cuts.Taskd7633dd858178f9bdbc49612 (namespaces Goldbach.Linnik.RegionA and
Goldbach.Linnik.Deviation).
Five-power theorem and proof due to Andrew D. Droll and contributors. Copyright 2026 the authors of goldbach-frontier.
Source https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/tree/c4d6a49c122f7540282d9234887f505c7c3e7476
Apache License, Version 2.0. See https://www.apache.org/licenses/LICENSE-2.0
The cell assembly is adapted from Conjectures.Goldbach.BlueLinnikShortLargeValueEnergy.
-/

section
open Finset MeasureTheory
namespace LinnikShaped
noncomputable section

/-! ## Definitions -/

def projection (w z : ℂ) : ℝ := w.re*z.re + w.im*z.im
def moment (w z : ℂ) : ℝ :=
  ((1+z.re)*w.re^2 + 2*z.im*w.re*w.im + (1-z.re)*w.im^2)/2
def lin2 (w z : ℂ) : ℝ := z.re * (w.re ^ 2 - w.im ^ 2) + z.im * (2 * w.re * w.im)
def region (γ : ℝ) : Set ℂ :=
  {z | ‖z‖ ≤ 1 ∧ ∀ w : ℂ, ‖w‖ = 1 → projection w z ^ 2 ≤ γ^2 * moment w z}
def entropy (γ : ℝ) : ℝ :=
  ((1+γ)*Real.log (1+γ) + (1-γ)*Real.log (1-γ))/2

structure Param where
  w : ℂ
  t : ℝ
  A : ℝ
  B : ℝ

def Param.valid (p : Param) : Prop :=
  ‖p.w‖ = 1 ∧ 0 ≤ p.B ∧ ∀ u : ℝ, Real.log (Real.cosh (p.t * u)) ≤ p.A + p.B * u ^ 2

def Param.expo (p : Param) (z : ℂ) : ℝ :=
  p.t * projection p.w z - p.A - p.B * moment p.w z

def block (m : ℕ) (y : ℝ) : ℂ := ∑ k ∈ range m, ShortLinnikCells.e ((2 : ℝ)^k * y)

def fac (w : ℂ) (t : ℝ) (v : ℂ) : ℝ :=
  Real.exp (t * projection w v) / Real.cosh (t * projection w v)

def dprod (w : ℂ) (t : ℝ) (m : ℕ) (y : ℝ) : ℝ :=
  ∏ k ∈ range m, fac w t (ShortLinnikCells.e ((2 : ℝ) ^ k * y))

/-- The exponential rate needed by the cell count: ln 2 / 2 plus the margin 1/2000. -/
def rate : ℝ := Real.log 2 / 2 + 1/2000
/-- Level of Li-Liu region used in the large deviation bound (0.7808 < 25/32). -/
def γ₁ : ℝ := 488/625
/-- Inner shaped level: (488/625)^2/2 < rin < (25/32)^2/2. -/
def rin : ℝ := 3049/10000
/-- Compact set containing every point within 1/100000 of the shaped set. -/
def Kset : Set ℂ := {z | ‖z‖ ≤ 1 ∧ rin ≤ (1 + rin - z.re) * ‖z‖^2}

def zL (L : ℕ) (t : ℝ) : ℂ := ShortLinnikCells.G L t / (L:ℂ)

def shaped (L : ℕ) (t : ℝ) : Prop :=
  ‖zL L t‖ < 25/32 ∧ (25/32:ℝ)^2/2 < (1 + (25/32:ℝ)^2/2 - (zL L t).re) * ‖zL L t‖^2

def markedS (M L : ℕ) : Finset ℕ := by
  classical
  exact (range M).filter (fun a => ∃ t ∈ ShortLinnikGrid.cell M a, shaped L t)

def exceptionalS (P R : ℝ) (L : ℕ) : Set ℝ :=
  {t : ℝ | t ∉ ShortLinnikGrid.major P R ∧ shaped L t}

/-! ## Group 1: elementary facts, the region curve and the finite parameter cover -/

theorem norm_sq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

theorem moment_eq (w z : ℂ) : moment w z = ((w.re ^ 2 + w.im ^ 2) + lin2 w z) / 2 := by
  unfold moment lin2
  ring

theorem abs_lin2_le {w : ℂ} (hw : ‖w‖ = 1) (z : ℂ) : |lin2 w z| ≤ ‖z‖ := by
  have hw2 : w.re ^ 2 + w.im ^ 2 = 1 := by rw [← norm_sq_re_im, hw]; norm_num
  have hz2 := norm_sq_re_im z
  have hsq : lin2 w z ^ 2 ≤ ‖z‖ ^ 2 := by
    unfold lin2
    have key : (z.re ^ 2 + z.im ^ 2) * ((w.re ^ 2 - w.im ^ 2) ^ 2 + (2 * w.re * w.im) ^ 2) -
        (z.re * (w.re ^ 2 - w.im ^ 2) + z.im * (2 * w.re * w.im)) ^ 2 =
        (z.re * (2 * w.re * w.im) - z.im * (w.re ^ 2 - w.im ^ 2)) ^ 2 := by ring
    have hP : (w.re ^ 2 - w.im ^ 2) ^ 2 + (2 * w.re * w.im) ^ 2 = 1 := by
      have : (w.re ^ 2 - w.im ^ 2) ^ 2 + (2 * w.re * w.im) ^ 2 = (w.re ^ 2 + w.im ^ 2) ^ 2 := by
        ring
      rw [this, hw2]
      norm_num
    rw [hP, mul_one] at key
    rw [hz2]
    nlinarith [sq_nonneg (z.re * (2 * w.re * w.im) - z.im * (w.re ^ 2 - w.im ^ 2))]
  exact abs_le_of_sq_le_sq' hsq (norm_nonneg z) |>.elim (fun h1 h2 => abs_le.mpr ⟨h1, h2⟩)

theorem moment_nonneg {w z : ℂ} (hw : ‖w‖ = 1) (hz : ‖z‖ ≤ 1) : 0 ≤ moment w z := by
  have hw2 : w.re ^ 2 + w.im ^ 2 = 1 := by rw [← norm_sq_re_im, hw]; norm_num
  rw [moment_eq, hw2]
  have := abs_lin2_le hw z
  have := neg_abs_le (lin2 w z)
  linarith

theorem continuous_expo (p : Param) : Continuous p.expo := by
  unfold Param.expo projection moment
  fun_prop

theorem g1_projection_ofReal_mul (c : ℝ) (w z : ℂ) :
    projection ((c : ℂ) * w) z = c * projection w z := by
  unfold projection
  rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]; ring

theorem g1_moment_ofReal_mul (c : ℝ) (w z : ℂ) :
    moment ((c : ℂ) * w) z = c ^ 2 * moment w z := by
  unfold moment
  rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]; ring

theorem g1_region_forall {γ : ℝ} {z : ℂ} (hz : z ∈ region γ) (w : ℂ) :
    projection w z ^ 2 ≤ γ ^ 2 * moment w z := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [projection, moment]
  · have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
    have hc : 0 < ‖w‖⁻¹ := inv_pos.2 hn
    have hu : ‖((‖w‖⁻¹ : ℝ) : ℂ) * w‖ = 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
      exact inv_mul_cancel₀ hn.ne'
    have h := hz.2 _ hu
    rw [g1_projection_ofReal_mul, g1_moment_ofReal_mul] at h
    have hc2 : 0 < (‖w‖⁻¹) ^ 2 := by positivity
    have h' : (‖w‖⁻¹) ^ 2 * projection w z ^ 2 ≤ (‖w‖⁻¹) ^ 2 * (γ ^ 2 * moment w z) := by
      calc (‖w‖⁻¹) ^ 2 * projection w z ^ 2 = (‖w‖⁻¹ * projection w z) ^ 2 := by ring
        _ ≤ γ ^ 2 * ((‖w‖⁻¹) ^ 2 * moment w z) := h
        _ = (‖w‖⁻¹) ^ 2 * (γ ^ 2 * moment w z) := by ring
    exact le_of_mul_le_mul_left h' hc2

theorem g1_region_norm_le {γ : ℝ} (hγ : 0 ≤ γ) {z : ℂ} (hz : z ∈ region γ) : ‖z‖ ≤ γ := by
  have h := g1_region_forall hz z
  have hp : projection z z = ‖z‖ ^ 2 := by rw [norm_sq_re_im]; unfold projection; ring
  have hm : moment z z = ‖z‖ ^ 2 * ((1 + z.re) / 2) := by
    rw [norm_sq_re_im]; unfold moment; ring
  rw [hp, hm] at h
  have hx : z.re ≤ ‖z‖ := Complex.re_le_norm z
  have h1 : ‖z‖ ≤ 1 := hz.1
  have hs : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
  have hhalf : (1 + z.re) / 2 ≤ 1 := by linarith
  have h2 : ‖z‖ ^ 2 * ‖z‖ ^ 2 ≤ ‖z‖ ^ 2 * γ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hhalf (mul_nonneg (sq_nonneg γ) hs)
    nlinarith
  have key : ‖z‖ ^ 2 ≤ γ ^ 2 := by
    rcases eq_or_lt_of_le hs with h0 | hpos
    · rw [← h0]; positivity
    · exact le_of_mul_le_mul_left h2 hpos
  exact (sq_le_sq₀ (norm_nonneg z) hγ).1 key

theorem curve_general {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) {z : ℂ} (hz : z ∈ region γ) :
    ‖z‖ ^ 2 * (1 + γ ^ 2 / 2 - z.re) ≤ γ ^ 2 / 2 := by
  have hnorm : ‖z‖ ≤ γ := g1_region_norm_le h0.le hz
  have hx1 : z.re < 1 := lt_of_le_of_lt ((Complex.re_le_norm z).trans hnorm) h1
  rw [norm_sq_re_im]
  have h := g1_region_forall hz ⟨z.re - (z.re ^ 2 + z.im ^ 2), z.im⟩
  have hp : projection ⟨z.re - (z.re ^ 2 + z.im ^ 2), z.im⟩ z =
      (z.re ^ 2 + z.im ^ 2) * (1 - z.re) := by
    simp only [projection]; ring
  have hm : moment ⟨z.re - (z.re ^ 2 + z.im ^ 2), z.im⟩ z =
      (z.re ^ 2 + z.im ^ 2) * (1 - z.re) * (1 - (z.re ^ 2 + z.im ^ 2)) / 2 := by
    simp only [moment]; ring
  rw [hp, hm] at h
  have hv0 : 0 ≤ z.re ^ 2 + z.im ^ 2 := by positivity
  have hg : 0 < γ ^ 2 / 2 := by positivity
  rcases eq_or_lt_of_le hv0 with h00 | hpos
  · rw [← h00]; linarith
  · have hq : 0 < (z.re ^ 2 + z.im ^ 2) * (1 - z.re) := mul_pos hpos (by linarith)
    have h' : ((z.re ^ 2 + z.im ^ 2) * (1 - z.re)) * ((z.re ^ 2 + z.im ^ 2) * (1 - z.re)) ≤
        ((z.re ^ 2 + z.im ^ 2) * (1 - z.re)) * (γ ^ 2 / 2 * (1 - (z.re ^ 2 + z.im ^ 2))) := by
      nlinarith
    have := le_of_mul_le_mul_left h' hq
    nlinarith

theorem Kset_disjoint {z : ℂ} (hz : z ∈ Kset) : z ∉ region γ₁ := by
  intro hr
  have hc := curve_general (by norm_num [γ₁]) (by norm_num [γ₁]) hr
  have hn := g1_region_norm_le (by norm_num [γ₁]) hr
  obtain ⟨_, hk⟩ := hz
  unfold rin at hk
  unfold γ₁ at hc hn
  have h0 := norm_nonneg z
  nlinarith [mul_le_mul hn hn h0 (by norm_num)]

theorem isCompact_Kset : IsCompact Kset := by
  have hc : IsClosed Kset := by
    change IsClosed ({z : ℂ | ‖z‖ ≤ 1} ∩ {z : ℂ | rin ≤ (1 + rin - z.re) * ‖z‖^2})
    exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const (by fun_prop))
  exact (isCompact_closedBall (0:ℂ) 1).of_isClosed_subset hc (fun z hz => by simpa using hz.1)

/-! ## Group 2: entropy certificate and the Chernoff witness -/

set_option maxHeartbeats 4000000 in
theorem entropy_hasSum {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1) :
    HasSum (fun k : ℕ => g ^ (2 * k + 2) / ((2 * (k : ℝ) + 1) * ((k : ℝ) + 1)))
      (2 * entropy g) := by
  have hsq : |g ^ 2| < 1 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  have habs : |g| < 1 := by rw [abs_of_nonneg hg0]; exact hg1
  have h1 := Real.hasSum_pow_div_log_of_abs_lt_one hsq
  have h2 := (Real.hasSum_log_sub_log_of_abs_lt_one habs).mul_left g
  have h3 := h2.sub h1
  have hlog : Real.log (1 - g ^ 2) = Real.log (1 + g) + Real.log (1 - g) := by
    rw [← Real.log_mul (by linarith) (by linarith)]
    congr 1
    ring
  have heq : (fun k : ℕ => g ^ (2 * k + 2) / ((2 * (k : ℝ) + 1) * ((k : ℝ) + 1))) =
      (fun b : ℕ => g * (2 * (1 / (2 * (b : ℝ) + 1)) * g ^ (2 * b + 1)) -
        (g ^ 2) ^ (b + 1) / ((b : ℝ) + 1)) := by
    funext k
    have hk1 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    field_simp
    ring
  have hval : 2 * entropy g =
      g * (Real.log (1 + g) - Real.log (1 - g)) - -Real.log (1 - g ^ 2) := by
    unfold entropy
    rw [hlog]
    ring
  rw [heq, hval]
  exact h3

set_option maxHeartbeats 4000000 in
theorem entropy_cert : rate < entropy γ₁ := by
  have hg0 : (0 : ℝ) ≤ γ₁ := by norm_num [γ₁]
  have hg1 : γ₁ < 1 := by norm_num [γ₁]
  have hS := sum_le_hasSum (range 8)
    (fun k _ => div_nonneg (pow_nonneg hg0 _) (by positivity)) (entropy_hasSum hg0 hg1)
  have hl := Real.log_two_lt_d9
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hS
  norm_num [γ₁] at hS
  have hE : entropy γ₁ = entropy (488 / 625) := rfl
  unfold rate
  linarith

set_option maxHeartbeats 4000000 in
theorem g2_sinh_ratio {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    v * Real.sinh u ≤ u * Real.sinh v := by
  have hv : 0 ≤ v := hu.trans huv
  have h1 := (Real.hasSum_sinh u).mul_left v
  have h2 := (Real.hasSum_sinh v).mul_left u
  refine hasSum_le (fun n => ?_) h1 h2
  have hp : u ^ (2 * n) ≤ v ^ (2 * n) := pow_le_pow_left₀ hu huv _
  have key : v * u ^ (2 * n + 1) ≤ u * v ^ (2 * n + 1) := by
    rw [pow_succ, pow_succ]
    have := mul_le_mul_of_nonneg_left hp (mul_nonneg hu hv)
    nlinarith
  have hf : (0 : ℝ) < ((2 * n + 1).factorial : ℝ) := by positivity
  rw [mul_div_assoc', mul_div_assoc']
  exact div_le_div_of_nonneg_right key hf.le

set_option maxHeartbeats 4000000 in
theorem g2_tanh_star {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a * Real.tanh b ≤ b * Real.tanh a := by
  have hca := Real.cosh_pos a
  have hcb := Real.cosh_pos b
  have key := g2_sinh_ratio (u := b - a) (v := a + b) (by linarith) (by linarith)
  have e1 : Real.sinh (a + b) = Real.sinh b * Real.cosh a + Real.cosh b * Real.sinh a := by
    rw [add_comm, Real.sinh_add]
  have e2 : Real.sinh (b - a) = Real.sinh b * Real.cosh a - Real.cosh b * Real.sinh a :=
    Real.sinh_sub b a
  rw [e1, e2] at key
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, mul_div_assoc', mul_div_assoc',
    div_le_div_iff₀ hcb hca]
  nlinarith

set_option maxHeartbeats 4000000 in
theorem g2_tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

set_option maxHeartbeats 4000000 in
theorem logcosh_tangent {x₀ : ℝ} (hx₀ : 0 < x₀) (x : ℝ) :
    Real.log (Real.cosh x) ≤
      Real.log (Real.cosh x₀) + Real.tanh x₀ / (2 * x₀) * (x ^ 2 - x₀ ^ 2) := by
  wlog hx : 0 ≤ x generalizing x
  · have := this (-x) (by linarith)
    simpa [Real.cosh_neg, neg_sq] using this
  set κ := Real.tanh x₀ / (2 * x₀) with hκ
  let D : ℝ → ℝ := fun x =>
    Real.log (Real.cosh x₀) + κ * (x ^ 2 - x₀ ^ 2) - Real.log (Real.cosh x)
  have hD : ∀ y, HasDerivAt D (κ * (2 * y) - Real.tanh y) y := by
    intro y
    have h1 : HasDerivAt (fun x => Real.log (Real.cosh x)) (Real.sinh y / Real.cosh y) y :=
      (Real.hasDerivAt_cosh y).log (Real.cosh_pos y).ne'
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2 - x₀ ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).sub_const (x₀ ^ 2)
    have := ((h2.const_mul κ).const_add (Real.log (Real.cosh x₀))).sub h1
    rw [Real.tanh_eq_sinh_div_cosh]
    exact this
  have hDc : Continuous D := by
    have : Continuous fun x => Real.log (Real.cosh x) :=
      Real.continuous_cosh.log (fun y => (Real.cosh_pos y).ne')
    exact (continuous_const.add (continuous_const.mul
      ((continuous_pow 2).sub continuous_const))).sub this
  have hD0 : D x₀ = 0 := by simp [D]
  have hκ2 : ∀ y, κ * (2 * y) = y * Real.tanh x₀ / x₀ := by
    intro y
    rw [hκ]
    field_simp
  suffices h : 0 ≤ D x by
    simp only [D] at h
    linarith
  rcases le_total x x₀ with h | h
  · have hanti : AntitoneOn D (Set.Icc 0 x₀) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 x₀) hDc.continuousOn
      · intro y _
        exact (hD y).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        rw [(hD y).deriv, hκ2, sub_nonpos, div_le_iff₀ hx₀]
        have := g2_tanh_star hy.1.le hy.2.le
        linarith
    have := hanti ⟨hx, h⟩ ⟨hx₀.le, le_refl _⟩ h
    linarith
  · have hmono : MonotoneOn D (Set.Ici x₀) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici x₀) hDc.continuousOn
      · intro y _
        exact (hD y).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [interior_Ici] at hy
        rw [(hD y).deriv, hκ2, sub_nonneg, le_div_iff₀ hx₀]
        have := g2_tanh_star hx₀.le (le_of_lt hy)
        linarith
    have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h) h
    linarith

set_option maxHeartbeats 4000000 in
theorem entropy_eq_value {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) :
    0 < (Real.log (1 + γ) - Real.log (1 - γ)) / 2 ∧
      γ * ((Real.log (1 + γ) - Real.log (1 - γ)) / 2) -
        Real.log (Real.cosh ((Real.log (1 + γ) - Real.log (1 - γ)) / 2)) = entropy γ := by
  set x₀ := (Real.log (1 + γ) - Real.log (1 - γ)) / 2 with hx₀
  have hp : 0 < 1 + γ := by linarith
  have hm : 0 < 1 - γ := by linarith
  constructor
  · have : Real.log (1 - γ) < Real.log (1 + γ) := Real.log_lt_log hm (by linarith)
    rw [hx₀]
    linarith
  · set a := Real.exp x₀ with ha
    have ha0 : 0 < a := Real.exp_pos _
    have ha2 : a * a = (1 + γ) / (1 - γ) := by
      rw [ha, ← Real.exp_add]
      have : x₀ + x₀ = Real.log (1 + γ) - Real.log (1 - γ) := by rw [hx₀]; ring
      rw [this, Real.exp_sub, Real.exp_log hp, Real.exp_log hm]
    have hcosh : Real.cosh x₀ = 1 / ((1 - γ) * a) := by
      rw [Real.cosh_eq, Real.exp_neg, ← ha]
      field_simp
      field_simp at ha2
      nlinarith
    have hlog : Real.log (Real.cosh x₀) = -(Real.log (1 - γ) + x₀) := by
      rw [hcosh, one_div, Real.log_inv, Real.log_mul hm.ne' ha0.ne', ha, Real.log_exp]
    rw [hlog]
    unfold entropy
    rw [hx₀]
    ring

set_option maxHeartbeats 4000000 in
theorem valid_of_tangent {w : ℂ} (hw : ‖w‖ = 1) {x₀ : ℝ} (hx₀ : 0 < x₀) (t : ℝ) :
    (Param.mk w t (Real.log (Real.cosh x₀) - Real.tanh x₀ / (2 * x₀) * x₀ ^ 2)
      (Real.tanh x₀ / (2 * x₀) * t ^ 2)).valid := by
  refine ⟨hw, ?_, ?_⟩
  · have := g2_tanh_pos_of_pos hx₀
    positivity
  · intro u
    have := logcosh_tangent hx₀ (t * u)
    simp only
    nlinarith

set_option maxHeartbeats 4000000 in
theorem witness_aux {γ c : ℝ} (h0 : 0 < γ) (h1 : γ < 1) (hc : c < entropy γ)
    {w z : ℂ} (hw : ‖w‖ = 1) (hz : ‖z‖ ≤ 1) (hP : 0 ≤ projection w z)
    (hlt : γ ^ 2 * moment w z < projection w z ^ 2) :
    ∃ p : Param, p.valid ∧ c < p.expo z := by
  set P := projection w z with hPdef
  set V := moment w z with hVdef
  have hV : 0 ≤ V := moment_nonneg hw hz
  rcases hV.lt_or_eq with hV | hV
  · obtain ⟨hx₀, hent⟩ := entropy_eq_value h0 h1
    set x₀ := (Real.log (1 + γ) - Real.log (1 - γ)) / 2
    set κ := Real.tanh x₀ / (2 * x₀)
    have hsV : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV
    set t := x₀ / Real.sqrt V with ht
    refine ⟨_, valid_of_tangent hw hx₀ t, ?_⟩
    unfold Param.expo
    simp only
    have htV : t ^ 2 * V = x₀ ^ 2 := by
      rw [ht, div_pow, Real.sq_sqrt hV.le]
      field_simp
    have hPgt : γ * Real.sqrt V < P := by
      have hsq : (γ * Real.sqrt V) ^ 2 < P ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hV.le]
        exact hlt
      exact lt_of_pow_lt_pow_left₀ 2 hP hsq
    have htP : x₀ * γ < t * P := by
      have ht0 : 0 < t := div_pos hx₀ hsV
      have := mul_lt_mul_of_pos_left hPgt ht0
      have e1 : t * (γ * Real.sqrt V) = x₀ * γ := by
        rw [ht]
        field_simp
      linarith
    have hexp : t * P - (Real.log (Real.cosh x₀) - κ * x₀ ^ 2) - κ * t ^ 2 * V =
        t * P - Real.log (Real.cosh x₀) := by
      have : κ * t ^ 2 * V = κ * x₀ ^ 2 := by rw [mul_assoc, htV]
      linarith
    rw [hexp]
    linarith
  · have hP0 : 0 < P := by
      rw [← hV] at hlt
      have : 0 < P ^ 2 := by simpa using hlt
      exact lt_of_le_of_ne hP (fun h => by rw [← h] at this; simp at this)
    set A₀ := Real.log (Real.cosh 1) - Real.tanh 1 / (2 * 1) * 1 ^ 2
    set t := (c + A₀ + 1) / P with ht
    refine ⟨_, valid_of_tangent hw one_pos t, ?_⟩
    unfold Param.expo
    simp only
    rw [← hPdef, ← hVdef, ← hV]
    have : t * P = c + A₀ + 1 := by
      rw [ht]
      field_simp
    have hA₀ : A₀ = Real.log (Real.cosh 1) - Real.tanh 1 / (2 * 1) * 1 ^ 2 := rfl
    simp only [mul_zero, sub_zero]
    linarith

set_option maxHeartbeats 4000000 in
theorem witness {γ c : ℝ} (h0 : 0 < γ) (h1 : γ < 1) (hc : c < entropy γ)
    {z : ℂ} (hz : ‖z‖ ≤ 1) (hzr : z ∉ region γ) :
    ∃ p : Param, p.valid ∧ c < p.expo z := by
  unfold region at hzr
  simp only [Set.mem_ofPred_eq, not_and, not_forall, not_le] at hzr
  obtain ⟨w, hw, hlt⟩ := hzr hz
  by_cases hP : 0 ≤ projection w z
  · exact witness_aux h0 h1 hc hw hz hP hlt
  · have hw' : ‖-w‖ = 1 := by rw [norm_neg, hw]
    have hproj : projection (-w) z = -projection w z := by
      unfold projection
      simp only [Complex.neg_re, Complex.neg_im]
      ring
    have hmom : moment (-w) z = moment w z := by
      unfold moment
      simp only [Complex.neg_re, Complex.neg_im]
      ring
    refine witness_aux h0 h1 hc hw' hz (by rw [hproj]; linarith) ?_
    rw [hproj, hmom, neg_sq]
    exact hlt

/-! ## Group 1 (continued): compactness cover -/

theorem finite_params : ∃ F : Finset Param, (∀ p ∈ F, p.valid) ∧
    ∀ z ∈ Kset, ∃ p ∈ F, rate < p.expo z := by
  classical
  let U : {p : Param // p.valid} → Set ℂ := fun q => {z | rate < q.1.expo z}
  have hUo : ∀ q, IsOpen (U q) := fun q => isOpen_lt continuous_const (continuous_expo q.1)
  have hKU : Kset ⊆ ⋃ q, U q := by
    intro z hz
    obtain ⟨p, hp, hpz⟩ := witness (γ := γ₁) (c := rate) (by norm_num [γ₁])
      (by norm_num [γ₁]) entropy_cert hz.1 (Kset_disjoint hz)
    exact Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hpz⟩
  obtain ⟨T, hT⟩ := isCompact_Kset.elim_finite_subcover U hUo hKU
  refine ⟨T.image Subtype.val, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, _, rfl⟩ := mem_image.mp hp
    exact q.2
  · intro z hz
    obtain ⟨q, hq, hqz⟩ := Set.mem_iUnion₂.mp (hT hz)
    exact ⟨q.1, mem_image_of_mem _ hq, hqz⟩

/-! ## Group 3: the dyadic product integrates to one -/

theorem g3_fac_pos (w : ℂ) (t : ℝ) (v : ℂ) : 0 < fac w t v :=
  div_pos (Real.exp_pos _) (Real.cosh_pos _)

theorem g3_projection_neg (w v : ℂ) : projection w (-v) = -projection w v := by
  unfold projection
  simp only [Complex.neg_re, Complex.neg_im]
  ring

theorem g3_continuous_projection (w : ℂ) : Continuous (projection w) := by
  unfold projection
  fun_prop

theorem g3_continuous_fac (w : ℂ) (t : ℝ) : Continuous (fac w t) := by
  unfold fac
  have hp := g3_continuous_projection w
  exact ((continuous_const.mul hp).rexp).div (Real.continuous_cosh.comp (continuous_const.mul hp))
    (fun v => (Real.cosh_pos _).ne')

theorem e_add (x y : ℝ) :
    ShortLinnikCells.e (x + y) = ShortLinnikCells.e x * ShortLinnikCells.e y := by
  unfold ShortLinnikCells.e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem e_add_natCast (x : ℝ) (n : ℕ) : ShortLinnikCells.e (x + n) = ShortLinnikCells.e x := by
  rw [e_add]
  have h : ShortLinnikCells.e (n : ℝ) = 1 := by
    unfold ShortLinnikCells.e
    rw [Complex.exp_eq_one_iff]
    exact ⟨(n : ℤ), by push_cast; ring⟩
  rw [h, mul_one]

theorem continuous_e : Continuous ShortLinnikCells.e := by
  unfold ShortLinnikCells.e
  fun_prop

theorem fac_neg_add (w : ℂ) (t : ℝ) (v : ℂ) : fac w t (-v) + fac w t v = 2 := by
  unfold fac
  rw [g3_projection_neg]
  set s := t * projection w v
  have hc := Real.cosh_pos s
  rw [show t * -projection w v = -s by ring, Real.cosh_neg, ← add_div,
    div_eq_iff hc.ne', Real.cosh_eq]
  ring

theorem continuous_dprod (w : ℂ) (t : ℝ) (m : ℕ) : Continuous (dprod w t m) := by
  unfold dprod
  refine continuous_finsetProd _ (fun _ _ => ?_)
  exact (g3_continuous_fac w t).comp (continuous_e.comp (continuous_const.mul continuous_id))

theorem dprod_pos (w : ℂ) (t : ℝ) (m : ℕ) (y : ℝ) : 0 < dprod w t m y :=
  prod_pos (fun _ _ => g3_fac_pos _ _ _)

theorem g3_dprod_periodic (w : ℂ) (t : ℝ) (m : ℕ) (y : ℝ) :
    dprod w t m (y + 1) = dprod w t m y := by
  unfold dprod
  refine prod_congr rfl (fun k _ => ?_)
  have : (2 : ℝ) ^ k * (y + 1) = (2 : ℝ) ^ k * y + ((2 ^ k : ℕ) : ℝ) := by
    push_cast
    ring
  rw [this, e_add_natCast]

theorem g3_dprod_zero (w : ℂ) (t : ℝ) (y : ℝ) : dprod w t 0 y = 1 := by
  simp [dprod]

theorem g3_dprod_succ (w : ℂ) (t : ℝ) (m : ℕ) (y : ℝ) :
    dprod w t (m + 1) y = fac w t (ShortLinnikCells.e y) * dprod w t m (2 * y) := by
  unfold dprod
  rw [prod_range_succ', mul_comm]
  simp only [pow_zero, one_mul]
  apply congrArg (fun v : ℝ => fac w t (ShortLinnikCells.e y) * v)
  apply prod_congr rfl
  intro k _
  simp only [pow_succ, mul_assoc]

set_option maxHeartbeats 1000000 in
theorem g3_integral_doubling {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hper : ∀ x, g (x + 1) = g x) :
    ∫ x in (0 : ℝ)..1, f x * g (2 * x) =
      ∫ x in (0 : ℝ)..1, g x * ((f (x / 2) + f ((x + 1) / 2)) / 2) := by
  set h : ℝ → ℝ := fun u => f (u / 2) * g u with hh
  have hc : Continuous h := (hf.comp (continuous_id.div_const 2)).mul hg
  have step1 : (fun x => f x * g (2 * x)) = fun x => h (2 * x) := by
    funext x
    simp only [hh]
    congr 2
    ring
  rw [step1, intervalIntegral.integral_comp_mul_left h two_ne_zero]
  rw [show (2 : ℝ) * 0 = 0 by norm_num, show (2 : ℝ) * 1 = 2 by norm_num]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have h12 : ∫ x in (1 : ℝ)..2, h x = ∫ x in (0 : ℝ)..1, h (x + 1) := by
    rw [intervalIntegral.integral_comp_add_right]
    norm_num
  have hi2 : IntervalIntegrable (fun x => h (x + 1)) volume 0 1 :=
    (hc.comp (continuous_add_const 1)).intervalIntegrable _ _
  rw [h12, ← intervalIntegral.integral_add (hc.intervalIntegrable _ _) hi2]
  rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
  congr 1
  funext x
  simp only [hh, hper]
  ring

set_option maxHeartbeats 1000000 in
theorem g3_dprod_intervalIntegral (w : ℂ) (t : ℝ) (m : ℕ) :
    ∫ x in (0 : ℝ)..1, dprod w t m x = 1 := by
  induction m with
  | zero => simp [g3_dprod_zero]
  | succ m ih =>
    have hfe : Continuous fun y => fac w t (ShortLinnikCells.e y) :=
      (g3_continuous_fac w t).comp continuous_e
    have step : (fun x => dprod w t (m + 1) x) =
        fun x => fac w t (ShortLinnikCells.e x) * dprod w t m (2 * x) := by
      funext x
      exact g3_dprod_succ w t m x
    rw [step, g3_integral_doubling hfe (continuous_dprod w t m) (g3_dprod_periodic w t m)]
    have pair : ∀ x : ℝ, fac w t (ShortLinnikCells.e (x / 2)) +
        fac w t (ShortLinnikCells.e ((x + 1) / 2)) = 2 := by
      intro x
      have : (x + 1) / 2 = x / 2 + 1 / 2 := by ring
      rw [this, ShortLinnikCells.e_half, add_comm]
      exact fac_neg_add w t _
    simp only [pair]
    simpa using ih

set_option maxHeartbeats 1000000 in
theorem dprod_double_integral (w : ℂ) (t : ℝ) (m : ℕ) :
    ∫ x in (0:ℝ)..1, dprod w t m (2 * x) = 1 := by
  have h1 : (fun x => dprod w t m (2 * x)) = fun x => (fun _ : ℝ => (1 : ℝ)) x *
      dprod w t m (2 * x) := by
    funext x
    ring
  rw [h1, g3_integral_doubling continuous_const (continuous_dprod w t m) (g3_dprod_periodic w t m)]
  simp only [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, mul_one]
  exact g3_dprod_intervalIntegral w t m

/-! ## Group 4: lower bound for the logarithm of the product -/

theorem g4_projection_sum (w : ℂ) (s : Finset ℕ) (f : ℕ → ℂ) :
    projection w (∑ k ∈ s, f k) = ∑ k ∈ s, projection w (f k) := by
  unfold projection
  rw [Complex.re_sum, Complex.im_sum, mul_sum, mul_sum, ← sum_add_distrib]

theorem g4_lin2_sum (w : ℂ) (s : Finset ℕ) (f : ℕ → ℂ) :
    lin2 w (∑ k ∈ s, f k) = ∑ k ∈ s, lin2 w (f k) := by
  unfold lin2
  rw [Complex.re_sum, Complex.im_sum, sum_mul, sum_mul, ← sum_add_distrib]

theorem g4_lin2_add (w z₁ z₂ : ℂ) : lin2 w (z₁ + z₂) = lin2 w z₁ + lin2 w z₂ := by
  unfold lin2
  simp only [Complex.add_re, Complex.add_im]
  ring

theorem g4_lin2_sub (w z₁ z₂ : ℂ) : lin2 w (z₁ - z₂) = lin2 w z₁ - lin2 w z₂ := by
  unfold lin2
  simp only [Complex.sub_re, Complex.sub_im]
  ring

theorem g4_projection_div_nat (w z : ℂ) (n : ℕ) :
    projection w (z / (n : ℂ)) = projection w z / n := by
  unfold projection
  rw [Complex.div_natCast_re, Complex.div_natCast_im]
  ring

theorem g4_lin2_div_nat (w z : ℂ) (n : ℕ) : lin2 w (z / (n : ℂ)) = lin2 w z / n := by
  unfold lin2
  rw [Complex.div_natCast_re, Complex.div_natCast_im]
  ring

theorem g4_e_re_im (θ : ℝ) :
    (ShortLinnikCells.e θ).re ^ 2 + (ShortLinnikCells.e θ).im ^ 2 = 1 := by
  have h := Complex.sq_norm (ShortLinnikCells.e θ)
  rw [ShortLinnikCells.e_norm, Complex.normSq_apply] at h
  nlinarith [h]

theorem g4_w_re_im {w : ℂ} (hw : ‖w‖ = 1) : w.re ^ 2 + w.im ^ 2 = 1 := by
  have h := Complex.sq_norm w
  rw [hw, Complex.normSq_apply] at h
  nlinarith [h]

theorem g4_abs_lin2_e {w : ℂ} (hw : ‖w‖ = 1) (θ : ℝ) :
    |lin2 w (ShortLinnikCells.e θ)| ≤ 1 := by
  have hv := g4_e_re_im θ
  have hw2 := g4_w_re_im hw
  rw [abs_le]
  unfold lin2
  set a := (ShortLinnikCells.e θ).re
  set b := (ShortLinnikCells.e θ).im
  constructor
  · nlinarith [sq_nonneg (a * (w.re ^ 2 - w.im ^ 2) + b * (2 * w.re * w.im) + 1),
      sq_nonneg (a * (2 * w.re * w.im) - b * (w.re ^ 2 - w.im ^ 2)),
      sq_nonneg (a + (w.re ^ 2 - w.im ^ 2)), sq_nonneg (b + 2 * w.re * w.im)]
  · nlinarith [sq_nonneg (a * (w.re ^ 2 - w.im ^ 2) + b * (2 * w.re * w.im) - 1),
      sq_nonneg (a * (2 * w.re * w.im) - b * (w.re ^ 2 - w.im ^ 2)),
      sq_nonneg (a - (w.re ^ 2 - w.im ^ 2)), sq_nonneg (b - 2 * w.re * w.im)]

theorem g4_e_two_mul (θ : ℝ) :
    ShortLinnikCells.e (2 * θ) = ShortLinnikCells.e θ * ShortLinnikCells.e θ := by
  unfold ShortLinnikCells.e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem projection_e_sq (w : ℂ) (θ : ℝ) :
    projection w (ShortLinnikCells.e θ) ^ 2 = moment w (ShortLinnikCells.e (2 * θ)) := by
  have hv := g4_e_re_im θ
  rw [g4_e_two_mul]
  unfold projection moment
  simp only [Complex.mul_re, Complex.mul_im]
  linear_combination ((w.re ^ 2 + w.im ^ 2) / 2) * hv

theorem g4_sum_e_shift (m : ℕ) (y : ℝ) :
    ∑ k ∈ range m, ShortLinnikCells.e ((2 : ℝ) ^ (k + 1) * y) =
      block m y + ShortLinnikCells.e ((2 : ℝ) ^ m * y) - ShortLinnikCells.e y := by
  have h := sum_range_succ' (fun k => ShortLinnikCells.e ((2 : ℝ) ^ k * y)) m
  rw [sum_range_succ] at h
  unfold block
  simp only [pow_zero, one_mul] at h
  linear_combination -h

theorem sum_sq_le {w : ℂ} (hw : ‖w‖ = 1) (m : ℕ) (y : ℝ) :
    ∑ k ∈ range m, projection w (ShortLinnikCells.e ((2 : ℝ) ^ k * y)) ^ 2 ≤
      (m : ℝ) / 2 + lin2 w (block m y) / 2 + 1 := by
  have hw2 := g4_w_re_im hw
  have h1 : ∀ k : ℕ, projection w (ShortLinnikCells.e ((2 : ℝ) ^ k * y)) ^ 2 =
      1 / 2 + lin2 w (ShortLinnikCells.e ((2 : ℝ) ^ (k + 1) * y)) / 2 := by
    intro k
    rw [projection_e_sq]
    have e1 : (2:ℝ) ^ (k + 1) * y = 2 * ((2:ℝ) ^ k * y) := by ring
    rw [e1]
    unfold moment lin2
    linear_combination (1 / 2 : ℝ) * hw2
  simp only [h1]
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_div, ← g4_lin2_sum,
    g4_sum_e_shift, g4_lin2_sub, g4_lin2_add]
  have ha' := (abs_le.mp (g4_abs_lin2_e hw ((2 : ℝ) ^ m * y))).2
  have hb' := (abs_le.mp (g4_abs_lin2_e hw y)).1
  linarith

theorem g4_log_fac (w : ℂ) (t : ℝ) (v : ℂ) :
    Real.log (fac w t v) = t * projection w v - Real.log (Real.cosh (t * projection w v)) := by
  unfold fac
  rw [Real.log_div (Real.exp_pos _).ne' (Real.cosh_pos _).ne', Real.log_exp]

theorem g4_fac_pos (w : ℂ) (t : ℝ) (v : ℂ) : 0 < fac w t v := by
  unfold fac
  exact div_pos (Real.exp_pos _) (Real.cosh_pos _)

theorem g4_log_dprod_raw {p : Param} (hp : p.valid) (m : ℕ) (y : ℝ) :
    p.t * projection p.w (block m y) - m * p.A -
      p.B * ((m : ℝ) / 2 + lin2 p.w (block m y) / 2 + 1) ≤ Real.log (dprod p.w p.t m y) := by
  obtain ⟨hw, hB, hmaj⟩ := hp
  have hlog : Real.log (dprod p.w p.t m y) =
      ∑ k ∈ range m, Real.log (fac p.w p.t (ShortLinnikCells.e ((2 : ℝ) ^ k * y))) := by
    unfold dprod
    exact Real.log_prod (fun k _ => (g4_fac_pos _ _ _).ne')
  rw [hlog]
  have hterm : ∀ k ∈ range m,
      p.t * projection p.w (ShortLinnikCells.e ((2 : ℝ) ^ k * y)) - p.A -
        p.B * projection p.w (ShortLinnikCells.e ((2 : ℝ) ^ k * y)) ^ 2 ≤
      Real.log (fac p.w p.t (ShortLinnikCells.e ((2 : ℝ) ^ k * y))) := by
    intro k _
    rw [g4_log_fac]
    have := hmaj (projection p.w (ShortLinnikCells.e ((2 : ℝ) ^ k * y)))
    linarith
  have hsum := sum_le_sum hterm
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_const, card_range,
    nsmul_eq_mul] at hsum
  have hsq := sum_sq_le hw m y
  have hproj : projection p.w (block m y) =
      ∑ k ∈ range m, projection p.w (ShortLinnikCells.e ((2 : ℝ) ^ k * y)) := by
    unfold block
    exact g4_projection_sum _ _ _
  rw [hproj]
  nlinarith [mul_le_mul_of_nonneg_left hsq hB]

theorem log_dprod_ge {p : Param} (hp : p.valid) {m : ℕ} (hm : 0 < m) (y : ℝ) :
    (m:ℝ) * p.expo (block m y / (m:ℂ)) - p.B ≤ Real.log (dprod p.w p.t m y) := by
  have h1 := g4_log_dprod_raw hp m y
  have hw2 := g4_w_re_im hp.1
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hexpo : (m : ℝ) * p.expo (block m y / (m:ℂ)) =
      p.t * projection p.w (block m y) - m * p.A -
        p.B * ((m : ℝ) / 2 + lin2 p.w (block m y) / 2) := by
    unfold Param.expo
    rw [moment_eq, hw2, g4_projection_div_nat, g4_lin2_div_nat]
    field_simp
  rw [hexpo]
  linarith

/-! ## Group 5: Chernoff bound and the large deviation volume -/

theorem G_eq_block (L : ℕ) (s : ℝ) : ShortLinnikCells.G L s = block L (2 * s) := by
  unfold ShortLinnikCells.G block
  refine Finset.sum_congr rfl (fun k _ => ?_)
  congr 1
  rw [pow_succ]
  ring

theorem chernoff {p : Param} (hp : p.valid) {L : ℕ} (hL : 1 ≤ L) (c : ℝ) :
    volume {s : ℝ | s ∈ Set.Ioc (0:ℝ) 1 ∧ c < p.expo (zL L s)} ≤
      ENNReal.ofReal (Real.exp (p.B - c * L)) := by
  have hm : 0 < L := hL
  set f : ℝ → ℝ := fun s => dprod p.w p.t L (2 * s) with hf
  set thr : ℝ := Real.exp (c * L - p.B) with hthr
  set μ : Measure ℝ := volume.restrict (Set.Ioc (0:ℝ) 1) with hμ
  have hcont : Continuous f :=
    (continuous_dprod p.w p.t L).comp (continuous_const.mul continuous_id)
  have hint : Integrable f μ :=
    (hcont.integrableOn_Icc (a := 0) (b := 1)).mono_set Set.Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[μ] f := Filter.Eventually.of_forall (fun x => (dprod_pos _ _ _ _).le)
  have hI : ∫ x, f x ∂μ = 1 := by
    rw [hμ, ← intervalIntegral.integral_of_le zero_le_one]
    exact dprod_double_integral p.w p.t L
  have hM := mul_meas_ge_le_integral_of_nonneg hnn hint thr
  rw [hI] at hM
  have hsub : {s : ℝ | s ∈ Set.Ioc (0:ℝ) 1 ∧ c < p.expo (zL L s)} ⊆
      {x | thr ≤ f x} ∩ Set.Ioc (0:ℝ) 1 := by
    intro s hs'
    obtain ⟨hs, hc⟩ := hs'
    refine ⟨?_, hs⟩
    have hz : zL L s = block L (2 * s) / (L:ℂ) := by unfold zL; rw [G_eq_block]
    have hlog := log_dprod_ge hp hm (2 * s)
    rw [← hz] at hlog
    have hLpos : (0:ℝ) < L := Nat.cast_pos.mpr hm
    have h0 := mul_lt_mul_of_pos_left hc hLpos
    have h1 : c * L - p.B ≤ Real.log (dprod p.w p.t L (2 * s)) := by linarith
    have h2 := Real.exp_le_exp.mpr h1
    rw [Real.exp_log (dprod_pos _ _ _ _)] at h2
    exact h2
  have hfin : μ {x | thr ≤ f x} ≠ ⊤ := by
    have : μ {x | thr ≤ f x} ≤ μ Set.univ := measure_mono (Set.subset_univ _)
    refine ne_top_of_le_ne_top ?_ this
    rw [hμ, Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have hprod : Real.exp (p.B - c * L) * thr = 1 := by
    rw [hthr, ← Real.exp_add, show p.B - c * L + (c * L - p.B) = 0 by ring, Real.exp_zero]
  have hreal : μ.real {x | thr ≤ f x} ≤ Real.exp (p.B - c * L) := by
    calc μ.real {x | thr ≤ f x} = Real.exp (p.B - c * L) * (thr * μ.real {x | thr ≤ f x}) := by
          rw [← mul_assoc, hprod, one_mul]
      _ ≤ Real.exp (p.B - c * L) * 1 := mul_le_mul_of_nonneg_left hM (Real.exp_pos _).le
      _ = Real.exp (p.B - c * L) := mul_one _
  calc volume {s : ℝ | s ∈ Set.Ioc (0:ℝ) 1 ∧ c < p.expo (zL L s)}
      ≤ volume ({x | thr ≤ f x} ∩ Set.Ioc (0:ℝ) 1) := measure_mono hsub
    _ = μ {x | thr ≤ f x} := by rw [hμ, Measure.restrict_apply' measurableSet_Ioc]
    _ = ENNReal.ofReal (μ.real {x | thr ≤ f x}) := by
        rw [measureReal_def, ENNReal.ofReal_toReal hfin]
    _ ≤ ENNReal.ofReal (Real.exp (p.B - c * L)) := ENNReal.ofReal_le_ofReal hreal

theorem ld_volume : ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L →
    volume {s : ℝ | s ∈ Set.Ioc (0:ℝ) 1 ∧ zL L s ∈ Kset} ≤
      ENNReal.ofReal (C * Real.exp (-(rate * L))) := by
  obtain ⟨F, hFv, hF⟩ := finite_params
  have hS0 : 0 ≤ ∑ p ∈ F, Real.exp p.B := Finset.sum_nonneg (fun p _ => (Real.exp_pos _).le)
  refine ⟨1 + ∑ p ∈ F, Real.exp p.B, by linarith, ?_⟩
  intro L hL
  have hsub : {s : ℝ | s ∈ Set.Ioc (0:ℝ) 1 ∧ zL L s ∈ Kset} ⊆
      ⋃ p ∈ F, {s : ℝ | s ∈ Set.Ioc (0:ℝ) 1 ∧ rate < p.expo (zL L s)} := by
    intro s hs'
    obtain ⟨hs, hK⟩ := hs'
    obtain ⟨p, hpF, hp⟩ := hF _ hK
    exact Set.mem_biUnion hpF ⟨hs, hp⟩
  have hsum : ∑ p ∈ F, Real.exp (p.B - rate * L) =
      (∑ p ∈ F, Real.exp p.B) * Real.exp (-(rate * L)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [← Real.exp_add, sub_eq_add_neg]
  calc volume {s : ℝ | s ∈ Set.Ioc (0:ℝ) 1 ∧ zL L s ∈ Kset}
      ≤ volume (⋃ p ∈ F, {s : ℝ | s ∈ Set.Ioc (0:ℝ) 1 ∧ rate < p.expo (zL L s)}) :=
        measure_mono hsub
    _ ≤ ∑ p ∈ F, volume {s : ℝ | s ∈ Set.Ioc (0:ℝ) 1 ∧ rate < p.expo (zL L s)} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ p ∈ F, ENNReal.ofReal (Real.exp (p.B - rate * L)) :=
        Finset.sum_le_sum (fun p hp => chernoff (hFv p hp) hL rate)
    _ = ENNReal.ofReal (∑ p ∈ F, Real.exp (p.B - rate * L)) :=
        (ENNReal.ofReal_sum_of_nonneg (fun p _ => (Real.exp_pos _).le)).symm
    _ ≤ ENNReal.ofReal ((1 + ∑ p ∈ F, Real.exp p.B) * Real.exp (-(rate * L))) := by
        apply ENNReal.ofReal_le_ofReal
        rw [hsum]
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-! ## Group 6: marked cells lie in the large deviation set -/

theorem perturb {u v : ℂ} (hu : ‖u‖ < 25/32)
    (hr : (25/32:ℝ)^2/2 < (1 + (25/32:ℝ)^2/2 - u.re) * ‖u‖^2)
    (huv : ‖v - u‖ ≤ 1/100000) : v ∈ Kset := by
  have hn : ‖v‖ ≤ ‖u‖ + 1/100000 := by
    have := norm_le_norm_add_norm_sub' v u
    linarith [norm_sub_rev v u]
  have hn' : ‖u‖ ≤ ‖v‖ + 1/100000 := by
    have := norm_le_norm_add_norm_sub' u v
    rw [norm_sub_rev] at this
    linarith
  have hre : |v.re - u.re| ≤ 1/100000 := by
    have := Complex.abs_re_le_norm (v - u)
    rw [Complex.sub_re] at this
    linarith
  have hur : |u.re| ≤ ‖u‖ := Complex.abs_re_le_norm u
  have hu0 := norm_nonneg u
  have hv0 := norm_nonneg v
  refine ⟨by linarith, ?_⟩
  unfold rin
  set a := ‖u‖
  set b := ‖v‖
  set x := u.re
  set x' := v.re
  have h1 := abs_le.mp hre
  have h2 := abs_le.mp hur
  nlinarith [mul_nonneg hu0 hv0, sq_nonneg (a - b), mul_le_mul_of_nonneg_left hn hv0]

theorem cell_in_K {L : ℕ} (hL : 1 ≤ L) {a : ℕ} (ha : a ∈ markedS (ShortLinnikMesh.M L) L) :
    Set.Ioc ((a:ℝ)/(ShortLinnikMesh.M L:ℝ)) (((a:ℝ)+1)/(ShortLinnikMesh.M L:ℝ)) ⊆
      {s : ℝ | s ∈ Set.Ioc (0:ℝ) 1 ∧ zL L s ∈ Kset} := by
  classical
  unfold markedS at ha
  obtain ⟨haM, t, ht, hsh⟩ := Finset.mem_filter.mp ha
  have haM' : a + 1 ≤ ShortLinnikMesh.M L := Finset.mem_range.mp haM
  have hm : (ShortLinnikMesh.M L : ℝ) = (2:ℝ)^L * 1048576 := by
    unfold ShortLinnikMesh.M; push_cast; rw [pow_add]; norm_num
  have hMpos : (0:ℝ) < (ShortLinnikMesh.M L : ℝ) := by rw [hm]; positivity
  have haM'' : (a:ℝ) + 1 ≤ (ShortLinnikMesh.M L : ℝ) := by exact_mod_cast haM'
  have hLr : (0:ℝ) < (L:ℝ) := by exact_mod_cast hL
  intro s hs
  obtain ⟨hs1, hs2⟩ := hs
  obtain ⟨ht1, ht2⟩ := ht
  have ha0 : (0:ℝ) ≤ (a:ℝ) / (ShortLinnikMesh.M L : ℝ) := by positivity
  have hle1 : ((a:ℝ) + 1) / (ShortLinnikMesh.M L : ℝ) ≤ 1 := by
    rw [div_le_one hMpos]; exact haM''
  have hst : |s - t| ≤ 1 / (ShortLinnikMesh.M L : ℝ) := by
    have e1 : ((a:ℝ) + 1) / (ShortLinnikMesh.M L : ℝ) =
        (a:ℝ) / (ShortLinnikMesh.M L : ℝ) + 1 / (ShortLinnikMesh.M L : ℝ) := by ring
    rw [abs_le]; constructor <;> linarith
  have hx : (2:ℝ)^L * |s - t| ≤ 1/1048576 := by
    rw [hm] at hst
    have hh := (le_div_iff₀ (by positivity)).mp hst
    linarith
  have hpi := Real.pi_lt_four
  have cost : 2*Real.pi*(2:ℝ)^L*|s-t| ≤ 8/1048576 := by
    nlinarith only [mul_le_mul_of_nonneg_left hx (show 0 ≤ 2*Real.pi by positivity), hpi]
  have hG := ShortLinnikCells.G_distance L s t
  have hz : ‖zL L s - zL L t‖ ≤ 1/100000 := by
    have heq : zL L s - zL L t = (ShortLinnikCells.G L s - ShortLinnikCells.G L t) / (L:ℂ) := by
      unfold zL; rw [sub_div]
    rw [heq, norm_div, Complex.norm_natCast, div_le_iff₀ hLr]
    nlinarith only [hG, cost, hLr]
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  exact perturb hsh.1 hsh.2 hz

theorem markedS_card : ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L →
    ((markedS (ShortLinnikMesh.M L) L).card:ℝ) ≤
      C * (ShortLinnikMesh.M L:ℝ) * Real.exp (-(rate * L)) := by
  obtain ⟨C, hC, hvol⟩ := ld_volume
  refine ⟨C, hC, fun L hL => ?_⟩
  have hM : 0 < ShortLinnikMesh.M L := by unfold ShortLinnikMesh.M; positivity
  have h1 := ShortLinnikCells.marked_cell_count hM (markedS (ShortLinnikMesh.M L) L)
    (fun i hi => cell_in_K hL hi)
  have h2 := h1.trans (hvol L hL)
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  have hMr : (0:ℝ) < (ShortLinnikMesh.M L:ℝ) := by exact_mod_cast hM
  rw [div_le_iff₀ hMr] at h2
  calc ((markedS (ShortLinnikMesh.M L) L).card:ℝ)
      ≤ C * Real.exp (-(rate * L)) * (ShortLinnikMesh.M L:ℝ) := h2
    _ = C * (ShortLinnikMesh.M L:ℝ) * Real.exp (-(rate * L)) := by ring

/-! ## Group 7: ratio of marked cells and the total count cost -/

theorem scale_bound (L : ℕ) :
    (ShortLinnikMesh.M L:ℝ)/(ShortLinnikMesh.Q L:ℝ) ≤ 2048 * Real.exp ((L:ℝ)*Real.log 2/2) := by
  have hq : (0:ℝ) < ShortLinnikMesh.Q L := by unfold ShortLinnikMesh.Q; positivity
  have hz : Real.exp ((L:ℝ)*Real.log 2/2) ^ 2 = (2:ℝ)^L := by
    rw [← Real.exp_nat_mul, show ((2:ℕ):ℝ) * ((L:ℝ)*Real.log 2/2) = Real.log 2 * L by push_cast; ring,
      Real.exp_mul, Real.exp_log (by norm_num : (0:ℝ) < 2), Real.rpow_natCast]
  have hk : L ≤ 2*(L/2) + 1 := by omega
  have hq2 : (2:ℝ)^L * 1048576 ≤ 2 * (ShortLinnikMesh.Q L:ℝ)^2 := by
    unfold ShortLinnikMesh.Q; push_cast
    rw [← pow_mul, show (L/2+10)*2 = 2*(L/2) + 20 by ring, pow_add]
    have := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk
    rw [pow_succ] at this
    norm_num
    nlinarith
  have hm : (ShortLinnikMesh.M L:ℝ) = (2:ℝ)^L * 1048576 := by
    unfold ShortLinnikMesh.M; push_cast; rw [pow_add]; norm_num
  rw [div_le_iff₀ hq, hm]
  set z := Real.exp ((L:ℝ)*Real.log 2/2)
  have hz0 : 0 < z := Real.exp_pos _
  have hzq : 512*z ≤ (ShortLinnikMesh.Q L:ℝ) := by
    by_contra! h
    have hh := mul_self_lt_mul_self hq.le h
    nlinarith
  nlinarith

theorem shaped_ratio : ∃ K : ℝ, 0 < K ∧ ∀ L : ℕ, 100000 ≤ L →
    ((markedS (ShortLinnikMesh.M L) L).card:ℝ)/(ShortLinnikMesh.Q L:ℝ) ≤
      K * Real.exp (-(L:ℝ)/2000) := by
  obtain ⟨C, hC, hcard⟩ := markedS_card
  refine ⟨2048*C, by positivity, ?_⟩
  intro L hL
  have hq : (0:ℝ) < ShortLinnikMesh.Q L := by unfold ShortLinnikMesh.Q; positivity
  have h1 := hcard L (by omega)
  have hs := scale_bound L
  have hE : Real.exp (-(rate * L)) * Real.exp ((L:ℝ)*Real.log 2/2) =
      Real.exp (-(L:ℝ)/2000) := by
    rw [← Real.exp_add]; congr 1; unfold rate; ring
  calc ((markedS (ShortLinnikMesh.M L) L).card:ℝ)/(ShortLinnikMesh.Q L:ℝ)
      ≤ (C * (ShortLinnikMesh.M L:ℝ) * Real.exp (-(rate * L)))/(ShortLinnikMesh.Q L:ℝ) := by
        gcongr
    _ = C * Real.exp (-(rate * L)) * ((ShortLinnikMesh.M L:ℝ)/(ShortLinnikMesh.Q L:ℝ)) := by
        ring
    _ ≤ C * Real.exp (-(rate * L)) * (2048 * Real.exp ((L:ℝ)*Real.log 2/2)) := by
        gcongr
    _ = 2048 * C * Real.exp (-(L:ℝ)/2000) := by rw [← hE]; ring

theorem count_costS (K : ℝ) (hK : 0<K) {ε : ℝ} (hε : 0<ε) : ∀ᶠ N : ℕ in Filter.atTop,
    ∀ L : ℕ, 100000≤L → Nat.log 2 N/20≤L →
    4*((markedS (ShortLinnikMesh.M L) L).card:ℝ)*
      (K*N*((Nat.log 2 N:ℝ)+1)*(10*Real.log N)^4/(ShortLinnikMesh.Q L:ℝ)) ≤ ε/2*N := by
  obtain ⟨C,hC,hcnt⟩ := shaped_ratio
  have H := ShortLinnikScales.error_rate 5 (show 0<ε/(240000*K*C) by positivity)
  have hz := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1
  filter_upwards [H,hz] with N hN h1
  change 1≤Real.log N at h1
  have hz0 : 0≤Real.log N := by linarith
  have hl : (Nat.log 2 N:ℝ)+1 ≤ 3*Real.log N := by
    have hh := Real.natLog_le_logb N 2
    rw [Real.logb] at hh
    have h := (le_div_iff₀ (show 0<Real.log 2 by linarith only [Real.log_two_gt_d9])).mp hh
    nlinarith only [h,h1,mul_le_mul_of_nonneg_left
      (show 1/2≤Real.log 2 by linarith only [Real.log_two_gt_d9]) (Nat.cast_nonneg (Nat.log 2 N))]
  intro L hL hlo
  let j := ((markedS (ShortLinnikMesh.M L) L).card:ℝ)
  let q := (ShortLinnikMesh.Q L:ℝ)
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

/-! ## Group 8: covering the shaped exceptional set by cells and rational tails -/

theorem meas_exceptionalS (P R : ℝ) (L : ℕ) : MeasurableSet (exceptionalS P R L) := by
  have hc : Continuous (zL L) := by
    unfold zL ShortLinnikCells.G ShortLinnikCells.e; fun_prop
  have hf : Continuous (fun t => (1 + (25/32:ℝ)^2/2 - (zL L t).re) * ‖zL L t‖^2) :=
    (continuous_const.sub (Complex.continuous_re.comp hc)).mul (hc.norm.pow 2)
  change MeasurableSet ((ShortLinnikGrid.major P R)ᶜ ∩ ({t | ‖zL L t‖ < 25/32} ∩
    {t | (25/32:ℝ)^2/2 < (1 + (25/32:ℝ)^2/2 - (zL L t).re) * ‖zL L t‖^2}))
  exact (ShortLinnikCover.meas_major P R).compl.inter
    ((measurableSet_lt hc.norm.measurable measurable_const).inter
      (measurableSet_lt measurable_const hf.measurable))

theorem parameterized_coverS {M L Q : ℕ} (hQ : 4 ≤ Q) (hQM : Q^2 ≤ M) {P R : ℝ}
    (hP : (Q:ℝ) ≤ P) :
    ∃ idx : ℕ → ℕ × ℕ, (∀ a ∈ markedS M L,
      let r := idx a
      1 ≤ r.1 ∧ r.1 ≤ Q ∧ r.2 ≤ r.1 ∧ r.2.Coprime r.1 ∧
      ∀ t ∈ ShortLinnikGrid.cell M a, |t-(r.2:ℝ)/r.1| ≤ 2/((r.1:ℝ)*Q)) ∧
    ∀ t ∈ Set.Icc (0:ℝ) 1, t ∉ ShortLinnikGrid.major P R → shaped L t →
      ∃ a ∈ markedS M L, t ∈ ShortLinnikGrid.cell M a ∧
        1/(((idx a).1:ℝ)*R) < |t-((idx a).2:ℝ)/(idx a).1| ∧
        |t-((idx a).2:ℝ)/(idx a).1| ≤ 1/2 := by
  classical
  have hpos : 0<Q := by omega
  have hM : 0<M := (pow_pos hpos 2).trans_le hQM
  have hQr : (4:ℝ) ≤ Q := by exact_mod_cast hQ
  have hMr : (0:ℝ)<M := by exact_mod_cast hM
  have exists_r (a : ℕ) (ha : a ∈ markedS M L) : ∃ r : ℕ × ℕ,
      1 ≤ r.1 ∧ r.1 ≤ Q ∧ r.2 ≤ r.1 ∧ r.2.Coprime r.1 ∧
      ∀ t ∈ ShortLinnikGrid.cell M a, |t-(r.2:ℝ)/r.1| ≤ 2/((r.1:ℝ)*Q) := by
    unfold markedS at ha
    have haM := mem_range.mp (mem_filter.mp ha).1
    have hpoint : (a:ℝ)/M ∈ Set.Icc (0:ℝ) 1 :=
      ⟨by positivity, (div_le_iff₀ hMr).mpr (by rw [one_mul]; exact_mod_cast haM.le)⟩
    obtain ⟨q,b,hq,hqQ,hb,hcop,ht⟩ := ShortLinnikRationals.cell _ Q hpos hpoint
    refine ⟨(q,b),hq,hqQ,hb,hcop,fun t ht' => ht t ?_⟩
    rw [abs_sub_comm]
    exact (ShortLinnikGrid.cell_distance hM ht').trans
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hQM))
  let idx := fun a => if ha : a ∈ markedS M L then (exists_r a ha).choose else (1,0)
  have spec (a : ℕ) (ha : a ∈ markedS M L) := (exists_r a ha).choose_spec
  refine ⟨idx,?_,?_⟩
  · intro a ha
    simpa only [idx,dite_eq_left ha] using spec a ha
  · intro t ht hout hl
    obtain ⟨a,ha,ha'⟩ := ShortLinnikGrid.covers hM t ht
    have hm : a ∈ markedS M L := by
      unfold markedS
      exact mem_filter.mpr ⟨ha,t,ha',hl⟩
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

section
open ShortLinnikLocal ShortLinnikGrid ShortLinnikMesh ShortLinnikCover
set_option maxHeartbeats 2400000 in
theorem finite_costS (hGRH : Goldbach.GRH) : ∃ K : ℝ, 0<K ∧ ∀ N D L : ℕ, 4≤N →
    16*ShortLinnikMesh.M L≤D → 2*D≤N →
    ∀ P : ℝ, (ShortLinnikMesh.Q L:ℝ)≤P →
    (∫ t in (0:ℝ)..1, (exceptionalS P (Real.sqrt N) L).indicator
        (fun t => ‖ShortLinnikLocal.S N D t‖^2) t) ≤
      2*((markedS (ShortLinnikMesh.M L) L).card:ℝ)*
        (K*N*((Nat.log 2 N:ℝ)+1)*(10*Real.log N)^4/(ShortLinnikMesh.Q L:ℝ)) +
      128*Real.sqrt N*(ShortLinnikMesh.Q L:ℝ)*(Real.log (((ShortLinnikMesh.Q L)+2:ℕ):ℝ))^2 := by
  classical
  obtain ⟨K,hK,hloc⟩ := cell_cost hGRH
  refine ⟨K,hK,?_⟩
  intro N D L hN hd hDN P hP
  let R := Real.sqrt N
  let J := markedS (M L) L
  let I : Finset (Σ _ : ℕ, ℕ) := (Icc 1 (Q L)).sigma (fun q => range (q+1))
  let pair := fun k : (Σ _ : ℕ, ℕ) => (k.1,k.2)
  let T := fun (k : (Σ _ : ℕ, ℕ)) => model N D k.1 k.2
  obtain ⟨hs,_,hQ⟩ := size L
  obtain ⟨idx,hi,hcover⟩ := parameterized_coverS (show 4≤Q L by omega) hs hP (R:=R) (L:=L)
  let i := fun j => (⟨(idx j).1,(idx j).2⟩ : Σ _ : ℕ, ℕ)
  let U := ShortLinnikGrid.cell (M L)
  let V := fun k => tail R (pair k)
  have hc := ShortLinnikAssembly.cover_energy J I (exceptionalS P R L) (meas_exceptionalS P R L)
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

end
end LinnikShaped
end

/-! ## Main theorem -/

section
open MeasureTheory Filter Finset

theorem Conjectures.Goldbach.LinnikFiveShortShapedEnergy : (by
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
          let z := fun t : ℝ => G t / (L : ℂ)
          let r : ℝ := (25/32 : ℝ)^2/2
          intervalIntegral
            ({t : ℝ | t ∉ M ∧ ‖z t‖ < 25/32 ∧ r < (1+r-(z t).re)*‖z t‖^2}.indicator (fun t => ‖S t‖^2))
            (0:ℝ) 1 MeasureTheory.volume ≤ ε * (N:ℝ)) := by
  classical
  dsimp only
  intro _ κ hκ _ ε hε
  obtain ⟨K,hK,hfinite⟩ := LinnikShaped.finite_costS LFunction_eq_zero_re
  have H := ShortLinnikChoice.bounds hκ (show 0<ε/1024 by positivity)
  have hc := LinnikShaped.count_costS K hK hε
  obtain ⟨T,hT⟩ := eventually_atTop.mp (H.and hc)
  refine ⟨max 4 T, le_max_left ..,?_⟩
  intro N hN _
  obtain ⟨hb,hr⟩ := hT N ((le_max_right ..).trans hN)
  intro L hl hlo hhi
  obtain ⟨hN4,hlen,hm,hDN,hcut,hce,hQP,htail⟩ := hb L hl hlo hhi
  let D := ShortLinnikChoice.width N
  let P := Real.sqrt N / (Nat.log 2 N:ℝ)^8
  let A := LinnikShaped.exceptionalS P (Real.sqrt N) L
  let cut := ⌊(N:ℝ)^(1-κ)⌋₊
  let J := ((LinnikShaped.markedS (ShortLinnikMesh.M L) L).card:ℝ)
  let B := K*(N:ℝ)*((Nat.log 2 N:ℝ)+1)*(10*Real.log N)^4/(ShortLinnikMesh.Q L:ℝ)
  let Z := Real.sqrt N*(ShortLinnikMesh.Q L:ℝ)*(Real.log (((ShortLinnikMesh.Q L)+2:ℕ):ℝ))^2
  have hD : 0<D := by
    have h : 0 < ShortLinnikMesh.M L := by unfold ShortLinnikMesh.M; positivity
    dsimp [D]; omega
  have ht := ShortLinnikSharp.sharp_transfer N D cut hD hDN hcut A
    (LinnikShaped.meas_exceptionalS ..)
  have hf := hfinite N D L hN4 hm hDN P hQP
  have hcount := hr L hlen hlo
  change 4*J*B ≤ ε/2*N at hcount
  change Z ≤ ε/1024*N at htail
  have hf' : (∫ t in (0:ℝ)..1, A.indicator (fun t => ‖ShortLinnikLocal.S N D t‖^2) t) ≤
      2*J*B+128*Z := by
    refine hf.trans_eq ?_; dsimp only [Z]; ring
  have Hmain : (∫ t in (0:ℝ)..1,
      A.indicator (fun t => ‖ShortLinnikSharp.original N cut t‖^2) t) ≤ ε*N := by
    change (3*(D:ℝ)+1)*(Real.log N)^2 ≤ ε/1024*N at hce
    linarith only [ht,hf',hcount,htail,hce,mul_nonneg hε.le (Nat.cast_nonneg N)]
  change (∫ t in (0:ℝ)..1, ({t : ℝ | t ∉ ShortLinnikGrid.major P (Real.sqrt N) ∧
    ‖(∑ j ∈ Icc 1 L, ShortLinnikSmoothing.E (((2:ℕ)^j:ℕ)*t))/(L:ℂ)‖ < 25/32 ∧
    (25/32:ℝ)^2/2 < (1+(25/32:ℝ)^2/2-((∑ j ∈ Icc 1 L,
      ShortLinnikSmoothing.E (((2:ℕ)^j:ℕ)*t))/(L:ℂ)).re)*
      ‖(∑ j ∈ Icc 1 L, ShortLinnikSmoothing.E (((2:ℕ)^j:ℕ)*t))/(L:ℂ)‖^2}).indicator
    (fun t => ‖∑ p ∈ (Ioc cut N).filter Nat.Prime,
      (Real.log p:ℂ)*ShortLinnikSmoothing.E ((p:ℝ)*t)‖^2) t) ≤ ε*N
  simp_rw [ShortLinnikSharp.as_dyadic,←ShortLinnikSharp.as_primes]
  exact Hmain
end
