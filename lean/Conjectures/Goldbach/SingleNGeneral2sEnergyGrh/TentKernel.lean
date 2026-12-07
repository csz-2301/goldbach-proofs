import Mathlib

/-!
Tent weight, Fejer smoothing kernel, Farey dissection of [0, 1],
singular-series lower bound for arbitrary even modulus q and even target n,
arc-tail bounds, and exact O(log X) L^1 major-arc energy bound.
-/

open Complex Real MeasureTheory Set Filter Finset
open scoped BigOperators

noncomputable section

namespace SingleN2sMain

/-- Additive character `e(t) = exp(2 π i t)`. -/
def e (t : ℝ) : ℂ := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma e_sub (x y : ℝ) : e (x - y) = e x * e (-y) := by
  rw [sub_eq_add_neg, e_add]

lemma e_neg (x : ℝ) : e (-x) = starRingEnd ℂ (e x) := by
  unfold e; rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

lemma e_zero : e 0 = 1 := by simp [e]

lemma e_int (k : ℤ) : e (k : ℝ) = 1 := by
  unfold e
  have h : (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma e_periodic (x : ℝ) (k : ℤ) : e (x + (k : ℝ)) = e x := by
  rw [e_add, e_int, mul_one]

lemma norm_e (t : ℝ) : ‖e t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma continuous_e : Continuous e := by unfold e; fun_prop

lemma integral_e_int (k : ℤ) :
    ∫ t in (0 : ℝ)..1, e ((k : ℝ) * t) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp [e_zero]
  · rw [if_neg hk]
    have hne : (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) ≠ 0 := by
      refine mul_ne_zero (Complex.ofReal_ne_zero.mpr ?_) Complex.I_ne_zero
      have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      exact mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hkR
    let c : ℂ := ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c) (e ((k : ℝ) * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) (c * 1) t :=
        ((hasDerivAt_id t).ofReal_comp).const_mul c
      have h2 := (h1.cexp).div_const c
      convert h2 using 1
      unfold e; dsimp only [c]; field_simp [hne]; congr 1; push_cast; ring
    have hcont : Continuous (fun t : ℝ => e ((k : ℝ) * t)) :=
      continuous_e.comp (continuous_const.mul continuous_id)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    have h1 : Complex.exp (c * (1 : ℂ)) = 1 := by
      rw [mul_one]; simpa [c, e] using e_int k
    simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, h1, sub_self]

lemma norm_one_sub_e (θ : ℝ) : ‖1 - e θ‖ = 2 * |Real.sin (Real.pi * θ)| := by
  have h1 : 1 - e θ = e (θ / 2) * (e (-(θ / 2)) - e (θ / 2)) := by
    rw [mul_sub, ← e_add, ← e_add, add_neg_cancel, e_zero, add_halves]
  have h2 : e (-(θ / 2)) - e (θ / 2) = -2 * Complex.I * (Real.sin (Real.pi * θ) : ℂ) := by
    unfold e
    have ha : (((2 * Real.pi * -(θ / 2) : ℝ) : ℂ) * Complex.I) = (((-(Real.pi * θ) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    have hb : (((2 * Real.pi * (θ / 2) : ℝ) : ℂ) * Complex.I) = ((Real.pi * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [ha, hb, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin, Complex.ofReal_cos]
    ring
  rw [h1, h2, norm_mul, norm_e, one_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- Tent bump supported on `[1/5, 4/5]`, peaking at `1` when `t = 1/2`. -/
def tentW (t : ℝ) : ℝ := max 0 (1 - (10 / 3 : ℝ) * |t - 1 / 2|)

lemma tentW_nonneg (t : ℝ) : 0 ≤ tentW t := le_max_left _ _

lemma tentW_le_one (t : ℝ) : tentW t ≤ 1 := by
  unfold tentW; apply max_le zero_le_one
  have : 0 ≤ (10 / 3 : ℝ) * |t - 1 / 2| := by positivity
  linarith

lemma tentW_eq_zero_of_le {t : ℝ} (ht : t ≤ 1 / 5) : tentW t = 0 := by
  unfold tentW; apply max_eq_left
  have : (3 / 10 : ℝ) ≤ |t - 1 / 2| := by
    rw [abs_of_nonpos (by linarith)]; linarith
  linarith

lemma tentW_eq_zero_of_ge {t : ℝ} (ht : 4 / 5 ≤ t) : tentW t = 0 := by
  unfold tentW; apply max_eq_left
  have : (3 / 10 : ℝ) ≤ |t - 1 / 2| := by
    rw [abs_of_nonneg (by linarith)]; linarith
  linarith

lemma tentW_lipschitz (t₁ t₂ : ℝ) : |tentW t₁ - tentW t₂| ≤ (10 / 3 : ℝ) * |t₁ - t₂| := by
  unfold tentW
  have hmax_sub : ∀ x y : ℝ, |max (0 : ℝ) x - max 0 y| ≤ |x - y| := by
    intro x y
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · rw [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy, sub_zero, abs_of_nonneg hx, abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left hx, max_eq_right hy, zero_sub, abs_neg, abs_of_nonneg hy, abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_left hx, max_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _
  refine (hmax_sub _ _).trans ?_
  have h2 : (1 - (10 / 3 : ℝ) * |t₁ - 1 / 2|) - (1 - (10 / 3 : ℝ) * |t₂ - 1 / 2|) =
      (10 / 3 : ℝ) * (|t₂ - 1 / 2| - |t₁ - 1 / 2|) := by ring
  rw [h2, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10 / 3)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have h3 := abs_abs_sub_abs_le_abs_sub (t₂ - 1 / 2) (t₁ - 1 / 2)
  simpa [abs_sub_comm] using h3

/-- Piecewise-constant derivative of `tentW`. -/
def tentWDeriv (u : ℝ) : ℝ :=
  if 1 / 5 < u ∧ u < 1 / 2 then 10 / 3
  else if 1 / 2 < u ∧ u < 4 / 5 then -(10 / 3)
  else 0

lemma tentW_sub_eq_integral (a b : ℝ) :
    tentW b - tentW a = ∫ u in a..b, tentWDeriv u := by
  have hint_all : ∀ x y : ℝ, IntervalIntegrable tentWDeriv volume x y := by
    intro x y
    have hmeas : Measurable tentWDeriv := by
      unfold tentWDeriv
      have hs1 : MeasurableSet {u : ℝ | 1 / 5 < u ∧ u < 1 / 2} := measurableSet_Ioo
      have hs2 : MeasurableSet {u : ℝ | 1 / 2 < u ∧ u < 4 / 5} := measurableSet_Ioo
      exact Measurable.ite hs1 measurable_const (Measurable.ite hs2 measurable_const measurable_const)
    refine (intervalIntegrable_const (c := (10 / 3 : ℝ))).mono_fun' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    change ‖tentWDeriv u‖ ≤ 10 / 3
    unfold tentWDeriv; split_ifs <;> norm_num
  have hF : ∀ t : ℝ, tentW t = ∫ u in (0 : ℝ)..t, tentWDeriv u := by
    intro t
    have h0_15 : ∀ x : ℝ, x ≤ 1 / 5 → ∫ u in (0 : ℝ)..x, tentWDeriv u = 0 := by
      intro x hx
      have hcongr : ∀ u ∈ Set.uIoc 0 x, tentWDeriv u = 0 := by
        intro u hu
        have hu' : u ≤ 1 / 5 := by
          rcases le_or_gt 0 x with h | h
          · rw [Set.uIoc_of_le h] at hu; linarith [hu.2]
          · rw [Set.uIoc_of_ge h.le] at hu; linarith [hu.2]
        unfold tentWDeriv
        split_ifs with h1 h2
        · linarith [h1.1]
        · linarith [h2.1]
        · rfl
      rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu => hcongr u hu),
        intervalIntegral.integral_zero]
    have h15_12 : ∀ x : ℝ, 1 / 5 ≤ x → x ≤ 1 / 2 →
        ∫ u in (1 / 5 : ℝ)..x, tentWDeriv u = (10 / 3 : ℝ) * (x - 1 / 5) := by
      intro x hx1 hx2
      have hae : ∀ᵐ u ∂volume, u ∈ Set.uIoc (1 / 5 : ℝ) x → tentWDeriv u = 10 / 3 := by
        have hne : ∀ᵐ u ∂volume, u ≠ x := by rw [ae_iff]; simp
        filter_upwards [hne] with u hux hu
        rw [Set.uIoc_of_le hx1] at hu
        have hlt : u < 1 / 2 := lt_of_lt_of_le (lt_of_le_of_ne hu.2 hux) hx2
        unfold tentWDeriv; rw [if_pos ⟨hu.1, hlt⟩]
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]; ring
    have h12_45 : ∀ x : ℝ, 1 / 2 ≤ x → x ≤ 4 / 5 →
        ∫ u in (1 / 2 : ℝ)..x, tentWDeriv u = -(10 / 3 : ℝ) * (x - 1 / 2) := by
      intro x hx1 hx2
      have hae : ∀ᵐ u ∂volume, u ∈ Set.uIoc (1 / 2 : ℝ) x → tentWDeriv u = -(10 / 3) := by
        have hne : ∀ᵐ u ∂volume, u ≠ x := by rw [ae_iff]; simp
        filter_upwards [hne] with u hux hu
        rw [Set.uIoc_of_le hx1] at hu
        have hlt : u < 4 / 5 := lt_of_lt_of_le (lt_of_le_of_ne hu.2 hux) hx2
        have hnot1 : ¬ (1 / 5 < u ∧ u < 1 / 2) := fun h => by linarith [hu.1, h.2]
        unfold tentWDeriv; rw [if_neg hnot1, if_pos ⟨hu.1, hlt⟩]
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]; ring
    have h45_hi : ∀ x : ℝ, 4 / 5 ≤ x → ∫ u in (4 / 5 : ℝ)..x, tentWDeriv u = 0 := by
      intro x hx
      have hcongr : ∀ u ∈ Set.uIoc (4 / 5 : ℝ) x, tentWDeriv u = 0 := by
        intro u hu
        rw [Set.uIoc_of_le hx] at hu
        unfold tentWDeriv
        split_ifs with h1 h2
        · linarith [hu.1, h1.2]
        · linarith [hu.1, h2.2]
        · rfl
      rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu => hcongr u hu),
        intervalIntegral.integral_zero]
    rcases le_or_gt t (1 / 5) with ht1 | ht1
    · rw [tentW_eq_zero_of_le ht1, h0_15 t ht1]
    · rcases le_or_gt t (1 / 2) with ht2 | ht2
      · rw [← intervalIntegral.integral_add_adjacent_intervals (hint_all 0 (1 / 5)) (hint_all (1 / 5) t),
          h0_15 (1 / 5) le_rfl, zero_add, h15_12 t ht1.le ht2]
        unfold tentW; rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]; ring
      · rcases le_or_gt t (4 / 5) with ht3 | ht3
        · rw [← intervalIntegral.integral_add_adjacent_intervals (hint_all 0 (1 / 2)) (hint_all (1 / 2) t),
            ← intervalIntegral.integral_add_adjacent_intervals (hint_all 0 (1 / 5)) (hint_all (1 / 5) (1 / 2)),
            h0_15 (1 / 5) le_rfl, zero_add, h15_12 (1 / 2) (by norm_num) le_rfl, h12_45 t ht2.le ht3]
          unfold tentW; rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
        · rw [← intervalIntegral.integral_add_adjacent_intervals (hint_all 0 (4 / 5)) (hint_all (4 / 5) t),
            ← intervalIntegral.integral_add_adjacent_intervals (hint_all 0 (1 / 2)) (hint_all (1 / 2) (4 / 5)),
            ← intervalIntegral.integral_add_adjacent_intervals (hint_all 0 (1 / 5)) (hint_all (1 / 5) (1 / 2)),
            h0_15 (1 / 5) le_rfl, zero_add, h15_12 (1 / 2) (by norm_num) le_rfl,
            h12_45 (4 / 5) (by norm_num) le_rfl, h45_hi t ht3.le, tentW_eq_zero_of_ge ht3.le]
          ring
  rw [hF b, hF a]
  have hadd := intervalIntegral.integral_add_adjacent_intervals (hint_all 0 a) (hint_all a b)
  linarith

/-- Discrete convolution lower bound for `tentW` on `[0.499 X, 1.001 X]`. -/
lemma tentW_conv_lower {X n : ℕ} (hX : 2000 ≤ X)
    (hlo : (499 / 1000 : ℝ) * (X : ℝ) ≤ (n : ℝ)) (hhi : (n : ℝ) ≤ (1001 / 1000 : ℝ) * (X : ℝ)) :
    (1 / 10000 : ℝ) * (X : ℝ) ≤
      ∑ n₁ ∈ Finset.Icc 1 X,
        if n₁ ≤ n then tentW ((n₁ : ℝ) / (X : ℝ)) * tentW (((n - n₁ : ℕ) : ℝ) / (X : ℝ)) else 0 := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  let lo : ℕ := n / 2 - X / 200
  let hi : ℕ := n / 2 + X / 200
  have hX200 : 10 ≤ X / 200 := by omega
  have hn_lo : 998 ≤ n := by
    have : (998 : ℝ) ≤ (n : ℝ) := by
      have : (2000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      linarith
    exact_mod_cast this
  have hlo_ge : 1 ≤ lo := by
    have : X / 5 ≤ n / 2 := by
      have h1 : (499 / 1000 : ℝ) * (X : ℝ) ≤ (n : ℝ) := hlo
      have h2 : 2 * X ≤ 5 * n := by
        have : (2 * X : ℝ) ≤ (5 * n : ℝ) := by linarith
        exact_mod_cast this
      omega
    dsimp [lo]; omega
  have hhi_leX : hi ≤ X := by
    have h1 : (n : ℝ) ≤ (1001 / 1000 : ℝ) * (X : ℝ) := hhi
    have h2 : 1000 * n ≤ 1001 * X := by
      have : (1000 * n : ℝ) ≤ (1001 * X : ℝ) := by linarith
      exact_mod_cast this
    dsimp [hi]; omega
  have hhi_len : hi ≤ n := by
    have h1 : 2 * X ≤ 5 * n := by
      have : (2 * X : ℝ) ≤ (5 * n : ℝ) := by linarith
      exact_mod_cast this
    dsimp [hi]; omega
  have hsub : Finset.Icc lo hi ⊆ Finset.Icc 1 X := by
    intro m hm; rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hterm : ∀ m ∈ Finset.Icc lo hi,
      (1 / 64 : ℝ) ≤
        if m ≤ n then tentW ((m : ℝ) / (X : ℝ)) * tentW (((n - m : ℕ) : ℝ) / (X : ℝ)) else 0 := by
    intro m hm
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩
    rw [if_pos (by omega : m ≤ n)]
    have hhalf_lo : ((n : ℝ) - 1) / 2 ≤ ((n / 2 : ℕ) : ℝ) := by
      have : n ≤ 2 * (n / 2) + 1 := by omega
      have : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      linarith
    have hhalf_hi : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
      have : 2 * (n / 2) ≤ n := by omega
      have : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    have hX200_le : ((X / 200 : ℕ) : ℝ) ≤ (X : ℝ) / 200 := by
      have : 200 * (X / 200) ≤ X := by omega
      have : 200 * ((X / 200 : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast this
      linarith
    have hm_lo : (24 / 100 : ℝ) * (X : ℝ) ≤ (m : ℝ) := by
      have h1 : ((n / 2 : ℕ) : ℝ) - ((X / 200 : ℕ) : ℝ) ≤ (m : ℝ) := by
        have : n / 2 - X / 200 ≤ m := hm1
        have hle : X / 200 ≤ n / 2 := by
          have : 2 * X ≤ 5 * n := by
            have : (2 * X : ℝ) ≤ (5 * n : ℝ) := by linarith
            exact_mod_cast this
          omega
        have hcast : ((n / 2 - X / 200 : ℕ) : ℝ) = ((n / 2 : ℕ) : ℝ) - ((X / 200 : ℕ) : ℝ) := Nat.cast_sub hle
        rw [← hcast]; exact_mod_cast this
      have hX2000 : (2000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      linarith
    have hm_hi : (m : ℝ) ≤ (52 / 100 : ℝ) * (X : ℝ) := by
      have h1 : (m : ℝ) ≤ ((n / 2 : ℕ) : ℝ) + ((X / 200 : ℕ) : ℝ) := by exact_mod_cast hm2
      linarith
    have hm2_lo : (24 / 100 : ℝ) * (X : ℝ) ≤ ((n - m : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : m ≤ n)]
      have h1 : (m : ℝ) ≤ ((n / 2 : ℕ) : ℝ) + ((X / 200 : ℕ) : ℝ) := by exact_mod_cast hm2
      linarith
    have hm2_hi : ((n - m : ℕ) : ℝ) ≤ (52 / 100 : ℝ) * (X : ℝ) := by
      rw [Nat.cast_sub (by omega : m ≤ n)]
      have h1 : ((n / 2 : ℕ) : ℝ) - ((X / 200 : ℕ) : ℝ) ≤ (m : ℝ) := by
        have hle : X / 200 ≤ n / 2 := by
          have : 2 * X ≤ 5 * n := by
            have : (2 * X : ℝ) ≤ (5 * n : ℝ) := by linarith
            exact_mod_cast this
          omega
        have hcast : ((n / 2 - X / 200 : ℕ) : ℝ) = ((n / 2 : ℕ) : ℝ) - ((X / 200 : ℕ) : ℝ) := Nat.cast_sub hle
        rw [← hcast]; exact_mod_cast hm1
      have hX2000 : (2000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      linarith
    have hw1 : (1 / 8 : ℝ) ≤ tentW ((m : ℝ) / (X : ℝ)) := by
      unfold tentW; refine le_trans ?_ (le_max_right _ _)
      have h1 := (le_div_iff₀ hXpos).mpr hm_lo
      have h2 := (div_le_iff₀ hXpos).mpr hm_hi
      have habs : |(m : ℝ) / (X : ℝ) - 1 / 2| ≤ 26 / 100 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    have hw2 : (1 / 8 : ℝ) ≤ tentW (((n - m : ℕ) : ℝ) / (X : ℝ)) := by
      unfold tentW; refine le_trans ?_ (le_max_right _ _)
      have h1 := (le_div_iff₀ hXpos).mpr hm2_lo
      have h2 := (div_le_iff₀ hXpos).mpr hm2_hi
      have habs : |((n - m : ℕ) : ℝ) / (X : ℝ) - 1 / 2| ≤ 26 / 100 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    nlinarith
  have hcard : (1 / 125 : ℝ) * (X : ℝ) ≤ ((Finset.Icc lo hi).card : ℝ) := by
    rw [Nat.card_Icc]
    have hX200_ge : (X : ℝ) / 200 - 1 ≤ ((X / 200 : ℕ) : ℝ) := by
      have : X < 200 * (X / 200 + 1) := by omega
      have : (X : ℝ) < 200 * (((X / 200 : ℕ) : ℝ) + 1) := by exact_mod_cast this
      linarith
    have hdiff : 2 * (X / 200) + 1 ≤ hi + 1 - lo := by
      have hle : X / 200 ≤ n / 2 := by
        have : 2 * X ≤ 5 * n := by
          have : (2 * X : ℝ) ≤ (5 * n : ℝ) := by linarith
          exact_mod_cast this
        omega
      dsimp [lo, hi]; omega
    have hcast : (2 * ((X / 200 : ℕ) : ℝ) + 1) ≤ ((hi + 1 - lo : ℕ) : ℝ) := by exact_mod_cast hdiff
    have hX2000 : (2000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith
  calc (1 / 10000 : ℝ) * (X : ℝ)
      ≤ ((1 / 125 : ℝ) * (X : ℝ)) * (1 / 64 : ℝ) := by linarith
    _ ≤ ((Finset.Icc lo hi).card : ℝ) * (1 / 64 : ℝ) :=
        mul_le_mul_of_nonneg_right hcard (by norm_num)
    _ = ∑ _m ∈ Finset.Icc lo hi, (1 / 64 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ m ∈ Finset.Icc lo hi,
          if m ≤ n then tentW ((m : ℝ) / (X : ℝ)) * tentW (((n - m : ℕ) : ℝ) / (X : ℝ)) else 0 :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ m ∈ Finset.Icc 1 X,
          if m ≤ n then tentW ((m : ℝ) / (X : ℝ)) * tentW (((n - m : ℕ) : ℝ) / (X : ℝ)) else 0 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => ?_
        split_ifs
        · exact mul_nonneg (tentW_nonneg _) (tentW_nonneg _)
        · exact le_rfl

/-- Tent exponential sum `vSum X θ = ∑_{1 ≤ n ≤ X} tentW(n/X) e(n θ)`. -/
def vSum (X : ℕ) (θ : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 X, (tentW ((n : ℝ) / (X : ℝ)) : ℂ) * e ((n : ℝ) * θ)

lemma continuous_vSum (X : ℕ) : Continuous (vSum X) := by
  unfold vSum e; fun_prop

lemma norm_vSum_le_X (X : ℕ) (θ : ℝ) : ‖vSum X θ‖ ≤ (X : ℝ) := by
  unfold vSum
  calc ‖∑ n ∈ Finset.Icc 1 X, (tentW ((n : ℝ) / (X : ℝ)) : ℂ) * e ((n : ℝ) * θ)‖
      ≤ ∑ n ∈ Finset.Icc 1 X, ‖(tentW ((n : ℝ) / (X : ℝ)) : ℂ) * e ((n : ℝ) * θ)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 X, (1 : ℝ) := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_of_nonneg (tentW_nonneg _)]
        exact tentW_le_one _
    _ = (X : ℝ) := by simp

private lemma tentW_second_diff_sum_le {X : ℕ} (hX : 100 ≤ X) :
    let w (n : ℕ) : ℝ := tentW ((n : ℝ) / (X : ℝ))
    let d (n : ℕ) : ℝ := if n = 0 then 0 else w n - w (n - 1)
    ∑ n ∈ Finset.Icc 2 (X + 2), |d n - d (n - 1)| ≤ 40 / (X : ℝ) := by
  intro w d
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hd_val : ∀ n : ℕ, 1 ≤ n →
      (((n : ℝ) / (X : ℝ) ≤ 1 / 5 → d n = 0) ∧
       (1 / 5 ≤ ((n - 1 : ℕ) : ℝ) / (X : ℝ) ∧ (n : ℝ) / (X : ℝ) ≤ 1 / 2 → d n = 10 / (3 * (X : ℝ))) ∧
       (1 / 2 ≤ ((n - 1 : ℕ) : ℝ) / (X : ℝ) ∧ (n : ℝ) / (X : ℝ) ≤ 4 / 5 → d n = -(10 / (3 * (X : ℝ)))) ∧
       (4 / 5 ≤ ((n - 1 : ℕ) : ℝ) / (X : ℝ) → d n = 0) ∧
       |d n| ≤ 10 / (3 * (X : ℝ))) := by
    intro n hn
    have hn0 : n ≠ 0 := by omega
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := Nat.cast_sub hn
    have hstep_le : ((n - 1 : ℕ) : ℝ) / (X : ℝ) ≤ (n : ℝ) / (X : ℝ) :=
      div_le_div_of_nonneg_right (by rw [hcast]; linarith) hXpos.le
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro hle
      dsimp [d, w]; rw [if_neg hn0, tentW_eq_zero_of_le hle, tentW_eq_zero_of_le (hstep_le.trans hle), sub_self]
    · rintro ⟨h1, h2⟩
      dsimp [d, w]; rw [if_neg hn0]
      unfold tentW
      have ha1 : (n : ℝ) / (X : ℝ) - 1 / 2 ≤ 0 := by linarith
      have ha2 : ((n - 1 : ℕ) : ℝ) / (X : ℝ) - 1 / 2 ≤ 0 := by linarith
      rw [abs_of_nonpos ha1, abs_of_nonpos ha2, max_eq_right (by linarith), max_eq_right (by linarith)]
      rw [hcast]; field_simp [hXpos.ne']; ring
    · rintro ⟨h1, h2⟩
      dsimp [d, w]; rw [if_neg hn0]
      unfold tentW
      have ha1 : 0 ≤ (n : ℝ) / (X : ℝ) - 1 / 2 := by linarith
      have ha2 : 0 ≤ ((n - 1 : ℕ) : ℝ) / (X : ℝ) - 1 / 2 := by linarith
      rw [abs_of_nonneg ha1, abs_of_nonneg ha2, max_eq_right (by linarith), max_eq_right (by linarith)]
      rw [hcast]; field_simp [hXpos.ne']; ring
    · intro hge
      dsimp [d, w]; rw [if_neg hn0, tentW_eq_zero_of_ge hge, tentW_eq_zero_of_ge (hge.trans hstep_le), sub_self]
    · dsimp [d, w]; rw [if_neg hn0]
      have hlip := tentW_lipschitz ((n : ℝ) / (X : ℝ)) (((n - 1 : ℕ) : ℝ) / (X : ℝ))
      rw [hcast, ← sub_div, show (n : ℝ) - ((n : ℝ) - 1) = 1 by ring, abs_of_pos (div_pos one_pos hXpos)] at hlip
      rw [hcast]
      exact hlip.trans_eq (by ring)
  set k1 : ℕ := ⌊(X : ℝ) / 5⌋₊
  set k2 : ℕ := ⌊(X : ℝ) / 2⌋₊
  set k3 : ℕ := ⌊4 * (X : ℝ) / 5⌋₊
  let bad : Finset ℕ := {k1 + 1, k1 + 2, k2 + 1, k2 + 2, k3 + 1, k3 + 2}
  have hzero_off : ∀ n ∈ Finset.Icc 2 (X + 2), n ∉ bad → d n - d (n - 1) = 0 := by
    intro n hn hnbad
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have h1 : n ≠ k1 + 1 ∧ n ≠ k1 + 2 := by
      constructor <;> intro he <;> apply hnbad <;> simp [bad, he]
    have h2 : n ≠ k2 + 1 ∧ n ≠ k2 + 2 := by
      constructor <;> intro he <;> apply hnbad <;> simp [bad, he]
    have h3 : n ≠ k3 + 1 ∧ n ≠ k3 + 2 := by
      constructor <;> intro he <;> apply hnbad <;> simp [bad, he]
    have hfl : ∀ (y : ℝ) (k : ℕ), 0 ≤ y → k = ⌊y⌋₊ → (n ≤ k → (n : ℝ) ≤ y) ∧ (k + 3 ≤ n → y ≤ ((n - 2 : ℕ) : ℝ)) := by
      intro y k hy hk
      subst hk
      refine ⟨fun hle => (Nat.cast_le.mpr hle).trans (Nat.floor_le hy), fun hge => ?_⟩
      have hlt : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
      have hcast : (⌊y⌋₊ : ℝ) + 1 ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show ⌊y⌋₊ + 1 ≤ n - 2 by omega)
      linarith only [hlt, hcast]
    have hc1 := hfl ((X : ℝ) / 5) k1 (by positivity) rfl
    have hc2 := hfl ((X : ℝ) / 2) k2 (by positivity) rfl
    have hc3 := hfl (4 * (X : ℝ) / 5) k3 (by positivity) rfl
    have hdn := hd_val n (by omega)
    have hdn1 := hd_val (n - 1) (by omega)
    have hn_sub : n - 1 - 1 = n - 2 := by omega
    have hnm1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have hnm2 : ((n - 2 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show n - 2 ≤ n - 1 by omega)
    have hstep3 : ∀ a b : ℕ, ¬ b ≤ a → b ≠ a + 1 → b ≠ a + 2 → a + 3 ≤ b := by intros; omega
    by_cases ha : n ≤ k1
    · have hle : (n : ℝ) / (X : ℝ) ≤ 1 / 5 := (div_le_iff₀ hXpos).mpr (by linarith only [hc1.1 ha])
      have hle1 : ((n - 1 : ℕ) : ℝ) / (X : ℝ) ≤ 1 / 5 := (div_le_div_of_nonneg_right hnm1 hXpos.le).trans hle
      rw [hdn.1 hle, hdn1.1 hle1, sub_self]
    · have ha' : k1 + 3 ≤ n := hstep3 k1 n ha h1.1 h1.2
      have hge1 : 1 / 5 ≤ ((n - 2 : ℕ) : ℝ) / (X : ℝ) := (le_div_iff₀ hXpos).mpr (by linarith only [hc1.2 ha'])
      have hge1' : 1 / 5 ≤ ((n - 1 : ℕ) : ℝ) / (X : ℝ) := hge1.trans (div_le_div_of_nonneg_right hnm2 hXpos.le)
      by_cases hb : n ≤ k2
      · have hle2 : (n : ℝ) / (X : ℝ) ≤ 1 / 2 := (div_le_iff₀ hXpos).mpr (by linarith only [hc2.1 hb])
        have hle2' : ((n - 1 : ℕ) : ℝ) / (X : ℝ) ≤ 1 / 2 := (div_le_div_of_nonneg_right hnm1 hXpos.le).trans hle2
        rw [hdn.2.1 ⟨hge1', hle2⟩, hdn1.2.1 ⟨by rw [hn_sub]; exact hge1, hle2'⟩, sub_self]
      · have hb' : k2 + 3 ≤ n := hstep3 k2 n hb h2.1 h2.2
        have hge2 : 1 / 2 ≤ ((n - 2 : ℕ) : ℝ) / (X : ℝ) := (le_div_iff₀ hXpos).mpr (by linarith only [hc2.2 hb'])
        have hge2' : 1 / 2 ≤ ((n - 1 : ℕ) : ℝ) / (X : ℝ) := hge2.trans (div_le_div_of_nonneg_right hnm2 hXpos.le)
        by_cases hc : n ≤ k3
        · have hle3 : (n : ℝ) / (X : ℝ) ≤ 4 / 5 := (div_le_iff₀ hXpos).mpr (by linarith only [hc3.1 hc])
          have hle3' : ((n - 1 : ℕ) : ℝ) / (X : ℝ) ≤ 4 / 5 := (div_le_div_of_nonneg_right hnm1 hXpos.le).trans hle3
          rw [hdn.2.2.1 ⟨hge2', hle3⟩, hdn1.2.2.1 ⟨by rw [hn_sub]; exact hge2, hle3'⟩, sub_self]
        · have hc' : k3 + 3 ≤ n := hstep3 k3 n hc h3.1 h3.2
          have hge3 : 4 / 5 ≤ ((n - 2 : ℕ) : ℝ) / (X : ℝ) := (le_div_iff₀ hXpos).mpr (by linarith only [hc3.2 hc'])
          have hge3' : 4 / 5 ≤ ((n - 1 : ℕ) : ℝ) / (X : ℝ) := hge3.trans (div_le_div_of_nonneg_right hnm2 hXpos.le)
          rw [hdn.2.2.2.1 hge3', hdn1.2.2.2.1 (by rw [hn_sub]; exact hge3), sub_self]
  have hbad_card : (bad.card : ℝ) ≤ 6 := by
    have : bad.card ≤ 6 := by
      dsimp [bad]
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
          (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))))))
    exact_mod_cast this
  calc ∑ n ∈ Finset.Icc 2 (X + 2), |d n - d (n - 1)|
      = ∑ n ∈ (Finset.Icc 2 (X + 2)).filter (· ∈ bad), |d n - d (n - 1)| := by
          symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnf => ?_
          have hnb : n ∉ bad := fun hb => hnf (Finset.mem_filter.mpr ⟨hn, hb⟩)
          rw [hzero_off n hn hnb, abs_zero]
    _ ≤ ∑ _n ∈ (Finset.Icc 2 (X + 2)).filter (· ∈ bad), (20 / (3 * (X : ℝ))) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn2 : 2 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
          have h1 := (hd_val n (by omega)).2.2.2.2
          have h2 := (hd_val (n - 1) (by omega)).2.2.2.2
          exact (abs_sub (d n) (d (n - 1))).trans ((add_le_add h1 h2).trans_eq (by ring))
    _ = (((Finset.Icc 2 (X + 2)).filter (· ∈ bad)).card : ℝ) * (20 / (3 * (X : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (bad.card : ℝ) * (20 / (3 * (X : ℝ))) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast Finset.card_le_card (fun n hn => (Finset.mem_filter.mp hn).2)
    _ ≤ 6 * (20 / (3 * (X : ℝ))) := mul_le_mul_of_nonneg_right hbad_card (by positivity)
    _ = 40 / (X : ℝ) := by ring

/-- Twice Abel summation bound: `‖vSum X θ‖ ≤ 10 / (X * |sin(π θ)|^2)`. -/
lemma norm_vSum_le_inv_sin_sq {X : ℕ} (hX : 100 ≤ X) {θ : ℝ} (hsin : Real.sin (Real.pi * θ) ≠ 0) :
    ‖vSum X θ‖ ≤ 10 / ((X : ℝ) * |Real.sin (Real.pi * θ)| ^ 2) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  let w (n : ℕ) : ℝ := tentW ((n : ℝ) / (X : ℝ))
  have hw0 : w 0 = 0 := by
    dsimp [w]; rw [Nat.cast_zero, zero_div]; exact tentW_eq_zero_of_le (by norm_num)
  have hw1 : w 1 = 0 := by
    dsimp [w]; refine tentW_eq_zero_of_le ?_
    have hX100 : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    rw [Nat.cast_one, div_le_iff₀ hXpos]; linarith
  have hwX : w X = 0 := by
    dsimp [w]; rw [div_self hXpos.ne']; exact tentW_eq_zero_of_ge (by norm_num)
  have hwX1 : w (X + 1) = 0 := by
    dsimp [w]; exact tentW_eq_zero_of_ge (by rw [le_div_iff₀ hXpos]; push_cast; linarith)
  have hdiff1 : (1 - e θ) * vSum X θ =
      ∑ n ∈ Finset.Icc 1 (X + 1), ((w n - w (n - 1) : ℝ) : ℂ) * e ((n : ℝ) * θ) := by
    unfold vSum
    have hshift :
        e θ * ∑ n ∈ Finset.Icc 1 X, (w n : ℂ) * e ((n : ℝ) * θ) =
        ∑ n ∈ Finset.Icc 2 (X + 1), (w (n - 1) : ℂ) * e ((n : ℝ) * θ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun n _ => n + 1) (fun n hn => ?_) (fun a _ b _ h => by omega)
        (fun m hm => ⟨m - 1, ?_, by have := (Finset.mem_Icc.mp hm).1; omega⟩) (fun n _ => ?_)
      · rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        rw [add_mul, one_mul, e_add]; ring
    have h1 : ∑ n ∈ Finset.Icc 1 (X + 1), (w n : ℂ) * e ((n : ℝ) * θ) =
        ∑ n ∈ Finset.Icc 1 X, (w n : ℂ) * e ((n : ℝ) * θ) := by
      rw [Finset.sum_Icc_succ_top (by omega), hwX1, Complex.ofReal_zero, zero_mul, add_zero]
    have h2 : ∑ n ∈ Finset.Icc 1 (X + 1), (w (n - 1) : ℂ) * e ((n : ℝ) * θ) =
        ∑ n ∈ Finset.Icc 2 (X + 1), (w (n - 1) : ℂ) * e ((n : ℝ) * θ) := by
      have hsplit : Finset.Icc 1 (X + 1) = insert 1 (Finset.Icc 2 (X + 1)) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), Nat.sub_self, hw0, Complex.ofReal_zero, zero_mul, zero_add]
    calc (1 - e θ) * ∑ n ∈ Finset.Icc 1 X, (w n : ℂ) * e ((n : ℝ) * θ)
        = (∑ n ∈ Finset.Icc 1 X, (w n : ℂ) * e ((n : ℝ) * θ)) -
          e θ * (∑ n ∈ Finset.Icc 1 X, (w n : ℂ) * e ((n : ℝ) * θ)) := by ring
      _ = (∑ n ∈ Finset.Icc 1 (X + 1), (w n : ℂ) * e ((n : ℝ) * θ)) -
          (∑ n ∈ Finset.Icc 1 (X + 1), (w (n - 1) : ℂ) * e ((n : ℝ) * θ)) := by rw [h1, hshift, h2]
      _ = ∑ n ∈ Finset.Icc 1 (X + 1), ((w n - w (n - 1) : ℝ) : ℂ) * e ((n : ℝ) * θ) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun n _ => by push_cast; ring
  let d (n : ℕ) : ℝ := if n = 0 then 0 else w n - w (n - 1)
  have hd1 : d 1 = 0 := by dsimp [d]; simp [hw1, hw0]
  have hdX2 : d (X + 2) = 0 := by
    have hwX2 : w (X + 2) = 0 := by
      dsimp [w]; exact tentW_eq_zero_of_ge (by rw [le_div_iff₀ hXpos]; push_cast; linarith)
    dsimp [d]; simp [hwX1, hwX2]
  have hdiff2 : (1 - e θ) ^ 2 * vSum X θ =
      ∑ n ∈ Finset.Icc 2 (X + 2), ((d n - d (n - 1) : ℝ) : ℂ) * e ((n : ℝ) * θ) := by
    have hd_eq : ∀ n ∈ Finset.Icc 1 (X + 1), ((w n - w (n - 1) : ℝ) : ℂ) = (d n : ℂ) := by
      intro n hn; have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      dsimp [d]; rw [if_neg hn0]
    have hstep : (1 - e θ) * vSum X θ = ∑ n ∈ Finset.Icc 1 (X + 1), (d n : ℂ) * e ((n : ℝ) * θ) := by
      rw [hdiff1]; exact Finset.sum_congr rfl fun n hn => by rw [hd_eq n hn]
    have hshift :
        e θ * ∑ n ∈ Finset.Icc 1 (X + 1), (d n : ℂ) * e ((n : ℝ) * θ) =
        ∑ n ∈ Finset.Icc 2 (X + 2), (d (n - 1) : ℂ) * e ((n : ℝ) * θ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun n _ => n + 1) (fun n hn => ?_) (fun a _ b _ h => by omega)
        (fun m hm => ⟨m - 1, ?_, by have := (Finset.mem_Icc.mp hm).1; omega⟩) (fun n _ => ?_)
      · rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        rw [add_mul, one_mul, e_add]; ring
    have h1 : ∑ n ∈ Finset.Icc 1 (X + 1), (d n : ℂ) * e ((n : ℝ) * θ) =
        ∑ n ∈ Finset.Icc 2 (X + 2), (d n : ℂ) * e ((n : ℝ) * θ) := by
      have hs1 : Finset.Icc 1 (X + 1) = insert 1 (Finset.Icc 2 (X + 1)) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hL : ∑ n ∈ Finset.Icc 1 (X + 1), (d n : ℂ) * e ((n : ℝ) * θ) =
          ∑ n ∈ Finset.Icc 2 (X + 1), (d n : ℂ) * e ((n : ℝ) * θ) := by
        rw [hs1, Finset.sum_insert (by simp), hd1, Complex.ofReal_zero, zero_mul, zero_add]
      have hR : ∑ n ∈ Finset.Icc 2 (X + 2), (d n : ℂ) * e ((n : ℝ) * θ) =
          ∑ n ∈ Finset.Icc 2 (X + 1), (d n : ℂ) * e ((n : ℝ) * θ) := by
        rw [Finset.sum_Icc_succ_top (by omega), hdX2, Complex.ofReal_zero, zero_mul, add_zero]
      rw [hL, hR]
    calc (1 - e θ) ^ 2 * vSum X θ
        = (1 - e θ) * ((1 - e θ) * vSum X θ) := by ring
      _ = (∑ n ∈ Finset.Icc 1 (X + 1), (d n : ℂ) * e ((n : ℝ) * θ)) -
          e θ * (∑ n ∈ Finset.Icc 1 (X + 1), (d n : ℂ) * e ((n : ℝ) * θ)) := by rw [hstep]; ring
      _ = (∑ n ∈ Finset.Icc 2 (X + 2), (d n : ℂ) * e ((n : ℝ) * θ)) -
          (∑ n ∈ Finset.Icc 2 (X + 2), (d (n - 1) : ℂ) * e ((n : ℝ) * θ)) := by rw [hshift, h1]
      _ = _ := by rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun n _ => by push_cast; ring
  have hsum_bd : ‖(1 - e θ) ^ 2 * vSum X θ‖ ≤ 40 / (X : ℝ) := by
    rw [hdiff2]
    calc ‖∑ n ∈ Finset.Icc 2 (X + 2), ((d n - d (n - 1) : ℝ) : ℂ) * e ((n : ℝ) * θ)‖
        ≤ ∑ n ∈ Finset.Icc 2 (X + 2), |d n - d (n - 1)| := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
          rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 40 / (X : ℝ) := tentW_second_diff_sum_le hX
  rw [norm_mul, norm_pow, norm_one_sub_e, mul_pow] at hsum_bd
  have hsin_pos : 0 < |Real.sin (Real.pi * θ)| ^ 2 := sq_pos_of_pos (abs_pos.mpr hsin)
  rw [le_div_iff₀ (by positivity)]
  have hmul := (le_div_iff₀ hXpos).mp hsum_bd
  nlinarith only [hmul]

private lemma intervalIntegrable_sum_finset_tk {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (a b : ℝ)
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using intervalIntegrable_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_sum_finset_tk {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (a b : ℝ)
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (h i (Finset.mem_insert_self i s))
      (intervalIntegrable_sum_finset_tk s f a b fun j hj => h j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => h j (Finset.mem_insert_of_mem hj)]

/-- Parseval identity for `vSum`: `∫_0^1 ‖vSum X θ‖^2 dθ ≤ X`. -/
lemma integral_vSum_sq_le (X : ℕ) :
    ∫ θ in (0 : ℝ)..1, ‖vSum X θ‖ ^ 2 ≤ (X : ℝ) := by
  have hceq :
      (((∫ θ in (0 : ℝ)..1, ‖vSum X θ‖ ^ 2 : ℝ) : ℂ)) =
      ∑ n ∈ Finset.Icc 1 X, ((tentW ((n : ℝ) / (X : ℝ)) ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    have hpt : ∀ θ : ℝ, ((‖vSum X θ‖ ^ 2 : ℝ) : ℂ) =
        ∑ n₁ ∈ Finset.Icc 1 X, ∑ n₂ ∈ Finset.Icc 1 X,
          ((tentW ((n₁ : ℝ) / (X : ℝ)) * tentW ((n₂ : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
            e (((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ)) * θ) := by
      intro θ
      rw [Complex.ofReal_pow, ← Complex.mul_conj']
      unfold vSum
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n₂ _ => ?_
      rw [map_mul, Complex.conj_ofReal, ← e_neg]
      have hex : e ((n₁ : ℝ) * θ) * e (-((n₂ : ℝ) * θ)) =
          e (((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ)) * θ) := by
        rw [← e_add]; congr 1; push_cast; ring
      calc (tentW ((n₁ : ℝ) / (X : ℝ)) : ℂ) * e ((n₁ : ℝ) * θ) *
            ((tentW ((n₂ : ℝ) / (X : ℝ)) : ℂ) * e (-((n₂ : ℝ) * θ)))
          = ((tentW ((n₁ : ℝ) / (X : ℝ)) * tentW ((n₂ : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
              (e ((n₁ : ℝ) * θ) * e (-((n₂ : ℝ) * θ))) := by rw [Complex.ofReal_mul]; ring
        _ = _ := by rw [hex]
    simp_rw [hpt]
    have hint1 : ∀ n₁ ∈ Finset.Icc 1 X, IntervalIntegrable
        (fun θ : ℝ => ∑ n₂ ∈ Finset.Icc 1 X,
          ((tentW ((n₁ : ℝ) / (X : ℝ)) * tentW ((n₂ : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
            e (((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ)) * θ)) volume 0 1 := fun n₁ _ =>
      (by unfold e; fun_prop : Continuous fun θ : ℝ => ∑ n₂ ∈ Finset.Icc 1 X,
        ((tentW ((n₁ : ℝ) / (X : ℝ)) * tentW ((n₂ : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
          e (((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ)) * θ)).intervalIntegrable 0 1
    rw [intervalIntegral_sum_finset_tk _ _ 0 1 hint1]
    refine Finset.sum_congr rfl fun n₁ hn₁ => ?_
    have hint2 : ∀ n₂ ∈ Finset.Icc 1 X, IntervalIntegrable
        (fun θ : ℝ => ((tentW ((n₁ : ℝ) / (X : ℝ)) * tentW ((n₂ : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
          e (((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ)) * θ)) volume 0 1 := fun n₂ _ =>
      (by unfold e; fun_prop : Continuous fun θ : ℝ =>
        ((tentW ((n₁ : ℝ) / (X : ℝ)) * tentW ((n₂ : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
          e (((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ)) * θ)).intervalIntegrable 0 1
    rw [intervalIntegral_sum_finset_tk _ _ 0 1 hint2]
    simp_rw [intervalIntegral.integral_const_mul, integral_e_int]
    rw [Finset.sum_eq_single n₁]
    · simp [sq]
    · intro n₂ _ hne; rw [if_neg (by omega), mul_zero]
    · intro hnot; exact absurd hn₁ hnot
  have hreal := congrArg Complex.re hceq
  simp only [Complex.ofReal_re, Complex.re_sum] at hreal
  rw [hreal]
  calc ∑ n ∈ Finset.Icc 1 X, tentW ((n : ℝ) / (X : ℝ)) ^ 2
      ≤ ∑ _n ∈ Finset.Icc 1 X, (1 : ℝ) := by
        refine Finset.sum_le_sum fun n _ => ?_
        have := tentW_le_one ((n : ℝ) / (X : ℝ))
        have := tentW_nonneg ((n : ℝ) / (X : ℝ))
        nlinarith
    _ = (X : ℝ) := by simp

/-- Fejer kernel in frequency space: `phiHat H η = max 0 (2 H (1 - 2 H |η|))`. -/
def phiHat (H : ℕ) (η : ℝ) : ℝ := max 0 (2 * (H : ℝ) * (1 - 2 * (H : ℝ) * |η|))

lemma phiHat_nonneg (H : ℕ) (η : ℝ) : 0 ≤ phiHat H η := le_max_left _ _

lemma phiHat_le (H : ℕ) (η : ℝ) : phiHat H η ≤ 2 * (H : ℝ) := by
  unfold phiHat; apply max_le (by positivity)
  have : 0 ≤ 2 * (H : ℝ) * |η| := by positivity
  nlinarith

lemma phiHat_continuous (H : ℕ) : Continuous (phiHat H) := by unfold phiHat; fun_prop

lemma integral_phiHat {H : ℕ} (hH : 1 ≤ H) :
    ∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))), phiHat H η = 1 := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hneg_eq : (-1 : ℝ) / (2 * (H : ℝ)) = -(1 / (2 * (H : ℝ))) := neg_div _ _
  have hcongr : ∀ η ∈ Set.Icc (-1 / (2 * (H : ℝ))) (1 / (2 * (H : ℝ))),
      phiHat H η = 2 * (H : ℝ) * (1 - 2 * (H : ℝ) * |η|) := by
    intro η hη
    unfold phiHat; apply max_eq_right
    have habs : |η| ≤ 1 / (2 * (H : ℝ)) := abs_le.mpr ⟨by linarith [hη.1, hneg_eq], hη.2⟩
    have hmul : 2 * (H : ℝ) * |η| ≤ 1 := by
      have := mul_le_mul_of_nonneg_left habs (show (0 : ℝ) ≤ 2 * (H : ℝ) by positivity)
      rwa [mul_one_div_cancel (by positivity)] at this
    nlinarith
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((phiHat_continuous H).intervalIntegrable (-1 / (2 * (H : ℝ))) 0)
    ((phiHat_continuous H).intervalIntegrable 0 (1 / (2 * (H : ℝ))))).symm
  rw [hsplit]
  have hL : ∫ η in (-1 / (2 * (H : ℝ)))..(0 : ℝ), phiHat H η = 1 / 2 := by
    have hneg_le : -1 / (2 * (H : ℝ)) ≤ 0 := by
      have : (0 : ℝ) < 1 / (2 * (H : ℝ)) := by positivity
      linarith [hneg_eq]
    have heq : ∀ η ∈ Set.uIcc (-1 / (2 * (H : ℝ))) 0, phiHat H η = 2 * (H : ℝ) * (1 + 2 * (H : ℝ) * η) := by
      intro η hη
      rw [Set.uIcc_of_le hneg_le] at hη
      rw [hcongr η ⟨hη.1, by linarith [hη.2, show (0 : ℝ) < 1 / (2 * (H : ℝ)) by positivity]⟩,
        abs_of_nonpos hη.2]; ring
    rw [intervalIntegral.integral_congr heq]
    have hd : ∀ η ∈ Set.uIcc (-1 / (2 * (H : ℝ))) 0,
        HasDerivAt (fun x : ℝ => 2 * (H : ℝ) * x + 2 * (H : ℝ) ^ 2 * x ^ 2) (2 * (H : ℝ) * (1 + 2 * (H : ℝ) * η)) η := by
      intro η _
      have h1 : HasDerivAt (fun x : ℝ => 2 * (H : ℝ) * x) (2 * (H : ℝ) * 1) η := (hasDerivAt_id η).const_mul _
      have h2 : HasDerivAt (fun x : ℝ => 2 * (H : ℝ) ^ 2 * x ^ 2) (2 * (H : ℝ) ^ 2 * (2 * η ^ 1)) η :=
        by simpa using (hasDerivAt_pow 2 η).const_mul (2 * (H : ℝ) ^ 2)
      convert h1.add h2 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun η : ℝ => 2 * (H : ℝ) * (1 + 2 * (H : ℝ) * η)).intervalIntegrable _ _)]
    field_simp [hHpos.ne']; ring
  have hR : ∫ η in (0 : ℝ)..(1 / (2 * (H : ℝ))), phiHat H η = 1 / 2 := by
    have heq : ∀ η ∈ Set.uIcc 0 (1 / (2 * (H : ℝ))), phiHat H η = 2 * (H : ℝ) * (1 - 2 * (H : ℝ) * η) := by
      intro η hη
      rw [Set.uIcc_of_le (by positivity)] at hη
      rw [hcongr η ⟨by linarith [hη.1, hneg_eq, show (0 : ℝ) < 1 / (2 * (H : ℝ)) by positivity], hη.2⟩,
        abs_of_nonneg hη.1]
    rw [intervalIntegral.integral_congr heq]
    have hd : ∀ η ∈ Set.uIcc 0 (1 / (2 * (H : ℝ))),
        HasDerivAt (fun x : ℝ => 2 * (H : ℝ) * x - 2 * (H : ℝ) ^ 2 * x ^ 2) (2 * (H : ℝ) * (1 - 2 * (H : ℝ) * η)) η := by
      intro η _
      have h1 : HasDerivAt (fun x : ℝ => 2 * (H : ℝ) * x) (2 * (H : ℝ) * 1) η := (hasDerivAt_id η).const_mul _
      have h2 : HasDerivAt (fun x : ℝ => 2 * (H : ℝ) ^ 2 * x ^ 2) (2 * (H : ℝ) ^ 2 * (2 * η ^ 1)) η :=
        by simpa using (hasDerivAt_pow 2 η).const_mul (2 * (H : ℝ) ^ 2)
      convert h1.sub h2 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun η : ℝ => 2 * (H : ℝ) * (1 - 2 * (H : ℝ) * η)).intervalIntegrable _ _)]
    field_simp [hHpos.ne']; ring
  linarith

/-- Physical-side Fejer weight `phiPhys H k = ∫_{-1/(2H)}^{1/(2H)} phiHat H η * e(k η) dη`. -/
def phiPhys (H : ℕ) (k : ℤ) : ℝ :=
  ∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))), phiHat H η * Real.cos (2 * Real.pi * (k : ℝ) * η)

lemma phiPhys_eq_complex {H : ℕ} (hH : 1 ≤ H) (k : ℤ) :
    (phiPhys H k : ℂ) =
      ∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))), ((phiHat H η : ℝ) : ℂ) * e ((k : ℝ) * η) := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hodd : ∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))),
      phiHat H η * Real.sin (2 * Real.pi * (k : ℝ) * η) = 0 := by
    have hneg_eq : (-1 : ℝ) / (2 * (H : ℝ)) = -(1 / (2 * (H : ℝ))) := neg_div _ _
    rw [hneg_eq]
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun η => phiHat H η * Real.sin (2 * Real.pi * (k : ℝ) * η))
      (a := -(1 / (2 * (H : ℝ)))) (b := 1 / (2 * (H : ℝ)))
    have hneg_fn : ∀ η, phiHat H (-η) * Real.sin (2 * Real.pi * (k : ℝ) * -η) =
        -(phiHat H η * Real.sin (2 * Real.pi * (k : ℝ) * η)) := by
      intro η; unfold phiHat; rw [abs_neg, mul_neg, Real.sin_neg]; ring
    simp_rw [hneg_fn, intervalIntegral.integral_neg, neg_neg] at hcomp
    linarith
  have hexp : ∀ η : ℝ, ((phiHat H η : ℝ) : ℂ) * e ((k : ℝ) * η) =
      ((phiHat H η * Real.cos (2 * Real.pi * (k : ℝ) * η) : ℝ) : ℂ) +
      ((phiHat H η * Real.sin (2 * Real.pi * (k : ℝ) * η) : ℝ) : ℂ) * Complex.I := by
    intro η; unfold e
    rw [show (((2 * Real.pi * ((k : ℝ) * η) : ℝ) : ℂ) * Complex.I) = ((2 * Real.pi * (k : ℝ) * η : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I]
    simp only [Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_mul]; ring
  simp_rw [hexp]
  have hc1 : Continuous (fun η : ℝ => ((phiHat H η * Real.cos (2 * Real.pi * (k : ℝ) * η) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((phiHat_continuous H).mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
  have hc2 : Continuous (fun η : ℝ => ((phiHat H η * Real.sin (2 * Real.pi * (k : ℝ) * η) : ℝ) : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.comp ((phiHat_continuous H).mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).mul continuous_const
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
    hodd, Complex.ofReal_zero, zero_mul, add_zero]
  rfl

/-- Lower bound `phiPhys H k ≥ 1/3` for all `|k| ≤ H` (elementary cosine bound on `[-1/(2H), 1/(2H)]`). -/
lemma phiPhys_ge_on_H {H : ℕ} (hH : 1 ≤ H) {k : ℤ} (hk1 : -(H : ℤ) ≤ k) (hk2 : k ≤ (H : ℤ)) :
    (1 / 3 : ℝ) ≤ phiPhys H k := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hk_abs : |(k : ℝ)| ≤ (H : ℝ) := abs_le.mpr ⟨by exact_mod_cast hk1, by exact_mod_cast hk2⟩
  -- On |η| ≤ 1/(4H), |2π k η| ≤ π/2 so cos(2π k η) ≥ 0; in fact on |η| ≤ 1/(6H), |2π k η| ≤ π/3 so cos ≥ 1/2!
  -- Wait: on 1/(4H) ≤ |η| ≤ 1/(2H), 2π k η ∈ [π/2, π] so cos can be negative!
  -- So compute phiPhys H k EXACTLY as (sin(π k / (2 H)) / (π k / (2 H)))^2 ≥ (2 / π)^2 > 1/3!
  by_cases hk0 : k = 0
  · subst hk0; unfold phiPhys; simp only [Int.cast_zero, mul_zero, zero_mul, Real.cos_zero, mul_one]
    rw [integral_phiHat hH]; norm_num
  · have hα_ne : Real.pi * (k : ℝ) / (2 * (H : ℝ)) ≠ 0 := by
      have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
      exact div_ne_zero (mul_ne_zero Real.pi_ne_zero hkR) (by positivity)
    set α : ℝ := Real.pi * (k : ℝ) / (2 * (H : ℝ))
    have hphi_eq : phiPhys H k = (Real.sin α / α) ^ 2 := by
      -- Integrate by parts on [0, 1/(2H)] and use evenness!
      have heven : phiPhys H k =
          2 * ∫ η in (0 : ℝ)..(1 / (2 * (H : ℝ))),
            (2 * (H : ℝ) * (1 - 2 * (H : ℝ) * η)) * Real.cos (2 * Real.pi * (k : ℝ) * η) := by
        unfold phiPhys
        have hfc : Continuous (fun η : ℝ => phiHat H η * Real.cos (2 * Real.pi * (k : ℝ) * η)) :=
          (phiHat_continuous H).mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
        have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hfc.intervalIntegrable (-1 / (2 * (H : ℝ))) 0)
          (hfc.intervalIntegrable 0 (1 / (2 * (H : ℝ))))).symm
        rw [hsplit]
        have hL_eq : ∫ η in (-1 / (2 * (H : ℝ)))..(0 : ℝ), phiHat H η * Real.cos (2 * Real.pi * (k : ℝ) * η) =
            ∫ η in (0 : ℝ)..(1 / (2 * (H : ℝ))), phiHat H η * Real.cos (2 * Real.pi * (k : ℝ) * η) := by
          have hcomp := intervalIntegral.integral_comp_neg
            (f := fun η => phiHat H η * Real.cos (2 * Real.pi * (k : ℝ) * η))
            (a := 0) (b := 1 / (2 * (H : ℝ)))
          have hfn : ∀ η, phiHat H (-η) * Real.cos (2 * Real.pi * (k : ℝ) * -η) =
              phiHat H η * Real.cos (2 * Real.pi * (k : ℝ) * η) := by
            intro η; unfold phiHat; rw [abs_neg, mul_neg, Real.cos_neg]
          simp_rw [hfn, neg_zero] at hcomp
          rw [neg_div]; exact hcomp.symm
        rw [hL_eq, ← two_mul]
        congr 1
        refine intervalIntegral.integral_congr fun η hη => ?_
        rw [Set.uIcc_of_le (by positivity)] at hη
        unfold phiHat; rw [abs_of_nonneg hη.1, max_eq_right]
        have : 2 * (H : ℝ) * η ≤ 1 := by
          have := mul_le_mul_of_nonneg_left hη.2 (show (0 : ℝ) ≤ 2 * (H : ℝ) by positivity)
          rwa [mul_one_div_cancel (by positivity)] at this
        nlinarith
      rw [heven]
      set ω : ℝ := 2 * Real.pi * (k : ℝ)
      have hω_ne : ω ≠ 0 := by
        have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
        exact mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hkR
      have hderiv : ∀ η ∈ Set.uIcc (0 : ℝ) (1 / (2 * (H : ℝ))),
          HasDerivAt (fun x : ℝ =>
            2 * (H : ℝ) * ((1 - 2 * (H : ℝ) * x) * Real.sin (ω * x) / ω -
              2 * (H : ℝ) * Real.cos (ω * x) / ω ^ 2))
            ((2 * (H : ℝ) * (1 - 2 * (H : ℝ) * η)) * Real.cos (ω * η)) η := by
        intro η _
        have h1 : HasDerivAt (fun x : ℝ => 1 - 2 * (H : ℝ) * x) (0 - 2 * (H : ℝ) * 1) η :=
          (hasDerivAt_const η (1 : ℝ)).sub ((hasDerivAt_id η).const_mul (2 * (H : ℝ)))
        have h2 : HasDerivAt (fun x : ℝ => Real.sin (ω * x)) (Real.cos (ω * η) * (ω * 1)) η :=
          HasDerivAt.sin ((hasDerivAt_id η).const_mul ω)
        have h3 : HasDerivAt (fun x : ℝ => Real.cos (ω * x)) (-Real.sin (ω * η) * (ω * 1)) η :=
          HasDerivAt.cos ((hasDerivAt_id η).const_mul ω)
        have h4 := (((h1.mul h2).div_const ω).sub ((h3.const_mul (2 * (H : ℝ))).div_const (ω ^ 2))).const_mul (2 * (H : ℝ))
        convert h4 using 1
        field_simp [hω_ne]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous fun η : ℝ =>
        (2 * (H : ℝ) * (1 - 2 * (H : ℝ) * η)) * Real.cos (ω * η)).intervalIntegrable _ _)]
      have h1_sub : 1 - 2 * (H : ℝ) * (1 / (2 * (H : ℝ))) = 0 := by field_simp [hHpos.ne']; ring
      have hω_top : ω * (1 / (2 * (H : ℝ))) = 2 * α := by dsimp [ω, α]; field_simp [hHpos.ne']
      rw [h1_sub, hω_top]
      simp only [mul_zero, Real.sin_zero, Real.cos_zero, sub_zero, zero_mul, zero_div, zero_sub]
      rw [Real.cos_two_mul']
      have hω_eq : ω = 4 * (H : ℝ) * α := by dsimp [ω, α]; field_simp [hHpos.ne']; ring
      rw [hω_eq]
      field_simp [hHpos.ne', hα_ne]
      nlinarith [Real.sin_sq_add_cos_sq α]
    rw [hphi_eq]
    have hα_abs : |α| ≤ Real.pi / 2 := by
      dsimp [α]; rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (show (0 : ℝ) < 2 * (H : ℝ) by positivity)]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.pi_pos]
    have hsinc : 2 / Real.pi ≤ |Real.sin α / α| := by
      rw [abs_div, show |Real.sin α| = Real.sin |α| by
        rcases le_or_gt 0 α with h | h
        · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [Real.pi_pos, abs_of_nonneg h ▸ hα_abs]))]
        · have hnn : 0 ≤ Real.sin (-α) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos, abs_of_neg h ▸ hα_abs])
          rw [Real.sin_neg] at hnn
          rw [abs_of_neg h, Real.sin_neg, abs_of_nonpos (by linarith)]]
      have hα_pos : 0 < |α| := abs_pos.mpr hα_ne
      rw [div_le_div_iff₀ Real.pi_pos hα_pos]
      have hconc := Real.mul_le_sin (x := |α|) hα_pos.le hα_abs
      have hmul := mul_le_mul_of_nonneg_right hconc Real.pi_pos.le
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ Real.pi_ne_zero] at hmul
      exact hmul
    have hsq : (2 / Real.pi) ^ 2 ≤ (Real.sin α / α) ^ 2 := by
      rw [← sq_abs (Real.sin α / α)]
      exact pow_le_pow_left₀ (by positivity) hsinc 2
    have h4pi : (1 / 3 : ℝ) ≤ (2 / Real.pi) ^ 2 := by
      have hpi : Real.pi ≤ 3.2 := by linarith [Real.pi_lt_d2]
      rw [div_pow, le_div_iff₀ (sq_pos_of_pos Real.pi_pos)]
      nlinarith [Real.pi_pos]
    exact h4pi.trans hsq


end SingleN2sMain
