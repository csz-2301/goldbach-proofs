import Mathlib

namespace RichertNearDiagonalPrimePairsAux

open Finset

/-! ### Section 1: Elementary Real, Complex Exponential, and Harmonic Helpers -/

noncomputable def e (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * x)

lemma e_zero : e 0 = 1 := by
  simp [e]

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma e_sub (x y : ℝ) : e (x - y) = e x * (e y)⁻¹ := by
  simp only [e, Complex.ofReal_sub, mul_sub, Complex.exp_sub, div_eq_mul_inv]

lemma e_neg (x : ℝ) : e (-x) = (e x)⁻¹ := by
  simp only [e, Complex.ofReal_neg, mul_neg, Complex.exp_neg]

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  have h : (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e, h, Complex.norm_exp_ofReal_mul_I]

lemma star_e (x : ℝ) : star (e x) = e (-x) := by
  have h : (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have h2 : (2 * Real.pi * Complex.I * (-x : ℝ)) = -(((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [e, e, h, h2, Complex.star_def, ← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

lemma conj_e (x : ℝ) : (starRingEnd ℂ) (e x) = e (-x) :=
  star_e x

lemma e_eq_cos_add_sin_mul_I (x : ℝ) :
    e x = (Real.cos (2 * Real.pi * x) : ℂ) + (Real.sin (2 * Real.pi * x) : ℂ) * Complex.I := by
  have h : (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e, h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma re_e (x : ℝ) : (e x).re = Real.cos (2 * Real.pi * x) := by
  rw [e_eq_cos_add_sin_mul_I]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im]
  ring

lemma norm_e_sub_one_le (x : ℝ) : ‖e x - 1‖ ≤ 2 * Real.pi * |x| := by
  have hmul : e x - 1 = Complex.exp ((Real.pi * x : ℝ) * Complex.I) *
      (2 * Complex.I * Real.sin (Real.pi * x)) := by
    have h1 : e x = Complex.exp ((Real.pi * x : ℝ) * Complex.I) *
        Complex.exp ((Real.pi * x : ℝ) * Complex.I) := by
      rw [← Complex.exp_add, e]; congr 1; push_cast; ring
    have h2 : (1 : ℂ) = Complex.exp ((Real.pi * x : ℝ) * Complex.I) *
        Complex.exp (-((Real.pi * x : ℝ) * Complex.I)) := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [h1, h2, ← mul_sub]
    congr 1
    rw [Complex.exp_mul_I, ← neg_mul, Complex.exp_mul_I]
    simp [Complex.cos_neg, Complex.sin_neg]
    ring
  rw [hmul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul]
  simp only [Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hsin : |Real.sin (Real.pi * x)| ≤ |Real.pi * x| := Real.abs_sin_le_abs
  rw [abs_mul, abs_of_pos Real.pi_pos] at hsin
  linarith

lemma log_sub_log_le_inv (k : ℕ) (hk : 1 ≤ k) :
    Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ 1 / (k : ℝ) := by
  have hkpos : (0 : ℝ) < k := by positivity
  have h1 : ((k + 1 : ℕ) : ℝ) / (k : ℝ) = 1 + 1 / (k : ℝ) := by
    push_cast; field_simp
  rw [← Real.log_div (by positivity) hkpos.ne', h1]
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (k : ℝ) by positivity)
  linarith

lemma inv_le_log_sub_log (k : ℕ) (hk : 2 ≤ k) :
    1 / (k : ℝ) ≤ Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := by
  have hkpos : (0 : ℝ) < k := by positivity
  have hk1pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
    have h1 : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k - 1 by omega)
    linarith
  have h1 : ((k - 1 : ℕ) : ℝ) / (k : ℝ) = 1 - 1 / (k : ℝ) := by
    have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
    rw [this]; field_simp
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 - 1 / (k : ℝ) by
    rw [← h1]; positivity)
  rw [← h1, Real.log_div hk1pos.ne' hkpos.ne'] at h
  linarith

lemma log_le_harmonic (m : ℕ) (hm : 1 ≤ m) :
    Real.log ((m + 1 : ℕ) : ℝ) ≤ ∑ k ∈ Icc 1 m, (1 / (k : ℝ)) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      simp only [zero_add, Icc_self, sum_singleton, Nat.cast_one, div_one]
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by positivity)
      norm_num at this ⊢
      linarith
    · have hm1 : 1 ≤ m := by omega
      have hsplit : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hsplit, sum_insert (by simp)]
      have hstep := log_sub_log_le_inv (m + 1) (by omega)
      have hih := ih hm1
      linarith

lemma harmonic_le_one_add_log (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Icc 1 m, (1 / (k : ℝ)) ≤ 1 + Real.log (m : ℝ) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; simp
    · have hm1 : 1 ≤ m := by omega
      have hsplit : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hsplit, sum_insert (by simp)]
      have hstep := inv_le_log_sub_log (m + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hstep
      have hih := ih hm1
      linarith

lemma sum_inv_sqrt_le (m : ℕ) :
    ∑ k ∈ Icc 1 m, (1 / Real.sqrt (k : ℝ)) ≤ 2 * Real.sqrt (m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hsplit, sum_insert (by simp)]
    have hstep : 1 / Real.sqrt ((m + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) := by
      have hm1pos : (0 : ℝ) < Real.sqrt ((m + 1 : ℕ) : ℝ) := by positivity
      have hle : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)
      have hdiff : (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) *
          (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) = 1 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ (m : ℝ) by positivity),
          Real.sq_sqrt (show (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) by positivity),
          show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring]
      rw [div_le_iff₀ hm1pos]
      nlinarith
    linarith

lemma sum_inv_mul_sqrt_le_aux (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Icc 1 m, (1 / ((k : ℝ) * Real.sqrt (k : ℝ))) ≤ 3 - 2 / Real.sqrt (m : ℝ) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; norm_num
    · have hm1 : 1 ≤ m := by omega
      have hsplit : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hsplit, sum_insert (by simp)]
      have hih := ih hm1
      have hstep : 1 / (((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) ≤
          2 / Real.sqrt (m : ℝ) - 2 / Real.sqrt ((m + 1 : ℕ) : ℝ) := by
        have hmpos : (0 : ℝ) < Real.sqrt (m : ℝ) := by positivity
        have hm1pos : (0 : ℝ) < Real.sqrt ((m + 1 : ℕ) : ℝ) := by positivity
        have hle : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)
        have hsq1 : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 = ((m + 1 : ℕ) : ℝ) :=
          Real.sq_sqrt (by positivity)
        have hsq0 : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (by positivity)
        have hdiff : (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) *
            (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) = 1 := by
          have : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
          nlinarith
        rw [div_sub_div _ _ hmpos.ne' hm1pos.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) *
            (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) ≤
            2 * ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) := by
          nlinarith [mul_le_mul_of_nonneg_right hle hm1pos.le]
        have h2 : (2 * Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ) * 2) *
            (((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) *
            (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) =
            2 * ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) := by
          calc (2 * Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ) * 2) *
                (((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) *
                (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ))
              = 2 * ((Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) *
                  (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ))) *
                  (((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) := by ring
            _ = 2 * ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) := by rw [hdiff]; ring
        have hsumpos : (0 : ℝ) < Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) := by positivity
        nlinarith
      linarith

lemma sum_inv_mul_sqrt_le (m : ℕ) :
    ∑ k ∈ Icc 1 m, (1 / ((k : ℝ) * Real.sqrt (k : ℝ))) ≤ 3 := by
  by_cases hm : m = 0
  · subst hm; norm_num
  · have h := sum_inv_mul_sqrt_le_aux m (by omega)
    have hpos : (0 : ℝ) ≤ 2 / Real.sqrt (m : ℝ) := by positivity
    linarith

lemma sum_inv_Ioc_sub_log_two (A B : ℕ) (hA : 1 ≤ A) (h1 : 2 * A ≤ B) (h2 : B ≤ 2 * A + 1) :
    |∑ u ∈ Ioc A B, (1 / (u : ℝ)) - Real.log 2| ≤ 1 / (A : ℝ) := by
  have hApos : (0 : ℝ) < A := by positivity
  have hBpos : (0 : ℝ) < B := by
    have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
    linarith
  have hupper : ∑ u ∈ Ioc A B, (1 / (u : ℝ)) ≤ Real.log (B : ℝ) - Real.log (A : ℝ) := by
    have hle : ∀ u ∈ Ioc A B, (1 / (u : ℝ)) ≤ Real.log (u : ℝ) - Real.log ((u - 1 : ℕ) : ℝ) := by
      intro u hu
      rw [mem_Ioc] at hu
      exact inv_le_log_sub_log u (by omega)
    calc ∑ u ∈ Ioc A B, (1 / (u : ℝ))
        ≤ ∑ u ∈ Ioc A B, (Real.log (u : ℝ) - Real.log ((u - 1 : ℕ) : ℝ)) := sum_le_sum hle
      _ = Real.log (B : ℝ) - Real.log (A : ℝ) := by
        have hAB : A ≤ B := by omega
        clear h1 h2 hle hBpos
        induction B, hAB using Nat.le_induction with
        | base => simp
        | succ k hk ih =>
          have hsplit : Ioc A (k + 1) = insert (k + 1) (Ioc A k) := by
            ext x; simp only [mem_Ioc, mem_insert]; omega
          rw [hsplit, sum_insert (by simp), ih]
          simp only [Nat.add_sub_cancel]
          ring
  have hlower : Real.log ((B + 1 : ℕ) : ℝ) - Real.log ((A + 1 : ℕ) : ℝ) ≤
      ∑ u ∈ Ioc A B, (1 / (u : ℝ)) := by
    have hle : ∀ u ∈ Ioc A B, Real.log ((u + 1 : ℕ) : ℝ) - Real.log (u : ℝ) ≤ (1 / (u : ℝ)) := by
      intro u hu
      rw [mem_Ioc] at hu
      exact log_sub_log_le_inv u (by omega)
    calc Real.log ((B + 1 : ℕ) : ℝ) - Real.log ((A + 1 : ℕ) : ℝ)
        = ∑ u ∈ Ioc A B, (Real.log ((u + 1 : ℕ) : ℝ) - Real.log (u : ℝ)) := by
          have hAB : A ≤ B := by omega
          clear h1 h2 hle hBpos hupper
          induction B, hAB using Nat.le_induction with
          | base => simp
          | succ k hk ih =>
            have hsplit : Ioc A (k + 1) = insert (k + 1) (Ioc A k) := by
              ext x; simp only [mem_Ioc, mem_insert]; omega
            rw [hsplit, sum_insert (by simp), ← ih]
            ring
      _ ≤ ∑ u ∈ Ioc A B, (1 / (u : ℝ)) := sum_le_sum hle
  rw [abs_le]
  constructor
  · have hlog1 : Real.log 2 - (Real.log ((B + 1 : ℕ) : ℝ) - Real.log ((A + 1 : ℕ) : ℝ)) =
        Real.log ((2 * ((A + 1 : ℕ) : ℝ)) / ((B + 1 : ℕ) : ℝ)) := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
      ring
    have hrat : (2 * ((A + 1 : ℕ) : ℝ)) / ((B + 1 : ℕ) : ℝ) ≤ 1 + 1 / (A : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hBge : (2 * (A : ℝ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast h1
      push_cast
      have hfield : (1 + 1 / (A : ℝ)) * ((B : ℝ) + 1) =
          (B : ℝ) + 1 + ((B : ℝ) + 1) / (A : ℝ) := by ring
      rw [hfield]
      have h2 : (2 : ℝ) ≤ ((B : ℝ) + 1) / (A : ℝ) := by
        rw [le_div_iff₀ hApos]; linarith
      linarith
    have hlogle : Real.log ((2 * ((A + 1 : ℕ) : ℝ)) / ((B + 1 : ℕ) : ℝ)) ≤ 1 / (A : ℝ) := by
      calc Real.log ((2 * ((A + 1 : ℕ) : ℝ)) / ((B + 1 : ℕ) : ℝ))
          ≤ Real.log (1 + 1 / (A : ℝ)) := Real.log_le_log (by positivity) hrat
        _ ≤ (1 + 1 / (A : ℝ)) - 1 := Real.log_le_sub_one_of_pos (by positivity)
        _ = 1 / (A : ℝ) := by ring
    linarith
  · have hlog2 : (Real.log (B : ℝ) - Real.log (A : ℝ)) - Real.log 2 =
        Real.log ((B : ℝ) / (2 * (A : ℝ))) := by
      rw [Real.log_div hBpos.ne' (by positivity), Real.log_mul (by positivity) hApos.ne']
      ring
    have hrat : (B : ℝ) / (2 * (A : ℝ)) ≤ 1 + 1 / (A : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hBle : (B : ℝ) ≤ 2 * (A : ℝ) + 1 := by exact_mod_cast h2
      have : (1 + 1 / (A : ℝ)) * (2 * (A : ℝ)) = 2 * (A : ℝ) + 2 := by field_simp
      linarith
    have hlogle : Real.log ((B : ℝ) / (2 * (A : ℝ))) ≤ 1 / (A : ℝ) := by
      calc Real.log ((B : ℝ) / (2 * (A : ℝ)))
          ≤ Real.log (1 + 1 / (A : ℝ)) := Real.log_le_log (by positivity) hrat
        _ ≤ (1 + 1 / (A : ℝ)) - 1 := Real.log_le_sub_one_of_pos (by positivity)
        _ = 1 / (A : ℝ) := by ring
    linarith

/-! ### Section 2: Kusmin-Landau and Weyl-van der Corput Exponential Sum Bounds -/

noncomputable def cotCoeff (θ : ℝ) : ℂ :=
  (-1 / 2 : ℂ) - (Complex.I / 2) * ((Real.cos (Real.pi * θ) / Real.sin (Real.pi * θ) : ℝ) : ℂ)

lemma sin_pi_pos_and_ge {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1 / 2) :
    2 * θ ≤ Real.sin (Real.pi * θ) ∧ 0 < Real.sin (Real.pi * θ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hbound : 0 ≤ Real.pi * θ ∧ Real.pi * θ ≤ Real.pi / 2 := ⟨by positivity, by nlinarith⟩
  have hge := Real.mul_le_sin hbound.1 hbound.2
  have h2 : 2 / Real.pi * (Real.pi * θ) = 2 * θ := by field_simp [hpi.ne']
  rw [h2] at hge
  exact ⟨hge, by linarith⟩

lemma cotCoeff_mul_e_sub_one {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1 / 2) :
    cotCoeff θ * (e θ - 1) = 1 := by
  have hsin : Real.sin (Real.pi * θ) ≠ 0 := (sin_pi_pos_and_ge h0 h1).2.ne'
  have hcos2 : Real.cos (2 * Real.pi * θ) = 1 - 2 * Real.sin (Real.pi * θ) ^ 2 := by
    have : 2 * Real.pi * θ = 2 * (Real.pi * θ) := by ring
    rw [this, Real.cos_two_mul']
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * θ)]
  have hsin2 : Real.sin (2 * Real.pi * θ) = 2 * Real.sin (Real.pi * θ) * Real.cos (Real.pi * θ) := by
    have : 2 * Real.pi * θ = 2 * (Real.pi * θ) := by ring
    rw [this, Real.sin_two_mul]
  rw [cotCoeff, e_eq_cos_add_sin_mul_I, hcos2, hsin2]
  have hcs : (Real.sin (Real.pi * θ) : ℂ) ^ 2 + (Real.cos (Real.pi * θ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq (Real.pi * θ)
  have hsinC : (Real.sin (Real.pi * θ) : ℂ) ≠ 0 := by exact_mod_cast hsin
  set s : ℂ := (Real.sin (Real.pi * θ) : ℂ)
  set c : ℂ := (Real.cos (Real.pi * θ) : ℂ)
  have hdiv : ((Real.cos (Real.pi * θ) / Real.sin (Real.pi * θ) : ℝ) : ℂ) = c / s := by
    simp only [Complex.ofReal_div, s, c]
  have h1c : ((1 - 2 * Real.sin (Real.pi * θ) ^ 2 : ℝ) : ℂ) = 1 - 2 * s ^ 2 := by
    simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_pow, s]
  have h2c : ((2 * Real.sin (Real.pi * θ) * Real.cos (Real.pi * θ) : ℝ) : ℂ) = 2 * s * c := by
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, s, c]
  rw [hdiv, h1c, h2c]
  field_simp [hsinC]
  linear_combination 2 * s * hcs - 2 * s * c ^ 2 * Complex.I_sq

lemma norm_cotCoeff_le {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1 / 2) :
    ‖cotCoeff θ‖ ≤ 1 / (4 * θ) := by
  have ⟨hge, hsinpos⟩ := sin_pi_pos_and_ge h0 h1
  set t : ℝ := Real.cos (Real.pi * θ) / Real.sin (Real.pi * θ)
  have hsq : ‖cotCoeff θ‖ ^ 2 = 1 / (4 * Real.sin (Real.pi * θ) ^ 2) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : (cotCoeff θ).re = -1 / 2 := by
      change ((-1 / 2 : ℂ) - (Complex.I / 2) * (t : ℂ)).re = -1 / 2
      simp [Complex.sub_re, Complex.mul_re]
    have him : (cotCoeff θ).im = -t / 2 := by
      change ((-1 / 2 : ℂ) - (Complex.I / 2) * (t : ℂ)).im = -t / 2
      simp [Complex.sub_im, Complex.mul_im]
      ring
    rw [hre, him]
    dsimp [t]
    have hcs := Real.sin_sq_add_cos_sq (Real.pi * θ)
    field_simp [hsinpos.ne']
    nlinarith
  have hnorm : ‖cotCoeff θ‖ = 1 / (2 * Real.sin (Real.pi * θ)) := by
    have hnonneg : (0 : ℝ) ≤ 1 / (2 * Real.sin (Real.pi * θ)) := by positivity
    have hsq2 : (1 / (2 * Real.sin (Real.pi * θ))) ^ 2 = 1 / (4 * Real.sin (Real.pi * θ) ^ 2) := by
      ring
    nlinarith [norm_nonneg (cotCoeff θ)]
  rw [hnorm]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

lemma cot_anti {θ₁ θ₂ : ℝ} (h0 : 0 < θ₁) (hle : θ₁ ≤ θ₂) (h1 : θ₂ ≤ 1 / 2) :
    Real.cos (Real.pi * θ₂) / Real.sin (Real.pi * θ₂) ≤
      Real.cos (Real.pi * θ₁) / Real.sin (Real.pi * θ₁) := by
  have hs1 := (sin_pi_pos_and_ge h0 (hle.trans h1)).2
  have hs2 := (sin_pi_pos_and_ge (h0.trans_le hle) h1).2
  have hc1 : 0 ≤ Real.cos (Real.pi * θ₁) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hc2 : 0 ≤ Real.cos (Real.pi * θ₂) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hsin_le : Real.sin (Real.pi * θ₁) ≤ Real.sin (Real.pi * θ₂) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hcos_le : Real.cos (Real.pi * θ₂) ≤ Real.cos (Real.pi * θ₁) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  rw [div_le_div_iff₀ hs2 hs1]
  nlinarith

lemma norm_cotCoeff_sub {θ₁ θ₂ : ℝ} (h0 : 0 < θ₁) (hle : θ₁ ≤ θ₂) (h1 : θ₂ ≤ 1 / 2) :
    ‖cotCoeff θ₁ - cotCoeff θ₂‖ =
      (1 / 2) * (Real.cos (Real.pi * θ₁) / Real.sin (Real.pi * θ₁) -
        Real.cos (Real.pi * θ₂) / Real.sin (Real.pi * θ₂)) := by
  have hdiff : cotCoeff θ₁ - cotCoeff θ₂ =
      (-Complex.I / 2) * (((Real.cos (Real.pi * θ₁) / Real.sin (Real.pi * θ₁) -
        Real.cos (Real.pi * θ₂) / Real.sin (Real.pi * θ₂) : ℝ)) : ℂ) := by
    simp only [cotCoeff]; push_cast; ring
  rw [hdiff, norm_mul, norm_div, norm_neg, Complex.norm_I, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (cot_anti h0 hle h1))]

lemma sum_by_parts_range (c a : ℕ → ℂ) (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ range m, c k * (a (k + 1) - a k) =
      c (m - 1) * a m - c 0 * a 0 - ∑ k ∈ range (m - 1), (c (k + 1) - c k) * a (k + 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; simp; ring
    · have hm1 : 1 ≤ m := by omega
      rw [sum_range_succ, ih hm1]
      have hsub : m + 1 - 1 = m := by omega
      have hrange : range m = insert (m - 1) (range (m - 1)) := by
        ext x; simp only [mem_range, mem_insert]; omega
      rw [hsub, hrange, sum_insert (by simp)]
      have hm_eq : m - 1 + 1 = m := by omega
      rw [hm_eq]
      ring

lemma kusmin_landau (φ : ℕ → ℝ) (M : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hlo : ∀ k, k + 1 < M → δ ≤ φ (k + 1) - φ k)
    (hhi : ∀ k, k + 1 < M → φ (k + 1) - φ k ≤ 1 / 2)
    (hanti : ∀ k, k + 2 < M → φ (k + 2) - φ (k + 1) ≤ φ (k + 1) - φ k) :
    ‖∑ k ∈ range M, e (φ k)‖ ≤ 2 / δ := by
  by_cases hM : M ≤ 1
  · interval_cases M
    · simp; positivity
    · simp only [range_one, sum_singleton, norm_e]
      rw [le_div_iff₀ hδ0]; linarith
  · have hM2 : 2 ≤ M := by omega
    have hsplit : ∑ k ∈ range M, e (φ k) =
        (∑ k ∈ range (M - 1), e (φ k)) + e (φ (M - 1)) := by
      have : M = (M - 1) + 1 := by omega
      conv_lhs => rw [this, sum_range_succ]
    rw [hsplit]
    let Δ : ℕ → ℝ := fun k => φ (k + 1) - φ k
    let c : ℕ → ℂ := fun k => cotCoeff (Δ k)
    have hrewrite : ∑ k ∈ range (M - 1), e (φ k) =
        ∑ k ∈ range (M - 1), c k * (e (φ (k + 1)) - e (φ k)) := by
      refine sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      have hk1 : k + 1 < M := by omega
      have hfac : e (φ (k + 1)) - e (φ k) = e (φ k) * (e (Δ k) - 1) := by
        rw [mul_sub, mul_one, ← e_add]; congr 2; dsimp [Δ]; ring
      rw [hfac, ← mul_assoc, mul_comm (c k), mul_assoc,
        cotCoeff_mul_e_sub_one (lt_of_lt_of_le hδ0 (hlo k hk1)) (hhi k hk1), mul_one]
    have hsbp := sum_by_parts_range c (fun k => e (φ k)) (M - 1) (by omega)
    have hmain : ‖∑ k ∈ range (M - 1), e (φ k)‖ ≤ 3 / (4 * δ) := by
      rw [hrewrite, hsbp]
      have h1 : ‖c (M - 1 - 1) * e (φ (M - 1))‖ ≤ 1 / (4 * δ) := by
        rw [norm_mul, norm_e, mul_one]
        have hk1 : M - 1 - 1 + 1 < M := by omega
        calc ‖c (M - 1 - 1)‖
            ≤ 1 / (4 * Δ (M - 1 - 1)) :=
              norm_cotCoeff_le (lt_of_lt_of_le hδ0 (hlo _ hk1)) (hhi _ hk1)
          _ ≤ 1 / (4 * δ) := one_div_le_one_div_of_le (by positivity) (by linarith [hlo _ hk1])
      have h2 : ‖c 0 * e (φ 0)‖ ≤ 1 / (4 * δ) := by
        rw [norm_mul, norm_e, mul_one]
        have hk1 : 0 + 1 < M := by omega
        calc ‖c 0‖
            ≤ 1 / (4 * Δ 0) :=
              norm_cotCoeff_le (lt_of_lt_of_le hδ0 (hlo 0 hk1)) (hhi 0 hk1)
          _ ≤ 1 / (4 * δ) := one_div_le_one_div_of_le (by positivity) (by linarith [hlo 0 hk1])
      have h3 : ‖∑ k ∈ range (M - 1 - 1), (c (k + 1) - c k) * e (φ (k + 1))‖ ≤ 1 / (4 * δ) := by
        let cotv : ℕ → ℝ := fun k => Real.cos (Real.pi * Δ k) / Real.sin (Real.pi * Δ k)
        calc ‖∑ k ∈ range (M - 1 - 1), (c (k + 1) - c k) * e (φ (k + 1))‖
            ≤ ∑ k ∈ range (M - 1 - 1), ‖(c (k + 1) - c k) * e (φ (k + 1))‖ := norm_sum_le _ _
          _ = ∑ k ∈ range (M - 1 - 1), (1 / 2) * (cotv (k + 1) - cotv k) := by
              refine sum_congr rfl fun k hk => ?_
              rw [mem_range] at hk
              rw [norm_mul, norm_e, mul_one]
              exact norm_cotCoeff_sub (lt_of_lt_of_le hδ0 (hlo (k + 1) (by omega)))
                (hanti k (by omega)) (hhi k (by omega))
          _ = (1 / 2) * ∑ k ∈ range (M - 1 - 1), (cotv (k + 1) - cotv k) := by rw [← mul_sum]
          _ = (1 / 2) * (cotv (M - 1 - 1) - cotv 0) := by rw [sum_range_sub]
          _ ≤ (1 / 2) * cotv (M - 1 - 1) := by
              have h0_nn : 0 ≤ cotv 0 := by
                have hk1 : 0 + 1 < M := by omega
                have hs := (sin_pi_pos_and_ge (lt_of_lt_of_le hδ0 (hlo 0 hk1)) (hhi 0 hk1)).2
                have hc : 0 ≤ Real.cos (Real.pi * Δ 0) :=
                  Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos, hlo 0 hk1],
                    by nlinarith [Real.pi_pos, hhi 0 hk1]⟩
                exact div_nonneg hc hs.le
              linarith
          _ ≤ 1 / (4 * δ) := by
              have hk1 : M - 1 - 1 + 1 < M := by omega
              have hge := (sin_pi_pos_and_ge (lt_of_lt_of_le hδ0 (hlo _ hk1)) (hhi _ hk1)).1
              have hspos := (sin_pi_pos_and_ge (lt_of_lt_of_le hδ0 (hlo _ hk1)) (hhi _ hk1)).2
              have hcos_le : Real.cos (Real.pi * Δ (M - 1 - 1)) ≤ 1 := Real.cos_le_one _
              have hcot : cotv (M - 1 - 1) ≤ 1 / (2 * δ) := by
                dsimp [cotv]
                rw [div_le_div_iff₀ hspos (by positivity)]
                nlinarith [hlo (M - 1 - 1) hk1]
              have hhalf : (1 / 2 : ℝ) * (1 / (2 * δ)) = 1 / (4 * δ) := by ring
              linarith
      calc ‖c (M - 1 - 1) * e (φ (M - 1)) - c 0 * e (φ 0) -
              ∑ k ∈ range (M - 1 - 1), (c (k + 1) - c k) * e (φ (k + 1))‖
          ≤ ‖c (M - 1 - 1) * e (φ (M - 1)) - c 0 * e (φ 0)‖ +
              ‖∑ k ∈ range (M - 1 - 1), (c (k + 1) - c k) * e (φ (k + 1))‖ := norm_sub_le _ _
        _ ≤ ‖c (M - 1 - 1) * e (φ (M - 1))‖ + ‖c 0 * e (φ 0)‖ +
              ‖∑ k ∈ range (M - 1 - 1), (c (k + 1) - c k) * e (φ (k + 1))‖ := by
              linarith [norm_sub_le (c (M - 1 - 1) * e (φ (M - 1))) (c 0 * e (φ 0))]
        _ ≤ 1 / (4 * δ) + 1 / (4 * δ) + 1 / (4 * δ) := by linarith
        _ = 3 / (4 * δ) := by ring
    have hlast : ‖e (φ (M - 1))‖ = 1 := norm_e _
    have h1le : (1 : ℝ) ≤ 1 / (2 * δ) := by rw [le_div_iff₀ (by positivity)]; linarith
    have htri := norm_add_le (∑ k ∈ range (M - 1), e (φ k)) (e (φ (M - 1)))
    have hcomb : 3 / (4 * δ) + 1 / (2 * δ) ≤ 2 / δ := by
      have : 3 / (4 * δ) + 1 / (2 * δ) = 5 / (4 * δ) := by ring
      rw [this, div_le_div_iff₀ (by positivity) hδ0]
      linarith
    linarith

lemma wvc_pair_sum_eq (f : ℕ → ℝ) (L H r₁ r₂ : ℕ) (hr₁ : r₁ < H) (hr₂ : r₂ < H) (hlt : r₂ < r₁) :
    let w : ℕ → ℂ := fun k => if H ≤ k ∧ k < H + L then e (f (k - H)) else 0
    ∑ m ∈ range (L + H), w (m + r₁) * star (w (m + r₂)) =
      ∑ k ∈ range (L - (r₁ - r₂)), e (f (k + (r₁ - r₂)) - f k) := by
  intro w
  have hfilt : ∑ m ∈ range (L + H), w (m + r₁) * star (w (m + r₂)) =
      ∑ m ∈ (range (L + H)).filter (fun m => H ≤ m + r₂ ∧ m + r₁ < H + L),
        e (f (m + r₁ - H) - f (m + r₂ - H)) := by
    rw [sum_filter]
    refine sum_congr rfl fun m _ => ?_
    dsimp only [w]
    by_cases hcond : H ≤ m + r₂ ∧ m + r₁ < H + L
    · have h1 : H ≤ m + r₁ ∧ m + r₁ < H + L := ⟨by omega, hcond.2⟩
      have h2 : H ≤ m + r₂ ∧ m + r₂ < H + L := ⟨hcond.1, by omega⟩
      simp only [hcond, h1, h2, and_self, ↓reduceIte]
      rw [star_e, ← e_add, ← sub_eq_add_neg]
    · simp only [hcond, ↓reduceIte]
      by_cases h1 : H ≤ m + r₁ ∧ m + r₁ < H + L
      · have h2 : ¬(H ≤ m + r₂ ∧ m + r₂ < H + L) := fun h => hcond ⟨h.1, h1.2⟩
        simp only [h1, h2, ↓reduceIte, star_zero, mul_zero]
      · simp only [h1, ↓reduceIte, zero_mul]
  rw [hfilt]
  refine sum_nbij' (fun m => m + r₂ - H) (fun k => k + H - r₂) ?_ ?_ ?_ ?_ ?_
  · intro m hm; simp only [mem_filter, mem_range] at hm ⊢; omega
  · intro k hk; simp only [mem_filter, mem_range] at hk ⊢; omega
  · intro m hm; simp only [mem_filter, mem_range] at hm; omega
  · intro k hk; simp only [mem_range] at hk; omega
  · intro m hm
    simp only [mem_filter, mem_range] at hm
    congr 2; congr 1; omega

lemma wvc_diag_re_eq (f : ℕ → ℝ) (L H r₁ : ℕ) (hr₁ : r₁ < H) :
    let w : ℕ → ℂ := fun k => if H ≤ k ∧ k < H + L then e (f (k - H)) else 0
    (∑ m ∈ range (L + H), w (m + r₁) * star (w (m + r₁))).re = (L : ℝ) := by
  intro w
  have hterm : ∀ m, (w (m + r₁) * star (w (m + r₁))).re =
      if H ≤ m + r₁ ∧ m + r₁ < H + L then (1 : ℝ) else 0 := by
    intro m
    dsimp only [w]
    split_ifs with h
    · rw [star_e, ← e_add, add_neg_cancel, e_zero]; simp
    · simp
  rw [Complex.re_sum]
  simp_rw [hterm, ← sum_filter]
  have hcard : ((range (L + H)).filter (fun m => H ≤ m + r₁ ∧ m + r₁ < H + L)).card =
      (range L).card := by
    refine card_nbij' (fun m => m + r₁ - H) (fun k => k + H - r₁) ?_ ?_ ?_ ?_
    · intro m hm; simp only [mem_coe, mem_filter, mem_range] at hm ⊢; omega
    · intro k hk; simp only [mem_coe, mem_filter, mem_range] at hk ⊢; omega
    · intro m hm; simp only [mem_coe, mem_filter, mem_range] at hm; dsimp only; omega
    · intro k hk; simp only [mem_coe, mem_range] at hk; dsimp only; omega
  rw [sum_const, nsmul_eq_mul, mul_one, hcard, card_range]

lemma weyl_van_der_corput (f : ℕ → ℝ) (L H : ℕ) (hH1 : 1 ≤ H) :
    ‖∑ k ∈ range L, e (f k)‖ ^ 2 ≤
      ((L : ℝ) + H) * ((L : ℝ) / H +
        (2 / (H : ℝ)) * ∑ r ∈ Ico 1 H, ‖∑ k ∈ range (L - r), e (f (k + r) - f k)‖) := by
  let w : ℕ → ℂ := fun k => if H ≤ k ∧ k < H + L then e (f (k - H)) else 0
  have hshift : ∀ r ∈ range H, ∑ m ∈ range (L + H), w (m + r) = ∑ k ∈ range L, e (f k) := by
    intro r hr
    rw [mem_range] at hr
    have hfilt : ∑ m ∈ range (L + H), w (m + r) =
        ∑ m ∈ (range (L + H)).filter (fun m => H ≤ m + r ∧ m + r < H + L), e (f (m + r - H)) := by
      rw [sum_filter]
    rw [hfilt]
    refine sum_nbij' (fun m => m + r - H) (fun k => k + H - r) ?_ ?_ ?_ ?_ ?_
    · intro m hm; simp only [mem_filter, mem_range] at hm ⊢; omega
    · intro k hk; simp only [mem_filter, mem_range] at hk ⊢; omega
    · intro m hm; simp only [mem_filter, mem_range] at hm; omega
    · intro k hk; simp only [mem_range] at hk; omega
    · intro m _; rfl
  have hHS : (H : ℂ) * (∑ k ∈ range L, e (f k)) =
      ∑ m ∈ range (L + H), ∑ r ∈ range H, w (m + r) := by
    rw [sum_comm]
    calc (H : ℂ) * (∑ k ∈ range L, e (f k))
        = ∑ _r ∈ range H, ∑ k ∈ range L, e (f k) := by simp
      _ = ∑ r ∈ range H, ∑ m ∈ range (L + H), w (m + r) :=
          sum_congr rfl fun r hr => (hshift r hr).symm
  have hCS : ((H : ℝ) * ‖∑ k ∈ range L, e (f k)‖) ^ 2 ≤
      ((L : ℝ) + H) * ∑ m ∈ range (L + H), ‖∑ r ∈ range H, w (m + r)‖ ^ 2 := by
    have hnorm : (H : ℝ) * ‖∑ k ∈ range L, e (f k)‖ ≤
        ∑ m ∈ range (L + H), ‖∑ r ∈ range H, w (m + r)‖ := by
      have h1 : ‖(H : ℂ) * (∑ k ∈ range L, e (f k))‖ = (H : ℝ) * ‖∑ k ∈ range L, e (f k)‖ := by
        rw [norm_mul, Complex.norm_natCast]
      rw [← h1, hHS]
      exact norm_sum_le _ _
    have hsq1 : ((H : ℝ) * ‖∑ k ∈ range L, e (f k)‖) ^ 2 ≤
        (∑ m ∈ range (L + H), ‖∑ r ∈ range H, w (m + r)‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hnorm 2
    have hsq2 := sq_sum_le_card_mul_sum_sq (s := range (L + H))
      (f := fun m => ‖∑ r ∈ range H, w (m + r)‖)
    simp only [card_range, Nat.cast_add] at hsq2
    exact hsq1.trans hsq2
  have hexpand : ∑ m ∈ range (L + H), ‖∑ r ∈ range H, w (m + r)‖ ^ 2 =
      ∑ r₁ ∈ range H, ∑ r₂ ∈ range H,
        (∑ m ∈ range (L + H), w (m + r₁) * star (w (m + r₂))).re := by
    have hpt : ∀ m, ‖∑ r ∈ range H, w (m + r)‖ ^ 2 =
        ∑ r₁ ∈ range H, ∑ r₂ ∈ range H, (w (m + r₁) * star (w (m + r₂))).re := by
      intro m
      set z : ℂ := ∑ r ∈ range H, w (m + r)
      have hz : ‖z‖ ^ 2 = (z * star z).re := by
        rw [Complex.sq_norm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      rw [hz]
      dsimp only [z]
      rw [star_sum, sum_mul_sum, Complex.re_sum]
      refine sum_congr rfl fun r₁ _ => ?_
      rw [Complex.re_sum]
    simp_rw [hpt]
    rw [sum_comm]
    refine sum_congr rfl fun r₁ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun r₂ _ => ?_
    rw [Complex.re_sum]
  have hpair : ∀ r₁ ∈ range H, ∀ r₂ ∈ range H,
      (∑ m ∈ range (L + H), w (m + r₁) * star (w (m + r₂))).re ≤
        if r₁ = r₂ then (L : ℝ)
        else if r₂ < r₁ then ‖∑ k ∈ range (L - (r₁ - r₂)), e (f (k + (r₁ - r₂)) - f k)‖
        else ‖∑ k ∈ range (L - (r₂ - r₁)), e (f (k + (r₂ - r₁)) - f k)‖ := by
    intro r₁ hr₁ r₂ hr₂
    rw [mem_range] at hr₁ hr₂
    split_ifs with heq hlt
    · subst heq
      exact le_of_eq (wvc_diag_re_eq f L H r₁ hr₁)
    · rw [wvc_pair_sum_eq f L H r₁ r₂ hr₁ hr₂ hlt]
      exact Complex.re_le_norm _
    · have hgt : r₁ < r₂ := by omega
      have hconj : (∑ m ∈ range (L + H), w (m + r₁) * star (w (m + r₂))).re =
          (∑ m ∈ range (L + H), w (m + r₂) * star (w (m + r₁))).re := by
        have : star (∑ m ∈ range (L + H), w (m + r₁) * star (w (m + r₂))) =
            ∑ m ∈ range (L + H), w (m + r₂) * star (w (m + r₁)) := by
          rw [star_sum]
          refine sum_congr rfl fun m _ => ?_
          rw [star_mul, star_star]
        rw [← this, Complex.star_def, Complex.conj_re]
      rw [hconj, wvc_pair_sum_eq f L H r₂ r₁ hr₂ hr₁ hgt]
      exact Complex.re_le_norm _
  have hsum_bound : ∑ m ∈ range (L + H), ‖∑ r ∈ range H, w (m + r)‖ ^ 2 ≤
      (H : ℝ) * L + 2 * (H : ℝ) * ∑ r ∈ Ico 1 H, ‖∑ k ∈ range (L - r), e (f (k + r) - f k)‖ := by
    rw [hexpand]
    let g : ℕ → ℝ := fun r => ‖∑ k ∈ range (L - r), e (f (k + r) - f k)‖
    calc ∑ r₁ ∈ range H, ∑ r₂ ∈ range H, (∑ m ∈ range (L + H), w (m + r₁) * star (w (m + r₂))).re
        ≤ ∑ r₁ ∈ range H, ∑ r₂ ∈ range H,
            (if r₁ = r₂ then (L : ℝ) else if r₂ < r₁ then g (r₁ - r₂) else g (r₂ - r₁)) := by
          refine sum_le_sum fun r₁ hr₁ => sum_le_sum fun r₂ hr₂ => hpair r₁ hr₁ r₂ hr₂
      _ = ∑ r₁ ∈ range H, ((L : ℝ) +
            (∑ r₂ ∈ range r₁, g (r₁ - r₂)) + ∑ r₂ ∈ Ico (r₁ + 1) H, g (r₂ - r₁)) := by
          refine sum_congr rfl fun r₁ hr₁ => ?_
          rw [mem_range] at hr₁
          have hpart : range H = range r₁ ∪ ({r₁} ∪ Ico (r₁ + 1) H) := by
            ext x; simp only [mem_range, mem_union, mem_singleton, mem_Ico]; omega
          rw [hpart, sum_union, sum_union]
          · simp only [sum_singleton, ↓reduceIte]
            have h1 : ∑ r₂ ∈ range r₁, (if r₁ = r₂ then (L : ℝ) else if r₂ < r₁ then g (r₁ - r₂) else g (r₂ - r₁)) =
                ∑ r₂ ∈ range r₁, g (r₁ - r₂) := by
              refine sum_congr rfl fun r₂ hr₂ => ?_
              rw [mem_range] at hr₂; simp [Nat.ne_of_gt hr₂, hr₂]
            have h2 : ∑ r₂ ∈ Ico (r₁ + 1) H, (if r₁ = r₂ then (L : ℝ) else if r₂ < r₁ then g (r₁ - r₂) else g (r₂ - r₁)) =
                ∑ r₂ ∈ Ico (r₁ + 1) H, g (r₂ - r₁) := by
              refine sum_congr rfl fun r₂ hr₂ => ?_
              rw [mem_Ico] at hr₂
              have hne : r₁ ≠ r₂ := by omega
              have hnl : ¬ r₂ < r₁ := by omega
              simp [hne, hnl]
            rw [h1, h2]; ring
          · rw [disjoint_singleton_left, mem_Ico]; omega
          · rw [disjoint_left]; intro x hx; simp only [mem_range, mem_union, mem_singleton, mem_Ico] at hx ⊢; omega
      _ ≤ ∑ _r₁ ∈ range H, ((L : ℝ) + 2 * ∑ r ∈ Ico 1 H, g r) := by
          refine sum_le_sum fun r₁ hr₁ => ?_
          rw [mem_range] at hr₁
          have hle1 : ∑ r₂ ∈ range r₁, g (r₁ - r₂) ≤ ∑ r ∈ Ico 1 H, g r := by
            have heq : ∑ r₂ ∈ range r₁, g (r₁ - r₂) = ∑ r ∈ Ico 1 (r₁ + 1), g r := by
              refine sum_nbij' (fun r₂ => r₁ - r₂) (fun r => r₁ - r) ?_ ?_ ?_ ?_ ?_
              · intro r₂ hr₂; rw [mem_range] at hr₂; rw [mem_Ico]; omega
              · intro r hr; rw [mem_Ico] at hr; rw [mem_range]; omega
              · intro r₂ hr₂; rw [mem_range] at hr₂; omega
              · intro r hr; rw [mem_Ico] at hr; omega
              · intro _ _; rfl
            rw [heq]
            exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right (by omega))
              (fun _ _ _ => norm_nonneg _)
          have hle2 : ∑ r₂ ∈ Ico (r₁ + 1) H, g (r₂ - r₁) ≤ ∑ r ∈ Ico 1 H, g r := by
            have heq : ∑ r₂ ∈ Ico (r₁ + 1) H, g (r₂ - r₁) = ∑ r ∈ Ico 1 (H - r₁), g r := by
              refine sum_nbij' (fun r₂ => r₂ - r₁) (fun r => r + r₁) ?_ ?_ ?_ ?_ ?_
              · intro r₂ hr₂; rw [mem_Ico] at hr₂ ⊢; omega
              · intro r hr; rw [mem_Ico] at hr ⊢; omega
              · intro r₂ hr₂; rw [mem_Ico] at hr₂; omega
              · intro r hr; rw [mem_Ico] at hr; omega
              · intro _ _; rfl
            rw [heq]
            exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right (by omega))
              (fun _ _ _ => norm_nonneg _)
          linarith
      _ = (H : ℝ) * L + 2 * (H : ℝ) * ∑ r ∈ Ico 1 H, g r := by
          simp only [sum_const, card_range, nsmul_eq_mul]; ring
  have hHpos : (0 : ℝ) < H := by positivity
  have hdiv : ((H : ℝ) ^ 2) * ‖∑ k ∈ range L, e (f k)‖ ^ 2 ≤
      ((L : ℝ) + H) * ((H : ℝ) * L +
        2 * (H : ℝ) * ∑ r ∈ Ico 1 H, ‖∑ k ∈ range (L - r), e (f (k + r) - f k)‖) := by
    have hmul : ((H : ℝ) * ‖∑ k ∈ range L, e (f k)‖) ^ 2 =
        ((H : ℝ) ^ 2) * ‖∑ k ∈ range L, e (f k)‖ ^ 2 := by ring
    rw [← hmul]
    exact hCS.trans (mul_le_mul_of_nonneg_left hsum_bound (by positivity))
  have hfinal : ‖∑ k ∈ range L, e (f k)‖ ^ 2 ≤
      (((L : ℝ) + H) * ((H : ℝ) * L +
        2 * (H : ℝ) * ∑ r ∈ Ico 1 H, ‖∑ k ∈ range (L - r), e (f (k + r) - f k)‖)) / ((H : ℝ) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  calc ‖∑ k ∈ range L, e (f k)‖ ^ 2
      ≤ (((L : ℝ) + H) * ((H : ℝ) * L +
          2 * (H : ℝ) * ∑ r ∈ Ico 1 H, ‖∑ k ∈ range (L - r), e (f (k + r) - f k)‖)) / ((H : ℝ) ^ 2) := hfinal
    _ = ((L : ℝ) + H) * ((L : ℝ) / H +
          (2 / (H : ℝ)) * ∑ r ∈ Ico 1 H, ‖∑ k ∈ range (L - r), e (f (k + r) - f k)‖) := by
        field_simp [hHpos.ne']

lemma inv_pair_diff_anti (u r : ℝ) (hu : 1 ≤ u) (hr : 1 ≤ r) :
    (1 / ((u + 1) * (u + 1 + r)) - 1 / ((u + 2) * (u + 2 + r))) ≤
      (1 / (u * (u + r)) - 1 / ((u + 1) * (u + 1 + r))) := by
  have h1 : 0 < u * (u + r) := by positivity
  have h2 : 0 < (u + 1) * (u + 1 + r) := by positivity
  have h3 : 0 < (u + 2) * (u + 2 + r) := by positivity
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  have hlhs : 2 / ((u + 1) * (u + 1 + r)) =
      1 / ((u + 1) * (u + 1 + r)) + 1 / ((u + 1) * (u + 1 + r)) := by ring
  rw [sub_le_iff_le_add]
  have goal_eq : 1 / ((u + 1) * (u + 1 + r)) + 1 / ((u + 1) * (u + 1 + r)) ≤
      1 / (u * (u + r)) + 1 / ((u + 2) * (u + 2 + r)) := by
    rw [← hlhs, div_add_div _ _ h1.ne' h3.ne', div_le_div_iff₀ h2 (by positivity)]
    nlinarith
  linarith

lemma inv_pair_diff_eq (u r : ℝ) (hu : 0 < u) (hr : 0 ≤ r) :
    1 / (u * (u + r)) - 1 / ((u + 1) * (u + 1 + r)) =
      (2 * u + r + 1) / (u * (u + r) * (u + 1) * (u + 1 + r)) := by
  have h1 : u ≠ 0 := hu.ne'
  have h2 : u + r ≠ 0 := by linarith
  have h3 : u + 1 ≠ 0 := by linarith
  have h4 : u + 1 + r ≠ 0 := by linarith
  field_simp [h1, h2, h3, h4]
  ring

lemma inv_pair_diff_bounds (u r A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hB2A : B ≤ 2 * A + 1) (hB3A : B ≤ 3 * A) (hr : 0 ≤ r) (huA : A ≤ u) (hurB : u + 1 + r ≤ B) :
    1 / (2 * B ^ 3) ≤ 1 / (u * (u + r)) - 1 / ((u + 1) * (u + 1 + r)) ∧
      1 / (u * (u + r)) - 1 / ((u + 1) * (u + 1 + r)) ≤ 6 / A ^ 3 := by
  have hu : 0 < u := lt_of_lt_of_le hA huA
  rw [inv_pair_diff_eq u r hu hr]
  have hden_pos : 0 < u * (u + r) * (u + 1) * (u + 1 + r) := by positivity
  constructor
  · have hden_le : u * (u + r) * (u + 1) * (u + 1 + r) ≤ B ^ 4 := by
      have p1 : u * (u + r) ≤ B * B :=
        mul_le_mul (by linarith) (by linarith) (by positivity) hB.le
      have p2 : (u + 1) * (u + 1 + r) ≤ B * B :=
        mul_le_mul (by linarith) hurB (by positivity) hB.le
      calc u * (u + r) * (u + 1) * (u + 1 + r)
          = (u * (u + r)) * ((u + 1) * (u + 1 + r)) := by ring
        _ ≤ (B * B) * (B * B) := mul_le_mul p1 p2 (by positivity) (by positivity)
        _ = B ^ 4 := by ring
    have hnum_ge : B / 2 ≤ 2 * u + r + 1 := by linarith
    rw [div_le_div_iff₀ (by positivity) hden_pos]
    calc 1 * (u * (u + r) * (u + 1) * (u + 1 + r))
        ≤ B ^ 4 := by linarith
      _ = (B / 2) * (2 * B ^ 3) := by ring
      _ ≤ (2 * u + r + 1) * (2 * B ^ 3) :=
          mul_le_mul_of_nonneg_right hnum_ge (by positivity)
  · have hden_ge : A ^ 4 ≤ u * (u + r) * (u + 1) * (u + 1 + r) := by
      have p1 : A * A ≤ u * (u + r) :=
        mul_le_mul huA (by linarith) hA.le (by positivity)
      have p2 : A * A ≤ (u + 1) * (u + 1 + r) :=
        mul_le_mul (by linarith) (by linarith) hA.le (by positivity)
      calc A ^ 4 = (A * A) * (A * A) := by ring
        _ ≤ (u * (u + r)) * ((u + 1) * (u + 1 + r)) :=
            mul_le_mul p1 p2 (by positivity) (by positivity)
        _ = u * (u + r) * (u + 1) * (u + 1 + r) := by ring
    have hnum_le : 2 * u + r + 1 ≤ 6 * A := by linarith
    rw [div_le_div_iff₀ hden_pos (by positivity)]
    calc (2 * u + r + 1) * A ^ 3
        ≤ (6 * A) * A ^ 3 := mul_le_mul_of_nonneg_right hnum_le (by positivity)
      _ = 6 * A ^ 4 := by ring
      _ ≤ 6 * (u * (u + r) * (u + 1) * (u + 1 + r)) :=
          mul_le_mul_of_nonneg_left hden_ge (by norm_num)

lemma hyperbola_inner_bound (n D₁ D₂ h A B r H : ℕ) (Y : ℝ)
    (hn : 3 ≤ n) (hD₁ : 1 ≤ D₁) (hD₂ : 1 ≤ D₂) (hh : 1 ≤ h)
    (hA : 16 ≤ A) (hAB1 : 2 * A ≤ B) (hAB2 : B ≤ 2 * A + 1)
    (hAlo : (n : ℝ) / (4 * D₁) ≤ A) (hBhi : (B : ℝ) ≤ (n : ℝ) / D₁)
    (hYlo : (n : ℝ) ^ 2 / (D₁ * D₂) ≤ Y) (hYhi : Y ≤ 2 * (n : ℝ) ^ 2 / (D₁ * D₂))
    (hr1 : 1 ≤ r) (hrH : r < H)
    (hHhi : (H : ℝ) ≤ 1 / (1536 * ((h : ℝ) * (D₁ : ℝ) ^ 2 / ((n : ℝ) * D₂)))) :
    let f : ℕ → ℝ := fun k => (h : ℝ) * Y / ((A + 1 + k : ℕ) : ℝ)
    ‖∑ k ∈ range (B - A - r), e (f (k + r) - f k)‖ ≤
      4 / ((r : ℝ) * ((h : ℝ) * (D₁ : ℝ) ^ 2 / ((n : ℝ) * D₂))) := by
  intro f
  set Lam : ℝ := (h : ℝ) * (D₁ : ℝ) ^ 2 / ((n : ℝ) * D₂)
  have hLam_pos : 0 < Lam := by positivity
  have hYpos : 0 < Y := lt_of_lt_of_le (by positivity) hYlo
  have hApos : (0 : ℝ) < A := by positivity
  have hBpos : (0 : ℝ) < B := by
    have : (1 : ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
    linarith
  have hB2A : (B : ℝ) ≤ 2 * (A : ℝ) + 1 := by exact_mod_cast hAB2
  have hB3A : (B : ℝ) ≤ 3 * (A : ℝ) := by exact_mod_cast (show B ≤ 3 * A by omega)
  let φ : ℕ → ℝ := fun k => f (k + r) - f k
  have hδ0 : 0 < ((r : ℝ) / 2) * Lam := by positivity
  have hHlam : (H : ℝ) * Lam ≤ 1 / 1536 := by
    rw [le_div_iff₀ (by positivity)] at hHhi
    linarith
  have hrHle : (r : ℝ) ≤ (H : ℝ) := by exact_mod_cast hrH.le
  have hδ1 : ((r : ℝ) / 2) * Lam ≤ 1 / 2 := by nlinarith
  have hΔeq : ∀ k, φ (k + 1) - φ k =
      (h : ℝ) * Y * (r : ℝ) *
        (1 / (((A + 1 + k : ℕ) : ℝ) * (((A + 1 + k : ℕ) : ℝ) + (r : ℝ))) -
         1 / ((((A + 1 + k : ℕ) : ℝ) + 1) * ((((A + 1 + k : ℕ) : ℝ) + 1) + (r : ℝ)))) := by
    intro k
    dsimp only [φ, f]
    set u : ℝ := ((A + 1 + k : ℕ) : ℝ)
    have hu : 0 < u := by dsimp [u]; positivity
    have ha1 : ((A + 1 + (k + r) : ℕ) : ℝ) = u + r := by dsimp [u]; push_cast; ring
    have ha2 : ((A + 1 + (k + 1) : ℕ) : ℝ) = u + 1 := by dsimp [u]; push_cast; ring
    have ha3 : ((A + 1 + (k + 1 + r) : ℕ) : ℝ) = u + 1 + r := by dsimp [u]; push_cast; ring
    rw [ha1, ha2, ha3]
    have h1 : u ≠ 0 := hu.ne'
    have h2 : u + r ≠ 0 := by positivity
    have h3 : u + 1 ≠ 0 := by positivity
    have h4 : u + 1 + r ≠ 0 := by positivity
    field_simp [h1, h2, h3, h4]
    ring
  have hYB : Lam ≤ (h : ℝ) * Y / (B : ℝ) ^ 3 := by
    have hB3 : (B : ℝ) ^ 3 ≤ ((n : ℝ) / D₁) ^ 3 := pow_le_pow_left₀ hBpos.le hBhi 3
    calc Lam = (h : ℝ) * ((n : ℝ) ^ 2 / (D₁ * D₂)) / ((n : ℝ) / D₁) ^ 3 := by
            dsimp [Lam]; field_simp
      _ ≤ (h : ℝ) * Y / ((n : ℝ) / D₁) ^ 3 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hYlo (by positivity)) (by positivity)
      _ ≤ (h : ℝ) * Y / (B : ℝ) ^ 3 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hB3
  have hYA : (h : ℝ) * Y * (6 / (A : ℝ) ^ 3) ≤ 768 * Lam := by
    have hA3 : ((n : ℝ) / (4 * D₁)) ^ 3 ≤ (A : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hAlo 3
    calc (h : ℝ) * Y * (6 / (A : ℝ) ^ 3)
        ≤ (h : ℝ) * (2 * (n : ℝ) ^ 2 / (D₁ * D₂)) * (6 / ((n : ℝ) / (4 * D₁)) ^ 3) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hYhi (by positivity))
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hA3)
            (by positivity) (by positivity)
      _ = 768 * Lam := by dsimp [Lam]; field_simp; ring
  have hlo : ∀ k, k + 1 < B - A - r → ((r : ℝ) / 2) * Lam ≤ φ (k + 1) - φ k := by
    intro k hk
    rw [hΔeq k]
    have huA : (A : ℝ) ≤ ((A + 1 + k : ℕ) : ℝ) := by exact_mod_cast (show A ≤ A + 1 + k by omega)
    have hurB : ((A + 1 + k : ℕ) : ℝ) + 1 + (r : ℝ) ≤ (B : ℝ) := by
      have hnat : A + 1 + k + 1 + r ≤ B := by omega
      have hcast : ((A + 1 + k + 1 + r : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast hnat
      push_cast at hcast ⊢; linarith
    have hbd := (inv_pair_diff_bounds ((A + 1 + k : ℕ) : ℝ) (r : ℝ) A B
      hApos hBpos hB2A hB3A (by positivity) huA hurB).1
    calc ((r : ℝ) / 2) * Lam
        ≤ ((r : ℝ) / 2) * ((h : ℝ) * Y / (B : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left hYB (by positivity)
      _ = (h : ℝ) * Y * (r : ℝ) * (1 / (2 * (B : ℝ) ^ 3)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hbd (by positivity)
  have hhi : ∀ k, k + 1 < B - A - r → φ (k + 1) - φ k ≤ 1 / 2 := by
    intro k hk
    rw [hΔeq k]
    have huA : (A : ℝ) ≤ ((A + 1 + k : ℕ) : ℝ) := by exact_mod_cast (show A ≤ A + 1 + k by omega)
    have hurB : ((A + 1 + k : ℕ) : ℝ) + 1 + (r : ℝ) ≤ (B : ℝ) := by
      have hnat : A + 1 + k + 1 + r ≤ B := by omega
      have hcast : ((A + 1 + k + 1 + r : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast hnat
      push_cast at hcast ⊢; linarith
    have hbd := (inv_pair_diff_bounds ((A + 1 + k : ℕ) : ℝ) (r : ℝ) A B
      hApos hBpos hB2A hB3A (by positivity) huA hurB).2
    calc (h : ℝ) * Y * (r : ℝ) * _
        ≤ (h : ℝ) * Y * (r : ℝ) * (6 / (A : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = (r : ℝ) * ((h : ℝ) * Y * (6 / (A : ℝ) ^ 3)) := by ring
      _ ≤ (r : ℝ) * (768 * Lam) := mul_le_mul_of_nonneg_left hYA (by positivity)
      _ ≤ (H : ℝ) * (768 * Lam) := mul_le_mul_of_nonneg_right hrHle (by positivity)
      _ ≤ 1 / 2 := by linarith
  have hanti : ∀ k, k + 2 < B - A - r → φ (k + 2) - φ (k + 1) ≤ φ (k + 1) - φ k := by
    intro k _
    rw [hΔeq (k + 1), hΔeq k]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    set u : ℝ := ((A + 1 + k : ℕ) : ℝ)
    have hu1 : ((A + 1 + (k + 1) : ℕ) : ℝ) = u + 1 := by dsimp [u]; push_cast; ring
    rw [hu1]
    have h12 : u + 1 + 1 = u + 2 := by ring
    rw [h12]
    exact inv_pair_diff_anti u (r : ℝ)
      (by change (1 : ℝ) ≤ ((A + 1 + k : ℕ) : ℝ); exact_mod_cast (show 1 ≤ A + 1 + k by omega))
      (by exact_mod_cast hr1)
  have hKL := kusmin_landau φ (B - A - r) (((r : ℝ) / 2) * Lam) hδ0 hδ1 hlo hhi hanti
  calc ‖∑ k ∈ range (B - A - r), e (φ k)‖
      ≤ 2 / (((r : ℝ) / 2) * Lam) := hKL
    _ = 4 / ((r : ℝ) * Lam) := by field_simp; ring

lemma one_le_log_of_three_le (n : ℕ) (hn : 3 ≤ n) : (1 : ℝ) ≤ Real.log (n : ℝ) := by
  have h3 : (Real.exp 1 : ℝ) ≤ (n : ℝ) := by
    have : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) h3

lemma hyperbola_exp_sum_finish (S a b c : ℝ) (hS : 0 ≤ S) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsq : S ^ 2 ≤ 6144 * a + 32 * b + 98306 * c) :
    S ≤ 80 * Real.sqrt a + 6 * Real.sqrt b + 320 * Real.sqrt c := by
  have hsqrt_le : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z →
      Real.sqrt (x + y + z) ≤ Real.sqrt x + Real.sqrt y + Real.sqrt z := by
    intro x y z hx hy hz
    rw [Real.sqrt_le_left (by positivity)]
    have h1 := Real.sq_sqrt hx
    have h2 := Real.sq_sqrt hy
    have h3 := Real.sq_sqrt hz
    nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y, Real.sqrt_nonneg z]
  have hnorm_le : S ≤
      Real.sqrt (6144 * a) + Real.sqrt (32 * b) + Real.sqrt (98306 * c) := by
    calc S = Real.sqrt (S ^ 2) := (Real.sqrt_sq hS).symm
      _ ≤ Real.sqrt (6144 * a + 32 * b + 98306 * c) := Real.sqrt_le_sqrt hsq
      _ ≤ Real.sqrt (6144 * a) + Real.sqrt (32 * b) + Real.sqrt (98306 * c) :=
          hsqrt_le _ _ _ (by positivity) (by positivity) (by positivity)
  have hb1 : Real.sqrt (6144 * a) ≤ 80 * Real.sqrt a := by
    rw [Real.sqrt_mul (by positivity)]
    have : Real.sqrt 6144 ≤ 80 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg a]
  have hb2 : Real.sqrt (32 * b) ≤ 6 * Real.sqrt b := by
    rw [Real.sqrt_mul (by positivity)]
    have : Real.sqrt 32 ≤ 6 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg b]
  have hb3 : Real.sqrt (98306 * c) ≤ 320 * Real.sqrt c := by
    rw [Real.sqrt_mul (by positivity)]
    have : Real.sqrt 98306 ≤ 320 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg c]
  linarith

lemma hyperbola_exp_sum_sq_alg (S L H Lam h n D₁ D₂ : ℝ)
    (hLpos : 0 < L) (hHpos : 0 < H) (hHL : H ≤ L) (hLam_pos : 0 < Lam)
    (hD₁ : 1 ≤ D₁) (hD₂ : 1 ≤ D₂) (hh : 0 < h) (hn : 0 < n) (hlog1 : 1 ≤ Real.log n)
    (hLhi : L ≤ n / D₁) (hLam_eq : Lam = h * D₁ ^ 2 / (n * D₂))
    (hinvH : 1 / H ≤ 1 / L + 3072 * Lam)
    (hwvd : S ^ 2 ≤ (L + H) * (L / H + (2 / H) * ((4 / Lam) * (2 * Real.log n)))) :
    S ^ 2 ≤ 6144 * (h * n) + 32 * (n * D₂ * Real.log n / h) + 98306 * (n * Real.log n) := by
  have hLle_n : L ≤ n := hLhi.trans (div_le_self (by positivity) hD₁)
  have hLH : L + H ≤ 2 * L := by linarith
  have hstep1 : S ^ 2 ≤ 2 * L ^ 2 * (1 / H) + 32 * L * Real.log n / Lam * (1 / H) := by
    have h1 : L / H + (2 / H) * ((4 / Lam) * (2 * Real.log n)) =
        L * (1 / H) + 16 * Real.log n / Lam * (1 / H) := by ring
    rw [h1] at hwvd
    calc S ^ 2 ≤ (L + H) * (L * (1 / H) + 16 * Real.log n / Lam * (1 / H)) := hwvd
      _ ≤ (2 * L) * (L * (1 / H) + 16 * Real.log n / Lam * (1 / H)) :=
          mul_le_mul_of_nonneg_right hLH (by positivity)
      _ = 2 * L ^ 2 * (1 / H) + 32 * L * Real.log n / Lam * (1 / H) := by ring
  have hstep2 : 2 * L ^ 2 * (1 / H) ≤ 2 * n + 6144 * (h * n) := by
    have hL2Lam : L ^ 2 * Lam ≤ h * n := by
      have hL2 : L ^ 2 ≤ (n / D₁) ^ 2 := pow_le_pow_left₀ hLpos.le hLhi 2
      calc L ^ 2 * Lam
          ≤ (n / D₁) ^ 2 * Lam := mul_le_mul_of_nonneg_right hL2 hLam_pos.le
        _ = h * n / D₂ := by rw [hLam_eq]; field_simp
        _ ≤ h * n := div_le_self (by positivity) hD₂
    calc 2 * L ^ 2 * (1 / H)
        ≤ 2 * L ^ 2 * (1 / L + 3072 * Lam) := mul_le_mul_of_nonneg_left hinvH (by positivity)
      _ = 2 * L + 6144 * (L ^ 2 * Lam) := by field_simp [hLpos.ne']; ring
      _ ≤ 2 * n + 6144 * (h * n) := by linarith
  have hstep3 : 32 * L * Real.log n / Lam * (1 / H) ≤
      32 * (n * D₂ * Real.log n / h) + 98304 * (n * Real.log n) := by
    have hinvLam : Real.log n / Lam ≤ n * D₂ * Real.log n / h := by
      have hD1sq : (1 : ℝ) ≤ D₁ ^ 2 := by nlinarith
      calc Real.log n / Lam
          = (n * D₂ * Real.log n / h) / D₁ ^ 2 := by rw [hLam_eq]; field_simp
        _ ≤ n * D₂ * Real.log n / h := div_le_self (by positivity) hD1sq
    calc 32 * L * Real.log n / Lam * (1 / H)
        ≤ 32 * L * Real.log n / Lam * (1 / L + 3072 * Lam) :=
          mul_le_mul_of_nonneg_left hinvH (by positivity)
      _ = 32 * (Real.log n / Lam) + 98304 * (L * Real.log n) := by
          field_simp [hLpos.ne', hLam_pos.ne']; ring
      _ ≤ 32 * (n * D₂ * Real.log n / h) + 98304 * (n * Real.log n) := by
          nlinarith [mul_le_mul_of_nonneg_right hLle_n (by linarith : 0 ≤ Real.log n)]
  have h2n : 2 * n ≤ 2 * (n * Real.log n) := by nlinarith
  linarith

lemma hyperbola_exp_sum_bound (n D₁ D₂ h A B : ℕ) (Y : ℝ)
    (hn : 3 ≤ n) (hD₁ : 1 ≤ D₁) (hD₂ : 1 ≤ D₂) (hh : 1 ≤ h)
    (hA : 16 ≤ A) (hAB1 : 2 * A ≤ B) (hAB2 : B ≤ 2 * A + 1)
    (hAlo : (n : ℝ) / (4 * D₁) ≤ A) (hBhi : (B : ℝ) ≤ (n : ℝ) / D₁)
    (hYlo : (n : ℝ) ^ 2 / (D₁ * D₂) ≤ Y) (hYhi : Y ≤ 2 * (n : ℝ) ^ 2 / (D₁ * D₂))
    (hLam : 3072 * ((h : ℝ) * (D₁ : ℝ) ^ 2 / ((n : ℝ) * D₂)) ≤ 1) :
    ‖∑ u ∈ Ioc A B, e ((h : ℝ) * Y / (u : ℝ))‖ ≤
      80 * Real.sqrt ((h : ℝ) * n) + 6 * Real.sqrt ((n : ℝ) * D₂ * Real.log n / h) +
        320 * Real.sqrt ((n : ℝ) * Real.log n) := by
  let L := B - A
  have hLhi : (L : ℝ) ≤ (n : ℝ) / D₁ := by
    have : (L : ℝ) ≤ (B : ℝ) := by exact_mod_cast Nat.sub_le B A
    linarith
  have hLpos : 1 ≤ L := by omega
  let f : ℕ → ℝ := fun k => (h : ℝ) * Y / ((A + 1 + k : ℕ) : ℝ)
  have hrewrite : ∑ u ∈ Ioc A B, e ((h : ℝ) * Y / (u : ℝ)) = ∑ k ∈ range L, e (f k) := by
    refine sum_nbij' (fun u => u - (A + 1)) (fun k => A + 1 + k) ?_ ?_ ?_ ?_ ?_
    · intro u hu; rw [mem_Ioc] at hu; rw [mem_range]; omega
    · intro k hk; rw [mem_range] at hk; rw [mem_Ioc]; omega
    · intro u hu; rw [mem_Ioc] at hu; omega
    · intro k hk; rw [mem_range] at hk; omega
    · intro u hu
      rw [mem_Ioc] at hu
      dsimp [f]; congr 3; omega
  rw [hrewrite]
  set Lam : ℝ := (h : ℝ) * (D₁ : ℝ) ^ 2 / ((n : ℝ) * D₂)
  have hLam_pos : 0 < Lam := by positivity
  have hinv_ge2 : (2 : ℝ) ≤ 1 / (1536 * Lam) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  let H := min L (Nat.floor (1 / (1536 * Lam)))
  have hfloor_ge2 : 2 ≤ Nat.floor (1 / (1536 * Lam)) :=
    Nat.le_floor (by norm_cast at hinv_ge2 ⊢)
  have hH1 : 1 ≤ H := le_min hLpos (by omega)
  have hHL : H ≤ L := min_le_left _ _
  have hHhi : (H : ℝ) ≤ 1 / (1536 * Lam) := by
    calc (H : ℝ) ≤ (Nat.floor (1 / (1536 * Lam)) : ℝ) := by exact_mod_cast min_le_right _ _
      _ ≤ 1 / (1536 * Lam) := Nat.floor_le (by positivity)
  have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := one_le_log_of_three_le n hn
  have hLle_n : (L : ℝ) ≤ (n : ℝ) :=
    hLhi.trans (div_le_self (by positivity) (by exact_mod_cast hD₁))
  have hinner : ∀ r ∈ Ico 1 H,
      ‖∑ k ∈ range (L - r), e (f (k + r) - f k)‖ ≤ 4 / ((r : ℝ) * Lam) := by
    intro r hr
    rw [mem_Ico] at hr
    exact hyperbola_inner_bound n D₁ D₂ h A B r H Y hn hD₁ hD₂ hh hA hAB1 hAB2
      hAlo hBhi hYlo hYhi hr.1 hr.2 hHhi
  have hsum_r : ∑ r ∈ Ico 1 H, ‖∑ k ∈ range (L - r), e (f (k + r) - f k)‖ ≤
      (4 / Lam) * (2 * Real.log (n : ℝ)) := by
    calc ∑ r ∈ Ico 1 H, ‖∑ k ∈ range (L - r), e (f (k + r) - f k)‖
        ≤ ∑ r ∈ Ico 1 H, (4 / ((r : ℝ) * Lam)) := sum_le_sum hinner
      _ = (4 / Lam) * ∑ r ∈ Ico 1 H, (1 / (r : ℝ)) := by
          rw [mul_sum]; refine sum_congr rfl fun r _ => by ring
      _ ≤ (4 / Lam) * ∑ r ∈ Icc 1 n, (1 / (r : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hsub : Ico 1 H ⊆ Icc 1 n := by
            intro r hr; rw [mem_Ico] at hr; rw [mem_Icc]
            have hLn : L ≤ n := by exact_mod_cast hLle_n
            omega
          exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ (4 / Lam) * (2 * Real.log (n : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith [harmonic_le_one_add_log n (by omega)]
  have hinvH : 1 / (H : ℝ) ≤ 1 / (L : ℝ) + 3072 * Lam := by
    have hHge : min (L : ℝ) (1 / (3072 * Lam)) ≤ (H : ℝ) := by
      dsimp [H]
      rw [Nat.cast_min]
      refine min_le_min le_rfl ?_
      have h1 : 1 / (1536 * Lam) - 1 < (Nat.floor (1 / (1536 * Lam)) : ℝ) :=
        Nat.sub_one_lt_floor _
      have h2 : 1 / (3072 * Lam) ≤ 1 / (1536 * Lam) - 1 := by
        have : 1 / (1536 * Lam) - 1 / (3072 * Lam) = 1 / (3072 * Lam) := by ring
        have hge1 : (1 : ℝ) ≤ 1 / (3072 * Lam) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        linarith
      linarith
    rcases le_total (L : ℝ) (1 / (3072 * Lam)) with hcase | hcase
    · rw [min_eq_left hcase] at hHge
      have : 1 / (H : ℝ) ≤ 1 / (L : ℝ) := one_div_le_one_div_of_le (by positivity) hHge
      linarith [show (0 : ℝ) ≤ 3072 * Lam by positivity]
    · rw [min_eq_right hcase] at hHge
      have : 1 / (H : ℝ) ≤ 3072 * Lam := by
        rw [div_le_iff₀ (by positivity)]
        rw [div_le_iff₀ (by positivity)] at hHge
        linarith
      linarith [show (0 : ℝ) ≤ 1 / (L : ℝ) by positivity]
  have hwvd : ‖∑ k ∈ range L, e (f k)‖ ^ 2 ≤
      ((L : ℝ) + H) * ((L : ℝ) / H + (2 / (H : ℝ)) * ((4 / Lam) * (2 * Real.log (n : ℝ)))) := by
    have h0 := weyl_van_der_corput f L H hH1
    have h1 := mul_le_mul_of_nonneg_left hsum_r (show (0 : ℝ) ≤ 2 / (H : ℝ) by positivity)
    exact h0.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hsq := hyperbola_exp_sum_sq_alg ‖∑ k ∈ range L, e (f k)‖ L H Lam h n D₁ D₂
    (by positivity) (by positivity) (by exact_mod_cast hHL) hLam_pos
    (by exact_mod_cast hD₁) (by exact_mod_cast hD₂) (by positivity) (by positivity)
    hlog1 hLhi rfl hinvH hwvd
  exact hyperbola_exp_sum_finish _ _ _ _ (norm_nonneg _) (by positivity)
    (by positivity) (by positivity) hsq

/-! ### Section 3: Bernoulli B2 Discrepancy and Hyperbola Lattice Point Count -/

noncomputable def B2 (x : ℝ) : ℝ :=
  (Int.fract x) ^ 2 - Int.fract x + 1 / 6

lemma B2_hasSum (x : ℝ) :
    HasSum (fun h : ℕ => (1 / ((h : ℝ) ^ 2)) * Real.cos (2 * Real.pi * h * x))
      (Real.pi ^ 2 * B2 x) := by
  have ht : Int.fract x ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have hraw := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero ht
  have hterm : (fun h : ℕ => 1 / (h : ℝ) ^ (2 * 1) * Real.cos (2 * Real.pi * h * Int.fract x)) =
      (fun h : ℕ => (1 / ((h : ℝ) ^ 2)) * Real.cos (2 * Real.pi * h * x)) := by
    ext h
    refine congrArg₂ (· * ·) (by rw [mul_one]) ?_
    have hx : x = Int.fract x + (⌊x⌋ : ℝ) := (Int.fract_add_floor x).symm
    have harg : 2 * Real.pi * (h : ℝ) * x =
        2 * Real.pi * (h : ℝ) * Int.fract x + (((h : ℤ) * ⌊x⌋ : ℤ) : ℝ) * (2 * Real.pi) := by
      conv_lhs => rw [hx]
      push_cast; ring
    rw [harg, Real.cos_add_int_mul_two_pi]
  have hrhs : (-1 : ℝ) ^ (1 + 1) * (2 * Real.pi) ^ (2 * 1) / 2 / ((2 * 1).factorial : ℝ) *
      (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval (Int.fract x) =
      Real.pi ^ 2 * B2 x := by
    have hbf : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval (Int.fract x) =
        B2 x := by
      have h2 : bernoulliFun 2 (Int.fract x) = (Int.fract x) ^ 2 - Int.fract x + 6⁻¹ :=
        bernoulliFun_two (Int.fract x)
      change bernoulliFun 2 (Int.fract x) = B2 x
      rw [h2]
      dsimp only [B2]
      ring
    have hfac : ((2 * 1).factorial : ℝ) = 2 := by
      change (((2 : ℕ).factorial : ℕ) : ℝ) = 2
      norm_num [Nat.factorial]
    rw [hbf, hfac]
    ring
  rwa [hterm, hrhs] at hraw

lemma sawtooth_lower_B2 (x Δ : ℝ) (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) :
    (B2 (x + Δ) - B2 x) / (2 * Δ) - Δ / 2 ≤ Int.fract x - 1 / 2 := by
  set t : ℝ := Int.fract x
  have ht0 : 0 ≤ t := Int.fract_nonneg x
  have ht1 : t < 1 := Int.fract_lt_one x
  have hxf : x - t = (⌊x⌋ : ℝ) := by linarith [Int.fract_add_floor x]
  by_cases h : t + Δ < 1
  · have hfr : Int.fract (x + Δ) = t + Δ :=
      Int.fract_eq_iff.mpr ⟨by linarith, h, ⟨⌊x⌋, by linarith⟩⟩
    have hval : (B2 (x + Δ) - B2 x) / (2 * Δ) - Δ / 2 = t - 1 / 2 := by
      dsimp only [B2]; rw [hfr]; field_simp [hΔ0.ne']; ring
    linarith
  · have hfr : Int.fract (x + Δ) = t + Δ - 1 :=
      Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨⌊x⌋ + 1, by push_cast; linarith⟩⟩
    dsimp only [B2]
    rw [hfr, sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    nlinarith

lemma sawtooth_upper_B2 (x Δ : ℝ) (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) :
    Int.fract x - 1 / 2 ≤ (B2 x - B2 (x - Δ)) / (2 * Δ) + Δ / 2 := by
  set t : ℝ := Int.fract x
  have ht0 : 0 ≤ t := Int.fract_nonneg x
  have ht1 : t < 1 := Int.fract_lt_one x
  have hxf : x - t = (⌊x⌋ : ℝ) := by linarith [Int.fract_add_floor x]
  by_cases h : Δ ≤ t
  · have hfr : Int.fract (x - Δ) = t - Δ :=
      Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨⌊x⌋, by linarith⟩⟩
    have hval : (B2 x - B2 (x - Δ)) / (2 * Δ) + Δ / 2 = t - 1 / 2 := by
      dsimp only [B2]; rw [hfr]; field_simp [hΔ0.ne']; ring
    linarith
  · have hfr : Int.fract (x - Δ) = t - Δ + 1 :=
      Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨⌊x⌋ - 1, by push_cast; linarith⟩⟩
    dsimp only [B2]
    rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
    nlinarith

lemma sum_inv_sq_Ioc_le (H₀ M : ℕ) (hH₀ : 1 ≤ H₀) :
    ∑ h ∈ Ioc H₀ M, (1 / ((h : ℝ) ^ 2)) ≤ 1 / (H₀ : ℝ) := by
  by_cases hHM : H₀ ≤ M
  · have hstep : ∀ h ∈ Ioc H₀ M,
        1 / ((h : ℝ) ^ 2) ≤ 1 / (((h - 1 : ℕ) : ℝ)) - 1 / (h : ℝ) := by
      intro h hh
      rw [mem_Ioc] at hh
      have hh2 : 2 ≤ h := by omega
      have hpos : (0 : ℝ) < h := by positivity
      have h1pos : (0 : ℝ) < ((h - 1 : ℕ) : ℝ) := by
        have : (1 : ℝ) ≤ ((h - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ h - 1 by omega)
        linarith
      have hcast : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ h)]; simp
      rw [div_sub_div _ _ h1pos.ne' hpos.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      rw [hcast]
      nlinarith
    have htele : ∑ h ∈ Ioc H₀ M, (1 / (((h - 1 : ℕ) : ℝ)) - 1 / (h : ℝ)) =
        1 / (H₀ : ℝ) - 1 / (M : ℝ) := by
      clear hstep
      induction M, hHM using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        have hsplit : Ioc H₀ (k + 1) = insert (k + 1) (Ioc H₀ k) := by
          ext x; simp only [mem_Ioc, mem_insert]; omega
        rw [hsplit, sum_insert (by simp), ih]
        simp only [Nat.add_sub_cancel]
        ring
    have hMnn : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
    calc ∑ h ∈ Ioc H₀ M, (1 / ((h : ℝ) ^ 2))
        ≤ ∑ h ∈ Ioc H₀ M, (1 / (((h - 1 : ℕ) : ℝ)) - 1 / (h : ℝ)) := sum_le_sum hstep
      _ = 1 / (H₀ : ℝ) - 1 / (M : ℝ) := htele
      _ ≤ 1 / (H₀ : ℝ) := by linarith
  · have hemp : Ioc H₀ M = ∅ := by ext x; simp only [mem_Ioc, notMem_empty, iff_false]; omega
    rw [hemp, sum_empty]
    positivity

lemma B2_diff_sum_bound {ι : Type*} (I : Finset ι) (x : ι → ℝ) (s Δ : ℝ)
    (hΔ0 : 0 < Δ) (hs : |s| = Δ) (H₀ : ℕ) (hH₀ : 1 ≤ H₀) :
    |∑ u ∈ I, (B2 (x u + s) - B2 (x u)) / (2 * Δ)| ≤
      (I.card : ℝ) / (Real.pi ^ 2 * Δ * (H₀ : ℝ)) +
        ∑ h ∈ Icc 1 H₀, (1 / (Real.pi * (h : ℝ))) * ‖∑ u ∈ I, e ((h : ℝ) * x u)‖ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden_ne : (2 * Real.pi ^ 2 * Δ) ≠ 0 := by positivity
  let F : ℕ → ℝ := fun h =>
    (1 / (2 * Real.pi ^ 2 * Δ * (h : ℝ) ^ 2)) *
      ∑ u ∈ I, (Real.cos (2 * Real.pi * h * (x u + s)) - Real.cos (2 * Real.pi * h * x u))
  have hhasSum : HasSum F (∑ u ∈ I, (B2 (x u + s) - B2 (x u)) / (2 * Δ)) := by
    have hpt : ∀ u ∈ I, HasSum
        (fun h : ℕ => (1 / (2 * Real.pi ^ 2 * Δ * (h : ℝ) ^ 2)) *
          (Real.cos (2 * Real.pi * h * (x u + s)) - Real.cos (2 * Real.pi * h * x u)))
        ((B2 (x u + s) - B2 (x u)) / (2 * Δ)) := by
      intro u _
      have h1 := (B2_hasSum (x u + s)).sub (B2_hasSum (x u))
      have h2 := h1.div_const (2 * Real.pi ^ 2 * Δ)
      convert h2 using 1
      · ext h; ring
      · field_simp [hpi.ne', hΔ0.ne']
    have hsum := hasSum_sum hpt
    convert hsum using 1
    ext h
    dsimp only [F]
    rw [mul_sum]
  have hF0 : F 0 = 0 := by simp [F]
  have hF_re : ∀ h : ℕ, 1 ≤ h →
      |F h| ≤ (1 / (2 * Real.pi ^ 2 * Δ * (h : ℝ) ^ 2)) *
        ‖e ((h : ℝ) * s) - 1‖ * ‖∑ u ∈ I, e ((h : ℝ) * x u)‖ := by
    intro h _
    dsimp only [F]
    have hcos_eq : ∑ u ∈ I, (Real.cos (2 * Real.pi * h * (x u + s)) - Real.cos (2 * Real.pi * h * x u)) =
        ((e ((h : ℝ) * s) - 1) * ∑ u ∈ I, e ((h : ℝ) * x u)).re := by
      rw [mul_sum, Complex.re_sum]
      refine sum_congr rfl fun u _ => ?_
      have hmul : (e ((h : ℝ) * s) - 1) * e ((h : ℝ) * x u) =
          e ((h : ℝ) * (x u + s)) - e ((h : ℝ) * x u) := by
        rw [sub_mul, one_mul, ← e_add]
        congr 2; ring
      rw [hmul, Complex.sub_re, re_e, re_e]
      congr 2 <;> ring
    rw [hcos_eq, abs_mul, abs_of_nonneg (by positivity)]
    have habs : |((e ((h : ℝ) * s) - 1) * ∑ u ∈ I, e ((h : ℝ) * x u)).re| ≤
        ‖e ((h : ℝ) * s) - 1‖ * ‖∑ u ∈ I, e ((h : ℝ) * x u)‖ := by
      calc |((e ((h : ℝ) * s) - 1) * ∑ u ∈ I, e ((h : ℝ) * x u)).re|
          ≤ ‖(e ((h : ℝ) * s) - 1) * ∑ u ∈ I, e ((h : ℝ) * x u)‖ := Complex.abs_re_le_norm _
        _ = ‖e ((h : ℝ) * s) - 1‖ * ‖∑ u ∈ I, e ((h : ℝ) * x u)‖ := norm_mul _ _
    rw [mul_assoc (1 / (2 * Real.pi ^ 2 * Δ * (h : ℝ) ^ 2))]
    exact mul_le_mul_of_nonneg_left habs (by positivity)
  have hF_head : ∀ h ∈ Icc 1 H₀,
      |F h| ≤ (1 / (Real.pi * (h : ℝ))) * ‖∑ u ∈ I, e ((h : ℝ) * x u)‖ := by
    intro h hh
    rw [mem_Icc] at hh
    have h1 := hF_re h hh.1
    have h2 : ‖e ((h : ℝ) * s) - 1‖ ≤ 2 * Real.pi * (h : ℝ) * Δ := by
      have hne := norm_e_sub_one_le ((h : ℝ) * s)
      rw [abs_mul, abs_of_nonneg (by positivity), hs] at hne
      linarith
    have h3 : (1 / (2 * Real.pi ^ 2 * Δ * (h : ℝ) ^ 2)) * (2 * Real.pi * (h : ℝ) * Δ) =
        1 / (Real.pi * (h : ℝ)) := by
      have hhne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hpi.ne', hΔ0.ne', hhne]
    calc |F h|
        ≤ (1 / (2 * Real.pi ^ 2 * Δ * (h : ℝ) ^ 2)) *
            ‖e ((h : ℝ) * s) - 1‖ * ‖∑ u ∈ I, e ((h : ℝ) * x u)‖ := h1
      _ ≤ (1 / (2 * Real.pi ^ 2 * Δ * (h : ℝ) ^ 2)) *
            (2 * Real.pi * (h : ℝ) * Δ) * ‖∑ u ∈ I, e ((h : ℝ) * x u)‖ := by
          gcongr
      _ = (1 / (Real.pi * (h : ℝ))) * ‖∑ u ∈ I, e ((h : ℝ) * x u)‖ := by rw [h3]
  have hF_tail : ∀ h : ℕ, H₀ < h →
      |F h| ≤ ((I.card : ℝ) / (Real.pi ^ 2 * Δ)) * (1 / ((h : ℝ) ^ 2)) := by
    intro h hh
    have h1 := hF_re h (by omega)
    have h2 : ‖e ((h : ℝ) * s) - 1‖ ≤ 2 := by
      calc ‖e ((h : ℝ) * s) - 1‖ ≤ ‖e ((h : ℝ) * s)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_e, norm_one]; norm_num
    have h3 : ‖∑ u ∈ I, e ((h : ℝ) * x u)‖ ≤ (I.card : ℝ) := by
      calc ‖∑ u ∈ I, e ((h : ℝ) * x u)‖
          ≤ ∑ u ∈ I, ‖e ((h : ℝ) * x u)‖ := norm_sum_le _ _
        _ = (I.card : ℝ) := by simp [norm_e]
    have h4 : (1 / (2 * Real.pi ^ 2 * Δ * (h : ℝ) ^ 2)) * 2 * (I.card : ℝ) =
        ((I.card : ℝ) / (Real.pi ^ 2 * Δ)) * (1 / ((h : ℝ) ^ 2)) := by ring
    calc |F h|
        ≤ (1 / (2 * Real.pi ^ 2 * Δ * (h : ℝ) ^ 2)) *
            ‖e ((h : ℝ) * s) - 1‖ * ‖∑ u ∈ I, e ((h : ℝ) * x u)‖ := h1
      _ ≤ (1 / (2 * Real.pi ^ 2 * Δ * (h : ℝ) ^ 2)) * 2 * (I.card : ℝ) := by gcongr
      _ = ((I.card : ℝ) / (Real.pi ^ 2 * Δ)) * (1 / ((h : ℝ) ^ 2)) := h4
  have hbound_nat : ∀ M : ℕ, H₀ ≤ M →
      |∑ h ∈ range (M + 1), F h| ≤
        (I.card : ℝ) / (Real.pi ^ 2 * Δ * (H₀ : ℝ)) +
          ∑ h ∈ Icc 1 H₀, (1 / (Real.pi * (h : ℝ))) * ‖∑ u ∈ I, e ((h : ℝ) * x u)‖ := by
    intro M hHM
    have hpart : range (M + 1) = ({0} ∪ Icc 1 H₀) ∪ Ioc H₀ M := by
      ext h; simp only [mem_range, mem_union, mem_singleton, mem_Icc, mem_Ioc]; omega
    have hdisj1 : Disjoint ({0} ∪ Icc 1 H₀) (Ioc H₀ M) := by
      rw [disjoint_left]; intro h hh
      simp only [mem_union, mem_singleton, mem_Icc, mem_Ioc] at hh ⊢; omega
    have hdisj0 : Disjoint ({0} : Finset ℕ) (Icc 1 H₀) := by
      rw [disjoint_singleton_left, mem_Icc]; omega
    calc |∑ h ∈ range (M + 1), F h|
        ≤ ∑ h ∈ range (M + 1), |F h| := abs_sum_le_sum_abs _ _
      _ = |F 0| + (∑ h ∈ Icc 1 H₀, |F h|) + ∑ h ∈ Ioc H₀ M, |F h| := by
          rw [hpart, sum_union hdisj1, sum_union hdisj0, sum_singleton]
      _ = (∑ h ∈ Icc 1 H₀, |F h|) + ∑ h ∈ Ioc H₀ M, |F h| := by rw [hF0, abs_zero, zero_add]
      _ ≤ (∑ h ∈ Icc 1 H₀, (1 / (Real.pi * (h : ℝ))) * ‖∑ u ∈ I, e ((h : ℝ) * x u)‖) +
            ∑ h ∈ Ioc H₀ M, ((I.card : ℝ) / (Real.pi ^ 2 * Δ)) * (1 / ((h : ℝ) ^ 2)) := by
          refine add_le_add (sum_le_sum hF_head) (sum_le_sum fun h hh => hF_tail h (mem_Ioc.mp hh).1)
      _ = (∑ h ∈ Icc 1 H₀, (1 / (Real.pi * (h : ℝ))) * ‖∑ u ∈ I, e ((h : ℝ) * x u)‖) +
            ((I.card : ℝ) / (Real.pi ^ 2 * Δ)) * ∑ h ∈ Ioc H₀ M, (1 / ((h : ℝ) ^ 2)) := by
          rw [← mul_sum]
      _ ≤ (∑ h ∈ Icc 1 H₀, (1 / (Real.pi * (h : ℝ))) * ‖∑ u ∈ I, e ((h : ℝ) * x u)‖) +
            ((I.card : ℝ) / (Real.pi ^ 2 * Δ)) * (1 / (H₀ : ℝ)) := by
          gcongr
          exact sum_inv_sq_Ioc_le H₀ M hH₀
      _ = (I.card : ℝ) / (Real.pi ^ 2 * Δ * (H₀ : ℝ)) +
            ∑ h ∈ Icc 1 H₀, (1 / (Real.pi * (h : ℝ))) * ‖∑ u ∈ I, e ((h : ℝ) * x u)‖ := by
          ring
  have htend : Filter.Tendsto (fun M => |∑ h ∈ range (M + 1), F h|) Filter.atTop
      (nhds |∑ u ∈ I, (B2 (x u + s) - B2 (x u)) / (2 * Δ)|) := by
    have h1 := hhasSum.tendsto_sum_nat
    have h2 := h1.comp (Filter.tendsto_add_atTop_nat 1)
    exact (continuous_abs.tendsto _).comp h2
  exact le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨H₀, hbound_nat⟩)

lemma sawtooth_sum_bound {ι : Type*} (I : Finset ι) (x : ι → ℝ) (M : ℕ) (hM : 2 ≤ M) :
    |∑ u ∈ I, (Int.fract (x u) - 1 / 2)| ≤
      (I.card : ℝ) / (M : ℝ) +
        ∑ h ∈ Icc 1 (M ^ 2), (1 / (h : ℝ)) * ‖∑ u ∈ I, e ((h : ℝ) * x u)‖ := by
  set Δ : ℝ := 1 / (M : ℝ)
  have hMpos : (0 : ℝ) < M := by positivity
  have hΔ0 : 0 < Δ := by positivity
  have hΔ1 : Δ < 1 := by
    dsimp only [Δ]
    rw [div_lt_one hMpos]
    exact_mod_cast (show 1 < M by omega)
  have hM2pos : 1 ≤ M ^ 2 := by nlinarith
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hcoeff_main : (I.card : ℝ) * (Δ / 2) + (I.card : ℝ) / (Real.pi ^ 2 * Δ * ((M ^ 2 : ℕ) : ℝ)) ≤
      (I.card : ℝ) / (M : ℝ) := by
    have h1 : (I.card : ℝ) * (Δ / 2) = (I.card : ℝ) / (M : ℝ) * (1 / 2) := by
      dsimp only [Δ]; ring
    have h2 : (I.card : ℝ) / (Real.pi ^ 2 * Δ * ((M ^ 2 : ℕ) : ℝ)) =
        (I.card : ℝ) / (M : ℝ) * (1 / Real.pi ^ 2) := by
      dsimp only [Δ]; push_cast; field_simp [hMpos.ne', Real.pi_pos.ne']
    have hpi2 : (1 / Real.pi ^ 2 : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hnn : (0 : ℝ) ≤ (I.card : ℝ) / (M : ℝ) := by positivity
    rw [h1, h2]
    nlinarith
  have hsum_pi : ∑ h ∈ Icc 1 (M ^ 2), (1 / (Real.pi * (h : ℝ))) * ‖∑ u ∈ I, e ((h : ℝ) * x u)‖ ≤
      ∑ h ∈ Icc 1 (M ^ 2), (1 / (h : ℝ)) * ‖∑ u ∈ I, e ((h : ℝ) * x u)‖ := by
    refine sum_le_sum fun h hh => ?_
    rw [mem_Icc] at hh
    have hhpos : (0 : ℝ) < h := Nat.cast_pos.mpr (by omega)
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact one_div_le_one_div_of_le hhpos (by nlinarith)
  have hlow_sum : (∑ u ∈ I, (B2 (x u + Δ) - B2 (x u)) / (2 * Δ)) - (I.card : ℝ) * (Δ / 2) ≤
      ∑ u ∈ I, (Int.fract (x u) - 1 / 2) := by
    calc (∑ u ∈ I, (B2 (x u + Δ) - B2 (x u)) / (2 * Δ)) - (I.card : ℝ) * (Δ / 2)
        = ∑ u ∈ I, ((B2 (x u + Δ) - B2 (x u)) / (2 * Δ) - Δ / 2) := by
          rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ I, (Int.fract (x u) - 1 / 2) :=
          sum_le_sum fun u _ => sawtooth_lower_B2 (x u) Δ hΔ0 hΔ1
  have hup_sum : ∑ u ∈ I, (Int.fract (x u) - 1 / 2) ≤
      (∑ u ∈ I, (B2 (x u) - B2 (x u - Δ)) / (2 * Δ)) + (I.card : ℝ) * (Δ / 2) := by
    calc ∑ u ∈ I, (Int.fract (x u) - 1 / 2)
        ≤ ∑ u ∈ I, ((B2 (x u) - B2 (x u - Δ)) / (2 * Δ) + Δ / 2) :=
          sum_le_sum fun u _ => sawtooth_upper_B2 (x u) Δ hΔ0 hΔ1
      _ = (∑ u ∈ I, (B2 (x u) - B2 (x u - Δ)) / (2 * Δ)) + (I.card : ℝ) * (Δ / 2) := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  have hbd_pos := B2_diff_sum_bound I x Δ Δ hΔ0 (abs_of_pos hΔ0) (M ^ 2) hM2pos
  have hbd_neg := B2_diff_sum_bound I x (-Δ) Δ hΔ0 (by rw [abs_neg, abs_of_pos hΔ0]) (M ^ 2) hM2pos
  have hneg_eq : ∑ u ∈ I, (B2 (x u) - B2 (x u - Δ)) / (2 * Δ) =
      -(∑ u ∈ I, (B2 (x u + (-Δ)) - B2 (x u)) / (2 * Δ)) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun u _ => ?_
    have : x u + -Δ = x u - Δ := by ring
    rw [this]; ring
  rw [abs_le]
  constructor
  · have h1 := (abs_le.mp hbd_pos).1
    linarith
  · have h2 := (abs_le.mp hbd_neg).1
    rw [hneg_eq] at hup_sum
    linarith

def hyperbolaCount (n D₁ D₂ : ℕ) : ℕ :=
  ((Ioc (n / 2) n).filter (fun q => D₁ ∣ q)).sum (fun q =>
    ((Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q)).filter (fun r => D₂ ∣ r)).card)

lemma card_Ioc_filter_dvd (a b d : ℕ) (hd : 1 ≤ d) :
    ((Ioc a b).filter (fun r => d ∣ r)).card = b / d - a / d := by
  have hbij : ((Ioc a b).filter (fun r => d ∣ r)).card = (Ioc (a / d) (b / d)).card := by
    refine card_nbij' (fun r => r / d) (fun v => d * v) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [mem_coe, mem_filter, mem_Ioc] at hr ⊢
      constructor
      · exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by
          rcases hr.2 with ⟨k, hk⟩
          have : r / d = k := by rw [hk, Nat.mul_div_cancel_left k (by omega)]
          rw [this, mul_comm]; linarith [hr.1.1])
      · exact Nat.div_le_div_right hr.1.2
    · intro v hv
      simp only [mem_coe, mem_filter, mem_Ioc] at hv ⊢
      refine ⟨⟨?_, ?_⟩, dvd_mul_right d v⟩
      · have := (Nat.div_lt_iff_lt_mul (by omega)).mp hv.1
        linarith
      · have := (Nat.le_div_iff_mul_le (by omega)).mp hv.2
        linarith
    · intro r hr
      simp only [mem_coe, mem_filter, mem_Ioc] at hr
      dsimp only
      exact Nat.mul_div_cancel' hr.2
    · intro v _
      dsimp only
      exact Nat.mul_div_cancel_left v (by omega)
  rw [hbij, Nat.card_Ioc]

lemma hyperbolaCount_eq_sum_floor (n D₁ D₂ : ℕ) (hD₁ : 1 ≤ D₁) (hD₂ : 1 ≤ D₂) :
    (hyperbolaCount n D₁ D₂ : ℝ) =
      ∑ u ∈ Ioc (n / (2 * D₁)) (n / D₁),
        ((((n ^ 2 + 2 * n) / (D₁ * D₂ * u) : ℕ) : ℝ) - ((n ^ 2 / (D₁ * D₂ * u) : ℕ) : ℝ)) := by
  unfold hyperbolaCount
  rw [Nat.cast_sum]
  refine sum_nbij' (fun q => q / D₁) (fun u => D₁ * u) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    simp only [mem_filter, mem_Ioc] at hq ⊢
    rw [← Nat.div_div_eq_div_mul]
    constructor
    · refine (Nat.div_lt_iff_lt_mul (by omega)).mpr ?_
      have : q / D₁ * D₁ = q := Nat.div_mul_cancel hq.2
      omega
    · exact Nat.div_le_div_right hq.1.2
  · intro u hu
    simp only [mem_filter, mem_Ioc] at hu ⊢
    rw [← Nat.div_div_eq_div_mul] at hu
    refine ⟨⟨?_, ?_⟩, dvd_mul_right D₁ u⟩
    · have := (Nat.div_lt_iff_lt_mul (by omega)).mp hu.1
      linarith
    · have := (Nat.le_div_iff_mul_le (by omega)).mp hu.2
      linarith
  · intro q hq
    simp only [mem_filter, mem_Ioc] at hq
    exact Nat.mul_div_cancel' hq.2
  · intro u _
    exact Nat.mul_div_cancel_left u (by omega)
  · intro q hq
    simp only [mem_filter, mem_Ioc] at hq
    rw [card_Ioc_filter_dvd _ _ D₂ hD₂]
    have hq_eq : D₁ * (q / D₁) = q := Nat.mul_div_cancel' hq.2
    have hmul_eq : D₁ * D₂ * (q / D₁) = q * D₂ := by
      calc D₁ * D₂ * (q / D₁) = (D₁ * (q / D₁)) * D₂ := by ring
        _ = q * D₂ := by rw [hq_eq]
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, hmul_eq]
    have hle : n ^ 2 / (q * D₂) ≤ (n ^ 2 + 2 * n) / (q * D₂) :=
      Nat.div_le_div_right (by omega)
    rw [Nat.cast_sub hle]

lemma nat_div_cast_eq (M d : ℕ) (hd : 1 ≤ d) :
    ((M / d : ℕ) : ℝ) = (M : ℝ) / (d : ℝ) - Int.fract ((M : ℝ) / (d : ℝ)) := by
  have hdpos : (0 : ℝ) < d := by positivity
  have hfl : ⌊(M : ℝ) / (d : ℝ)⌋ = ((M / d : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ hdpos]
      exact_mod_cast Nat.div_mul_le_self M d
    · rw [Int.cast_natCast, div_lt_iff₀ hdpos]
      have hlt : M < (M / d + 1) * d := by
        have := Nat.lt_div_mul_add (a := M) (by omega : 0 < d)
        linarith
      have hcast : (M : ℝ) < (((M / d + 1 : ℕ) : ℝ) * (d : ℝ)) := by exact_mod_cast hlt
      rw [Nat.cast_add, Nat.cast_one] at hcast
      linarith
  have hfr := Int.fract_add_floor ((M : ℝ) / (d : ℝ))
  rw [hfl, Int.cast_natCast] at hfr
  linarith

lemma hyperbola_sawtooth_sum_h_bound (n D₂ M : ℕ) (hn : 3 ≤ n) (hM : 2 ≤ M)
    (hM2n : M ^ 2 ≤ n) :
    ∑ h ∈ Icc 1 (M ^ 2),
      (80 * Real.sqrt (n : ℝ) * (1 / Real.sqrt (h : ℝ)) +
        6 * Real.sqrt ((n : ℝ) * D₂ * Real.log n) * (1 / ((h : ℝ) * Real.sqrt (h : ℝ))) +
        320 * Real.sqrt ((n : ℝ) * Real.log n) * (1 / (h : ℝ))) ≤
      160 * (M : ℝ) * Real.sqrt (n : ℝ) +
        18 * Real.sqrt ((n : ℝ) * D₂ * Real.log n) +
        640 * Real.sqrt (n : ℝ) * Real.log n * Real.sqrt (Real.log n) := by
  have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := one_le_log_of_three_le n hn
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  have hb1 : 80 * Real.sqrt (n : ℝ) * (∑ h ∈ Icc 1 (M ^ 2), (1 / Real.sqrt (h : ℝ))) ≤
      160 * (M : ℝ) * Real.sqrt (n : ℝ) := by
    have h1 := sum_inv_sqrt_le (M ^ 2)
    have hsqrt : Real.sqrt ((M ^ 2 : ℕ) : ℝ) = (M : ℝ) := by
      rw [Nat.cast_pow, Real.sqrt_sq (by positivity)]
    rw [hsqrt] at h1
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  have hb2 : 6 * Real.sqrt ((n : ℝ) * D₂ * Real.log n) *
      (∑ h ∈ Icc 1 (M ^ 2), (1 / ((h : ℝ) * Real.sqrt (h : ℝ)))) ≤
      18 * Real.sqrt ((n : ℝ) * D₂ * Real.log n) := by
    have h2 := sum_inv_mul_sqrt_le (M ^ 2)
    nlinarith [Real.sqrt_nonneg ((n : ℝ) * D₂ * Real.log n)]
  have hb3 : 320 * Real.sqrt ((n : ℝ) * Real.log n) * (∑ h ∈ Icc 1 (M ^ 2), (1 / (h : ℝ))) ≤
      640 * Real.sqrt (n : ℝ) * Real.log n * Real.sqrt (Real.log n) := by
    have h3 : ∑ h ∈ Icc 1 (M ^ 2), (1 / (h : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
      have hh1 := harmonic_le_one_add_log (M ^ 2) (by nlinarith)
      have hlogM : Real.log ((M ^ 2 : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hM2n)
      linarith
    have hsr : Real.sqrt ((n : ℝ) * Real.log n) = Real.sqrt (n : ℝ) * Real.sqrt (Real.log n) :=
      Real.sqrt_mul (by positivity) _
    rw [hsr]
    have hmul := mul_le_mul_of_nonneg_left h3
      (show (0 : ℝ) ≤ 320 * (Real.sqrt (n : ℝ) * Real.sqrt (Real.log n)) by positivity)
    linarith
  linarith

lemma hyperbola_sawtooth_sum_bound (n D₁ D₂ M : ℕ) (Y : ℝ)
    (hn : 3 ≤ n) (hD₁ : 1 ≤ D₁) (hD₂ : 1 ≤ D₂) (hM : 2 ≤ M)
    (hM2n : M ^ 2 ≤ n) (h64 : 64 * D₁ ≤ n)
    (hYlo : (n : ℝ) ^ 2 / (D₁ * D₂) ≤ Y) (hYhi : Y ≤ 2 * (n : ℝ) ^ 2 / (D₁ * D₂))
    (hLam : 3072 * (((M ^ 2 : ℕ) : ℝ) * (D₁ : ℝ) ^ 2 / ((n : ℝ) * D₂)) ≤ 1) :
    |∑ u ∈ Ioc (n / (2 * D₁)) (n / D₁), (Int.fract (Y / (u : ℝ)) - 1 / 2)| ≤
      (n : ℝ) / (M : ℝ) + 160 * (M : ℝ) * Real.sqrt (n : ℝ) +
        18 * Real.sqrt ((n : ℝ) * D₂ * Real.log n) +
        640 * Real.sqrt (n : ℝ) * Real.log n * Real.sqrt (Real.log n) := by
  set A := n / (2 * D₁)
  set B := n / D₁
  have hAB_eq : A = B / 2 := by
    dsimp only [A, B]; rw [mul_comm, ← Nat.div_div_eq_div_mul]
  have hAB1 : 2 * A ≤ B := by omega
  have hAB2 : B ≤ 2 * A + 1 := by omega
  have hA16 : 16 ≤ A := by
    have : 64 * D₁ / (2 * D₁) ≤ n / (2 * D₁) := Nat.div_le_div_right h64
    have h32 : 64 * D₁ / (2 * D₁) = 32 := by
      have : 64 * D₁ = (2 * D₁) * 32 := by ring
      rw [this, Nat.mul_div_cancel_left 32 (by omega)]
    omega
  have hAlo : (n : ℝ) / (4 * D₁) ≤ (A : ℝ) := by
    have hlt : n < (A + 1) * (2 * D₁) := by
      have := Nat.lt_div_mul_add (a := n) (b := 2 * D₁) (by omega)
      dsimp only [A]; linarith
    have hcast : (n : ℝ) < ((A : ℝ) + 1) * (2 * (D₁ : ℝ)) := by exact_mod_cast hlt
    have h64r : 64 * (D₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast h64
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hBhi : (B : ℝ) ≤ (n : ℝ) / D₁ := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self n D₁
  have hcard : ((Ioc A B).card : ℝ) / (M : ℝ) ≤ (n : ℝ) / (M : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hle : (Ioc A B).card ≤ B := by rw [Nat.card_Ioc]; omega
    have h1 : ((Ioc A B).card : ℝ) ≤ (B : ℝ) := by exact_mod_cast hle
    exact h1.trans (hBhi.trans (div_le_self (by positivity) (by exact_mod_cast hD₁)))
  have hsb := sawtooth_sum_bound (Ioc A B) (fun u => Y / (u : ℝ)) M hM
  have hexp : ∀ h ∈ Icc 1 (M ^ 2),
      (1 / (h : ℝ)) * ‖∑ u ∈ Ioc A B, e ((h : ℝ) * (Y / (u : ℝ)))‖ ≤
        80 * Real.sqrt (n : ℝ) * (1 / Real.sqrt (h : ℝ)) +
          6 * Real.sqrt ((n : ℝ) * D₂ * Real.log n) * (1 / ((h : ℝ) * Real.sqrt (h : ℝ))) +
          320 * Real.sqrt ((n : ℝ) * Real.log n) * (1 / (h : ℝ)) := by
    intro h hh
    rw [mem_Icc] at hh
    have hhpos : (0 : ℝ) < h := Nat.cast_pos.mpr (by omega)
    have hLam_h : 3072 * ((h : ℝ) * (D₁ : ℝ) ^ 2 / ((n : ℝ) * D₂)) ≤ 1 := by
      have hhle : (h : ℝ) ≤ ((M ^ 2 : ℕ) : ℝ) := by exact_mod_cast hh.2
      calc 3072 * ((h : ℝ) * (D₁ : ℝ) ^ 2 / ((n : ℝ) * D₂))
          ≤ 3072 * (((M ^ 2 : ℕ) : ℝ) * (D₁ : ℝ) ^ 2 / ((n : ℝ) * D₂)) := by gcongr
        _ ≤ 1 := hLam
    have he := hyperbola_exp_sum_bound n D₁ D₂ h A B Y hn hD₁ hD₂ hh.1 hA16 hAB1 hAB2
      hAlo hBhi hYlo hYhi hLam_h
    have heq : (∑ u ∈ Ioc A B, e ((h : ℝ) * (Y / (u : ℝ)))) =
        ∑ u ∈ Ioc A B, e ((h : ℝ) * Y / (u : ℝ)) := by
      refine sum_congr rfl fun u _ => ?_; congr 1; ring
    rw [heq]
    have h1 : (1 / (h : ℝ)) * (80 * Real.sqrt ((h : ℝ) * n)) =
        80 * Real.sqrt (n : ℝ) * (1 / Real.sqrt (h : ℝ)) := by
      rw [Real.sqrt_mul (by positivity)]
      have hsq : Real.sqrt (h : ℝ) * Real.sqrt (h : ℝ) = (h : ℝ) := Real.mul_self_sqrt (by positivity)
      have hsr : Real.sqrt (h : ℝ) ≠ 0 := by positivity
      field_simp [hhpos.ne', hsr]
      nlinarith
    have h2 : (1 / (h : ℝ)) * (6 * Real.sqrt ((n : ℝ) * D₂ * Real.log n / h)) =
        6 * Real.sqrt ((n : ℝ) * D₂ * Real.log n) * (1 / ((h : ℝ) * Real.sqrt (h : ℝ))) := by
      rw [Real.sqrt_div (by positivity)]
      ring
    have h3 : (1 / (h : ℝ)) * (320 * Real.sqrt ((n : ℝ) * Real.log n)) =
        320 * Real.sqrt ((n : ℝ) * Real.log n) * (1 / (h : ℝ)) := by ring
    calc (1 / (h : ℝ)) * ‖∑ u ∈ Ioc A B, e ((h : ℝ) * Y / (u : ℝ))‖
        ≤ (1 / (h : ℝ)) * (80 * Real.sqrt ((h : ℝ) * n) +
            6 * Real.sqrt ((n : ℝ) * D₂ * Real.log n / h) +
            320 * Real.sqrt ((n : ℝ) * Real.log n)) :=
          mul_le_mul_of_nonneg_left he (by positivity)
      _ = 80 * Real.sqrt (n : ℝ) * (1 / Real.sqrt (h : ℝ)) +
            6 * Real.sqrt ((n : ℝ) * D₂ * Real.log n) * (1 / ((h : ℝ) * Real.sqrt (h : ℝ))) +
            320 * Real.sqrt ((n : ℝ) * Real.log n) * (1 / (h : ℝ)) := by
          rw [mul_add, mul_add, h1, h2, h3]
  have hsum_h := (sum_le_sum hexp).trans (hyperbola_sawtooth_sum_h_bound n D₂ M hn hM hM2n)
  linarith

lemma hyperbola_lattice_count (n D₁ D₂ M : ℕ)
    (hn : 3 ≤ n) (hD₁ : 1 ≤ D₁) (hD₂ : 1 ≤ D₂) (hM : 2 ≤ M)
    (hM2n : M ^ 2 ≤ n) (h64 : 64 * D₁ ≤ n)
    (hLam : 3072 * (((M ^ 2 : ℕ) : ℝ) * (D₁ : ℝ) ^ 2 / ((n : ℝ) * D₂)) ≤ 1) :
    |(hyperbolaCount n D₁ D₂ : ℝ) - 2 * Real.log 2 * (n : ℝ) / ((D₁ : ℝ) * (D₂ : ℝ))| ≤
      8 + 2 * (n : ℝ) / (M : ℝ) + 320 * (M : ℝ) * Real.sqrt (n : ℝ) +
        36 * Real.sqrt ((n : ℝ) * D₂ * Real.log n) +
        1280 * Real.sqrt (n : ℝ) * Real.log n * Real.sqrt (Real.log n) := by
  set A := n / (2 * D₁)
  set B := n / D₁
  have hAB_eq : A = B / 2 := by
    dsimp only [A, B]; rw [mul_comm, ← Nat.div_div_eq_div_mul]
  have hAB1 : 2 * A ≤ B := by omega
  have hAB2 : B ≤ 2 * A + 1 := by omega
  have hA1 : 1 ≤ A := by
    have : 64 * D₁ / (2 * D₁) ≤ n / (2 * D₁) := Nat.div_le_div_right h64
    have h32 : 64 * D₁ / (2 * D₁) = 32 := by
      have : 64 * D₁ = (2 * D₁) * 32 := by ring
      rw [this, Nat.mul_div_cancel_left 32 (by omega)]
    omega
  have hAlo : (n : ℝ) / (4 * D₁) ≤ (A : ℝ) := by
    have hlt : n < (A + 1) * (2 * D₁) := by
      have := Nat.lt_div_mul_add (a := n) (b := 2 * D₁) (by omega)
      dsimp only [A]; linarith
    have hcast : (n : ℝ) < ((A : ℝ) + 1) * (2 * (D₁ : ℝ)) := by exact_mod_cast hlt
    have h64r : 64 * (D₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast h64
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  set Y₁ : ℝ := (n : ℝ) ^ 2 / ((D₁ : ℝ) * (D₂ : ℝ))
  set Y₂ : ℝ := ((n ^ 2 + 2 * n : ℕ) : ℝ) / ((D₁ : ℝ) * (D₂ : ℝ))
  have hY₁_lo : (n : ℝ) ^ 2 / (D₁ * D₂) ≤ Y₁ := le_rfl
  have hY₁_hi : Y₁ ≤ 2 * (n : ℝ) ^ 2 / (D₁ * D₂) := by
    dsimp only [Y₁]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hY₂_lo : (n : ℝ) ^ 2 / (D₁ * D₂) ≤ Y₂ := by
    dsimp only [Y₂]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    push_cast; nlinarith
  have hY₂_hi : Y₂ ≤ 2 * (n : ℝ) ^ 2 / (D₁ * D₂) := by
    dsimp only [Y₂]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast; nlinarith
  have hdecomp : (hyperbolaCount n D₁ D₂ : ℝ) - 2 * Real.log 2 * (n : ℝ) / ((D₁ : ℝ) * (D₂ : ℝ)) =
      (2 * (n : ℝ) / ((D₁ : ℝ) * (D₂ : ℝ))) * (∑ u ∈ Ioc A B, (1 / (u : ℝ)) - Real.log 2) -
      (∑ u ∈ Ioc A B, (Int.fract (Y₂ / (u : ℝ)) - 1 / 2)) +
      (∑ u ∈ Ioc A B, (Int.fract (Y₁ / (u : ℝ)) - 1 / 2)) := by
    rw [hyperbolaCount_eq_sum_floor n D₁ D₂ hD₁ hD₂]
    have hpt : ∀ u ∈ Ioc A B,
        ((((n ^ 2 + 2 * n) / (D₁ * D₂ * u) : ℕ) : ℝ) - ((n ^ 2 / (D₁ * D₂ * u) : ℕ) : ℝ)) =
          (2 * (n : ℝ) / ((D₁ : ℝ) * (D₂ : ℝ))) * (1 / (u : ℝ)) -
          (Int.fract (Y₂ / (u : ℝ)) - 1 / 2) + (Int.fract (Y₁ / (u : ℝ)) - 1 / 2) := by
      intro u hu
      rw [mem_Ioc] at hu
      have hu1 : 1 ≤ u := by omega
      have hd1 : 1 ≤ D₁ * D₂ * u := Nat.mul_pos (Nat.mul_pos hD₁ hD₂) hu1
      rw [nat_div_cast_eq (n ^ 2 + 2 * n) (D₁ * D₂ * u) hd1,
          nat_div_cast_eq (n ^ 2) (D₁ * D₂ * u) hd1]
      have harg1 : ((n ^ 2 : ℕ) : ℝ) / ((D₁ * D₂ * u : ℕ) : ℝ) = Y₁ / (u : ℝ) := by
        dsimp only [Y₁]; push_cast; ring
      have harg2 : ((n ^ 2 + 2 * n : ℕ) : ℝ) / ((D₁ * D₂ * u : ℕ) : ℝ) = Y₂ / (u : ℝ) := by
        dsimp only [Y₂]; push_cast; ring
      rw [harg1, harg2]
      dsimp only [Y₁, Y₂]
      push_cast; ring
    rw [sum_congr rfl hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    ring
  have hmain_err : |(2 * (n : ℝ) / ((D₁ : ℝ) * (D₂ : ℝ))) *
      (∑ u ∈ Ioc A B, (1 / (u : ℝ)) - Real.log 2)| ≤ 8 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hinv := sum_inv_Ioc_sub_log_two A B hA1 hAB1 hAB2
    have hAinv : 1 / (A : ℝ) ≤ 4 * (D₁ : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      rw [div_le_iff₀ (by positivity)] at hAlo
      linarith
    calc (2 * (n : ℝ) / ((D₁ : ℝ) * (D₂ : ℝ))) * |∑ u ∈ Ioc A B, (1 / (u : ℝ)) - Real.log 2|
        ≤ (2 * (n : ℝ) / ((D₁ : ℝ) * (D₂ : ℝ))) * (1 / (A : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ ≤ (2 * (n : ℝ) / ((D₁ : ℝ) * (D₂ : ℝ))) * (4 * (D₁ : ℝ) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hAinv (by positivity)
      _ = 8 / (D₂ : ℝ) := by
          have hn0 : (n : ℝ) ≠ 0 := by positivity
          have hd10 : (D₁ : ℝ) ≠ 0 := by positivity
          field_simp [hn0, hd10]; ring
      _ ≤ 8 := div_le_self (by norm_num) (by exact_mod_cast hD₂)
  have hs1 := hyperbola_sawtooth_sum_bound n D₁ D₂ M Y₁ hn hD₁ hD₂ hM hM2n h64 hY₁_lo hY₁_hi hLam
  have hs2 := hyperbola_sawtooth_sum_bound n D₁ D₂ M Y₂ hn hD₁ hD₂ hM hM2n h64 hY₂_lo hY₂_hi hLam
  change |∑ u ∈ Ioc A B, (Int.fract (Y₁ / (u : ℝ)) - 1 / 2)| ≤ _ at hs1
  change |∑ u ∈ Ioc A B, (Int.fract (Y₂ / (u : ℝ)) - 1 / 2)| ≤ _ at hs2
  rw [hdecomp]
  have htri1 := abs_add_le ((2 * (n : ℝ) / ((D₁ : ℝ) * (D₂ : ℝ))) *
    (∑ u ∈ Ioc A B, (1 / (u : ℝ)) - Real.log 2) -
    (∑ u ∈ Ioc A B, (Int.fract (Y₂ / (u : ℝ)) - 1 / 2)))
    (∑ u ∈ Ioc A B, (Int.fract (Y₁ / (u : ℝ)) - 1 / 2))
  have htri2 := abs_sub ((2 * (n : ℝ) / ((D₁ : ℝ) * (D₂ : ℝ))) *
    (∑ u ∈ Ioc A B, (1 / (u : ℝ)) - Real.log 2))
    (∑ u ∈ Ioc A B, (Int.fract (Y₂ / (u : ℝ)) - 1 / 2))
  have h2div : 2 * ((n : ℝ) / (M : ℝ)) = 2 * (n : ℝ) / (M : ℝ) := by ring
  linarith

/-! ### Section 4: 1D Selberg Weights and 2D Selberg Sieve -/

noncomputable def selbergS (D : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 D, if Squarefree k then (1 : ℝ) / (Nat.totient k : ℝ) else 0

noncomputable def selbergY (D k : ℕ) : ℝ :=
  if k ∈ Icc 1 D then
    (ArithmeticFunction.moebius k : ℝ) / ((Nat.totient k : ℝ) * selbergS D)
  else 0

noncomputable def selbergLam (D a : ℕ) : ℝ :=
  if a ∈ Icc 1 D then
    (a : ℝ) * ∑ r ∈ Icc 1 (D / a), (ArithmeticFunction.moebius r : ℝ) * selbergY D (a * r)
  else 0

lemma selbergS_ge_one (D : ℕ) (hD : 1 ≤ D) : 1 ≤ selbergS D := by
  dsimp only [selbergS]
  have h1mem : (1 : ℕ) ∈ Icc 1 D := mem_Icc.mpr ⟨le_rfl, hD⟩
  have hle := single_le_sum (f := fun k => if Squarefree k then (1 : ℝ) / (Nat.totient k : ℝ) else 0)
    (fun k _ => by split_ifs <;> positivity) h1mem
  simpa [squarefree_one] using hle

lemma selbergS_pos (D : ℕ) (hD : 1 ≤ D) : 0 < selbergS D := by
  linarith [selbergS_ge_one D hD]

lemma moebius_sq_real (k : ℕ) :
    ((ArithmeticFunction.moebius k : ℝ) * (ArithmeticFunction.moebius k : ℝ)) =
      if Squarefree k then (1 : ℝ) else 0 := by
  by_cases hk : Squarefree k
  · simp only [hk, ↓reduceIte]
    have hsq := ArithmeticFunction.moebius_sq_eq_one_of_squarefree hk
    have hcast : ((ArithmeticFunction.moebius k : ℝ) ^ 2) = 1 := by exact_mod_cast hsq
    nlinarith
  · simp only [hk, ↓reduceIte, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hk,
      Int.cast_zero, mul_zero]

lemma selbergLam_one (D : ℕ) (hD : 1 ≤ D) : selbergLam D 1 = 1 := by
  have hSpos : 0 < selbergS D := selbergS_pos D hD
  have h1mem : (1 : ℕ) ∈ Icc 1 D := mem_Icc.mpr ⟨le_rfl, hD⟩
  dsimp only [selbergLam]
  simp only [h1mem, ↓reduceIte, Nat.cast_one, one_mul, Nat.div_one]
  have hterm : ∀ r ∈ Icc 1 D,
      (ArithmeticFunction.moebius r : ℝ) * selbergY D r =
        (if Squarefree r then (1 : ℝ) / (Nat.totient r : ℝ) else 0) / selbergS D := by
    intro r hr
    dsimp only [selbergY]
    simp only [hr, ↓reduceIte]
    have hmul : (ArithmeticFunction.moebius r : ℝ) *
        ((ArithmeticFunction.moebius r : ℝ) / ((Nat.totient r : ℝ) * selbergS D)) =
        ((ArithmeticFunction.moebius r : ℝ) * (ArithmeticFunction.moebius r : ℝ)) /
          ((Nat.totient r : ℝ) * selbergS D) := by ring
    rw [hmul, moebius_sq_real]
    split_ifs <;> ring
  rw [sum_congr rfl hterm, ← sum_div]
  exact div_self hSpos.ne'

lemma sum_divisors_moebius_real (m : ℕ) (hm : 1 ≤ m) :
    ∑ r ∈ m.divisors, (ArithmeticFunction.moebius r : ℝ) = if m = 1 then 1 else 0 := by
  have hconv := congrArg (fun f : ArithmeticFunction ℤ => f m) ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.mul_apply] at hconv
  have hlhs : ∑ x ∈ m.divisorsAntidiagonal,
      ArithmeticFunction.moebius x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 =
      ∑ r ∈ m.divisors, ArithmeticFunction.moebius r := by
    rw [Nat.sum_divisorsAntidiagonal (fun a b =>
      ArithmeticFunction.moebius a * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) b)]
    refine sum_congr rfl fun r hr => ?_
    have hmne : m / r ≠ 0 := by
      rw [Nat.mem_divisors] at hr
      have : r ≤ m := Nat.le_of_dvd (by omega) hr.1
      have : 1 ≤ r := Nat.pos_of_dvd_of_pos hr.1 (by omega)
      exact (Nat.div_pos (by omega) (by omega)).ne'
    simp [ArithmeticFunction.zeta_apply, hmne]
  rw [hlhs, ArithmeticFunction.one_apply] at hconv
  have hcast : ((∑ r ∈ m.divisors, ArithmeticFunction.moebius r : ℤ) : ℝ) =
      ((if m = 1 then (1 : ℤ) else 0) : ℝ) := by exact_mod_cast hconv
  rw [Int.cast_sum] at hcast
  split_ifs at hcast ⊢ <;> simpa using hcast

lemma double_sum_moebius_collapse (N : ℕ) (hN : 1 ≤ N) (g : ℕ → ℝ) :
    ∑ u ∈ Icc 1 N, ∑ r ∈ Icc 1 (N / u), (ArithmeticFunction.moebius r : ℝ) * g (u * r) = g 1 := by
  have hpair : ∑ u ∈ Icc 1 N, ∑ r ∈ Icc 1 (N / u),
      (ArithmeticFunction.moebius r : ℝ) * g (u * r) =
      ∑ p ∈ ((Icc 1 N) ×ˢ (Icc 1 N)).filter (fun p => p.1 * p.2 ≤ N),
        (ArithmeticFunction.moebius p.2 : ℝ) * g (p.1 * p.2) := by
    rw [sum_filter, sum_product]
    refine sum_congr rfl fun u hu => ?_
    rw [mem_Icc] at hu
    rw [← sum_filter]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext r
    simp only [mem_Icc, mem_filter]
    constructor
    · intro hr
      have hmul : u * r ≤ N := by
        have := (Nat.le_div_iff_mul_le (by omega : 0 < u)).mp hr.2
        linarith
      exact ⟨⟨hr.1, by nlinarith⟩, hmul⟩
    · intro hr
      refine ⟨hr.1.1, (Nat.le_div_iff_mul_le (by omega : 0 < u)).mpr (by linarith [hr.2])⟩
  have hsigma : ∑ p ∈ ((Icc 1 N) ×ˢ (Icc 1 N)).filter (fun p => p.1 * p.2 ≤ N),
      (ArithmeticFunction.moebius p.2 : ℝ) * g (p.1 * p.2) =
      ∑ q ∈ (Icc 1 N).sigma Nat.divisors, (ArithmeticFunction.moebius q.2 : ℝ) * g q.1 := by
    refine sum_nbij' (fun p => ⟨p.1 * p.2, p.2⟩) (fun q => (q.1 / q.2, q.2)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_product, mem_Icc, mem_sigma, Nat.mem_divisors] at hp ⊢
      exact ⟨⟨by nlinarith, hp.2⟩, dvd_mul_left p.2 p.1, by nlinarith⟩
    · intro q hq
      simp only [mem_sigma, mem_Icc, Nat.mem_divisors, mem_filter, mem_product] at hq ⊢
      have hq2pos : 1 ≤ q.2 := Nat.pos_of_dvd_of_pos hq.2.1 (by omega)
      have hq2le : q.2 ≤ q.1 := Nat.le_of_dvd (by omega) hq.2.1
      have hdiv_pos : 1 ≤ q.1 / q.2 := Nat.div_pos hq2le (by omega)
      have hmul : q.1 / q.2 * q.2 = q.1 := Nat.div_mul_cancel hq.2.1
      exact ⟨⟨⟨hdiv_pos, (Nat.div_le_self q.1 q.2).trans hq.1.2⟩, ⟨hq2pos, hq2le.trans hq.1.2⟩⟩,
        by omega⟩
    · intro p hp
      simp only [mem_filter, mem_product, mem_Icc] at hp
      ext
      · exact Nat.mul_div_cancel p.1 (by omega)
      · rfl
    · intro q hq
      simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at hq
      ext
      · exact Nat.div_mul_cancel hq.2.1
      · rfl
    · intro _ _; rfl
  rw [hpair, hsigma, sum_sigma]
  have hinner : ∀ m ∈ Icc 1 N,
      ∑ r ∈ m.divisors, (ArithmeticFunction.moebius r : ℝ) * g m = if m = 1 then g 1 else 0 := by
    intro m hm
    rw [mem_Icc] at hm
    rw [← sum_mul, sum_divisors_moebius_real m hm.1]
    split_ifs with h1
    · subst h1; ring
    · ring
  rw [sum_congr rfl hinner, sum_ite_eq']
  simp [mem_Icc.mpr ⟨le_rfl, hN⟩]

lemma selberg_mobius_inv (D k : ℕ) (hk : k ∈ Icc 1 D) :
    ∑ a ∈ (Icc 1 D).filter (fun a => k ∣ a), selbergLam D a / (a : ℝ) = selbergY D k := by
  rw [mem_Icc] at hk
  have hbij : ∑ a ∈ (Icc 1 D).filter (fun a => k ∣ a), selbergLam D a / (a : ℝ) =
      ∑ u ∈ Icc 1 (D / k), ∑ r ∈ Icc 1 ((D / k) / u),
        (ArithmeticFunction.moebius r : ℝ) * selbergY D (k * (u * r)) := by
    refine sum_nbij' (fun a => a / k) (fun u => k * u) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      simp only [mem_filter, mem_Icc] at ha ⊢
      have hpos : 1 ≤ a / k := Nat.div_pos (Nat.le_of_dvd (by omega) ha.2) (by omega)
      exact ⟨hpos, Nat.div_le_div_right ha.1.2⟩
    · intro u hu
      simp only [mem_filter, mem_Icc] at hu ⊢
      have hmul : u * k ≤ D := (Nat.le_div_iff_mul_le (by omega : 0 < k)).mp hu.2
      exact ⟨⟨by nlinarith, by linarith⟩, dvd_mul_right k u⟩
    · intro a ha
      simp only [mem_filter] at ha
      exact Nat.mul_div_cancel' ha.2
    · intro u _
      exact Nat.mul_div_cancel_left u (by omega)
    · intro a ha
      simp only [mem_filter, mem_Icc] at ha
      have ha_pos : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have ha_eq : k * (a / k) = a := Nat.mul_div_cancel' ha.2
      dsimp only [selbergLam]
      simp only [mem_Icc.mpr ha.1, ↓reduceIte]
      rw [mul_div_cancel_left₀ _ ha_pos, Nat.div_div_eq_div_mul, ha_eq]
      refine sum_congr rfl fun r _ => ?_
      have : k * (a / k * r) = a * r := by rw [← mul_assoc, ha_eq]
      rw [this]
  rw [hbij, double_sum_moebius_collapse (D / k) (Nat.div_pos hk.2 (by omega))
    (fun m => selbergY D (k * m)), mul_one]

lemma selberg_quadratic_eq (D : ℕ) (hD : 1 ≤ D) :
    ∑ a ∈ Icc 1 D, ∑ b ∈ Icc 1 D,
      selbergLam D a * selbergLam D b / (Nat.lcm a b : ℝ) = 1 / selbergS D := by
  have hSpos : 0 < selbergS D := selbergS_pos D hD
  have hpt : ∀ a ∈ Icc 1 D, ∀ b ∈ Icc 1 D,
      selbergLam D a * selbergLam D b / (Nat.lcm a b : ℝ) =
        ∑ k ∈ Icc 1 D, if k ∣ a ∧ k ∣ b then
          (Nat.totient k : ℝ) * (selbergLam D a / (a : ℝ)) * (selbergLam D b / (b : ℝ))
        else 0 := by
    intro a ha b hb
    rw [mem_Icc] at ha hb
    have hgl : (Nat.gcd a b : ℝ) * (Nat.lcm a b : ℝ) = (a : ℝ) * (b : ℝ) := by
      exact_mod_cast Nat.gcd_mul_lcm a b
    have hlcm_ne : (Nat.lcm a b : ℝ) ≠ 0 := by
      have : 0 < Nat.lcm a b := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
      positivity
    have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hinv : 1 / (Nat.lcm a b : ℝ) = (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) := by
      rw [div_eq_div_iff hlcm_ne (mul_ne_zero ha_ne hb_ne), one_mul]
      linarith [hgl]
    have htot : (Nat.gcd a b : ℝ) =
        ∑ k ∈ (Icc 1 D).filter (fun k => k ∣ a ∧ k ∣ b), (Nat.totient k : ℝ) := by
      have hdiv_eq : (Nat.gcd a b).divisors = (Icc 1 D).filter (fun k => k ∣ a ∧ k ∣ b) := by
        ext k
        simp only [Nat.mem_divisors, mem_filter, mem_Icc, Nat.dvd_gcd_iff]
        constructor
        · intro hk
          have hk1 : 1 ≤ k := Nat.pos_of_dvd_of_pos hk.1.1 (by omega)
          have hka : k ≤ a := Nat.le_of_dvd (by omega) hk.1.1
          exact ⟨⟨hk1, hka.trans ha.2⟩, hk.1⟩
        · intro hk
          have hgne : Nat.gcd a b ≠ 0 := (Nat.gcd_pos_of_pos_left b (by omega)).ne'
          exact ⟨hk.2, hgne⟩
      rw [← hdiv_eq, ← Nat.cast_sum, Nat.sum_totient]
    rw [← sum_filter, show selbergLam D a * selbergLam D b / (Nat.lcm a b : ℝ) =
        (selbergLam D a / (a : ℝ)) * (selbergLam D b / (b : ℝ)) * (Nat.gcd a b : ℝ) by
      calc selbergLam D a * selbergLam D b / (Nat.lcm a b : ℝ)
          = selbergLam D a * selbergLam D b * (1 / (Nat.lcm a b : ℝ)) := by ring
        _ = selbergLam D a * selbergLam D b * ((Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ))) := by
            rw [hinv]
        _ = (selbergLam D a / (a : ℝ)) * (selbergLam D b / (b : ℝ)) * (Nat.gcd a b : ℝ) := by
            ring]
    rw [htot, mul_sum]
    refine sum_congr rfl fun k _ => by ring
  calc ∑ a ∈ Icc 1 D, ∑ b ∈ Icc 1 D, selbergLam D a * selbergLam D b / (Nat.lcm a b : ℝ)
      = ∑ a ∈ Icc 1 D, ∑ b ∈ Icc 1 D, ∑ k ∈ Icc 1 D,
          if k ∣ a ∧ k ∣ b then
            (Nat.totient k : ℝ) * (selbergLam D a / (a : ℝ)) * (selbergLam D b / (b : ℝ))
          else 0 := sum_congr rfl fun a ha => sum_congr rfl fun b hb => hpt a ha b hb
    _ = ∑ k ∈ Icc 1 D, ∑ a ∈ Icc 1 D, ∑ b ∈ Icc 1 D,
          if k ∣ a ∧ k ∣ b then
            (Nat.totient k : ℝ) * (selbergLam D a / (a : ℝ)) * (selbergLam D b / (b : ℝ))
          else 0 := by
        have hstep : ∑ a ∈ Icc 1 D, ∑ b ∈ Icc 1 D, ∑ k ∈ Icc 1 D,
            (if k ∣ a ∧ k ∣ b then
              (Nat.totient k : ℝ) * (selbergLam D a / (a : ℝ)) * (selbergLam D b / (b : ℝ))
            else 0) =
            ∑ a ∈ Icc 1 D, ∑ k ∈ Icc 1 D, ∑ b ∈ Icc 1 D,
              (if k ∣ a ∧ k ∣ b then
                (Nat.totient k : ℝ) * (selbergLam D a / (a : ℝ)) * (selbergLam D b / (b : ℝ))
              else 0) :=
          sum_congr rfl fun a _ => sum_comm
        rw [hstep, sum_comm]
    _ = ∑ k ∈ Icc 1 D, (Nat.totient k : ℝ) * (selbergY D k) ^ 2 := by
        refine sum_congr rfl fun k hk => ?_
        have hfac : ∑ a ∈ Icc 1 D, ∑ b ∈ Icc 1 D,
            (if k ∣ a ∧ k ∣ b then
              (Nat.totient k : ℝ) * (selbergLam D a / (a : ℝ)) * (selbergLam D b / (b : ℝ))
            else 0) =
            (Nat.totient k : ℝ) *
              (∑ a ∈ (Icc 1 D).filter (fun a => k ∣ a), selbergLam D a / (a : ℝ)) *
              (∑ b ∈ (Icc 1 D).filter (fun b => k ∣ b), selbergLam D b / (b : ℝ)) := by
          calc ∑ a ∈ Icc 1 D, ∑ b ∈ Icc 1 D,
                (if k ∣ a ∧ k ∣ b then
                  (Nat.totient k : ℝ) * (selbergLam D a / (a : ℝ)) * (selbergLam D b / (b : ℝ))
                else 0)
              = ∑ a ∈ (Icc 1 D).filter (fun a => k ∣ a),
                  ∑ b ∈ (Icc 1 D).filter (fun b => k ∣ b),
                    (Nat.totient k : ℝ) * (selbergLam D a / (a : ℝ)) * (selbergLam D b / (b : ℝ)) := by
                rw [sum_filter]
                refine sum_congr rfl fun a _ => ?_
                by_cases hka : k ∣ a
                · simp only [hka, true_and, ↓reduceIte, sum_filter]
                · simp only [hka, false_and, ↓reduceIte, sum_const_zero]
            _ = ∑ a ∈ (Icc 1 D).filter (fun a => k ∣ a),
                  ((Nat.totient k : ℝ) * (selbergLam D a / (a : ℝ))) *
                    (∑ b ∈ (Icc 1 D).filter (fun b => k ∣ b), selbergLam D b / (b : ℝ)) := by
                refine sum_congr rfl fun a _ => (mul_sum ..).symm
            _ = (∑ a ∈ (Icc 1 D).filter (fun a => k ∣ a),
                  (Nat.totient k : ℝ) * (selbergLam D a / (a : ℝ))) *
                  (∑ b ∈ (Icc 1 D).filter (fun b => k ∣ b), selbergLam D b / (b : ℝ)) :=
                (sum_mul ..).symm
            _ = (Nat.totient k : ℝ) *
                  (∑ a ∈ (Icc 1 D).filter (fun a => k ∣ a), selbergLam D a / (a : ℝ)) *
                  (∑ b ∈ (Icc 1 D).filter (fun b => k ∣ b), selbergLam D b / (b : ℝ)) := by
                rw [← mul_sum]
        rw [hfac, selberg_mobius_inv D k hk]
        ring
    _ = 1 / selbergS D := by
        have hterm : ∀ k ∈ Icc 1 D,
            (Nat.totient k : ℝ) * (selbergY D k) ^ 2 =
              (if Squarefree k then (1 : ℝ) / (Nat.totient k : ℝ) else 0) / (selbergS D) ^ 2 := by
          intro k hk
          dsimp only [selbergY]
          simp only [hk, ↓reduceIte]
          rw [mem_Icc] at hk
          have hphi_pos : (0 : ℝ) < Nat.totient k := by
            have := Nat.totient_pos.mpr (show 0 < k by omega)
            positivity
          have hsq : (Nat.totient k : ℝ) *
              ((ArithmeticFunction.moebius k : ℝ) / ((Nat.totient k : ℝ) * selbergS D)) ^ 2 =
              ((ArithmeticFunction.moebius k : ℝ) * (ArithmeticFunction.moebius k : ℝ)) /
                ((Nat.totient k : ℝ) * (selbergS D) ^ 2) := by
            field_simp [hphi_pos.ne', hSpos.ne']
          rw [hsq, moebius_sq_real]
          split_ifs <;> ring
        rw [sum_congr rfl hterm, ← sum_div]
        change selbergS D / (selbergS D) ^ 2 = 1 / selbergS D
        field_simp [hSpos.ne']

lemma sum_inv_totient_divisors (a : ℕ) (ha : Squarefree a) :
    ∑ d ∈ a.divisors, (1 : ℝ) / (Nat.totient d : ℝ) = (a : ℝ) / (Nat.totient a : ℝ) := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    have ha0 : a ≠ 0 := ha.ne_zero
    by_cases ha1 : a = 1
    · subst ha1; simp
    · let p := a.minFac
      have hp : p.Prime := Nat.minFac_prime ha1
      have hpa : p ∣ a := Nat.minFac_dvd a
      let b := a / p
      have hab : a = p * b := (Nat.mul_div_cancel' hpa).symm
      have hb_lt : b < a := Nat.div_lt_self (by omega) hp.one_lt
      have hb_sf : Squarefree b := ha.squarefree_of_dvd (by rw [hab]; exact dvd_mul_left b p)
      have hcop : Nat.Coprime p b := hp.coprime_iff_not_dvd.mpr fun hpb => by
        have hpp : p * p ∣ a := by rw [hab]; exact mul_dvd_mul_left p hpb
        exact hp.ne_one (Nat.isUnit_iff.mp (ha p hpp))
      have hdiv_split : a.divisors = b.divisors ∪ b.divisors.image (p * ·) := by
        ext d
        simp only [Nat.mem_divisors, mem_union, mem_image]
        constructor
        · intro ⟨hda, _⟩
          by_cases hpd : p ∣ d
          · right
            refine ⟨d / p, ⟨?_, hb_sf.ne_zero⟩, Nat.mul_div_cancel' hpd⟩
            rw [hab] at hda
            have hmul : p * (d / p) ∣ p * b := by rwa [Nat.mul_div_cancel' hpd]
            exact (mul_dvd_mul_iff_left hp.ne_zero).mp hmul
          · left
            rw [hab] at hda
            exact ⟨(hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hda, hb_sf.ne_zero⟩
        · rintro (⟨hdb, _⟩ | ⟨e, ⟨heb, _⟩, rfl⟩)
          · exact ⟨by rw [hab]; exact dvd_mul_of_dvd_right hdb p, ha0⟩
          · exact ⟨by rw [hab]; exact mul_dvd_mul_left p heb, ha0⟩
      have hdisj : Disjoint b.divisors (b.divisors.image (p * ·)) := by
        rw [disjoint_left]
        intro d hdb hdim
        rw [Nat.mem_divisors] at hdb
        rw [mem_image] at hdim
        rcases hdim with ⟨e, _, rfl⟩
        exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (dvd_trans (dvd_mul_right p e) hdb.1))
      have hinj : Set.InjOn (p * ·) (b.divisors : Set ℕ) := fun _ _ _ _ h =>
        mul_left_cancel₀ hp.ne_zero h
      have hsum_img : ∑ d ∈ b.divisors.image (p * ·), (1 : ℝ) / (Nat.totient d : ℝ) =
          (1 / (Nat.totient p : ℝ)) * ∑ e ∈ b.divisors, (1 : ℝ) / (Nat.totient e : ℝ) := by
        rw [sum_image (fun x hx y hy h => hinj hx hy h), mul_sum]
        refine sum_congr rfl fun e he => ?_
        rw [Nat.mem_divisors] at he
        have hce : Nat.Coprime p e := hcop.coprime_dvd_right he.1
        rw [Nat.totient_mul hce, Nat.cast_mul]
        ring
      rw [hdiv_split, sum_union hdisj, hsum_img, ih b hb_lt hb_sf]
      have hphi_p : (Nat.totient p : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
      have hphi_p_pos : (0 : ℝ) < Nat.totient p := by
        have := Nat.totient_pos.mpr hp.pos; positivity
      have hphi_b_pos : (0 : ℝ) < Nat.totient b := by
        have := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hb_sf.ne_zero); positivity
      rw [hab, Nat.totient_mul hcop, Nat.cast_mul, Nat.cast_mul]
      have h1p : (1 : ℝ) + 1 / (Nat.totient p : ℝ) = (p : ℝ) / (Nat.totient p : ℝ) := by
        field_simp [hphi_p_pos.ne']
        linarith
      calc (b : ℝ) / (Nat.totient b : ℝ) +
            1 / (Nat.totient p : ℝ) * ((b : ℝ) / (Nat.totient b : ℝ))
          = (1 + 1 / (Nat.totient p : ℝ)) * ((b : ℝ) / (Nat.totient b : ℝ)) := by ring
        _ = ((p : ℝ) / (Nat.totient p : ℝ)) * ((b : ℝ) / (Nat.totient b : ℝ)) := by rw [h1p]
        _ = (p : ℝ) * (b : ℝ) / ((Nat.totient p : ℝ) * (Nat.totient b : ℝ)) := by ring

lemma abs_selbergLam_le_one (D a : ℕ) (hD : 1 ≤ D) : |selbergLam D a| ≤ 1 := by
  have hSpos : 0 < selbergS D := selbergS_pos D hD
  by_cases ha_mem : a ∈ Icc 1 D
  · by_cases ha_sf : Squarefree a
    · have ha_bounds := mem_Icc.mp ha_mem
      have hphi_a_pos : (0 : ℝ) < Nat.totient a := by
        have := Nat.totient_pos.mpr (show 0 < a by omega); positivity
      have hsf_mul : ∀ r ∈ Icc 1 (D / a),
          Squarefree (a * r) ↔ Squarefree r ∧ Nat.Coprime a r := by
        intro r _
        constructor
        · intro har
          refine ⟨har.squarefree_of_dvd (dvd_mul_left r a), ?_⟩
          have hg : Nat.gcd a r * Nat.gcd a r ∣ a * r :=
            mul_dvd_mul (Nat.gcd_dvd_left a r) (Nat.gcd_dvd_right a r)
          exact Nat.isUnit_iff.mp (har _ hg)
        · rintro ⟨hr, hcop⟩
          exact (Nat.squarefree_mul hcop).mpr ⟨ha_sf, hr⟩
      let R := (Icc 1 (D / a)).filter (fun r => Squarefree r ∧ Nat.Coprime a r)
      have hlam_eq : selbergLam D a =
          ((a : ℝ) * (ArithmeticFunction.moebius a : ℝ) / ((Nat.totient a : ℝ) * selbergS D)) *
            ∑ r ∈ R, (1 : ℝ) / (Nat.totient r : ℝ) := by
        dsimp only [selbergLam]
        simp only [ha_mem, ↓reduceIte]
        rw [mul_sum, sum_filter]
        rw [mul_sum]
        refine sum_congr rfl fun r hr => ?_
        have hr_b := mem_Icc.mp hr
        have har_mem : a * r ∈ Icc 1 D := by
          rw [mem_Icc]
          have hmul : r * a ≤ D := (Nat.le_div_iff_mul_le (by omega : 0 < a)).mp hr_b.2
          exact ⟨by nlinarith, by linarith⟩
        dsimp only [selbergY]
        simp only [har_mem, ↓reduceIte]
        by_cases hrc : Squarefree r ∧ Nat.Coprime a r
        · rw [ite_eq_left_iff.mpr (fun h => absurd hrc h)]
          have hmu_mul : ArithmeticFunction.moebius (a * r) =
              ArithmeticFunction.moebius a * ArithmeticFunction.moebius r :=
            ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hrc.2
          have hmu_r2 : (ArithmeticFunction.moebius r : ℝ) * (ArithmeticFunction.moebius r : ℝ) = 1 := by
            rw [moebius_sq_real]
            simp only [hrc.1, ↓reduceIte]
          rw [hmu_mul, Int.cast_mul, Nat.totient_mul hrc.2, Nat.cast_mul]
          have h1 : (a : ℝ) * ((ArithmeticFunction.moebius r : ℝ) *
              (((ArithmeticFunction.moebius a : ℝ) * (ArithmeticFunction.moebius r : ℝ)) /
                ((Nat.totient a : ℝ) * (Nat.totient r : ℝ) * selbergS D))) =
              ((ArithmeticFunction.moebius r : ℝ) * (ArithmeticFunction.moebius r : ℝ)) *
                ((a : ℝ) * (ArithmeticFunction.moebius a : ℝ) /
                  ((Nat.totient a : ℝ) * selbergS D) * (1 / (Nat.totient r : ℝ))) := by ring
          rw [h1, hmu_r2, one_mul]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hrc), mul_zero]
          have hnsf : ¬ Squarefree (a * r) := fun h => hrc ((hsf_mul r hr).mp h)
          rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsf]
          simp
      have habs_mu : |(ArithmeticFunction.moebius a : ℝ)| = 1 := by
        have h := ArithmeticFunction.abs_moebius_eq_one_of_squarefree ha_sf
        exact_mod_cast h
      have hsum_nn : 0 ≤ ∑ r ∈ R, (1 : ℝ) / (Nat.totient r : ℝ) :=
        sum_nonneg fun _ _ => by positivity
      have ha_rpos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
      have habs_lam : |selbergLam D a| =
          (1 / selbergS D) * (((a : ℝ) / (Nat.totient a : ℝ)) *
            ∑ r ∈ R, (1 : ℝ) / (Nat.totient r : ℝ)) := by
        rw [hlam_eq, abs_mul, abs_div, abs_mul, habs_mu, abs_of_pos ha_rpos,
          abs_of_pos (by positivity), abs_of_nonneg hsum_nn]
        ring
      have hprod_le : ((a : ℝ) / (Nat.totient a : ℝ)) * ∑ r ∈ R, (1 : ℝ) / (Nat.totient r : ℝ) ≤
          selbergS D := by
        rw [← sum_inv_totient_divisors a ha_sf, sum_mul_sum]
        have hpair : ∑ d ∈ a.divisors, ∑ r ∈ R, (1 : ℝ) / (Nat.totient d : ℝ) * ((1 : ℝ) / (Nat.totient r : ℝ)) =
            ∑ p ∈ a.divisors ×ˢ R, (1 : ℝ) / (Nat.totient (p.1 * p.2) : ℝ) := by
          rw [sum_product]
          refine sum_congr rfl fun d hd => sum_congr rfl fun r hr => ?_
          rw [Nat.mem_divisors] at hd
          have hcop : Nat.Coprime d r := (mem_filter.mp hr).2.2.coprime_dvd_left hd.1
          rw [Nat.totient_mul hcop, Nat.cast_mul]; ring
        rw [hpair]
        have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) (↑(a.divisors ×ˢ R) : Set (ℕ × ℕ)) := by
          intro p₁ hp₁ p₂ hp₂ heq
          dsimp only at heq
          have hp₁' := mem_product.mp (mem_coe.mp hp₁)
          have hp₂' := mem_product.mp (mem_coe.mp hp₂)
          have hd1 : p₁.1 ∣ a := (Nat.mem_divisors.mp hp₁'.1).1
          have hd2 : p₂.1 ∣ a := (Nat.mem_divisors.mp hp₂'.1).1
          have hc1 : Nat.Coprime a p₁.2 := (mem_filter.mp hp₁'.2).2.2
          have hc2 : Nat.Coprime a p₂.2 := (mem_filter.mp hp₂'.2).2.2
          have hd12 : p₁.1 ∣ p₂.1 :=
            (hc2.coprime_dvd_left hd1).dvd_of_dvd_mul_right ⟨p₁.2, by linarith⟩
          have hd21 : p₂.1 ∣ p₁.1 :=
            (hc1.coprime_dvd_left hd2).dvd_of_dvd_mul_right ⟨p₂.2, by linarith⟩
          have h1eq : p₁.1 = p₂.1 := Nat.dvd_antisymm hd12 hd21
          have h1pos : p₁.1 ≠ 0 := (Nat.pos_of_dvd_of_pos hd1 (by omega)).ne'
          have h2eq : p₁.2 = p₂.2 := mul_left_cancel₀ h1pos (h1eq ▸ heq)
          exact Prod.ext h1eq h2eq
        have hsub : (a.divisors ×ˢ R).image (fun p => p.1 * p.2) ⊆ (Icc 1 D).filter Squarefree := by
          intro k hk
          rw [mem_image] at hk
          rcases hk with ⟨p, hp, rfl⟩
          simp only [mem_product, Nat.mem_divisors, mem_filter, mem_Icc, R] at hp ⊢
          have hp1_pos : 1 ≤ p.1 := Nat.pos_of_dvd_of_pos hp.1.1 (by omega)
          have hp1_le : p.1 ≤ a := Nat.le_of_dvd (by omega) hp.1.1
          have hmul : p.1 * p.2 ≤ D := by
            have h1 : p.1 * p.2 ≤ a * p.2 := Nat.mul_le_mul_right p.2 hp1_le
            have h2 : a * p.2 ≤ D := by
              have := (Nat.le_div_iff_mul_le (by omega : 0 < a)).mp hp.2.1.2
              linarith
            omega
          have hcop : Nat.Coprime p.1 p.2 := hp.2.2.2.coprime_dvd_left hp.1.1
          have hsf1 : Squarefree p.1 := ha_sf.squarefree_of_dvd hp.1.1
          exact ⟨⟨by nlinarith, hmul⟩, (Nat.squarefree_mul hcop).mpr ⟨hsf1, hp.2.2.1⟩⟩
        calc ∑ p ∈ a.divisors ×ˢ R, (1 : ℝ) / (Nat.totient (p.1 * p.2) : ℝ)
            = ∑ k ∈ (a.divisors ×ˢ R).image (fun p => p.1 * p.2),
                (1 : ℝ) / (Nat.totient k : ℝ) :=
              (sum_image (f := fun k => (1 : ℝ) / (Nat.totient k : ℝ))
                (g := fun p : ℕ × ℕ => p.1 * p.2) (fun x hx y hy h => hinj hx hy h)).symm
          _ ≤ ∑ k ∈ (Icc 1 D).filter Squarefree, (1 : ℝ) / (Nat.totient k : ℝ) :=
              sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          _ = selbergS D := by dsimp only [selbergS]; rw [sum_filter]
      rw [habs_lam]
      calc (1 / selbergS D) * (((a : ℝ) / (Nat.totient a : ℝ)) * ∑ r ∈ R, (1 : ℝ) / (Nat.totient r : ℝ))
          ≤ (1 / selbergS D) * selbergS D := mul_le_mul_of_nonneg_left hprod_le (by positivity)
        _ = 1 := one_div_mul_cancel hSpos.ne'
    · have hzero : selbergLam D a = 0 := by
        dsimp only [selbergLam]
        simp only [ha_mem, ↓reduceIte]
        have hall : ∀ r ∈ Icc 1 (D / a),
            (ArithmeticFunction.moebius r : ℝ) * selbergY D (a * r) = 0 := by
          intro r _
          dsimp only [selbergY]
          split_ifs with hmem
          · have hnsf : ¬ Squarefree (a * r) := fun h =>
              ha_sf (h.squarefree_of_dvd (dvd_mul_right a r))
            rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsf]
            simp
          · simp
        rw [sum_eq_zero hall, mul_zero]
      rw [hzero, abs_zero]; norm_num
  · have hzero : selbergLam D a = 0 := by dsimp only [selbergLam]; simp [ha_mem]
    rw [hzero, abs_zero]; norm_num

lemma geom_inv_prime_sum_le (p D : ℕ) (hp : p.Prime) :
    ∑ j ∈ range (D + 1), (1 / (p : ℝ)) ^ j ≤ (p : ℝ) / ((p : ℝ) - 1) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < p := by linarith
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hne : (1 / (p : ℝ)) ≠ 1 := by
    intro h
    have : (p : ℝ) = 1 := by field_simp [hp_pos.ne'] at h; linarith
    linarith
  rw [geom_sum_eq hne]
  have hpow_nn : (0 : ℝ) ≤ (1 / (p : ℝ)) ^ (D + 1) := by positivity
  have hnum_eq : ((1 / (p : ℝ)) ^ (D + 1) - 1) / ((1 / (p : ℝ)) - 1) =
      (1 - (1 / (p : ℝ)) ^ (D + 1)) / (1 - 1 / (p : ℝ)) := by
    rw [← neg_div_neg_eq]; ring
  rw [hnum_eq]
  have h1sub : (1 : ℝ) - 1 / (p : ℝ) = ((p : ℝ) - 1) / (p : ℝ) := by
    field_simp [hp_pos.ne']
  rw [h1sub]
  have hle : (1 - (1 / (p : ℝ)) ^ (D + 1)) / (((p : ℝ) - 1) / (p : ℝ)) ≤
      1 / (((p : ℝ) - 1) / (p : ℝ)) :=
    div_le_div_of_nonneg_right (by linarith) (div_nonneg hp1_pos.le hp_pos.le)
  have heq : 1 / (((p : ℝ) - 1) / (p : ℝ)) = (p : ℝ) / ((p : ℝ) - 1) := by
    field_simp [hp_pos.ne', hp1_pos.ne']
  linarith

lemma sum_smooth_inv_le (k D : ℕ) (hk : Squarefree k) :
    ∑ t ∈ (Icc 1 D).filter (fun t => t.primeFactors ⊆ k.primeFactors), (1 : ℝ) / (t : ℝ) ≤
      (k : ℝ) / (Nat.totient k : ℝ) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hk0 : k ≠ 0 := hk.ne_zero
    by_cases hk1 : k = 1
    · subst hk1
      have hsub : (Icc 1 D).filter (fun t => t.primeFactors ⊆ (1 : ℕ).primeFactors) ⊆ {1} := by
        intro t ht
        simp only [mem_filter, mem_Icc, Nat.primeFactors_one, subset_empty, mem_singleton] at ht ⊢
        by_contra ht1
        have hmp : t.minFac ∈ t.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime ht1, Nat.minFac_dvd t, by omega⟩
        rw [ht.2] at hmp
        exact notMem_empty _ hmp
      calc ∑ t ∈ (Icc 1 D).filter (fun t => t.primeFactors ⊆ (1 : ℕ).primeFactors), (1 : ℝ) / (t : ℝ)
          ≤ ∑ t ∈ ({1} : Finset ℕ), (1 : ℝ) / (t : ℝ) :=
            sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = (1 : ℝ) / (Nat.totient 1 : ℝ) := by simp
    · let p := k.minFac
      have hp : p.Prime := Nat.minFac_prime hk1
      have hpk : p ∣ k := Nat.minFac_dvd k
      let b := k / p
      have hkb : k = p * b := (Nat.mul_div_cancel' hpk).symm
      have hb_lt : b < k := Nat.div_lt_self (by omega) hp.one_lt
      have hb_sf : Squarefree b := hk.squarefree_of_dvd (by rw [hkb]; exact dvd_mul_left b p)
      have hcop : Nat.Coprime p b := hp.coprime_iff_not_dvd.mpr fun hpb => by
        have hpp : p * p ∣ k := by rw [hkb]; exact mul_dvd_mul_left p hpb
        exact hp.ne_one (Nat.isUnit_iff.mp (hk p hpp))
      let T := (Icc 1 D).filter (fun t => t.primeFactors ⊆ k.primeFactors)
      let U := (Icc 1 D).filter (fun u => u.primeFactors ⊆ b.primeFactors)
      let φm : ℕ → ℕ × ℕ := fun t => (t.factorization p, t / p ^ (t.factorization p))
      have hinj : Set.InjOn φm (T : Set ℕ) := by
        intro t₁ _ t₂ _ heq
        have h1 : t₁.factorization p = t₂.factorization p := congrArg Prod.fst heq
        have h2 : t₁ / p ^ (t₁.factorization p) = t₂ / p ^ (t₂.factorization p) :=
          congrArg Prod.snd heq
        have hd1 : p ^ (t₁.factorization p) ∣ t₁ := Nat.ordProj_dvd t₁ p
        have hd2 : p ^ (t₂.factorization p) ∣ t₂ := Nat.ordProj_dvd t₂ p
        calc t₁ = p ^ (t₁.factorization p) * (t₁ / p ^ (t₁.factorization p)) :=
              (Nat.mul_div_cancel' hd1).symm
          _ = p ^ (t₂.factorization p) * (t₂ / p ^ (t₂.factorization p)) := by rw [h2, h1]
          _ = t₂ := Nat.mul_div_cancel' hd2
      have hmaps : T.image φm ⊆ range (D + 1) ×ˢ U := by
        intro x hx
        rw [mem_image] at hx
        rcases hx with ⟨t, ht, rfl⟩
        simp only [T, U, mem_filter, mem_Icc, mem_product, mem_range] at ht ⊢
        have ht0 : t ≠ 0 := by omega
        have hdvd : p ^ (t.factorization p) ∣ t := Nat.ordProj_dvd t p
        have hpow_le : p ^ (t.factorization p) ≤ t := Nat.le_of_dvd (by omega) hdvd
        have hj_lt : t.factorization p < D + 1 := by
          have h1 : t.factorization p < 2 ^ (t.factorization p) := Nat.lt_two_pow_self
          have h2 : 2 ^ (t.factorization p) ≤ p ^ (t.factorization p) :=
            Nat.pow_le_pow_left hp.two_le _
          omega
        refine ⟨hj_lt, ⟨?_, Nat.div_le_self t _ |>.trans ht.1.2⟩, ?_⟩
        · exact Nat.div_pos hpow_le (pow_pos hp.pos _)
        · intro q hq
          rw [Nat.mem_primeFactors] at hq
          have hqt : q ∣ t := dvd_trans hq.2.1 (Nat.div_dvd_of_dvd hdvd)
          have hqk : q ∈ k.primeFactors := ht.2 (Nat.mem_primeFactors.mpr ⟨hq.1, hqt, ht0⟩)
          rw [hkb, Nat.primeFactors_mul hp.ne_zero hb_sf.ne_zero, Nat.Prime.primeFactors hp,
            mem_union, mem_singleton] at hqk
          rcases hqk with rfl | hqb
          · exact absurd hq.2.1 (Nat.not_dvd_ordCompl hp ht0)
          · exact hqb
      have hterm_eq : ∀ t ∈ T, (1 : ℝ) / (t : ℝ) =
          (1 / (p : ℝ)) ^ (φm t).1 * ((1 : ℝ) / ((φm t).2 : ℝ)) := by
        intro t _
        have hdvd : p ^ (t.factorization p) ∣ t := Nat.ordProj_dvd t p
        have hmul : t = p ^ (t.factorization p) * (t / p ^ (t.factorization p)) :=
          (Nat.mul_div_cancel' hdvd).symm
        conv_lhs => rw [hmul]
        dsimp only [φm]
        push_cast
        rw [one_div_pow]
        ring
      have hsum_le : ∑ t ∈ T, (1 : ℝ) / (t : ℝ) ≤
          (∑ j ∈ range (D + 1), (1 / (p : ℝ)) ^ j) * ∑ u ∈ U, (1 : ℝ) / (u : ℝ) := by
        calc ∑ t ∈ T, (1 : ℝ) / (t : ℝ)
            = ∑ t ∈ T, (1 / (p : ℝ)) ^ (φm t).1 * ((1 : ℝ) / ((φm t).2 : ℝ)) :=
              sum_congr rfl hterm_eq
          _ = ∑ x ∈ T.image φm, (1 / (p : ℝ)) ^ x.1 * ((1 : ℝ) / (x.2 : ℝ)) :=
              (sum_image (f := fun x : ℕ × ℕ => (1 / (p : ℝ)) ^ x.1 * ((1 : ℝ) / (x.2 : ℝ)))
                (g := φm) (fun x hx y hy h => hinj hx hy h)).symm
          _ ≤ ∑ x ∈ range (D + 1) ×ˢ U, (1 / (p : ℝ)) ^ x.1 * ((1 : ℝ) / (x.2 : ℝ)) :=
              sum_le_sum_of_subset_of_nonneg hmaps (fun _ _ _ => by positivity)
          _ = (∑ j ∈ range (D + 1), (1 / (p : ℝ)) ^ j) * ∑ u ∈ U, (1 : ℝ) / (u : ℝ) := by
              rw [sum_product, sum_mul_sum]
      have hphi_p : (Nat.totient p : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
      have hgeom := geom_inv_prime_sum_le p D hp
      have hih := ih b hb_lt hb_sf
      have hU_nn : 0 ≤ ∑ u ∈ U, (1 : ℝ) / (u : ℝ) := sum_nonneg fun _ _ => by positivity
      have hp_ge2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hphi_b_pos : (0 : ℝ) < Nat.totient b := by
        have := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hb_sf.ne_zero); positivity
      calc ∑ t ∈ T, (1 : ℝ) / (t : ℝ)
          ≤ (∑ j ∈ range (D + 1), (1 / (p : ℝ)) ^ j) * ∑ u ∈ U, (1 : ℝ) / (u : ℝ) := hsum_le
        _ ≤ ((p : ℝ) / ((p : ℝ) - 1)) * ((b : ℝ) / (Nat.totient b : ℝ)) :=
            mul_le_mul hgeom hih hU_nn (div_nonneg (by linarith) hp1_pos.le)
        _ = (k : ℝ) / (Nat.totient k : ℝ) := by
            rw [hkb, Nat.totient_mul hcop, Nat.cast_mul, Nat.cast_mul, hphi_p]
            field_simp [hp1_pos.ne', hphi_b_pos.ne']

lemma squarefree_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    rw [prod_insert hps]
    have hp : p.Prime := hS p (mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hs q hq)).mpr (fun h => hps (h ▸ hq))
    exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, ih hs⟩

lemma prime_dvd_prod_mem (S : Finset ℕ) (q : ℕ) (hq : q.Prime) (hdvd : q ∣ ∏ p ∈ S, p) :
    ∃ p ∈ S, q ∣ p := by
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty] at hdvd
    exact absurd hdvd hq.not_dvd_one
  | insert a s has ih =>
    rw [prod_insert has] at hdvd
    rcases hq.dvd_mul.mp hdvd with hqa | hqs
    · exact ⟨a, mem_insert_self a s, hqa⟩
    · rcases ih hqs with ⟨p, hps, hqp⟩
      exact ⟨p, mem_insert_of_mem hps, hqp⟩

lemma primeFactors_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).primeFactors = S := by
  ext q
  rw [Nat.mem_primeFactors]
  have hne : (∏ p ∈ S, p) ≠ 0 :=
    (Finset.prod_pos fun p hp => (hS p hp).pos).ne'
  constructor
  · rintro ⟨hq, hdvd, _⟩
    rcases prime_dvd_prod_mem S q hq hdvd with ⟨p, hpS, hqp⟩
    have hpeq : q = p := (Nat.prime_dvd_prime_iff_eq hq (hS p hpS)).mp hqp
    exact hpeq ▸ hpS
  · intro hqS
    exact ⟨hS q hqS, dvd_prod_of_mem _ hqS, hne⟩

lemma log_le_selbergS (D : ℕ) (hD : 1 ≤ D) : Real.log ((D + 1 : ℕ) : ℝ) ≤ selbergS D := by
  let rad : ℕ → ℕ := fun m => ∏ p ∈ m.primeFactors, p
  have hrad_sf : ∀ m, Squarefree (rad m) := fun m =>
    squarefree_prod_primes m.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)
  have hrad_pf : ∀ m, (rad m).primeFactors = m.primeFactors := fun m =>
    primeFactors_prod_primes m.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)
  have hmaps : ∀ m ∈ Icc 1 D, rad m ∈ (Icc 1 D).filter Squarefree := by
    intro m hm
    rw [mem_Icc] at hm
    rw [mem_filter, mem_Icc]
    have hdvd : rad m ∣ m := Nat.prod_primeFactors_dvd m
    exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd (by omega), (Nat.le_of_dvd (by omega) hdvd).trans hm.2⟩,
      hrad_sf m⟩
  have hfiber_le : ∀ k ∈ (Icc 1 D).filter Squarefree,
      ∑ m ∈ (Icc 1 D).filter (fun m => rad m = k), (1 : ℝ) / (m : ℝ) ≤
        (1 : ℝ) / (Nat.totient k : ℝ) := by
    intro k hk
    rw [mem_filter, mem_Icc] at hk
    let F := (Icc 1 D).filter (fun m => rad m = k)
    let T := (Icc 1 D).filter (fun t => t.primeFactors ⊆ k.primeFactors)
    have hkdvd : ∀ m ∈ F, k ∣ m := by
      intro m hm
      rw [mem_filter] at hm
      rw [← hm.2]
      exact Nat.prod_primeFactors_dvd m
    have hinj : Set.InjOn (fun m => m / k) (F : Set ℕ) := by
      intro m₁ hm₁ m₂ hm₂ heq
      dsimp only at heq
      calc m₁ = k * (m₁ / k) := (Nat.mul_div_cancel' (hkdvd m₁ hm₁)).symm
        _ = k * (m₂ / k) := by rw [heq]
        _ = m₂ := Nat.mul_div_cancel' (hkdvd m₂ hm₂)
    have himg : F.image (fun m => m / k) ⊆ T := by
      intro t ht
      rw [mem_image] at ht
      rcases ht with ⟨m, hm, rfl⟩
      have hkm : k ∣ m := hkdvd m hm
      simp only [F, T, mem_filter, mem_Icc] at hm ⊢
      have hpos : 1 ≤ m / k := Nat.div_pos (Nat.le_of_dvd (by omega) hkm) (by omega)
      refine ⟨⟨hpos, (Nat.div_le_self m k).trans hm.1.2⟩, ?_⟩
      intro p hp
      rw [Nat.mem_primeFactors] at hp
      have hpm : p ∣ m := dvd_trans hp.2.1 (Nat.div_dvd_of_dvd hkm)
      have hpmf : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp.1, hpm, by omega⟩
      rw [← hm.2, hrad_pf m]
      exact hpmf
    have hterm : ∀ m ∈ F, (1 : ℝ) / (m : ℝ) = (1 / (k : ℝ)) * ((1 : ℝ) / ((m / k : ℕ) : ℝ)) := by
      intro m hm
      have hmul : m = k * (m / k) := (Nat.mul_div_cancel' (hkdvd m hm)).symm
      conv_lhs => rw [hmul]
      rw [Nat.cast_mul]; ring
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    calc ∑ m ∈ F, (1 : ℝ) / (m : ℝ)
        = (1 / (k : ℝ)) * ∑ m ∈ F, (1 : ℝ) / ((m / k : ℕ) : ℝ) := by
          rw [mul_sum]; exact sum_congr rfl hterm
      _ = (1 / (k : ℝ)) * ∑ t ∈ F.image (fun m => m / k), (1 : ℝ) / (t : ℝ) := by
          rw [sum_image (fun x hx y hy h => hinj hx hy h)]
      _ ≤ (1 / (k : ℝ)) * ∑ t ∈ T, (1 : ℝ) / (t : ℝ) :=
          mul_le_mul_of_nonneg_left
            (sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)) (by positivity)
      _ ≤ (1 / (k : ℝ)) * ((k : ℝ) / (Nat.totient k : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_smooth_inv_le k D hk.2) (by positivity)
      _ = (1 : ℝ) / (Nat.totient k : ℝ) := by field_simp [hkpos.ne']
  have hharm : ∑ m ∈ Icc 1 D, (1 : ℝ) / (m : ℝ) ≤ selbergS D := by
    calc ∑ m ∈ Icc 1 D, (1 : ℝ) / (m : ℝ)
        = ∑ k ∈ (Icc 1 D).filter Squarefree,
            ∑ m ∈ (Icc 1 D).filter (fun m => rad m = k), (1 : ℝ) / (m : ℝ) :=
          (sum_fiberwise_of_maps_to hmaps _).symm
      _ ≤ ∑ k ∈ (Icc 1 D).filter Squarefree, (1 : ℝ) / (Nat.totient k : ℝ) :=
          sum_le_sum hfiber_le
      _ = selbergS D := by dsimp only [selbergS]; rw [sum_filter]
  exact (log_le_harmonic D hD).trans hharm

/-! ### Section 5: 2D Selberg Sieve Bound and Final Assembly -/

def primePairCount (n : ℕ) : ℕ :=
  ((Ioc (n / 2) n).filter Nat.Prime).sum (fun q =>
    ((Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q)).filter Nat.Prime).card)

lemma C_le_primePairCount (n : ℕ) (hn : 3 ≤ n) :
    let y := Real.sqrt ((n ^ 2 + 2 * n : ℕ) : ℝ)
    ∑ q ∈ (Icc 2 n).filter (fun q => q.Prime ∧ n ≤ q ^ 4 ∧ n < q ^ 2 ∧ n < 2 * q),
      (Real.log q / Real.log y) *
        (((Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q)).filter Nat.Prime).card : ℝ) ≤
      (primePairCount n : ℝ) := by
  intro y
  have hy_gt : (n : ℝ) < y := by
    dsimp only [y]
    rw [Real.lt_sqrt (by positivity)]
    push_cast
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hlogy_pos : 0 < Real.log y := by
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    exact Real.log_pos (by linarith)
  have hsub : (Icc 2 n).filter (fun q => q.Prime ∧ n ≤ q ^ 4 ∧ n < q ^ 2 ∧ n < 2 * q) ⊆
      (Ioc (n / 2) n).filter Nat.Prime := by
    intro q hq
    simp only [mem_filter, mem_Icc, mem_Ioc] at hq ⊢
    exact ⟨⟨by omega, hq.1.2⟩, hq.2.1⟩
  have hterm_le : ∀ q ∈ (Icc 2 n).filter (fun q => q.Prime ∧ n ≤ q ^ 4 ∧ n < q ^ 2 ∧ n < 2 * q),
      (Real.log q / Real.log y) *
        (((Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q)).filter Nat.Prime).card : ℝ) ≤
      (((Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q)).filter Nat.Prime).card : ℝ) := by
    intro q hq
    simp only [mem_filter, mem_Icc] at hq
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
    have hq_le_y : (q : ℝ) ≤ y := le_trans (by exact_mod_cast hq.1.2) hy_gt.le
    have hlog_le : Real.log (q : ℝ) / Real.log y ≤ 1 := by
      rw [div_le_one hlogy_pos]
      exact Real.log_le_log hq_pos hq_le_y
    have hcard_nn : (0 : ℝ) ≤ (((Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q)).filter Nat.Prime).card : ℝ) :=
      by positivity
    nlinarith
  calc ∑ q ∈ (Icc 2 n).filter (fun q => q.Prime ∧ n ≤ q ^ 4 ∧ n < q ^ 2 ∧ n < 2 * q),
        (Real.log q / Real.log y) *
          (((Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q)).filter Nat.Prime).card : ℝ)
      ≤ ∑ q ∈ (Icc 2 n).filter (fun q => q.Prime ∧ n ≤ q ^ 4 ∧ n < q ^ 2 ∧ n < 2 * q),
          (((Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q)).filter Nat.Prime).card : ℝ) :=
        sum_le_sum hterm_le
    _ ≤ ∑ q ∈ (Ioc (n / 2) n).filter Nat.Prime,
          (((Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q)).filter Nat.Prime).card : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (primePairCount n : ℝ) := by dsimp only [primePairCount]; rw [Nat.cast_sum]

lemma selberg_weight_prime (D p : ℕ) (hD : 1 ≤ D) (hp : p.Prime) (hDp : D < p) :
    (∑ d ∈ (Icc 1 D).filter (fun d => d ∣ p), selbergLam D d) = 1 := by
  have hfilt : (Icc 1 D).filter (fun d => d ∣ p) = {1} := by
    ext d
    simp only [mem_filter, mem_Icc, mem_singleton]
    constructor
    · rintro ⟨⟨hd1, hdD⟩, hdp⟩
      rcases hp.eq_one_or_self_of_dvd d hdp with rfl | rfl
      · rfl
      · omega
    · rintro rfl
      exact ⟨⟨le_rfl, hD⟩, one_dvd p⟩
  rw [hfilt, sum_singleton, selbergLam_one D hD]

lemma primePairCount_le_selberg (n D : ℕ) (hD : 1 ≤ D) (hDn : D < n / 2) :
    (primePairCount n : ℝ) ≤
      ∑ a₁ ∈ Icc 1 D, ∑ b₁ ∈ Icc 1 D, ∑ a₂ ∈ Icc 1 D, ∑ b₂ ∈ Icc 1 D,
        selbergLam D a₁ * selbergLam D b₁ * selbergLam D a₂ * selbergLam D b₂ *
          (hyperbolaCount n (Nat.lcm a₁ b₁) (Nat.lcm a₂ b₂) : ℝ) := by
  let w : ℕ → ℝ := fun m => ∑ d ∈ (Icc 1 D).filter (fun d => d ∣ m), selbergLam D d
  have hstep1 : (primePairCount n : ℝ) ≤
      ∑ q ∈ Ioc (n / 2) n, ∑ r ∈ Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q), (w q) ^ 2 * (w r) ^ 2 := by
    dsimp only [primePairCount]
    rw [Nat.cast_sum]
    have hinner : ∀ q ∈ (Ioc (n / 2) n).filter Nat.Prime,
        (((Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q)).filter Nat.Prime).card : ℝ) ≤
          ∑ r ∈ Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q), (w q) ^ 2 * (w r) ^ 2 := by
      intro q hq
      rw [mem_filter, mem_Ioc] at hq
      have hwq : w q = 1 := selberg_weight_prime D q hD hq.2 (by omega)
      have hcard_eq : (((Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q)).filter Nat.Prime).card : ℝ) =
          ∑ r ∈ (Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q)).filter Nat.Prime,
            (w q) ^ 2 * (w r) ^ 2 := by
        have hones : ∑ r ∈ (Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q)).filter Nat.Prime,
            (w q) ^ 2 * (w r) ^ 2 =
            ∑ _r ∈ (Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q)).filter Nat.Prime, (1 : ℝ) := by
          refine sum_congr rfl fun r hr => ?_
          rw [mem_filter, mem_Ioc] at hr
          have hqr : n ^ 2 < r * q := (Nat.div_lt_iff_lt_mul (by omega : 0 < q)).mp hr.1.1
          have hnr : n < r := by
            by_contra hle
            push Not at hle
            have : r * q ≤ n * n := Nat.mul_le_mul hle hq.1.2
            nlinarith
          have hwr : w r = 1 := selberg_weight_prime D r hD hr.2 (by omega)
          rw [hwq, hwr]; norm_num
        rw [hones, sum_const, nsmul_eq_mul, mul_one]
      rw [hcard_eq]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    calc ∑ q ∈ (Ioc (n / 2) n).filter Nat.Prime,
            (((Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q)).filter Nat.Prime).card : ℝ)
        ≤ ∑ q ∈ (Ioc (n / 2) n).filter Nat.Prime,
            ∑ r ∈ Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q), (w q) ^ 2 * (w r) ^ 2 :=
          sum_le_sum hinner
      _ ≤ ∑ q ∈ Ioc (n / 2) n,
            ∑ r ∈ Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q), (w q) ^ 2 * (w r) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun _ _ _ => sum_nonneg fun _ _ => by positivity)
  have hexpand : ∀ q r : ℕ, (w q) ^ 2 * (w r) ^ 2 =
      ∑ a₁ ∈ Icc 1 D, ∑ b₁ ∈ Icc 1 D, ∑ a₂ ∈ Icc 1 D, ∑ b₂ ∈ Icc 1 D,
        (if Nat.lcm a₁ b₁ ∣ q ∧ Nat.lcm a₂ b₂ ∣ r then
          selbergLam D a₁ * selbergLam D b₁ * selbergLam D a₂ * selbergLam D b₂
        else 0) := by
    intro q r
    have hw_sq : ∀ m, (w m) ^ 2 =
        ∑ a ∈ Icc 1 D, ∑ b ∈ Icc 1 D,
          if Nat.lcm a b ∣ m then selbergLam D a * selbergLam D b else 0 := by
      intro m
      dsimp only [w]
      rw [sq, sum_filter, sum_mul_sum]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      by_cases ha : a ∣ m <;> by_cases hb : b ∣ m
      · have hab : Nat.lcm a b ∣ m := Nat.lcm_dvd ha hb
        simp only [ha, hb, hab, ↓reduceIte]
      · have hab : ¬ Nat.lcm a b ∣ m := fun h => hb (dvd_trans (Nat.dvd_lcm_right a b) h)
        simp only [ha, hb, hab, ↓reduceIte, mul_zero]
      · have hab : ¬ Nat.lcm a b ∣ m := fun h => ha (dvd_trans (Nat.dvd_lcm_left a b) h)
        simp only [ha, hb, hab, ↓reduceIte, zero_mul]
      · have hab : ¬ Nat.lcm a b ∣ m := fun h => ha (dvd_trans (Nat.dvd_lcm_left a b) h)
        simp only [ha, hb, hab, ↓reduceIte, zero_mul]
    rw [hw_sq q, hw_sq r, sum_mul]
    refine sum_congr rfl fun a₁ _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun b₁ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun a₂ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b₂ _ => ?_
    by_cases h1 : Nat.lcm a₁ b₁ ∣ q <;> by_cases h2 : Nat.lcm a₂ b₂ ∣ r
    · simp only [h1, h2, and_self, ↓reduceIte]; ring
    · simp only [h1, h2, and_false, ↓reduceIte, mul_zero]
    · simp only [h1, h2, false_and, ↓reduceIte, zero_mul]
    · simp only [h1, h2, false_and, ↓reduceIte, zero_mul]
  have hswap : ∑ q ∈ Ioc (n / 2) n, ∑ r ∈ Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q),
        (w q) ^ 2 * (w r) ^ 2 =
      ∑ a₁ ∈ Icc 1 D, ∑ b₁ ∈ Icc 1 D, ∑ a₂ ∈ Icc 1 D, ∑ b₂ ∈ Icc 1 D,
        selbergLam D a₁ * selbergLam D b₁ * selbergLam D a₂ * selbergLam D b₂ *
          (hyperbolaCount n (Nat.lcm a₁ b₁) (Nat.lcm a₂ b₂) : ℝ) := by
    simp_rw [hexpand]
    have hcount_eq : ∀ D₁ D₂ : ℕ, ∀ c : ℝ,
        ∑ q ∈ Ioc (n / 2) n, ∑ r ∈ Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q),
          (if D₁ ∣ q ∧ D₂ ∣ r then c else 0) = c * (hyperbolaCount n D₁ D₂ : ℝ) := by
      intro D₁ D₂ c
      dsimp only [hyperbolaCount]
      rw [Nat.cast_sum, mul_sum, sum_filter]
      refine sum_congr rfl fun q _ => ?_
      by_cases hq : D₁ ∣ q
      · simp only [hq, true_and, ↓reduceIte, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm c]
      · simp only [hq, false_and, ↓reduceIte, sum_const_zero]
    have hinner_swap : ∀ q,
        ∑ r ∈ Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q),
          ∑ a₁ ∈ Icc 1 D, ∑ b₁ ∈ Icc 1 D, ∑ a₂ ∈ Icc 1 D, ∑ b₂ ∈ Icc 1 D,
            (if Nat.lcm a₁ b₁ ∣ q ∧ Nat.lcm a₂ b₂ ∣ r then
              selbergLam D a₁ * selbergLam D b₁ * selbergLam D a₂ * selbergLam D b₂ else 0) =
        ∑ a₁ ∈ Icc 1 D, ∑ b₁ ∈ Icc 1 D, ∑ a₂ ∈ Icc 1 D, ∑ b₂ ∈ Icc 1 D,
          ∑ r ∈ Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q),
            (if Nat.lcm a₁ b₁ ∣ q ∧ Nat.lcm a₂ b₂ ∣ r then
              selbergLam D a₁ * selbergLam D b₁ * selbergLam D a₂ * selbergLam D b₂ else 0) := by
      intro q
      rw [sum_comm]
      refine sum_congr rfl fun a₁ _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun b₁ _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun a₂ _ => ?_
      rw [sum_comm]
    simp_rw [hinner_swap]
    rw [sum_comm]
    refine sum_congr rfl fun a₁ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b₁ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun a₂ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b₂ _ => ?_
    exact hcount_eq (Nat.lcm a₁ b₁) (Nat.lcm a₂ b₂) _
  linarith

lemma selberg_2d_term_bound (n D M a₁ b₁ a₂ b₂ : ℕ) (hn : 3 ≤ n) (hD : 1 ≤ D)
    (hM : 2 ≤ M) (hM2n : M ^ 2 ≤ n) (h64 : 64 * D ^ 2 ≤ n)
    (hLam : 3072 * (((M ^ 2 : ℕ) : ℝ) * ((D ^ 2 : ℕ) : ℝ) ^ 2 / (n : ℝ)) ≤ 1)
    (E : ℝ)
    (hE : 8 + 2 * (n : ℝ) / (M : ℝ) + 320 * (M : ℝ) * Real.sqrt (n : ℝ) +
      36 * Real.sqrt ((n : ℝ) * ((D ^ 2 : ℕ) : ℝ) * Real.log n) +
      1280 * Real.sqrt (n : ℝ) * Real.log n * Real.sqrt (Real.log n) ≤ E)
    (ha₁ : a₁ ∈ Icc 1 D) (hb₁ : b₁ ∈ Icc 1 D) (ha₂ : a₂ ∈ Icc 1 D) (hb₂ : b₂ ∈ Icc 1 D) :
    selbergLam D a₁ * selbergLam D b₁ * selbergLam D a₂ * selbergLam D b₂ *
      ((hyperbolaCount n (Nat.lcm a₁ b₁) (Nat.lcm a₂ b₂) : ℝ) -
        2 * Real.log 2 * (n : ℝ) / ((Nat.lcm a₁ b₁ : ℝ) * (Nat.lcm a₂ b₂ : ℝ))) ≤ E := by
  rw [mem_Icc] at ha₁ hb₁ ha₂ hb₂
  set D₁ := Nat.lcm a₁ b₁
  set D₂ := Nat.lcm a₂ b₂
  have hD₁_pos : 1 ≤ D₁ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hD₂_pos : 1 ≤ D₂ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hD₁_le : D₁ ≤ D ^ 2 := by
    have h1 : D₁ ≤ a₁ * b₁ := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) (Nat.lcm_dvd_mul a₁ b₁)
    have h2 : a₁ * b₁ ≤ D * D := Nat.mul_le_mul ha₁.2 hb₁.2
    nlinarith
  have hD₂_le : D₂ ≤ D ^ 2 := by
    have h1 : D₂ ≤ a₂ * b₂ := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) (Nat.lcm_dvd_mul a₂ b₂)
    have h2 : a₂ * b₂ ≤ D * D := Nat.mul_le_mul ha₂.2 hb₂.2
    nlinarith
  have hLam_d : 3072 * (((M ^ 2 : ℕ) : ℝ) * (D₁ : ℝ) ^ 2 / ((n : ℝ) * D₂)) ≤ 1 := by
    have hD1r : (D₁ : ℝ) ≤ ((D ^ 2 : ℕ) : ℝ) := by exact_mod_cast hD₁_le
    have hD2r : (1 : ℝ) ≤ D₂ := by exact_mod_cast hD₂_pos
    calc 3072 * (((M ^ 2 : ℕ) : ℝ) * (D₁ : ℝ) ^ 2 / ((n : ℝ) * D₂))
        ≤ 3072 * (((M ^ 2 : ℕ) : ℝ) * ((D ^ 2 : ℕ) : ℝ) ^ 2 / ((n : ℝ) * 1)) := by gcongr
      _ = 3072 * (((M ^ 2 : ℕ) : ℝ) * ((D ^ 2 : ℕ) : ℝ) ^ 2 / (n : ℝ)) := by ring
      _ ≤ 1 := hLam
  have hlat := hyperbola_lattice_count n D₁ D₂ M hn hD₁_pos hD₂_pos hM hM2n
    (by omega) hLam_d
  have hlatE : |(hyperbolaCount n D₁ D₂ : ℝ) - 2 * Real.log 2 * (n : ℝ) / ((D₁ : ℝ) * (D₂ : ℝ))| ≤ E := by
    have hD2r : (D₂ : ℝ) ≤ ((D ^ 2 : ℕ) : ℝ) := by exact_mod_cast hD₂_le
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := by linarith [one_le_log_of_three_le n hn]
    have hsqrt_le : Real.sqrt ((n : ℝ) * D₂ * Real.log n) ≤
        Real.sqrt ((n : ℝ) * ((D ^ 2 : ℕ) : ℝ) * Real.log n) :=
      Real.sqrt_le_sqrt (by gcongr)
    linarith
  have hlam_prod : |selbergLam D a₁ * selbergLam D b₁ * selbergLam D a₂ * selbergLam D b₂| ≤ 1 := by
    rw [abs_mul, abs_mul, abs_mul]
    have h1 := abs_selbergLam_le_one D a₁ hD
    have h2 := abs_selbergLam_le_one D b₁ hD
    have h3 := abs_selbergLam_le_one D a₂ hD
    have h4 := abs_selbergLam_le_one D b₂ hD
    have p1 : |selbergLam D a₁| * |selbergLam D b₁| ≤ 1 := by
      calc |selbergLam D a₁| * |selbergLam D b₁| ≤ 1 * 1 :=
            mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
        _ = 1 := one_mul 1
    have p2 : |selbergLam D a₂| * |selbergLam D b₂| ≤ 1 := by
      calc |selbergLam D a₂| * |selbergLam D b₂| ≤ 1 * 1 :=
            mul_le_mul h3 h4 (abs_nonneg _) (by norm_num)
        _ = 1 := one_mul 1
    calc |selbergLam D a₁| * |selbergLam D b₁| * |selbergLam D a₂| * |selbergLam D b₂|
        = (|selbergLam D a₁| * |selbergLam D b₁|) * (|selbergLam D a₂| * |selbergLam D b₂|) := by ring
      _ ≤ 1 * 1 := mul_le_mul p1 p2 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
      _ = 1 := one_mul 1
  calc selbergLam D a₁ * selbergLam D b₁ * selbergLam D a₂ * selbergLam D b₂ *
        ((hyperbolaCount n D₁ D₂ : ℝ) - 2 * Real.log 2 * (n : ℝ) / ((D₁ : ℝ) * (D₂ : ℝ)))
      ≤ |selbergLam D a₁ * selbergLam D b₁ * selbergLam D a₂ * selbergLam D b₂ *
          ((hyperbolaCount n D₁ D₂ : ℝ) - 2 * Real.log 2 * (n : ℝ) / ((D₁ : ℝ) * (D₂ : ℝ)))| :=
        le_abs_self _
    _ = |selbergLam D a₁ * selbergLam D b₁ * selbergLam D a₂ * selbergLam D b₂| *
          |(hyperbolaCount n D₁ D₂ : ℝ) - 2 * Real.log 2 * (n : ℝ) / ((D₁ : ℝ) * (D₂ : ℝ))| :=
        abs_mul _ _
    _ ≤ 1 * E := mul_le_mul hlam_prod hlatE (abs_nonneg _) (by norm_num)
    _ = E := one_mul E

lemma selberg_2d_bound (n D M : ℕ) (hn : 3 ≤ n) (hD : 1 ≤ D) (hDn : D < n / 2)
    (hM : 2 ≤ M) (hM2n : M ^ 2 ≤ n) (h64 : 64 * D ^ 2 ≤ n)
    (hLam : 3072 * (((M ^ 2 : ℕ) : ℝ) * ((D ^ 2 : ℕ) : ℝ) ^ 2 / (n : ℝ)) ≤ 1)
    (E : ℝ)
    (hE : 8 + 2 * (n : ℝ) / (M : ℝ) + 320 * (M : ℝ) * Real.sqrt (n : ℝ) +
      36 * Real.sqrt ((n : ℝ) * ((D ^ 2 : ℕ) : ℝ) * Real.log n) +
      1280 * Real.sqrt (n : ℝ) * Real.log n * Real.sqrt (Real.log n) ≤ E) :
    (primePairCount n : ℝ) ≤
      2 * Real.log 2 * (n : ℝ) / (selbergS D) ^ 2 + ((D : ℝ) ^ 4) * E := by
  have hsel := primePairCount_le_selberg n D hD hDn
  have hmain_eq : ∑ a₁ ∈ Icc 1 D, ∑ b₁ ∈ Icc 1 D, ∑ a₂ ∈ Icc 1 D, ∑ b₂ ∈ Icc 1 D,
      selbergLam D a₁ * selbergLam D b₁ * selbergLam D a₂ * selbergLam D b₂ *
        (2 * Real.log 2 * (n : ℝ) / ((Nat.lcm a₁ b₁ : ℝ) * (Nat.lcm a₂ b₂ : ℝ))) =
      2 * Real.log 2 * (n : ℝ) / (selbergS D) ^ 2 := by
    have hfac : ∀ a₁ b₁ a₂ b₂ : ℕ,
        selbergLam D a₁ * selbergLam D b₁ * selbergLam D a₂ * selbergLam D b₂ *
          (2 * Real.log 2 * (n : ℝ) / ((Nat.lcm a₁ b₁ : ℝ) * (Nat.lcm a₂ b₂ : ℝ))) =
        (2 * Real.log 2 * (n : ℝ)) *
          ((selbergLam D a₁ * selbergLam D b₁ / (Nat.lcm a₁ b₁ : ℝ)) *
           (selbergLam D a₂ * selbergLam D b₂ / (Nat.lcm a₂ b₂ : ℝ))) := fun _ _ _ _ => by ring
    simp_rw [hfac]
    have hpull : ∑ a₁ ∈ Icc 1 D, ∑ b₁ ∈ Icc 1 D, ∑ a₂ ∈ Icc 1 D, ∑ b₂ ∈ Icc 1 D,
        (2 * Real.log 2 * (n : ℝ)) *
          ((selbergLam D a₁ * selbergLam D b₁ / (Nat.lcm a₁ b₁ : ℝ)) *
           (selbergLam D a₂ * selbergLam D b₂ / (Nat.lcm a₂ b₂ : ℝ))) =
        (2 * Real.log 2 * (n : ℝ)) *
          ∑ a₁ ∈ Icc 1 D, ∑ b₁ ∈ Icc 1 D, ∑ a₂ ∈ Icc 1 D, ∑ b₂ ∈ Icc 1 D,
            ((selbergLam D a₁ * selbergLam D b₁ / (Nat.lcm a₁ b₁ : ℝ)) *
             (selbergLam D a₂ * selbergLam D b₂ / (Nat.lcm a₂ b₂ : ℝ))) := by
      simp_rw [mul_sum]
    have hsep : (∑ a₁ ∈ Icc 1 D, ∑ b₁ ∈ Icc 1 D, ∑ a₂ ∈ Icc 1 D, ∑ b₂ ∈ Icc 1 D,
        (selbergLam D a₁ * selbergLam D b₁ / (Nat.lcm a₁ b₁ : ℝ)) *
        (selbergLam D a₂ * selbergLam D b₂ / (Nat.lcm a₂ b₂ : ℝ))) =
        (∑ a₁ ∈ Icc 1 D, ∑ b₁ ∈ Icc 1 D,
          selbergLam D a₁ * selbergLam D b₁ / (Nat.lcm a₁ b₁ : ℝ)) *
        (∑ a₂ ∈ Icc 1 D, ∑ b₂ ∈ Icc 1 D,
          selbergLam D a₂ * selbergLam D b₂ / (Nat.lcm a₂ b₂ : ℝ)) := by
      simp_rw [← mul_sum, ← sum_mul]
    rw [hpull, hsep, selberg_quadratic_eq D hD]
    ring
  have hsum_err : ∑ a₁ ∈ Icc 1 D, ∑ b₁ ∈ Icc 1 D, ∑ a₂ ∈ Icc 1 D, ∑ b₂ ∈ Icc 1 D,
      selbergLam D a₁ * selbergLam D b₁ * selbergLam D a₂ * selbergLam D b₂ *
        ((hyperbolaCount n (Nat.lcm a₁ b₁) (Nat.lcm a₂ b₂) : ℝ) -
          2 * Real.log 2 * (n : ℝ) / ((Nat.lcm a₁ b₁ : ℝ) * (Nat.lcm a₂ b₂ : ℝ))) ≤
      ((D : ℝ) ^ 4) * E := by
    calc _ ≤ ∑ _a₁ ∈ Icc 1 D, ∑ _b₁ ∈ Icc 1 D, ∑ _a₂ ∈ Icc 1 D, ∑ _b₂ ∈ Icc 1 D, E :=
          sum_le_sum fun a₁ ha₁ => sum_le_sum fun b₁ hb₁ =>
            sum_le_sum fun a₂ ha₂ => sum_le_sum fun b₂ hb₂ =>
              selberg_2d_term_bound n D M a₁ b₁ a₂ b₂ hn hD hM hM2n h64 hLam E hE ha₁ hb₁ ha₂ hb₂
      _ = ((D : ℝ) ^ 4) * E := by
          simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
  have hsplit : ∑ a₁ ∈ Icc 1 D, ∑ b₁ ∈ Icc 1 D, ∑ a₂ ∈ Icc 1 D, ∑ b₂ ∈ Icc 1 D,
      selbergLam D a₁ * selbergLam D b₁ * selbergLam D a₂ * selbergLam D b₂ *
        (hyperbolaCount n (Nat.lcm a₁ b₁) (Nat.lcm a₂ b₂) : ℝ) =
      (∑ a₁ ∈ Icc 1 D, ∑ b₁ ∈ Icc 1 D, ∑ a₂ ∈ Icc 1 D, ∑ b₂ ∈ Icc 1 D,
        selbergLam D a₁ * selbergLam D b₁ * selbergLam D a₂ * selbergLam D b₂ *
          (2 * Real.log 2 * (n : ℝ) / ((Nat.lcm a₁ b₁ : ℝ) * (Nat.lcm a₂ b₂ : ℝ)))) +
      (∑ a₁ ∈ Icc 1 D, ∑ b₁ ∈ Icc 1 D, ∑ a₂ ∈ Icc 1 D, ∑ b₂ ∈ Icc 1 D,
        selbergLam D a₁ * selbergLam D b₁ * selbergLam D a₂ * selbergLam D b₂ *
          ((hyperbolaCount n (Nat.lcm a₁ b₁) (Nat.lcm a₂ b₂) : ℝ) -
            2 * Real.log 2 * (n : ℝ) / ((Nat.lcm a₁ b₁ : ℝ) * (Nat.lcm a₂ b₂ : ℝ)))) := by
    simp_rw [← sum_add_distrib]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  linarith

lemma nested_sqrt_props (n : ℕ) (hn : 4 ^ 32 ≤ n) :
    let s₁ := Real.sqrt (n : ℝ)
    let s₂ := Real.sqrt s₁
    let s₃ := Real.sqrt s₂
    let s₄ := Real.sqrt s₃
    let s₅ := Real.sqrt s₄
    4 ≤ s₅ ∧ s₅ ^ 32 = (n : ℝ) ∧ s₅ ^ 16 = Real.sqrt (n : ℝ) ∧
      Real.log (n : ℝ) = 32 * Real.log s₅ ∧ Real.log (n : ℝ) ≤ 32 * s₅ := by
  intro s₁ s₂ s₃ s₄ s₅
  have h1 : s₁ ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have h2 : s₂ ^ 2 = s₁ := Real.sq_sqrt (Real.sqrt_nonneg _)
  have h3 : s₃ ^ 2 = s₂ := Real.sq_sqrt (Real.sqrt_nonneg _)
  have h4 : s₄ ^ 2 = s₃ := Real.sq_sqrt (Real.sqrt_nonneg _)
  have h5 : s₅ ^ 2 = s₄ := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hs16 : s₅ ^ 16 = s₁ := by
    calc s₅ ^ 16 = (((s₅ ^ 2) ^ 2) ^ 2) ^ 2 := by ring
      _ = s₁ := by rw [h5, h4, h3, h2]
  have hs32 : s₅ ^ 32 = (n : ℝ) := by
    calc s₅ ^ 32 = (s₅ ^ 16) ^ 2 := by ring
      _ = (n : ℝ) := by rw [hs16, h1]
  have hs5_ge4 : 4 ≤ s₅ := by
    by_contra hlt
    push Not at hlt
    have hpow : s₅ ^ 32 < (4 : ℝ) ^ 32 :=
      pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) (by norm_num)
    have hn4 : (4 : ℝ) ^ 32 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlog_eq : Real.log (n : ℝ) = 32 * Real.log s₅ := by
    rw [← hs32, Real.log_pow]
    norm_num
  have hlog_le : Real.log (n : ℝ) ≤ 32 * s₅ := by
    have h := Real.log_le_sub_one_of_pos (show 0 < s₅ by linarith)
    linarith
  exact ⟨hs5_ge4, hs32, hs16, hlog_eq, hlog_le⟩

lemma asymptotic_E_bound (n D M : ℕ) (s₅ : ℝ)
    (hn3 : 3 ≤ n) (hM2 : 2 ≤ M) (hs4 : 4 ≤ s₅)
    (hs32 : s₅ ^ 32 = (n : ℝ)) (hs16 : s₅ ^ 16 = Real.sqrt (n : ℝ))
    (hlog_le : Real.log (n : ℝ) ≤ 32 * s₅)
    (hD_le : (D : ℝ) ≤ s₅) (hM_le : (M : ℝ) ≤ s₅ ^ 8) (hM_ge : s₅ ^ 8 / 2 ≤ (M : ℝ)) :
    8 + 2 * (n : ℝ) / (M : ℝ) + 320 * (M : ℝ) * Real.sqrt (n : ℝ) +
      36 * Real.sqrt ((n : ℝ) * ((D ^ 2 : ℕ) : ℝ) * Real.log n) +
      1280 * Real.sqrt (n : ℝ) * Real.log n * Real.sqrt (Real.log n) ≤
      2000000 * ((n : ℝ) / s₅ ^ 8) := by
  have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := one_le_log_of_three_le n hn3
  have hs5_ne : s₅ ≠ 0 := by linarith
  have hn_div : (n : ℝ) / s₅ ^ 8 = s₅ ^ 24 := by
    rw [← hs32]; field_simp [hs5_ne]
  have hs18_le : s₅ ^ 18 ≤ s₅ ^ 24 := by
    have h1 : (1 : ℝ) ≤ s₅ ^ 6 := one_le_pow₀ (by linarith)
    have h2 : s₅ ^ 24 = s₅ ^ 18 * s₅ ^ 6 := by ring
    nlinarith [pow_nonneg (show 0 ≤ s₅ by linarith) 18]
  have ht1 : (8 : ℝ) ≤ 8 * ((n : ℝ) / s₅ ^ 8) := by
    rw [hn_div]
    have : (1 : ℝ) ≤ s₅ ^ 24 := one_le_pow₀ (by linarith)
    linarith
  have ht2 : 2 * (n : ℝ) / (M : ℝ) ≤ 4 * ((n : ℝ) / s₅ ^ 8) := by
    rw [div_le_iff₀ (by positivity)]
    have heq : 4 * ((n : ℝ) / s₅ ^ 8) * (s₅ ^ 8 / 2) = 2 * (n : ℝ) := by
      field_simp [hs5_ne]; ring
    have hmul := mul_le_mul_of_nonneg_left hM_ge (show (0 : ℝ) ≤ 4 * ((n : ℝ) / s₅ ^ 8) by positivity)
    linarith
  have ht3 : 320 * (M : ℝ) * Real.sqrt (n : ℝ) ≤ 320 * ((n : ℝ) / s₅ ^ 8) := by
    rw [hn_div, ← hs16]
    have h1 : (M : ℝ) * s₅ ^ 16 ≤ s₅ ^ 8 * s₅ ^ 16 := mul_le_mul_of_nonneg_right hM_le (by positivity)
    have h2 : s₅ ^ 8 * s₅ ^ 16 = s₅ ^ 24 := by ring
    linarith
  have hsqrt_log : Real.sqrt (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have ht4 : 36 * Real.sqrt ((n : ℝ) * ((D ^ 2 : ℕ) : ℝ) * Real.log n) ≤
      1152 * ((n : ℝ) / s₅ ^ 8) := by
    rw [hn_div, Nat.cast_pow, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity), ← hs16]
    have ha : (D : ℝ) * Real.sqrt (Real.log (n : ℝ)) ≤ s₅ * (32 * s₅) :=
      mul_le_mul hD_le (hsqrt_log.trans hlog_le) (Real.sqrt_nonneg _) (by linarith)
    have h1 := mul_le_mul_of_nonneg_left ha (show (0 : ℝ) ≤ s₅ ^ 16 by positivity)
    have h2 : s₅ ^ 16 * (s₅ * (32 * s₅)) = 32 * s₅ ^ 18 := by ring
    have h3 : s₅ ^ 16 * (D : ℝ) * Real.sqrt (Real.log (n : ℝ)) =
        s₅ ^ 16 * ((D : ℝ) * Real.sqrt (Real.log (n : ℝ))) := by ring
    linarith
  have ht5 : 1280 * Real.sqrt (n : ℝ) * Real.log n * Real.sqrt (Real.log n) ≤
      1310720 * ((n : ℝ) / s₅ ^ 8) := by
    rw [hn_div, ← hs16]
    have h1 : Real.log (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) ≤ (32 * s₅) ^ 2 := by
      calc Real.log (n : ℝ) * Real.sqrt (Real.log (n : ℝ))
          ≤ Real.log (n : ℝ) * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_left hsqrt_log (by linarith)
        _ ≤ (32 * s₅) * (32 * s₅) := mul_le_mul hlog_le hlog_le (by linarith) (by linarith)
        _ = (32 * s₅) ^ 2 := by ring
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ s₅ ^ 16 by positivity)
    have h3 : s₅ ^ 16 * (32 * s₅) ^ 2 = 1024 * s₅ ^ 18 := by ring
    have h4 : 1280 * s₅ ^ 16 * Real.log (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) =
        1280 * (s₅ ^ 16 * (Real.log (n : ℝ) * Real.sqrt (Real.log (n : ℝ)))) := by ring
    linarith
  have hnn : (0 : ℝ) ≤ (n : ℝ) / s₅ ^ 8 := by positivity
  linarith

lemma asymptotic_final_combine (n D : ℕ) (s₅ : ℝ)
    (hn3 : 3 ≤ n) (hD1 : 1 ≤ D) (hs4 : 4 ≤ s₅)
    (hD_le : (D : ℝ) ≤ s₅) (hD_ge : s₅ / 2 ≤ (D : ℝ))
    (hlog_eq : Real.log (n : ℝ) = 32 * Real.log s₅) (hlog_le : Real.log (n : ℝ) ≤ 32 * s₅) :
    2 * Real.log 2 * (n : ℝ) / (selbergS D) ^ 2 +
      ((D : ℝ) ^ 4) * (2000000 * ((n : ℝ) / s₅ ^ 8)) ≤
      2100000000 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
  have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := one_le_log_of_three_le n hn3
  have hs5_ne : s₅ ≠ 0 := by linarith
  have hmain_bd : 2 * Real.log 2 * (n : ℝ) / (selbergS D) ^ 2 ≤
      8192 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have hS_ge : Real.log (n : ℝ) / 64 ≤ selbergS D := by
      have h1 : Real.log (s₅ / 2) ≤ Real.log ((D + 1 : ℕ) : ℝ) := by
        refine Real.log_le_log (by linarith) ?_
        push_cast; linarith
      have h2 : Real.log 2 ≤ Real.log s₅ / 2 := by
        have h4le : Real.log 4 ≤ Real.log s₅ := Real.log_le_log (by norm_num) hs4
        have h4eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
          have : (4 : ℝ) = 2 ^ 2 := by norm_num
          rw [this, Real.log_pow]; norm_num
        linarith
      have h3 : Real.log (s₅ / 2) = Real.log s₅ - Real.log 2 :=
        Real.log_div (by linarith) (by norm_num)
      have h4 := log_le_selbergS D hD1
      linarith
    have hS_sq : (Real.log (n : ℝ) / 64) ^ 2 ≤ (selbergS D) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hS_ge 2
    calc 2 * Real.log 2 * (n : ℝ) / (selbergS D) ^ 2
        ≤ 2 * 1 * (n : ℝ) / (selbergS D) ^ 2 := by gcongr
      _ ≤ 2 * 1 * (n : ℝ) / (Real.log (n : ℝ) / 64) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hS_sq
      _ = 8192 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by ring
  have herr_bd : ((D : ℝ) ^ 4) * (2000000 * ((n : ℝ) / s₅ ^ 8)) ≤
      2048000000 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
    have hD4 : (D : ℝ) ^ 4 ≤ s₅ ^ 4 := pow_le_pow_left₀ (by positivity) hD_le 4
    have hinv_s4 : 1 / s₅ ^ 4 ≤ 1024 / (Real.log (n : ℝ)) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hlogsq : (Real.log (n : ℝ)) ^ 2 ≤ 1024 * s₅ ^ 2 := by
        have := pow_le_pow_left₀ (by linarith) hlog_le 2; linarith
      have hs2_le : s₅ ^ 2 ≤ s₅ ^ 4 := by
        have : (1 : ℝ) ≤ s₅ ^ 2 := one_le_pow₀ (by linarith)
        have : s₅ ^ 4 = s₅ ^ 2 * s₅ ^ 2 := by ring
        nlinarith [sq_nonneg s₅]
      linarith
    calc ((D : ℝ) ^ 4) * (2000000 * ((n : ℝ) / s₅ ^ 8))
        ≤ s₅ ^ 4 * (2000000 * ((n : ℝ) / s₅ ^ 8)) :=
          mul_le_mul_of_nonneg_right hD4 (by positivity)
      _ = 2000000 * (n : ℝ) * (1 / s₅ ^ 4) := by
          field_simp [hs5_ne]
      _ ≤ 2000000 * (n : ℝ) * (1024 / (Real.log (n : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hinv_s4 (by positivity)
      _ = 2048000000 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by ring
  have hcomb : 8192 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 +
      2048000000 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤
      2100000000 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith

lemma primePairCount_asymptotic (n : ℕ) (hn : 4 ^ 32 ≤ n) :
    (primePairCount n : ℝ) ≤ 2100000000 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
  have hn3 : 3 ≤ n := le_trans (by norm_num : 3 ≤ 4 ^ 32) hn
  set s₁ := Real.sqrt (n : ℝ)
  set s₂ := Real.sqrt s₁
  set s₃ := Real.sqrt s₂
  set s₄ := Real.sqrt s₃
  set s₅ := Real.sqrt s₄
  obtain ⟨hs4, hs32, hs16, hlog_eq, hlog_le⟩ := nested_sqrt_props n hn
  set D := Nat.floor s₅
  set M := Nat.floor (s₅ ^ 8)
  have hD_le : (D : ℝ) ≤ s₅ := Nat.floor_le (by linarith)
  have hD_ge : s₅ / 2 ≤ (D : ℝ) := by
    have := Nat.sub_one_lt_floor s₅
    linarith
  have hD1 : 1 ≤ D := by
    have : (1 : ℝ) ≤ D := by linarith
    exact_mod_cast this
  have hM_le : (M : ℝ) ≤ s₅ ^ 8 := Nat.floor_le (by positivity)
  have hs8_ge : (65536 : ℝ) ≤ s₅ ^ 8 := by
    have : (4 : ℝ) ^ 8 ≤ s₅ ^ 8 := pow_le_pow_left₀ (by norm_num) hs4 8
    norm_num at this; exact this
  have hM_ge : s₅ ^ 8 / 2 ≤ (M : ℝ) := by
    have := Nat.sub_one_lt_floor (s₅ ^ 8)
    linarith
  have hM2 : 2 ≤ M := by
    have : (2 : ℝ) ≤ M := by linarith
    exact_mod_cast this
  have hDn : D < n / 2 := by
    have h1 : (2 * D + 2 : ℝ) ≤ (n : ℝ) := by
      have hp : (4 : ℝ) ^ 31 * s₅ ≤ s₅ ^ 32 := by
        have : (4 : ℝ) ^ 31 ≤ s₅ ^ 31 := pow_le_pow_left₀ (by norm_num) hs4 31
        nlinarith
      norm_num at hp
      linarith
    have hnat : 2 * D + 2 ≤ n := by exact_mod_cast h1
    omega
  have hM2n : M ^ 2 ≤ n := by
    have h1 : ((M ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
      rw [Nat.cast_pow]
      have hsq : (M : ℝ) ^ 2 ≤ (s₅ ^ 8) ^ 2 := pow_le_pow_left₀ (by positivity) hM_le 2
      have h16 : (s₅ ^ 8) ^ 2 = s₅ ^ 16 := by ring
      have hle : s₅ ^ 16 ≤ s₅ ^ 32 := by
        have : (1 : ℝ) ≤ s₅ ^ 16 := one_le_pow₀ (by linarith)
        have : s₅ ^ 32 = s₅ ^ 16 * s₅ ^ 16 := by ring
        nlinarith
      linarith
    exact_mod_cast h1
  have h64 : 64 * D ^ 2 ≤ n := by
    have h1 : ((64 * D ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast
      have hD2 : (D : ℝ) ^ 2 ≤ s₅ ^ 2 := pow_le_pow_left₀ (by positivity) hD_le 2
      have hp : (64 : ℝ) * s₅ ^ 2 ≤ s₅ ^ 32 := by
        have h30 : (4 : ℝ) ^ 30 ≤ s₅ ^ 30 := pow_le_pow_left₀ (by norm_num) hs4 30
        have h32eq : s₅ ^ 32 = s₅ ^ 30 * s₅ ^ 2 := by ring
        norm_num at h30
        nlinarith [sq_nonneg s₅]
      nlinarith
    exact_mod_cast h1
  have hLam : 3072 * (((M ^ 2 : ℕ) : ℝ) * ((D ^ 2 : ℕ) : ℝ) ^ 2 / (n : ℝ)) ≤ 1 := by
    push_cast
    rw [← hs32]
    have hM2_sq : (M : ℝ) ^ 2 ≤ s₅ ^ 16 := by
      have := pow_le_pow_left₀ (by positivity) hM_le 2; linarith
    have hD4 : ((D : ℝ) ^ 2) ^ 2 ≤ s₅ ^ 4 := by
      have hD2 : (D : ℝ) ^ 2 ≤ s₅ ^ 2 := pow_le_pow_left₀ (by positivity) hD_le 2
      have := pow_le_pow_left₀ (by positivity) hD2 2; linarith
    have hnum : (M : ℝ) ^ 2 * ((D : ℝ) ^ 2) ^ 2 ≤ s₅ ^ 20 := by
      calc (M : ℝ) ^ 2 * ((D : ℝ) ^ 2) ^ 2 ≤ s₅ ^ 16 * s₅ ^ 4 :=
            mul_le_mul hM2_sq hD4 (by positivity) (by positivity)
        _ = s₅ ^ 20 := by ring
    have hs12 : (3072 : ℝ) ≤ s₅ ^ 12 := by
      have : (4 : ℝ) ^ 12 ≤ s₅ ^ 12 := pow_le_pow_left₀ (by norm_num) hs4 12
      norm_num at this; linarith
    rw [mul_div_assoc', div_le_one (by positivity)]
    calc 3072 * ((M : ℝ) ^ 2 * ((D : ℝ) ^ 2) ^ 2)
        ≤ s₅ ^ 12 * s₅ ^ 20 := mul_le_mul hs12 hnum (by positivity) (by positivity)
      _ = s₅ ^ 32 := by ring
  have hE := asymptotic_E_bound n D M s₅ hn3 hM2 hs4 hs32 hs16 hlog_le hD_le hM_le hM_ge
  have h2d := selberg_2d_bound n D M hn3 hD1 hDn hM2 hM2n h64 hLam (2000000 * ((n : ℝ) / s₅ ^ 8)) hE
  have hfin := asymptotic_final_combine n D s₅ hn3 hD1 hs4 hD_le hD_ge hlog_eq hlog_le
  exact h2d.trans hfin

lemma main_theorem :
    let C (n : ℕ) : ℝ :=
      let y := Real.sqrt ((n ^ 2 + 2 * n : ℕ) : ℝ)
      ∑ q ∈ (Finset.Icc 2 n).filter (fun q => q.Prime ∧ n ≤ q ^ 4 ∧ n < q ^ 2 ∧ n < 2 * q),
        (Real.log q / Real.log y) *
          (((Finset.Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q)).filter Nat.Prime).card : ℝ)
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N, C n ≤ K * n / (Real.log n) ^ 2 := by
  refine ⟨2100000000, by norm_num, 4 ^ 32, by norm_num, fun n hn => ?_⟩
  have hn3 : 3 ≤ n := le_trans (by norm_num : 3 ≤ 4 ^ 32) hn
  exact (C_le_primePairCount n hn3).trans (primePairCount_asymptotic n hn)

end RichertNearDiagonalPrimePairsAux

theorem Conjectures.Legendre.RichertNearDiagonalPrimePairs :
  by
    classical
    exact
      let C (n : ℕ) : ℝ :=
        let y := Real.sqrt ((n ^ 2 + 2 * n : ℕ) : ℝ)
        ∑ q ∈ (Finset.Icc 2 n).filter (fun q => q.Prime ∧ n ≤ q ^ 4 ∧ n < q ^ 2 ∧ n < 2*q),
          (Real.log q / Real.log y) *
            (((Finset.Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q)).filter Nat.Prime).card : ℝ)
      ∃ K : ℝ, 0<K ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N, C n ≤ K * n / (Real.log n)^2
  := by
  classical
  exact RichertNearDiagonalPrimePairsAux.main_theorem
