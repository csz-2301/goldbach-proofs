import Mathlib
import Main
import Conjectures.Cuts.Taskeceaf3483a0ccb96f1573838
import Conjectures.Cuts.Task37c554ff148b52930367d702
import Conjectures.Cuts.Task1a84cf0e5a18f577266c9f75
import Conjectures.Cuts.Task405ad22f3ddbf08b772029c0
import Conjectures.Goldbach.MertensSmallRangeCert
import Conjectures.Cuts.Task13c79ee6587a766928235438
import Conjectures.Cuts.Task7297637066adea8289a754b2
import Conjectures.Cuts.Refute381823bab84c203ff962aeb2
import Conjectures.Goldbach.RhSchoenfeldPsi

namespace MertensPiecewiseProof

open private Psi14.rangeB from Conjectures.Cuts.Task67355b135a5a1ae0ca134930
open private Psi14.rangeC from Conjectures.Cuts.Taskeceaf3483a0ccb96f1573838

namespace MertensMidUpper

section

/-
Adapted from Andrew V. Sutherland, Schoenfeld's bound for psi, revision 0e52d7b1.
Analytic preliminaries from the Prime Number Theorem And project, revision a4fb6989.
Zero symmetry argument from RHPrimeError, revision c55887da.
Adapted for the present toolchain and the closed summation interval in the statement.

Copyright 2026 Andrew V. Sutherland.
Copyright (c) 2024 James Sundstrom. All rights reserved.
Copyright (c) 2025 Stefan Kebekus. All rights reserved.
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Licensed under the Apache License, Version 2.0. See LICENSE in this repository.
-/
open Complex Filter
open scoped Topology

namespace XiZetaOrder

section
variable (xi : ℂ → ℂ)
variable (hform : ∀ s : ℂ, s ≠ 0 → s ≠ 1 →
    xi s = s*(s-1)*completedRiemannZeta s/2)

private noncomputable def unitFactor (s : ℂ) := 2/(s*(s-1)) * (Gammaℝ s)⁻¹

private lemma nonzero (s : ℂ) (h : 0 < s.re ∧ s.re < 1) :
    s ≠ 0 ∧ s ≠ 1 := by
  constructor
  · intro e; simpa [e] using h.1
  · intro e; simpa [e] using h.2

include hform in
private lemma factorization (s : ℂ) (h0 : s ≠ 0) (h1 : s ≠ 1) :
    riemannZeta s = xi s * unitFactor s := by
  rw [riemannZeta_def_of_ne_zero h0, hform s h0 h1]
  unfold unitFactor
  field_simp [h0, sub_ne_zero.mpr h1]

private lemma factor_ne_zero (s : ℂ) (h : 0 < s.re ∧ s.re < 1) : unitFactor s ≠ 0 := by
  obtain ⟨h0,h1⟩ := nonzero s h
  exact mul_ne_zero (div_ne_zero two_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr h1)))
    (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos h.1))

include hform in
theorem zero_iff (s : ℂ) (h : 0 < s.re ∧ s.re < 1) :
    riemannZeta s = 0 ↔ xi s = 0 := by
  obtain ⟨h0,h1⟩ := nonzero s h
  rw [factorization xi hform s h0 h1, mul_eq_zero]
  simp [factor_ne_zero s h]

include hform in
theorem order_eq (ha : Differentiable ℂ xi) (s : ℂ) (h : 0 < s.re ∧ s.re < 1) :
    analyticOrderNatAt riemannZeta s = analyticOrderNatAt xi s := by
  obtain ⟨h0,h1⟩ := nonzero s h
  have H : riemannZeta =ᶠ[𝓝 s] xi * unitFactor := by
    filter_upwards [eventually_ne_nhds h0, eventually_ne_nhds h1] with w hw0 hw1
    exact factorization xi hform w hw0 hw1
  have hu : AnalyticAt ℂ unitFactor s := by
    unfold unitFactor
    exact (analyticAt_const.div (analyticAt_id.mul (analyticAt_id.sub analyticAt_const))
      (mul_ne_zero h0 (sub_ne_zero.mpr h1))).mul (differentiable_Gammaℝ_inv.analyticAt s)
  unfold analyticOrderNatAt
  rw [analyticOrderAt_congr H, analyticOrderAt_mul (ha.analyticAt _) hu,
    analyticOrderAt_eq_zero.mpr (.inr (factor_ne_zero s h)), add_zero]

variable (hstrip : ∀ {w}, xi w = 0 → 0 < w.re ∧ w.re < 1)

def zeroEquiv : {w : ℂ // xi w = 0} ≃
    {w : ℂ // 0 < w.re ∧ w.re < 1 ∧ riemannZeta w = 0} where
  toFun w := ⟨w, (hstrip w.property).1, (hstrip w.property).2,
    (zero_iff xi hform w (hstrip w.property)).mpr w.property⟩
  invFun w := ⟨w, (zero_iff xi hform w ⟨w.property.1,w.property.2.1⟩).mp w.property.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

end
end XiZetaOrder

namespace ZetaTrivialSeries

noncomputable def point (k : ℕ) : ℂ := -(2*((k:ℂ)+1))
noncomputable def correction (x : ℝ) (k : ℕ) : ℂ :=
  ((x:ℂ) ^ (point k+1) - 1) / (point k*(point k+1))

private lemma term_bound (x : ℝ) (hx : 1 ≤ x) (k : ℕ) :
    ‖correction x k‖ ≤ 1/((k:ℝ)+1) - 1/((k:ℝ)+2) := by
  let t : ℝ := 2*((k:ℝ)+1)
  have h : 2 ≤ t := by dsimp [t]; linarith [k.cast_nonneg (α:=ℝ)]
  have hpt : point k = ((-t:ℝ):ℂ) := by simp [point,t]
  have hpt' : point k + 1 = ((1-t:ℝ):ℂ) := by rw [hpt]; push_cast; ring
  have hu := Real.rpow_nonneg (show 0 ≤ x by linarith) (1-t)
  have hle : x^(1-t) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)
  have hd : 0 < t*(t-1) := mul_pos (by linarith) (by linarith)
  have hrepr : correction x k =
      (((x^(1-t) - 1)/(t*(t-1)):ℝ):ℂ) := by
    unfold correction
    rw [hpt',hpt,← Complex.ofReal_cpow (by linarith : 0 ≤ x)]
    push_cast; ring
  rw [hrepr, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hd, abs_of_nonpos (by linarith : x^(1-t)-1 ≤ 0)]
  apply le_trans (b:=1/(t*(t-1)))
  · apply div_le_div_of_nonneg_right _ hd.le
    linarith
  · dsimp [t]
    have hk : 0 ≤ (k:ℝ) := k.cast_nonneg
    have hfac : 0 < 2*((k:ℝ)+1)-1 := by linarith
    field_simp [hfac]
    nlinarith

theorem bound (x : ℝ) (hx : 1 ≤ x) :
    Summable (correction x) ∧ ‖∑' k, correction x k‖ ≤ 1 := by
  have hpart (N : ℕ) :
      ∑ k ∈ Finset.range N, ‖correction x k‖ ≤ 1 - 1/((N:ℝ)+1) := by
    induction N with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.cast_add_one]
      have h := term_bound x hx n
      rw [show (n:ℝ)+1+1 = n+2 by ring]
      linarith only [h,ih]
  have H (N : ℕ) : ∑ k ∈ Finset.range N, ‖correction x k‖ ≤ 1 :=
    (hpart N).trans (sub_le_self _ (by positivity))
  have hs := summable_of_sum_range_le (fun k => norm_nonneg (correction x k)) H
  exact ⟨hs.of_norm,(norm_tsum_le_tsum_norm hs).trans (Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) H)⟩

end ZetaTrivialSeries

namespace RealPsiAlgebra

open Complex
noncomputable section
def e (x : ℝ) (w : ℂ) := ((x:ℂ)^w-(x:ℂ)⁻¹)/(w*(w+1))
end
end RealPsiAlgebra

-- Adapted from Andrew V. Sutherland, Schoenfeld RH 0e52d7b1, Apache 2.0.
-- Integer truncation is replaced by the closed interval through the floor of a real cutoff.
open Complex MeasureTheory Set Filter ArithmeticFunction
namespace RealExplicit
open SchoenfeldRH SchoenfeldRH.Explicit

private lemma cpow_split_real {n : ℕ} (x : ℝ) (hx : 0 ≤ x) (hn : n ≠ 0) (s : ℂ) :
    (x : ℂ) ^ s = (((x / (n : ℝ) : ℝ)) : ℂ) ^ s * (n : ℂ) ^ s := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [← Complex.ofReal_natCast n, ← Complex.mul_cpow_ofReal_nonneg (div_nonneg hx (Nat.cast_nonneg _)) (Nat.cast_nonneg _)]
  congr 1
  rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hn']

theorem perron_weighted_real (a : ℕ → ℂ) (c μ : ℝ) (hc : 0 < c) (hμ : 1 < c + μ)
    (ha : Summable fun n : ℕ => ‖a n‖ / (n : ℝ) ^ c) (N : ℝ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, a n * ((1 - ((n : ℝ) / N) ^ μ : ℝ) : ℂ)
      = (1 / (2 * Real.pi)) * ∫ t : ℝ, LSeries a ((c : ℂ) + t * I) * ((N : ℂ) ^ ((c : ℂ) + t * I)
          * (1 / ((c : ℂ) + t * I) - 1 / ((c : ℂ) + t * I + μ))) := by
  set F : ℕ → ℝ → ℂ := fun n t => if n = 0 then 0 else a n * Kmu c μ ((N : ℝ) / n) t with hF
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one hN
  have hpos : ∀ n : ℕ, n ≠ 0 → (0 : ℝ) < (N : ℝ) / n := fun n hn =>
    div_pos hNpos (by exact_mod_cast Nat.pos_of_ne_zero hn)

  have hpt : ∀ t : ℝ, LSeries a ((c : ℂ) + t * I) * ((N : ℂ) ^ ((c : ℂ) + t * I)
          * (1 / ((c : ℂ) + t * I) - 1 / ((c : ℂ) + t * I + μ))) = ∑' n, F n t := by
    intro t
    rw [LSeries, ← tsum_mul_right]
    congr 1
    funext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hF]
    · simp only [hF, ite_eq_right hn, LSeries.term_of_ne_zero hn, Kmu]
      have hns : (n : ℂ) ^ ((c : ℂ) + t * I) ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff]
        exact fun h => hn (by exact_mod_cast h.1)
      rw [cpow_split_real N hNpos.le hn, div_mul_eq_mul_div, div_eq_iff hns]
      ring
  have hint : ∀ n, Integrable (F n) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hF]
    · simp only [hF, ite_eq_right hn]
      exact (integrable_Kmu hc hμ (hpos n hn)).const_mul _
  set Ik : ℝ := ∫ t : ℝ, ‖1 / ((c : ℂ) + t * I) - 1 / ((c : ℂ) + t * I + μ)‖ with hIk
  have hnorm : ∀ n, ∫ t, ‖F n t‖ = ‖a n‖ / (n : ℝ) ^ c * ((N : ℝ) ^ c * Ik) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hF, Real.zero_rpow hc.ne']
    · simp only [hF, ite_eq_right hn, norm_mul, norm_Kmu (hpos n hn)]
      rw [hIk, ← integral_const_mul, ← integral_const_mul]
      congr 1
      funext t
      rw [Real.div_rpow hNpos.le (Nat.cast_nonneg n)]
      ring
  have hsum : Summable fun n => ∫ t, ‖F n t‖ := by
    simp only [hnorm]
    exact ha.mul_right _
  have hkey : ∀ n, (1 / (2 * Real.pi) : ℂ) * ∫ t, F n t
      = if n ∈ Finset.Icc 1 ⌊N⌋₊ then a n * ((1 - ((n : ℝ) / N) ^ μ : ℝ) : ℂ) else 0 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hF]
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
      exact mul_ne_zero two_ne_zero this
    simp only [hF, ite_eq_right hn]
    rw [integral_const_mul, integral_Kmu _ _ _ (hpos n hn) hc hμ]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    by_cases h : (n : ℝ) ≤ N
    · have hmem : n ∈ Finset.Icc 1 ⌊N⌋₊ :=
        Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn, (Nat.le_floor_iff hNpos.le).mpr h⟩
      have h1 : 1 ≤ N/n := (le_div_iff₀ hn0).2 (by simpa)
      rw [ite_eq_left h1, ite_eq_left hmem]
      have h2 : (N / n) ^ (-μ) = ((n : ℝ) / N) ^ μ := by
        rw [Real.rpow_neg (hpos n hn).le, ← Real.inv_rpow (hpos n hn).le, inv_div]
      rw [h2]
      field_simp
    · have hmem : n ∉ Finset.Icc 1 ⌊N⌋₊ :=
        fun hm => h ((Nat.le_floor_iff hNpos.le).mp (Finset.mem_Icc.mp hm).2)
      have h1 : ¬ 1 ≤ N/n := fun he => h (by simpa using (le_div_iff₀ hn0).mp he)
      rw [ite_eq_right h1, ite_eq_right hmem]
      simp
  rw [funext hpt, ← integral_tsum_of_summable_integral_norm hint hsum, ← tsum_mul_left]
  simp only [hkey]
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊N⌋₊)]
  · exact Finset.sum_congr rfl fun n hn => (ite_eq_left hn).symm
  · intro n hn
    exact ite_eq_right hn

theorem explicit_formula_real (x : ℝ) (hx : 1 ≤ x) (μ : ℝ) (hμ : 0 < μ ∨ μ < -1)
    (hne : ∀ k : ℕ, trivZero k + μ ≠ 0) :
    Summable (fun ρ : {ρ : ℂ // riemannXi ρ = 0} =>
        (analyticOrderNatAt riemannXi ρ : ℂ) * pairE x μ ρ) ∧
    Summable (fun k : ℕ => pairE x μ (trivZero k)) ∧
    (((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n : ℝ) * (1 - ((n : ℝ) / x) ^ μ) : ℝ)) : ℂ)
      = pairE x μ 1 - (Real.log (2 * Real.pi) : ℂ) * ((1 - (x : ℝ) ^ (-μ) : ℝ) : ℂ)
        - (∑' ρ : {ρ : ℂ // riemannXi ρ = 0}, (analyticOrderNatAt riemannXi ρ : ℂ) * pairE x μ ρ)
        - ∑' k : ℕ, pairE x μ (trivZero k) := by
  classical
  have : Countable {ρ : ℂ // riemannXi ρ = 0} := countable_riemannXi_zeros
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = 2 + |μ| := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hc_def]; positivity
  have hc1 : 1 ≤ c - 1 := by rw [hc_def]; linarith [abs_nonneg μ]
  have hcμ : 1 < c + μ := by
    rcases hμ with h | h
    · rw [hc_def, abs_of_pos h]; linarith
    · rw [hc_def, abs_of_neg (by linarith)]; linarith
  have hcμ0 : 0 < c + μ := by linarith
  have hμ1 : (1 : ℂ) + μ ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    rcases hμ with h' | h' <;> linarith
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one hx
  have hx1 : (1 : ℝ) ≤ x := hx
  obtain ⟨K, hK0, hK⟩ := integral_norm_pairK_le (δ := 1) one_pos
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = K * (x : ℝ) ^ c * |μ| * (1 + |μ - 1|) ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hKw : ∀ w : ℂ, w ≠ 0 → w.re ≤ c - 1 →
      Integrable (pairK x c μ w) ∧ ∫ t : ℝ, ‖pairK x c μ w t‖ ≤ M * ‖w‖ ^ (-(3 / 2 : ℝ)) := by
    intro w hw0 hw
    rw [hM]
    exact hK x c μ hxpos hcμ w hw0 hw

  have hρ : ∀ ρ : {ρ : ℂ // riemannXi ρ = 0},
      (ρ : ℂ) ≠ 0 ∧ (ρ : ℂ).re ≤ c - 1 ∧ (ρ : ℂ).re < c ∧ (ρ : ℂ) + μ ≠ 0 := by
    intro ρ
    obtain ⟨h0, h1⟩ := riemannXi_zero_re_mem ρ.2
    refine ⟨riemannXi_zero_ne_zero ρ.2, by linarith, by linarith, ?_⟩
    intro h
    have := congrArg Complex.re h
    simp at this
    rcases hμ with h' | h' <;> linarith
  have hτ : ∀ k : ℕ, trivZero k ≠ 0 ∧ (trivZero k).re ≤ c - 1 ∧ (trivZero k).re < c := by
    intro k
    have hr := trivZero_re k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    refine ⟨trivZero_ne_zero k, ?_, ?_⟩ <;> rw [hr] <;> linarith

  have hF1int : ∀ ρ : {ρ : ℂ // riemannXi ρ = 0},
      Integrable (fun t => (analyticOrderNatAt riemannXi ρ : ℂ) * pairK x c μ ρ t) :=
    fun ρ => ((hKw ρ (hρ ρ).1 (hρ ρ).2.1).1).const_mul _
  have hF1norm : ∀ ρ : {ρ : ℂ // riemannXi ρ = 0},
      ∫ t, ‖(analyticOrderNatAt riemannXi ρ : ℂ) * pairK x c μ ρ t‖
        = (analyticOrderNatAt riemannXi ρ : ℝ) * ∫ t, ‖pairK x c μ ρ t‖ := by
    intro ρ
    simp_rw [norm_mul, Complex.norm_natCast]
    exact integral_const_mul _ _
  have hsumH := summable_riemannXi_zeros_rpow (τ := 1 + 1 / 2) (by norm_num)
  have hF1sum : Summable fun ρ : {ρ : ℂ // riemannXi ρ = 0} =>
      ∫ t, ‖(analyticOrderNatAt riemannXi ρ : ℂ) * pairK x c μ ρ t‖ := by
    refine (hsumH.mul_left M).of_nonneg_of_le
      (fun ρ => integral_nonneg fun t => norm_nonneg _) (fun ρ => ?_)
    rw [hF1norm]
    have h := (hKw ρ (hρ ρ).1 (hρ ρ).2.1).2
    have e : ‖(ρ : ℂ)‖ ^ (-(3 / 2 : ℝ)) = 1 / ‖(ρ : ℂ)‖ ^ (1 + 1 / 2 : ℝ) := by
      rw [Real.rpow_neg (norm_nonneg _), one_div]; norm_num
    rw [e] at h
    calc (analyticOrderNatAt riemannXi ρ : ℝ) * ∫ t, ‖pairK x c μ ρ t‖
        ≤ (analyticOrderNatAt riemannXi ρ : ℝ) * (M * (1 / ‖(ρ : ℂ)‖ ^ (1 + 1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
      _ = M * ((analyticOrderNatAt riemannXi ρ : ℝ) / ‖(ρ : ℂ)‖ ^ (1 + 1 / 2 : ℝ)) := by ring
  have hS1 := hasSum_integral_of_summable_integral_norm hF1int hF1sum
  have hS1' : HasSum
      (fun ρ : {ρ : ℂ // riemannXi ρ = 0} => (analyticOrderNatAt riemannXi ρ : ℂ) * pairE x μ ρ)
      ((1 / (2 * Real.pi) : ℂ) * ∫ t, ∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
        (analyticOrderNatAt riemannXi ρ : ℂ) * pairK x c μ ρ t) := by
    have := hS1.mul_left (1 / (2 * Real.pi) : ℂ)
    convert this using 1
    funext ρ
    rw [integral_const_mul, integral_pairK x c μ hx1 hc hcμ ρ (hρ ρ).2.2.1 (hρ ρ).1 (hρ ρ).2.2.2]
    field_simp
  have hS1i := SchoenfeldRH.Lemmas.p8.integrable_tsum_of_summable_integral_norm hF1int hF1sum

  have hF2int : ∀ k : ℕ, Integrable (fun t => pairK x c μ (trivZero k) t) :=
    fun k => (hKw _ (hτ k).1 (hτ k).2.1).1
  have hsumk : Summable fun k : ℕ => ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
    have := (summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1))
    simpa [Nat.cast_add, Nat.cast_one] using this
  have hF2sum : Summable fun k : ℕ => ∫ t, ‖pairK x c μ (trivZero k) t‖ := by
    refine (hsumk.mul_left M).of_nonneg_of_le
      (fun k => integral_nonneg fun t => norm_nonneg _) (fun k => ?_)
    refine (hKw _ (hτ k).1 (hτ k).2.1).2.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hM0
    rw [norm_trivZero]
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    exact Real.rpow_le_rpow_of_nonpos hk (by linarith) (by norm_num)
  have hS2 := hasSum_integral_of_summable_integral_norm hF2int hF2sum
  have hS2' : HasSum (fun k : ℕ => pairE x μ (trivZero k))
      ((1 / (2 * Real.pi) : ℂ) * ∫ t, ∑' k : ℕ, pairK x c μ (trivZero k) t) := by
    have := hS2.mul_left (1 / (2 * Real.pi) : ℂ)
    convert this using 1
    funext k
    rw [integral_pairK x c μ hx1 hc hcμ _ (hτ k).2.2 (hτ k).1 (hne k)]
    field_simp
  have hS2i := SchoenfeldRH.Lemmas.p8.integrable_tsum_of_summable_integral_norm hF2int hF2sum
  refine ⟨hS1'.summable, hS2'.summable, ?_⟩

  have hpt : ∀ t : ℝ, LSeries (fun n => (Λ n : ℂ)) ((c : ℂ) + t * I) *
        ((x : ℂ) ^ ((c : ℂ) + t * I) * (1 / ((c : ℂ) + t * I) - 1 / ((c : ℂ) + t * I + μ)))
      = pairK x c μ 1 t - (Real.log (2 * Real.pi) : ℂ) * Kmu c μ x t
        - ∑' ρ : {ρ : ℂ // riemannXi ρ = 0}, (analyticOrderNatAt riemannXi ρ : ℂ) * pairK x c μ ρ t
        - ∑' k : ℕ, pairK x c μ (trivZero k) t := by
    intro t
    have hre : 1 < ((c : ℂ) + t * I).re := by simp; linarith
    have hG : (x : ℂ) ^ ((c : ℂ) + t * I) * (1 / ((c : ℂ) + t * I) - 1 / ((c : ℂ) + t * I + μ))
        = Kmu c μ x t := by
      simp only [Kmu]
    rw [hG, LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre, neg_div, neg_logDeriv_zeta_eq hre]
    rw [sub_mul, sub_mul, sub_mul, ← tsum_mul_right, ← tsum_mul_right]
    have h1 : (1 / ((c : ℂ) + t * I - 1) + 1 / 1) * Kmu c μ x t = pairK x c μ 1 t :=
      pair_mul_kappa hc hcμ0 (by simp; linarith) one_ne_zero t
    rw [div_one] at h1
    have hρK : ∀ ρ : {ρ : ℂ // riemannXi ρ = 0},
        (analyticOrderNatAt riemannXi ρ : ℂ) * (1 / ((c : ℂ) + t * I - ρ) + 1 / ρ) * Kmu c μ x t
          = (analyticOrderNatAt riemannXi ρ : ℂ) * pairK x c μ ρ t := by
      intro ρ
      rw [mul_assoc]
      exact congrArg _ (pair_mul_kappa hc hcμ0 (hρ ρ).2.2.1 (hρ ρ).1 t)
    have hτK : ∀ k : ℕ, (1 / ((c : ℂ) + t * I - trivZero k) + 1 / trivZero k) * Kmu c μ x t
        = pairK x c μ (trivZero k) t := fun k => pair_mul_kappa hc hcμ0 (hτ k).2.2 (hτ k).1 t
    rw [h1]
    simp only [hρK, hτK]
  have hP := perron_weighted_real (fun n => (Λ n : ℂ)) c μ hc hcμ ?_ x hx
  swap
  · have := (LSeriesSummable_vonMangoldt (s := (c : ℂ)) (by simp; linarith))
    rw [LSeriesSummable, ← summable_norm_iff] at this
    refine this.congr fun n => ?_
    rw [LSeries.norm_term_eq]
    split_ifs with hn
    · subst hn; simp
    · simp
  simp only [hpt] at hP
  have hA : Integrable (pairK x c μ 1) := (hKw 1 one_ne_zero (by simp; linarith)).1
  have hB : Integrable (fun t => (Real.log (2 * Real.pi) : ℂ) * Kmu c μ x t) :=
    (integrable_Kmu hc hcμ hxpos).const_mul _
  have hAB : Integrable (fun t => pairK x c μ 1 t - (Real.log (2 * Real.pi) : ℂ) * Kmu c μ x t) :=
    hA.sub hB
  have hABC : Integrable (fun t => pairK x c μ 1 t - (Real.log (2 * Real.pi) : ℂ) * Kmu c μ x t
      - ∑' ρ : {ρ : ℂ // riemannXi ρ = 0}, (analyticOrderNatAt riemannXi ρ : ℂ) * pairK x c μ ρ t) :=
    hAB.sub hS1i
  rw [integral_sub hABC hS2i, integral_sub hAB hS1i,
    integral_sub hA hB, integral_const_mul, integral_Kmu _ _ _ hxpos hc hcμ,
    integral_pairK x c μ hx1 hc hcμ 1 (by simp; linarith) one_ne_zero hμ1] at hP
  simp only [hx1, ↓reduceIte] at hP
  rw [hS1'.tsum_eq, hS2'.tsum_eq]
  have hL : ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n : ℝ) * (1 - ((n : ℝ) / x) ^ μ) : ℝ) : ℂ)
      = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n : ℂ) * ((1 - ((n : ℝ) / x) ^ μ : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp only [Complex.ofReal_mul]
  rw [hL, hP]
  field_simp


end RealExplicit

end

namespace SmoothedPsi

open Complex ArithmeticFunction SchoenfeldRH SchoenfeldRH.Explicit MeasureTheory Set


noncomputable def ker (t : ℝ) : ℝ := (Real.log t + 1) / (t ^ (2 : ℕ) * Real.log t ^ (2 : ℕ))

noncomputable def ker' (t : ℝ) : ℝ :=
  -(2 * Real.log t ^ (2 : ℕ) + 3 * Real.log t + 2) / (t ^ (3 : ℕ) * Real.log t ^ (3 : ℕ))

noncomputable def gker (t : ℝ) : ℝ := 1 / (t * Real.log t)

noncomputable def psi1 (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (t - (n : ℝ)) * ArithmeticFunction.vonMangoldt n

theorem hasDerivAt_ker {t : ℝ} (ht : 1 < t) : HasDerivAt ker (ker' t) t := by
  have ht0 : t ≠ 0 := by linarith
  have hL : Real.log t ≠ 0 := ne_of_gt (Real.log_pos ht)
  have hne2 : t ^ (2 : ℕ) * Real.log t ^ (2 : ℕ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 ht0) (pow_ne_zero 2 hL)
  have hne3 : t ^ (3 : ℕ) * Real.log t ^ (3 : ℕ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 ht0) (pow_ne_zero 3 hL)
  have hlog : HasDerivAt Real.log (1 / t) t := (Real.hasDerivAt_log ht0).congr_deriv (by rw [one_div])
  have hid : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id' t
  have hsq : HasDerivAt (fun x : ℝ => x ^ (2 : ℕ)) (t + t) t := by
    refine ((hid.pow (2 : ℕ)).congr_deriv ?_)
    norm_num
    ring
  have hlogsq : HasDerivAt (fun x : ℝ => Real.log x ^ (2 : ℕ))
      (2 * Real.log t / t) t := by
    refine ((hlog.pow (2 : ℕ)).congr_deriv ?_)
    norm_num
    ring
  have hden : HasDerivAt (fun x : ℝ => x ^ (2 : ℕ) * Real.log x ^ (2 : ℕ))
      ((t + t) * Real.log t ^ (2 : ℕ) + t ^ (2 : ℕ) * (2 * Real.log t / t)) t :=
    hsq.mul hlogsq
  have h := (hlog.add_const (1 : ℝ)).div hden hne2
  unfold ker
  refine h.congr_deriv ?_
  unfold ker'
  field_simp [ht0, hL, hne2, hne3]
  ring

theorem ker'_nonpos {t : ℝ} (ht : 1 < t) : ker' t ≤ 0 := by
  have ht0 : 0 < t := by linarith
  have hL : 0 < Real.log t := Real.log_pos ht
  unfold ker'
  have hnum : 0 < 2 * Real.log t ^ (2 : ℕ) + 3 * Real.log t + 2 := by positivity
  have hden : 0 < t ^ (3 : ℕ) * Real.log t ^ (3 : ℕ) := by positivity
  rw [neg_div]
  exact neg_nonpos.mpr (le_of_lt (div_pos hnum hden))

theorem hasDerivAt_gker {t : ℝ} (ht : 1 < t) : HasDerivAt gker (-ker t) t := by
  have ht0 : t ≠ 0 := by linarith
  have hL : Real.log t ≠ 0 := ne_of_gt (Real.log_pos ht)
  have hne : t * Real.log t ≠ 0 := mul_ne_zero ht0 hL
  have hne2 : t ^ (2 : ℕ) * Real.log t ^ (2 : ℕ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 ht0) (pow_ne_zero 2 hL)
  have hlog : HasDerivAt Real.log (1 / t) t := (Real.hasDerivAt_log ht0).congr_deriv (by rw [one_div])
  have hden : HasDerivAt (fun x : ℝ => x * Real.log x) (1 * Real.log t + t * (1 / t)) t :=
    (hasDerivAt_id' t).mul hlog
  have h := (hasDerivAt_const t (1 : ℝ)).div hden hne
  unfold gker
  refine h.congr_deriv ?_
  unfold ker
  field_simp [ht0, hL, hne, hne2]
  ring

lemma contDiffAt_ker {x : ℝ} (hx : 1 < x) : ContDiffAt ℝ 1 ker x := by
  have hx0 : x ≠ 0 := by linarith
  have hl : ContDiffAt ℝ 1 Real.log x := Real.contDiffAt_log.mpr hx0
  have hid : ContDiffAt ℝ 1 (fun t : ℝ => t) x := contDiffAt_id
  unfold ker
  refine ContDiffAt.div (hl.add contDiffAt_const) ((hid.pow 2).mul (hl.pow 2)) ?_
  exact mul_ne_zero (pow_ne_zero 2 hx0) (pow_ne_zero 2 (ne_of_gt (Real.log_pos hx)))

lemma contDiffOn_ker {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ContDiffOn ℝ 1 ker (Set.uIcc a b) := by
  rw [Set.uIcc_of_le hab]
  intro x hx
  exact (contDiffAt_ker (by linarith [hx.1])).contDiffWithinAt

lemma continuousOn_ker {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ContinuousOn ker (Set.uIcc a b) := (contDiffOn_ker ha hab).continuousOn

lemma continuousAt_ker' {x : ℝ} (hx : 1 < x) : ContinuousAt ker' x := by
  have hx0 : x ≠ 0 := by linarith
  have hl : ContinuousAt Real.log x := Real.continuousAt_log hx0
  unfold ker'
  refine ContinuousAt.div ?_ ?_ ?_
  · exact (((continuousAt_const.mul (hl.pow 2)).add (continuousAt_const.mul hl)).add
      continuousAt_const).neg
  · exact (continuousAt_id.pow 3).mul (hl.pow 3)
  · exact mul_ne_zero (pow_ne_zero 3 hx0) (pow_ne_zero 3 (ne_of_gt (Real.log_pos hx)))

lemma continuousOn_ker' {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ContinuousOn ker' (Set.uIcc a b) := by
  rw [Set.uIcc_of_le hab]
  intro x hx
  exact (continuousAt_ker' (by linarith [hx.1])).continuousWithinAt

theorem integral_ker {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, ker t = gker a - gker b := by
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt gker (-ker x) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact hasDerivAt_gker (by linarith [hx.1])
  have hint : IntervalIntegrable (fun x => -ker x) MeasureTheory.volume a b :=
    (continuousOn_ker ha hab).intervalIntegrable.neg
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_neg] at h
  linarith

theorem integral_abs_ker' {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, |ker' t| = ker a - ker b := by
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt ker (ker' x) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact hasDerivAt_ker (by linarith [hx.1])
  have hint : IntervalIntegrable ker' MeasureTheory.volume a b :=
    (continuousOn_ker' ha hab).intervalIntegrable
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have h2 : ∫ t in a..b, |ker' t| = ∫ t in a..b, -ker' t := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hab] at hx
    exact abs_of_nonpos (ker'_nonpos (by linarith [hx.1]))
  rw [h2, intervalIntegral.integral_neg, h]
  ring

lemma psi_nonneg (t : ℝ) : 0 ≤ Chebyshev.psi t := by
  unfold Chebyshev.psi
  exact Finset.sum_nonneg (fun n _ => ArithmeticFunction.vonMangoldt_nonneg)

lemma chebyshev_psi_eq (t : ℝ) :
    Chebyshev.psi t = ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n := by
  have hset : Finset.Ioc (0 : ℕ) ⌊t⌋₊ = Finset.Icc 1 ⌊t⌋₊ := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  unfold Chebyshev.psi
  rw [hset]

lemma sum_Icc_split (f : ℕ → ℝ) {M N : ℕ} (hMN : M ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, f n = ∑ n ∈ Finset.Icc 1 M, f n + ∑ n ∈ Finset.Ioc M N, f n := by
  have hset : Finset.Icc 1 N = Finset.Icc 1 M ∪ Finset.Ioc M N := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    omega
  rw [hset, Finset.sum_union]
  rw [Finset.disjoint_left]
  intro n hn1 hn2
  simp only [Finset.mem_Icc, Finset.mem_Ioc] at hn1 hn2
  omega

lemma psi1_sub_eq {s t : ℝ} (hst : s ≤ t) :
    psi1 t - psi1 s =
      (t - s) * ∑ n ∈ Finset.Icc 1 ⌊s⌋₊, ArithmeticFunction.vonMangoldt n +
        ∑ n ∈ Finset.Ioc ⌊s⌋₊ ⌊t⌋₊, (t - (n : ℝ)) * ArithmeticFunction.vonMangoldt n := by
  have hMN : ⌊s⌋₊ ≤ ⌊t⌋₊ := Nat.floor_mono hst
  unfold psi1
  rw [sum_Icc_split (fun n => (t - (n : ℝ)) * ArithmeticFunction.vonMangoldt n) hMN]
  have hA : ∑ n ∈ Finset.Icc 1 ⌊s⌋₊, (t - (n : ℝ)) * ArithmeticFunction.vonMangoldt n =
      ∑ n ∈ Finset.Icc 1 ⌊s⌋₊, (s - (n : ℝ)) * ArithmeticFunction.vonMangoldt n +
        (t - s) * ∑ n ∈ Finset.Icc 1 ⌊s⌋₊, ArithmeticFunction.vonMangoldt n := by
    have h : ∀ n : ℕ, (t - (n : ℝ)) * ArithmeticFunction.vonMangoldt n =
        (s - (n : ℝ)) * ArithmeticFunction.vonMangoldt n +
          (t - s) * ArithmeticFunction.vonMangoldt n := fun n => by ring
    simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hA]
  ring

lemma psi1_sub_bounds {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    0 ≤ psi1 t - psi1 s ∧ psi1 t - psi1 s ≤ (t - s) * Chebyshev.psi t := by
  have hMN : ⌊s⌋₊ ≤ ⌊t⌋₊ := Nat.floor_mono hst
  have hterm : ∀ n ∈ Finset.Ioc ⌊s⌋₊ ⌊t⌋₊,
      0 ≤ (t - (n : ℝ)) * ArithmeticFunction.vonMangoldt n ∧
        (t - (n : ℝ)) * ArithmeticFunction.vonMangoldt n ≤
          (t - s) * ArithmeticFunction.vonMangoldt n := by
    intro n hn
    simp only [Finset.mem_Ioc] at hn
    have hns : s < (n : ℝ) := by
      have h1 : s < (⌊s⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one s
      have h2 : (⌊s⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn.1
      linarith
    have hnt : (n : ℝ) ≤ t := by
      have h1 : (n : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast hn.2
      have h2 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith)
      linarith
    have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    exact ⟨mul_nonneg (by linarith) hΛ, mul_le_mul_of_nonneg_right (by linarith) hΛ⟩
  have hsum_nonneg : 0 ≤
      ∑ n ∈ Finset.Ioc ⌊s⌋₊ ⌊t⌋₊, (t - (n : ℝ)) * ArithmeticFunction.vonMangoldt n :=
    Finset.sum_nonneg (fun n hn => (hterm n hn).1)
  have hsum_le : ∑ n ∈ Finset.Ioc ⌊s⌋₊ ⌊t⌋₊, (t - (n : ℝ)) * ArithmeticFunction.vonMangoldt n ≤
      (t - s) * ∑ n ∈ Finset.Ioc ⌊s⌋₊ ⌊t⌋₊, ArithmeticFunction.vonMangoldt n := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun n hn => (hterm n hn).2)
  have hP : 0 ≤ ∑ n ∈ Finset.Icc 1 ⌊s⌋₊, ArithmeticFunction.vonMangoldt n :=
    Finset.sum_nonneg (fun n _ => ArithmeticFunction.vonMangoldt_nonneg)
  refine ⟨?_, ?_⟩
  · rw [psi1_sub_eq hst]
    have : 0 ≤ (t - s) * ∑ n ∈ Finset.Icc 1 ⌊s⌋₊, ArithmeticFunction.vonMangoldt n :=
      mul_nonneg (by linarith) hP
    linarith
  · rw [psi1_sub_eq hst, chebyshev_psi_eq t, sum_Icc_split ArithmeticFunction.vonMangoldt hMN]
    calc (t - s) * ∑ n ∈ Finset.Icc 1 ⌊s⌋₊, ArithmeticFunction.vonMangoldt n +
          ∑ n ∈ Finset.Ioc ⌊s⌋₊ ⌊t⌋₊, (t - (n : ℝ)) * ArithmeticFunction.vonMangoldt n
        ≤ (t - s) * ∑ n ∈ Finset.Icc 1 ⌊s⌋₊, ArithmeticFunction.vonMangoldt n +
          (t - s) * ∑ n ∈ Finset.Ioc ⌊s⌋₊ ⌊t⌋₊, ArithmeticFunction.vonMangoldt n := by
          linarith
      _ = (t - s) * (∑ n ∈ Finset.Icc 1 ⌊s⌋₊, ArithmeticFunction.vonMangoldt n +
          ∑ n ∈ Finset.Ioc ⌊s⌋₊ ⌊t⌋₊, ArithmeticFunction.vonMangoldt n) :=
          (mul_add _ _ _).symm

lemma abs_psi1_sub_le (b : ℝ) {x y : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hxb : x ≤ b) (hyb : y ≤ b) :
    |psi1 x - psi1 y| ≤ Chebyshev.psi b * |x - y| := by
  rcases le_total x y with hxy | hyx
  · have h1 := psi1_sub_bounds hx0 hxy
    rw [abs_sub_comm (psi1 x) (psi1 y), abs_of_nonneg h1.1, abs_sub_comm x y,
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    calc psi1 y - psi1 x ≤ (y - x) * Chebyshev.psi y := h1.2
      _ ≤ (y - x) * Chebyshev.psi b :=
          mul_le_mul_of_nonneg_left (Chebyshev.psi_mono hyb) (sub_nonneg.mpr hxy)
      _ = Chebyshev.psi b * (y - x) := mul_comm _ _
  · have h1 := psi1_sub_bounds hy0 hyx
    rw [abs_of_nonneg h1.1, abs_of_nonneg (sub_nonneg.mpr hyx)]
    calc psi1 x - psi1 y ≤ (x - y) * Chebyshev.psi x := h1.2
      _ ≤ (x - y) * Chebyshev.psi b :=
          mul_le_mul_of_nonneg_left (Chebyshev.psi_mono hxb) (sub_nonneg.mpr hyx)
      _ = Chebyshev.psi b * (x - y) := mul_comm _ _

lemma lipschitzOnWith_psi1 {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    LipschitzOnWith ⟨Chebyshev.psi b, psi_nonneg b⟩ psi1 (Set.uIcc a b) := by
  rw [Set.uIcc_of_le hab]
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [Real.dist_eq, Real.dist_eq]
  exact abs_psi1_sub_le b (by linarith [hx.1]) (by linarith [hy.1]) hx.2 hy.2

lemma psi1_eq_on_Ioo (k : ℕ) {s : ℝ} (hs : s ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1)) :
    psi1 s = psi1 (k : ℝ) +
      (s - (k : ℝ)) * ∑ n ∈ Finset.Icc 1 k, ArithmeticFunction.vonMangoldt n := by
  have hs0 : 0 ≤ s := by linarith [hs.1]
  have hfloor : ⌊s⌋₊ = k :=
    (Nat.floor_eq_iff hs0).mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  unfold psi1
  rw [hfloor, Nat.floor_natCast]
  have h : ∀ n : ℕ, (s - (n : ℝ)) * ArithmeticFunction.vonMangoldt n =
      ((k : ℝ) - (n : ℝ)) * ArithmeticFunction.vonMangoldt n +
        (s - (k : ℝ)) * ArithmeticFunction.vonMangoldt n := fun n => by ring
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]

lemma hasDerivAt_psi1_of_not_nat {t : ℝ}
    (ht : t ∉ Set.range (fun n : ℕ => (n : ℝ))) :
    HasDerivAt psi1 (Chebyshev.psi t) t := by
  rcases le_or_gt 0 t with ht0 | ht0
  · set k : ℕ := ⌊t⌋₊
    have hk_le : (k : ℝ) ≤ t := Nat.floor_le ht0
    have hk_lt : (k : ℝ) < t := by
      refine lt_of_le_of_ne hk_le ?_
      intro h
      exact ht ⟨k, by linarith⟩
    have hk1 : t < (k : ℝ) + 1 := Nat.lt_floor_add_one t
    have hP : Chebyshev.psi t = ∑ n ∈ Finset.Icc 1 k, ArithmeticFunction.vonMangoldt n := by
      rw [chebyshev_psi_eq t]
    rw [hP]
    have hd : HasDerivAt (fun s : ℝ => psi1 (k : ℝ) +
        (s - (k : ℝ)) * ∑ n ∈ Finset.Icc 1 k, ArithmeticFunction.vonMangoldt n)
        (∑ n ∈ Finset.Icc 1 k, ArithmeticFunction.vonMangoldt n) t := by
      simpa using (((hasDerivAt_id' t).sub_const (k : ℝ)).mul_const
        (∑ n ∈ Finset.Icc 1 k, ArithmeticFunction.vonMangoldt n)).const_add (psi1 (k : ℝ))
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hk_lt hk1] with s hs
    exact psi1_eq_on_Ioo k hs
  · have ht1 : t < 1 := by linarith
    have hP : Chebyshev.psi t = 0 := by
      rw [chebyshev_psi_eq t, Nat.floor_eq_zero.mpr ht1]
      simp
    rw [hP]
    have hd : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := hasDerivAt_const t 0
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht1] with s hs
    have hfloor : ⌊s⌋₊ = 0 := Nat.floor_eq_zero.mpr hs
    unfold psi1
    rw [hfloor]
    simp

lemma deriv_psi1_ae :
    ∀ᵐ t ∂MeasureTheory.volume, deriv psi1 t = Chebyshev.psi t := by
  have h : ∀ᵐ t ∂MeasureTheory.volume, t ∉ Set.range (fun n : ℕ => (n : ℝ)) :=
    (Set.countable_range _).ae_notMem MeasureTheory.volume
  filter_upwards [h] with t ht
  exact (hasDerivAt_psi1_of_not_nat ht).deriv

theorem ibp {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, Chebyshev.psi t * ker t =
      psi1 b * ker b - psi1 a * ker a - ∫ t in a..b, psi1 t * ker' t := by
  have hker : AbsolutelyContinuousOnInterval ker a b :=
    (contDiffOn_ker ha hab).absolutelyContinuousOnInterval
  have hpsi : AbsolutelyContinuousOnInterval psi1 a b :=
    (lipschitzOnWith_psi1 ha hab).absolutelyContinuousOnInterval
  have h := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul hker hpsi
  have h1 : ∫ x in a..b, ker x * deriv psi1 x = ∫ x in a..b, Chebyshev.psi x * ker x := by
    rw [intervalIntegral.integral_congr_ae]
    filter_upwards [deriv_psi1_ae] with x hx _
    rw [hx, mul_comm]
  have h2 : ∫ x in a..b, deriv ker x * psi1 x = ∫ x in a..b, psi1 x * ker' x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hab] at hx
    rw [(hasDerivAt_ker (by linarith [hx.1])).deriv, mul_comm]
  rw [h1, h2] at h
  rw [mul_comm (ker b) (psi1 b), mul_comm (ker a) (psi1 a)] at h
  exact h


abbrev K : Type := { z : ℂ // 0 < z.re ∧ z.re < 1 ∧ riemannZeta z = 0 }

noncomputable def m (z : K) : ℂ := ((analyticOrderNatAt riemannZeta (z : ℂ) : ℕ) : ℂ)

private lemma aux_riemannXi_form : ∀ s : ℂ, s ≠ 0 → s ≠ 1 →
    riemannXi s = s * (s - 1) * completedRiemannZeta s / 2 :=
  fun _ h0 h1 => riemannXi_eq_mul_completedRiemannZeta h0 h1

private noncomputable def aux_zeroEquiv : {ρ : ℂ // riemannXi ρ = 0} ≃ K :=
  XiZetaOrder.zeroEquiv riemannXi aux_riemannXi_form riemannXi_zero_re_mem

private lemma aux_zeroEquiv_val (ρ : {ρ : ℂ // riemannXi ρ = 0}) :
    ((aux_zeroEquiv ρ : K) : ℂ) = (ρ : ℂ) := rfl

private lemma aux_m_zeroEquiv (ρ : {ρ : ℂ // riemannXi ρ = 0}) :
    m (aux_zeroEquiv ρ) = ((analyticOrderNatAt riemannXi (ρ : ℂ) : ℕ) : ℂ) := by
  unfold m
  rw [aux_zeroEquiv_val, XiZetaOrder.order_eq riemannXi aux_riemannXi_form differentiable_riemannXi (ρ : ℂ)
    (riemannXi_zero_re_mem ρ.property)]


private lemma aux_norm_term_bound (ρ : {ρ : ℂ // riemannXi ρ = 0}) :
    ‖((analyticOrderNatAt riemannXi (ρ : ℂ) : ℕ) : ℂ) / ((ρ : ℂ) * ((ρ : ℂ) + 1))‖
      ≤ 2 * ((analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ (3 / 2 : ℝ)) := by
  obtain ⟨h0, h1⟩ := riemannXi_zero_re_mem ρ.property
  have ha : 0 < ‖(ρ : ℂ)‖ := norm_pos_iff.mpr (riemannXi_zero_ne_zero ρ.property)
  have hb : 1 ≤ ‖(ρ : ℂ) + 1‖ := by
    have hre := Complex.abs_re_le_norm ((ρ : ℂ) + 1)
    rw [Complex.add_re, Complex.one_re, abs_of_pos (by linarith : 0 < (ρ : ℂ).re + 1)] at hre
    linarith
  have hab : ‖(ρ : ℂ)‖ ≤ ‖(ρ : ℂ) + 1‖ + 1 := by
    have := norm_sub_le ((ρ : ℂ) + 1) 1
    simpa using this
  have hsq : ‖(ρ : ℂ)‖ ^ (1 / 2 : ℝ) ≤ 2 * ‖(ρ : ℂ) + 1‖ := by
    calc ‖(ρ : ℂ)‖ ^ (1 / 2 : ℝ) ≤ (2 * ‖(ρ : ℂ) + 1‖) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow ha.le (by linarith) (by norm_num)
      _ = 2 ^ (1 / 2 : ℝ) * ‖(ρ : ℂ) + 1‖ ^ (1 / 2 : ℝ) :=
          Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ 2 * ‖(ρ : ℂ) + 1‖ :=
          mul_le_mul
            (by
              have := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num)
                (y := 1 / 2) (z := 1) (by norm_num)
              simpa using this)
            (Real.rpow_le_self_of_one_le hb (by norm_num)) (by positivity) (by norm_num)
  have h32 : ‖(ρ : ℂ)‖ ^ (3 / 2 : ℝ) = ‖(ρ : ℂ)‖ * ‖(ρ : ℂ)‖ ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ha, Real.rpow_one]
  have hkey : ‖(ρ : ℂ)‖ ^ (3 / 2 : ℝ) ≤ 2 * (‖(ρ : ℂ)‖ * ‖(ρ : ℂ) + 1‖) := by
    rw [h32]
    have := mul_le_mul_of_nonneg_left hsq ha.le
    linarith
  rw [norm_div, norm_mul, Complex.norm_natCast,
    show 2 * ((analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ (3 / 2 : ℝ))
      = 2 * (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ (3 / 2 : ℝ) by ring,
    div_le_div_iff₀ (mul_pos ha (by linarith)) (Real.rpow_pos_of_pos ha _)]
  have hm : (0 : ℝ) ≤ (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left hkey hm
  linarith

theorem summable_norm_C0 : Summable (fun z : K => ‖m z / ((z : ℂ) * ((z : ℂ) + 1))‖) := by
  have hsum := summable_riemannXi_zeros_rpow (τ := 3 / 2) (by norm_num)
  have h := (hsum.mul_left 2).of_nonneg_of_le (fun ρ => norm_nonneg _) (fun ρ => aux_norm_term_bound ρ)
  have h' : Summable (fun ρ : {ρ : ℂ // riemannXi ρ = 0} =>
      ‖m (aux_zeroEquiv ρ) / ((ρ : ℂ) * ((ρ : ℂ) + 1))‖) := by
    simpa only [aux_m_zeroEquiv] using h
  exact (aux_zeroEquiv.summable_iff (f := fun z : K => ‖m z / ((z : ℂ) * ((z : ℂ) + 1))‖)).mp h'

lemma norm_cpow_ofReal {t : ℝ} (ht : 0 < t) (w : ℂ) : ‖(t : ℂ) ^ w‖ = t ^ w.re := by
  rw [Complex.norm_cpow_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'), Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos ht, Complex.arg_ofReal_of_nonneg ht.le]
  simp

theorem summable_zero_term (x : ℝ) (hx : 2 ≤ x) :
    Summable (fun z : K => m z * (x : ℂ) ^ ((z : ℂ) + 1) / ((z : ℂ) * ((z : ℂ) + 1))) :=
by
  apply Summable.of_norm_bounded (summable_norm_C0.mul_right (x ^ (2 : ℝ)))
  intro z
  rw [show m z * (x : ℂ) ^ ((z : ℂ) + 1) / ((z : ℂ) * ((z : ℂ) + 1)) =
      (m z / ((z : ℂ) * ((z : ℂ) + 1))) * (x : ℂ) ^ ((z : ℂ) + 1) by ring,
    norm_mul, norm_cpow_ofReal (by linarith : 0 < x), Complex.add_re, Complex.one_re]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [z.property.2.1])) (norm_nonneg _)

theorem psi1_explicit (x : ℝ) (hx : 2 ≤ x) :
    ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (x - (n : ℝ)) * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
      = ((x ^ 2 / 2 : ℝ) : ℂ) - ∑' z : K, m z * (x : ℂ) ^ ((z : ℂ) + 1) / ((z : ℂ) * ((z : ℂ) + 1))
        - (Real.log (2 * Real.pi) : ℂ) * ((x - 1 : ℝ) : ℂ) - 1 / 2
        + (∑' z : K, m z / ((z : ℂ) * ((z : ℂ) + 1)))
        - (∑' k : ℕ, ZetaTrivialSeries.correction x k) := by
  have hxpos : 0 < x := by linarith
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxpos.ne'
  have hne (k : ℕ) : trivZero k + (1 : ℝ) ≠ 0 := by
    intro he
    have H := congrArg Complex.re he
    simp only [Complex.add_re, trivZero_re, Complex.ofReal_re, Complex.zero_re] at H
    linarith [k.cast_nonneg (α := ℝ)]
  obtain ⟨_, _, hE⟩ := RealExplicit.explicit_formula_real x (by linarith) 1 (Or.inl zero_lt_one) hne
  have hLreal : x * (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n : ℝ) * (1 - ((n : ℝ) / x) ^ (1 : ℝ)))
      = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (x - (n : ℝ)) * Λ n := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [Real.rpow_one]
    field_simp [hxpos.ne']
  have hL : (x : ℂ) * ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (Λ n : ℝ) * (1 - ((n : ℝ) / x) ^ (1 : ℝ)) : ℝ) : ℂ)
      = ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (x - (n : ℝ)) * Λ n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, hLreal]
  have hpairE (w : ℂ) : pairE x 1 w = RealPsiAlgebra.e x w := by
    simp only [pairE, RealPsiAlgebra.e, Complex.ofReal_one, one_mul, Complex.cpow_neg_one]
  have hscaled (w : ℂ) : (x : ℂ) * RealPsiAlgebra.e x w =
      ((x : ℂ) ^ (w + 1) - 1) / (w * (w + 1)) := by
    rw [RealPsiAlgebra.e, Complex.cpow_add _ _ hx0, Complex.cpow_one, ← mul_div_assoc, mul_sub,
      mul_inv_cancel₀ hx0, mul_comm (x : ℂ) ((x : ℂ) ^ w)]
  have hA : (x : ℂ) * pairE x 1 1 = ((x ^ 2 / 2 : ℝ) : ℂ) - 1 / 2 := by
    rw [hpairE, hscaled, show (1 : ℂ) + 1 = 2 by norm_num, Complex.cpow_ofNat]
    have hcast : ((x ^ 2 / 2 : ℝ) : ℂ) = (x : ℂ) ^ 2 / 2 := by push_cast; ring
    rw [hcast]
    ring
  have hB : (x : ℂ) * ((Real.log (2 * Real.pi) : ℂ) * ((1 - x ^ (-(1 : ℝ)) : ℝ) : ℂ))
      = (Real.log (2 * Real.pi) : ℂ) * ((x - 1 : ℝ) : ℂ) := by
    rw [Real.rpow_neg_one, Complex.ofReal_sub, Complex.ofReal_inv, Complex.ofReal_one,
      mul_left_comm, mul_sub, mul_one, mul_inv_cancel₀ hx0]
    push_cast
    ring
  have hC : (x : ℂ) * (∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
        (analyticOrderNatAt riemannXi ρ : ℂ) * pairE x 1 ρ)
      = (∑' z : K, m z * (x : ℂ) ^ ((z : ℂ) + 1) / ((z : ℂ) * ((z : ℂ) + 1)))
        - (∑' z : K, m z / ((z : ℂ) * ((z : ℂ) + 1))) := by
    have hterm (ρ : {ρ : ℂ // riemannXi ρ = 0}) :
        (x : ℂ) * ((analyticOrderNatAt riemannXi ρ : ℂ) * pairE x 1 ρ)
          = m (aux_zeroEquiv ρ) * (x : ℂ) ^ ((ρ : ℂ) + 1) / ((ρ : ℂ) * ((ρ : ℂ) + 1))
            - m (aux_zeroEquiv ρ) / ((ρ : ℂ) * ((ρ : ℂ) + 1)) := by
      rw [hpairE, mul_left_comm, hscaled, aux_m_zeroEquiv]
      ring
    have hsum1 : Summable (fun ρ : {ρ : ℂ // riemannXi ρ = 0} =>
        m (aux_zeroEquiv ρ) * (x : ℂ) ^ ((ρ : ℂ) + 1) / ((ρ : ℂ) * ((ρ : ℂ) + 1))) :=
      (aux_zeroEquiv.summable_iff (f := fun z : K =>
        m z * (x : ℂ) ^ ((z : ℂ) + 1) / ((z : ℂ) * ((z : ℂ) + 1)))).mpr
        (summable_zero_term x hx)
    have hsum2 : Summable (fun ρ : {ρ : ℂ // riemannXi ρ = 0} =>
        m (aux_zeroEquiv ρ) / ((ρ : ℂ) * ((ρ : ℂ) + 1))) :=
      (aux_zeroEquiv.summable_iff (f := fun z : K => m z / ((z : ℂ) * ((z : ℂ) + 1)))).mpr
        summable_norm_C0.of_norm
    calc (x : ℂ) * (∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
          (analyticOrderNatAt riemannXi ρ : ℂ) * pairE x 1 ρ)
        = ∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
            (x : ℂ) * ((analyticOrderNatAt riemannXi ρ : ℂ) * pairE x 1 ρ) :=
          (tsum_mul_left).symm
      _ = ∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
            (m (aux_zeroEquiv ρ) * (x : ℂ) ^ ((ρ : ℂ) + 1) / ((ρ : ℂ) * ((ρ : ℂ) + 1))
              - m (aux_zeroEquiv ρ) / ((ρ : ℂ) * ((ρ : ℂ) + 1))) := tsum_congr hterm
      _ = (∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
            m (aux_zeroEquiv ρ) * (x : ℂ) ^ ((ρ : ℂ) + 1) / ((ρ : ℂ) * ((ρ : ℂ) + 1)))
          - (∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
            m (aux_zeroEquiv ρ) / ((ρ : ℂ) * ((ρ : ℂ) + 1))) := Summable.tsum_sub hsum1 hsum2
      _ = (∑' z : K, m z * (x : ℂ) ^ ((z : ℂ) + 1) / ((z : ℂ) * ((z : ℂ) + 1)))
          - (∑' z : K, m z / ((z : ℂ) * ((z : ℂ) + 1))) :=
          congrArg₂ (· - ·)
            (aux_zeroEquiv.tsum_eq (fun z : K =>
              m z * (x : ℂ) ^ ((z : ℂ) + 1) / ((z : ℂ) * ((z : ℂ) + 1))))
            (aux_zeroEquiv.tsum_eq (fun z : K => m z / ((z : ℂ) * ((z : ℂ) + 1))))
  have hD : (x : ℂ) * (∑' k : ℕ, pairE x 1 (trivZero k)) =
      ∑' k : ℕ, ZetaTrivialSeries.correction x k := by
    have hstep : (x : ℂ) * (∑' k : ℕ, pairE x 1 (trivZero k)) =
        ∑' k : ℕ, (x : ℂ) * pairE x 1 (trivZero k) := (tsum_mul_left).symm
    rw [hstep]
    exact tsum_congr fun k => by rw [hpairE, hscaled]; rfl
  have hmain := congrArg (fun z : ℂ => (x : ℂ) * z) hE
  rw [hL, mul_sub, mul_sub, mul_sub, hA, hB, hC, hD] at hmain
  rw [hmain]
  ring


noncomputable def x1 (X : ℝ) (ρ : ℂ) : ℂ :=
  ∫ t in Set.Ioi X, ((ker t : ℂ) * (t : ℂ) ^ ρ) / ρ

noncomputable def Zf (t : ℝ) : ℂ :=
  ∑' z : K, m z * (t : ℂ) ^ ((z : ℂ) + 1) / ((z : ℂ) * ((z : ℂ) + 1))

noncomputable def Tf (t : ℝ) : ℂ := ∑' k : ℕ, ZetaTrivialSeries.correction t k

noncomputable def C0 : ℂ := ∑' z : K, m z / ((z : ℂ) * ((z : ℂ) + 1))

lemma continuousOn_ker_Ioi : ContinuousOn ker (Set.Ioi (1 : ℝ)) := by
  intro t ht
  exact (contDiffAt_ker (Set.mem_Ioi.mp ht)).continuousAt.continuousWithinAt

lemma continuousOn_ker'_Ioi : ContinuousOn ker' (Set.Ioi (1 : ℝ)) := by
  intro t ht
  exact (continuousAt_ker' (Set.mem_Ioi.mp ht)).continuousWithinAt

lemma log_ge_one {t : ℝ} (ht : 3 ≤ t) : 1 ≤ Real.log t := by
  have h3 : 1 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  exact h3.trans (Real.log_le_log (by norm_num) ht)

lemma ker_pos {t : ℝ} (ht : 1 < t) : 0 < ker t := by
  unfold ker
  have h1 : 0 < Real.log t := Real.log_pos ht
  positivity

lemma ker_le_one {t : ℝ} (ht : 3 ≤ t) : ker t ≤ 1 := by
  unfold ker
  have ht1 : 1 < t := by linarith
  have hL1 : 1 ≤ Real.log t := log_ge_one ht
  rw [div_le_one (by positivity)]
  have h1 : Real.log t + 1 ≤ 2 * Real.log t := by linarith
  have h2 : 2 * Real.log t ≤ 2 * Real.log t ^ 2 := by nlinarith
  have h3 : (2 : ℝ) ≤ t ^ 2 := by nlinarith
  have h4 : 2 * Real.log t ^ 2 ≤ t ^ 2 * Real.log t ^ 2 :=
    mul_le_mul_of_nonneg_right h3 (by positivity)
  linarith

lemma abs_ker'_le_one {t : ℝ} (ht : 3 ≤ t) : |ker' t| ≤ 1 := by
  unfold ker'
  have ht1 : 1 < t := by linarith
  have hL : 0 < Real.log t := Real.log_pos ht1
  have hL1 : 1 ≤ Real.log t := log_ge_one ht
  rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.log t ^ (2 : ℕ) + 3 * Real.log t + 2),
    abs_of_pos (by positivity : (0 : ℝ) < t ^ (3 : ℕ) * Real.log t ^ (3 : ℕ)),
    div_le_one (by positivity)]
  have h1 : 2 * Real.log t ^ (2 : ℕ) + 3 * Real.log t + 2 ≤ 7 * Real.log t ^ (2 : ℕ) := by nlinarith
  have h2 : (7 : ℝ) ≤ t ^ (3 : ℕ) := by
    calc (7 : ℝ) ≤ 3 ^ (3 : ℕ) := by norm_num
      _ ≤ t ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) ht 3
  have h3 : 7 * Real.log t ^ (2 : ℕ) ≤ t ^ (3 : ℕ) * Real.log t ^ (2 : ℕ) :=
    mul_le_mul_of_nonneg_right h2 (by positivity)
  have h4 : Real.log t ^ (2 : ℕ) ≤ Real.log t ^ (3 : ℕ) := by nlinarith
  have h5 : t ^ (3 : ℕ) * Real.log t ^ (2 : ℕ) ≤ t ^ (3 : ℕ) * Real.log t ^ (3 : ℕ) :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  linarith

lemma continuousOn_cpow {X : ℝ} (hX : 0 < X) {w : ℂ} (hw : w ≠ 0) :
    ContinuousOn (fun t : ℝ => (t : ℂ) ^ w) (Set.Ioi X) := by
  intro t ht
  have hne : t ≠ 0 := by have := Set.mem_Ioi.mp ht; linarith
  exact (hasDerivAt_ofReal_cpow_const hne hw).continuousAt.continuousWithinAt


lemma integrableOn_ker_cpow {X : ℝ} (hX : 3 ≤ X) {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    IntegrableOn (fun t : ℝ => ((ker t : ℂ) * (t : ℂ) ^ ρ) / ρ) (Set.Ioi X) volume := by
  have hXpos : 0 < X := by linarith
  have hρne : ρ ≠ 0 := by
    intro h
    rw [h] at h0
    simp at h0
  have hdom : IntegrableOn (fun t : ℝ => (2 / ‖ρ‖) * t ^ (ρ.re - 2)) (Set.Ioi X) volume := by
    have h := integrableOn_Ioi_rpow_of_lt (a := ρ.re - 2) (c := X) (by linarith) hXpos
    exact h.const_mul (2 / ‖ρ‖)
  refine hdom.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    have hk : ContinuousOn ker (Set.Ioi X) :=
      continuousOn_ker_Ioi.mono (fun t ht => by
        simp only [Set.mem_Ioi]
        have := Set.mem_Ioi.mp ht
        linarith)
    have hc := continuousOn_cpow hXpos hρne
    exact ((Complex.continuous_ofReal.comp_continuousOn hk).mul hc).div_const ρ
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have htX : X < t := Set.mem_Ioi.mp ht
    have ht3 : 3 ≤ t := by linarith
    have htpos : 0 < t := by linarith
    have hlog1 : 1 ≤ Real.log t := log_ge_one ht3
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (ker_pos (by linarith)), norm_cpow_ofReal htpos ρ]
    have hrw : ker t * t ^ ρ.re = ((Real.log t + 1) / (Real.log t) ^ (2 : ℕ)) * t ^ (ρ.re - 2) := by
      unfold ker
      rw [Real.rpow_sub htpos, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp [htpos.ne', (Real.log_pos (by linarith : 1 < t)).ne']
    rw [hrw]
    have h2 : (Real.log t + 1) / (Real.log t) ^ (2 : ℕ) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    calc ((Real.log t + 1) / (Real.log t) ^ (2 : ℕ)) * t ^ (ρ.re - 2) / ‖ρ‖
        ≤ 2 * t ^ (ρ.re - 2) / ‖ρ‖ := by
          refine div_le_div_of_nonneg_right ?_ (norm_nonneg ρ)
          exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg htpos.le _)
      _ = 2 / ‖ρ‖ * t ^ (ρ.re - 2) := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring

lemma x1_diff {X Y : ℝ} (hX : 3 ≤ X) (hXY : X ≤ Y) {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    x1 X ρ - x1 Y ρ = ∫ t in X..Y, ((ker t : ℂ) * (t : ℂ) ^ ρ) / ρ := by
  have hIX : IntegrableOn (fun t : ℝ => ((ker t : ℂ) * (t : ℂ) ^ ρ) / ρ) (Set.Ioi X) volume :=
    integrableOn_ker_cpow hX h0 h1
  have hIY : IntegrableOn (fun t : ℝ => ((ker t : ℂ) * (t : ℂ) ^ ρ) / ρ) (Set.Ioi Y) volume :=
    integrableOn_ker_cpow (by linarith) h0 h1
  have hunion : Set.Ioi X = Set.Ioc X Y ∪ Set.Ioi Y := by
    ext t
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro ht
      by_cases h : t ≤ Y
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr (by linarith)
    · rintro (⟨h1, _⟩ | h)
      · exact h1
      · linarith
  have hdisj : Disjoint (Set.Ioc X Y) (Set.Ioi Y) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    have h1 := Set.mem_Ioc.mp ht1
    have h2 := Set.mem_Ioi.mp ht2
    linarith
  have hIoc : IntegrableOn (fun t : ℝ => ((ker t : ℂ) * (t : ℂ) ^ ρ) / ρ) (Set.Ioc X Y) volume :=
    hIX.mono_set (by rw [hunion]; exact Set.subset_union_left)
  have hU : x1 X ρ = (∫ t in Set.Ioc X Y, ((ker t : ℂ) * (t : ℂ) ^ ρ) / ρ) + x1 Y ρ := by
    unfold x1
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi hIoc hIY]
  rw [hU, intervalIntegral.integral_of_le hXY]
  ring


lemma continuousOn_Zf {X Y : ℝ} (hX : 2 ≤ X) : ContinuousOn Zf (Set.Icc X Y) := by
  have hcont : ∀ z : K, ContinuousOn
      (fun t : ℝ => m z * (t : ℂ) ^ ((z : ℂ) + 1) / ((z : ℂ) * ((z : ℂ) + 1)))
      (Set.Icc X Y) := by
    intro z
    have hz1 : (z : ℂ) + 1 ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
      linarith [z.property.1]
    have hcpow : ContinuousOn (fun t : ℝ => (t : ℂ) ^ ((z : ℂ) + 1)) (Set.Icc X Y) := by
      intro t ht
      have hne : t ≠ 0 := by linarith [ht.1]
      exact (hasDerivAt_ofReal_cpow_const hne hz1).continuousAt.continuousWithinAt
    exact (continuousOn_const.mul hcpow).div_const _
  unfold Zf
  refine continuousOn_tsum (f := fun z : K => fun t : ℝ =>
      m z * (t : ℂ) ^ ((z : ℂ) + 1) / ((z : ℂ) * ((z : ℂ) + 1)))
    hcont (summable_norm_C0.mul_right (Y ^ (2 : ℝ))) ?_
  intro z t ht
  have htpos : 0 < t := by linarith [ht.1]
  rw [show m z * (t : ℂ) ^ ((z : ℂ) + 1) / ((z : ℂ) * ((z : ℂ) + 1)) =
      (m z / ((z : ℂ) * ((z : ℂ) + 1))) * (t : ℂ) ^ ((z : ℂ) + 1) by ring,
    norm_mul, norm_cpow_ofReal htpos, Complex.add_re, Complex.one_re]
  have h1 : t ^ ((z : ℂ).re + 1) ≤ t ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [ht.1]) (by linarith [z.property.2.1])
  have h2 : t ^ (2 : ℝ) ≤ Y ^ (2 : ℝ) := Real.rpow_le_rpow htpos.le ht.2 (by norm_num)
  exact mul_le_mul_of_nonneg_left (h1.trans h2) (norm_nonneg _)

lemma integral_Zf_ker' {X Y : ℝ} (hX : 3 ≤ X) (hXY : X ≤ Y) :
    ∫ t in X..Y, Zf t * (ker' t : ℂ) =
      Zf Y * (ker Y : ℂ) - Zf X * (ker X : ℂ) - ∑' z : K, m z * (x1 X (z : ℂ) - x1 Y (z : ℂ)) := by
  have hX2 : 2 ≤ X := by linarith
  have hY2 : 2 ≤ Y := by linarith
  have : Countable {ρ : ℂ // riemannXi ρ = 0} := countable_riemannXi_zeros
  have : Countable K := aux_zeroEquiv.symm.injective.countable
  have hz0 : ∀ z : K, (z : ℂ) ≠ 0 := by
    intro z h
    have hre := congrArg Complex.re h
    simp only [Complex.zero_re] at hre
    linarith [z.property.1]
  have hz1 : ∀ z : K, (z : ℂ) + 1 ≠ 0 := by
    intro z h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
    linarith [z.property.1]
  have hcontI : ∀ z : K, ContinuousOn (fun t : ℝ => (t : ℂ) ^ ((z : ℂ) + 1)) (Set.Icc X Y) := by
    intro z t ht
    have hne : t ≠ 0 := by linarith [ht.1]
    exact (hasDerivAt_ofReal_cpow_const hne (hz1 z)).continuousAt.continuousWithinAt
  have hcontI' : ∀ z : K, ContinuousOn (fun t : ℝ => (t : ℂ) ^ (z : ℂ)) (Set.Icc X Y) := by
    intro z t ht
    have hne : t ≠ 0 := by linarith [ht.1]
    exact (hasDerivAt_ofReal_cpow_const hne (hz0 z)).continuousAt.continuousWithinAt
  have hkerI : ContinuousOn (fun t : ℝ => (ker t : ℂ)) (Set.Icc X Y) :=
    Complex.continuous_ofReal.comp_continuousOn
      (by rw [← Set.uIcc_of_le hXY]; exact continuousOn_ker hX2 hXY)
  have hker'I : ContinuousOn (fun t : ℝ => (ker' t : ℂ)) (Set.Icc X Y) :=
    Complex.continuous_ofReal.comp_continuousOn
      (by rw [← Set.uIcc_of_le hXY]; exact continuousOn_ker' hX2 hXY)
  have hnormbd : ∀ z : K, ∀ t ∈ Set.Icc X Y,
      ‖(t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ)‖ ≤ Y ^ (2 : ℝ) := by
    intro z t ht
    have htpos : 0 < t := by linarith [ht.1]
    rw [norm_mul, norm_cpow_ofReal htpos, Complex.add_re, Complex.one_re, Complex.norm_real,
      Real.norm_eq_abs]
    have h1 : t ^ ((z : ℂ).re + 1) ≤ t ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [ht.1]) (by linarith [z.property.2.1])
    have h2 : t ^ (2 : ℝ) ≤ Y ^ (2 : ℝ) := Real.rpow_le_rpow htpos.le ht.2 (by norm_num)
    have h3 : |ker' t| ≤ 1 := abs_ker'_le_one (by linarith [ht.1])
    calc t ^ ((z : ℂ).re + 1) * |ker' t|
        ≤ t ^ (2 : ℝ) * |ker' t| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ ≤ t ^ (2 : ℝ) * 1 := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg htpos.le _)
      _ = t ^ (2 : ℝ) := mul_one _
      _ ≤ Y ^ (2 : ℝ) := h2
  have hIbd : ∀ z : K,
      ‖∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ)‖ ≤ Y ^ (2 : ℝ) * (Y - X) := by
    intro z
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t : ℝ => (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ))
      (a := X) (b := Y) (C := Y ^ (2 : ℝ)) (fun t ht => by
        rw [Set.uIoc_of_le hXY] at ht
        exact hnormbd z t (Set.Ioc_subset_Icc_self ht))
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ Y - X)] at h
    exact h
  have hIBP : ∀ z : K,
      ((z : ℂ) + 1) * ((z : ℂ) * (x1 X (z : ℂ) - x1 Y (z : ℂ))) +
        (∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ)) =
      (Y : ℂ) ^ ((z : ℂ) + 1) * (ker Y : ℂ) - (X : ℂ) ^ ((z : ℂ) + 1) * (ker X : ℂ) := by
    intro z
    have hderiv : ∀ t ∈ Set.uIcc X Y,
        HasDerivAt (fun s : ℝ => (s : ℂ) ^ ((z : ℂ) + 1) * (ker s : ℂ))
          (((z : ℂ) + 1) * ((t : ℂ) ^ (z : ℂ) * (ker t : ℂ)) +
            (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ)) t := by
      intro t ht
      rw [Set.uIcc_of_le hXY] at ht
      have ht1 : 1 < t := by linarith [ht.1]
      have hc : HasDerivAt (fun s : ℝ => (s : ℂ) ^ ((z : ℂ) + 1))
          (((z : ℂ) + 1) * (t : ℂ) ^ (((z : ℂ) + 1) - 1)) t :=
        hasDerivAt_ofReal_cpow_const (by linarith) (hz1 z)
      have hk : HasDerivAt (fun s : ℝ => (ker s : ℂ)) ((ker' t : ℂ)) t :=
        (hasDerivAt_ker ht1).ofReal_comp
      refine (hc.mul hk).congr_deriv ?_
      rw [show ((z : ℂ) + 1) - 1 = (z : ℂ) by ring]
      ring
    have hint : IntervalIntegrable (fun t : ℝ => ((z : ℂ) + 1) * ((t : ℂ) ^ (z : ℂ) * (ker t : ℂ)) +
        (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ)) volume X Y := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hXY]
      exact (continuousOn_const.mul ((hcontI' z).mul hkerI)).add ((hcontI z).mul hker'I)
    have hftc : (∫ t in X..Y, (((z : ℂ) + 1) * ((t : ℂ) ^ (z : ℂ) * (ker t : ℂ)) +
        (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ))) =
        (Y : ℂ) ^ ((z : ℂ) + 1) * (ker Y : ℂ) - (X : ℂ) ^ ((z : ℂ) + 1) * (ker X : ℂ) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have hA : IntervalIntegrable (fun t : ℝ => ((z : ℂ) + 1) * ((t : ℂ) ^ (z : ℂ) * (ker t : ℂ)))
        volume X Y := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hXY]
      exact continuousOn_const.mul ((hcontI' z).mul hkerI)
    have hB : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ))
        volume X Y := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hXY]
      exact (hcontI z).mul hker'I
    have hsplit : (∫ t in X..Y, (((z : ℂ) + 1) * ((t : ℂ) ^ (z : ℂ) * (ker t : ℂ)) +
          (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ))) =
        ((z : ℂ) + 1) * (∫ t in X..Y, (t : ℂ) ^ (z : ℂ) * (ker t : ℂ)) +
          ∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ) :=
      (intervalIntegral.integral_add hA hB).trans
        (congrArg (fun w => w + ∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ))
          (intervalIntegral.integral_const_mul ((z : ℂ) + 1)
            (fun t : ℝ => (t : ℂ) ^ (z : ℂ) * (ker t : ℂ))))
    have hJ : (∫ t in X..Y, (t : ℂ) ^ (z : ℂ) * (ker t : ℂ)) =
        (z : ℂ) * (x1 X (z : ℂ) - x1 Y (z : ℂ)) := by
      have hxd := x1_diff hX hXY z.property.1 z.property.2.1 (ρ := (z : ℂ))
      have hrew : (fun t : ℝ => ((ker t : ℂ) * (t : ℂ) ^ (z : ℂ)) / (z : ℂ)) =
          (fun t : ℝ => (t : ℂ) ^ (z : ℂ) * (ker t : ℂ) / (z : ℂ)) := by
        funext t
        ring
      rw [hrew, intervalIntegral.integral_div (z : ℂ)
        (fun t : ℝ => (t : ℂ) ^ (z : ℂ) * (ker t : ℂ))] at hxd
      rw [hxd, mul_div_cancel₀ _ (hz0 z)]
    calc ((z : ℂ) + 1) * ((z : ℂ) * (x1 X (z : ℂ) - x1 Y (z : ℂ))) +
          (∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ))
        = ((z : ℂ) + 1) * (∫ t in X..Y, (t : ℂ) ^ (z : ℂ) * (ker t : ℂ)) +
            ∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ) := by rw [hJ]
      _ = (∫ t in X..Y, (((z : ℂ) + 1) * ((t : ℂ) ^ (z : ℂ) * (ker t : ℂ)) +
            (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ))) := hsplit.symm
      _ = (Y : ℂ) ^ ((z : ℂ) + 1) * (ker Y : ℂ) - (X : ℂ) ^ ((z : ℂ) + 1) * (ker X : ℂ) := hftc
  have hpt : ∀ z : K, m z * (x1 X (z : ℂ) - x1 Y (z : ℂ)) =
      m z * (Y : ℂ) ^ ((z : ℂ) + 1) * (ker Y : ℂ) / ((z : ℂ) * ((z : ℂ) + 1)) -
      m z * (X : ℂ) ^ ((z : ℂ) + 1) * (ker X : ℂ) / ((z : ℂ) * ((z : ℂ) + 1)) -
      (m z / ((z : ℂ) * ((z : ℂ) + 1))) * ∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ) := by
    intro z
    have hzD : (z : ℂ) * ((z : ℂ) + 1) ≠ 0 := mul_ne_zero (hz0 z) (hz1 z)
    have h1 : (z : ℂ) * ((z : ℂ) + 1) * (x1 X (z : ℂ) - x1 Y (z : ℂ)) +
        (∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ)) =
        (Y : ℂ) ^ ((z : ℂ) + 1) * (ker Y : ℂ) - (X : ℂ) ^ ((z : ℂ) + 1) * (ker X : ℂ) := by
      calc (z : ℂ) * ((z : ℂ) + 1) * (x1 X (z : ℂ) - x1 Y (z : ℂ)) +
            (∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ))
          = ((z : ℂ) + 1) * ((z : ℂ) * (x1 X (z : ℂ) - x1 Y (z : ℂ))) +
              (∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ)) := by ring
        _ = (Y : ℂ) ^ ((z : ℂ) + 1) * (ker Y : ℂ) - (X : ℂ) ^ ((z : ℂ) + 1) * (ker X : ℂ) := hIBP z
    have hA1 : (m z / ((z : ℂ) * ((z : ℂ) + 1))) * ((z : ℂ) * ((z : ℂ) + 1) *
        (x1 X (z : ℂ) - x1 Y (z : ℂ))) = m z * (x1 X (z : ℂ) - x1 Y (z : ℂ)) := by
      calc (m z / ((z : ℂ) * ((z : ℂ) + 1))) * ((z : ℂ) * ((z : ℂ) + 1) *
            (x1 X (z : ℂ) - x1 Y (z : ℂ)))
          = ((m z / ((z : ℂ) * ((z : ℂ) + 1))) * ((z : ℂ) * ((z : ℂ) + 1))) *
              (x1 X (z : ℂ) - x1 Y (z : ℂ)) := by ring
        _ = m z * (x1 X (z : ℂ) - x1 Y (z : ℂ)) := by rw [div_mul_cancel₀ _ hzD]
    calc m z * (x1 X (z : ℂ) - x1 Y (z : ℂ))
        = (m z / ((z : ℂ) * ((z : ℂ) + 1))) * ((z : ℂ) * ((z : ℂ) + 1) *
            (x1 X (z : ℂ) - x1 Y (z : ℂ))) := hA1.symm
      _ = (m z / ((z : ℂ) * ((z : ℂ) + 1))) * ((z : ℂ) * ((z : ℂ) + 1) *
            (x1 X (z : ℂ) - x1 Y (z : ℂ)) +
            (∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ))) -
          (m z / ((z : ℂ) * ((z : ℂ) + 1))) * ∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ) := by
            ring
      _ = (m z / ((z : ℂ) * ((z : ℂ) + 1))) * ((Y : ℂ) ^ ((z : ℂ) + 1) * (ker Y : ℂ) -
            (X : ℂ) ^ ((z : ℂ) + 1) * (ker X : ℂ)) -
          (m z / ((z : ℂ) * ((z : ℂ) + 1))) * ∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ) := by
            rw [h1]
      _ = m z * (Y : ℂ) ^ ((z : ℂ) + 1) * (ker Y : ℂ) / ((z : ℂ) * ((z : ℂ) + 1)) -
          m z * (X : ℂ) ^ ((z : ℂ) + 1) * (ker X : ℂ) / ((z : ℂ) * ((z : ℂ) + 1)) -
          (m z / ((z : ℂ) * ((z : ℂ) + 1))) * ∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ) := by
            ring
  have hS1 : Summable (fun z : K => m z * (Y : ℂ) ^ ((z : ℂ) + 1) * (ker Y : ℂ) /
      ((z : ℂ) * ((z : ℂ) + 1))) := by
    refine ((summable_zero_term Y hY2).mul_right (ker Y : ℂ)).congr (fun z => ?_)
    ring
  have hS2 : Summable (fun z : K => m z * (X : ℂ) ^ ((z : ℂ) + 1) * (ker X : ℂ) /
      ((z : ℂ) * ((z : ℂ) + 1))) := by
    refine ((summable_zero_term X hX2).mul_right (ker X : ℂ)).congr (fun z => ?_)
    ring
  have hS3 : Summable (fun z : K => (m z / ((z : ℂ) * ((z : ℂ) + 1))) *
      ∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ)) :=
    Summable.of_norm_bounded (summable_norm_C0.mul_right (Y ^ (2 : ℝ) * (Y - X))) (fun z => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hIbd z) (norm_nonneg _))
  have hF_int : ∀ z : K, Integrable (fun t : ℝ => (m z / ((z : ℂ) * ((z : ℂ) + 1))) *
      ((t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ))) (volume.restrict (Set.Ioc X Y)) := by
    intro z
    have hc : IntegrableOn (fun t : ℝ => (m z / ((z : ℂ) * ((z : ℂ) + 1))) *
        ((t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ))) (Set.Icc X Y) volume :=
      (continuousOn_const.mul ((hcontI z).mul hker'I)).integrableOn_Icc
    exact hc.mono_set Set.Ioc_subset_Icc_self
  have hF_sum : Summable (fun z : K => ∫ t in Set.Ioc X Y,
      ‖(m z / ((z : ℂ) * ((z : ℂ) + 1))) * ((t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ))‖) := by
    refine Summable.of_nonneg_of_le (fun z => integral_nonneg (fun t => norm_nonneg _)) (fun z => ?_)
      (summable_norm_C0.mul_right (Y ^ (2 : ℝ) * (Y - X)))
    have hpt' : ∀ t ∈ Set.uIoc X Y,
        ‖‖(m z / ((z : ℂ) * ((z : ℂ) + 1))) * ((t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ))‖‖ ≤
          ‖m z / ((z : ℂ) * ((z : ℂ) + 1))‖ * Y ^ (2 : ℝ) := by
      intro t ht
      rw [Set.uIoc_of_le hXY] at ht
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]
      exact mul_le_mul_of_nonneg_left (hnormbd z t (Set.Ioc_subset_Icc_self ht)) (norm_nonneg _)
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun t : ℝ =>
        ‖(m z / ((z : ℂ) * ((z : ℂ) + 1))) * ((t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ))‖)
      (a := X) (b := Y) (C := ‖m z / ((z : ℂ) * ((z : ℂ) + 1))‖ * Y ^ (2 : ℝ)) hpt'
    rw [Real.norm_eq_abs, abs_of_nonneg (intervalIntegral.integral_nonneg hXY
        (fun t _ => norm_nonneg _)), abs_of_nonneg (by linarith : (0 : ℝ) ≤ Y - X),
      mul_assoc] at hb
    rwa [← intervalIntegral.integral_of_le hXY]
  have hfun : ∀ t ∈ Set.Ioc X Y, Zf t * (ker' t : ℂ) =
      ∑' z : K, (m z / ((z : ℂ) * ((z : ℂ) + 1))) * ((t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ)) := by
    intro t ht
    have ht2 : 2 ≤ t := by linarith [ht.1]
    have h1 : Zf t * (ker' t : ℂ) =
        ∑' z : K, (m z * (t : ℂ) ^ ((z : ℂ) + 1) / ((z : ℂ) * ((z : ℂ) + 1))) * (ker' t : ℂ) := by
      unfold Zf
      exact (tsum_mul_right (f := fun z : K => m z * (t : ℂ) ^ ((z : ℂ) + 1) /
        ((z : ℂ) * ((z : ℂ) + 1)))).symm
    rw [h1]
    exact tsum_congr (fun z => by ring)
  have hint : (∫ t in X..Y, Zf t * (ker' t : ℂ)) =
      ∑' z : K, (m z / ((z : ℂ) * ((z : ℂ) + 1))) *
        ∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ) := by
    rw [intervalIntegral.integral_of_le hXY]
    calc (∫ t in Set.Ioc X Y, Zf t * (ker' t : ℂ))
        = ∫ t in Set.Ioc X Y, ∑' z : K, (m z / ((z : ℂ) * ((z : ℂ) + 1))) *
            ((t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ)) :=
          setIntegral_congr_fun measurableSet_Ioc (fun t ht => hfun t ht)
      _ = ∑' z : K, ∫ t in Set.Ioc X Y, (m z / ((z : ℂ) * ((z : ℂ) + 1))) *
            ((t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ)) :=
          (integral_tsum_of_summable_integral_norm hF_int hF_sum).symm
      _ = ∑' z : K, (m z / ((z : ℂ) * ((z : ℂ) + 1))) *
            ∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ) := by
          refine tsum_congr (fun z => ?_)
          rw [← intervalIntegral.integral_of_le hXY,
            intervalIntegral.integral_const_mul (m z / ((z : ℂ) * ((z : ℂ) + 1)))
              (fun t : ℝ => (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ))]
  have htsum : (∑' z : K, m z * (x1 X (z : ℂ) - x1 Y (z : ℂ))) =
      (∑' z : K, m z * (Y : ℂ) ^ ((z : ℂ) + 1) * (ker Y : ℂ) / ((z : ℂ) * ((z : ℂ) + 1))) -
      (∑' z : K, m z * (X : ℂ) ^ ((z : ℂ) + 1) * (ker X : ℂ) / ((z : ℂ) * ((z : ℂ) + 1))) -
      (∑' z : K, (m z / ((z : ℂ) * ((z : ℂ) + 1))) *
        ∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ)) := by
    calc (∑' z : K, m z * (x1 X (z : ℂ) - x1 Y (z : ℂ)))
        = ∑' z : K, ((m z * (Y : ℂ) ^ ((z : ℂ) + 1) * (ker Y : ℂ) / ((z : ℂ) * ((z : ℂ) + 1))) -
            (m z * (X : ℂ) ^ ((z : ℂ) + 1) * (ker X : ℂ) / ((z : ℂ) * ((z : ℂ) + 1))) -
            ((m z / ((z : ℂ) * ((z : ℂ) + 1))) *
              ∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ))) := tsum_congr hpt
      _ = _ := by
          rw [Summable.tsum_sub (hS1.sub hS2) hS3, Summable.tsum_sub hS1 hS2]
  have hS1t : Zf Y * (ker Y : ℂ) =
      ∑' z : K, m z * (Y : ℂ) ^ ((z : ℂ) + 1) * (ker Y : ℂ) / ((z : ℂ) * ((z : ℂ) + 1)) := by
    calc Zf Y * (ker Y : ℂ)
        = (∑' z : K, m z * (Y : ℂ) ^ ((z : ℂ) + 1) / ((z : ℂ) * ((z : ℂ) + 1))) * (ker Y : ℂ) := rfl
      _ = ∑' z : K, (m z * (Y : ℂ) ^ ((z : ℂ) + 1) / ((z : ℂ) * ((z : ℂ) + 1))) * (ker Y : ℂ) :=
          (tsum_mul_right (f := fun z : K => m z * (Y : ℂ) ^ ((z : ℂ) + 1) /
            ((z : ℂ) * ((z : ℂ) + 1)))).symm
      _ = ∑' z : K, m z * (Y : ℂ) ^ ((z : ℂ) + 1) * (ker Y : ℂ) / ((z : ℂ) * ((z : ℂ) + 1)) :=
          tsum_congr (fun z => by ring)
  have hS2t : Zf X * (ker X : ℂ) =
      ∑' z : K, m z * (X : ℂ) ^ ((z : ℂ) + 1) * (ker X : ℂ) / ((z : ℂ) * ((z : ℂ) + 1)) := by
    calc Zf X * (ker X : ℂ)
        = (∑' z : K, m z * (X : ℂ) ^ ((z : ℂ) + 1) / ((z : ℂ) * ((z : ℂ) + 1))) * (ker X : ℂ) := rfl
      _ = ∑' z : K, (m z * (X : ℂ) ^ ((z : ℂ) + 1) / ((z : ℂ) * ((z : ℂ) + 1))) * (ker X : ℂ) :=
          (tsum_mul_right (f := fun z : K => m z * (X : ℂ) ^ ((z : ℂ) + 1) /
            ((z : ℂ) * ((z : ℂ) + 1)))).symm
      _ = ∑' z : K, m z * (X : ℂ) ^ ((z : ℂ) + 1) * (ker X : ℂ) / ((z : ℂ) * ((z : ℂ) + 1)) :=
          tsum_congr (fun z => by ring)
  rw [hint, htsum, hS1t, hS2t]
  ring

lemma summable_x1 {X Y : ℝ} (hX : 3 ≤ X) (hXY : X ≤ Y) :
    Summable (fun z : K => m z * (x1 X (z : ℂ) - x1 Y (z : ℂ))) := by
  have hX2 : 2 ≤ X := by linarith
  have hY2 : 2 ≤ Y := by linarith
  have hz0 : ∀ z : K, (z : ℂ) ≠ 0 := by
    intro z h
    have hre := congrArg Complex.re h
    simp only [Complex.zero_re] at hre
    linarith [z.property.1]
  have hz1 : ∀ z : K, (z : ℂ) + 1 ≠ 0 := by
    intro z h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
    linarith [z.property.1]
  have hcontI : ∀ z : K, ContinuousOn (fun t : ℝ => (t : ℂ) ^ ((z : ℂ) + 1)) (Set.Icc X Y) := by
    intro z t ht
    have hne : t ≠ 0 := by linarith [ht.1]
    exact (hasDerivAt_ofReal_cpow_const hne (hz1 z)).continuousAt.continuousWithinAt
  have hcontI' : ∀ z : K, ContinuousOn (fun t : ℝ => (t : ℂ) ^ (z : ℂ)) (Set.Icc X Y) := by
    intro z t ht
    have hne : t ≠ 0 := by linarith [ht.1]
    exact (hasDerivAt_ofReal_cpow_const hne (hz0 z)).continuousAt.continuousWithinAt
  have hkerI : ContinuousOn (fun t : ℝ => (ker t : ℂ)) (Set.Icc X Y) :=
    Complex.continuous_ofReal.comp_continuousOn
      (by rw [← Set.uIcc_of_le hXY]; exact continuousOn_ker hX2 hXY)
  have hker'I : ContinuousOn (fun t : ℝ => (ker' t : ℂ)) (Set.Icc X Y) :=
    Complex.continuous_ofReal.comp_continuousOn
      (by rw [← Set.uIcc_of_le hXY]; exact continuousOn_ker' hX2 hXY)
  have hnormbd : ∀ z : K, ∀ t ∈ Set.Icc X Y,
      ‖(t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ)‖ ≤ Y ^ (2 : ℝ) := by
    intro z t ht
    have htpos : 0 < t := by linarith [ht.1]
    rw [norm_mul, norm_cpow_ofReal htpos, Complex.add_re, Complex.one_re, Complex.norm_real,
      Real.norm_eq_abs]
    have h1 : t ^ ((z : ℂ).re + 1) ≤ t ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [ht.1]) (by linarith [z.property.2.1])
    have h2 : t ^ (2 : ℝ) ≤ Y ^ (2 : ℝ) := Real.rpow_le_rpow htpos.le ht.2 (by norm_num)
    have h3 : |ker' t| ≤ 1 := abs_ker'_le_one (by linarith [ht.1])
    calc t ^ ((z : ℂ).re + 1) * |ker' t|
        ≤ t ^ (2 : ℝ) * |ker' t| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ ≤ t ^ (2 : ℝ) * 1 := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg htpos.le _)
      _ = t ^ (2 : ℝ) := mul_one _
      _ ≤ Y ^ (2 : ℝ) := h2
  have hIbd : ∀ z : K,
      ‖∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ)‖ ≤ Y ^ (2 : ℝ) * (Y - X) := by
    intro z
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t : ℝ => (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ))
      (a := X) (b := Y) (C := Y ^ (2 : ℝ)) (fun t ht => by
        rw [Set.uIoc_of_le hXY] at ht
        exact hnormbd z t (Set.Ioc_subset_Icc_self ht))
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ Y - X)] at h
    exact h
  have hIBP : ∀ z : K,
      ((z : ℂ) + 1) * ((z : ℂ) * (x1 X (z : ℂ) - x1 Y (z : ℂ))) +
        (∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ)) =
      (Y : ℂ) ^ ((z : ℂ) + 1) * (ker Y : ℂ) - (X : ℂ) ^ ((z : ℂ) + 1) * (ker X : ℂ) := by
    intro z
    have hderiv : ∀ t ∈ Set.uIcc X Y,
        HasDerivAt (fun s : ℝ => (s : ℂ) ^ ((z : ℂ) + 1) * (ker s : ℂ))
          (((z : ℂ) + 1) * ((t : ℂ) ^ (z : ℂ) * (ker t : ℂ)) +
            (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ)) t := by
      intro t ht
      rw [Set.uIcc_of_le hXY] at ht
      have ht1 : 1 < t := by linarith [ht.1]
      have hc : HasDerivAt (fun s : ℝ => (s : ℂ) ^ ((z : ℂ) + 1))
          (((z : ℂ) + 1) * (t : ℂ) ^ (((z : ℂ) + 1) - 1)) t :=
        hasDerivAt_ofReal_cpow_const (by linarith) (hz1 z)
      have hk : HasDerivAt (fun s : ℝ => (ker s : ℂ)) ((ker' t : ℂ)) t :=
        (hasDerivAt_ker ht1).ofReal_comp
      refine (hc.mul hk).congr_deriv ?_
      rw [show ((z : ℂ) + 1) - 1 = (z : ℂ) by ring]
      ring
    have hint : IntervalIntegrable (fun t : ℝ => ((z : ℂ) + 1) * ((t : ℂ) ^ (z : ℂ) * (ker t : ℂ)) +
        (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ)) volume X Y := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hXY]
      exact (continuousOn_const.mul ((hcontI' z).mul hkerI)).add ((hcontI z).mul hker'I)
    have hftc : (∫ t in X..Y, (((z : ℂ) + 1) * ((t : ℂ) ^ (z : ℂ) * (ker t : ℂ)) +
        (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ))) =
        (Y : ℂ) ^ ((z : ℂ) + 1) * (ker Y : ℂ) - (X : ℂ) ^ ((z : ℂ) + 1) * (ker X : ℂ) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have hA : IntervalIntegrable (fun t : ℝ => ((z : ℂ) + 1) * ((t : ℂ) ^ (z : ℂ) * (ker t : ℂ)))
        volume X Y := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hXY]
      exact continuousOn_const.mul ((hcontI' z).mul hkerI)
    have hB : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ))
        volume X Y := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hXY]
      exact (hcontI z).mul hker'I
    have hsplit : (∫ t in X..Y, (((z : ℂ) + 1) * ((t : ℂ) ^ (z : ℂ) * (ker t : ℂ)) +
          (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ))) =
        ((z : ℂ) + 1) * (∫ t in X..Y, (t : ℂ) ^ (z : ℂ) * (ker t : ℂ)) +
          ∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ) :=
      (intervalIntegral.integral_add hA hB).trans
        (congrArg (fun w => w + ∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ))
          (intervalIntegral.integral_const_mul ((z : ℂ) + 1)
            (fun t : ℝ => (t : ℂ) ^ (z : ℂ) * (ker t : ℂ))))
    have hJ : (∫ t in X..Y, (t : ℂ) ^ (z : ℂ) * (ker t : ℂ)) =
        (z : ℂ) * (x1 X (z : ℂ) - x1 Y (z : ℂ)) := by
      have hxd := x1_diff hX hXY z.property.1 z.property.2.1 (ρ := (z : ℂ))
      have hrew : (fun t : ℝ => ((ker t : ℂ) * (t : ℂ) ^ (z : ℂ)) / (z : ℂ)) =
          (fun t : ℝ => (t : ℂ) ^ (z : ℂ) * (ker t : ℂ) / (z : ℂ)) := by
        funext t
        ring
      rw [hrew, intervalIntegral.integral_div (z : ℂ)
        (fun t : ℝ => (t : ℂ) ^ (z : ℂ) * (ker t : ℂ))] at hxd
      rw [hxd, mul_div_cancel₀ _ (hz0 z)]
    calc ((z : ℂ) + 1) * ((z : ℂ) * (x1 X (z : ℂ) - x1 Y (z : ℂ))) +
          (∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ))
        = ((z : ℂ) + 1) * (∫ t in X..Y, (t : ℂ) ^ (z : ℂ) * (ker t : ℂ)) +
            ∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ) := by rw [hJ]
      _ = (∫ t in X..Y, (((z : ℂ) + 1) * ((t : ℂ) ^ (z : ℂ) * (ker t : ℂ)) +
            (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ))) := hsplit.symm
      _ = (Y : ℂ) ^ ((z : ℂ) + 1) * (ker Y : ℂ) - (X : ℂ) ^ ((z : ℂ) + 1) * (ker X : ℂ) := hftc
  have hpt : ∀ z : K, m z * (x1 X (z : ℂ) - x1 Y (z : ℂ)) =
      m z * (Y : ℂ) ^ ((z : ℂ) + 1) * (ker Y : ℂ) / ((z : ℂ) * ((z : ℂ) + 1)) -
      m z * (X : ℂ) ^ ((z : ℂ) + 1) * (ker X : ℂ) / ((z : ℂ) * ((z : ℂ) + 1)) -
      (m z / ((z : ℂ) * ((z : ℂ) + 1))) * ∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ) := by
    intro z
    have hzD : (z : ℂ) * ((z : ℂ) + 1) ≠ 0 := mul_ne_zero (hz0 z) (hz1 z)
    have h1 : (z : ℂ) * ((z : ℂ) + 1) * (x1 X (z : ℂ) - x1 Y (z : ℂ)) +
        (∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ)) =
        (Y : ℂ) ^ ((z : ℂ) + 1) * (ker Y : ℂ) - (X : ℂ) ^ ((z : ℂ) + 1) * (ker X : ℂ) := by
      calc (z : ℂ) * ((z : ℂ) + 1) * (x1 X (z : ℂ) - x1 Y (z : ℂ)) +
            (∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ))
          = ((z : ℂ) + 1) * ((z : ℂ) * (x1 X (z : ℂ) - x1 Y (z : ℂ))) +
              (∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ)) := by ring
        _ = (Y : ℂ) ^ ((z : ℂ) + 1) * (ker Y : ℂ) - (X : ℂ) ^ ((z : ℂ) + 1) * (ker X : ℂ) := hIBP z
    have hA1 : (m z / ((z : ℂ) * ((z : ℂ) + 1))) * ((z : ℂ) * ((z : ℂ) + 1) *
        (x1 X (z : ℂ) - x1 Y (z : ℂ))) = m z * (x1 X (z : ℂ) - x1 Y (z : ℂ)) := by
      calc (m z / ((z : ℂ) * ((z : ℂ) + 1))) * ((z : ℂ) * ((z : ℂ) + 1) *
            (x1 X (z : ℂ) - x1 Y (z : ℂ)))
          = ((m z / ((z : ℂ) * ((z : ℂ) + 1))) * ((z : ℂ) * ((z : ℂ) + 1))) *
              (x1 X (z : ℂ) - x1 Y (z : ℂ)) := by ring
        _ = m z * (x1 X (z : ℂ) - x1 Y (z : ℂ)) := by rw [div_mul_cancel₀ _ hzD]
    calc m z * (x1 X (z : ℂ) - x1 Y (z : ℂ))
        = (m z / ((z : ℂ) * ((z : ℂ) + 1))) * ((z : ℂ) * ((z : ℂ) + 1) *
            (x1 X (z : ℂ) - x1 Y (z : ℂ))) := hA1.symm
      _ = (m z / ((z : ℂ) * ((z : ℂ) + 1))) * ((z : ℂ) * ((z : ℂ) + 1) *
            (x1 X (z : ℂ) - x1 Y (z : ℂ)) +
            (∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ))) -
          (m z / ((z : ℂ) * ((z : ℂ) + 1))) * ∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ) := by
            ring
      _ = (m z / ((z : ℂ) * ((z : ℂ) + 1))) * ((Y : ℂ) ^ ((z : ℂ) + 1) * (ker Y : ℂ) -
            (X : ℂ) ^ ((z : ℂ) + 1) * (ker X : ℂ)) -
          (m z / ((z : ℂ) * ((z : ℂ) + 1))) * ∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ) := by
            rw [h1]
      _ = m z * (Y : ℂ) ^ ((z : ℂ) + 1) * (ker Y : ℂ) / ((z : ℂ) * ((z : ℂ) + 1)) -
          m z * (X : ℂ) ^ ((z : ℂ) + 1) * (ker X : ℂ) / ((z : ℂ) * ((z : ℂ) + 1)) -
          (m z / ((z : ℂ) * ((z : ℂ) + 1))) * ∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ) := by
            ring
  have hS1 : Summable (fun z : K => m z * (Y : ℂ) ^ ((z : ℂ) + 1) * (ker Y : ℂ) /
      ((z : ℂ) * ((z : ℂ) + 1))) := by
    refine ((summable_zero_term Y hY2).mul_right (ker Y : ℂ)).congr (fun z => ?_)
    ring
  have hS2 : Summable (fun z : K => m z * (X : ℂ) ^ ((z : ℂ) + 1) * (ker X : ℂ) /
      ((z : ℂ) * ((z : ℂ) + 1))) := by
    refine ((summable_zero_term X hX2).mul_right (ker X : ℂ)).congr (fun z => ?_)
    ring
  have hS3 : Summable (fun z : K => (m z / ((z : ℂ) * ((z : ℂ) + 1))) *
      ∫ t in X..Y, (t : ℂ) ^ ((z : ℂ) + 1) * (ker' t : ℂ)) :=
    Summable.of_norm_bounded (summable_norm_C0.mul_right (Y ^ (2 : ℝ) * (Y - X))) (fun z => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hIbd z) (norm_nonneg _))
  refine ((hS1.sub hS2).sub hS3).congr (fun z => (hpt z).symm)

lemma correction_norm_le (x : ℝ) (hx : 1 ≤ x) (k : ℕ) :
    ‖ZetaTrivialSeries.correction x k‖ ≤ 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by
  let t : ℝ := 2*((k:ℝ)+1)
  have h : 2 ≤ t := by dsimp [t]; linarith [k.cast_nonneg (α:=ℝ)]
  have hpt : ZetaTrivialSeries.point k = ((-t:ℝ):ℂ) := by simp [ZetaTrivialSeries.point,t]
  have hpt' : ZetaTrivialSeries.point k + 1 = ((1-t:ℝ):ℂ) := by rw [hpt]; push_cast; ring
  have hu := Real.rpow_nonneg (show 0 ≤ x by linarith) (1-t)
  have hle : x^(1-t) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)
  have hd : 0 < t*(t-1) := mul_pos (by linarith) (by linarith)
  have hrepr : ZetaTrivialSeries.correction x k =
      (((x^(1-t) - 1)/(t*(t-1)):ℝ):ℂ) := by
    unfold ZetaTrivialSeries.correction
    rw [hpt',hpt,← Complex.ofReal_cpow (by linarith : 0 ≤ x)]
    push_cast; ring
  rw [hrepr, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hd, abs_of_nonpos (by linarith : x^(1-t)-1 ≤ 0)]
  apply le_trans (b:=1/(t*(t-1)))
  · apply div_le_div_of_nonneg_right _ hd.le
    linarith
  · dsimp [t]
    have hk : 0 ≤ (k:ℝ) := k.cast_nonneg
    have hfac : 0 < 2*((k:ℝ)+1)-1 := by linarith
    field_simp [hfac]
    nlinarith

lemma continuousOn_Tf {X Y : ℝ} (hX : 1 ≤ X) : ContinuousOn Tf (Set.Icc X Y) := by
  have hcont : ∀ k : ℕ, ContinuousOn (fun t : ℝ => ZetaTrivialSeries.correction t k)
      (Set.Icc X Y) := by
    intro k
    have hw : ZetaTrivialSeries.point k + 1 ≠ 0 := by
      have hpt : ZetaTrivialSeries.point k + 1 = (((-(2 * ((k : ℝ) + 1)) + 1) : ℝ) : ℂ) := by
        unfold ZetaTrivialSeries.point
        push_cast
        ring
      rw [hpt]
      exact Complex.ofReal_ne_zero.mpr (by linarith [k.cast_nonneg (α := ℝ)])
    have hcpow : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (ZetaTrivialSeries.point k + 1))
        (Set.Icc X Y) := by
      intro t ht
      have hne : t ≠ 0 := by linarith [ht.1, hX]
      exact (hasDerivAt_ofReal_cpow_const hne hw).continuousAt.continuousWithinAt
    unfold ZetaTrivialSeries.correction
    exact (hcpow.sub continuousOn_const).div_const _
  have hsum : ∀ N : ℕ, ∑ k ∈ Finset.range N,
      (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) = 1 - 1 / ((N : ℝ) + 1) := by
    intro N
    induction N with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  have hu : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := by
    refine summable_of_sum_range_le (c := 1) (fun k => ?_) (fun N => ?_)
    · exact sub_nonneg.mpr
        (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith [k.cast_nonneg (α := ℝ)]))
    · rw [hsum N]
      have : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
      linarith
  unfold Tf
  refine continuousOn_tsum (f := fun k : ℕ => fun t : ℝ => ZetaTrivialSeries.correction t k)
    (u := fun k : ℕ => 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) hcont hu ?_
  intro n x hx
  exact correction_norm_le x (by linarith [hx.1]) n

lemma Tf_norm_le (x : ℝ) (hx : 1 ≤ x) : ‖Tf x‖ ≤ 1 := (ZetaTrivialSeries.bound x hx).2

lemma norm_E_le {X Y : ℝ} (hX : 3 ≤ X) (hXY : X ≤ Y) :
    ‖Tf Y * (ker Y : ℂ) - Tf X * (ker X : ℂ) - ∫ t in X..Y, Tf t * (ker' t : ℂ)‖ ≤ 2 * ker X := by
  have hX1 : 1 ≤ X := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hkY : ContinuousOn ker' (Set.Icc X Y) :=
    continuousOn_ker'_Ioi.mono (fun t ht => by
      have hXt : X ≤ t := ht.1
      show 1 < t
      linarith)
  have hcont : ContinuousOn (fun t : ℝ => Tf t * (ker' t : ℂ)) (Set.Icc X Y) :=
    (continuousOn_Tf hX1).mul (Complex.continuous_ofReal.comp_continuousOn hkY)
  have hint1 : IntervalIntegrable (fun t : ℝ => Tf t * (ker' t : ℂ)) volume X Y := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hXY]
    exact hcont
  have hint2 : IntervalIntegrable (fun t : ℝ => ‖Tf t * (ker' t : ℂ)‖) volume X Y := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hXY]
    exact continuous_norm.comp_continuousOn hcont
  have hint3 : IntervalIntegrable (fun t : ℝ => |ker' t|) volume X Y := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hXY]
    exact continuous_abs.comp_continuousOn hkY
  have hnorm : ‖∫ t in X..Y, Tf t * (ker' t : ℂ)‖ ≤ ∫ t in X..Y, |ker' t| := by
    calc ‖∫ t in X..Y, Tf t * (ker' t : ℂ)‖
        ≤ ∫ t in X..Y, ‖Tf t * (ker' t : ℂ)‖ := intervalIntegral.norm_integral_le_integral_norm hXY
      _ ≤ ∫ t in X..Y, |ker' t| := by
          refine intervalIntegral.integral_mono_on (hab := hXY) (hf := hint2) (hg := hint3) ?_
          intro t ht
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hT : ‖Tf t‖ ≤ 1 := Tf_norm_le t (by linarith [ht.1])
          calc ‖Tf t‖ * |ker' t| ≤ 1 * |ker' t| := mul_le_mul_of_nonneg_right hT (abs_nonneg _)
            _ = |ker' t| := one_mul _
  have h1 : ‖Tf Y * (ker Y : ℂ)‖ ≤ ker Y := by
    have hkYpos : 0 < ker Y := ker_pos (by linarith)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hkYpos]
    calc ‖Tf Y‖ * ker Y ≤ 1 * ker Y := mul_le_mul_of_nonneg_right (Tf_norm_le Y hY1) hkYpos.le
      _ = ker Y := one_mul _
  have h2 : ‖Tf X * (ker X : ℂ)‖ ≤ ker X := by
    have hkXpos : 0 < ker X := ker_pos (by linarith)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hkXpos]
    calc ‖Tf X‖ * ker X ≤ 1 * ker X := mul_le_mul_of_nonneg_right (Tf_norm_le X hX1) hkXpos.le
      _ = ker X := one_mul _
  have h3 : ∫ t in X..Y, |ker' t| = ker X - ker Y := integral_abs_ker' (by linarith) hXY
  calc ‖Tf Y * (ker Y : ℂ) - Tf X * (ker X : ℂ) - ∫ t in X..Y, Tf t * (ker' t : ℂ)‖
      ≤ ‖Tf Y * (ker Y : ℂ) - Tf X * (ker X : ℂ)‖ + ‖∫ t in X..Y, Tf t * (ker' t : ℂ)‖ :=
        norm_sub_le _ _
    _ ≤ ‖Tf Y * (ker Y : ℂ)‖ + ‖Tf X * (ker X : ℂ)‖ + ‖∫ t in X..Y, Tf t * (ker' t : ℂ)‖ := by
        have hsub := norm_sub_le (Tf Y * (ker Y : ℂ)) (Tf X * (ker X : ℂ))
        linarith
    _ ≤ ker Y + ker X + ∫ t in X..Y, |ker' t| := by linarith
    _ = ker Y + ker X + (ker X - ker Y) := by rw [h3]
    _ = 2 * ker X := by ring

lemma endpoint_bound {X Y : ℝ} (hX : (90000000000 : ℝ) ≤ X) (hXY : X ≤ Y) :
    Real.log (2 * Real.pi) * (gker X - gker Y) + 2 * ker X ≤ 2 * gker X := by
  have hlog19 : Real.log (2 * Real.pi) ≤ 1.9 := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    have h1 := Real.sum_le_exp_of_nonneg (x := (1.9 : ℝ)) (by norm_num) 6
    have h2 : (6.3 : ℝ) ≤ ∑ i ∈ Finset.range 6, (1.9 : ℝ) ^ i / ((Nat.factorial i : ℕ) : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith [Real.pi_lt_d2]
  have hlog0 : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hX1 : 1 < X := by linarith
  have hY1 : 1 < Y := by linarith
  have hgX : 0 ≤ gker X := by
    unfold gker
    exact div_nonneg zero_le_one (mul_pos (by linarith) (Real.log_pos hX1)).le
  have hgY : 0 ≤ gker Y := by
    unfold gker
    exact div_nonneg zero_le_one (mul_pos (by linarith) (Real.log_pos hY1)).le
  have hker : 2 * ker X ≤ (1 / 20) * gker X := by
    have hL1 : 1 ≤ Real.log X := log_ge_one (by linarith)
    have hLpos : 0 < Real.log X := by linarith
    have hXpos : 0 < X := by linarith
    have hkey : 40 * (Real.log X + 1) ≤ X * Real.log X := by
      have hA : 40 * (Real.log X + 1) ≤ 80 * Real.log X := by linarith
      have hB : 80 * Real.log X ≤ X * Real.log X :=
        mul_le_mul_of_nonneg_right (by linarith : (80 : ℝ) ≤ X) (by linarith)
      linarith
    have h1 : 0 < X ^ (2 : ℕ) * Real.log X ^ (2 : ℕ) :=
      mul_pos (pow_pos hXpos 2) (pow_pos hLpos 2)
    have h2 : 0 < 20 * (X * Real.log X) := by positivity
    have hXL : 0 ≤ X * Real.log X := (mul_pos hXpos hLpos).le
    have hrw1 : 2 * ker X = (2 * (Real.log X + 1)) / (X ^ (2 : ℕ) * Real.log X ^ (2 : ℕ)) := by
      unfold ker; ring
    have hrw2 : (1 / 20 : ℝ) * gker X = 1 / (20 * (X * Real.log X)) := by
      unfold gker; ring
    rw [hrw1, hrw2, div_le_div_iff₀ h1 h2]
    calc 2 * (Real.log X + 1) * (20 * (X * Real.log X))
        = 40 * (Real.log X + 1) * (X * Real.log X) := by ring
      _ ≤ (X * Real.log X) * (X * Real.log X) := mul_le_mul_of_nonneg_right hkey hXL
      _ = 1 * (X ^ (2 : ℕ) * Real.log X ^ (2 : ℕ)) := by ring
  have hmain : Real.log (2 * Real.pi) * (gker X - gker Y) ≤ 1.9 * gker X := by
    have hsub : gker X - gker Y ≤ gker X := by linarith
    calc Real.log (2 * Real.pi) * (gker X - gker Y)
        ≤ Real.log (2 * Real.pi) * gker X := mul_le_mul_of_nonneg_left hsub hlog0
      _ ≤ 1.9 * gker X := mul_le_mul_of_nonneg_right hlog19 hgX
  linarith

noncomputable def Af (t : ℝ) : ℂ := ((t ^ 2 / 2 : ℝ) : ℂ)

noncomputable def gf (t : ℝ) : ℂ :=
  -(Real.log (2 * Real.pi) : ℂ) * ((t - 1 : ℝ) : ℂ) - 1 / 2 + C0

lemma psi1c_eq {t : ℝ} (ht : 2 ≤ t) : (psi1 t : ℂ) = Af t - Zf t + gf t - Tf t := by
  have h := psi1_explicit t ht
  unfold Af gf Zf Tf C0 psi1
  rw [h]
  ring

lemma ibp_complex {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, ((Chebyshev.psi t * ker t : ℝ) : ℂ) =
      (psi1 b : ℂ) * (ker b : ℂ) - (psi1 a : ℂ) * (ker a : ℂ) -
        ∫ t in a..b, ((psi1 t * ker' t : ℝ) : ℂ) := by
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  have h := congrArg (fun z : ℝ => (z : ℂ)) (ibp ha hab)
  simpa only [Complex.ofReal_sub, Complex.ofReal_mul] using h

lemma integral_sq_ker' {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, (t ^ 2 / 2) * ker' t =
      (b ^ 2 / 2) * ker b - (a ^ 2 / 2) * ker a - ∫ t in a..b, t * ker t := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => t ^ 2 / 2 * ker t) (x * ker x + x ^ 2 / 2 * ker' x) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
      have h := (hasDerivAt_pow 2 x).div_const 2
      convert h using 1
      ring
    exact h1.mul (hasDerivAt_ker (by linarith [hx.1]))
  have hA : IntervalIntegrable (fun x : ℝ => x * ker x) volume a b :=
    (continuousOn_id.mul (continuousOn_ker ha hab)).intervalIntegrable
  have hB : IntervalIntegrable (fun x : ℝ => x ^ 2 / 2 * ker' x) volume a b :=
    (((continuousOn_id.pow 2).div_const 2).mul (continuousOn_ker' ha hab)).intervalIntegrable
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hA.add hB)
  rw [intervalIntegral.integral_add hA hB] at h
  linarith

lemma integral_Af_ker' {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, Af t * (ker' t : ℂ) =
      Af b * (ker b : ℂ) - Af a * (ker a : ℂ) - ∫ t in a..b, ((t * ker t : ℝ) : ℂ) := by
  have e1 : (∫ t in a..b, Af t * (ker' t : ℂ)) =
      ∫ t in a..b, (((t ^ 2 / 2) * ker' t : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    unfold Af
    push_cast
    ring
  rw [e1, intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  have h := congrArg (fun z : ℝ => (z : ℂ)) (integral_sq_ker' ha hab)
  unfold Af
  simpa only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow]
    using h

lemma hasDerivAt_gf {t : ℝ} : HasDerivAt gf (-(Real.log (2 * Real.pi) : ℂ)) t := by
  unfold gf
  have h1 : HasDerivAt (fun y : ℝ => ((y - 1 : ℝ) : ℂ)) 1 t :=
    ((hasDerivAt_id' t).sub_const 1).ofReal_comp
  have h2 := (hasDerivAt_const t (-(Real.log (2 * Real.pi) : ℂ))).mul h1
  have h3 := (h2.sub_const ((1 : ℂ) / 2)).add_const C0
  convert h3 using 1
  ring

lemma integral_gf_ker' {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, gf t * (ker' t : ℂ) =
      gf b * (ker b : ℂ) - gf a * (ker a : ℂ) +
        (Real.log (2 * Real.pi) : ℂ) * ((gker a - gker b : ℝ) : ℂ) := by
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ => gf t * (ker t : ℂ))
      (-(Real.log (2 * Real.pi) : ℂ) * (ker x : ℂ) + gf x * (ker' x : ℂ)) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact hasDerivAt_gf.mul ((hasDerivAt_ker (by linarith [hx.1])).ofReal_comp)
  have hg : ContinuousOn gf (Set.uIcc a b) := by
    unfold gf
    exact (((Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_id.sub continuousOn_const)).const_mul _).sub continuousOn_const).add
      continuousOn_const
  have hA : IntervalIntegrable (fun x : ℝ => -(Real.log (2 * Real.pi) : ℂ) * (ker x : ℂ))
      volume a b :=
    ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_ker ha hab)).const_mul
      (-(Real.log (2 * Real.pi) : ℂ))).intervalIntegrable
  have hB : IntervalIntegrable (fun x : ℝ => gf x * (ker' x : ℂ)) volume a b :=
    (hg.mul (Complex.continuous_ofReal.comp_continuousOn (continuousOn_ker' ha hab))).intervalIntegrable
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hA.add hB)
  rw [intervalIntegral.integral_add hA hB, intervalIntegral.integral_const_mul] at h
  have hker : (∫ t in a..b, (ker t : ℂ)) = ((gker a - gker b : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_ofReal, integral_ker ha hab]
  rw [hker] at h
  linear_combination h

lemma main_identity {X Y : ℝ} (hX : 3 ≤ X) (hXY : X ≤ Y) :
    ((-∫ t in X..Y, (Chebyshev.psi t - t) * ker t : ℝ) : ℂ) =
      (∑' z : K, m z * (x1 X (z : ℂ) - x1 Y (z : ℂ))) +
        (Real.log (2 * Real.pi) : ℂ) * ((gker X - gker Y : ℝ) : ℂ) +
        (Tf Y * (ker Y : ℂ) - Tf X * (ker X : ℂ) - ∫ t in X..Y, Tf t * (ker' t : ℂ)) := by
  have hX2 : 2 ≤ X := by linarith
  have hY2 : 2 ≤ Y := by linarith
  have hIψ : IntervalIntegrable (fun t : ℝ => Chebyshev.psi t * ker t) volume X Y :=
    Chebyshev.psi_mono.intervalIntegrable.mul_continuousOn (continuousOn_ker hX2 hXY)
  have hIt : IntervalIntegrable (fun t : ℝ => t * ker t) volume X Y :=
    (continuousOn_id.mul (continuousOn_ker hX2 hXY)).intervalIntegrable
  have hreal : (-∫ t in X..Y, (Chebyshev.psi t - t) * ker t : ℝ) =
      -(∫ t in X..Y, Chebyshev.psi t * ker t) + ∫ t in X..Y, t * ker t := by
    have hsub : (∫ t in X..Y, (Chebyshev.psi t - t) * ker t) =
        (∫ t in X..Y, Chebyshev.psi t * ker t) - ∫ t in X..Y, t * ker t := by
      rw [← intervalIntegral.integral_sub hIψ hIt]
      exact intervalIntegral.integral_congr fun t _ => by ring
    linarith
  have hstep : ((-∫ t in X..Y, (Chebyshev.psi t - t) * ker t : ℝ) : ℂ) =
      -((psi1 Y : ℂ) * (ker Y : ℂ) - (psi1 X : ℂ) * (ker X : ℂ) -
          ∫ t in X..Y, (psi1 t : ℂ) * (ker' t : ℂ)) +
        ∫ t in X..Y, ((t * ker t : ℝ) : ℂ) := by
    have hr := congrArg (fun z : ℝ => (z : ℂ)) hreal
    have hi := ibp_complex hX2 hXY
    have e : (∫ t in X..Y, ((psi1 t * ker' t : ℝ) : ℂ)) =
        ∫ t in X..Y, (psi1 t : ℂ) * (ker' t : ℂ) := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      push_cast
      ring
    rw [e] at hi
    rw [hr, Complex.ofReal_add, Complex.ofReal_neg]
    rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_ofReal, hi]
  have hcongr : (∫ t in X..Y, (psi1 t : ℂ) * (ker' t : ℂ)) =
      ∫ t in X..Y, (Af t - Zf t + gf t - Tf t) * (ker' t : ℂ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hXY] at ht
    rw [psi1c_eq (by linarith [ht.1])]
  have hIA : IntervalIntegrable (fun t : ℝ => Af t * (ker' t : ℂ)) volume X Y :=
    ((Complex.continuous_ofReal.comp_continuousOn ((continuousOn_id.pow 2).div_const 2)).mul
      (Complex.continuous_ofReal.comp_continuousOn (continuousOn_ker' hX2 hXY))).intervalIntegrable
  have hk' : ContinuousOn ker' (Set.Icc X Y) := by
    rw [← Set.uIcc_of_le hXY]
    exact continuousOn_ker' hX2 hXY
  have hIZ : IntervalIntegrable (fun t : ℝ => Zf t * (ker' t : ℂ)) volume X Y := by
    have h1 : ContinuousOn (fun t : ℝ => Zf t * (ker' t : ℂ)) (Set.uIcc X Y) := by
      rw [Set.uIcc_of_le hXY]
      exact (continuousOn_Zf hX2).mul (Complex.continuous_ofReal.comp_continuousOn hk')
    exact h1.intervalIntegrable
  have hIg : IntervalIntegrable (fun t : ℝ => gf t * (ker' t : ℂ)) volume X Y := by
    have hg : ContinuousOn gf (Set.uIcc X Y) := by
      unfold gf
      exact (((Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_id.sub continuousOn_const)).const_mul _).sub continuousOn_const).add
        continuousOn_const
    exact (hg.mul (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_ker' hX2 hXY))).intervalIntegrable
  have hIT : IntervalIntegrable (fun t : ℝ => Tf t * (ker' t : ℂ)) volume X Y := by
    have h1 : ContinuousOn (fun t : ℝ => Tf t * (ker' t : ℂ)) (Set.uIcc X Y) := by
      rw [Set.uIcc_of_le hXY]
      exact (continuousOn_Tf (by linarith)).mul (Complex.continuous_ofReal.comp_continuousOn hk')
    exact h1.intervalIntegrable
  have hsplit : (∫ t in X..Y, (Af t - Zf t + gf t - Tf t) * (ker' t : ℂ)) =
      (∫ t in X..Y, Af t * (ker' t : ℂ)) + (∫ t in X..Y, gf t * (ker' t : ℂ)) -
        ((∫ t in X..Y, Zf t * (ker' t : ℂ)) + ∫ t in X..Y, Tf t * (ker' t : ℂ)) := by
    have e1 : (fun t : ℝ => (Af t - Zf t + gf t - Tf t) * (ker' t : ℂ)) =
        fun t : ℝ => (Af t * (ker' t : ℂ) + gf t * (ker' t : ℂ)) -
          (Zf t * (ker' t : ℂ) + Tf t * (ker' t : ℂ)) := by
      ext t
      ring
    rw [e1, intervalIntegral.integral_sub (hIA.add hIg) (hIZ.add hIT),
      intervalIntegral.integral_add hIA hIg, intervalIntegral.integral_add hIZ hIT]
  rw [hstep, hcongr, hsplit, integral_Af_ker' hX2 hXY, integral_gf_ker' hX2 hXY,
    integral_Zf_ker' hX hXY, psi1c_eq hY2, psi1c_eq hX2]
  ring

lemma main_real {X Y : ℝ} (hX : 3 ≤ X) (hXY : X ≤ Y) :
    -∫ t in X..Y, (Chebyshev.psi t - t) * ker t ≤
      (∑' z : K, m z * (x1 X (z : ℂ) - x1 Y (z : ℂ))).re +
        Real.log (2 * Real.pi) * (gker X - gker Y) + 2 * ker X := by
  have h := congrArg Complex.re (main_identity hX hXY)
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero] at h
  have hE : (Tf Y * (ker Y : ℂ) - Tf X * (ker X : ℂ) - ∫ t in X..Y, Tf t * (ker' t : ℂ)).re ≤
      2 * ker X := by
    have h1 := norm_E_le hX hXY
    have h2 := Complex.re_le_norm (Tf Y * (ker Y : ℂ) - Tf X * (ker X : ℂ) -
      ∫ t in X..Y, Tf t * (ker' t : ℂ))
    linarith
  linarith

end SmoothedPsi

namespace PsiTheta

open Finset

theorem psi_sum_eq_chebyshev (x : ℝ) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n) = Chebyshev.psi x := by
  have hIcc : Finset.Icc (1 : ℕ) ⌊x⌋₊ = Finset.Ioc 0 ⌊x⌋₊ := by
    simpa using Finset.Icc_succ_left_eq_Ioc (0 : ℕ) ⌊x⌋₊
  rw [Chebyshev.psi, hIcc]

theorem theta_sum_eq_chebyshev (x : ℝ) :
    (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ)) = Chebyshev.theta x := by
  have hIcc : Finset.Icc (1 : ℕ) ⌊x⌋₊ = Finset.Ioc 0 ⌊x⌋₊ := by
    simpa using Finset.Icc_succ_left_eq_Ioc (0 : ℕ) ⌊x⌋₊
  rw [Chebyshev.theta]
  simp only [Finset.sum_filter]
  rw [hIcc]

theorem bound {x : ℝ} (hx : 2 ≤ x) :
    0 ≤ Chebyshev.psi x - Chebyshev.theta x ∧
      Chebyshev.psi x - Chebyshev.theta x ≤
        Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * Real.log x := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2ne : Real.log 2 ≠ 0 := hlog2.ne'
  have hdiv : 0 ≤ Real.log x / Real.log 2 := div_nonneg hlog hlog2.le
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  set N : ℕ := ⌊Real.log x / Real.log 2⌋₊
  have hNle : (N : ℝ) ≤ Real.log x / Real.log 2 := Nat.floor_le hdiv
  have hdiff : Chebyshev.psi x - Chebyshev.theta x =
      ∑ n ∈ Finset.Icc 2 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)) := by
    rw [Chebyshev.psi_eq_theta_add_sum_theta hx]
    ring
  have hsplit : (∑ n ∈ Finset.Icc 2 N, Chebyshev.theta (x ^ ((1 : ℝ) / n))) ≤
      Chebyshev.theta (x ^ ((1 : ℝ) / 2)) +
        ∑ n ∈ Finset.Icc 3 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)) := by
    let f : ℕ → ℝ := fun n => Chebyshev.theta (x ^ ((1 : ℝ) / n))
    by_cases hN : 2 ≤ N
    · have h2 : Finset.Icc 3 N = Finset.Ioc 2 N := Finset.Icc_succ_left_eq_Ioc 2 N
      calc (∑ n ∈ Finset.Icc 2 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)))
          = f 2 + ∑ n ∈ Finset.Ioc 2 N, f n :=
            (Finset.add_sum_Ioc_eq_sum_Icc (f := f) hN).symm
        _ = Chebyshev.theta (x ^ ((1 : ℝ) / 2)) +
              ∑ n ∈ Finset.Icc 3 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)) := by
            rw [h2]
            norm_num [f]
        _ ≤ _ := le_rfl
    · have hempty : Finset.Icc 2 N = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hempty, Finset.sum_empty]
      exact add_nonneg (Chebyshev.theta_nonneg _)
        (Finset.sum_nonneg fun _ _ => Chebyshev.theta_nonneg _)
  have hsq : Chebyshev.theta (x ^ ((1 : ℝ) / 2)) ≤ Real.log 4 * Real.sqrt x := by
    calc Chebyshev.theta (x ^ ((1 : ℝ) / 2))
        ≤ Real.log 4 * x ^ ((1 : ℝ) / 2) :=
          Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg hx0.le ((1 : ℝ) / 2))
      _ = Real.log 4 * Real.sqrt x := by rw [Real.sqrt_eq_rpow]
  have hhigh : (∑ n ∈ Finset.Icc 3 N, Chebyshev.theta (x ^ ((1 : ℝ) / n))) ≤
      (Real.log x / Real.log 2) * (Real.log 4 * x ^ (1 / 3 : ℝ)) := by
    have hterm : ∀ n ∈ Finset.Icc 3 N,
        Chebyshev.theta (x ^ ((1 : ℝ) / n)) ≤ Real.log 4 * x ^ (1 / 3 : ℝ) := by
      intro n hn
      have hn3 : (3 : ℕ) ≤ n := (Finset.mem_Icc.mp hn).1
      have hn3r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
      have hexp : (1 : ℝ) / (n : ℝ) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ hnpos (by norm_num)]
        linarith
      calc Chebyshev.theta (x ^ ((1 : ℝ) / n))
          ≤ Real.log 4 * x ^ ((1 : ℝ) / n) :=
            Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg hx0.le ((1 : ℝ) / (n : ℝ)))
        _ ≤ Real.log 4 * x ^ (1 / 3 : ℝ) := by
            gcongr
    have hcard : ((Finset.Icc 3 N).card : ℝ) ≤ Real.log x / Real.log 2 := by
      rw [Nat.card_Icc]
      have hc : ((N + 1 - 3 : ℕ) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (by omega : N + 1 - 3 ≤ N)
      linarith
    calc (∑ n ∈ Finset.Icc 3 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)))
        ≤ ∑ _n ∈ Finset.Icc 3 N, Real.log 4 * x ^ (1 / 3 : ℝ) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.Icc 3 N).card : ℝ) * (Real.log 4 * x ^ (1 / 3 : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Real.log x / Real.log 2) * (Real.log 4 * x ^ (1 / 3 : ℝ)) := by
          gcongr
  have hmain : Chebyshev.psi x - Chebyshev.theta x ≤
      Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * Real.log x := by
    calc Chebyshev.psi x - Chebyshev.theta x
        = ∑ n ∈ Finset.Icc 2 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)) := hdiff
      _ ≤ Chebyshev.theta (x ^ ((1 : ℝ) / 2)) +
            ∑ n ∈ Finset.Icc 3 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)) := hsplit
      _ ≤ Real.log 4 * Real.sqrt x +
            (Real.log x / Real.log 2) * (Real.log 4 * x ^ (1 / 3 : ℝ)) := by
          gcongr
      _ = Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * Real.log x := by
          rw [hlog4]
          field_simp
  exact ⟨sub_nonneg.mpr (Chebyshev.theta_le_psi x), hmain⟩

end PsiTheta

namespace GoldbachMertensSum

open Finset MeasureTheory
open scoped Interval

noncomputable section

def theta (t : ℝ) : ℝ :=
  ∑ p ∈ (Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p:ℝ)

def w (t : ℝ) : ℝ := 1/(t*Real.log t)

def g (t : ℝ) : ℝ := (Real.log t+1)/(t^2*(Real.log t)^2)

private def coefficient (p : ℕ) : ℝ :=
  if Nat.Prime p then Real.log (p:ℝ) else 0

private theorem theta_eq_prefix (t : ℝ) :
    theta t = ∑ p ∈ Icc 0 ⌊t⌋₊, coefficient p := by
  have h : Icc 0 ⌊t⌋₊ = insert 0 (Icc 1 ⌊t⌋₊) := by
    ext p
    simp only [mem_Icc, mem_insert]
    omega
  rw [theta, sum_filter, h, sum_insert (by simp)]
  simp [coefficient, Nat.not_prime_zero]

theorem w_hasDerivAt {t : ℝ} (ht : 2 ≤ t) : HasDerivAt w (-g t) t := by
  have ht0 : t ≠ 0 := by linarith
  have hlog : Real.log t ≠ 0 := (Real.log_pos (by linarith : 1 < t)).ne'
  have hden : HasDerivAt (fun y : ℝ => y * Real.log y) (Real.log t+1) t := by
    simpa only [id_eq, one_mul, mul_inv_cancel₀ ht0] using
      (hasDerivAt_id t).fun_mul (Real.hasDerivAt_log ht0)
  change HasDerivAt (fun y : ℝ => 1/(y * Real.log y)) (-g t) t
  simpa only [g, mul_pow, zero_mul, zero_sub, one_mul, neg_div] using
    (hasDerivAt_const t (1:ℝ)).fun_div hden (mul_ne_zero ht0 hlog)

theorem g_continuousOn {a b : ℝ} (ha : 2 ≤ a) : ContinuousOn g (Set.Icc a b) := by
  intro t ht
  have ht1 : 1 < t := by linarith [ht.1]
  have ht0 : t ≠ 0 := by linarith
  have hlog : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
  have hden : t ^ 2 * Real.log t ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ ht0) (pow_ne_zero _ hlog)
  unfold g
  exact ContinuousAt.continuousWithinAt (by fun_prop)

theorem theta_mul_g_integrable {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => theta t*g t) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  have hg : IntegrableOn g (Set.Icc a b) := (g_continuousOn ha).integrableOn_Icc
  have h := integrableOn_mul_sum_Icc (m := 0) coefficient (show 0 ≤ a by linarith) hg
  simpa only [← theta_eq_prefix, mul_comm] using h

/-- Abel summation for the reciprocal-prime sum with real endpoints. -/
theorem abel_reciprocal_sum {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, 1/(p:ℝ)) =
      theta b*w b-theta a*w a + ∫ t in a..b, theta t*g t := by
  have hsum :
      (∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, 1/(p:ℝ)) =
        ∑ p ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, w p*coefficient p := by
    rw [sum_filter]
    apply sum_congr rfl
    intro p _
    by_cases hp : Nat.Prime p
    · have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hlog : Real.log (p:ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
      simp only [hp, ite_true, w, coefficient]
      field_simp
    · simp [hp, coefficient]
  have hdiff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ w t :=
    fun t ht => (w_hasDerivAt (ha.trans ht.1)).differentiableAt
  have hderiv : IntegrableOn (deriv w) (Set.Icc a b) := by
    apply ((g_continuousOn ha).neg.congr ?_).integrableOn_Icc
    intro t ht
    exact (w_hasDerivAt (ha.trans ht.1)).deriv
  have hform := sum_mul_eq_sub_sub_integral_mul coefficient (show 0 ≤ a by linarith)
    hab hdiff hderiv
  rw [← intervalIntegral.integral_of_le hab] at hform
  simp_rw [← theta_eq_prefix] at hform
  have hint : (∫ t in a..b, deriv w t * theta t) = -(∫ t in a..b, theta t*g t) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    have hta : a ≤ t := by
      rw [Set.uIcc_of_le hab] at ht
      exact ht.1
    change deriv w t * theta t = -(theta t * g t)
    rw [(w_hasDerivAt (ha.trans hta)).deriv]
    ring
  rw [hsum, hform, hint]
  ring

end
end GoldbachMertensSum

namespace GoldbachMertensSmooth

open MeasureTheory

/-- Integrability of the smooth term in the Abel formula. -/
theorem baseline_integrable {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable
      (fun t : ℝ => t * ((Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)))
      volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  intro t ht
  have ht2 : 2 ≤ t := ha.trans ht.1
  have htn : t ≠ 0 := by linarith
  have hln : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hlog : ContinuousAt Real.log t := Real.continuousAt_log htn
  have hid : ContinuousAt (fun t : ℝ => t) t := continuousAt_id
  have hden : t ^ 2 * Real.log t ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ htn) (pow_ne_zero _ hln)
  exact (hid.mul ((hlog.add continuousAt_const).div
    ((hid.pow 2).mul (hlog.pow 2)) hden)).continuousWithinAt

private theorem primitive_derivative (t : ℝ) (ht : 2 ≤ t) :
    HasDerivAt (fun x : ℝ => Real.log (Real.log x) - 1 / Real.log x)
      (t * ((Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2))) t := by
  have htn : t ≠ 0 := by linarith
  have hln : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hLogLog := Real.hasDerivAt_log_log htn (by linarith : t ≠ 1) (by linarith : t ≠ -1)
  have hInv := (hasDerivAt_const t (1 : ℝ)).div (Real.hasDerivAt_log htn) hln
  convert hLogLog.sub hInv using 1
  field_simp [htn, hln]
  ring

/-- The smooth endpoint and integral contributions give the difference of the iterated logarithms. -/
theorem baseline {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    b * (1 / (b * Real.log b)) - a * (1 / (a * Real.log a)) +
      (∫ t in a..b, t * ((Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2))) =
        Real.log (Real.log b) - Real.log (Real.log a) := by
  have hPrim (t : ℝ) (ht : t ∈ Set.uIcc a b) :
      HasDerivAt (fun x : ℝ => Real.log (Real.log x) - 1 / Real.log x)
        (t * ((Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2))) t := by
    rw [Set.uIcc_of_le hab] at ht
    exact primitive_derivative t (ha.trans ht.1)
  have hEndpoint (t : ℝ) (ht : 2 ≤ t) :
      t * (1 / (t * Real.log t)) = 1 / Real.log t := by
    have htn : t ≠ 0 := by linarith
    have hln : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
    field_simp [htn, hln]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hPrim (baseline_integrable ha hab),
    hEndpoint b (ha.trans hab), hEndpoint a ha]
  ring

end GoldbachMertensSmooth

namespace MertensLowerTransfer
open Finset Real Mertens
noncomputable section
def primeSum (x : ℝ) := ∑ p ∈ (Ioc 0 ⌊x⌋₊).filter Nat.Prime, (1:ℝ)/p
def strictSum (x : ℝ) := ∑ p ∈ (range ⌈x⌉₊).filter Nat.Prime, (1:ℝ)/p
def mertensConstant := Real.eulerMascheroniConstant +
  ∑' p : Nat.Primes, (log (1-1/((p:ℕ):ℝ))+1/((p:ℕ):ℝ))
theorem constant_eq : mertensConstant=M := by
  let g : ℕ→ℝ := fun p => log (1-1/(p:ℝ))+1/(p:ℝ)
  have hid : (∑' p : Nat.Primes, g p.val) = ∑' n : ℕ, M_eq_summand n := by
    change (∑' p : {n : ℕ // n∈{k : ℕ | k.Prime}}, g p.val) = _
    rw [tsum_subtype (s:={k : ℕ | k.Prime}) g]
    apply tsum_congr
    intro n
    by_cases h : n.Prime <;> simp [Set.indicator,g,M_eq_summand,h]
  rw [mertensConstant,show (∑' p : Nat.Primes, (log (1-1/((p:ℕ):ℝ))+1/((p:ℕ):ℝ))) =
    ∑' p : Nat.Primes, g p.val from rfl,hid,tsum_M_eq_summand_eq,γ.eq_eulerMascheroni]
  ring

theorem strict_le_inclusive (x : ℝ) (hx : 0 < x) : strictSum x ≤ primeSum x := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hr, hprime⟩ := Finset.mem_filter.mp hp
    have hpx := (Nat.lt_ceil.mp (Finset.mem_range.mp hr)).le
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hprime.pos, (Nat.le_floor_iff hx.le).mpr hpx⟩, hprime⟩
  · intro p _ _
    positivity

end
end MertensLowerTransfer

open Filter Finset MeasureTheory Real Set Topology Asymptotics
open scoped Interval
open GoldbachMertensSum (w g)
open MertensLowerTransfer (primeSum strictSum mertensConstant)

-- ============================================================
-- 1. Elementary log, rpow, and RH Schoenfeld helpers
-- ============================================================

private lemma rpow_lb {x₀ x q : ℝ} {a b : ℕ} (hx₀ : 0 ≤ x₀) (hx : x₀ ≤ x) (hq : 0 ≤ q)
    (hb : 0 < b) (h : q ^ b ≤ x₀ ^ a) : q ≤ x ^ ((a : ℝ) / b) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hx0 : 0 ≤ x := hx₀.trans hx
  rw [← Real.rpow_le_rpow_iff hq (Real.rpow_nonneg hx0 _) hb',
    ← Real.rpow_mul hx0, div_mul_cancel₀ _ hb'.ne', Real.rpow_natCast, Real.rpow_natCast]
  exact h.trans (pow_le_pow_left₀ hx₀ hx a)

private lemma log_four_le : Real.log 4 ≤ 1.39 := by
  rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [Real.log_two_lt_d9]

private lemma log_two_pi_le_two : Real.log (2 * Real.pi) ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by positivity)]
  have he : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  rw [he]
  nlinarith only [Real.exp_one_gt_d9, Real.pi_lt_d2]

private lemma log_two_pi_nonneg : 0 ≤ Real.log (2 * Real.pi) :=
  Real.log_nonneg (by linarith only [Real.pi_gt_three])

private lemma log_ten_bounds : (2.302585 : ℝ) ≤ Real.log 10 ∧ Real.log 10 ≤ 2.302586 := by
  have h10 : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [h10]
  constructor <;> linarith only [Real.log_two_gt_d9, Real.log_two_lt_d9,
    Real.log_five_gt_d9, Real.log_five_lt_d9]

private lemma log_bounds_low {x : ℝ} (hlo : (10 : ℝ) ^ (8 : ℕ) ≤ x)
    (hhi : x ≤ (2 : ℝ) ^ (28 : ℕ)) :
    (18.42 : ℝ) ≤ Real.log x ∧ Real.log x ≤ 19.41 := by
  have h1 : Real.log ((10 : ℝ) ^ (8 : ℕ)) ≤ Real.log x :=
    Real.log_le_log (by positivity) hlo
  have h2 : Real.log x ≤ Real.log ((2 : ℝ) ^ (28 : ℕ)) :=
    Real.log_le_log (by linarith [show (0 : ℝ) < (10 : ℝ) ^ (8 : ℕ) by positivity]) hhi
  rw [Real.log_pow] at h1 h2
  norm_num only [Nat.cast_ofNat] at h1 h2
  constructor
  · linarith only [h1, log_ten_bounds.1]
  · linarith only [h2, Real.log_two_lt_d9]

private lemma log_bounds_high {x : ℝ} (hlo : (2 : ℝ) ^ (28 : ℕ) ≤ x)
    (hhi : x ≤ (10 : ℝ) ^ (10 : ℕ)) :
    (19.40 : ℝ) ≤ Real.log x ∧ Real.log x ≤ 23.03 := by
  have h1 : Real.log ((2 : ℝ) ^ (28 : ℕ)) ≤ Real.log x :=
    Real.log_le_log (by positivity) hlo
  have h2 : Real.log x ≤ Real.log ((10 : ℝ) ^ (10 : ℕ)) :=
    Real.log_le_log (by linarith [show (0 : ℝ) < (2 : ℝ) ^ (28 : ℕ) by positivity]) hhi
  rw [Real.log_pow] at h1 h2
  norm_num only [Nat.cast_ofNat] at h1 h2
  constructor
  · linarith only [h1, Real.log_two_gt_d9]
  · linarith only [h2, log_ten_bounds.2]

private lemma zeta_ne_zero_of_rh :
    ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  intro s hre hs1 hzero
  have hntriv : ¬∃ n : ℕ, s = -2 * (↑n + 1) := by
    rintro ⟨n, rfl⟩
    have hre' : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hhalf := riemannHypothesis s hzero hntriv hs1
  linarith

private lemma schoenfeld_psi_all {t : ℝ} (ht : (73.2 : ℝ) ≤ t) :
    |Chebyshev.psi t - t| ≤ Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi) := by
  have hraw := Conjectures.Goldbach.RhSchoenfeldPsi zeta_ne_zero_of_rh t ht
  rwa [PsiTheta.psi_sum_eq_chebyshev] at hraw

-- ============================================================
-- 2. Laplace transform bound on zero integral x1 and signed tail
-- ============================================================

section LaplaceTail

open Complex
open SmoothedPsi (K m x1 gker)
private noncomputable abbrev tker := SmoothedPsi.ker

private noncomputable def lapDensity (L t : ℝ) : ℝ :=
  (1 + t) * Real.exp (-(L * t))

private lemma lap_shifted_norm (z : ℂ) (hz : 0 ≤ z.re) {t : ℝ} (ht : 0 ≤ t) :
    ‖z‖ ≤ ‖z + (t : ℂ)‖ := by
  have h : ‖z‖ ^ 2 ≤ ‖z + (t : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
    nlinarith only [mul_nonneg hz ht, sq_nonneg t]
  nlinarith only [h, norm_nonneg z, norm_nonneg (z + (t : ℂ))]

private lemma lap_moments {L : ℝ} (hL : 0 < L) :
    (∫ t : ℝ in Ioi 0, Real.exp (-(L * t))) = 1 / L ∧
      (∫ t : ℝ in Ioi 0, t * Real.exp (-(L * t))) = (1 / L) ^ 2 := by
  constructor
  · have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) (by norm_num) hL
    simpa only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, Real.Gamma_one, mul_one] using h
  · have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) hL
    norm_num [Real.Gamma_add_one] at h ⊢
    exact h

private lemma lap_total {L : ℝ} (hL : 0 < L) :
    IntegrableOn (lapDensity L) (Ioi 0) ∧
      (∫ t : ℝ in Ioi 0, lapDensity L t) = 1 / L + 1 / L ^ 2 := by
  obtain ⟨h₀, h₁⟩ := lap_moments hL
  have i₀ : IntegrableOn (fun t : ℝ => Real.exp (-(L * t))) (Ioi 0) := by
    by_contra hn
    have h := integral_undef hn
    rw [h₀] at h
    exact (by positivity : (0 : ℝ) < 1 / L).ne' h
  have i₁ : IntegrableOn (fun t : ℝ => t * Real.exp (-(L * t))) (Ioi 0) := by
    by_contra hn
    have h := integral_undef hn
    rw [h₁] at h
    exact (by positivity : (0 : ℝ) < (1 / L) ^ 2).ne' h
  have heq : lapDensity L =
      (fun t : ℝ => Real.exp (-(L * t))) + (fun t : ℝ => t * Real.exp (-(L * t))) := by
    funext t
    simp [lapDensity, add_mul]
  rw [heq]
  refine ⟨i₀.add i₁, ?_⟩
  change (∫ t : ℝ in Ioi 0, Real.exp (-(L * t)) + t * Real.exp (-(L * t))) = _
  rw [integral_add i₀ i₁, h₀, h₁]
  ring

private lemma lap_original_bound {L : ℝ} (hL : 0 < L) (z : ℂ) (hz : 0 < z.re) :
    ‖∫ u : ℝ in Ioi 0, Complex.exp (-z * u) * ((1 / (L + u) + 1 / (L + u) ^ 2 : ℝ) : ℂ)‖ ≤
      (1 / L + 1 / L ^ 2) / ‖z‖ := by
  let F : ℝ → ℝ → ℂ := fun u t => (lapDensity L t : ℂ) * Complex.exp (-(z + (t : ℂ)) * u)
  have hsplit : ∀ u t : ℝ,
      F u t = Complex.exp (-z * u) * (lapDensity (L + u) t : ℂ) := by
    intro u t
    dsimp only [F, lapDensity]
    rw [show -(z + (t : ℂ)) * (u : ℂ) = (-z) * (u : ℂ) + (((-(u * t) : ℝ) : ℝ) : ℂ) by
        push_cast; ring,
      Complex.exp_add, ← Complex.ofReal_exp,
      show -((L + u) * t) = -(L * t) + -(u * t) by ring, Real.exp_add]
    push_cast
    ring
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hmem : ∀ᵐ p : ℝ × ℝ ∂μ.prod μ, p ∈ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.prod measurableSet_Ioi)).mpr
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    exact ⟨hu, ht⟩
  have hFint : Integrable (Function.uncurry F) (μ.prod μ) := by
    have i₀ := integrableOn_exp_mul_Ioi (a := -z.re) (by linarith) 0
    have i₁ := (lap_total hL).1
    apply (i₀.mul_prod i₁).mono'
    · apply Continuous.aestronglyMeasurable
      dsimp only [Function.uncurry, F, lapDensity]
      fun_prop
    · filter_upwards [hmem] with p hp
      obtain ⟨u, t⟩ := p
      obtain ⟨hu, ht⟩ := hp
      change 0 < u at hu
      change 0 < t at ht
      have hpos : 0 ≤ lapDensity L t := by dsimp [lapDensity]; positivity
      change ‖(lapDensity L t : ℂ) * Complex.exp (-(z + (t : ℂ)) * u)‖ ≤
        Real.exp (-z.re * u) * lapDensity L t
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos,
        Complex.norm_exp, mul_comm (lapDensity L t)]
      apply mul_le_mul_of_nonneg_right _ hpos
      apply Real.exp_le_exp.mpr
      simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
      nlinarith only [mul_nonneg ht.le hu.le]
  have heq : (∫ u : ℝ in Ioi 0, Complex.exp (-z * u) *
        ((1 / (L + u) + 1 / (L + u) ^ 2 : ℝ) : ℂ)) =
      ∫ t : ℝ in Ioi 0, (lapDensity L t : ℂ) / (z + (t : ℂ)) := by
    calc (∫ u : ℝ in Ioi 0, Complex.exp (-z * u) *
            ((1 / (L + u) + 1 / (L + u) ^ 2 : ℝ) : ℂ))
        = ∫ u : ℝ in Ioi 0, ∫ t : ℝ in Ioi 0, F u t := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro u hu
          have hp : 0 < L + u := add_pos hL hu
          simp_rw [hsplit]
          rw [integral_const_mul, integral_complex_ofReal, (lap_total hp).2]
      _ = ∫ t : ℝ in Ioi 0, ∫ u : ℝ in Ioi 0, F u t := integral_integral_swap hFint
      _ = ∫ t : ℝ in Ioi 0, (lapDensity L t : ℂ) / (z + (t : ℂ)) := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro t ht
          have hr : (-(z + (t : ℂ))).re < 0 := by
            simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re]
            exact neg_neg_of_pos (add_pos hz ht)
          dsimp only [F]
          rw [integral_const_mul, integral_exp_mul_complex_Ioi hr]
          simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero,
            div_eq_mul_inv, inv_neg, neg_one_mul, neg_neg]
  rw [heq]
  obtain ⟨hI, hval⟩ := lap_total hL
  have hzne : z ≠ 0 := by
    rintro rfl
    simp at hz
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hzne
  calc ‖∫ t : ℝ in Ioi 0, (lapDensity L t : ℂ) / (z + (t : ℂ))‖
      ≤ ∫ t : ℝ in Ioi 0, lapDensity L t / ‖z‖ := by
        apply norm_integral_le_of_norm_le (hI.div_const _)
        filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
        have ht0 : 0 < t := ht
        have hpos : 0 ≤ lapDensity L t := by dsimp [lapDensity]; positivity
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
        exact div_le_div_of_nonneg_left hpos hzn (lap_shifted_norm z hz.le (le_of_lt ht))
    _ = (1 / L + 1 / L ^ 2) / ‖z‖ := by rw [integral_div, hval]

private lemma x1_eq_laplace {y : ℝ} (hy : 1 < y) (ρ : ℂ) :
    x1 y ρ = (Complex.exp ((ρ - 1) * (Real.log y : ℂ)) / ρ) *
      ∫ u : ℝ in Ioi 0, Complex.exp (-(1 - ρ) * u) *
        ((1 / (Real.log y + u) + 1 / (Real.log y + u) ^ 2 : ℝ) : ℂ) := by
  let L := Real.log y
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hL : 0 < L := Real.log_pos hy
  have himg : (fun u : ℝ => Real.exp (L + u)) '' Ioi 0 = Ioi y := by
    ext t
    constructor
    · rintro ⟨u, hu, rfl⟩
      change y < Real.exp (L + u)
      calc y = Real.exp L := (Real.exp_log hy0).symm
        _ < Real.exp (L + u) := Real.exp_lt_exp.mpr (lt_add_of_pos_right L hu)
    · intro ht
      have ht0 : 0 < t := hy0.trans ht
      refine ⟨Real.log t - L, sub_pos.mpr (Real.log_lt_log hy0 ht), ?_⟩
      change Real.exp (L + (Real.log t - L)) = t
      rw [show L + (Real.log t - L) = Real.log t by ring, Real.exp_log ht0]
  have hD (u : ℝ) : HasDerivAt (fun u : ℝ => Real.exp (L + u)) (Real.exp (L + u)) u := by
    have hid : HasDerivAt (fun v : ℝ => L + v) 1 u := by
      simpa only [id_eq] using (hasDerivAt_id u).const_add L
    simpa only [Function.comp_def, mul_one] using ((Real.hasDerivAt_exp (L + u)).comp u hid)
  have hinj : Set.InjOn (fun u : ℝ => Real.exp (L + u)) (Ioi 0) :=
    fun _ _ _ _ he => add_left_cancel (Real.exp_injective he)
  have hcv := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun u _ => (hD u).hasDerivWithinAt) hinj (fun t : ℝ => ((tker t : ℂ) * (t : ℂ) ^ ρ) / ρ)
  rw [himg] at hcv
  change ∫ t : ℝ in Ioi y, ((tker t : ℂ) * (t : ℂ) ^ ρ) / ρ = _
  rw [hcv, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  change |Real.exp (L + u)| • (((tker (Real.exp (L + u)) : ℂ) *
      ((Real.exp (L + u) : ℝ) : ℂ) ^ ρ) / ρ) = _
  let v := L + u
  have hv : 0 < v := add_pos hL hu
  have he : 0 < Real.exp v := Real.exp_pos v
  have hjac : Real.exp v * tker (Real.exp v) = Real.exp (-v) * (1 / v + 1 / v ^ 2) := by
    dsimp only [tker]
    unfold SmoothedPsi.ker
    rw [Real.log_exp, Real.exp_neg]
    field_simp [he.ne', hv.ne']
  have hp : ((Real.exp v : ℝ) : ℂ) ^ ρ = Complex.exp (ρ * (v : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast he.ne'),
      ← Complex.ofReal_log he.le, Real.log_exp, mul_comm]
  have hpair : (Real.exp (-v) : ℂ) * Complex.exp (ρ * (v : ℂ)) =
      Complex.exp ((ρ - 1) * (L : ℂ)) * Complex.exp (-(1 - ρ) * (u : ℂ)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    dsimp [v]
    push_cast
    ring
  rw [abs_of_pos he, Complex.real_smul, hp]
  calc (Real.exp v : ℂ) * ((tker (Real.exp v) : ℂ) * Complex.exp (ρ * (v : ℂ)) / ρ)
      = ((Real.exp v * tker (Real.exp v) : ℝ) : ℂ) * Complex.exp (ρ * (v : ℂ)) / ρ := by
        push_cast; ring
    _ = ((Real.exp (-v) : ℂ) * Complex.exp (ρ * (v : ℂ))) *
          ((1 / v + 1 / v ^ 2 : ℝ) : ℂ) / ρ := by
        rw [hjac, Complex.ofReal_mul]; ring
    _ = _ := by rw [hpair]; dsimp [v]; ring

private lemma norm_x1_le_of_re_half {y : ℝ} (hy : 1 < y) {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    ‖x1 y ρ‖ ≤ (1 / Real.sqrt y) * (1 / Real.log y + 1 / (Real.log y) ^ 2) / ‖ρ‖ ^ 2 := by
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hL : 0 < Real.log y := Real.log_pos hy
  have hre : 0 < (1 - ρ).re := by simp [hρ]; norm_num
  have hnorm_sym : ‖1 - ρ‖ = ‖ρ‖ := by
    have hsq : ‖1 - ρ‖ ^ 2 = ‖ρ‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp [hρ]
      norm_num
    nlinarith only [hsq, norm_nonneg (1 - ρ), norm_nonneg ρ]
  have hexp : Real.exp ((ρ.re - 1) * Real.log y) = 1 / Real.sqrt y := by
    rw [hρ, show (1 / 2 - 1 : ℝ) * Real.log y = -(Real.log y / 2) by ring, Real.exp_neg,
      one_div]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy0]
    congr 1
    ring
  rw [x1_eq_laplace hy ρ, norm_mul, norm_div, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  rw [hexp]
  have hlap := lap_original_bound hL (1 - ρ) hre
  rw [hnorm_sym] at hlap
  calc (1 / Real.sqrt y / ‖ρ‖) *
        ‖∫ u : ℝ in Ioi 0, Complex.exp (-(1 - ρ) * u) *
          ((1 / (Real.log y + u) + 1 / (Real.log y + u) ^ 2 : ℝ) : ℂ)‖
      ≤ (1 / Real.sqrt y / ‖ρ‖) * ((1 / Real.log y + 1 / (Real.log y) ^ 2) / ‖ρ‖) :=
        mul_le_mul_of_nonneg_left hlap (by positivity)
    _ = (1 / Real.sqrt y) * (1 / Real.log y + 1 / (Real.log y) ^ 2) / ‖ρ‖ ^ 2 := by ring

private lemma psi_tail_integral_bound {x b : ℝ} (hx : (10 : ℝ) ^ (8 : ℕ) ≤ x) (hxb : x ≤ b) :
    -∫ t in x..b, (Chebyshev.psi t - t) * g t ≤
      ((1 / 20 : ℝ) * (1 + 1 / Real.log x) + 2.01 / Real.sqrt x) / (Real.sqrt x * Real.log x) +
        (1 / 20 : ℝ) * (1 / Real.sqrt b) * (1 / Real.log b + 1 / (Real.log b) ^ 2) := by
  have hx3 : (3 : ℝ) ≤ x := (by norm_num : (3 : ℝ) ≤ 10 ^ (8 : ℕ)).trans hx
  have hx1 : (1 : ℝ) < x := by linarith
  have hb1 : (1 : ℝ) < b := lt_of_lt_of_le hx1 hxb
  have hx0 : 0 < x := by linarith
  have hLx : 0 < Real.log x := Real.log_pos hx1
  have hLb : 0 < Real.log b := Real.log_pos hb1
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hmain := SmoothedPsi.main_real hx3 hxb
  have hker_eq : (∫ t in x..b, (Chebyshev.psi t - t) * tker t) =
      ∫ t in x..b, (Chebyshev.psi t - t) * g t := rfl
  rw [hker_eq] at hmain
  let Ax : ℝ := (1 / Real.sqrt x) * (1 / Real.log x + 1 / (Real.log x) ^ 2)
  let Ab : ℝ := (1 / Real.sqrt b) * (1 / Real.log b + 1 / (Real.log b) ^ 2)
  have hAxnn : 0 ≤ Ax := by dsimp [Ax]; positivity
  have hAbnn : 0 ≤ Ab := by dsimp [Ab]; positivity
  let e : {ρ : ℂ // riemannXi ρ = 0} ≃ K :=
    XiZetaOrder.zeroEquiv riemannXi
      (fun _ h0 h1 => riemannXi_eq_mul_completedRiemannZeta h0 h1)
      SchoenfeldRH.riemannXi_zero_re_mem
  have htsum_re : (∑' z : K, m z * (x1 x (z : ℂ) - x1 b (z : ℂ))).re ≤
      (1 / 20 : ℝ) * (Ax + Ab) := by
    have heq : (∑' z : K, m z * (x1 x (z : ℂ) - x1 b (z : ℂ))) =
        ∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
          (analyticOrderNatAt riemannXi (ρ : ℂ) : ℂ) * (x1 x (ρ : ℂ) - x1 b (ρ : ℂ)) := by
      rw [← e.tsum_eq]
      refine tsum_congr fun ρ => ?_
      have hord : m (e ρ) = ((analyticOrderNatAt riemannXi (ρ : ℂ) : ℕ) : ℂ) := by
        unfold m
        change ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℕ) : ℂ) = _
        rw [XiZetaOrder.order_eq riemannXi
          (fun _ h0 h1 => riemannXi_eq_mul_completedRiemannZeta h0 h1)
          differentiable_riemannXi (ρ : ℂ) (SchoenfeldRH.riemannXi_zero_re_mem ρ.2)]
      rw [hord]
      rfl
    rw [heq]
    let f := fun ρ : {ρ : ℂ // riemannXi ρ = 0} =>
      (analyticOrderNatAt riemannXi (ρ : ℂ) : ℂ) * (x1 x (ρ : ℂ) - x1 b (ρ : ℂ))
    let u := fun ρ : {ρ : ℂ // riemannXi ρ = 0} =>
      (Ax + Ab) * ((analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ 2)
    have hpt : ∀ ρ, ‖f ρ‖ ≤ u ρ := by
      intro ρ
      have hre := SchoenfeldRH.riemannXi_zero_re_of_RH riemannHypothesis ρ.2
      have hxbd := norm_x1_le_of_re_half hx1 hre
      have hbbd := norm_x1_le_of_re_half hb1 hre
      have hdiff : ‖x1 x (ρ : ℂ) - x1 b (ρ : ℂ)‖ ≤ (Ax + Ab) / ‖(ρ : ℂ)‖ ^ 2 := by
        calc ‖x1 x (ρ : ℂ) - x1 b (ρ : ℂ)‖
            ≤ ‖x1 x (ρ : ℂ)‖ + ‖x1 b (ρ : ℂ)‖ := norm_sub_le _ _
          _ ≤ Ax / ‖(ρ : ℂ)‖ ^ 2 + Ab / ‖(ρ : ℂ)‖ ^ 2 := add_le_add hxbd hbbd
          _ = (Ax + Ab) / ‖(ρ : ℂ)‖ ^ 2 := (add_div _ _ _).symm
      dsimp only [f, u]
      rw [norm_mul, Complex.norm_natCast]
      calc (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) * ‖x1 x (ρ : ℂ) - x1 b (ρ : ℂ)‖
          ≤ (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) * ((Ax + Ab) / ‖(ρ : ℂ)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg _)
        _ = (Ax + Ab) * ((analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by ring
    have hu : Summable u := (SchoenfeldRH.summable_zero_inv_norm_sq riemannHypothesis).mul_left _
    have hfn : Summable (fun ρ => ‖f ρ‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hu
    calc (∑' ρ, f ρ).re
        ≤ ‖∑' ρ, f ρ‖ := Complex.re_le_norm _
      _ ≤ ∑' ρ, ‖f ρ‖ := norm_tsum_le_tsum_norm hfn
      _ ≤ ∑' ρ, u ρ := Summable.tsum_le_tsum hpt hfn hu
      _ = (Ax + Ab) * ∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
            (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ 2 := tsum_mul_left
      _ ≤ (Ax + Ab) * (1 / 20 : ℝ) :=
          mul_le_mul_of_nonneg_left (SchoenfeldRH.tsum_zero_inv_norm_sq_le riemannHypothesis)
            (add_nonneg hAxnn hAbnn)
      _ = (1 / 20 : ℝ) * (Ax + Ab) := mul_comm _ _
  have hlog_bd : Real.log (2 * Real.pi) * (gker x - gker b) ≤
      (2 / Real.sqrt x) / (Real.sqrt x * Real.log x) := by
    have hgb : 0 ≤ gker b := by unfold gker; positivity
    have hgx : gker x = (1 / Real.sqrt x) / (Real.sqrt x * Real.log x) := by
      unfold gker
      field_simp [hx0.ne', hLx.ne', hsx.ne']
      nlinarith only [Real.sq_sqrt hx0.le]
    calc Real.log (2 * Real.pi) * (gker x - gker b)
        ≤ Real.log (2 * Real.pi) * gker x :=
          mul_le_mul_of_nonneg_left (by linarith) log_two_pi_nonneg
      _ ≤ 2 * gker x := mul_le_mul_of_nonneg_right log_two_pi_le_two (by unfold gker; positivity)
      _ = (2 / Real.sqrt x) / (Real.sqrt x * Real.log x) := by rw [hgx]; ring
  have hker_bd : 2 * tker x ≤ (0.01 / Real.sqrt x) / (Real.sqrt x * Real.log x) := by
    have hL1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr
      (Real.exp_one_lt_d9.le.trans (by linarith [show (2.72 : ℝ) ≤ 10 ^ (8 : ℕ) by norm_num]))
    dsimp only [tker]
    unfold SmoothedPsi.ker
    have h1 : 2 * (Real.log x + 1) ≤ 4 * Real.log x := by linarith
    have h2 : (4 : ℝ) ≤ 0.01 * x := by linarith [show (400 : ℝ) ≤ 10 ^ (8 : ℕ) by norm_num]
    have htarget : (0.01 / Real.sqrt x) / (Real.sqrt x * Real.log x) = 0.01 / (x * Real.log x) := by
      field_simp [hx0.ne', hLx.ne', hsx.ne']
      nlinarith only [Real.sq_sqrt hx0.le]
    rw [htarget]
    rw [show 2 * ((Real.log x + 1) / (x ^ (2 : ℕ) * Real.log x ^ (2 : ℕ))) =
        (2 * (Real.log x + 1)) / (x ^ (2 : ℕ) * Real.log x ^ (2 : ℕ)) by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : 2 * (Real.log x + 1) * (x * Real.log x) ≤ 4 * x * Real.log x ^ 2 := by
      have := mul_le_mul_of_nonneg_right h1 (mul_nonneg hx0.le hLx.le)
      linarith
    have h4 : 4 * x * Real.log x ^ 2 ≤ 0.01 * (x ^ 2 * Real.log x ^ 2) := by
      have := mul_le_mul_of_nonneg_right h2 (mul_nonneg hx0.le (sq_nonneg (Real.log x)))
      linarith
    linarith
  have hAx_eq : (1 / 20 : ℝ) * Ax =
      ((1 / 20 : ℝ) * (1 + 1 / Real.log x)) / (Real.sqrt x * Real.log x) := by
    dsimp [Ax]
    field_simp [hsx.ne', hLx.ne']
  have hAb_eq : (1 / 20 : ℝ) * Ab =
      (1 / 20 : ℝ) * (1 / Real.sqrt b) * (1 / Real.log b + 1 / (Real.log b) ^ 2) := by
    dsimp [Ab]
    ring
  have hsum_eq :
      ((1 / 20 : ℝ) * (1 + 1 / Real.log x)) / (Real.sqrt x * Real.log x) +
        (2 / Real.sqrt x) / (Real.sqrt x * Real.log x) +
        (0.01 / Real.sqrt x) / (Real.sqrt x * Real.log x) =
      ((1 / 20 : ℝ) * (1 + 1 / Real.log x) + 2.01 / Real.sqrt x) / (Real.sqrt x * Real.log x) := by
    ring
  linarith only [hmain, htsum_re, hlog_bd, hker_bd, hAx_eq, hAb_eq, hsum_eq]

end LaplaceTail

-- ============================================================
-- 3. Exact odd/even decomposition of psi - theta
-- ============================================================

private noncomputable def oddTail (K : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ (Finset.Icc K ⌊Real.log t / Real.log 2⌋₊).filter Odd,
    Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ)))

private lemma card_Icc_odd_mul_two_le (K N : ℕ) (hK : 3 ≤ K) :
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
    rw [Nat.card_Icc]
    omega
  dsimp only [A, B] at hle hunion
  omega

private lemma psi_sub_theta_split {t : ℝ} (ht : 8 ≤ t) :
    Chebyshev.psi t - Chebyshev.theta t =
      Chebyshev.psi (Real.sqrt t) + Chebyshev.theta (t ^ (1 / 3 : ℝ)) + oddTail 5 t := by
  have ht0 : 0 < t := by linarith
  have ht2 : 2 ≤ t := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hst2 : 2 ≤ Real.sqrt t := by
    rw [Real.le_sqrt (by norm_num) ht0.le]
    linarith
  have hN3 : 3 ≤ ⌊Real.log t / Real.log 2⌋₊ := by
    rw [Nat.le_floor_iff (div_nonneg (Real.log_nonneg (by linarith)) hlog2.le)]
    rw [le_div_iff₀ hlog2]
    have h8 : (2 : ℝ) ^ (3 : ℕ) ≤ t := by linarith
    have hlog := Real.log_le_log (by positivity) h8
    rw [Real.log_pow] at hlog
    simpa [mul_comm] using hlog
  set N : ℕ := ⌊Real.log t / Real.log 2⌋₊
  set M : ℕ := ⌊Real.log (Real.sqrt t) / Real.log 2⌋₊
  have hM1 : 1 ≤ M := by
    rw [Nat.le_floor_iff (div_nonneg (Real.log_nonneg (by linarith)) hlog2.le),
      le_div_iff₀ hlog2]
    norm_num
    exact Real.log_le_log (by norm_num) hst2
  have hM_iff : ∀ m : ℕ, m ≤ M ↔ 2 * m ≤ N := by
    intro m
    have hdiv_nn : 0 ≤ Real.log t / Real.log 2 :=
      div_nonneg (Real.log_nonneg (by linarith)) hlog2.le
    have hdiv_s : Real.log (Real.sqrt t) / Real.log 2 = (Real.log t / Real.log 2) / 2 := by
      rw [Real.log_sqrt ht0.le]
      ring
    rw [Nat.le_floor_iff (by rw [hdiv_s]; positivity),
      Nat.le_floor_iff hdiv_nn, hdiv_s, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    push_cast
    constructor <;> intro h <;> linarith
  have hdiff : Chebyshev.psi t - Chebyshev.theta t =
      ∑ k ∈ Finset.Icc 2 N, Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ))) := by
    rw [Chebyshev.psi_eq_theta_add_sum_theta ht2]
    ring
  have hsplit_par : (∑ k ∈ Finset.Icc 2 N, Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ)))) =
      (∑ k ∈ (Finset.Icc 2 N).filter Even, Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ)))) +
        (∑ k ∈ (Finset.Icc 2 N).filter Odd, Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ)))) := by
    have hnot : (Finset.Icc 2 N).filter (fun k => ¬ Even k) = (Finset.Icc 2 N).filter Odd := by
      ext k
      simp [Nat.not_even_iff_odd]
    rw [← hnot, Finset.sum_filter_add_sum_filter_not]
  have heven : (∑ k ∈ (Finset.Icc 2 N).filter Even, Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ)))) =
      Chebyshev.psi (Real.sqrt t) := by
    have hpsi_s : Chebyshev.psi (Real.sqrt t) =
        ∑ m ∈ Finset.Icc 1 M, Chebyshev.theta ((Real.sqrt t) ^ ((1 : ℝ) / (m : ℝ))) := by
      rw [Chebyshev.psi_eq_theta_add_sum_theta hst2]
      have hIcc : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
        ext m
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp)]
      simp [M]
    rw [hpsi_s]
    symm
    refine Finset.sum_bij (fun m _ => 2 * m) ?_ ?_ ?_ ?_
    · intro m hm
      obtain ⟨hm1, hmM⟩ := Finset.mem_Icc.mp hm
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, (hM_iff m).mp hmM⟩, even_two_mul m⟩
    · intro a _ b _ hab
      omega
    · intro k hk
      obtain ⟨hkI, ⟨m, rfl⟩⟩ := Finset.mem_filter.mp hk
      obtain ⟨hk2, hkN⟩ := Finset.mem_Icc.mp hkI
      refine ⟨m, Finset.mem_Icc.mpr ⟨by omega, (hM_iff m).mpr (by omega)⟩, by omega⟩
    · intro m _
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le]
      congr 1
      push_cast
      ring
  have hodd : (∑ k ∈ (Finset.Icc 2 N).filter Odd, Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ)))) =
      Chebyshev.theta (t ^ (1 / 3 : ℝ)) + oddTail 5 t := by
    have hset : (Finset.Icc 2 N).filter Odd = insert 3 ((Finset.Icc 5 N).filter Odd) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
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
    have hnotmem : (3 : ℕ) ∉ (Finset.Icc 5 N).filter Odd := by simp
    rw [hset, Finset.sum_insert hnotmem]
    unfold oddTail
    simp [N]
  rw [hdiff, hsplit_par, heven, hodd]
  ring

private lemma oddTail_nonneg (K : ℕ) (t : ℝ) : 0 ≤ oddTail K t :=
  Finset.sum_nonneg fun _ _ => Chebyshev.theta_nonneg _

private lemma oddTail_5_le {t : ℝ} (ht : 2 ≤ t) :
    oddTail 5 t ≤ Real.log 4 * (t ^ (1 / 5 : ℝ) + t ^ (1 / 7 : ℝ) + t ^ (1 / 9 : ℝ) +
        t ^ (1 / 11 : ℝ)) + t ^ (1 / 13 : ℝ) * Real.log t := by
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    ring
  set N : ℕ := ⌊Real.log t / Real.log 2⌋₊
  have hNle : (N : ℝ) ≤ Real.log t / Real.log 2 :=
    Nat.floor_le (div_nonneg (Real.log_nonneg ht1) hlog2.le)
  have hsplit : (Finset.Icc 5 N).filter Odd =
      ((Finset.Icc 5 N).filter Odd).filter (fun k => k ≤ 11) ∪ (Finset.Icc 13 N).filter Odd := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]
    constructor
    · rintro ⟨⟨hk5, hkN⟩, hodd⟩
      by_cases h11 : k ≤ 11
      · exact Or.inl ⟨⟨⟨hk5, hkN⟩, hodd⟩, h11⟩
      · refine Or.inr ⟨⟨?_, hkN⟩, hodd⟩
        by_contra h13
        have : k = 12 := by omega
        subst this
        exact absurd hodd (by decide)
    · rintro (⟨⟨⟨hk5, hkN⟩, hodd⟩, _⟩ | ⟨⟨hk13, hkN⟩, hodd⟩)
      · exact ⟨⟨hk5, hkN⟩, hodd⟩
      · exact ⟨⟨by omega, hkN⟩, hodd⟩
  have hdisj : Disjoint (((Finset.Icc 5 N).filter Odd).filter (fun k => k ≤ 11))
      ((Finset.Icc 13 N).filter Odd) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have h1 := (Finset.mem_filter.mp hk1).2
    have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk2).1).1
    omega
  have hpart1 : (∑ k ∈ ((Finset.Icc 5 N).filter Odd).filter (fun k => k ≤ 11),
        Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ)))) ≤
      Real.log 4 * (t ^ (1 / 5 : ℝ) + t ^ (1 / 7 : ℝ) + t ^ (1 / 9 : ℝ) + t ^ (1 / 11 : ℝ)) := by
    have hsub : ((Finset.Icc 5 N).filter Odd).filter (fun k => k ≤ 11) ⊆ ({5, 7, 9, 11} : Finset ℕ) := by
      intro k hk
      obtain ⟨hk1, hk11⟩ := Finset.mem_filter.mp hk
      obtain ⟨hkI, hodd⟩ := Finset.mem_filter.mp hk1
      have hk5 := (Finset.mem_Icc.mp hkI).1
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnone
      have : k = 6 ∨ k = 8 ∨ k = 10 := by omega
      have hne : ¬ Odd k := by rcases this with h | h | h <;> rw [h] <;> decide
      exact absurd hodd hne
    calc (∑ k ∈ ((Finset.Icc 5 N).filter Odd).filter (fun k => k ≤ 11),
            Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ))))
        ≤ ∑ k ∈ ({5, 7, 9, 11} : Finset ℕ), Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Chebyshev.theta_nonneg _
      _ ≤ ∑ k ∈ ({5, 7, 9, 11} : Finset ℕ), Real.log 4 * t ^ ((1 : ℝ) / (k : ℝ)) :=
          Finset.sum_le_sum fun k _ => Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg ht0.le _)
      _ = Real.log 4 * (t ^ (1 / 5 : ℝ) + t ^ (1 / 7 : ℝ) + t ^ (1 / 9 : ℝ) + t ^ (1 / 11 : ℝ)) := by
          norm_num [Finset.sum_insert, Finset.sum_singleton]
          ring
  have hpart2 : (∑ k ∈ (Finset.Icc 13 N).filter Odd,
        Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ)))) ≤ t ^ (1 / 13 : ℝ) * Real.log t := by
    have hterm : ∀ k ∈ (Finset.Icc 13 N).filter Odd,
        Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ))) ≤ Real.log 4 * t ^ (1 / 13 : ℝ) := by
      intro k hk
      have hk13 : (13 : ℕ) ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
      have hk13r : (13 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk13
      have hexp : (1 : ℝ) / (k : ℝ) ≤ 1 / 13 :=
        one_div_le_one_div_of_le (by norm_num) hk13r
      calc Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ)))
          ≤ Real.log 4 * t ^ ((1 : ℝ) / (k : ℝ)) :=
            Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg ht0.le _)
        _ ≤ Real.log 4 * t ^ (1 / 13 : ℝ) := by
            gcongr
    have hcard : (((Finset.Icc 13 N).filter Odd).card : ℝ) ≤ Real.log t / (2 * Real.log 2) := by
      have hc := card_Icc_odd_mul_two_le 13 N (by decide)
      have hcr : (((Finset.Icc 13 N).filter Odd).card : ℝ) * 2 ≤ (N : ℝ) := by exact_mod_cast hc
      rw [le_div_iff₀ (by positivity)]
      calc (((Finset.Icc 13 N).filter Odd).card : ℝ) * (2 * Real.log 2)
          = ((((Finset.Icc 13 N).filter Odd).card : ℝ) * 2) * Real.log 2 := by ring
        _ ≤ (N : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_right hcr hlog2.le
        _ ≤ (Real.log t / Real.log 2) * Real.log 2 := mul_le_mul_of_nonneg_right hNle hlog2.le
        _ = Real.log t := div_mul_cancel₀ _ hlog2.ne'
    calc (∑ k ∈ (Finset.Icc 13 N).filter Odd, Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ))))
        ≤ ∑ _k ∈ (Finset.Icc 13 N).filter Odd, Real.log 4 * t ^ (1 / 13 : ℝ) :=
          Finset.sum_le_sum hterm
      _ = (((Finset.Icc 13 N).filter Odd).card : ℝ) * (Real.log 4 * t ^ (1 / 13 : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Real.log t / (2 * Real.log 2)) * (Real.log 4 * t ^ (1 / 13 : ℝ)) := by
          gcongr
      _ = t ^ (1 / 13 : ℝ) * Real.log t := by
          rw [hlog4]
          field_simp [hlog2.ne']
  unfold oddTail
  rw [hsplit, Finset.sum_union hdisj]
  exact add_le_add hpart1 hpart2

-- ============================================================
-- 4. Smooth & error integral bounds
-- ============================================================

private lemma g_nonneg {t : ℝ} (ht : 1 < t) : 0 ≤ g t := by
  have hl := Real.log_pos ht
  unfold g
  positivity

private lemma integral_sqrt_mul_g {x b : ℝ} (hx : (10 : ℝ) ^ (8 : ℕ) ≤ x) (hxb : x ≤ b) :
    -Real.sqrt x * w x + ∫ t in x..b, Real.sqrt t * g t ≤
      (1 - 2 / Real.log x + 8 / (Real.log x) ^ 2 - 48 / (Real.log x) ^ 3 +
        384 / (Real.log x) ^ 4) / (Real.sqrt x * Real.log x) := by
  have hx0 : 0 < x := by linarith [show (0 : ℝ) < 10 ^ (8 : ℕ) by positivity]
  have hx1 : 1 < x := by linarith [show (1 : ℝ) < 10 ^ (8 : ℕ) by norm_num]
  have hLx : 0 < Real.log x := Real.log_pos hx1
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  let F : ℝ → ℝ := fun t =>
    (Real.sqrt t)⁻¹ * (2 / Real.log t - 2 / (Real.log t) ^ 2 + 8 / (Real.log t) ^ 3 -
      48 / (Real.log t) ^ 4 + 384 / (Real.log t) ^ 5)
  let D : ℝ → ℝ := fun t =>
    (1 / (t * Real.sqrt t)) * (1 / Real.log t + 1 / (Real.log t) ^ 2 + 1920 / (Real.log t) ^ 6)
  have hderiv : ∀ t ∈ Set.uIcc x b, HasDerivAt F (-D t) t := by
    intro t ht
    rw [Set.uIcc_of_le hxb] at ht
    have ht0 : 0 < t := hx0.trans_le ht.1
    have ht1 : 1 < t := hx1.trans_le ht.1
    have hL : 0 < Real.log t := Real.log_pos ht1
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
    have h_inv_sq : HasDerivAt (fun y : ℝ => (Real.sqrt y)⁻¹) (-(1 / (2 * t * Real.sqrt t))) t := by
      have h1 := (Real.hasDerivAt_sqrt ht0.ne').inv hst.ne'
      convert h1 using 1
      field_simp [ht0.ne', hst.ne']
      nlinarith only [hsq]
    have hlog := Real.hasDerivAt_log ht0.ne'
    have hpow : ∀ n : ℕ, HasDerivAt (fun y : ℝ => (Real.log y) ^ n)
        ((n : ℝ) * (Real.log t) ^ (n - 1) * t⁻¹) t := fun n => hlog.pow n
    have hp1 : HasDerivAt (fun y : ℝ => (2 : ℝ) / Real.log y)
        (-(2 / (t * (Real.log t) ^ 2))) t := by
      convert (hasDerivAt_const t (2 : ℝ)).div hlog hL.ne' using 1
      field_simp [ht0.ne', hL.ne']
      ring
    have hp2 : HasDerivAt (fun y : ℝ => (2 : ℝ) / (Real.log y) ^ 2)
        (-(4 / (t * (Real.log t) ^ 3))) t := by
      convert (hasDerivAt_const t (2 : ℝ)).div (hpow 2) (pow_ne_zero 2 hL.ne') using 1
      field_simp [ht0.ne', hL.ne']
      ring
    have hp3 : HasDerivAt (fun y : ℝ => (8 : ℝ) / (Real.log y) ^ 3)
        (-(24 / (t * (Real.log t) ^ 4))) t := by
      convert (hasDerivAt_const t (8 : ℝ)).div (hpow 3) (pow_ne_zero 3 hL.ne') using 1
      field_simp [ht0.ne', hL.ne']
      ring
    have hp4 : HasDerivAt (fun y : ℝ => (48 : ℝ) / (Real.log y) ^ 4)
        (-(192 / (t * (Real.log t) ^ 5))) t := by
      convert (hasDerivAt_const t (48 : ℝ)).div (hpow 4) (pow_ne_zero 4 hL.ne') using 1
      field_simp [ht0.ne', hL.ne']
      ring
    have hp5 : HasDerivAt (fun y : ℝ => (384 : ℝ) / (Real.log y) ^ 5)
        (-(1920 / (t * (Real.log t) ^ 6))) t := by
      convert (hasDerivAt_const t (384 : ℝ)).div (hpow 5) (pow_ne_zero 5 hL.ne') using 1
      field_simp [ht0.ne', hL.ne']
      ring
    have hpoly := (((hp1.sub hp2).add hp3).sub hp4).add hp5
    convert h_inv_sq.mul hpoly using 1
    dsimp only [D]
    simp only [Pi.add_apply, Pi.sub_apply]
    field_simp [ht0.ne', hL.ne', hst.ne']
    ring
  have hDcont : ContinuousOn D (Set.uIcc x b) := by
    rw [Set.uIcc_of_le hxb]
    intro t ht
    have ht0 : 0 < t := hx0.trans_le ht.1
    have hL : 0 < Real.log t := Real.log_pos (hx1.trans_le ht.1)
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    have hl := Real.continuousAt_log ht0.ne'
    have hs := (Real.continuous_sqrt.continuousAt (x := t))
    dsimp only [D]
    exact ((continuousAt_const.div (continuousAt_id.mul hs) (mul_ne_zero ht0.ne' hst.ne')).mul
      (((continuousAt_const.div hl hL.ne').add
        (continuousAt_const.div (hl.pow 2) (pow_ne_zero 2 hL.ne'))).add
        (continuousAt_const.div (hl.pow 6) (pow_ne_zero 6 hL.ne')))).continuousWithinAt
  have hDint : IntervalIntegrable D volume x b := hDcont.intervalIntegrable
  have hftc : (∫ t in x..b, D t) = F x - F b := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hDint.neg
    rw [intervalIntegral.integral_neg] at h
    linarith only [h]
  have hscont : ContinuousOn (fun t => Real.sqrt t * g t) (Set.uIcc x b) := by
    rw [Set.uIcc_of_le hxb]
    exact Real.continuous_sqrt.continuousOn.mul
      (GoldbachMertensSum.g_continuousOn (by linarith : 2 ≤ x))
  have hmono : (∫ t in x..b, Real.sqrt t * g t) ≤ ∫ t in x..b, D t := by
    apply intervalIntegral.integral_mono_on hxb hscont.intervalIntegrable hDint
    intro t ht
    have ht0 : 0 < t := hx0.trans_le ht.1
    have hL : 0 < Real.log t := Real.log_pos (hx1.trans_le ht.1)
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
    have hrew : Real.sqrt t * g t =
        (1 / (t * Real.sqrt t)) * (1 / Real.log t + 1 / (Real.log t) ^ 2) := by
      unfold g
      field_simp [ht0.ne', hL.ne', hst.ne']
      nlinarith only [hsq]
    rw [hrew]
    dsimp only [D]
    have hextra : 0 ≤ (1 / (t * Real.sqrt t)) * (1920 / (Real.log t) ^ 6) := by positivity
    linarith only [hextra]
  have hFb : 0 ≤ F b := by
    have hb0 : 0 < b := hx0.trans_le hxb
    have hLb : 18 ≤ Real.log b := by
      have h1 : Real.log ((10 : ℝ) ^ (8 : ℕ)) ≤ Real.log b :=
        Real.log_le_log (by positivity) (hx.trans hxb)
      rw [Real.log_pow] at h1
      norm_num only [Nat.cast_ofNat] at h1
      linarith only [h1, log_ten_bounds.1]
    have hLb0 : 0 < Real.log b := by linarith
    dsimp only [F]
    refine mul_nonneg (by positivity) ?_
    have hnum : 0 ≤ 2 * (Real.log b) ^ 4 - 2 * (Real.log b) ^ 3 + 8 * (Real.log b) ^ 2 -
        48 * Real.log b + 384 := by
      nlinarith [sq_nonneg (Real.log b), pow_pos hLb0 3]
    have hrw : 2 / Real.log b - 2 / (Real.log b) ^ 2 + 8 / (Real.log b) ^ 3 -
        48 / (Real.log b) ^ 4 + 384 / (Real.log b) ^ 5 =
        (2 * (Real.log b) ^ 4 - 2 * (Real.log b) ^ 3 + 8 * (Real.log b) ^ 2 -
          48 * Real.log b + 384) / (Real.log b) ^ 5 := by
      field_simp [hLb0.ne']
    rw [hrw]
    exact div_nonneg hnum (by positivity)
  have hFx : -Real.sqrt x * w x + F x =
      (1 - 2 / Real.log x + 8 / (Real.log x) ^ 2 - 48 / (Real.log x) ^ 3 +
        384 / (Real.log x) ^ 4) / (Real.sqrt x * Real.log x) := by
    dsimp only [F]
    unfold w
    field_simp [hx0.ne', hLx.ne', hsx.ne']
    rw [Real.sq_sqrt hx0.le]
    ring
  linarith only [hmono, hftc, hFb, hFx]

private lemma integral_rpow_mul_g {x b r : ℝ} (hx : 2 ≤ x) (hxb : x ≤ b)
    (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ t in x..b, t ^ r * g t ≤ (1 / (1 - r)) / (x ^ (1 - r) * Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have ha0 : 0 < 1 - r := by linarith
  let H : ℝ → ℝ := fun t => (1 / (1 - r)) * (t ^ (r - 1) / Real.log t)
  let D : ℝ → ℝ := fun t =>
    t ^ (r - 2) * (1 / Real.log t + (1 / (1 - r)) / (Real.log t) ^ 2)
  have hderiv : ∀ t ∈ Set.uIcc x b, HasDerivAt H (-D t) t := by
    intro t ht
    rw [Set.uIcc_of_le hxb] at ht
    have ht0 : 0 < t := hx0.trans_le ht.1
    have hL : 0 < Real.log t := Real.log_pos (hx1.trans_le ht.1)
    have h1 : HasDerivAt (fun y : ℝ => y ^ (r - 1)) ((r - 1) * t ^ ((r - 1) - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht0.ne')
    have h2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0.ne'
    have hq := (h1.div h2 hL.ne').const_mul (1 / (1 - r))
    convert hq using 1
    dsimp only [D]
    have hexp1 : (r - 1 : ℝ) - 1 = r - 2 := by ring
    have hexp2 : t ^ (r - 1) * t⁻¹ = t ^ (r - 2) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht0]
      exact congrArg (t ^ ·) hexp1
    rw [hexp1, hexp2]
    field_simp [ha0.ne', hL.ne']
    ring
  have hDcont : ContinuousOn D (Set.uIcc x b) := by
    rw [Set.uIcc_of_le hxb]
    intro t ht
    have ht0 : 0 < t := hx0.trans_le ht.1
    have hL : 0 < Real.log t := Real.log_pos (hx1.trans_le ht.1)
    have hl := Real.continuousAt_log ht0.ne'
    have hp := Real.continuousAt_rpow_const t (r - 2) (Or.inl ht0.ne')
    dsimp only [D]
    exact (hp.mul ((continuousAt_const.div hl hL.ne').add
      (continuousAt_const.div (hl.pow 2) (pow_ne_zero 2 hL.ne')))).continuousWithinAt
  have hDint : IntervalIntegrable D volume x b := hDcont.intervalIntegrable
  have hftc : (∫ t in x..b, D t) = H x - H b := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hDint.neg
    rw [intervalIntegral.integral_neg] at h
    linarith only [h]
  have hfcont : ContinuousOn (fun t => t ^ r * g t) (Set.uIcc x b) := by
    rw [Set.uIcc_of_le hxb]
    have hp : ContinuousOn (fun t : ℝ => t ^ r) (Set.Icc x b) := fun t ht =>
      (Real.continuousAt_rpow_const t r (Or.inl (hx0.trans_le ht.1).ne')).continuousWithinAt
    exact hp.mul (GoldbachMertensSum.g_continuousOn hx)
  have hmono : (∫ t in x..b, t ^ r * g t) ≤ ∫ t in x..b, D t := by
    apply intervalIntegral.integral_mono_on hxb hfcont.intervalIntegrable hDint
    intro t ht
    have ht0 : 0 < t := hx0.trans_le ht.1
    have hL : 0 < Real.log t := Real.log_pos (hx1.trans_le ht.1)
    have hrw : t ^ r * g t = t ^ (r - 2) * (1 / Real.log t + 1 / (Real.log t) ^ 2) := by
      unfold g
      have hp : t ^ r / t ^ (2 : ℕ) = t ^ (r - 2) := by
        rw [← Real.rpow_natCast t 2, ← Real.rpow_sub ht0]
        norm_num
      calc t ^ r * ((Real.log t + 1) / (t ^ (2 : ℕ) * Real.log t ^ (2 : ℕ)))
          = (t ^ r / t ^ (2 : ℕ)) * ((Real.log t + 1) / Real.log t ^ (2 : ℕ)) := by ring
        _ = t ^ (r - 2) * (1 / Real.log t + 1 / (Real.log t) ^ 2) := by
            rw [hp]
            congr 1
            field_simp [hL.ne']
    rw [hrw]
    dsimp only [D]
    have h1le : (1 : ℝ) ≤ 1 / (1 - r) := (one_le_div ha0).mpr (by linarith)
    gcongr
  have hHb : 0 ≤ H b := by
    have hb0 : 0 < b := hx0.trans_le hxb
    have hLb : 0 < Real.log b := Real.log_pos (hx1.trans_le hxb)
    dsimp only [H]
    positivity
  have hHx : H x = (1 / (1 - r)) / (x ^ (1 - r) * Real.log x) := by
    dsimp only [H]
    have hneg : x ^ (r - 1) = (x ^ (1 - r))⁻¹ := by
      rw [show r - 1 = -(1 - r) by ring, Real.rpow_neg hx0.le]
    rw [hneg]
    ring
  linarith only [hmono, hftc, hHb, hHx]

private lemma integral_rpow_mul_log_mul_g {x b r : ℝ} (hx : 2 ≤ x) (hxb : x ≤ b)
    (hr1 : r < 1) :
    ∫ t in x..b, (t ^ r * Real.log t) * g t ≤
      (1 + 1 / Real.log x) * (1 / (1 - r)) / x ^ (1 - r) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hLx : 0 < Real.log x := Real.log_pos hx1
  have ha0 : 0 < 1 - r := by linarith
  have hzero : (0 : ℝ) ∉ Set.uIcc x b := by
    rw [Set.uIcc_of_le hxb]
    exact fun h => hx0.not_ge h.1
  let c : ℝ := 1 + 1 / Real.log x
  have hfc : ContinuousOn (fun t : ℝ => (t ^ r * Real.log t) * g t) (Set.uIcc x b) := by
    rw [Set.uIcc_of_le hxb]
    have hp : ContinuousOn (fun t : ℝ => t ^ r * Real.log t) (Set.Icc x b) := fun t ht =>
      ((Real.continuousAt_rpow_const t r (Or.inl (hx0.trans_le ht.1).ne')).mul
        (Real.continuousAt_log (hx0.trans_le ht.1).ne')).continuousWithinAt
    exact hp.mul (GoldbachMertensSum.g_continuousOn hx)
  have hgi : IntervalIntegrable (fun t : ℝ => c * t ^ (r - 2)) volume x b :=
    (intervalIntegral.intervalIntegrable_rpow (Or.inr hzero)).const_mul c
  have hmono : (∫ t in x..b, (t ^ r * Real.log t) * g t) ≤ ∫ t in x..b, c * t ^ (r - 2) := by
    apply intervalIntegral.integral_mono_on hxb hfc.intervalIntegrable hgi
    intro t ht
    have ht0 : 0 < t := hx0.trans_le ht.1
    have hLt : 0 < Real.log t := Real.log_pos (hx1.trans_le ht.1)
    have hLle : Real.log x ≤ Real.log t := Real.log_le_log hx0 ht.1
    have hp : t ^ r / t ^ (2 : ℕ) = t ^ (r - 2) := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_sub ht0]
      norm_num
    have hrw : (t ^ r * Real.log t) * g t = (1 + 1 / Real.log t) * t ^ (r - 2) := by
      unfold g
      calc (t ^ r * Real.log t) * ((Real.log t + 1) / (t ^ (2 : ℕ) * Real.log t ^ (2 : ℕ)))
          = ((Real.log t + 1) / Real.log t) * (t ^ r / t ^ (2 : ℕ)) := by
            field_simp [ht0.ne', hLt.ne']
        _ = (1 + 1 / Real.log t) * t ^ (r - 2) := by
            rw [hp]
            congr 1
            field_simp [hLt.ne']
    rw [hrw]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht0.le _)
    dsimp only [c]
    have hinv : 1 / Real.log t ≤ 1 / Real.log x := one_div_le_one_div_of_le hLx hLle
    linarith only [hinv]
  have hval : (∫ t in x..b, c * t ^ (r - 2)) ≤ c * (1 / (1 - r)) / x ^ (1 - r) := by
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inr ⟨by linarith, hzero⟩),
      show r - 2 + 1 = -(1 - r) by ring,
      Real.rpow_neg (hx0.trans_le hxb).le, Real.rpow_neg hx0.le]
    have hb0 : 0 ≤ b := (hx0.trans_le hxb).le
    have hbnn : 0 ≤ (b ^ (1 - r))⁻¹ := inv_nonneg.mpr (Real.rpow_nonneg hb0 _)
    have hnn : 0 ≤ c := by dsimp [c]; positivity
    have hstep : ((b ^ (1 - r))⁻¹ - (x ^ (1 - r))⁻¹) / -(1 - r) ≤
        (1 / (1 - r)) / x ^ (1 - r) := by
      rw [show ((b ^ (1 - r))⁻¹ - (x ^ (1 - r))⁻¹) / -(1 - r) =
          (1 / (1 - r)) / x ^ (1 - r) - (1 / (1 - r)) * (b ^ (1 - r))⁻¹ by
        field_simp [ha0.ne']
        ring]
      have hterm : 0 ≤ (1 / (1 - r)) * (b ^ (1 - r))⁻¹ := by positivity
      linarith only [hterm]
    calc c * (((b ^ (1 - r))⁻¹ - (x ^ (1 - r))⁻¹) / -(1 - r))
        ≤ c * ((1 / (1 - r)) / x ^ (1 - r)) := mul_le_mul_of_nonneg_left hstep hnn
      _ = c * (1 / (1 - r)) / x ^ (1 - r) := by ring
  exact hmono.trans hval

private lemma integral_log_add_one_div_rpow {x b : ℝ} (hx : 2 ≤ x) (hxb : x ≤ b) :
    ∫ t in x..b, (Real.log t + 1) / t ^ (11 / 6 : ℝ) ≤
      (6 / 5 : ℝ) * (Real.log x + 11 / 5) / x ^ (5 / 6 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  let J : ℝ → ℝ := fun t => (6 / 5 : ℝ) * (Real.log t + 11 / 5) * t ^ (-(5 / 6 : ℝ))
  let D : ℝ → ℝ := fun t => (Real.log t + 1) / t ^ (11 / 6 : ℝ)
  have hderiv : ∀ t ∈ Set.uIcc x b, HasDerivAt J (-D t) t := by
    intro t ht
    rw [Set.uIcc_of_le hxb] at ht
    have ht0 : 0 < t := hx0.trans_le ht.1
    have h1 : HasDerivAt (fun y : ℝ => (6 / 5 : ℝ) * (Real.log y + 11 / 5))
        ((6 / 5 : ℝ) * t⁻¹) t :=
      ((Real.hasDerivAt_log ht0.ne').add_const _).const_mul _
    have h2 : HasDerivAt (fun y : ℝ => y ^ (-(5 / 6 : ℝ)))
        ((-(5 / 6 : ℝ)) * t ^ (-(5 / 6 : ℝ) - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht0.ne')
    convert h1.mul h2 using 1
    dsimp only [D]
    have he1 : (-(5 / 6 : ℝ)) - 1 = -(11 / 6 : ℝ) := by norm_num
    have he2 : t⁻¹ * t ^ (-(5 / 6 : ℝ)) = t ^ (-(11 / 6 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht0]
      congr 1
      norm_num
    have he3 : (t ^ (11 / 6 : ℝ))⁻¹ = t ^ (-(11 / 6 : ℝ)) := (Real.rpow_neg ht0.le _).symm
    rw [he1, div_eq_mul_inv, he3]
    symm
    calc (6 / 5 : ℝ) * t⁻¹ * t ^ (-(5 / 6 : ℝ)) +
          (6 / 5 : ℝ) * (Real.log t + 11 / 5) * (-(5 / 6 : ℝ) * t ^ (-(11 / 6 : ℝ)))
        = (6 / 5 : ℝ) * (t⁻¹ * t ^ (-(5 / 6 : ℝ))) -
            (Real.log t + 11 / 5) * t ^ (-(11 / 6 : ℝ)) := by ring
      _ = (6 / 5 : ℝ) * t ^ (-(11 / 6 : ℝ)) - (Real.log t + 11 / 5) * t ^ (-(11 / 6 : ℝ)) := by
            rw [he2]
      _ = -((Real.log t + 1) * t ^ (-(11 / 6 : ℝ))) := by ring
  have hDcont : ContinuousOn D (Set.uIcc x b) := by
    rw [Set.uIcc_of_le hxb]
    intro t ht
    have ht0 : 0 < t := hx0.trans_le ht.1
    dsimp only [D]
    exact (((Real.continuousAt_log ht0.ne').add_const 1).div
      (Real.continuousAt_rpow_const t (11 / 6 : ℝ) (Or.inl ht0.ne'))
      (Real.rpow_pos_of_pos ht0 _).ne').continuousWithinAt
  have hftc : (∫ t in x..b, D t) = J x - J b := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hDcont.intervalIntegrable.neg
    rw [intervalIntegral.integral_neg] at h
    linarith only [h]
  have hJb : 0 ≤ J b := by
    have hb0 : 0 < b := hx0.trans_le hxb
    have hLb : 0 < Real.log b := Real.log_pos (hx1.trans_le hxb)
    dsimp only [J]
    positivity
  have hJx : J x = (6 / 5 : ℝ) * (Real.log x + 11 / 5) / x ^ (5 / 6 : ℝ) := by
    dsimp only [J]
    rw [Real.rpow_neg hx0.le]
    ring
  change (∫ t in x..b, D t) ≤ _
  linarith only [hftc, hJb, hJx]

private lemma integrable_mono_mul_g {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Ici 0))
    {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => f t * g t) volume a b := by
  have hGc := GoldbachMertensSum.g_continuousOn (b := b) ha
  rw [← Set.uIcc_of_le hab] at hGc
  have hmono : MonotoneOn f (Set.uIcc a b) := hf.mono (by
    rw [Set.uIcc_of_le hab]
    intro t ht
    exact (by linarith : (0 : ℝ) ≤ a).trans ht.1)
  exact hmono.intervalIntegrable.mul_continuousOn hGc

private lemma psi_sqrt_part_bound {x b : ℝ} (hxlo : (10 : ℝ) ^ (8 : ℕ) ≤ x)
    (hxhi : x ≤ (10 : ℝ) ^ (12 : ℕ)) (hb : (10 : ℝ) ^ (16 : ℕ) ≤ b) :
    -Chebyshev.psi (Real.sqrt x) * w x + ∫ t in x..b, Chebyshev.psi (Real.sqrt t) * g t ≤
      ((1 - 2 / Real.log x + 8 / (Real.log x) ^ 2 - 48 / (Real.log x) ^ 3 +
          384 / (Real.log x) ^ 4) +
        (0.94 + 0.94 * (4 / 3 : ℝ)) / x ^ (1 / 4 : ℝ) + 0.0008) /
        (Real.sqrt x * Real.log x) := by
  let M : ℝ := (10 : ℝ) ^ (16 : ℕ)
  have hx0 : 0 < x := by linarith [show (0 : ℝ) < 10 ^ (8 : ℕ) by positivity]
  have hx1 : 1 < x := by linarith [show (1 : ℝ) < 10 ^ (8 : ℕ) by norm_num]
  have hx2 : 2 ≤ x := by linarith [show (2 : ℝ) ≤ 10 ^ (8 : ℕ) by norm_num]
  have hxM : x ≤ M := hxhi.trans (by dsimp [M]; norm_num)
  have hxb : x ≤ b := hxM.trans hb
  have hLx : 0 < Real.log x := Real.log_pos hx1
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hpsi_mono_sqrt : MonotoneOn (fun t => Chebyshev.psi (Real.sqrt t)) (Set.Ici 0) :=
    fun _ _ _ _ h => Chebyshev.psi_mono (Real.sqrt_le_sqrt h)
  have hsqrt_mono : MonotoneOn Real.sqrt (Set.Ici 0) := fun _ _ _ _ h => Real.sqrt_le_sqrt h
  have hI1 : IntervalIntegrable (fun t => Chebyshev.psi (Real.sqrt t) * g t) volume x b :=
    integrable_mono_mul_g hpsi_mono_sqrt hx2 hxb
  have hI2 : IntervalIntegrable (fun t => Real.sqrt t * g t) volume x b :=
    integrable_mono_mul_g hsqrt_mono hx2 hxb
  have hIsub : IntervalIntegrable (fun t => (Chebyshev.psi (Real.sqrt t) - Real.sqrt t) * g t) volume x b := by
    simpa only [sub_mul] using hI1.sub hI2
  have hsplit_int : (∫ t in x..b, Chebyshev.psi (Real.sqrt t) * g t) =
      (∫ t in x..b, Real.sqrt t * g t) +
        ∫ t in x..b, (Chebyshev.psi (Real.sqrt t) - Real.sqrt t) * g t := by
    rw [← intervalIntegral.integral_add hI2 hIsub]
    refine intervalIntegral.integral_congr fun t _ => by ring
  have hsmooth := integral_sqrt_mul_g hxlo hxb
  have hend : -(Chebyshev.psi (Real.sqrt x) - Real.sqrt x) * w x ≤
      (0.94 / x ^ (1 / 4 : ℝ)) / (Real.sqrt x * Real.log x) := by
    have hs_lo : (10000 : ℝ) ≤ Real.sqrt x :=
      (Real.le_sqrt (by norm_num) hx0.le).mpr (by linarith [show (10000 : ℝ) ^ 2 = 10 ^ (8 : ℕ) by norm_num])
    have hs_hi : Real.sqrt x ≤ (100005648 : ℝ) :=
      (Real.sqrt_le_left (by norm_num)).mpr (hxhi.trans (by norm_num))
    have hlr := PsiFinite.GoldbachChebyshev.lowerRange (Real.sqrt x) (by simpa using hs_lo) (by simpa using hs_hi)
    have h47 : ((47 : ℕ) : ℝ) / ((50 : ℕ) : ℝ) = 0.94 := by norm_num
    rw [h47] at hlr
    have hlo_err := (abs_le.mp hlr).1
    have hss : Real.sqrt (Real.sqrt x) = x ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
      norm_num
    have hmul : -(Chebyshev.psi (Real.sqrt x) - Real.sqrt x) * w x ≤
        (0.94 * x ^ (1 / 4 : ℝ)) * w x := by
      refine mul_le_mul_of_nonneg_right ?_ (by unfold w; positivity)
      rw [← hss]
      linarith only [hlo_err]
    refine hmul.trans_eq ?_
    unfold w
    have hq : x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = Real.sqrt x := by
      rw [← Real.rpow_add hx0, Real.sqrt_eq_rpow]
      norm_num
    have hqpos : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx0 _
    field_simp [hx0.ne', hLx.ne', hsx.ne', hqpos.ne']
    nlinarith only [Real.sq_sqrt hx0.le, hq]
  have hM2 : 2 ≤ M := by dsimp [M]; norm_num
  have hIerr1 : IntervalIntegrable (fun t => (Chebyshev.psi (Real.sqrt t) - Real.sqrt t) * g t) volume x M := by
    simpa only [sub_mul] using
      (integrable_mono_mul_g hpsi_mono_sqrt hx2 hxM).sub (integrable_mono_mul_g hsqrt_mono hx2 hxM)
  have hIerr2 : IntervalIntegrable (fun t => (Chebyshev.psi (Real.sqrt t) - Real.sqrt t) * g t) volume M b := by
    simpa only [sub_mul] using
      (integrable_mono_mul_g hpsi_mono_sqrt hM2 hb).sub (integrable_mono_mul_g hsqrt_mono hM2 hb)
  have hsplit_err : (∫ t in x..b, (Chebyshev.psi (Real.sqrt t) - Real.sqrt t) * g t) =
      (∫ t in x..M, (Chebyshev.psi (Real.sqrt t) - Real.sqrt t) * g t) +
        ∫ t in M..b, (Chebyshev.psi (Real.sqrt t) - Real.sqrt t) * g t :=
    (intervalIntegral.integral_add_adjacent_intervals hIerr1 hIerr2).symm
  have herr_low : (∫ t in x..M, (Chebyshev.psi (Real.sqrt t) - Real.sqrt t) * g t) ≤
      (0.94 * (4 / 3 : ℝ) / x ^ (1 / 4 : ℝ)) / (Real.sqrt x * Real.log x) := by
    have hdom_c : ContinuousOn (fun t : ℝ => 0.94 * (t ^ (1 / 4 : ℝ) * g t)) (Set.uIcc x M) := by
      rw [Set.uIcc_of_le hxM]
      refine continuousOn_const.mul (ContinuousOn.mul ?_ (GoldbachMertensSum.g_continuousOn hx2))
      intro t ht
      exact (Real.continuousAt_rpow_const t (1 / 4 : ℝ) (Or.inl (hx0.trans_le ht.1).ne')).continuousWithinAt
    have hle_int : (∫ t in x..M, (Chebyshev.psi (Real.sqrt t) - Real.sqrt t) * g t) ≤
        ∫ t in x..M, 0.94 * (t ^ (1 / 4 : ℝ) * g t) := by
      apply intervalIntegral.integral_mono_on hxM hIerr1 hdom_c.intervalIntegrable
      intro t ht
      have ht0 : 0 < t := hx0.trans_le ht.1
      have hs_lo : (10000 : ℝ) ≤ Real.sqrt t :=
        (Real.le_sqrt (by norm_num) ht0.le).mpr ((show (10000 : ℝ) ^ 2 ≤ 10 ^ (8 : ℕ) by norm_num).trans (hxlo.trans ht.1))
      have hs_hi : Real.sqrt t ≤ (100005648 : ℝ) :=
        (Real.sqrt_le_left (by norm_num)).mpr (ht.2.trans (by dsimp [M]; norm_num))
      have hlr := PsiFinite.GoldbachChebyshev.lowerRange (Real.sqrt t) (by simpa using hs_lo) (by simpa using hs_hi)
      have h47 : ((47 : ℕ) : ℝ) / ((50 : ℕ) : ℝ) = 0.94 := by norm_num
      rw [h47] at hlr
      have hss : Real.sqrt (Real.sqrt t) = t ^ (1 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le]
        norm_num
      have hup : Chebyshev.psi (Real.sqrt t) - Real.sqrt t ≤ 0.94 * t ^ (1 / 4 : ℝ) := by
        rw [← hss]
        exact (abs_le.mp hlr).2
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hup (g_nonneg (hx1.trans_le ht.1))
    have hbound := integral_rpow_mul_g hx2 hxM (r := 1 / 4) (by norm_num) (by norm_num)
    rw [intervalIntegral.integral_const_mul] at hle_int
    calc (∫ t in x..M, (Chebyshev.psi (Real.sqrt t) - Real.sqrt t) * g t)
        ≤ 0.94 * ((1 / (1 - (1 / 4 : ℝ))) / (x ^ (1 - (1 / 4 : ℝ)) * Real.log x)) :=
          hle_int.trans (mul_le_mul_of_nonneg_left hbound (by norm_num))
      _ = (0.94 * (4 / 3 : ℝ) / x ^ (1 / 4 : ℝ)) / (Real.sqrt x * Real.log x) := by
          have hexp : x ^ (1 - (1 / 4 : ℝ)) = Real.sqrt x * x ^ (1 / 4 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0]
            congr 1
            norm_num
          rw [hexp]
          have hqpos : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx0 _
          field_simp [hsx.ne', hLx.ne', hqpos.ne']
          ring
  have herr_high : (∫ t in M..b, (Chebyshev.psi (Real.sqrt t) - Real.sqrt t) * g t) ≤
      0.0008 / (Real.sqrt x * Real.log x) := by
    have hM0 : 0 < M := by dsimp [M]; positivity
    have hzero : (0 : ℝ) ∉ Set.uIcc M b := by
      rw [Set.uIcc_of_le hb]
      exact fun h => hM0.not_ge h.1
    have hgi : IntervalIntegrable (fun t : ℝ => (1 / 6 : ℝ) * t ^ (-(13 / 8 : ℝ))) volume M b :=
      (intervalIntegral.intervalIntegrable_rpow (Or.inr hzero)).const_mul _
    have hle_int : (∫ t in M..b, (Chebyshev.psi (Real.sqrt t) - Real.sqrt t) * g t) ≤
        ∫ t in M..b, (1 / 6 : ℝ) * t ^ (-(13 / 8 : ℝ)) := by
      apply intervalIntegral.integral_mono_on hb hIerr2 hgi
      intro t ht
      have htM : M ≤ t := ht.1
      have ht0 : 0 < t := hM0.trans_le htM
      have ht1 : 1 < t := (by dsimp [M]; norm_num : (1 : ℝ) < M).trans_le htM
      have hLt : 0 < Real.log t := Real.log_pos ht1
      have hst73 : (73.2 : ℝ) ≤ Real.sqrt t :=
        (Real.le_sqrt (by norm_num) ht0.le).mpr ((by dsimp [M]; norm_num : (73.2 : ℝ) ^ 2 ≤ M).trans htM)
      have hsch := (abs_le.mp (schoenfeld_psi_all hst73)).2
      have hss : Real.sqrt (Real.sqrt t) = t ^ (1 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le]
        norm_num
      have hlogs : Real.log (Real.sqrt t) = Real.log t / 2 := Real.log_sqrt ht0.le
      rw [hss, hlogs] at hsch
      have hlog1 : 1 ≤ Real.log t := (Real.le_log_iff_exp_le ht0).mpr
        (Real.exp_one_lt_d9.le.trans ((by dsimp [M]; norm_num : (2.7182818286 : ℝ) ≤ M).trans htM))
      have hlog_rpow : Real.log t ≤ 8 * t ^ (1 / 8 : ℝ) := by
        have he := Real.add_one_le_exp (Real.log t / 8)
        rw [Real.rpow_def_of_pos ht0, mul_one_div]
        linarith only [he]
      have hmul : (Chebyshev.psi (Real.sqrt t) - Real.sqrt t) * g t ≤
          (t ^ (1 / 4 : ℝ) * (Real.log t / 2) ^ 2 / (8 * Real.pi)) * g t :=
        mul_le_mul_of_nonneg_right hsch (g_nonneg ht1)
      have hsimp : (t ^ (1 / 4 : ℝ) * (Real.log t / 2) ^ 2 / (8 * Real.pi)) * g t =
          (Real.log t + 1) / (32 * Real.pi) * t ^ (-(7 / 4 : ℝ)) := by
        unfold g
        have hp : t ^ (1 / 4 : ℝ) / t ^ (2 : ℕ) = t ^ (-(7 / 4 : ℝ)) := by
          rw [← Real.rpow_natCast t 2, ← Real.rpow_sub ht0]
          congr 1
          norm_num
        calc (t ^ (1 / 4 : ℝ) * (Real.log t / 2) ^ 2 / (8 * Real.pi)) *
              ((Real.log t + 1) / (t ^ (2 : ℕ) * Real.log t ^ (2 : ℕ)))
            = ((Real.log t + 1) / (32 * Real.pi)) * (t ^ (1 / 4 : ℝ) / t ^ (2 : ℕ)) := by
              field_simp [ht0.ne', hLt.ne', Real.pi_ne_zero]
              ring
          _ = (Real.log t + 1) / (32 * Real.pi) * t ^ (-(7 / 4 : ℝ)) := by rw [hp]
      rw [hsimp] at hmul
      refine hmul.trans ?_
      have hnum : (Real.log t + 1) / (32 * Real.pi) ≤ (1 / 6 : ℝ) * t ^ (1 / 8 : ℝ) := by
        have h1 : Real.log t + 1 ≤ 16 * t ^ (1 / 8 : ℝ) := by linarith only [hlog1, hlog_rpow]
        have h2 : (96 : ℝ) ≤ 32 * Real.pi := by linarith only [Real.pi_gt_three]
        calc (Real.log t + 1) / (32 * Real.pi)
            ≤ (16 * t ^ (1 / 8 : ℝ)) / (32 * Real.pi) :=
              div_le_div_of_nonneg_right h1 (by positivity)
          _ ≤ (16 * t ^ (1 / 8 : ℝ)) / 96 :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) h2
          _ = (1 / 6 : ℝ) * t ^ (1 / 8 : ℝ) := by ring
      calc (Real.log t + 1) / (32 * Real.pi) * t ^ (-(7 / 4 : ℝ))
          ≤ ((1 / 6 : ℝ) * t ^ (1 / 8 : ℝ)) * t ^ (-(7 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_right hnum (Real.rpow_nonneg ht0.le _)
        _ = (1 / 6 : ℝ) * t ^ (-(13 / 8 : ℝ)) := by
            rw [mul_assoc, ← Real.rpow_add ht0]
            congr 2
            norm_num
    have hint_val : (∫ t in M..b, (1 / 6 : ℝ) * t ^ (-(13 / 8 : ℝ))) ≤ (4 / 15 : ℝ) * (10 : ℝ) ^ (-(10 : ℤ)) := by
      rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inr ⟨by norm_num, hzero⟩),
        show -(13 / 8 : ℝ) + 1 = -(5 / 8 : ℝ) by norm_num]
      have hbnn : 0 ≤ b ^ (-(5 / 8 : ℝ)) := Real.rpow_nonneg (hM0.trans_le hb).le _
      have hMpow : M ^ (-(5 / 8 : ℝ)) = (10 : ℝ) ^ (-(10 : ℤ)) := by
        dsimp [M]
        rw [← Real.rpow_natCast (10 : ℝ) 16, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10),
          ← Real.rpow_intCast (10 : ℝ) (-10)]
        congr 1
        norm_num
      rw [hMpow]
      have hstep : (b ^ (-(5 / 8 : ℝ)) - (10 : ℝ) ^ (-(10 : ℤ))) / -(5 / 8 : ℝ) ≤
          (8 / 5 : ℝ) * (10 : ℝ) ^ (-(10 : ℤ)) := by
        linarith only [hbnn]
      calc (1 / 6 : ℝ) * ((b ^ (-(5 / 8 : ℝ)) - (10 : ℝ) ^ (-(10 : ℤ))) / -(5 / 8 : ℝ))
          ≤ (1 / 6 : ℝ) * ((8 / 5 : ℝ) * (10 : ℝ) ^ (-(10 : ℤ))) :=
            mul_le_mul_of_nonneg_left hstep (by norm_num)
        _ = (4 / 15 : ℝ) * (10 : ℝ) ^ (-(10 : ℤ)) := by ring
    refine (hle_int.trans hint_val).trans ?_
    rw [le_div_iff₀ (mul_pos hsx hLx)]
    have hsx_hi : Real.sqrt x ≤ 1000000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (hxhi.trans (by norm_num))
    have hLx_hi : Real.log x ≤ 28 := by
      have h := Real.log_le_log hx0 hxhi
      rw [Real.log_pow] at h
      norm_num only [Nat.cast_ofNat] at h
      linarith only [h, log_ten_bounds.2]
    have hprod : Real.sqrt x * Real.log x ≤ 1000000 * 28 :=
      mul_le_mul hsx_hi hLx_hi hLx.le (by norm_num)
    have hval1 : (4 / 15 : ℝ) * (10 : ℝ) ^ (-(10 : ℤ)) * (1000000 * 28) ≤ 0.0008 := by norm_num
    calc (4 / 15 : ℝ) * (10 : ℝ) ^ (-(10 : ℤ)) * (Real.sqrt x * Real.log x)
        ≤ (4 / 15 : ℝ) * (10 : ℝ) ^ (-(10 : ℤ)) * (1000000 * 28) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ ≤ 0.0008 := hval1
  have halg : -Chebyshev.psi (Real.sqrt x) * w x +
      ((∫ t in x..b, Real.sqrt t * g t) +
        ((∫ t in x..M, (Chebyshev.psi (Real.sqrt t) - Real.sqrt t) * g t) +
          ∫ t in M..b, (Chebyshev.psi (Real.sqrt t) - Real.sqrt t) * g t)) =
      (-Real.sqrt x * w x + ∫ t in x..b, Real.sqrt t * g t) +
        (-(Chebyshev.psi (Real.sqrt x) - Real.sqrt x) * w x) +
        (∫ t in x..M, (Chebyshev.psi (Real.sqrt t) - Real.sqrt t) * g t) +
        (∫ t in M..b, (Chebyshev.psi (Real.sqrt t) - Real.sqrt t) * g t) := by ring
  rw [hsplit_int, hsplit_err, halg]
  have hsum_eq :
      (1 - 2 / Real.log x + 8 / (Real.log x) ^ 2 - 48 / (Real.log x) ^ 3 +
          384 / (Real.log x) ^ 4) / (Real.sqrt x * Real.log x) +
        (0.94 / x ^ (1 / 4 : ℝ)) / (Real.sqrt x * Real.log x) +
        (0.94 * (4 / 3 : ℝ) / x ^ (1 / 4 : ℝ)) / (Real.sqrt x * Real.log x) +
        0.0008 / (Real.sqrt x * Real.log x) =
      ((1 - 2 / Real.log x + 8 / (Real.log x) ^ 2 - 48 / (Real.log x) ^ 3 +
          384 / (Real.log x) ^ 4) +
        (0.94 + 0.94 * (4 / 3 : ℝ)) / x ^ (1 / 4 : ℝ) + 0.0008) /
        (Real.sqrt x * Real.log x) := by ring
  linarith only [hsmooth, hend, herr_low, herr_high, hsum_eq]

private lemma theta_cbrt_part_bound {x b : ℝ} (hxlo : (10 : ℝ) ^ (8 : ℕ) ≤ x) (hxb : x ≤ b) :
    -Chebyshev.theta (x ^ (1 / 3 : ℝ)) * w x +
        ∫ t in x..b, Chebyshev.theta (t ^ (1 / 3 : ℝ)) * g t ≤
      ((1 / 2 : ℝ) / x ^ (1 / 6 : ℝ) +
        (Real.log x * (Real.log x + 11 / 5)) / (60 * 3.14 * x ^ (1 / 3 : ℝ)) +
        ((Real.log x) ^ 2 / (72 * 3.14) + 1.39) / x ^ (1 / 3 : ℝ) +
        (2 / 3 : ℝ) * Real.log x / x ^ (7 / 18 : ℝ)) /
        (Real.sqrt x * Real.log x) := by
  have hx0 : 0 < x := by linarith [show (0 : ℝ) < 10 ^ (8 : ℕ) by positivity]
  have hx1 : 1 < x := by linarith [show (1 : ℝ) < 10 ^ (8 : ℕ) by norm_num]
  have hx2 : 2 ≤ x := by linarith [show (2 : ℝ) ≤ 10 ^ (8 : ℕ) by norm_num]
  have hLx : 0 < Real.log x := Real.log_pos hx1
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hth_mono : MonotoneOn (fun t => Chebyshev.theta (t ^ (1 / 3 : ℝ))) (Set.Ici 0) :=
    fun _ ha _ _ h => Chebyshev.theta_mono (Real.rpow_le_rpow ha h (by norm_num))
  have hrp_mono : MonotoneOn (fun t : ℝ => t ^ (1 / 3 : ℝ)) (Set.Ici 0) :=
    fun _ ha _ _ h => Real.rpow_le_rpow ha h (by norm_num)
  have hI1 : IntervalIntegrable (fun t => Chebyshev.theta (t ^ (1 / 3 : ℝ)) * g t) volume x b :=
    integrable_mono_mul_g hth_mono hx2 hxb
  have hI2 : IntervalIntegrable (fun t => t ^ (1 / 3 : ℝ) * g t) volume x b :=
    integrable_mono_mul_g hrp_mono hx2 hxb
  have hIsub : IntervalIntegrable (fun t => (Chebyshev.theta (t ^ (1 / 3 : ℝ)) - t ^ (1 / 3 : ℝ)) * g t) volume x b := by
    simpa only [sub_mul] using hI1.sub hI2
  have hsplit : (∫ t in x..b, Chebyshev.theta (t ^ (1 / 3 : ℝ)) * g t) =
      (∫ t in x..b, t ^ (1 / 3 : ℝ) * g t) +
        ∫ t in x..b, (Chebyshev.theta (t ^ (1 / 3 : ℝ)) - t ^ (1 / 3 : ℝ)) * g t := by
    rw [← intervalIntegral.integral_add hI2 hIsub]
    refine intervalIntegral.integral_congr fun t _ => by ring
  have hsmooth : -x ^ (1 / 3 : ℝ) * w x + ∫ t in x..b, t ^ (1 / 3 : ℝ) * g t ≤
      ((1 / 2 : ℝ) / x ^ (1 / 6 : ℝ)) / (Real.sqrt x * Real.log x) := by
    have h1 := integral_rpow_mul_g hx2 hxb (r := 1 / 3) (by norm_num) (by norm_num)
    have hwx : x ^ (1 / 3 : ℝ) * w x = 1 / (x ^ (2 / 3 : ℝ) * Real.log x) := by
      unfold w
      have hp : x ^ (1 / 3 : ℝ) * x ^ (2 / 3 : ℝ) = x := by
        rw [← Real.rpow_add hx0]
        norm_num
      have hp0 : 0 < x ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hx0 _
      field_simp [hx0.ne', hLx.ne', hp0.ne']
      linarith only [hp]
    have hcomb : (1 / (1 - (1 / 3 : ℝ))) / (x ^ (1 - (1 / 3 : ℝ)) * Real.log x) -
        1 / (x ^ (2 / 3 : ℝ) * Real.log x) =
        ((1 / 2 : ℝ) / x ^ (1 / 6 : ℝ)) / (Real.sqrt x * Real.log x) := by
      rw [show (1 - (1 / 3 : ℝ)) = 2 / 3 by norm_num]
      have hp : x ^ (2 / 3 : ℝ) = Real.sqrt x * x ^ (1 / 6 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0]
        congr 1
        norm_num
      rw [hp]
      have hq0 : 0 < x ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hx0 _
      field_simp [hsx.ne', hLx.ne', hq0.ne']
      ring
    linarith only [h1, hwx, hcomb]
  have hpi314 : (3.14 : ℝ) ≤ Real.pi := Real.pi_gt_d2.le
  have hint_err : (∫ t in x..b, (Chebyshev.theta (t ^ (1 / 3 : ℝ)) - t ^ (1 / 3 : ℝ)) * g t) ≤
      ((Real.log x * (Real.log x + 11 / 5)) / (60 * 3.14 * x ^ (1 / 3 : ℝ))) /
        (Real.sqrt x * Real.log x) := by
    have hdom_c : ContinuousOn (fun t : ℝ => (1 / (72 * 3.14 : ℝ)) *
        ((Real.log t + 1) / t ^ (11 / 6 : ℝ))) (Set.uIcc x b) := by
      rw [Set.uIcc_of_le hxb]
      refine continuousOn_const.mul fun t ht => ?_
      have ht0 : 0 < t := hx0.trans_le ht.1
      exact (((Real.continuousAt_log ht0.ne').add_const 1).div
        (Real.continuousAt_rpow_const t (11 / 6 : ℝ) (Or.inl ht0.ne'))
        (Real.rpow_pos_of_pos ht0 _).ne').continuousWithinAt
    have hle_int : (∫ t in x..b, (Chebyshev.theta (t ^ (1 / 3 : ℝ)) - t ^ (1 / 3 : ℝ)) * g t) ≤
        ∫ t in x..b, (1 / (72 * 3.14 : ℝ)) * ((Real.log t + 1) / t ^ (11 / 6 : ℝ)) := by
      apply intervalIntegral.integral_mono_on hxb hIsub hdom_c.intervalIntegrable
      intro t ht
      have ht0 : 0 < t := hx0.trans_le ht.1
      have ht1 : 1 < t := hx1.trans_le ht.1
      have hLt : 0 < Real.log t := Real.log_pos ht1
      have hu73 : (73.2 : ℝ) ≤ t ^ (1 / 3 : ℝ) :=
        rpow_lb (by positivity) (hxlo.trans ht.1) (by norm_num) (by norm_num) (by norm_num)
      have hsch := (abs_le.mp (schoenfeld_psi_all hu73)).2
      have hθle : Chebyshev.theta (t ^ (1 / 3 : ℝ)) - t ^ (1 / 3 : ℝ) ≤
          Real.sqrt (t ^ (1 / 3 : ℝ)) * (Real.log (t ^ (1 / 3 : ℝ))) ^ 2 / (8 * Real.pi) :=
        (sub_le_sub_right (Chebyshev.theta_le_psi _) _).trans hsch
      have hsu : Real.sqrt (t ^ (1 / 3 : ℝ)) = t ^ (1 / 6 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le]
        norm_num
      have hlu : Real.log (t ^ (1 / 3 : ℝ)) = Real.log t / 3 := by
        rw [Real.log_rpow ht0]
        ring
      rw [hsu, hlu] at hθle
      have hmul := mul_le_mul_of_nonneg_right hθle (g_nonneg ht1)
      have hrw : (t ^ (1 / 6 : ℝ) * (Real.log t / 3) ^ 2 / (8 * Real.pi)) * g t =
          (1 / (72 * Real.pi)) * ((Real.log t + 1) / t ^ (11 / 6 : ℝ)) := by
        unfold g
        have hp : t ^ (1 / 6 : ℝ) / t ^ (2 : ℕ) = (t ^ (11 / 6 : ℝ))⁻¹ := by
          rw [← Real.rpow_natCast t 2, ← Real.rpow_sub ht0, ← Real.rpow_neg ht0.le]
          congr 1
          norm_num
        calc (t ^ (1 / 6 : ℝ) * (Real.log t / 3) ^ 2 / (8 * Real.pi)) *
              ((Real.log t + 1) / (t ^ (2 : ℕ) * Real.log t ^ (2 : ℕ)))
            = (1 / (72 * Real.pi)) * ((Real.log t + 1) * (t ^ (1 / 6 : ℝ) / t ^ (2 : ℕ))) := by
              field_simp [ht0.ne', hLt.ne', Real.pi_ne_zero]
              ring
          _ = (1 / (72 * Real.pi)) * ((Real.log t + 1) / t ^ (11 / 6 : ℝ)) := by
              rw [hp]
              ring
      rw [hrw] at hmul
      refine hmul.trans ?_
      have hpi_inv : 1 / (72 * Real.pi) ≤ 1 / (72 * 3.14 : ℝ) :=
        one_div_le_one_div_of_le (by norm_num) (by linarith only [hpi314])
      exact mul_le_mul_of_nonneg_right hpi_inv (by positivity)
    rw [intervalIntegral.integral_const_mul] at hle_int
    have hJ := integral_log_add_one_div_rpow hx2 hxb
    calc (∫ t in x..b, (Chebyshev.theta (t ^ (1 / 3 : ℝ)) - t ^ (1 / 3 : ℝ)) * g t)
        ≤ (1 / (72 * 3.14 : ℝ)) * ((6 / 5 : ℝ) * (Real.log x + 11 / 5) / x ^ (5 / 6 : ℝ)) :=
          hle_int.trans (mul_le_mul_of_nonneg_left hJ (by norm_num))
      _ = ((Real.log x * (Real.log x + 11 / 5)) / (60 * 3.14 * x ^ (1 / 3 : ℝ))) /
            (Real.sqrt x * Real.log x) := by
          have hp : x ^ (5 / 6 : ℝ) = Real.sqrt x * x ^ (1 / 3 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0]
            congr 1
            norm_num
          rw [hp]
          have hq0 : 0 < x ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hx0 _
          field_simp [hsx.ne', hLx.ne', hq0.ne']
          ring
  have hend_err : -(Chebyshev.theta (x ^ (1 / 3 : ℝ)) - x ^ (1 / 3 : ℝ)) * w x ≤
      (((Real.log x) ^ 2 / (72 * 3.14) + 1.39) / x ^ (1 / 3 : ℝ) +
        (2 / 3 : ℝ) * Real.log x / x ^ (7 / 18 : ℝ)) / (Real.sqrt x * Real.log x) := by
    set u : ℝ := x ^ (1 / 3 : ℝ)
    have hu73 : (73.2 : ℝ) ≤ u :=
      rpow_lb (by positivity) hxlo (by norm_num) (by norm_num) (by norm_num)
    have hu2 : 2 ≤ u := (by norm_num : (2 : ℝ) ≤ 73.2).trans hu73
    have hsch := (abs_le.mp (schoenfeld_psi_all hu73)).1
    have hsub := (PsiTheta.bound hu2).2
    have hsu : Real.sqrt u = x ^ (1 / 6 : ℝ) := by
      dsimp [u]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
      norm_num
    have hu13 : u ^ (1 / 3 : ℝ) = x ^ (1 / 9 : ℝ) := by
      dsimp [u]
      rw [← Real.rpow_mul hx0.le]
      norm_num
    have hlu : Real.log u = Real.log x / 3 := by
      dsimp [u]
      rw [Real.log_rpow hx0]
      ring
    have h1 : u - Chebyshev.psi u ≤ x ^ (1 / 6 : ℝ) * (Real.log x) ^ 2 / (72 * 3.14 : ℝ) := by
      have h0 : u - Chebyshev.psi u ≤ Real.sqrt u * (Real.log u) ^ 2 / (8 * Real.pi) := by
        linarith only [hsch]
      rw [hsu, hlu] at h0
      refine h0.trans ?_
      rw [show x ^ (1 / 6 : ℝ) * (Real.log x / 3) ^ 2 / (8 * Real.pi) =
          x ^ (1 / 6 : ℝ) * (Real.log x) ^ 2 / (72 * Real.pi) by ring]
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hpi314])
    have h2 : Chebyshev.psi u - Chebyshev.theta u ≤
        1.39 * x ^ (1 / 6 : ℝ) + (2 / 3 : ℝ) * x ^ (1 / 9 : ℝ) * Real.log x := by
      rw [hsu, hu13, hlu] at hsub
      have hlog4 := mul_le_mul_of_nonneg_right log_four_le (Real.rpow_nonneg hx0.le (1 / 6 : ℝ))
      linarith only [hsub, hlog4]
    have htot : -(Chebyshev.theta u - u) ≤
        ((Real.log x) ^ 2 / (72 * 3.14 : ℝ) + 1.39) * x ^ (1 / 6 : ℝ) +
          (2 / 3 : ℝ) * Real.log x * x ^ (1 / 9 : ℝ) := by
      have hrearr :
          ((Real.log x) ^ 2 / (72 * 3.14 : ℝ) + 1.39) * x ^ (1 / 6 : ℝ) +
            (2 / 3 : ℝ) * Real.log x * x ^ (1 / 9 : ℝ) =
          x ^ (1 / 6 : ℝ) * (Real.log x) ^ 2 / (72 * 3.14 : ℝ) +
            (1.39 * x ^ (1 / 6 : ℝ) + (2 / 3 : ℝ) * x ^ (1 / 9 : ℝ) * Real.log x) := by ring
      linarith only [h1, h2, hrearr]
    have hmul := mul_le_mul_of_nonneg_right htot (show 0 ≤ w x by unfold w; positivity)
    refine hmul.trans_eq ?_
    unfold w
    have hp1 : Real.sqrt x * x ^ (1 / 6 : ℝ) * x ^ (1 / 3 : ℝ) = x := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
      norm_num
    have hp2 : Real.sqrt x * x ^ (1 / 9 : ℝ) * x ^ (7 / 18 : ℝ) = x := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
      norm_num
    have hq1 : 0 < x ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hx0 _
    have hq2 : 0 < x ^ (7 / 18 : ℝ) := Real.rpow_pos_of_pos hx0 _
    have hterm1 : (((Real.log x) ^ 2 / (72 * 3.14 : ℝ) + 1.39) * x ^ (1 / 6 : ℝ)) *
        (1 / (x * Real.log x)) =
        (((Real.log x) ^ 2 / (72 * 3.14 : ℝ) + 1.39) / x ^ (1 / 3 : ℝ)) /
          (Real.sqrt x * Real.log x) := by
      field_simp [hx0.ne', hLx.ne', hsx.ne', hq1.ne']
      nlinarith only [hp1]
    have hterm2 : ((2 / 3 : ℝ) * Real.log x * x ^ (1 / 9 : ℝ)) * (1 / (x * Real.log x)) =
        ((2 / 3 : ℝ) * Real.log x / x ^ (7 / 18 : ℝ)) / (Real.sqrt x * Real.log x) := by
      field_simp [hx0.ne', hLx.ne', hsx.ne', hq2.ne']
      nlinarith only [hp2]
    rw [add_mul, hterm1, hterm2, ← add_div]
  have halg : -Chebyshev.theta (x ^ (1 / 3 : ℝ)) * w x +
      ((∫ t in x..b, t ^ (1 / 3 : ℝ) * g t) +
        ∫ t in x..b, (Chebyshev.theta (t ^ (1 / 3 : ℝ)) - t ^ (1 / 3 : ℝ)) * g t) =
      (-x ^ (1 / 3 : ℝ) * w x + ∫ t in x..b, t ^ (1 / 3 : ℝ) * g t) +
        (-(Chebyshev.theta (x ^ (1 / 3 : ℝ)) - x ^ (1 / 3 : ℝ)) * w x) +
        ∫ t in x..b, (Chebyshev.theta (t ^ (1 / 3 : ℝ)) - t ^ (1 / 3 : ℝ)) * g t := by ring
  rw [hsplit, halg]
  have hsum_eq :
      ((1 / 2 : ℝ) / x ^ (1 / 6 : ℝ)) / (Real.sqrt x * Real.log x) +
        (((Real.log x) ^ 2 / (72 * 3.14) + 1.39) / x ^ (1 / 3 : ℝ) +
          (2 / 3 : ℝ) * Real.log x / x ^ (7 / 18 : ℝ)) / (Real.sqrt x * Real.log x) +
        ((Real.log x * (Real.log x + 11 / 5)) / (60 * 3.14 * x ^ (1 / 3 : ℝ))) /
          (Real.sqrt x * Real.log x) =
      ((1 / 2 : ℝ) / x ^ (1 / 6 : ℝ) +
        (Real.log x * (Real.log x + 11 / 5)) / (60 * 3.14 * x ^ (1 / 3 : ℝ)) +
        ((Real.log x) ^ 2 / (72 * 3.14) + 1.39) / x ^ (1 / 3 : ℝ) +
        (2 / 3 : ℝ) * Real.log x / x ^ (7 / 18 : ℝ)) /
        (Real.sqrt x * Real.log x) := by ring
  linarith only [hsmooth, hint_err, hend_err, hsum_eq]

private lemma oddTail_part_bound {x b : ℝ} (hxlo : (10 : ℝ) ^ (8 : ℕ) ≤ x) (hxb : x ≤ b) :
    -oddTail 5 x * w x + ∫ t in x..b, oddTail 5 t * g t ≤
      (1.39 * (5 / 4 : ℝ) / x ^ (3 / 10 : ℝ) +
        1.39 * (7 / 6 : ℝ) / x ^ (5 / 14 : ℝ) +
        1.39 * (9 / 8 : ℝ) / x ^ (7 / 18 : ℝ) +
        1.39 * (11 / 10 : ℝ) / x ^ (9 / 22 : ℝ) +
        (1 + 1 / Real.log x) * (13 / 12 : ℝ) * Real.log x / x ^ (11 / 26 : ℝ)) /
        (Real.sqrt x * Real.log x) := by
  have hx0 : 0 < x := by linarith [show (0 : ℝ) < 10 ^ (8 : ℕ) by positivity]
  have hx1 : 1 < x := by linarith [show (1 : ℝ) < 10 ^ (8 : ℕ) by norm_num]
  have hx2 : 2 ≤ x := by linarith [show (2 : ℝ) ≤ 10 ^ (8 : ℕ) by norm_num]
  have hLx : 0 < Real.log x := Real.log_pos hx1
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hend_le : -oddTail 5 x * w x ≤ 0 := by
    have h1 : 0 ≤ oddTail 5 x := oddTail_nonneg 5 x
    have h2 : 0 ≤ w x := by unfold w; positivity
    nlinarith only [mul_nonneg h1 h2]
  have hIodd : IntervalIntegrable (fun t => oddTail 5 t * g t) volume x b := by
    have hIψ : IntervalIntegrable (fun t => Chebyshev.psi t * g t) volume x b :=
      integrable_mono_mul_g (fun _ _ _ _ h => Chebyshev.psi_mono h) hx2 hxb
    have hIθ : IntervalIntegrable (fun t => Chebyshev.theta t * g t) volume x b :=
      integrable_mono_mul_g (fun _ _ _ _ h => Chebyshev.theta_mono h) hx2 hxb
    have hIψs : IntervalIntegrable (fun t => Chebyshev.psi (Real.sqrt t) * g t) volume x b :=
      integrable_mono_mul_g (fun _ _ _ _ h => Chebyshev.psi_mono (Real.sqrt_le_sqrt h)) hx2 hxb
    have hIθc : IntervalIntegrable (fun t => Chebyshev.theta (t ^ (1 / 3 : ℝ)) * g t) volume x b :=
      integrable_mono_mul_g
        (fun _ ha _ _ h => Chebyshev.theta_mono (Real.rpow_le_rpow ha h (by norm_num))) hx2 hxb
    refine (((hIψ.sub hIθ).sub hIψs).sub hIθc).congr ?_
    intro t ht
    rw [Set.uIoc_of_le hxb] at ht
    have ht8 : 8 ≤ t := by linarith [ht.1, show (8 : ℝ) ≤ 10 ^ (8 : ℕ) by norm_num]
    have hsp := psi_sub_theta_split ht8
    change ((Chebyshev.psi t * g t - Chebyshev.theta t * g t) -
      Chebyshev.psi (Real.sqrt t) * g t) - Chebyshev.theta (t ^ (1 / 3 : ℝ)) * g t =
      oddTail 5 t * g t
    linear_combination congrArg (· * g t) hsp
  have hI_rp : ∀ r : ℝ, IntervalIntegrable (fun t : ℝ => t ^ r * g t) volume x b := by
    intro r
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hxb]
    refine ContinuousOn.mul ?_ (GoldbachMertensSum.g_continuousOn hx2)
    intro t ht
    exact (Real.continuousAt_rpow_const t r (Or.inl (hx0.trans_le ht.1).ne')).continuousWithinAt
  have hI_log : IntervalIntegrable (fun t : ℝ => (t ^ (1 / 13 : ℝ) * Real.log t) * g t) volume x b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hxb]
    refine ContinuousOn.mul ?_ (GoldbachMertensSum.g_continuousOn hx2)
    intro t ht
    exact ((Real.continuousAt_rpow_const t (1 / 13 : ℝ) (Or.inl (hx0.trans_le ht.1).ne')).mul
      (Real.continuousAt_log (hx0.trans_le ht.1).ne')).continuousWithinAt
  let dom : ℝ → ℝ := fun t =>
    1.39 * (t ^ (1 / 5 : ℝ) * g t) + 1.39 * (t ^ (1 / 7 : ℝ) * g t) +
      1.39 * (t ^ (1 / 9 : ℝ) * g t) + 1.39 * (t ^ (1 / 11 : ℝ) * g t) +
      (t ^ (1 / 13 : ℝ) * Real.log t) * g t
  have hIdom : IntervalIntegrable dom volume x b :=
    (((((hI_rp (1 / 5)).const_mul 1.39).add ((hI_rp (1 / 7)).const_mul 1.39)).add
      ((hI_rp (1 / 9)).const_mul 1.39)).add ((hI_rp (1 / 11)).const_mul 1.39)).add hI_log
  have hmono : (∫ t in x..b, oddTail 5 t * g t) ≤ ∫ t in x..b, dom t := by
    apply intervalIntegral.integral_mono_on hxb hIodd hIdom
    intro t ht
    have ht2 : 2 ≤ t := hx2.trans ht.1
    have ht0 : 0 < t := by linarith
    have hpt := oddTail_5_le ht2
    have hsum_nn : 0 ≤ t ^ (1 / 5 : ℝ) + t ^ (1 / 7 : ℝ) + t ^ (1 / 9 : ℝ) + t ^ (1 / 11 : ℝ) := by
      positivity
    have hpt' : oddTail 5 t ≤
        1.39 * (t ^ (1 / 5 : ℝ) + t ^ (1 / 7 : ℝ) + t ^ (1 / 9 : ℝ) + t ^ (1 / 11 : ℝ)) +
          t ^ (1 / 13 : ℝ) * Real.log t := by
      have hlog4 := mul_le_mul_of_nonneg_right log_four_le hsum_nn
      linarith only [hpt, hlog4]
    have hmul := mul_le_mul_of_nonneg_right hpt' (g_nonneg (hx1.trans_le ht.1))
    refine hmul.trans_eq ?_
    dsimp only [dom]
    ring
  have hsplit_dom : (∫ t in x..b, dom t) =
      1.39 * (∫ t in x..b, t ^ (1 / 5 : ℝ) * g t) +
        1.39 * (∫ t in x..b, t ^ (1 / 7 : ℝ) * g t) +
        1.39 * (∫ t in x..b, t ^ (1 / 9 : ℝ) * g t) +
        1.39 * (∫ t in x..b, t ^ (1 / 11 : ℝ) * g t) +
        (∫ t in x..b, (t ^ (1 / 13 : ℝ) * Real.log t) * g t) := by
    dsimp only [dom]
    rw [intervalIntegral.integral_add
          (((((hI_rp (1 / 5)).const_mul 1.39).add ((hI_rp (1 / 7)).const_mul 1.39)).add
            ((hI_rp (1 / 9)).const_mul 1.39)).add ((hI_rp (1 / 11)).const_mul 1.39)) hI_log,
        intervalIntegral.integral_add
          ((((hI_rp (1 / 5)).const_mul 1.39).add ((hI_rp (1 / 7)).const_mul 1.39)).add
            ((hI_rp (1 / 9)).const_mul 1.39)) ((hI_rp (1 / 11)).const_mul 1.39),
        intervalIntegral.integral_add
          (((hI_rp (1 / 5)).const_mul 1.39).add ((hI_rp (1 / 7)).const_mul 1.39))
          ((hI_rp (1 / 9)).const_mul 1.39),
        intervalIntegral.integral_add
          ((hI_rp (1 / 5)).const_mul 1.39) ((hI_rp (1 / 7)).const_mul 1.39),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hterm_rp : ∀ (r s : ℝ), 0 < r → r < 1 → s = 1 / 2 - r →
      (∫ t in x..b, t ^ r * g t) ≤ ((1 / (1 - r)) / x ^ s) / (Real.sqrt x * Real.log x) := by
    intro r s hr0 hr1 hs
    refine (integral_rpow_mul_g hx2 hxb hr0 hr1).trans_eq ?_
    have hp : x ^ (1 - r) = Real.sqrt x * x ^ s := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0]
      congr 1
      linarith only [hs]
    rw [hp]
    have hq0 : 0 < x ^ s := Real.rpow_pos_of_pos hx0 _
    field_simp [hsx.ne', hLx.ne', hq0.ne']
  have h5 := hterm_rp (1 / 5) (3 / 10) (by norm_num) (by norm_num) (by norm_num)
  have h7 := hterm_rp (1 / 7) (5 / 14) (by norm_num) (by norm_num) (by norm_num)
  have h9 := hterm_rp (1 / 9) (7 / 18) (by norm_num) (by norm_num) (by norm_num)
  have h11 := hterm_rp (1 / 11) (9 / 22) (by norm_num) (by norm_num) (by norm_num)
  have h13 : (∫ t in x..b, (t ^ (1 / 13 : ℝ) * Real.log t) * g t) ≤
      ((1 + 1 / Real.log x) * (13 / 12 : ℝ) * Real.log x / x ^ (11 / 26 : ℝ)) /
        (Real.sqrt x * Real.log x) := by
    refine (integral_rpow_mul_log_mul_g hx2 hxb (r := 1 / 13) (by norm_num)).trans_eq ?_
    have hp : x ^ (1 - (1 / 13 : ℝ)) = Real.sqrt x * x ^ (11 / 26 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0]
      congr 1
      norm_num
    rw [hp]
    have hq0 : 0 < x ^ (11 / 26 : ℝ) := Real.rpow_pos_of_pos hx0 _
    field_simp [hsx.ne', hLx.ne', hq0.ne']
    ring
  rw [hsplit_dom] at hmono
  have h5' : 1.39 * (∫ t in x..b, t ^ (1 / 5 : ℝ) * g t) ≤
      (1.39 * (5 / 4 : ℝ) / x ^ (3 / 10 : ℝ)) / (Real.sqrt x * Real.log x) := by
    calc 1.39 * (∫ t in x..b, t ^ (1 / 5 : ℝ) * g t)
        ≤ 1.39 * (((1 / (1 - (1 / 5 : ℝ))) / x ^ (3 / 10 : ℝ)) / (Real.sqrt x * Real.log x)) :=
          mul_le_mul_of_nonneg_left h5 (by norm_num)
      _ = _ := by ring
  have h7' : 1.39 * (∫ t in x..b, t ^ (1 / 7 : ℝ) * g t) ≤
      (1.39 * (7 / 6 : ℝ) / x ^ (5 / 14 : ℝ)) / (Real.sqrt x * Real.log x) := by
    calc 1.39 * (∫ t in x..b, t ^ (1 / 7 : ℝ) * g t)
        ≤ 1.39 * (((1 / (1 - (1 / 7 : ℝ))) / x ^ (5 / 14 : ℝ)) / (Real.sqrt x * Real.log x)) :=
          mul_le_mul_of_nonneg_left h7 (by norm_num)
      _ = _ := by ring
  have h9' : 1.39 * (∫ t in x..b, t ^ (1 / 9 : ℝ) * g t) ≤
      (1.39 * (9 / 8 : ℝ) / x ^ (7 / 18 : ℝ)) / (Real.sqrt x * Real.log x) := by
    calc 1.39 * (∫ t in x..b, t ^ (1 / 9 : ℝ) * g t)
        ≤ 1.39 * (((1 / (1 - (1 / 9 : ℝ))) / x ^ (7 / 18 : ℝ)) / (Real.sqrt x * Real.log x)) :=
          mul_le_mul_of_nonneg_left h9 (by norm_num)
      _ = _ := by ring
  have h11' : 1.39 * (∫ t in x..b, t ^ (1 / 11 : ℝ) * g t) ≤
      (1.39 * (11 / 10 : ℝ) / x ^ (9 / 22 : ℝ)) / (Real.sqrt x * Real.log x) := by
    calc 1.39 * (∫ t in x..b, t ^ (1 / 11 : ℝ) * g t)
        ≤ 1.39 * (((1 / (1 - (1 / 11 : ℝ))) / x ^ (9 / 22 : ℝ)) / (Real.sqrt x * Real.log x)) :=
          mul_le_mul_of_nonneg_left h11 (by norm_num)
      _ = _ := by ring
  have hsum_eq :
      (1.39 * (5 / 4 : ℝ) / x ^ (3 / 10 : ℝ)) / (Real.sqrt x * Real.log x) +
        (1.39 * (7 / 6 : ℝ) / x ^ (5 / 14 : ℝ)) / (Real.sqrt x * Real.log x) +
        (1.39 * (9 / 8 : ℝ) / x ^ (7 / 18 : ℝ)) / (Real.sqrt x * Real.log x) +
        (1.39 * (11 / 10 : ℝ) / x ^ (9 / 22 : ℝ)) / (Real.sqrt x * Real.log x) +
        ((1 + 1 / Real.log x) * (13 / 12 : ℝ) * Real.log x / x ^ (11 / 26 : ℝ)) /
          (Real.sqrt x * Real.log x) =
      (1.39 * (5 / 4 : ℝ) / x ^ (3 / 10 : ℝ) +
        1.39 * (7 / 6 : ℝ) / x ^ (5 / 14 : ℝ) +
        1.39 * (9 / 8 : ℝ) / x ^ (7 / 18 : ℝ) +
        1.39 * (11 / 10 : ℝ) / x ^ (9 / 22 : ℝ) +
        (1 + 1 / Real.log x) * (13 / 12 : ℝ) * Real.log x / x ^ (11 / 26 : ℝ)) /
        (Real.sqrt x * Real.log x) := by ring
  linarith only [hend_le, hmono, h5', h7', h9', h11', h13, hsum_eq]

-- ============================================================
-- 5. Numerical closure of the combined coefficient <= 2
-- ============================================================

private noncomputable def totalCoeff (x : ℝ) : ℝ :=
  0.94 +
    (1 - 2 / Real.log x + 8 / (Real.log x) ^ 2 - 48 / (Real.log x) ^ 3 +
      384 / (Real.log x) ^ 4) +
    ((0.94 + 0.94 * (4 / 3 : ℝ)) / x ^ (1 / 4 : ℝ) + 0.0008) +
    ((1 / 2 : ℝ) / x ^ (1 / 6 : ℝ) +
      (Real.log x * (Real.log x + 11 / 5)) / (60 * 3.14 * x ^ (1 / 3 : ℝ)) +
      ((Real.log x) ^ 2 / (72 * 3.14) + 1.39) / x ^ (1 / 3 : ℝ) +
      (2 / 3 : ℝ) * Real.log x / x ^ (7 / 18 : ℝ)) +
    (1.39 * (5 / 4 : ℝ) / x ^ (3 / 10 : ℝ) +
      1.39 * (7 / 6 : ℝ) / x ^ (5 / 14 : ℝ) +
      1.39 * (9 / 8 : ℝ) / x ^ (7 / 18 : ℝ) +
      1.39 * (11 / 10 : ℝ) / x ^ (9 / 22 : ℝ) +
      (1 + 1 / Real.log x) * (13 / 12 : ℝ) * Real.log x / x ^ (11 / 26 : ℝ)) +
    ((1 / 20 : ℝ) * (1 + 1 / Real.log x) + 2.01 / Real.sqrt x)

private lemma totalCoeff_le_two_of_box {x Llo Lhi q2 q3 q4 q6 q5 q7 q9 q11 q13 : ℝ}
    (hLlo : 0 < Llo) (hL1 : Llo ≤ Real.log x) (hL2 : Real.log x ≤ Lhi)
    (hq2p : 0 < q2) (hq2 : q2 ≤ Real.sqrt x)
    (hq3p : 0 < q3) (hq3 : q3 ≤ x ^ (1 / 3 : ℝ))
    (hq4p : 0 < q4) (hq4 : q4 ≤ x ^ (1 / 4 : ℝ))
    (hq6p : 0 < q6) (hq6 : q6 ≤ x ^ (1 / 6 : ℝ))
    (hq5p : 0 < q5) (hq5 : q5 ≤ x ^ (3 / 10 : ℝ))
    (hq7p : 0 < q7) (hq7 : q7 ≤ x ^ (5 / 14 : ℝ))
    (hq9p : 0 < q9) (hq9 : q9 ≤ x ^ (7 / 18 : ℝ))
    (hq11p : 0 < q11) (hq11 : q11 ≤ x ^ (9 / 22 : ℝ))
    (hq13p : 0 < q13) (hq13 : q13 ≤ x ^ (11 / 26 : ℝ))
    (hnum :
      0.94 +
        (1 - 2 / Lhi + 8 / Llo ^ 2 - 48 / Lhi ^ 3 + 384 / Llo ^ 4) +
        ((0.94 + 0.94 * (4 / 3 : ℝ)) / q4 + 0.0008) +
        ((1 / 2 : ℝ) / q6 +
          (Lhi * (Lhi + 11 / 5)) / (60 * 3.14 * q3) +
          (Lhi ^ 2 / (72 * 3.14) + 1.39) / q3 +
          (2 / 3 : ℝ) * Lhi / q9) +
        (1.39 * (5 / 4 : ℝ) / q5 +
          1.39 * (7 / 6 : ℝ) / q7 +
          1.39 * (9 / 8 : ℝ) / q9 +
          1.39 * (11 / 10 : ℝ) / q11 +
          (1 + 1 / Llo) * (13 / 12 : ℝ) * Lhi / q13) +
        ((1 / 20 : ℝ) * (1 + 1 / Llo) + 2.01 / q2) ≤ 2) :
    totalCoeff x ≤ 2 := by
  have hLx : 0 < Real.log x := hLlo.trans_le hL1
  have hLhi : 0 < Lhi := hLx.trans_le hL2
  have hb_L1 : 2 / Lhi ≤ 2 / Real.log x := div_le_div_of_nonneg_left (by norm_num) hLx hL2
  have hb_L2 : 8 / (Real.log x) ^ 2 ≤ 8 / Llo ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hLlo.le hL1 2)
  have hb_L3 : 48 / Lhi ^ 3 ≤ 48 / (Real.log x) ^ 3 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hLx.le hL2 3)
  have hb_L4 : 384 / (Real.log x) ^ 4 ≤ 384 / Llo ^ 4 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hLlo.le hL1 4)
  have hb_invL : 1 / Real.log x ≤ 1 / Llo := one_div_le_one_div_of_le hLlo hL1
  have hb_q4 : (0.94 + 0.94 * (4 / 3 : ℝ)) / x ^ (1 / 4 : ℝ) ≤ (0.94 + 0.94 * (4 / 3 : ℝ)) / q4 :=
    div_le_div_of_nonneg_left (by norm_num) hq4p hq4
  have hb_q6 : (1 / 2 : ℝ) / x ^ (1 / 6 : ℝ) ≤ (1 / 2 : ℝ) / q6 :=
    div_le_div_of_nonneg_left (by norm_num) hq6p hq6
  have hb_q3a : (Real.log x * (Real.log x + 11 / 5)) / (60 * 3.14 * x ^ (1 / 3 : ℝ)) ≤
      (Lhi * (Lhi + 11 / 5)) / (60 * 3.14 * q3) :=
    div_le_div₀ (by positivity)
      (mul_le_mul hL2 (by linarith only [hL2]) (by positivity) hLhi.le)
      (by positivity) (mul_le_mul_of_nonneg_left hq3 (by norm_num))
  have hb_q3b : ((Real.log x) ^ 2 / (72 * 3.14) + 1.39) / x ^ (1 / 3 : ℝ) ≤
      (Lhi ^ 2 / (72 * 3.14) + 1.39) / q3 := by
    refine div_le_div₀ (by positivity) ?_ hq3p hq3
    gcongr
  have hb_q9a : (2 / 3 : ℝ) * Real.log x / x ^ (7 / 18 : ℝ) ≤ (2 / 3 : ℝ) * Lhi / q9 :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hL2 (by norm_num)) hq9p hq9
  have hb_q5 : 1.39 * (5 / 4 : ℝ) / x ^ (3 / 10 : ℝ) ≤ 1.39 * (5 / 4 : ℝ) / q5 :=
    div_le_div_of_nonneg_left (by norm_num) hq5p hq5
  have hb_q7 : 1.39 * (7 / 6 : ℝ) / x ^ (5 / 14 : ℝ) ≤ 1.39 * (7 / 6 : ℝ) / q7 :=
    div_le_div_of_nonneg_left (by norm_num) hq7p hq7
  have hb_q9b : 1.39 * (9 / 8 : ℝ) / x ^ (7 / 18 : ℝ) ≤ 1.39 * (9 / 8 : ℝ) / q9 :=
    div_le_div_of_nonneg_left (by norm_num) hq9p hq9
  have hb_q11 : 1.39 * (11 / 10 : ℝ) / x ^ (9 / 22 : ℝ) ≤ 1.39 * (11 / 10 : ℝ) / q11 :=
    div_le_div_of_nonneg_left (by norm_num) hq11p hq11
  have hb_q13 : (1 + 1 / Real.log x) * (13 / 12 : ℝ) * Real.log x / x ^ (11 / 26 : ℝ) ≤
      (1 + 1 / Llo) * (13 / 12 : ℝ) * Lhi / q13 := by
    refine div_le_div₀ (by positivity) ?_ hq13p hq13
    have h1 : (1 + 1 / Real.log x) * (13 / 12 : ℝ) ≤ (1 + 1 / Llo) * (13 / 12 : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hb_invL]) (by norm_num)
    exact mul_le_mul h1 hL2 hLx.le (by positivity)
  have hb_q2 : 2.01 / Real.sqrt x ≤ 2.01 / q2 :=
    div_le_div_of_nonneg_left (by norm_num) hq2p hq2
  unfold totalCoeff
  linarith only [hb_L1, hb_L2, hb_L3, hb_L4, hb_invL, hb_q4, hb_q6, hb_q3a, hb_q3b,
    hb_q9a, hb_q5, hb_q7, hb_q9b, hb_q11, hb_q13, hb_q2, hnum]

private lemma totalCoeff_le_two_initial {x : ℝ} (hlo : (10 : ℝ) ^ (8 : ℕ) ≤ x)
    (hhi : x ≤ (10 : ℝ) ^ (10 : ℕ)) : totalCoeff x ≤ 2 := by
  by_cases hx28 : x ≤ (2 : ℝ) ^ (28 : ℕ)
  · obtain ⟨hL1, hL2⟩ := log_bounds_low hlo hx28
    have h0 : (0 : ℝ) ≤ (10 : ℝ) ^ (8 : ℕ) := by positivity
    refine totalCoeff_le_two_of_box (Llo := 18.42) (Lhi := 19.41)
      (q2 := 10000) (q3 := 464) (q4 := 100) (q6 := 21.5)
      (q5 := 251) (q7 := 719) (q9 := 1291) (q11 := 1873) (q13 := 2424)
      (by norm_num) hL1 hL2
      (by norm_num) ((Real.le_sqrt (by norm_num) (h0.trans hlo)).mpr (by linarith [show (10000 : ℝ) ^ 2 = 10 ^ (8 : ℕ) by norm_num]))
      (by norm_num) (rpow_lb h0 hlo (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (rpow_lb h0 hlo (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (rpow_lb h0 hlo (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (rpow_lb h0 hlo (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (rpow_lb h0 hlo (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (rpow_lb h0 hlo (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (rpow_lb h0 hlo (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (rpow_lb h0 hlo (by norm_num) (by norm_num) (by norm_num))
      (by norm_num)
  · have hlo28 : (2 : ℝ) ^ (28 : ℕ) ≤ x := le_of_not_ge hx28
    obtain ⟨hL1, hL2⟩ := log_bounds_high hlo28 hhi
    have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ (28 : ℕ) := by positivity
    refine totalCoeff_le_two_of_box (Llo := 19.40) (Lhi := 23.03)
      (q2 := 16384) (q3 := 645) (q4 := 128) (q6 := 25.3)
      (q5 := 337) (q7 := 1024) (q9 := 1896) (q11 := 2806) (q13 := 3681)
      (by norm_num) hL1 hL2
      (by norm_num) ((Real.le_sqrt (by norm_num) (h0.trans hlo28)).mpr (by linarith [show (16384 : ℝ) ^ 2 = (2 : ℝ) ^ (28 : ℕ) by norm_num]))
      (by norm_num) (rpow_lb h0 hlo28 (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (rpow_lb h0 hlo28 (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (rpow_lb h0 hlo28 (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (rpow_lb h0 hlo28 (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (rpow_lb h0 hlo28 (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (rpow_lb h0 hlo28 (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (rpow_lb h0 hlo28 (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (rpow_lb h0 hlo28 (by norm_num) (by norm_num) (by norm_num))
      (by norm_num)

private lemma totalCoeff_le_two {x : ℝ} (hlo : (10 : ℝ) ^ (8 : ℕ) ≤ x)
    (hhi : x ≤ (10 : ℝ) ^ (12 : ℕ)) : totalCoeff x ≤ 2 := by
  by_cases h : x ≤ (10 : ℝ) ^ (10 : ℕ)
  · exact totalCoeff_le_two_initial hlo h
  · have hlo10 := (not_le.mp h).le
    have h0 : (0 : ℝ) ≤ (10 : ℝ) ^ (10 : ℕ) := by positivity
    have hx : 0 < x := lt_of_lt_of_le (by positivity : (0 : ℝ) < 10 ^ (10 : ℕ)) hlo10
    have hl := Real.log_le_log (by positivity : (0 : ℝ) < 10 ^ (10 : ℕ)) hlo10
    have hu := Real.log_le_log hx hhi
    rw [Real.log_pow] at hl hu
    norm_num only [Nat.cast_ofNat] at hl hu
    have hL1 : (23.02 : ℝ) ≤ Real.log x := by linarith only [hl, log_ten_bounds.1]
    have hL2 : Real.log x ≤ 27.64 := by linarith only [hu, log_ten_bounds.2]
    refine totalCoeff_le_two_of_box (Llo := 23.02) (Lhi := 27.64)
      (q2 := 100000) (q3 := 2154) (q4 := 316) (q6 := 46)
      (q5 := 999) (q7 := 3727) (q9 := 7742) (q11 := 12328) (q13 := 17012)
      (by norm_num) hL1 hL2
      (by norm_num) ((Real.le_sqrt (by norm_num) (h0.trans hlo10)).mpr (by linarith [show (100000 : ℝ) ^ 2 = (10 : ℝ) ^ (10 : ℕ) by norm_num]))
      (by norm_num) (rpow_lb h0 hlo10 (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (rpow_lb h0 hlo10 (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (rpow_lb h0 hlo10 (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (rpow_lb h0 hlo10 (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (rpow_lb h0 hlo10 (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (rpow_lb h0 hlo10 (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (rpow_lb h0 hlo10 (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (rpow_lb h0 hlo10 (by norm_num) (by norm_num) (by norm_num))
      (by norm_num)
-- ============================================================
-- 6. Abel identity, b -> infinity limit, and main assembly
-- ============================================================

private lemma abel_error {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    Mertens.E₂p b - Mertens.E₂p a =
      (Chebyshev.theta b - b) * w b - (Chebyshev.theta a - a) * w a +
        ∫ t in a..b, (Chebyshev.theta t - t) * g t := by
  have hθeq : GoldbachMertensSum.theta = Chebyshev.theta :=
    funext PsiTheta.theta_sum_eq_chebyshev
  have hdiff : (∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / p) =
      primeSum b - primeSum a := by
    unfold primeSum
    have heq : (Finset.Ioc 0 ⌊b⌋₊).filter Nat.Prime =
        (Finset.Ioc 0 ⌊a⌋₊).filter Nat.Prime ∪ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
      rw [← Finset.filter_union, Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.floor_mono hab)]
    have hd := (Finset.Ioc_disjoint_Ioc_of_le (le_refl ⌊a⌋₊)).mono
      (Finset.filter_subset Nat.Prime (Finset.Ioc 0 ⌊a⌋₊))
      (Finset.filter_subset Nat.Prime (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊))
    rw [heq, Finset.sum_union hd]
    ring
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

private lemma tendsto_theta_boundary :
    Tendsto (fun b : ℝ => (Chebyshev.theta b - b) * w b) atTop (𝓝 0) := by
  have hzero : Tendsto (fun b : ℝ => (10 : ℝ) / b ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
    have hp : Tendsto (fun b : ℝ => b ^ (1 / 4 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num)
    exact tendsto_const_nhds.div_atTop hp
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [eventually_ge_atTop ((10 : ℝ) ^ (8 : ℕ))] with b hb
  have hb0 : 0 < b := by linarith [show (0 : ℝ) < 10 ^ (8 : ℕ) by positivity]
  have hb1 : 1 < b := by linarith [show (1 : ℝ) < 10 ^ (8 : ℕ) by norm_num]
  have hb2 : 2 ≤ b := by linarith [show (2 : ℝ) ≤ 10 ^ (8 : ℕ) by norm_num]
  have hb73 : (73.2 : ℝ) ≤ b := (by norm_num : (73.2 : ℝ) ≤ 10 ^ (8 : ℕ)).trans hb
  have hLb : 0 < Real.log b := Real.log_pos hb1
  have hLb1 : 1 ≤ Real.log b := (Real.le_log_iff_exp_le hb0).mpr
    (Real.exp_one_lt_d9.le.trans ((by norm_num : (2.7182818286 : ℝ) ≤ 10 ^ (8 : ℕ)).trans hb))
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb0
  have hsch := schoenfeld_psi_all hb73
  have hsub := PsiTheta.bound hb2
  have hlog6 : Real.log b ≤ 6 * b ^ (1 / 6 : ℝ) := by
    have he := Real.add_one_le_exp (Real.log b / 6)
    rw [Real.rpow_def_of_pos hb0, mul_one_div]
    linarith only [he]
  have hlog4 : Real.log b ≤ 4 * b ^ (1 / 4 : ℝ) := by
    have he := Real.add_one_le_exp (Real.log b / 4)
    rw [Real.rpow_def_of_pos hb0, mul_one_div]
    linarith only [he]
  have hpp : Chebyshev.psi b - Chebyshev.theta b ≤ 14 * Real.sqrt b := by
    have h1 : Real.log 4 * Real.sqrt b ≤ 2 * Real.sqrt b :=
      mul_le_mul_of_nonneg_right (log_four_le.trans (by norm_num)) hsb.le
    have h2 : 2 * b ^ (1 / 3 : ℝ) * Real.log b ≤ 2 * b ^ (1 / 3 : ℝ) * (6 * b ^ (1 / 6 : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog6 (by positivity)
    have h3 : b ^ (1 / 3 : ℝ) * b ^ (1 / 6 : ℝ) = Real.sqrt b := by
      rw [← Real.rpow_add hb0, Real.sqrt_eq_rpow]
      norm_num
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
    rw [← Real.rpow_add hb0, Real.sqrt_eq_rpow]
    norm_num
  have h1 : (Real.sqrt b * (Real.log b) ^ 2 / 24 + 14 * Real.sqrt b) * w b ≤
      10 / b ^ (1 / 4 : ℝ) := by
    have hw_rew : (Real.sqrt b * (Real.log b) ^ 2 / 24 + 14 * Real.sqrt b) * w b =
        Real.log b / (24 * Real.sqrt b) + 14 / (Real.sqrt b * Real.log b) := by
      unfold w
      field_simp [hb0.ne', hLb.ne', hsb.ne']
      nlinarith only [Real.sq_sqrt hb0.le]
    rw [hw_rew]
    have ht1 : Real.log b / (24 * Real.sqrt b) ≤ 1 / b ^ (1 / 4 : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hb0 _)]
      nlinarith only [hlog4, hq, Real.rpow_pos_of_pos hb0 (1 / 4 : ℝ)]
    have hb4_le : (100 : ℝ) ≤ b ^ (1 / 4 : ℝ) :=
      rpow_lb (by positivity) hb (by norm_num) (by norm_num) (by norm_num)
    have ht2 : 14 / (Real.sqrt b * Real.log b) ≤ 9 / b ^ (1 / 4 : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hb0 _)]
      have hs1 : Real.sqrt b ≤ Real.sqrt b * Real.log b :=
        le_mul_of_one_le_right hsb.le hLb1
      have h9 : 14 * b ^ (1 / 4 : ℝ) ≤ 9 * Real.sqrt b := by
        nlinarith only [hq, hb4_le, Real.rpow_pos_of_pos hb0 (1 / 4 : ℝ)]
      nlinarith only [h9, hs1]
    have h10 : (1 : ℝ) / b ^ (1 / 4 : ℝ) + 9 / b ^ (1 / 4 : ℝ) = 10 / b ^ (1 / 4 : ℝ) := by ring
    linarith only [ht1, ht2, h10]
  exact (mul_le_mul_of_nonneg_right hθ_abs (by unfold w; positivity)).trans h1

private lemma tendsto_zero_tail_b :
    Tendsto (fun b : ℝ => (1 / 20 : ℝ) * (1 / Real.sqrt b) *
      (1 / Real.log b + 1 / (Real.log b) ^ 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun b : ℝ => 1 / Real.sqrt b) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have h2 : Tendsto (fun b : ℝ => 1 / Real.log b) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have h3 : Tendsto (fun b : ℝ => 1 / (Real.log b) ^ 2) atTop (𝓝 0) := by
    have := h2.mul h2
    simp only [mul_zero] at this
    refine this.congr fun b => by ring
  have h := ((tendsto_const_nhds (x := (1 / 20 : ℝ))).mul h1).mul (h2.add h3)
  simpa using h

private lemma psi_range {x : ℝ} (hlo : (10 : ℝ) ^ (8 : ℕ) ≤ x)
    (hhi : x ≤ (10 : ℝ) ^ (12 : ℕ)) : |Chebyshev.psi x - x| ≤ 0.94 * √x := by
  by_cases h : x ≤ (10 : ℝ) ^ (10 : ℕ)
  · exact (Conjectures.Cuts.Taska94d632967570e9e5d4aeac8 x hlo h).1
  · have h1 := (not_le.mp h).le
    by_cases c1 : x ≤ (25 : ℝ) * (10 : ℝ) ^ (9 : ℕ)
    · exact Conjectures.Cuts.Task1a84cf0e5a18f577266c9f75 x h1 c1
    · by_cases c2 : x ≤ (5 : ℝ) * (10 : ℝ) ^ (10 : ℕ)
      · exact Conjectures.Cuts.Task37c554ff148b52930367d702 x (not_le.mp c1) c2
      · have hlow : ((49863999504 : ℕ) : ℝ) ≤ x :=
          (by norm_num : ((49863999504 : ℕ) : ℝ) ≤ (5 : ℝ) * (10 : ℝ) ^ (10 : ℕ)).trans (not_le.mp c2).le
        have hhigh : x ≤ ((1000002830352 : ℕ) : ℝ) :=
          hhi.trans (by norm_num : (10 : ℝ) ^ (12 : ℕ) ≤ ((1000002830352 : ℕ) : ℝ))
        exact (W11bLeaf.both.comp (Psi12.range4.comp (Psi13.range4.comp (Psi14.rangeA.comp (Psi14.rangeB.comp Psi14.rangeC))))) x hlow hhigh

theorem mertens_E2p_upper {x : ℝ} (hlo : (10 : ℝ) ^ (8 : ℕ) ≤ x)
    (hhi : x ≤ (10 : ℝ) ^ (12 : ℕ)) :
    Mertens.E₂p x ≤ 2 / (Real.sqrt x * Real.log x) := by
  have hx0 : 0 < x := by linarith [show (0 : ℝ) < 10 ^ (8 : ℕ) by positivity]
  have hx1 : 1 < x := by linarith [show (1 : ℝ) < 10 ^ (8 : ℕ) by norm_num]
  have hx2 : 2 ≤ x := by linarith [show (2 : ℝ) ≤ 10 ^ (8 : ℕ) by norm_num]
  have hLx : 0 < Real.log x := Real.log_pos hx1
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have htend : Tendsto (fun b : ℝ =>
      Mertens.E₂p b - (Chebyshev.theta b - b) * w b +
        (1 / 20 : ℝ) * (1 / Real.sqrt b) * (1 / Real.log b + 1 / (Real.log b) ^ 2) +
        2 / (Real.sqrt x * Real.log x)) atTop (𝓝 (2 / (Real.sqrt x * Real.log x))) := by
    have hE : Tendsto Mertens.E₂p atTop (𝓝 0) := (isLittleO_one_iff ℝ).mp Mertens.E₂p.bound'
    have h0 := ((hE.sub tendsto_theta_boundary).add tendsto_zero_tail_b).add
      (tendsto_const_nhds (x := 2 / (Real.sqrt x * Real.log x)))
    simpa using h0
  apply ge_of_tendsto htend
  filter_upwards [eventually_ge_atTop ((10 : ℝ) ^ (16 : ℕ))] with b hb
  have hxb : x ≤ b := hhi.trans ((by norm_num : (10 : ℝ) ^ (12 : ℕ) ≤ 10 ^ (16 : ℕ)).trans hb)
  have hA := abel_error hx2 hxb
  have hIψ : IntervalIntegrable (fun t => Chebyshev.psi t * g t) volume x b :=
    integrable_mono_mul_g (fun _ _ _ _ h => Chebyshev.psi_mono h) hx2 hxb
  have hIθ : IntervalIntegrable (fun t => Chebyshev.theta t * g t) volume x b :=
    integrable_mono_mul_g (fun _ _ _ _ h => Chebyshev.theta_mono h) hx2 hxb
  have hIt : IntervalIntegrable (fun t => t * g t) volume x b :=
    integrable_mono_mul_g (fun _ _ _ _ h => h) hx2 hxb
  have hIψs : IntervalIntegrable (fun t => Chebyshev.psi (Real.sqrt t) * g t) volume x b :=
    integrable_mono_mul_g (fun _ _ _ _ h => Chebyshev.psi_mono (Real.sqrt_le_sqrt h)) hx2 hxb
  have hIθc : IntervalIntegrable (fun t => Chebyshev.theta (t ^ (1 / 3 : ℝ)) * g t) volume x b :=
    integrable_mono_mul_g
      (fun _ ha _ _ h => Chebyshev.theta_mono (Real.rpow_le_rpow ha h (by norm_num))) hx2 hxb
  have hIodd : IntervalIntegrable (fun t => oddTail 5 t * g t) volume x b := by
    refine (((hIψ.sub hIθ).sub hIψs).sub hIθc).congr ?_
    intro t ht
    rw [Set.uIoc_of_le hxb] at ht
    have ht8 : 8 ≤ t := by linarith [ht.1, show (8 : ℝ) ≤ 10 ^ (8 : ℕ) by norm_num]
    have hsp := psi_sub_theta_split ht8
    change ((Chebyshev.psi t * g t - Chebyshev.theta t * g t) -
      Chebyshev.psi (Real.sqrt t) * g t) - Chebyshev.theta (t ^ (1 / 3 : ℝ)) * g t =
      oddTail 5 t * g t
    linear_combination congrArg (· * g t) hsp
  have hdecomp : -(∫ t in x..b, (Chebyshev.theta t - t) * g t) =
      -(∫ t in x..b, (Chebyshev.psi t - t) * g t) +
        (∫ t in x..b, Chebyshev.psi (Real.sqrt t) * g t) +
        (∫ t in x..b, Chebyshev.theta (t ^ (1 / 3 : ℝ)) * g t) +
        (∫ t in x..b, oddTail 5 t * g t) := by
    have h1 : (∫ t in x..b, (Chebyshev.psi t - t) * g t) -
        (∫ t in x..b, (Chebyshev.theta t - t) * g t) =
        ∫ t in x..b, (Chebyshev.psi t - Chebyshev.theta t) * g t := by
      have hL1 : IntervalIntegrable (fun t => (Chebyshev.psi t - t) * g t) volume x b := by
        simpa [sub_mul] using hIψ.sub hIt
      have hL2 : IntervalIntegrable (fun t => (Chebyshev.theta t - t) * g t) volume x b := by
        simpa [sub_mul] using hIθ.sub hIt
      rw [← intervalIntegral.integral_sub hL1 hL2]
      refine intervalIntegral.integral_congr fun t _ => by ring
    have h2 : (∫ t in x..b, (Chebyshev.psi t - Chebyshev.theta t) * g t) =
        (∫ t in x..b, Chebyshev.psi (Real.sqrt t) * g t) +
          (∫ t in x..b, Chebyshev.theta (t ^ (1 / 3 : ℝ)) * g t) +
          (∫ t in x..b, oddTail 5 t * g t) := by
      rw [← intervalIntegral.integral_add hIψs hIθc,
        ← intervalIntegral.integral_add (hIψs.add hIθc) hIodd]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hxb] at ht
      have ht8 : 8 ≤ t := by linarith [ht.1, show (8 : ℝ) ≤ 10 ^ (8 : ℕ) by norm_num]
      rw [psi_sub_theta_split ht8]
      ring
    linarith only [h1, h2]
  have hsp_x := psi_sub_theta_split (t := x) (by linarith [show (8 : ℝ) ≤ 10 ^ (8 : ℕ) by norm_num])
  have hEndPsi : (Chebyshev.psi x - x) * w x ≤ 0.94 / (Real.sqrt x * Real.log x) := by
    have hp := (abs_le.mp (psi_range hlo hhi)).2
    have hmul := mul_le_mul_of_nonneg_right hp (show 0 ≤ w x by unfold w; positivity)
    refine hmul.trans_eq ?_
    unfold w
    field_simp [hx0.ne', hLx.ne', hsx.ne']
    nlinarith only [Real.sq_sqrt hx0.le]
  have hP2 := psi_tail_integral_bound hlo hxb
  have hP3A := psi_sqrt_part_bound hlo hhi hb
  have hP3B := theta_cbrt_part_bound hlo hxb
  have hP3C := oddTail_part_bound hlo hxb
  have hCoeff : totalCoeff x / (Real.sqrt x * Real.log x) ≤ 2 / (Real.sqrt x * Real.log x) :=
    div_le_div_of_nonneg_right (totalCoeff_le_two hlo hhi) (by positivity)
  have hE_eq : Mertens.E₂p x =
      Mertens.E₂p b - (Chebyshev.theta b - b) * w b +
        (Chebyshev.psi x - x) * w x +
        (-∫ t in x..b, (Chebyshev.psi t - t) * g t) +
        (-Chebyshev.psi (Real.sqrt x) * w x + ∫ t in x..b, Chebyshev.psi (Real.sqrt t) * g t) +
        (-Chebyshev.theta (x ^ (1 / 3 : ℝ)) * w x +
          ∫ t in x..b, Chebyshev.theta (t ^ (1 / 3 : ℝ)) * g t) +
        (-oddTail 5 x * w x + ∫ t in x..b, oddTail 5 t * g t) := by
    have hθx : (Chebyshev.theta x - x) * w x =
        (Chebyshev.psi x - x) * w x - Chebyshev.psi (Real.sqrt x) * w x -
          Chebyshev.theta (x ^ (1 / 3 : ℝ)) * w x - oddTail 5 x * w x := by
      linear_combination -congrArg (· * w x) hsp_x
    linarith only [hA, hdecomp, hθx]
  have htotal_eq :
      0.94 / (Real.sqrt x * Real.log x) +
        ((1 / 20 : ℝ) * (1 + 1 / Real.log x) + 2.01 / Real.sqrt x) /
          (Real.sqrt x * Real.log x) +
        ((1 - 2 / Real.log x + 8 / (Real.log x) ^ 2 - 48 / (Real.log x) ^ 3 +
            384 / (Real.log x) ^ 4) +
          (0.94 + 0.94 * (4 / 3 : ℝ)) / x ^ (1 / 4 : ℝ) + 0.0008) /
          (Real.sqrt x * Real.log x) +
        ((1 / 2 : ℝ) / x ^ (1 / 6 : ℝ) +
          (Real.log x * (Real.log x + 11 / 5)) / (60 * 3.14 * x ^ (1 / 3 : ℝ)) +
          ((Real.log x) ^ 2 / (72 * 3.14) + 1.39) / x ^ (1 / 3 : ℝ) +
          (2 / 3 : ℝ) * Real.log x / x ^ (7 / 18 : ℝ)) /
          (Real.sqrt x * Real.log x) +
        (1.39 * (5 / 4 : ℝ) / x ^ (3 / 10 : ℝ) +
          1.39 * (7 / 6 : ℝ) / x ^ (5 / 14 : ℝ) +
          1.39 * (9 / 8 : ℝ) / x ^ (7 / 18 : ℝ) +
          1.39 * (11 / 10 : ℝ) / x ^ (9 / 22 : ℝ) +
          (1 + 1 / Real.log x) * (13 / 12 : ℝ) * Real.log x / x ^ (11 / 26 : ℝ)) /
          (Real.sqrt x * Real.log x) =
      totalCoeff x / (Real.sqrt x * Real.log x) := by
    unfold totalCoeff
    ring
  linarith only [hE_eq, hEndPsi, hP2, hP3A, hP3B, hP3C, htotal_eq, hCoeff]

open private MertensMiddleMesh.cert1000000 from Conjectures.Cuts.Task405ad22f3ddbf08b772029c0

private theorem strict_upper_small {x : ℝ} (hlo : 22000 < x) (hhi : x ≤ 10 ^ (9 : ℕ)) :
    strictSum x ≤ Real.log (Real.log x) + mertensConstant + 2 / (Real.sqrt x * Real.log x) := by
  by_cases h : x ≤ (10 : ℝ) ^ (6 : ℕ)
  · have hmesh := (MertensMiddleMesh.cert1000000.2.2.2 x hlo (by norm_num at h ⊢; exact h)).2
    change strictSum x ≤ Real.log (Real.log x) + 0.261497 + 2 / (Real.sqrt x * Real.log x) at hmesh
    have hc : 0.261497 ≤ mertensConstant := Conjectures.Goldbach.MertensSmallRangeCert.1.1
    linarith only [hmesh, hc]
  · exact (Conjectures.Cuts.Task13c79ee6587a766928235438 x (not_le.mp h) hhi).2

private theorem inclusive_upper {x : ℝ} (hlo : (10 : ℝ) ^ (8 : ℕ) ≤ x)
    (hhi : x ≤ (10 : ℝ) ^ (12 : ℕ)) :
    primeSum x ≤ Real.log (Real.log x) + mertensConstant + 2 / (Real.sqrt x * Real.log x) := by
  have he := mertens_E2p_upper hlo hhi
  change primeSum x - Real.log (Real.log x) - Mertens.M ≤ _ at he
  rw [← MertensLowerTransfer.constant_eq] at he
  linarith only [he]

private theorem integer_upper (m : ℕ) (hlo : 22026 ≤ m) (hhi : m < 10 ^ 12) :
    (∑ p ∈ (Finset.range (m + 1)).filter Nat.Prime, (1 : ℝ) / p) ≤
      Real.log (Real.log m) + mertensConstant + 2 / (Real.sqrt m * Real.log m) := by
  by_cases hm : 10 ^ 8 ≤ m
  · have he := inclusive_upper (x := m) (by exact_mod_cast hm) (by exact_mod_cast hhi.le)
    unfold MertensLowerTransfer.primeSum at he
    rw [Nat.floor_natCast] at he
    have hsets : (Finset.range (m + 1)).filter Nat.Prime = (Finset.Ioc 0 m).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc, Nat.lt_succ_iff]
      exact ⟨fun h => ⟨⟨h.2.pos, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
    rwa [hsets]
  · have hmlo : (22026 : ℝ) ≤ m := by exact_mod_cast hlo
    have hmhi : (m : ℝ) + 1 ≤ (10 : ℝ) ^ (9 : ℕ) := by
      exact_mod_cast (show m + 1 ≤ 10 ^ 9 by omega)
    have hm0 : (0 : ℝ) < m := by linarith
    have hlog : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
    have hc : ContinuousAt (fun x : ℝ => Real.log (Real.log x) + mertensConstant +
        2 / (Real.sqrt x * Real.log x)) (m : ℝ) :=
      (((Real.continuousAt_log hlog.ne').comp (Real.continuousAt_log hm0.ne')).add
        continuousAt_const).add (continuousAt_const.div
          (Real.continuous_sqrt.continuousAt.mul (Real.continuousAt_log hm0.ne'))
          (mul_pos (Real.sqrt_pos.mpr hm0) hlog).ne')
    apply ge_of_tendsto (hc.continuousWithinAt (s := Set.Ioi (m : ℝ)))
    have hlt : ∀ᶠ x : ℝ in 𝓝[>] (m : ℝ), x < (m : ℝ) + 1 :=
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by linarith))
    filter_upwards [self_mem_nhdsWithin, hlt] with x hxlo hxhi
    change (m : ℝ) < x at hxlo
    have hx := strict_upper_small (x := x) (by linarith) (hxhi.le.trans hmhi)
    unfold MertensLowerTransfer.strictSum at hx
    have he : ⌈x⌉₊ = m + 1 := (Nat.ceil_eq_iff (by omega)).mpr
      ⟨by simpa using hxlo, by exact_mod_cast hxhi.le⟩
    rwa [he] at hx

end MertensMidUpper

private theorem midUpper :
    let M0 : ℝ := Real.eulerMascheroniConstant + ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ)); ∀ x : ℝ, Real.exp 10 < x → x ≤ (10 : ℝ) ^ 12 → (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤ Real.log (Real.log x) + M0 + 2 / (Real.sqrt x * Real.log x) := by
  intro M0 x hlo hhi
  by_cases h : (10 : ℝ) ^ (8 : ℕ) ≤ x
  · have hx0 : 0 < x := lt_of_lt_of_le (by positivity : (0 : ℝ) < 10 ^ (8 : ℕ)) h
    exact (MertensMidUpper.MertensLowerTransfer.strict_le_inclusive x hx0).trans
      (MertensMidUpper.inclusive_upper h hhi)
  · have hexp : (22000 : ℝ) < Real.exp 10 := by
      have he := pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by decide : 10 ≠ 0)
      rw [← Real.exp_nat_mul] at he
      norm_num at he ⊢
      linarith only [he]
    exact MertensMidUpper.strict_upper_small (hexp.trans hlo) ((not_le.mp h).le.trans (by norm_num))

section

namespace MertensOuterSquare

open Real Finset

noncomputable abbrev M : ℝ :=
  Real.eulerMascheroniConstant + ∑' p : Nat.Primes,
    (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ))

noncomputable def sumBelow (n : ℕ) : ℝ :=
  ∑ p ∈ (range n).filter Nat.Prime, 1 / (p : ℝ)

noncomputable def squareSum (a b : ℕ) : ℝ :=
  ∑ p ∈ (Ico a b).filter Nat.Prime, 1 / (p : ℝ)^2

def enclosure : Prop :=
  ∀ n : ℕ, 1000000 < n → n ≤ 10^9 →
    log (log (n : ℝ)) + M - 2.964e-6 / log n ≤ sumBelow n ∧
    sumBelow n ≤ log (log (n : ℝ)) + M + 2 / (√(n : ℝ) * log n)

theorem sumBelow_increment {a b : ℕ} (hab : a ≤ b) :
    sumBelow b - sumBelow a = ∑ p ∈ (Ico a b).filter Nat.Prime, 1 / (p : ℝ) := by
  have hI : range b = range a ∪ Ico a b := by
    ext p
    simp only [mem_union, mem_range, mem_Ico]
    omega
  have hd : Disjoint ((range a).filter Nat.Prime) ((Ico a b).filter Nat.Prime) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have ha := mem_range.mp (mem_filter.mp hp).1
    have hb := (mem_Ico.mp (mem_filter.mp hq).1).1
    omega
  unfold sumBelow
  rw [hI, filter_union, sum_union hd]
  ring

theorem squareSum_union {a b c : ℕ} (ab : a ≤ b) (bc : b ≤ c) :
    squareSum a c = squareSum a b + squareSum b c := by
  unfold squareSum
  rw [← Ico_union_Ico_eq_Ico ab bc, filter_union]
  exact sum_union ((Ico_disjoint_Ico_consecutive a b c).mono (filter_subset ..) (filter_subset ..))

private theorem logStep {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b-a)/b ≤ log b-log a := by
  have hb : 0 < b := ha.trans_le hab
  have h := log_le_sub_one_of_pos (div_pos ha hb)
  rw [log_div ha.ne' hb.ne'] at h
  rw [sub_div, div_self hb.ne']
  linarith only [h]

private theorem log_lower {x : ℝ} (hx : 1000000 ≤ x) : (13 : ℝ) ≤ log x := by
  apply (le_log_iff_exp_le (by linarith only [hx])).2
  calc
    exp (13:ℝ) = exp 1 ^ (13:ℕ) := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ (2.72:ℝ)^13 :=
      pow_le_pow_left₀ (Real.exp_nonneg _) (by linarith only [Real.exp_one_lt_d9]) _
    _ ≤ 1000000 := by norm_num
    _ ≤ x := hx

theorem log_upper {b k : ℕ} (hb : 0 < b)
    (hle : (b : ℝ) ≤ (2.7182818283 : ℝ)^k) : log b ≤ k := by
  have hp : (0 : ℝ) < b := by exact_mod_cast hb
  apply (log_le_iff_le_exp hp).2
  calc
    _ ≤ (2.7182818283 : ℝ)^k := hle
    _ ≤ (exp 1)^k := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le _
    _ = _ := by simp only [← exp_nat_mul, mul_one]

noncomputable def bound (a b k : ℕ) : ℝ :=
  (((b : ℝ)-a)/(b*k) - 2/13000 - 2.964e-6/13)/b

theorem interval_lower {a b k : ℕ} (data : enclosure)
    (ha : 1000000 < a) (hab : a < b) (hb : b ≤ 10^9)
    (hk : 0 < k) (hLogB : log (b:ℝ) ≤ k) :
    bound a b k ≤ squareSum a b := by
  have haR : (1000000 : ℝ) ≤ a := by exact_mod_cast ha.le
  have haq : (0 : ℝ) < a := by linarith only [haR]
  have habR : (a:ℝ) ≤ b := by exact_mod_cast hab.le
  have hbq : (0 : ℝ) < b := haq.trans_le habR
  have hA := log_lower haR
  have hB := hA.trans (Real.log_le_log haq habR)
  have hLogA : 0 < log (a:ℝ) := by linarith only [hA]
  have hLogBPos : 0 < log (b:ℝ) := by linarith only [hB]
  have hstep₁ := logStep haq habR
  have hstep₂ := logStep hLogA (Real.log_le_log haq habR)
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hstep : ((b:ℝ)-a)/(b*k) ≤ log (log (b:ℝ))-log (log (a:ℝ)) := by
    rw [← div_div]
    apply (div_le_div_of_nonneg_left (div_nonneg (sub_nonneg.mpr habR) hbq.le) hLogBPos hLogB).trans
    exact (div_le_div_of_nonneg_right hstep₁ hLogBPos.le).trans hstep₂
  have hSqrt : (1000 : ℝ) ≤ √(a:ℝ) := Real.le_sqrt_of_sq_le
    ((by norm_num : (1000:ℝ)^2 ≤ 1000000).trans haR)
  have hupper : (2 : ℝ)/(√(a:ℝ)*log (a:ℝ)) ≤ 2/13000 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (by
        calc
          (13000 : ℝ) = 1000 * 13 := by norm_num
          _ ≤ _ := mul_le_mul hSqrt hA (by norm_num) (Real.sqrt_nonneg _))
  have hlower : (2.964e-6 : ℝ)/log (b:ℝ) ≤ 2.964e-6/13 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hB
  have hu := (data a ha (hab.le.trans hb)).2
  have hl := (data b (ha.trans hab) hb).1
  have hmass := sumBelow_increment hab.le
  have hsum : ((b:ℝ)-a)/(b*k) - 2/13000 - 2.964e-6/13 ≤
      ∑ p ∈ (Ico a b).filter Nat.Prime, 1 / (p : ℝ) := by
    rw [← hmass]
    linarith only [hstep, hupper, hlower, hu, hl]
  unfold bound squareSum
  apply (div_le_div_of_nonneg_right hsum hbq.le).trans
  rw [sum_div]
  apply sum_le_sum
  intro p hp
  have hPrime := (mem_filter.mp hp).2
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hPrime.pos
  have hpb : (p : ℝ) ≤ b := by
    exact_mod_cast (mem_Ico.mp (mem_filter.mp hp).1).2.le
  have hr := div_le_div_of_nonneg_left (show 0 ≤ (1 : ℝ) / p by positivity) hp0 hpb
  exact hr.trans_eq (by ring)

end MertensOuterSquare

end

section

namespace MertensOuterSquare

abbrev H : ℕ := 8331970

private theorem row0 (data : enclosure) : (99591641307313 / 14396535562545500000000 : ℝ) ≤ squareSum 1000001 1125002 := by
  have hil := interval_lower (a := 1000001) (b := 1125002) (k := 14) data
    (by decide) (by decide) (by decide) (by decide)
    (log_upper (by decide) (by norm_num))
  norm_num [bound] at hil ⊢
  exact hil

private theorem partial0 (data : enclosure) : (99591641307313 / 14396535562545500000000 : ℝ) ≤ squareSum 1000001 1125002 := by
  exact row0 data

private theorem row1 (data : enclosure) : (1721262394403 / 300340168947000000000 : ℝ) ≤ squareSum 1125002 1265628 := by
  have hil := interval_lower (a := 1125002) (b := 1265628) (k := 15) data
    (by decide) (by decide) (by decide) (by decide)
    (log_upper (by decide) (by norm_num))
  norm_num [bound] at hil ⊢
  exact hil

private theorem partial1 (data : enclosure) : (240402574283263376976889 / 19005968892775424858789400000000 : ℝ) ≤ squareSum 1000001 1265628 := by
  rw [squareSum_union (b := 1125002) (by decide) (by decide)]
  have h := add_le_add (partial0 data) (row1 data)
  norm_num at h ⊢
  exact h

private theorem row2 (data : enclosure) : (12586710852683 / 2470768906398000000000 : ℝ) ≤ squareSum 1265628 1423832 := by
  have hil := interval_lower (a := 1265628) (b := 1423832) (k := 15) data
    (by decide) (by decide) (by decide) (by decide)
    (log_upper (by decide) (by norm_num))
  norm_num [bound] at hil ⊢
  exact hil

private theorem partial2 (data : enclosure) : (106820748780201865875717073024533049 / 6020430381568864538636014027717254000000000 : ℝ) ≤ squareSum 1000001 1423832 := by
  rw [squareSum_union (b := 1265628) (by decide) (by decide)]
  have h := add_le_add (partial1 data) (row2 data)
  norm_num at h ⊢
  exact h

private theorem row3 (data : enclosure) : (28320180292981 / 6254141603151000000000 : ℝ) ≤ squareSum 1423832 1601812 := by
  have hil := interval_lower (a := 1423832) (b := 1601812) (k := 15) data
    (by decide) (by decide) (by decide) (by decide)
    (log_upper (by decide) (by norm_num))
  norm_num [bound] at hil ⊢
  exact hil

private theorem partial3 (data : enclosure) : (21501840073676219613578846890998720709394636707 / 965451900467797054055687044876207986679576086000000000 : ℝ) ≤ squareSum 1000001 1601812 := by
  rw [squareSum_union (b := 1423832) (by decide) (by decide)]
  have h := add_le_add (partial2 data) (row3 data)
  norm_num at h ⊢
  exact h

private theorem row4 (data : enclosure) : (127440485567303 / 31661609435829750000000 : ℝ) ≤ squareSum 1601812 1802039 := by
  have hil := interval_lower (a := 1601812) (b := 1802039) (k := 15) data
    (by decide) (by decide) (by decide) (by decide)
    (log_upper (by decide) (by norm_num))
  norm_num [bound] at hil ⊢
  exact hil

private theorem partial4 (data : enclosure) : (16488626083115913534257714097005675872739106598377312670127 / 627030994906481391482418473047436338944870853399904608561200000000 : ℝ) ≤ squareSum 1000001 1802039 := by
  rw [squareSum_union (b := 1601812) (by decide) (by decide)]
  have h := add_le_add (partial3 data) (row4 data)
  norm_num at h ⊢
  exact h

private theorem row5 (data : enclosure) : (23895050387573 / 6678621563958500000000 : ℝ) ≤ squareSum 1802039 2027294 := by
  have hil := interval_lower (a := 1802039) (b := 2027294) (k := 15) data
    (by decide) (by decide) (by decide) (by decide)
    (log_upper (by decide) (by norm_num))
  norm_num [bound] at hil ⊢
  exact hil

private theorem partial5 (data : enclosure) : (96234023797389938785719528896419013941817586157471197511391902505159767 / 3221309787579060767869682279400031355048429908188825764510548686508854000000000 : ℝ) ≤ squareSum 1000001 2027294 := by
  rw [squareSum_union (b := 1802039) (by decide) (by decide)]
  have h := add_le_add (partial4 data) (row5 data)
  norm_num at h ⊢
  exact h

private theorem row6 (data : enclosure) : (80645835495281 / 25357896809875500000000 : ℝ) ≤ squareSum 2027294 2280706 := by
  have hil := interval_lower (a := 2027294) (b := 2280706) (k := 15) data
    (by decide) (by decide) (by decide) (by decide)
    (log_upper (by decide) (by norm_num))
  norm_num [bound] at hil ⊢
  exact hil

private theorem partial6 (data : enclosure) : (27693104248838531242464143207759665532190221039315747203800367976507306687319308687 / 837801448062274765126206909773454444803048761647861417517521486577343544327029617200000000 : ℝ) ≤ squareSum 1000001 2280706 := by
  rw [squareSum_union (b := 2027294) (by decide) (by decide)]
  have h := add_le_add (partial5 data) (row6 data)
  norm_num at h ⊢
  exact h

private theorem row7 (data : enclosure) : (36290690747543 / 12837442764948750000000 : ℝ) ≤ squareSum 2280706 2565795 := by
  have hil := interval_lower (a := 2280706) (b := 2565795) (k := 15) data
    (by decide) (by decide) (by decide) (by decide)
    (log_upper (by decide) (by norm_num))
  norm_num [bound] at hil ⊢
  exact hil

private theorem partial7 (data : enclosure) : (7329782222938184483264574584109941505107019079233463987812864042035607703231300905916225149389 / 204277837376840173386482575955394538411549869608022635954387418251597160870909673250106349290000000000 : ℝ) ≤ squareSum 1000001 2565795 := by
  rw [squareSum_union (b := 2280706) (by decide) (by decide)]
  have h := add_le_add (partial6 data) (row7 data)
  norm_num at h ⊢
  exact h

private theorem row8 (data : enclosure) : (392567410127 / 156224957070000000000 : ℝ) ≤ squareSum 2565795 2886520 := by
  have hil := interval_lower (a := 2565795) (b := 2886520) (k := 15) data
    (by decide) (by decide) (by decide) (by decide)
    (log_upper (by decide) (by norm_num))
  norm_num [bound] at hil ⊢
  exact hil

private theorem partial8 (data : enclosure) : (662741827695037258795171540065164466612356230930320258501898404023266066161860622581004863862901 / 17261477258342994651157777668230838495775963981877912738145736842259960093591867389633986515005000000000 : ℝ) ≤ squareSum 1000001 2886520 := by
  rw [squareSum_union (b := 2565795) (by decide) (by decide)]
  have h := add_le_add (partial7 data) (row8 data)
  norm_num at h ⊢
  exact h

private theorem row9 (data : enclosure) : (9568840715503 / 4283983883114000000000 : ℝ) ≤ squareSum 2886520 3247336 := by
  have hil := interval_lower (a := 2886520) (b := 3247336) (k := 15) data
    (by decide) (by decide) (by decide) (by decide)
    (log_upper (by decide) (by norm_num))
  norm_num [bound] at hil ⊢
  exact hil

private theorem partial9 (data : enclosure) : (231103664223878212910324724193255405527934227891189915171342588278114657454336056859208459855156789057736633 / 5688299259498478829151248323925401530281423758897841702910062922273045872091412840594980952441464009778890000000000 : ℝ) ≤ squareSum 1000001 3247336 := by
  rw [squareSum_union (b := 2886520) (by decide) (by decide)]
  have h := add_le_add (partial8 data) (row9 data)
  norm_num at h ⊢
  exact h

private theorem row10 (data : enclosure) : (40311379844393 / 21687680281338500000000 : ℝ) ≤ squareSum 3247336 3653254 := by
  have hil := interval_lower (a := 3247336) (b := 3653254) (k := 16) data
    (by decide) (by decide) (by decide) (by decide)
    (log_upper (by decide) (by norm_num))
  norm_num [bound] at hil ⊢
  exact hil

private theorem partial10 (data : enclosure) : (806370088254076905300252795500823917785069311974674345268276211199877157111197239781018167491703485578412858415386767237 / 18979387028396546238741497126922912129375447208377520267084454057274681378023816695400755070211805979085270675442806810000000000 : ℝ) ≤ squareSum 1000001 3653254 := by
  rw [squareSum_union (b := 3247336) (by decide) (by decide)]
  have h := add_le_add (partial9 data) (row10 data)
  norm_num at h ⊢
  exact h

private theorem row11 (data : enclosure) : (6976957860073 / 4222842106980250000000 : ℝ) ≤ squareSum 3653254 4109911 := by
  have hil := interval_lower (a := 3653254) (b := 4109911) (k := 16) data
    (by decide) (by decide) (by decide) (by decide)
    (log_upper (by decide) (by norm_num))
  norm_num [bound] at hil ⊢
  exact hil

private theorem partial11 (data : enclosure) : (495443709393345482665936744017217850802108655862311267731660504553821846667973889202378641376153819538801493167925816062197557677 / 11224670663938615210464512722604173819506451814563499969010141478644528723853728179401551958313783240693107269866640715898512410000000000 : ℝ) ≤ squareSum 1000001 4109911 := by
  rw [squareSum_union (b := 3653254) (by decide) (by decide)]
  have h := add_le_add (partial10 data) (row11 data)
  norm_num at h ⊢
  exact h

private theorem row12 (data : enclosure) : (2040759665007 / 1389579055962500000000 : ℝ) ≤ squareSum 4109911 4623650 := by
  have hil := interval_lower (a := 4109911) (b := 4623650) (k := 16) data
    (by decide) (by decide) (by decide) (by decide)
    (log_upper (by decide) (by norm_num))
  norm_num [bound] at hil ⊢
  exact hil

private theorem partial12 (data : enclosure) : (60632009982980394462788435737637313807274946149982022440108585885002384662025715463021899148956616878651953331133067208257607178761562901 / 1329432539074007160980764614547954697692054820384329290087109345960658689811069973021000844529389309094752347261200283764706587653602450000000000 : ℝ) ≤ squareSum 1000001 4623650 := by
  rw [squareSum_union (b := 4109911) (by decide) (by decide)]
  have h := add_le_add (partial11 data) (row12 data)
  norm_num at h ⊢
  exact h

private theorem row13 (data : enclosure) : (114792857734213 / 87934324992959250000000 : ℝ) ≤ squareSum 4623650 5201607 := by
  have hil := interval_lower (a := 4623650) (b := 5201607) (k := 16) data
    (by decide) (by decide) (by decide) (by decide)
    (log_upper (by decide) (by norm_num))
  norm_num [bound] at hil ⊢
  exact hil

private theorem partial13 (data : enclosure) : (62498509756637079433503754004726726139394556164222934146746850413264615696944233539897257342221226614194294521530184851097903126384354317028209876087 / 1332225104810811881441875309920048524356141156190506002563170200445141690214795532023733665818509172209038301089121003460725204677567035351272348150000000000 : ℝ) ≤ squareSum 1000001 5201607 := by
  rw [squareSum_union (b := 4623650) (by decide) (by decide)]
  have h := add_le_add (partial12 data) (row13 data)
  norm_num at h ⊢
  exact h

private theorem row14 (data : enclosure) : (16142729741909 / 13911485602976000000000 : ℝ) ≤ squareSum 5201607 5851808 := by
  have hil := interval_lower (a := 5201607) (b := 5851808) (k := 16) data
    (by decide) (by decide) (by decide) (by decide)
    (log_upper (by decide) (by norm_num))
  norm_num [bound] at hil ⊢
  exact hil

private theorem partial14 (data : enclosure) : (35658083266999885045952794937376770145057314680800733312148292170515649523783046006438103438494360078959425771704384821390525787596292234006792038911560687267 / 741744591591243181177640749624562279684774328599833954702395389316805280153187009556221133977908987117979661087964025467968180450177886194042892426650850400000000000 : ℝ) ≤ squareSum 1000001 5851808 := by
  rw [squareSum_union (b := 5201607) (by decide) (by decide)]
  have h := add_le_add (partial13 data) (row14 data)
  norm_num at h ⊢
  exact h

private theorem row15 (data : enclosure) : (29056948982163 / 28170766904296250000000 : ℝ) ≤ squareSum 5851808 6583285 := by
  have hil := interval_lower (a := 5851808) (b := 6583285) (k := 16) data
    (by decide) (by decide) (by decide) (by decide)
    (log_upper (by decide) (by norm_num))
  norm_num [bound] at hil ⊢
  exact hil

private theorem partial15 (data : enclosure) : (63142669952264759869171919587231561953111671022054470683938781674842796620508557897104114220451492852014018575619269259692740760024896842389196770973262957664092679777603 / 1285877784137805042448840834876876650221963617488346918515284677659608491768427829118431243073923622914972265683424927753412952153591174816380752905483891131887413909600000000000 : ℝ) ≤ squareSum 1000001 6583285 := by
  rw [squareSum_union (b := 5851808) (by decide) (by decide)]
  have h := add_le_add (partial14 data) (row15 data)
  norm_num at h ⊢
  exact h

private theorem row16 (data : enclosure) : (40861302720941 / 44567038092213000000000 : ℝ) ≤ squareSum 6583285 7406196 := by
  have hil := interval_lower (a := 6583285) (b := 7406196) (k := 16) data
    (by decide) (by decide) (by decide) (by decide)
    (log_upper (by decide) (by norm_num))
  norm_num [bound] at hil ⊢
  exact hil

private theorem partial16 (data : enclosure) : (1500065106439772077702338294403448198440347689461310021073565323058932078584649572552187094781168856094584524046444910572408352186477178829034149379085515526987515550247228205571449 / 29988364305389849645268717385266586550631285987513633037209068658881982573935995872328972850319566263278366705137431847618666944660778797198004730795515097925732831175094643456800000000000 : ℝ) ≤ squareSum 1000001 7406196 := by
  rw [squareSum_union (b := 6583285) (by decide) (by decide)]
  have h := add_le_add (partial15 data) (row16 data)
  norm_num at h ⊢
  exact h

private theorem row17 (data : enclosure) : (183875887384489 / 225620657420733250000000 : ℝ) ≤ squareSum 7406196 8331971 := by
  have hil := interval_lower (a := 7406196) (b := 8331971) (k := 16) data
    (by decide) (by decide) (by decide) (by decide)
    (log_upper (by decide) (by norm_num))
  norm_num [bound] at hil ⊢
  exact hil

private theorem partial17 (data : enclosure) : (105833788488217374840982557105646359081107863217943252390680559600542287790835261706551242965553348448523055692205569881043524282940070214094024421962225629791562539625576965369619944859507206209 / 2081844452170617998303818128085053528164771564649572365390180235146893593882630264442956249223328312846958376135229393014372590590970479584671753023815283984737024969402082518739340159006368800000000000 : ℝ) ≤ squareSum 1000001 8331971 := by
  rw [squareSum_union (b := 7406196) (by decide) (by decide)]
  have h := add_le_add (partial16 data) (row17 data)
  norm_num at h ⊢
  exact h

theorem outer_lower (data : enclosure) :
    (5e-8 : ℝ) ≤ squareSum 1000001 (H+1) := by
  calc
    _ ≤ (105833788488217374840982557105646359081107863217943252390680559600542287790835261706551242965553348448523055692205569881043524282940070214094024421962225629791562539625576965369619944859507206209 / 2081844452170617998303818128085053528164771564649572365390180235146893593882630264442956249223328312846958376135229393014372590590970479584671753023815283984737024969402082518739340159006368800000000000 : ℝ) := by norm_num
    _ ≤ _ := partial17 data

end MertensOuterSquare

end

section

open Finset Real

namespace MertensSquareBudget

def scale : ℕ := 10^18

def basis : ℕ :=
  0x3bfd01c99d32f9bf2d7478a137ab39c4e570e9600c1a386143cf5bee514292077e2ca340a92232423c5b7b0e2427b3516a021b0ab4a017e1e72506c07f1cff615d0c48c8de5c25f386cbe1e2813d21eafe9f512ebb987a0b6b33bcfb7c0eb473afd46cebed88592f41b76b8621cacb3f191e5f4c38a974fb911d791d690befc93f8efa7bfbffe5f01a2df53aedb7c4e15e8ae3dcd429d22eb375917a5fe24244405b0a514d0da596270aa98ec86085e894c17a00

set_option maxRecDepth 8192 in
theorem basis_certificate :
    (List.range 1001).all (fun k => decide (k+1 ∣ basis)) = true := by
  decide +kernel

theorem dvd_basis {p : ℕ} (hp : 0 < p) (hcap : p ≤ 1001) : p ∣ basis := by
  have hm : p-1 ∈ List.range 1001 := List.mem_range.mpr (by omega)
  have ht := List.all_eq_true.mp basis_certificate (p-1) hm
  have he : (p-1)+1 ∣ basis := of_decide_eq_true ht
  simpa only [Nat.sub_add_cancel hp] using he

theorem prime_of_coprime {p : ℕ} (hp : 2 ≤ p) (hcap : p ≤ 1000000)
    (h : p.Coprime basis) : p.Prime := by
  by_contra hp'
  have hsmall := Nat.minFac_sq_le_self (by omega : 0 < p) hp'
  have hprime := Nat.minFac_prime (by omega : p ≠ 1)
  have hcap' : p.minFac ≤ 1001 := by
    by_contra! h
    have hh := Nat.pow_le_pow_left h 2
    norm_num at hh
    omega
  have hd : p.minFac ∣ basis := dvd_basis hprime.pos hcap'
  have hc := Nat.dvd_gcd (Nat.minFac_dvd p) hd
  rw [Nat.coprime_iff_gcd_eq_one.mp h] at hc
  exact hprime.not_dvd_one hc

def charge (p : ℕ) : ℕ :=
  if p.Coprime basis then scale / p^2 else 0

def scan (a : ℕ) : ℕ → ℕ → ℕ
  | 0, total => total
  | len+1, total => scan a len (total + charge (a+len))

theorem scan_sum (a len total : ℕ) :
    scan a len total = total + ∑ p ∈ range len, charge (a+p) := by
  induction len generalizing total with
  | zero => simp [scan]
  | succ len ih =>
    simp only [scan, ih, sum_range_succ]
    omega

theorem scan_Ico {a b total next : ℕ} (_hab : a ≤ b)
    (h : scan a (b-a) total = next) :
    total + ∑ p ∈ Ico a b, charge p = next := by
  rw [scan_sum] at h
  rw [sum_Ico_eq_sum_range]
  simpa only [Nat.add_comm] using h

def BlockSum (a b total : ℕ) : Prop :=
  ∑ p ∈ Ico a b, charge p = total

theorem joinBlock {a b c lo hi : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (lhs : BlockSum a b lo) (rhs : BlockSum b c hi) :
    BlockSum a c (lo + hi) := by
  unfold BlockSum at lhs rhs ⊢
  rw [← Ico_union_Ico_eq_Ico hab hbc, sum_union (Ico_disjoint_Ico_consecutive a b c), lhs, rhs]

def treeScan : ℕ → ℕ → ℕ → ℕ
  | 0, a, len => scan a len 0
  | depth+1, a, len =>
    if len ≤ 1 then scan a len 0
    else treeScan depth a (len/2) +
      treeScan depth (a + len/2) (len - len/2)

theorem treeScan_eq (depth a len : ℕ) :
    treeScan depth a len = ∑ p ∈ Ico a (a+len), charge p := by
  induction depth generalizing a len with
  | zero =>
    have h := scan_Ico (a := a) (b := a+len) (total := 0)
      (by omega) (next := scan a len 0) (by simp)
    simpa [treeScan] using h.symm
  | succ depth ih =>
    rw [treeScan]
    split
    · have h := scan_Ico (a := a) (b := a+len) (total := 0)
        (by omega) (next := scan a len 0) (by simp)
      simpa using h.symm
    · rw [ih, ih]
      have hab : a ≤ a + len / 2 := by omega
      have hbc : a + len / 2 ≤ a + len := by omega
      have heq : a + len/2 + (len - len/2) = a + len := by omega
      rw [heq, ← sum_union (Ico_disjoint_Ico_consecutive a (a+len/2) (a+len))]
      rw [Ico_union_Ico_eq_Ico hab hbc]

theorem checkBlock {a b total : ℕ} (hab : a ≤ b)
    (h : treeScan 11 a (b-a) = total) : BlockSum a b total := by
  rw [treeScan_eq, show a+(b-a)=b by omega] at h
  exact h

abbrev Tail (a total : ℕ) : Prop := BlockSum a 1000001 total

theorem tail_empty : Tail 1000001 0 := by simp [Tail, BlockSum]

noncomputable def realTail (r : ℕ) : ℝ :=
  ∑ p ∈ (Ioc r 1000000).filter Nat.Prime, 1 / (p : ℝ)^2

theorem realTail_lower {r total : ℕ} (hr : 1002 ≤ r) (h : Tail (r+1) total) :
    (total : ℝ) / (scale : ℝ) ≤ realTail r := by
  change ∑ p ∈ Ico (r+1) 1000001, charge p = total at h
  have hInt : Ico (r+1) 1000001 = Ioc r 1000000 := by
    ext p
    simp only [mem_Ico, mem_Ioc]
    omega
  rw [← h, hInt, Nat.cast_sum, sum_div, realTail, sum_filter]
  apply sum_le_sum
  intro p hp
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hp
  have hsc : (0 : ℝ) < (scale : ℝ) := by norm_num [scale]
  by_cases hc : p.Coprime basis
  · have hp2 : 2 ≤ p := by omega
    have hP := prime_of_coprime hp2 h₂ hc
    rw [charge, ite_eq_left hc, ite_eq_left hP]
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hP.pos
    have hf : (↑(scale / p^2 : ℕ) : ℝ) * (p : ℝ)^2 ≤ scale := by
      exact_mod_cast Nat.div_mul_le_self scale (p^2)
    apply (div_le_div_iff₀ hsc (sq_pos_of_pos hp0)).2
    simpa only [one_mul] using hf
  · rw [charge, ite_eq_right hc, Nat.cast_zero, zero_div]
    split <;> positivity

theorem realTail_antitone : Antitone realTail := by
  intro a b hab
  unfold realTail
  exact sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter _ fun _ hp =>
      mem_Ioc.mpr ⟨hab.trans_lt (mem_Ioc.mp hp).1, (mem_Ioc.mp hp).2⟩)
    (fun _ _ _ => by positivity)

theorem norm_budget_grid {y : ℝ} {a b total : ℕ} (hy1 : (a : ℝ) ≤ y) (hy2 : y ≤ b)
    (ha : 0 < a) (hb : 1002 ≤ b) (h : Tail (b+1) total)
    (hnum : (1.00089 : ℝ) ≤ 10.36 * (a : ℝ) * ((total : ℝ) / (scale : ℝ) + 5e-8) + 2.964e-6 * a) :
    1.00089 ≤ 10.36 * y * (realTail ⌊y⌋₊ + 5e-8) + 2.964e-6 * y := by
  have hbFloor : ⌊y⌋₊ ≤ b := by
    have h := Nat.floor_mono (show y ≤ (b : ℝ) from hy2)
    simpa only [Nat.floor_natCast] using h
  have hs := (realTail_lower hb h).trans (realTail_antitone hbFloor)
  have hy : 0 ≤ y := (by positivity : (0 : ℝ) ≤ a).trans hy1
  apply hnum.trans
  gcongr

end MertensSquareBudget

end

section

namespace MertensSquareBudget

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_338001 : BlockSum 338001 340049 1296709128 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_340049 : BlockSum 340049 342097 1418447605 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_342097 : BlockSum 342097 344145 1325269241 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_344145 : BlockSum 344145 346193 1376734884 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_346193 : BlockSum 346193 348241 1360535146 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_348241 : BlockSum 348241 350289 1319944372 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_350289 : BlockSum 350289 352337 1320638679 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_352337 : BlockSum 352337 354385 1353350846 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_354385 : BlockSum 354385 356433 1219509999 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_356433 : BlockSum 356433 358481 1228575910 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_358481 : BlockSum 358481 360529 1199775467 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_360529 : BlockSum 360529 362577 1200686922 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_362577 : BlockSum 362577 364625 1217626036 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_364625 : BlockSum 364625 366673 1204287974 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_366673 : BlockSum 366673 368721 1205952061 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_368721 : BlockSum 368721 370769 1053169371 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_370769 : BlockSum 370769 372817 1106599840 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_372817 : BlockSum 372817 374865 1130552978 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_374865 : BlockSum 374865 376913 1210458672 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_376913 : BlockSum 376913 378961 1064076940 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_378961 : BlockSum 378961 381009 1101347839 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_381009 : BlockSum 381009 383057 1055133051 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_383057 : BlockSum 383057 385105 1105022471 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_385105 : BlockSum 385105 387153 1073313287 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_387153 : BlockSum 387153 389201 1008554322 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_389201 : BlockSum 389201 391249 1096633350 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_391249 : BlockSum 391249 393297 1111120008 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_393297 : BlockSum 393297 395345 1061157141 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_395345 : BlockSum 395345 397393 941877193 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_397393 : BlockSum 397393 399441 1020530127 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_399441 : BlockSum 399441 401489 935505670 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_401489 : BlockSum 401489 403537 919737501 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_403537 : BlockSum 403537 405585 941053261 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_405585 : BlockSum 405585 407633 919465825 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_407633 : BlockSum 407633 409681 970251601 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_409681 : BlockSum 409681 411729 990115508 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_411729 : BlockSum 411729 413777 868933384 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_413777 : BlockSum 413777 415825 987985667 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_415825 : BlockSum 415825 417873 874641775 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_417873 : BlockSum 417873 419921 934724512 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_419921 : BlockSum 419921 421969 857949924 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_421969 : BlockSum 421969 424017 927764105 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_424017 : BlockSum 424017 426065 858100805 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_426065 : BlockSum 426065 428113 849633688 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_428113 : BlockSum 428113 430161 884875251 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_430161 : BlockSum 430161 432209 881848020 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_432209 : BlockSum 432209 434257 868528804 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_434257 : BlockSum 434257 436305 886786175 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_436305 : BlockSum 436305 438353 763453663 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_438353 : BlockSum 438353 440401 818314801 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_440401 : BlockSum 440401 442449 805751871 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_442449 : BlockSum 442449 444497 889884760 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_444497 : BlockSum 444497 446545 750788012 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_446545 : BlockSum 446545 448593 698956719 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_448593 : BlockSum 448593 450641 835919717 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_450641 : BlockSum 450641 452689 764893461 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_452689 : BlockSum 452689 454737 699421891 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_454737 : BlockSum 454737 456785 775087285 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_456785 : BlockSum 456785 458833 711002764 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_458833 : BlockSum 458833 460881 700018391 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_460881 : BlockSum 460881 462929 717160860 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_462929 : BlockSum 462929 464977 757076658 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_464977 : BlockSum 464977 467025 690894677 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_467025 : BlockSum 467025 469073 766842868 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_469073 : BlockSum 469073 471121 732973284 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_471121 : BlockSum 471121 473169 690962559 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_473169 : BlockSum 473169 475217 720522743 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_475217 : BlockSum 475217 477265 718920515 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_477265 : BlockSum 477265 479313 699318750 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_479313 : BlockSum 479313 481361 680431492 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_481361 : BlockSum 481361 483409 678992221 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_483409 : BlockSum 483409 485457 605236448 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_485457 : BlockSum 485457 487505 654773145 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_487505 : BlockSum 487505 489553 678805785 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_489553 : BlockSum 489553 491601 664823472 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_491601 : BlockSum 491601 493649 626297633 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_493649 : BlockSum 493649 495697 682384895 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_495697 : BlockSum 495697 497745 636263573 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_497745 : BlockSum 497745 499793 638986198 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_499793 : BlockSum 499793 501841 621972392 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_501841 : BlockSum 501841 503889 565425574 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_503889 : BlockSum 503889 505937 647190272 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_505937 : BlockSum 505937 507985 587487492 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_507985 : BlockSum 507985 510033 590486914 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_510033 : BlockSum 510033 512081 601151036 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_512081 : BlockSum 512081 514129 596198129 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_514129 : BlockSum 514129 516177 542617020 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_516177 : BlockSum 516177 518225 654280940 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_518225 : BlockSum 518225 520273 556393310 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_520273 : BlockSum 520273 522321 614546800 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_522321 : BlockSum 522321 524369 554933357 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_524369 : BlockSum 524369 526417 575938949 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_526417 : BlockSum 526417 528465 557273958 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_528465 : BlockSum 528465 530513 552849970 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_530513 : BlockSum 530513 532561 545080686 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_532561 : BlockSum 532561 534609 537421963 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_534609 : BlockSum 534609 536657 533194210 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_536657 : BlockSum 536657 538705 529312352 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_538705 : BlockSum 538705 540753 525243482 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_540753 : BlockSum 540753 542801 528027140 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_542801 : BlockSum 542801 544849 510657534 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_544849 : BlockSum 544849 546897 496702608 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_546897 : BlockSum 546897 548945 522908503 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_548945 : BlockSum 548945 550993 522376530 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_550993 : BlockSum 550993 553041 492309496 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_553041 : BlockSum 553041 555089 527722865 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_555089 : BlockSum 555089 557137 491334225 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_557137 : BlockSum 557137 559185 462187211 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_559185 : BlockSum 559185 561233 538521937 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_561233 : BlockSum 561233 563281 464836794 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_563281 : BlockSum 563281 565329 461577735 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_565329 : BlockSum 565329 567377 458413776 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_567377 : BlockSum 567377 569425 482885356 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_569425 : BlockSum 569425 571473 507089230 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_571473 : BlockSum 571473 573521 488145377 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_573521 : BlockSum 573521 575569 442295853 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_575569 : BlockSum 575569 577617 493321688 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_577617 : BlockSum 577617 579665 462863896 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_579665 : BlockSum 579665 581713 459610498 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_581713 : BlockSum 581713 583761 456421524 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_583761 : BlockSum 583761 585809 447353364 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_585809 : BlockSum 585809 587857 496523808 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_587857 : BlockSum 587857 589905 432587131 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_589905 : BlockSum 589905 591953 400919020 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_591953 : BlockSum 591953 594001 452214997 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_594001 : BlockSum 594001 596049 449115563 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_596049 : BlockSum 596049 598097 431999451 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_598097 : BlockSum 598097 600145 409532503 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_600145 : BlockSum 600145 602193 434444723 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_602193 : BlockSum 602193 604241 426032773 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_604241 : BlockSum 604241 606289 423145275 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_606289 : BlockSum 606289 608337 409444718 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_608337 : BlockSum 608337 610385 422924414 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_610385 : BlockSum 610385 612433 433354550 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_612433 : BlockSum 612433 614481 387973282 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_614481 : BlockSum 614481 616529 435489933 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_616529 : BlockSum 616529 618577 409099529 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_618577 : BlockSum 618577 620625 390690383 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_620625 : BlockSum 620625 622673 398481036 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_622673 : BlockSum 622673 624721 385536440 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_624721 : BlockSum 624721 626769 370320427 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_626769 : BlockSum 626769 628817 367900276 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_628817 : BlockSum 628817 630865 362987375 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_630865 : BlockSum 630865 632913 403220518 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_632913 : BlockSum 632913 634961 390608730 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_634961 : BlockSum 634961 637009 383196044 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_637009 : BlockSum 637009 639057 334127007 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_639057 : BlockSum 639057 641105 368543387 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_641105 : BlockSum 641105 643153 351638589 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_643153 : BlockSum 643153 645201 385504709 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_645201 : BlockSum 645201 647249 359175687 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_647249 : BlockSum 647249 649297 373624724 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_649297 : BlockSum 649297 651345 357066787 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_651345 : BlockSum 651345 653393 354798287 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_653393 : BlockSum 653393 655441 375943537 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_655441 : BlockSum 655441 657489 334138197 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_657489 : BlockSum 657489 659537 345917911 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_659537 : BlockSum 659537 661585 371309797 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_661585 : BlockSum 661585 663633 341611734 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_663633 : BlockSum 663633 665681 366701102 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_665681 : BlockSum 665681 667729 332937147 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_667729 : BlockSum 667729 669777 315253544 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_669777 : BlockSum 669777 671825 340059293 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_671825 : BlockSum 671825 673873 357857592 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_673873 : BlockSum 673873 675921 327103242 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_675921 : BlockSum 675921 677969 312099135 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_677969 : BlockSum 677969 680017 362189071 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_680017 : BlockSum 680017 682065 338497701 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_682065 : BlockSum 682065 684113 310724918 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_684113 : BlockSum 684113 686161 334450259 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_686161 : BlockSum 686161 688209 328207988 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_688209 : BlockSum 688209 690257 313672862 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_690257 : BlockSum 690257 692305 313848693 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_692305 : BlockSum 692305 694353 318295062 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_694353 : BlockSum 694353 696401 318512790 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_696401 : BlockSum 696401 698449 320740760 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_698449 : BlockSum 698449 700497 288166867 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_700497 : BlockSum 700497 702545 314925266 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_702545 : BlockSum 702545 704593 315122431 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_704593 : BlockSum 704593 706641 313340623 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_706641 : BlockSum 706641 708689 319483314 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_708689 : BlockSum 708689 710737 301734046 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_710737 : BlockSum 710737 712785 304007625 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_712785 : BlockSum 712785 714833 276773808 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_714833 : BlockSum 714833 716881 310299110 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_716881 : BlockSum 716881 718929 263884559 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_718929 : BlockSum 718929 720977 297097348 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_720977 : BlockSum 720977 723025 293566042 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_723025 : BlockSum 723025 725073 314784962 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_725073 : BlockSum 725073 727121 282608169 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_727121 : BlockSum 727121 729169 284807293 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_729169 : BlockSum 729169 731217 281344390 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_731217 : BlockSum 731217 733265 279789944 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_733265 : BlockSum 733265 735313 296735920 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_735313 : BlockSum 735313 737361 276655674 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_737361 : BlockSum 737361 739409 289752460 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_739409 : BlockSum 739409 741457 257195301 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_741457 : BlockSum 741457 743505 268494124 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_743505 : BlockSum 743505 745553 238131444 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_745553 : BlockSum 745553 747601 269116893 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_747601 : BlockSum 747601 749649 267648718 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_749649 : BlockSum 749649 751697 273268214 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_751697 : BlockSum 751697 753745 270048110 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_753745 : BlockSum 753745 755793 279114010 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_755793 : BlockSum 755793 757841 237418059 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_757841 : BlockSum 757841 759889 270878845 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_759889 : BlockSum 759889 761937 278070963 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_761937 : BlockSum 761937 763985 259369730 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_763985 : BlockSum 763985 766033 266548349 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_766033 : BlockSum 766033 768081 256668506 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_768081 : BlockSum 768081 770129 265425932 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_770129 : BlockSum 770129 772177 257283848 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_772177 : BlockSum 772177 774225 255889491 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_774225 : BlockSum 774225 776273 236248746 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_776273 : BlockSum 776273 778321 246587499 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_778321 : BlockSum 778321 780369 243699514 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_780369 : BlockSum 780369 782417 268591160 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_782417 : BlockSum 782417 784465 241087729 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_784465 : BlockSum 784465 786513 239886758 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_786513 : BlockSum 786513 788561 251497141 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_788561 : BlockSum 788561 790609 235776537 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_790609 : BlockSum 790609 792657 252105678 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_792657 : BlockSum 792657 794705 246034891 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_794705 : BlockSum 794705 796753 233717359 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_796753 : BlockSum 796753 798801 246695928 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_798801 : BlockSum 798801 800849 237550958 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_800849 : BlockSum 800849 802897 220850363 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_802897 : BlockSum 802897 804945 233612690 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_804945 : BlockSum 804945 806993 229419743 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_806993 : BlockSum 806993 809041 215974186 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_809041 : BlockSum 809041 811089 242322739 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_811089 : BlockSum 811089 813137 227445492 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_813137 : BlockSum 813137 815185 221774885 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_815185 : BlockSum 815185 817233 229651608 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_817233 : BlockSum 817233 819281 209103253 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_819281 : BlockSum 819281 821329 239285544 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_821329 : BlockSum 821329 823377 233624043 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_823377 : BlockSum 823377 825425 235405405 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_825425 : BlockSum 825425 827473 219624665 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_827473 : BlockSum 827473 829521 206886335 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_829521 : BlockSum 829521 831569 218904096 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_831569 : BlockSum 831569 833617 232281793 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_833617 : BlockSum 833617 835665 200966316 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_835665 : BlockSum 835665 837713 208573993 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_837713 : BlockSum 837713 839761 207538261 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_839761 : BlockSum 839761 841809 207956723 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_841809 : BlockSum 841809 843857 221021641 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_843857 : BlockSum 843857 845905 201749117 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_845905 : BlockSum 845905 847953 210510669 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_847953 : BlockSum 847953 850001 205340799 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_850001 : BlockSum 850001 852049 208503404 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_852049 : BlockSum 852049 854097 199242956 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_854097 : BlockSum 854097 856145 199650940 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_856145 : BlockSum 856145 858193 210970403 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_858193 : BlockSum 858193 860241 193705063 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_860241 : BlockSum 860241 862289 219736586 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_862289 : BlockSum 862289 864337 199907140 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_864337 : BlockSum 864337 866385 204316797 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_866385 : BlockSum 866385 868433 204670477 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_868433 : BlockSum 868433 870481 209006813 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_870481 : BlockSum 870481 872529 189576232 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_872529 : BlockSum 872529 874577 178220750 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_874577 : BlockSum 874577 876625 212613852 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_876625 : BlockSum 876625 878673 188239911 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_878673 : BlockSum 878673 880721 204170989 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_880721 : BlockSum 880721 882769 190374055 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_882769 : BlockSum 882769 884817 186927675 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_884817 : BlockSum 884817 886865 194969449 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_886865 : BlockSum 886865 888913 191538280 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_888913 : BlockSum 888913 890961 178040674 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_890961 : BlockSum 890961 893009 193568084 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_893009 : BlockSum 893009 895057 188924493 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_895057 : BlockSum 895057 897105 184330070 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_897105 : BlockSum 897105 899153 182258548 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_899153 : BlockSum 899153 901201 178929380 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_901201 : BlockSum 901201 903249 173226661 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_903249 : BlockSum 903249 905297 187087471 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_905297 : BlockSum 905297 907345 187464285 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_907345 : BlockSum 907345 909393 203589791 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_909393 : BlockSum 909393 911441 178552907 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_911441 : BlockSum 911441 913489 170557148 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_913489 : BlockSum 913489 915537 159002313 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_915537 : BlockSum 915537 917585 177372637 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_917585 : BlockSum 917585 919633 184889076 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_919633 : BlockSum 919633 921681 174603764 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_921681 : BlockSum 921681 923729 180875396 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_923729 : BlockSum 923729 925777 187096843 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_925777 : BlockSum 925777 927825 168818939 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_927825 : BlockSum 927825 929873 175003129 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_929873 : BlockSum 929873 931921 160400724 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_931921 : BlockSum 931921 933969 171194840 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_933969 : BlockSum 933969 936017 173888112 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_936017 : BlockSum 936017 938065 169680450 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_938065 : BlockSum 938065 940113 158749041 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_940113 : BlockSum 940113 942161 178376968 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_942161 : BlockSum 942161 944209 167494026 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_944209 : BlockSum 944209 946257 160051233 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_946257 : BlockSum 946257 948305 159351553 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_948305 : BlockSum 948305 950353 159768113 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_950353 : BlockSum 950353 952401 169047863 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_952401 : BlockSum 952401 954449 158412618 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_954449 : BlockSum 954449 956497 158836722 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_956497 : BlockSum 956497 958545 153767245 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_958545 : BlockSum 958545 960593 155308072 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_960593 : BlockSum 960593 962641 173031177 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_962641 : BlockSum 962641 964689 161527662 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_964689 : BlockSum 964689 966737 160845411 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_966737 : BlockSum 966737 968785 153740263 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_968785 : BlockSum 968785 970833 156295198 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_970833 : BlockSum 970833 972881 170478500 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_972881 : BlockSum 972881 974929 156020830 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_974929 : BlockSum 974929 976977 150145303 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_976977 : BlockSum 976977 979025 149495385 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_979025 : BlockSum 979025 981073 142632609 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_981073 : BlockSum 981073 983121 148274018 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_983121 : BlockSum 983121 985169 151785624 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_985169 : BlockSum 985169 987217 163472763 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_987217 : BlockSum 987217 989265 132081849 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_989265 : BlockSum 989265 991313 155001375 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_991313 : BlockSum 991313 993361 149286400 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_993361 : BlockSum 993361 995409 148657654 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_995409 : BlockSum 995409 997457 156097779 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_997457 : BlockSum 997457 999505 146446893 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_999505 : BlockSum 999505 1000001 32016084 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_338001 : BlockSum 338001 1000001 148426458187 :=
  (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_338001 block_340049) (joinBlock (by decide) (by decide) block_342097 (joinBlock (by decide) (by decide) block_344145 block_346193))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_348241 block_350289) (joinBlock (by decide) (by decide) block_352337 (joinBlock (by decide) (by decide) block_354385 block_356433)))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_358481 block_360529) (joinBlock (by decide) (by decide) block_362577 (joinBlock (by decide) (by decide) block_364625 block_366673))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_368721 block_370769) (joinBlock (by decide) (by decide) block_372817 (joinBlock (by decide) (by decide) block_374865 block_376913))))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_378961 block_381009) (joinBlock (by decide) (by decide) block_383057 (joinBlock (by decide) (by decide) block_385105 block_387153))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_389201 block_391249) (joinBlock (by decide) (by decide) block_393297 (joinBlock (by decide) (by decide) block_395345 block_397393)))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_399441 block_401489) (joinBlock (by decide) (by decide) block_403537 (joinBlock (by decide) (by decide) block_405585 block_407633))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_409681 block_411729) (joinBlock (by decide) (by decide) block_413777 (joinBlock (by decide) (by decide) block_415825 block_417873)))))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_419921 block_421969) (joinBlock (by decide) (by decide) block_424017 (joinBlock (by decide) (by decide) block_426065 block_428113))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_430161 block_432209) (joinBlock (by decide) (by decide) block_434257 (joinBlock (by decide) (by decide) block_436305 block_438353)))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_440401 block_442449) (joinBlock (by decide) (by decide) block_444497 (joinBlock (by decide) (by decide) block_446545 block_448593))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_450641 block_452689) (joinBlock (by decide) (by decide) block_454737 (joinBlock (by decide) (by decide) block_456785 block_458833))))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_460881 block_462929) (joinBlock (by decide) (by decide) block_464977 (joinBlock (by decide) (by decide) block_467025 block_469073))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_471121 block_473169) (joinBlock (by decide) (by decide) block_475217 (joinBlock (by decide) (by decide) block_477265 block_479313)))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_481361 block_483409) (joinBlock (by decide) (by decide) block_485457 (joinBlock (by decide) (by decide) block_487505 block_489553))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_491601 (joinBlock (by decide) (by decide) block_493649 block_495697)) (joinBlock (by decide) (by decide) block_497745 (joinBlock (by decide) (by decide) block_499793 block_501841))))))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_503889 block_505937) (joinBlock (by decide) (by decide) block_507985 (joinBlock (by decide) (by decide) block_510033 block_512081))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_514129 block_516177) (joinBlock (by decide) (by decide) block_518225 (joinBlock (by decide) (by decide) block_520273 block_522321)))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_524369 block_526417) (joinBlock (by decide) (by decide) block_528465 (joinBlock (by decide) (by decide) block_530513 block_532561))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_534609 block_536657) (joinBlock (by decide) (by decide) block_538705 (joinBlock (by decide) (by decide) block_540753 block_542801))))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_544849 block_546897) (joinBlock (by decide) (by decide) block_548945 (joinBlock (by decide) (by decide) block_550993 block_553041))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_555089 block_557137) (joinBlock (by decide) (by decide) block_559185 (joinBlock (by decide) (by decide) block_561233 block_563281)))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_565329 block_567377) (joinBlock (by decide) (by decide) block_569425 (joinBlock (by decide) (by decide) block_571473 block_573521))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_575569 block_577617) (joinBlock (by decide) (by decide) block_579665 (joinBlock (by decide) (by decide) block_581713 block_583761)))))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_585809 block_587857) (joinBlock (by decide) (by decide) block_589905 (joinBlock (by decide) (by decide) block_591953 block_594001))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_596049 block_598097) (joinBlock (by decide) (by decide) block_600145 (joinBlock (by decide) (by decide) block_602193 block_604241)))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_606289 block_608337) (joinBlock (by decide) (by decide) block_610385 (joinBlock (by decide) (by decide) block_612433 block_614481))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_616529 block_618577) (joinBlock (by decide) (by decide) block_620625 (joinBlock (by decide) (by decide) block_622673 block_624721))))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_626769 block_628817) (joinBlock (by decide) (by decide) block_630865 (joinBlock (by decide) (by decide) block_632913 block_634961))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_637009 block_639057) (joinBlock (by decide) (by decide) block_641105 (joinBlock (by decide) (by decide) block_643153 block_645201)))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_647249 block_649297) (joinBlock (by decide) (by decide) block_651345 (joinBlock (by decide) (by decide) block_653393 block_655441))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_657489 (joinBlock (by decide) (by decide) block_659537 block_661585)) (joinBlock (by decide) (by decide) block_663633 (joinBlock (by decide) (by decide) block_665681 block_667729)))))))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_669777 block_671825) (joinBlock (by decide) (by decide) block_673873 (joinBlock (by decide) (by decide) block_675921 block_677969))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_680017 block_682065) (joinBlock (by decide) (by decide) block_684113 (joinBlock (by decide) (by decide) block_686161 block_688209)))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_690257 block_692305) (joinBlock (by decide) (by decide) block_694353 (joinBlock (by decide) (by decide) block_696401 block_698449))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_700497 block_702545) (joinBlock (by decide) (by decide) block_704593 (joinBlock (by decide) (by decide) block_706641 block_708689))))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_710737 block_712785) (joinBlock (by decide) (by decide) block_714833 (joinBlock (by decide) (by decide) block_716881 block_718929))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_720977 block_723025) (joinBlock (by decide) (by decide) block_725073 (joinBlock (by decide) (by decide) block_727121 block_729169)))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_731217 block_733265) (joinBlock (by decide) (by decide) block_735313 (joinBlock (by decide) (by decide) block_737361 block_739409))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_741457 block_743505) (joinBlock (by decide) (by decide) block_745553 (joinBlock (by decide) (by decide) block_747601 block_749649)))))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_751697 block_753745) (joinBlock (by decide) (by decide) block_755793 (joinBlock (by decide) (by decide) block_757841 block_759889))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_761937 block_763985) (joinBlock (by decide) (by decide) block_766033 (joinBlock (by decide) (by decide) block_768081 block_770129)))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_772177 block_774225) (joinBlock (by decide) (by decide) block_776273 (joinBlock (by decide) (by decide) block_778321 block_780369))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_782417 block_784465) (joinBlock (by decide) (by decide) block_786513 (joinBlock (by decide) (by decide) block_788561 block_790609))))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_792657 block_794705) (joinBlock (by decide) (by decide) block_796753 (joinBlock (by decide) (by decide) block_798801 block_800849))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_802897 block_804945) (joinBlock (by decide) (by decide) block_806993 (joinBlock (by decide) (by decide) block_809041 block_811089)))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_813137 block_815185) (joinBlock (by decide) (by decide) block_817233 (joinBlock (by decide) (by decide) block_819281 block_821329))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_823377 (joinBlock (by decide) (by decide) block_825425 block_827473)) (joinBlock (by decide) (by decide) block_829521 (joinBlock (by decide) (by decide) block_831569 block_833617))))))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_835665 block_837713) (joinBlock (by decide) (by decide) block_839761 (joinBlock (by decide) (by decide) block_841809 block_843857))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_845905 block_847953) (joinBlock (by decide) (by decide) block_850001 (joinBlock (by decide) (by decide) block_852049 block_854097)))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_856145 block_858193) (joinBlock (by decide) (by decide) block_860241 (joinBlock (by decide) (by decide) block_862289 block_864337))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_866385 block_868433) (joinBlock (by decide) (by decide) block_870481 (joinBlock (by decide) (by decide) block_872529 block_874577))))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_876625 block_878673) (joinBlock (by decide) (by decide) block_880721 (joinBlock (by decide) (by decide) block_882769 block_884817))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_886865 block_888913) (joinBlock (by decide) (by decide) block_890961 (joinBlock (by decide) (by decide) block_893009 block_895057)))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_897105 block_899153) (joinBlock (by decide) (by decide) block_901201 (joinBlock (by decide) (by decide) block_903249 block_905297))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_907345 block_909393) (joinBlock (by decide) (by decide) block_911441 (joinBlock (by decide) (by decide) block_913489 block_915537)))))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_917585 block_919633) (joinBlock (by decide) (by decide) block_921681 (joinBlock (by decide) (by decide) block_923729 block_925777))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_927825 block_929873) (joinBlock (by decide) (by decide) block_931921 (joinBlock (by decide) (by decide) block_933969 block_936017)))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_938065 block_940113) (joinBlock (by decide) (by decide) block_942161 (joinBlock (by decide) (by decide) block_944209 block_946257))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_948305 block_950353) (joinBlock (by decide) (by decide) block_952401 (joinBlock (by decide) (by decide) block_954449 block_956497))))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_958545 block_960593) (joinBlock (by decide) (by decide) block_962641 (joinBlock (by decide) (by decide) block_964689 block_966737))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_968785 block_970833) (joinBlock (by decide) (by decide) block_972881 (joinBlock (by decide) (by decide) block_974929 block_976977)))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_979025 block_981073) (joinBlock (by decide) (by decide) block_983121 (joinBlock (by decide) (by decide) block_985169 block_987217))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_989265 (joinBlock (by decide) (by decide) block_991313 block_993361)) (joinBlock (by decide) (by decide) block_995409 (joinBlock (by decide) (by decide) block_997457 block_999505)))))))))

theorem tail_338001 : Tail 338001 148426458187 :=
  joinBlock (by decide) (by decide) segment_338001 tail_empty

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_276347 : BlockSum 276347 278395 2053924358 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_278395 : BlockSum 278395 280443 2011266475 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_280443 : BlockSum 280443 282491 2234436000 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_282491 : BlockSum 282491 284539 1952784128 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_284539 : BlockSum 284539 286587 1975116389 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_286587 : BlockSum 286587 288635 1777397649 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_288635 : BlockSum 288635 290683 2109625492 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_290683 : BlockSum 290683 292731 1868271103 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_292731 : BlockSum 292731 294779 1738061144 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_294779 : BlockSum 294779 296827 1885584290 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_296827 : BlockSum 296827 298875 1746936156 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_298875 : BlockSum 298875 300923 1778362908 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_300923 : BlockSum 300923 302971 1733238314 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_302971 : BlockSum 302971 305019 1926301417 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_305019 : BlockSum 305019 307067 1761771728 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_307067 : BlockSum 307067 309115 1654039507 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_309115 : BlockSum 309115 311163 1632456315 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_311163 : BlockSum 311163 313211 1641560047 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_313211 : BlockSum 313211 315259 1681576568 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_315259 : BlockSum 315259 317307 1649430319 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_317307 : BlockSum 317307 319355 1707333099 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_319355 : BlockSum 319355 321403 1646724809 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_321403 : BlockSum 321403 323451 1529541627 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_323451 : BlockSum 323451 325499 1576342114 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_325499 : BlockSum 325499 327547 1528771632 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_327547 : BlockSum 327547 329595 1473084683 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_329595 : BlockSum 329595 331643 1537057786 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_331643 : BlockSum 331643 333691 1427633289 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_333691 : BlockSum 333691 335739 1428116948 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_335739 : BlockSum 335739 337787 1437187812 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_337787 : BlockSum 337787 338001 166414395 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_276347 : BlockSum 276347 338001 52270348501 :=
  (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_276347 (joinBlock (by decide) (by decide) block_278395 block_280443)) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_282491 block_284539) (joinBlock (by decide) (by decide) block_286587 block_288635))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_290683 block_292731) (joinBlock (by decide) (by decide) block_294779 block_296827)) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_298875 block_300923) (joinBlock (by decide) (by decide) block_302971 block_305019)))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_307067 block_309115) (joinBlock (by decide) (by decide) block_311163 block_313211)) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_315259 block_317307) (joinBlock (by decide) (by decide) block_319355 block_321403))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_323451 block_325499) (joinBlock (by decide) (by decide) block_327547 block_329595)) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_331643 block_333691) (joinBlock (by decide) (by decide) block_335739 block_337787)))))

theorem tail_276347 : Tail 276347 200696806688 :=
  joinBlock (by decide) (by decide) segment_276347 tail_338001

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_179981 : BlockSum 179981 182029 4761463266 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_182029 : BlockSum 182029 184077 5224203234 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_184077 : BlockSum 184077 186125 5221857219 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_186125 : BlockSum 186125 188173 4654947430 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_188173 : BlockSum 188173 190221 4749917284 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_190221 : BlockSum 190221 192269 4619983263 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_192269 : BlockSum 192269 194317 4577753809 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_194317 : BlockSum 194317 196365 4297023609 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_196365 : BlockSum 196365 198413 4336805543 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_198413 : BlockSum 198413 200461 4198893743 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_200461 : BlockSum 200461 202509 4014240913 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_202509 : BlockSum 202509 204557 3910813640 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_204557 : BlockSum 204557 206605 4092434733 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_206605 : BlockSum 206605 208653 3988381021 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_208653 : BlockSum 208653 210701 3957632933 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_210701 : BlockSum 210701 212749 3571321409 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_212749 : BlockSum 212749 214797 3763021437 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_214797 : BlockSum 214797 216845 3284041189 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_216845 : BlockSum 216845 218893 3517922382 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_218893 : BlockSum 218893 220941 3659226084 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_220941 : BlockSum 220941 222989 3267186863 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_222989 : BlockSum 222989 225037 3288907634 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_225037 : BlockSum 225037 227085 3191277946 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_227085 : BlockSum 227085 229133 3306033375 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_229133 : BlockSum 229133 231181 3343051114 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_231181 : BlockSum 231181 233229 2894173037 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_233229 : BlockSum 233229 235277 3024449278 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_235277 : BlockSum 235277 237325 2774777883 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_237325 : BlockSum 237325 239373 2798157445 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_239373 : BlockSum 239373 241421 2890051185 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_241421 : BlockSum 241421 243469 2825439714 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_243469 : BlockSum 243469 245517 2827876056 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_245517 : BlockSum 245517 247565 2731649962 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_247565 : BlockSum 247565 249613 2880749668 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_249613 : BlockSum 249613 251661 2577457078 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_251661 : BlockSum 251661 253709 2458678292 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_253709 : BlockSum 253709 255757 2604390595 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_255757 : BlockSum 255757 257805 2366353384 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_257805 : BlockSum 257805 259853 2522788570 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_259853 : BlockSum 259853 261901 2247931340 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_261901 : BlockSum 261901 263949 2386531077 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_263949 : BlockSum 263949 265997 2307477535 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_265997 : BlockSum 265997 268045 2580081692 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_268045 : BlockSum 268045 270093 2168240192 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_270093 : BlockSum 270093 272141 2231941343 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_272141 : BlockSum 272141 274189 2171707288 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_274189 : BlockSum 274189 276237 2191206506 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_276237 : BlockSum 276237 276347 131000839 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_179981 : BlockSum 179981 276347 157391451032 :=
  (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_179981 (joinBlock (by decide) (by decide) block_182029 block_184077)) (joinBlock (by decide) (by decide) block_186125 (joinBlock (by decide) (by decide) block_188173 block_190221))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_192269 (joinBlock (by decide) (by decide) block_194317 block_196365)) (joinBlock (by decide) (by decide) block_198413 (joinBlock (by decide) (by decide) block_200461 block_202509)))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_204557 (joinBlock (by decide) (by decide) block_206605 block_208653)) (joinBlock (by decide) (by decide) block_210701 (joinBlock (by decide) (by decide) block_212749 block_214797))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_216845 (joinBlock (by decide) (by decide) block_218893 block_220941)) (joinBlock (by decide) (by decide) block_222989 (joinBlock (by decide) (by decide) block_225037 block_227085))))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_229133 (joinBlock (by decide) (by decide) block_231181 block_233229)) (joinBlock (by decide) (by decide) block_235277 (joinBlock (by decide) (by decide) block_237325 block_239373))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_241421 (joinBlock (by decide) (by decide) block_243469 block_245517)) (joinBlock (by decide) (by decide) block_247565 (joinBlock (by decide) (by decide) block_249613 block_251661)))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_253709 (joinBlock (by decide) (by decide) block_255757 block_257805)) (joinBlock (by decide) (by decide) block_259853 (joinBlock (by decide) (by decide) block_261901 block_263949))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_265997 (joinBlock (by decide) (by decide) block_268045 block_270093)) (joinBlock (by decide) (by decide) block_272141 (joinBlock (by decide) (by decide) block_274189 block_276237))))))

theorem tail_179981 : Tail 179981 358088257720 :=
  joinBlock (by decide) (by decide) segment_179981 tail_276347

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_139177 : BlockSum 139177 141225 9107491557 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_141225 : BlockSum 141225 143273 8307964513 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_143273 : BlockSum 143273 145321 7877515904 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_145321 : BlockSum 145321 147369 8219231349 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_147369 : BlockSum 147369 149417 7943519158 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_149417 : BlockSum 149417 151465 7689415448 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_151465 : BlockSum 151465 153513 7744297817 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_153513 : BlockSum 153513 155561 6991737796 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_155561 : BlockSum 155561 157609 6974105897 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_157609 : BlockSum 157609 159657 6437000678 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_159657 : BlockSum 159657 161705 6664886410 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_161705 : BlockSum 161705 163753 6382383187 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_163753 : BlockSum 163753 165801 6115167665 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_165801 : BlockSum 165801 167849 5964300718 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_167849 : BlockSum 167849 169897 5678971962 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_169897 : BlockSum 169897 171945 6059599351 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_171945 : BlockSum 171945 173993 5615758977 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_173993 : BlockSum 173993 176041 5289791497 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_176041 : BlockSum 176041 178089 5459300603 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_178089 : BlockSum 178089 179981 5427576359 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_139177 : BlockSum 139177 179981 135950016846 :=
  (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_139177 block_141225) (joinBlock (by decide) (by decide) block_143273 (joinBlock (by decide) (by decide) block_145321 block_147369))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_149417 block_151465) (joinBlock (by decide) (by decide) block_153513 (joinBlock (by decide) (by decide) block_155561 block_157609)))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_159657 block_161705) (joinBlock (by decide) (by decide) block_163753 (joinBlock (by decide) (by decide) block_165801 block_167849))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_169897 block_171945) (joinBlock (by decide) (by decide) block_173993 (joinBlock (by decide) (by decide) block_176041 block_178089)))))

theorem tail_139177 : Tail 139177 494038274566 :=
  joinBlock (by decide) (by decide) segment_139177 tail_179981

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_116381 : BlockSum 116381 118429 12695379991 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_118429 : BlockSum 118429 120477 11983621862 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_120477 : BlockSum 120477 122525 12601541862 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_122525 : BlockSum 122525 124573 11396483811 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_124573 : BlockSum 124573 126621 11029871855 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_126621 : BlockSum 126621 128669 10611376340 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_128669 : BlockSum 128669 130717 10699973047 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_130717 : BlockSum 130717 132765 9842058537 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_132765 : BlockSum 132765 134813 9163578248 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_134813 : BlockSum 134813 136861 10024534160 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_136861 : BlockSum 136861 138909 9151447228 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_138909 : BlockSum 138909 139177 827649323 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_116381 : BlockSum 116381 139177 120027516264 :=
  (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_116381 (joinBlock (by decide) (by decide) block_118429 block_120477)) (joinBlock (by decide) (by decide) block_122525 (joinBlock (by decide) (by decide) block_124573 block_126621))) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_128669 (joinBlock (by decide) (by decide) block_130717 block_132765)) (joinBlock (by decide) (by decide) block_134813 (joinBlock (by decide) (by decide) block_136861 block_138909))))

theorem tail_116381 : Tail 116381 614065790830 :=
  joinBlock (by decide) (by decide) segment_116381 tail_139177

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_101681 : BlockSum 101681 103729 16608005577 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_103729 : BlockSum 103729 105777 16309793601 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_105777 : BlockSum 105777 107825 14649978461 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_107825 : BlockSum 107825 109873 15618090704 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_109873 : BlockSum 109873 111921 13978429366 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_111921 : BlockSum 111921 113969 13486014666 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_113969 : BlockSum 113969 116017 13529273215 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_116017 : BlockSum 116017 116381 2073724334 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_101681 : BlockSum 101681 116381 106253309924 :=
  (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_101681 block_103729) (joinBlock (by decide) (by decide) block_105777 block_107825)) (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_109873 block_111921) (joinBlock (by decide) (by decide) block_113969 block_116017)))

theorem tail_101681 : Tail 101681 720319100754 :=
  joinBlock (by decide) (by decide) segment_101681 tail_116381

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_91457 : BlockSum 91457 93505 21966237376 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_93505 : BlockSum 93505 95553 20125549249 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_95553 : BlockSum 95553 97601 18766966346 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_97601 : BlockSum 97601 99649 17880725315 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_99649 : BlockSum 99649 101681 17365994757 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_91457 : BlockSum 91457 101681 96105473043 :=
  (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_91457 block_93505) (joinBlock (by decide) (by decide) block_95553 (joinBlock (by decide) (by decide) block_97601 block_99649)))

theorem tail_91457 : Tail 91457 816424573797 :=
  joinBlock (by decide) (by decide) segment_91457 tail_101681

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_83833 : BlockSum 83833 85881 24864164064 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_85881 : BlockSum 85881 87929 23955771384 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_87929 : BlockSum 87929 89977 21966795865 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_89977 : BlockSum 89977 91457 16170297972 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_83833 : BlockSum 83833 91457 86957029285 :=
  (joinBlock (by decide) (by decide) (joinBlock (by decide) (by decide) block_83833 block_85881) (joinBlock (by decide) (by decide) block_87929 block_89977))

theorem tail_83833 : Tail 83833 903381603082 :=
  joinBlock (by decide) (by decide) segment_83833 tail_91457

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_77951 : BlockSum 77951 79999 28685646752 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_79999 : BlockSum 79999 82047 28778376629 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_82047 : BlockSum 82047 83833 21961940853 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_77951 : BlockSum 77951 83833 79425964234 :=
  (joinBlock (by decide) (by decide) block_77951 (joinBlock (by decide) (by decide) block_79999 block_82047))

theorem tail_77951 : Tail 77951 982807567316 :=
  joinBlock (by decide) (by decide) segment_77951 tail_83833

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_73259 : BlockSum 73259 75307 33177218995 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_75307 : BlockSum 75307 77355 31080956381 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_77355 : BlockSum 77355 77951 9457227343 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_73259 : BlockSum 73259 77951 73715402719 :=
  (joinBlock (by decide) (by decide) block_73259 (joinBlock (by decide) (by decide) block_75307 block_77355))

theorem tail_73259 : Tail 73259 1056522970035 :=
  joinBlock (by decide) (by decide) segment_73259 tail_77951

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_69383 : BlockSum 69383 71431 38085538257 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_71431 : BlockSum 71431 73259 30785290774 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_69383 : BlockSum 69383 73259 68870829031 :=
  (joinBlock (by decide) (by decide) block_69383 block_71431)

theorem tail_69383 : Tail 69383 1125393799066 :=
  joinBlock (by decide) (by decide) segment_69383 tail_73259

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_66107 : BlockSum 66107 68155 41019745816 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_68155 : BlockSum 68155 69383 21352669048 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_66107 : BlockSum 66107 69383 62372414864 :=
  (joinBlock (by decide) (by decide) block_66107 block_68155)

theorem tail_66107 : Tail 66107 1187766213930 :=
  joinBlock (by decide) (by decide) segment_66107 tail_69383

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_63409 : BlockSum 63409 65457 44360501637 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_65457 : BlockSum 65457 66107 14330353586 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_63409 : BlockSum 63409 66107 58690855223 :=
  (joinBlock (by decide) (by decide) block_63409 block_65457)

theorem tail_63409 : Tail 63409 1246457069153 :=
  joinBlock (by decide) (by decide) segment_63409 tail_66107

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_61057 : BlockSum 61057 63105 45921861904 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_63105 : BlockSum 63105 63409 6493263157 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_61057 : BlockSum 61057 63409 52415125061 :=
  (joinBlock (by decide) (by decide) block_61057 block_63105)

theorem tail_61057 : Tail 61057 1298872194214 :=
  joinBlock (by decide) (by decide) segment_61057 tail_63409

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_59093 : BlockSum 59093 61057 49091587334 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_59093 : BlockSum 59093 61057 49091587334 :=
  block_59093

theorem tail_59093 : Tail 59093 1347963781548 :=
  joinBlock (by decide) (by decide) segment_59093 tail_61057

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_57373 : BlockSum 57373 59093 46299103679 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_57373 : BlockSum 57373 59093 46299103679 :=
  block_57373

theorem tail_57373 : Tail 57373 1394262885227 :=
  joinBlock (by decide) (by decide) segment_57373 tail_59093

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_55837 : BlockSum 55837 57373 46800467042 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_55837 : BlockSum 55837 57373 46800467042 :=
  block_55837

theorem tail_55837 : Tail 55837 1441063352269 :=
  joinBlock (by decide) (by decide) segment_55837 tail_57373

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_54371 : BlockSum 54371 55837 45140185474 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_54371 : BlockSum 54371 55837 45140185474 :=
  block_54371

theorem tail_54371 : Tail 54371 1486203537743 :=
  joinBlock (by decide) (by decide) segment_54371 tail_55837

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_53017 : BlockSum 53017 54371 42003454237 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_53017 : BlockSum 53017 54371 42003454237 :=
  block_53017

theorem tail_53017 : Tail 53017 1528206991980 :=
  joinBlock (by decide) (by decide) segment_53017 tail_54371

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_51829 : BlockSum 51829 53017 38940824637 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_51829 : BlockSum 51829 53017 38940824637 :=
  block_51829

theorem tail_51829 : Tail 51829 1567147816617 :=
  joinBlock (by decide) (by decide) segment_51829 tail_53017

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_50767 : BlockSum 50767 51829 38748256975 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_50767 : BlockSum 50767 51829 38748256975 :=
  block_50767

theorem tail_50767 : Tail 50767 1605896073592 :=
  joinBlock (by decide) (by decide) segment_50767 tail_51829

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_49757 : BlockSum 49757 50767 36074334425 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_49757 : BlockSum 49757 50767 36074334425 :=
  block_49757

theorem tail_49757 : Tail 49757 1641970408017 :=
  joinBlock (by decide) (by decide) segment_49757 tail_50767

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_48847 : BlockSum 48847 49757 35802370464 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_48847 : BlockSum 48847 49757 35802370464 :=
  block_48847

theorem tail_48847 : Tail 48847 1677772778481 :=
  joinBlock (by decide) (by decide) segment_48847 tail_49757

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_47981 : BlockSum 47981 48847 32820690083 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_47981 : BlockSum 47981 48847 32820690083 :=
  block_47981

theorem tail_47981 : Tail 47981 1710593468564 :=
  joinBlock (by decide) (by decide) segment_47981 tail_48847

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_47207 : BlockSum 47207 47981 33987708834 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_47207 : BlockSum 47207 47981 33987708834 :=
  block_47207

theorem tail_47207 : Tail 47207 1744581177398 :=
  joinBlock (by decide) (by decide) segment_47207 tail_47981

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_46441 : BlockSum 46441 47207 31969826219 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_46441 : BlockSum 46441 47207 31969826219 :=
  block_46441

theorem tail_46441 : Tail 46441 1776551003617 :=
  joinBlock (by decide) (by decide) segment_46441 tail_47207

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_45737 : BlockSum 45737 46441 28738050825 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_45737 : BlockSum 45737 46441 28738050825 :=
  block_45737

theorem tail_45737 : Tail 45737 1805289054442 :=
  joinBlock (by decide) (by decide) segment_45737 tail_46441

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_45127 : BlockSum 45127 45737 26180319973 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_45127 : BlockSum 45127 45737 26180319973 :=
  block_45127

theorem tail_45127 : Tail 45127 1831469374415 :=
  joinBlock (by decide) (by decide) segment_45127 tail_45737

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_44579 : BlockSum 44579 45127 24877719335 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_44579 : BlockSum 44579 45127 24877719335 :=
  block_44579

theorem tail_44579 : Tail 44579 1856347093750 :=
  joinBlock (by decide) (by decide) segment_44579 tail_45127

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_44071 : BlockSum 44071 44579 23935622936 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_44071 : BlockSum 44071 44579 23935622936 :=
  block_44071

theorem tail_44071 : Tail 44071 1880282716686 :=
  joinBlock (by decide) (by decide) segment_44071 tail_44579

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_43591 : BlockSum 43591 44071 23947798037 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_43591 : BlockSum 43591 44071 23947798037 :=
  block_43591

theorem tail_43591 : Tail 43591 1904230514723 :=
  joinBlock (by decide) (by decide) segment_43591 tail_44071

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_43133 : BlockSum 43133 43591 18615666264 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_43133 : BlockSum 43133 43591 18615666264 :=
  block_43133

theorem tail_43133 : Tail 43133 1922846180987 :=
  joinBlock (by decide) (by decide) segment_43133 tail_43591

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_42773 : BlockSum 42773 43133 17896905026 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_42773 : BlockSum 42773 43133 17896905026 :=
  block_42773

theorem tail_42773 : Tail 42773 1940743086013 :=
  joinBlock (by decide) (by decide) segment_42773 tail_43133

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_42437 : BlockSum 42437 42773 19839053892 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_42437 : BlockSum 42437 42773 19839053892 :=
  block_42437

theorem tail_42437 : Tail 42437 1960582139905 :=
  joinBlock (by decide) (by decide) segment_42437 tail_42773

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_42071 : BlockSum 42071 42437 21283406748 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_42071 : BlockSum 42071 42437 21283406748 :=
  block_42071

theorem tail_42071 : Tail 42071 1981865546653 :=
  joinBlock (by decide) (by decide) segment_42071 tail_42437

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_41681 : BlockSum 41681 42071 21661307922 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_41681 : BlockSum 41681 42071 21661307922 :=
  block_41681

theorem tail_41681 : Tail 41681 2003526854575 :=
  joinBlock (by decide) (by decide) segment_41681 tail_42071

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_41299 : BlockSum 41299 41681 21475319596 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_41299 : BlockSum 41299 41681 21475319596 :=
  block_41299

theorem tail_41299 : Tail 41299 2025002174171 :=
  joinBlock (by decide) (by decide) segment_41299 tail_41681

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_40927 : BlockSum 40927 41299 23067943068 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_40927 : BlockSum 40927 41299 23067943068 :=
  block_40927

theorem tail_40927 : Tail 40927 2048070117239 :=
  joinBlock (by decide) (by decide) segment_40927 tail_41299

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_40531 : BlockSum 40531 40927 21092032085 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_40531 : BlockSum 40531 40927 21092032085 :=
  block_40531

theorem tail_40531 : Tail 40531 2069162149324 :=
  joinBlock (by decide) (by decide) segment_40531 tail_40927

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_40169 : BlockSum 40169 40531 18420203374 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_40169 : BlockSum 40169 40531 18420203374 :=
  block_40169

theorem tail_40169 : Tail 40169 2087582352698 :=
  joinBlock (by decide) (by decide) segment_40169 tail_40531

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_39869 : BlockSum 39869 40169 17481978261 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_39869 : BlockSum 39869 40169 17481978261 :=
  block_39869

theorem tail_39869 : Tail 39869 2105064330959 :=
  joinBlock (by decide) (by decide) segment_39869 tail_40169

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_39581 : BlockSum 39581 39869 17730612944 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_39581 : BlockSum 39581 39869 17730612944 :=
  block_39581

theorem tail_39581 : Tail 39581 2122794943903 :=
  joinBlock (by decide) (by decide) segment_39581 tail_39869

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_39301 : BlockSum 39301 39581 17367724324 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_39301 : BlockSum 39301 39581 17367724324 :=
  block_39301

theorem tail_39301 : Tail 39301 2140162668227 :=
  joinBlock (by decide) (by decide) segment_39301 tail_39581

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_39019 : BlockSum 39019 39301 18921024743 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_39019 : BlockSum 39019 39301 18921024743 :=
  block_39019

theorem tail_39019 : Tail 39019 2159083692970 :=
  joinBlock (by decide) (by decide) segment_39019 tail_39301

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_38729 : BlockSum 38729 39019 17216532774 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_38729 : BlockSum 38729 39019 17216532774 :=
  block_38729

theorem tail_38729 : Tail 38729 2176300225744 :=
  joinBlock (by decide) (by decide) segment_38729 tail_39019

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_38459 : BlockSum 38459 38729 16762869107 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_38459 : BlockSum 38459 38729 16762869107 :=
  block_38459

theorem tail_38459 : Tail 38459 2193063094851 :=
  joinBlock (by decide) (by decide) segment_38459 tail_38729

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_38201 : BlockSum 38201 38459 16342474543 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_38201 : BlockSum 38201 38459 16342474543 :=
  block_38201

theorem tail_38201 : Tail 38201 2209405569394 :=
  joinBlock (by decide) (by decide) segment_38201 tail_38459

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_37963 : BlockSum 37963 38201 14483278863 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_37963 : BlockSum 37963 38201 14483278863 :=
  block_37963

theorem tail_37963 : Tail 37963 2223888848257 :=
  joinBlock (by decide) (by decide) segment_37963 tail_38201

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_37747 : BlockSum 37747 37963 11865435606 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_37747 : BlockSum 37747 37963 11865435606 :=
  block_37747

theorem tail_37747 : Tail 37747 2235754283863 :=
  joinBlock (by decide) (by decide) segment_37747 tail_37963

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_37567 : BlockSum 37567 37747 12004401972 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_37567 : BlockSum 37567 37747 12004401972 :=
  block_37567

theorem tail_37567 : Tail 37567 2247758685835 :=
  joinBlock (by decide) (by decide) segment_37567 tail_37747

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_37397 : BlockSum 37397 37567 12807500243 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_37397 : BlockSum 37397 37567 12807500243 :=
  block_37397

theorem tail_37397 : Tail 37397 2260566186078 :=
  joinBlock (by decide) (by decide) segment_37397 tail_37567

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_37217 : BlockSum 37217 37397 12213511855 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_37217 : BlockSum 37217 37397 12213511855 :=
  block_37217

theorem tail_37217 : Tail 37217 2272779697933 :=
  joinBlock (by decide) (by decide) segment_37217 tail_37397

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_37039 : BlockSum 37039 37217 10883550604 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_37039 : BlockSum 37039 37217 10883550604 :=
  block_37039

theorem tail_37039 : Tail 37039 2283663248537 :=
  joinBlock (by decide) (by decide) segment_37039 tail_37217

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_36887 : BlockSum 36887 37039 12449642905 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_36887 : BlockSum 36887 37039 12449642905 :=
  block_36887

theorem tail_36887 : Tail 36887 2296112891442 :=
  joinBlock (by decide) (by decide) segment_36887 tail_37039

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_36713 : BlockSum 36713 36887 13295830120 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_36713 : BlockSum 36713 36887 13295830120 :=
  block_36713

theorem tail_36713 : Tail 36713 2309408721562 :=
  joinBlock (by decide) (by decide) segment_36713 tail_36887

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_36529 : BlockSum 36529 36713 14914890386 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_36529 : BlockSum 36529 36713 14914890386 :=
  block_36529

theorem tail_36529 : Tail 36529 2324323611948 :=
  joinBlock (by decide) (by decide) segment_36529 tail_36713

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_36319 : BlockSum 36319 36529 13561838065 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_36319 : BlockSum 36319 36529 13561838065 :=
  block_36319

theorem tail_36319 : Tail 36319 2337885450013 :=
  joinBlock (by decide) (by decide) segment_36319 tail_36529

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_36131 : BlockSum 36131 36319 13713800058 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_36131 : BlockSum 36131 36319 13713800058 :=
  block_36131

theorem tail_36131 : Tail 36131 2351599250071 :=
  joinBlock (by decide) (by decide) segment_36131 tail_36319

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_35951 : BlockSum 35951 36131 14638439826 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_35951 : BlockSum 35951 36131 14638439826 :=
  block_35951

theorem tail_35951 : Tail 35951 2366237689897 :=
  joinBlock (by decide) (by decide) segment_35951 tail_36131

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_35759 : BlockSum 35759 35951 14006656357 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_35759 : BlockSum 35759 35951 14006656357 :=
  block_35759

theorem tail_35759 : Tail 35759 2380244346254 :=
  joinBlock (by decide) (by decide) segment_35759 tail_35951

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_35573 : BlockSum 35573 35759 9438438672 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_35573 : BlockSum 35573 35759 9438438672 :=
  block_35573

theorem tail_35573 : Tail 35573 2389682784926 :=
  joinBlock (by decide) (by decide) segment_35573 tail_35759

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_35449 : BlockSum 35449 35573 9513992275 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_35449 : BlockSum 35449 35573 9513992275 :=
  block_35449

theorem tail_35449 : Tail 35449 2399196777201 :=
  joinBlock (by decide) (by decide) segment_35449 tail_35573

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_35327 : BlockSum 35327 35449 9580785187 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_35327 : BlockSum 35327 35449 9580785187 :=
  block_35327

theorem tail_35327 : Tail 35327 2408777562388 :=
  joinBlock (by decide) (by decide) segment_35327 tail_35449

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_35201 : BlockSum 35201 35327 9647183330 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_35201 : BlockSum 35201 35327 9647183330 :=
  block_35201

theorem tail_35201 : Tail 35201 2418424745718 :=
  joinBlock (by decide) (by decide) segment_35201 tail_35327

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_35083 : BlockSum 35083 35201 9725969553 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_35083 : BlockSum 35083 35201 9725969553 :=
  block_35083

theorem tail_35083 : Tail 35083 2428150715271 :=
  joinBlock (by decide) (by decide) segment_35083 tail_35201

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_34961 : BlockSum 34961 35083 8150813170 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_34961 : BlockSum 34961 35083 8150813170 :=
  block_34961

theorem tail_34961 : Tail 34961 2436301528441 :=
  joinBlock (by decide) (by decide) segment_34961 tail_35083

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_34849 : BlockSum 34849 34961 7389260674 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_34849 : BlockSum 34849 34961 7389260674 :=
  block_34849

theorem tail_34849 : Tail 34849 2443690789115 :=
  joinBlock (by decide) (by decide) segment_34849 tail_34961

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_34763 : BlockSum 34763 34849 5775378928 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_34763 : BlockSum 34763 34849 5775378928 :=
  block_34763

theorem tail_34763 : Tail 34763 2449466168043 :=
  joinBlock (by decide) (by decide) segment_34763 tail_34849

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_34693 : BlockSum 34693 34763 6632174830 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_34693 : BlockSum 34693 34763 6632174830 :=
  block_34693

theorem tail_34693 : Tail 34693 2456098342873 :=
  joinBlock (by decide) (by decide) segment_34693 tail_34763

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_34603 : BlockSum 34603 34693 8330954020 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_34603 : BlockSum 34603 34693 8330954020 :=
  block_34603

theorem tail_34603 : Tail 34603 2464429296893 :=
  joinBlock (by decide) (by decide) segment_34603 tail_34693

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_34501 : BlockSum 34501 34603 8380422950 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_34501 : BlockSum 34501 34603 8380422950 :=
  block_34501

theorem tail_34501 : Tail 34501 2472809719843 :=
  joinBlock (by decide) (by decide) segment_34501 tail_34603

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_34403 : BlockSum 34403 34501 8423184440 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_34403 : BlockSum 34403 34501 8423184440 :=
  block_34403

theorem tail_34403 : Tail 34403 2481232904283 :=
  joinBlock (by decide) (by decide) segment_34403 tail_34501

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_34301 : BlockSum 34301 34403 9328637239 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_34301 : BlockSum 34301 34403 9328637239 :=
  block_34301

theorem tail_34301 : Tail 34301 2490561541522 :=
  joinBlock (by decide) (by decide) segment_34301 tail_34403

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_34183 : BlockSum 34183 34301 10232251191 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_34183 : BlockSum 34183 34301 10232251191 :=
  block_34183

theorem tail_34183 : Tail 34183 2500793792713 :=
  joinBlock (by decide) (by decide) segment_34183 tail_34301

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_34057 : BlockSum 34057 34183 8586184626 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_34057 : BlockSum 34057 34183 8586184626 :=
  block_34057

theorem tail_34057 : Tail 34057 2509379977339 :=
  joinBlock (by decide) (by decide) segment_34057 tail_34183

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_33961 : BlockSum 33961 34057 6052986408 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_33961 : BlockSum 33961 34057 6052986408 :=
  block_33961

theorem tail_33961 : Tail 33961 2515432963747 :=
  joinBlock (by decide) (by decide) segment_33961 tail_34057

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_33889 : BlockSum 33889 33961 6084734695 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_33889 : BlockSum 33889 33961 6084734695 :=
  block_33889

theorem tail_33889 : Tail 33889 2521517698442 :=
  joinBlock (by decide) (by decide) segment_33889 tail_33961

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_33811 : BlockSum 33811 33889 6111270031 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_33811 : BlockSum 33811 33889 6111270031 :=
  block_33811

theorem tail_33811 : Tail 33811 2527628968473 :=
  joinBlock (by decide) (by decide) segment_33811 tail_33889

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_33739 : BlockSum 33739 33811 8768660678 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_33739 : BlockSum 33739 33811 8768660678 :=
  block_33739

theorem tail_33739 : Tail 33739 2536397629151 :=
  joinBlock (by decide) (by decide) segment_33739 tail_33811

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_33641 : BlockSum 33641 33739 5288165589 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_33641 : BlockSum 33641 33739 5288165589 :=
  block_33641

theorem tail_33641 : Tail 33641 2541685794740 :=
  joinBlock (by decide) (by decide) segment_33641 tail_33739

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_33581 : BlockSum 33581 33641 9738481799 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_33581 : BlockSum 33581 33641 9738481799 :=
  block_33581

theorem tail_33581 : Tail 33581 2551424276539 :=
  joinBlock (by decide) (by decide) segment_33581 tail_33641

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_33461 : BlockSum 33461 33581 11571636159 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_33461 : BlockSum 33461 33581 11571636159 :=
  block_33461

theorem tail_33461 : Tail 33461 2562995912698 :=
  joinBlock (by decide) (by decide) segment_33461 tail_33581

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_33331 : BlockSum 33331 33461 11666329736 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_33331 : BlockSum 33331 33461 11666329736 :=
  block_33331

theorem tail_33331 : Tail 33331 2574662242434 :=
  joinBlock (by decide) (by decide) segment_33331 tail_33461

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_33199 : BlockSum 33199 33331 9940666470 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_33199 : BlockSum 33199 33331 9940666470 :=
  block_33199

theorem tail_33199 : Tail 33199 2584602908904 :=
  joinBlock (by decide) (by decide) segment_33199 tail_33331

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_33083 : BlockSum 33083 33199 10016706858 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_33083 : BlockSum 33083 33199 10016706858 :=
  block_33083

theorem tail_33083 : Tail 33083 2594619615762 :=
  joinBlock (by decide) (by decide) segment_33083 tail_33199

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_32971 : BlockSum 32971 33083 11921968980 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_32971 : BlockSum 32971 33083 11921968980 :=
  block_32971

theorem tail_32971 : Tail 32971 2606541584742 :=
  joinBlock (by decide) (by decide) segment_32971 tail_33083

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_32839 : BlockSum 32839 32971 11080023078 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_32839 : BlockSum 32839 32971 11080023078 :=
  block_32839

theorem tail_32839 : Tail 32839 2617621607820 :=
  joinBlock (by decide) (by decide) segment_32839 tail_32971

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_32717 : BlockSum 32717 32839 11167048833 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_32717 : BlockSum 32717 32839 11167048833 :=
  block_32717

theorem tail_32717 : Tail 32717 2628788656653 :=
  joinBlock (by decide) (by decide) segment_32717 tail_32839

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_32587 : BlockSum 32587 32717 11258922013 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_32587 : BlockSum 32587 32717 11258922013 :=
  block_32587

theorem tail_32587 : Tail 32587 2640047578666 :=
  joinBlock (by decide) (by decide) segment_32587 tail_32717

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_32467 : BlockSum 32467 32587 13231794072 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_32467 : BlockSum 32467 32587 13231794072 :=
  block_32467

theorem tail_32467 : Tail 32467 2653279372738 :=
  joinBlock (by decide) (by decide) segment_32467 tail_32587

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_32327 : BlockSum 32327 32467 15253281733 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_32327 : BlockSum 32327 32467 15253281733 :=
  block_32327

theorem tail_32327 : Tail 32327 2668532654471 :=
  joinBlock (by decide) (by decide) segment_32327 tail_32467

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_32159 : BlockSum 32159 32327 17312638231 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_32159 : BlockSum 32159 32327 17312638231 :=
  block_32159

theorem tail_32159 : Tail 32159 2685845292702 :=
  joinBlock (by decide) (by decide) segment_32159 tail_32327

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_31973 : BlockSum 31973 32159 19459569196 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_31973 : BlockSum 31973 32159 19459569196 :=
  block_31973

theorem tail_31973 : Tail 31973 2705304861898 :=
  joinBlock (by decide) (by decide) segment_31973 tail_32159

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem block_31769 : BlockSum 31769 31973 13796274703 :=
  checkBlock (by decide) (by decide +kernel)

set_option maxHeartbeats 800000 in
private theorem segment_31769 : BlockSum 31769 31973 13796274703 :=
  block_31769

theorem tail_31769 : Tail 31769 2719101136601 :=
  joinBlock (by decide) (by decide) segment_31769 tail_31973

end MertensSquareBudget

end

section

open Finset Real

namespace MertensSquareBudget

theorem normalized_budget {y : ℝ} (hy : 31622 ≤ y) :
    1.00089 ≤ 10.36 * y * (realTail ⌊y⌋₊ + 5e-8) + 2.964e-6 * y := by
  by_cases hyLast : y ≤ 338000
  · by_cases hy37962 : y ≤ 37962
    · by_cases hy34402 : y ≤ 34402
      · by_cases hy33198 : y ≤ 33198
        · by_cases hy32466 : y ≤ 32466
          · by_cases hy31972 : y ≤ 31972
            · by_cases hy31768 : y ≤ 31768
              · exact norm_budget_grid hy hy31768 (by decide) (by decide)
                  tail_31769 (by norm_num [scale])
              · exact norm_budget_grid (le_of_not_ge hy31768) hy31972 (by decide) (by decide)
                  tail_31973 (by norm_num [scale])
            · by_cases hy32158 : y ≤ 32158
              · exact norm_budget_grid (le_of_not_ge hy31972) hy32158 (by decide) (by decide)
                  tail_32159 (by norm_num [scale])
              · by_cases hy32326 : y ≤ 32326
                · exact norm_budget_grid (le_of_not_ge hy32158) hy32326 (by decide) (by decide)
                    tail_32327 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy32326) hy32466 (by decide) (by decide)
                    tail_32467 (by norm_num [scale])
          · by_cases hy32838 : y ≤ 32838
            · by_cases hy32586 : y ≤ 32586
              · exact norm_budget_grid (le_of_not_ge hy32466) hy32586 (by decide) (by decide)
                  tail_32587 (by norm_num [scale])
              · by_cases hy32716 : y ≤ 32716
                · exact norm_budget_grid (le_of_not_ge hy32586) hy32716 (by decide) (by decide)
                    tail_32717 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy32716) hy32838 (by decide) (by decide)
                    tail_32839 (by norm_num [scale])
            · by_cases hy32970 : y ≤ 32970
              · exact norm_budget_grid (le_of_not_ge hy32838) hy32970 (by decide) (by decide)
                  tail_32971 (by norm_num [scale])
              · by_cases hy33082 : y ≤ 33082
                · exact norm_budget_grid (le_of_not_ge hy32970) hy33082 (by decide) (by decide)
                    tail_33083 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy33082) hy33198 (by decide) (by decide)
                    tail_33199 (by norm_num [scale])
        · by_cases hy33810 : y ≤ 33810
          · by_cases hy33580 : y ≤ 33580
            · by_cases hy33330 : y ≤ 33330
              · exact norm_budget_grid (le_of_not_ge hy33198) hy33330 (by decide) (by decide)
                  tail_33331 (by norm_num [scale])
              · by_cases hy33460 : y ≤ 33460
                · exact norm_budget_grid (le_of_not_ge hy33330) hy33460 (by decide) (by decide)
                    tail_33461 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy33460) hy33580 (by decide) (by decide)
                    tail_33581 (by norm_num [scale])
            · by_cases hy33640 : y ≤ 33640
              · exact norm_budget_grid (le_of_not_ge hy33580) hy33640 (by decide) (by decide)
                  tail_33641 (by norm_num [scale])
              · by_cases hy33738 : y ≤ 33738
                · exact norm_budget_grid (le_of_not_ge hy33640) hy33738 (by decide) (by decide)
                    tail_33739 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy33738) hy33810 (by decide) (by decide)
                    tail_33811 (by norm_num [scale])
          · by_cases hy34056 : y ≤ 34056
            · by_cases hy33888 : y ≤ 33888
              · exact norm_budget_grid (le_of_not_ge hy33810) hy33888 (by decide) (by decide)
                  tail_33889 (by norm_num [scale])
              · by_cases hy33960 : y ≤ 33960
                · exact norm_budget_grid (le_of_not_ge hy33888) hy33960 (by decide) (by decide)
                    tail_33961 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy33960) hy34056 (by decide) (by decide)
                    tail_34057 (by norm_num [scale])
            · by_cases hy34182 : y ≤ 34182
              · exact norm_budget_grid (le_of_not_ge hy34056) hy34182 (by decide) (by decide)
                  tail_34183 (by norm_num [scale])
              · by_cases hy34300 : y ≤ 34300
                · exact norm_budget_grid (le_of_not_ge hy34182) hy34300 (by decide) (by decide)
                    tail_34301 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy34300) hy34402 (by decide) (by decide)
                    tail_34403 (by norm_num [scale])
      · by_cases hy35758 : y ≤ 35758
        · by_cases hy34960 : y ≤ 34960
          · by_cases hy34692 : y ≤ 34692
            · by_cases hy34500 : y ≤ 34500
              · exact norm_budget_grid (le_of_not_ge hy34402) hy34500 (by decide) (by decide)
                  tail_34501 (by norm_num [scale])
              · by_cases hy34602 : y ≤ 34602
                · exact norm_budget_grid (le_of_not_ge hy34500) hy34602 (by decide) (by decide)
                    tail_34603 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy34602) hy34692 (by decide) (by decide)
                    tail_34693 (by norm_num [scale])
            · by_cases hy34762 : y ≤ 34762
              · exact norm_budget_grid (le_of_not_ge hy34692) hy34762 (by decide) (by decide)
                  tail_34763 (by norm_num [scale])
              · by_cases hy34848 : y ≤ 34848
                · exact norm_budget_grid (le_of_not_ge hy34762) hy34848 (by decide) (by decide)
                    tail_34849 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy34848) hy34960 (by decide) (by decide)
                    tail_34961 (by norm_num [scale])
          · by_cases hy35326 : y ≤ 35326
            · by_cases hy35082 : y ≤ 35082
              · exact norm_budget_grid (le_of_not_ge hy34960) hy35082 (by decide) (by decide)
                  tail_35083 (by norm_num [scale])
              · by_cases hy35200 : y ≤ 35200
                · exact norm_budget_grid (le_of_not_ge hy35082) hy35200 (by decide) (by decide)
                    tail_35201 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy35200) hy35326 (by decide) (by decide)
                    tail_35327 (by norm_num [scale])
            · by_cases hy35448 : y ≤ 35448
              · exact norm_budget_grid (le_of_not_ge hy35326) hy35448 (by decide) (by decide)
                  tail_35449 (by norm_num [scale])
              · by_cases hy35572 : y ≤ 35572
                · exact norm_budget_grid (le_of_not_ge hy35448) hy35572 (by decide) (by decide)
                    tail_35573 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy35572) hy35758 (by decide) (by decide)
                    tail_35759 (by norm_num [scale])
        · by_cases hy36886 : y ≤ 36886
          · by_cases hy36318 : y ≤ 36318
            · by_cases hy35950 : y ≤ 35950
              · exact norm_budget_grid (le_of_not_ge hy35758) hy35950 (by decide) (by decide)
                  tail_35951 (by norm_num [scale])
              · by_cases hy36130 : y ≤ 36130
                · exact norm_budget_grid (le_of_not_ge hy35950) hy36130 (by decide) (by decide)
                    tail_36131 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy36130) hy36318 (by decide) (by decide)
                    tail_36319 (by norm_num [scale])
            · by_cases hy36528 : y ≤ 36528
              · exact norm_budget_grid (le_of_not_ge hy36318) hy36528 (by decide) (by decide)
                  tail_36529 (by norm_num [scale])
              · by_cases hy36712 : y ≤ 36712
                · exact norm_budget_grid (le_of_not_ge hy36528) hy36712 (by decide) (by decide)
                    tail_36713 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy36712) hy36886 (by decide) (by decide)
                    tail_36887 (by norm_num [scale])
          · by_cases hy37396 : y ≤ 37396
            · by_cases hy37038 : y ≤ 37038
              · exact norm_budget_grid (le_of_not_ge hy36886) hy37038 (by decide) (by decide)
                  tail_37039 (by norm_num [scale])
              · by_cases hy37216 : y ≤ 37216
                · exact norm_budget_grid (le_of_not_ge hy37038) hy37216 (by decide) (by decide)
                    tail_37217 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy37216) hy37396 (by decide) (by decide)
                    tail_37397 (by norm_num [scale])
            · by_cases hy37566 : y ≤ 37566
              · exact norm_budget_grid (le_of_not_ge hy37396) hy37566 (by decide) (by decide)
                  tail_37567 (by norm_num [scale])
              · by_cases hy37746 : y ≤ 37746
                · exact norm_budget_grid (le_of_not_ge hy37566) hy37746 (by decide) (by decide)
                    tail_37747 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy37746) hy37962 (by decide) (by decide)
                    tail_37963 (by norm_num [scale])
    · by_cases hy47206 : y ≤ 47206
      · by_cases hy41298 : y ≤ 41298
        · by_cases hy39300 : y ≤ 39300
          · by_cases hy38458 : y ≤ 38458
            · by_cases hy38200 : y ≤ 38200
              · exact norm_budget_grid (le_of_not_ge hy37962) hy38200 (by decide) (by decide)
                  tail_38201 (by norm_num [scale])
              · exact norm_budget_grid (le_of_not_ge hy38200) hy38458 (by decide) (by decide)
                  tail_38459 (by norm_num [scale])
            · by_cases hy38728 : y ≤ 38728
              · exact norm_budget_grid (le_of_not_ge hy38458) hy38728 (by decide) (by decide)
                  tail_38729 (by norm_num [scale])
              · by_cases hy39018 : y ≤ 39018
                · exact norm_budget_grid (le_of_not_ge hy38728) hy39018 (by decide) (by decide)
                    tail_39019 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy39018) hy39300 (by decide) (by decide)
                    tail_39301 (by norm_num [scale])
          · by_cases hy40168 : y ≤ 40168
            · by_cases hy39580 : y ≤ 39580
              · exact norm_budget_grid (le_of_not_ge hy39300) hy39580 (by decide) (by decide)
                  tail_39581 (by norm_num [scale])
              · by_cases hy39868 : y ≤ 39868
                · exact norm_budget_grid (le_of_not_ge hy39580) hy39868 (by decide) (by decide)
                    tail_39869 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy39868) hy40168 (by decide) (by decide)
                    tail_40169 (by norm_num [scale])
            · by_cases hy40530 : y ≤ 40530
              · exact norm_budget_grid (le_of_not_ge hy40168) hy40530 (by decide) (by decide)
                  tail_40531 (by norm_num [scale])
              · by_cases hy40926 : y ≤ 40926
                · exact norm_budget_grid (le_of_not_ge hy40530) hy40926 (by decide) (by decide)
                    tail_40927 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy40926) hy41298 (by decide) (by decide)
                    tail_41299 (by norm_num [scale])
        · by_cases hy43590 : y ≤ 43590
          · by_cases hy42436 : y ≤ 42436
            · by_cases hy41680 : y ≤ 41680
              · exact norm_budget_grid (le_of_not_ge hy41298) hy41680 (by decide) (by decide)
                  tail_41681 (by norm_num [scale])
              · by_cases hy42070 : y ≤ 42070
                · exact norm_budget_grid (le_of_not_ge hy41680) hy42070 (by decide) (by decide)
                    tail_42071 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy42070) hy42436 (by decide) (by decide)
                    tail_42437 (by norm_num [scale])
            · by_cases hy42772 : y ≤ 42772
              · exact norm_budget_grid (le_of_not_ge hy42436) hy42772 (by decide) (by decide)
                  tail_42773 (by norm_num [scale])
              · by_cases hy43132 : y ≤ 43132
                · exact norm_budget_grid (le_of_not_ge hy42772) hy43132 (by decide) (by decide)
                    tail_43133 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy43132) hy43590 (by decide) (by decide)
                    tail_43591 (by norm_num [scale])
          · by_cases hy45126 : y ≤ 45126
            · by_cases hy44070 : y ≤ 44070
              · exact norm_budget_grid (le_of_not_ge hy43590) hy44070 (by decide) (by decide)
                  tail_44071 (by norm_num [scale])
              · by_cases hy44578 : y ≤ 44578
                · exact norm_budget_grid (le_of_not_ge hy44070) hy44578 (by decide) (by decide)
                    tail_44579 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy44578) hy45126 (by decide) (by decide)
                    tail_45127 (by norm_num [scale])
            · by_cases hy45736 : y ≤ 45736
              · exact norm_budget_grid (le_of_not_ge hy45126) hy45736 (by decide) (by decide)
                  tail_45737 (by norm_num [scale])
              · by_cases hy46440 : y ≤ 46440
                · exact norm_budget_grid (le_of_not_ge hy45736) hy46440 (by decide) (by decide)
                    tail_46441 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy46440) hy47206 (by decide) (by decide)
                    tail_47207 (by norm_num [scale])
      · by_cases hy63408 : y ≤ 63408
        · by_cases hy53016 : y ≤ 53016
          · by_cases hy49756 : y ≤ 49756
            · by_cases hy47980 : y ≤ 47980
              · exact norm_budget_grid (le_of_not_ge hy47206) hy47980 (by decide) (by decide)
                  tail_47981 (by norm_num [scale])
              · by_cases hy48846 : y ≤ 48846
                · exact norm_budget_grid (le_of_not_ge hy47980) hy48846 (by decide) (by decide)
                    tail_48847 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy48846) hy49756 (by decide) (by decide)
                    tail_49757 (by norm_num [scale])
            · by_cases hy50766 : y ≤ 50766
              · exact norm_budget_grid (le_of_not_ge hy49756) hy50766 (by decide) (by decide)
                  tail_50767 (by norm_num [scale])
              · by_cases hy51828 : y ≤ 51828
                · exact norm_budget_grid (le_of_not_ge hy50766) hy51828 (by decide) (by decide)
                    tail_51829 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy51828) hy53016 (by decide) (by decide)
                    tail_53017 (by norm_num [scale])
          · by_cases hy57372 : y ≤ 57372
            · by_cases hy54370 : y ≤ 54370
              · exact norm_budget_grid (le_of_not_ge hy53016) hy54370 (by decide) (by decide)
                  tail_54371 (by norm_num [scale])
              · by_cases hy55836 : y ≤ 55836
                · exact norm_budget_grid (le_of_not_ge hy54370) hy55836 (by decide) (by decide)
                    tail_55837 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy55836) hy57372 (by decide) (by decide)
                    tail_57373 (by norm_num [scale])
            · by_cases hy59092 : y ≤ 59092
              · exact norm_budget_grid (le_of_not_ge hy57372) hy59092 (by decide) (by decide)
                  tail_59093 (by norm_num [scale])
              · by_cases hy61056 : y ≤ 61056
                · exact norm_budget_grid (le_of_not_ge hy59092) hy61056 (by decide) (by decide)
                    tail_61057 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy61056) hy63408 (by decide) (by decide)
                    tail_63409 (by norm_num [scale])
        · by_cases hy91456 : y ≤ 91456
          · by_cases hy73258 : y ≤ 73258
            · by_cases hy66106 : y ≤ 66106
              · exact norm_budget_grid (le_of_not_ge hy63408) hy66106 (by decide) (by decide)
                  tail_66107 (by norm_num [scale])
              · by_cases hy69382 : y ≤ 69382
                · exact norm_budget_grid (le_of_not_ge hy66106) hy69382 (by decide) (by decide)
                    tail_69383 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy69382) hy73258 (by decide) (by decide)
                    tail_73259 (by norm_num [scale])
            · by_cases hy77950 : y ≤ 77950
              · exact norm_budget_grid (le_of_not_ge hy73258) hy77950 (by decide) (by decide)
                  tail_77951 (by norm_num [scale])
              · by_cases hy83832 : y ≤ 83832
                · exact norm_budget_grid (le_of_not_ge hy77950) hy83832 (by decide) (by decide)
                    tail_83833 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy83832) hy91456 (by decide) (by decide)
                    tail_91457 (by norm_num [scale])
          · by_cases hy139176 : y ≤ 139176
            · by_cases hy101680 : y ≤ 101680
              · exact norm_budget_grid (le_of_not_ge hy91456) hy101680 (by decide) (by decide)
                  tail_101681 (by norm_num [scale])
              · by_cases hy116380 : y ≤ 116380
                · exact norm_budget_grid (le_of_not_ge hy101680) hy116380 (by decide) (by decide)
                    tail_116381 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy116380) hy139176 (by decide) (by decide)
                    tail_139177 (by norm_num [scale])
            · by_cases hy179980 : y ≤ 179980
              · exact norm_budget_grid (le_of_not_ge hy139176) hy179980 (by decide) (by decide)
                  tail_179981 (by norm_num [scale])
              · by_cases hy276346 : y ≤ 276346
                · exact norm_budget_grid (le_of_not_ge hy179980) hy276346 (by decide) (by decide)
                    tail_276347 (by norm_num [scale])
                · exact norm_budget_grid (le_of_not_ge hy276346) hyLast (by decide) (by decide)
                    tail_338001 (by norm_num [scale])
  · have hS : 0 ≤ realTail ⌊y⌋₊ := by unfold realTail; positivity
    have hY : 0 ≤ y := by linarith only [hy]
    have hProd : 0 ≤ 10.36 * y * (realTail ⌊y⌋₊ + 5e-8) := by positivity
    linarith only [hProd, lt_of_not_ge hyLast]

private theorem log_billion_lower : (20.72 : ℝ) ≤ log ((10 : ℝ)^9) := by
  apply (Real.le_log_iff_exp_le (by positivity)).2
  apply le_of_pow_le_pow_left₀ (by decide : (25 : ℕ) ≠ 0) (by positivity)
  calc
    exp (20.72 : ℝ) ^ (25 : ℕ) = exp (1 : ℝ) ^ (518 : ℕ) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      norm_num
    _ ≤ (2.7183 : ℝ) ^ (518 : ℕ) := pow_le_pow_left₀ (Real.exp_nonneg _)
      (by linarith only [Real.exp_one_lt_d9]) _
    _ ≤ ((10 : ℝ) ^ 9) ^ (25 : ℕ) := by
      rw [show (2.7183 : ℝ) = 27183 / 10000 by norm_num, div_pow]
      apply (div_le_iff₀ (by positivity)).mpr
      have hn : (27183 : ℕ) ^ 518 ≤ ((10 : ℕ) ^ 9) ^ 25 * 10000 ^ 518 := by decide +kernel
      exact_mod_cast hn

private theorem log_trillion_upper : log ((10 : ℝ)^12) ≤ 28 := by
  apply (Real.log_le_iff_le_exp (by positivity)).2
  calc
    (10 : ℝ)^12 ≤ (2.7182818283 : ℝ)^28 := by norm_num
    _ ≤ (exp (1 : ℝ))^28 :=
      pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le _
    _ = exp 28 := by rw [← Real.exp_nat_mul]; norm_num

private theorem floor_sqrt_nat (n : ℕ) : ⌊√(n : ℝ)⌋₊ = n.sqrt := by
  apply (Nat.floor_eq_iff (Real.sqrt_nonneg _)).mpr
  constructor
  · exact Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' n)
  · apply (Real.sqrt_lt (Nat.cast_nonneg n) (by positivity)).mpr
    exact_mod_cast Nat.lt_succ_sqrt' n


theorem high_range_budget {n : ℕ} (data : MertensOuterSquare.enclosure) (hlo : 10^9 ≤ n) (hhi : n ≤ 10^12) :
    (0.94 : ℝ) / (√(n : ℝ) * log (n : ℝ)) +
        0.06 / (√(n : ℝ) * log (n : ℝ)) + 1 / (n : ℝ) ≤
      0.5 * (∑ p ∈ (Ioc n.sqrt MertensOuterSquare.H).filter Nat.Prime, 1 / (p : ℝ)^2) +
        2.964e-6 / log (n : ℝ) := by
  let x := (n : ℝ)
  let y := √x
  let L := log x
  let S := realTail n.sqrt + (5e-8 : ℝ)
  let total := ∑ p ∈ (Ioc n.sqrt MertensOuterSquare.H).filter Nat.Prime, 1 / (p : ℝ)^2
  change 0.94 / (y * L) + 0.06 / (y * L) + 1 / x ≤ 0.5 * total + 2.964e-6 / L
  have hR : n.sqrt ≤ 1000000 := by
    have hr := Nat.sqrt_le' n
    by_contra! hn
    have he := Nat.pow_le_pow_left hn 2
    norm_num at he hr hhi
    omega
  have hI : Ioc 1000000 MertensOuterSquare.H = Ico 1000001 (MertensOuterSquare.H+1) := by
    ext p
    simp only [mem_Ioc, mem_Ico]
    omega
  have hOuter := MertensOuterSquare.outer_lower data
  have hTotal : total = realTail n.sqrt +
      MertensOuterSquare.squareSum 1000001 (MertensOuterSquare.H+1) := by
    unfold total realTail MertensOuterSquare.squareSum
    rw [← Ioc_union_Ioc_eq_Ioc hR (by decide : 1000000 ≤ MertensOuterSquare.H),
      filter_union]
    rw [sum_union ((Ioc_disjoint_Ioc_of_le (le_refl 1000000)).mono
      (filter_subset ..) (filter_subset ..)), hI]
  have hST : S ≤ total := by
    rw [hTotal]
    exact add_le_add le_rfl hOuter
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left hST (by norm_num)) le_rfl)
  change _ ≤ 0.5 * S + 2.964e-6 / L
  have hxlo : (10 : ℝ)^9 ≤ x := by
    dsimp only [x]
    exact_mod_cast hlo
  have hxhi : x ≤ (10 : ℝ)^12 := by
    dsimp only [x]
    exact_mod_cast hhi
  have hx : 0 < x := (by norm_num : (0:ℝ) < 10^9).trans_le hxlo
  have hy : (31622 : ℝ) ≤ y :=
    Real.le_sqrt_of_sq_le ((by norm_num : (31622 : ℝ)^2 ≤ 10^9).trans hxlo)
  have hypos : 0 < y := by linarith only [hy]
  have hLlo : (20.72 : ℝ) ≤ L := log_billion_lower.trans (Real.log_le_log (by positivity) hxlo)
  have hLhi : L ≤ 28 := (Real.log_le_log hx hxhi).trans log_trillion_upper
  have hL : 0 < L := by linarith only [hLlo]
  have hS : 0 ≤ S := by unfold S realTail; positivity
  have htail := normalized_budget hy
  change 1.00089 ≤ 10.36 * y * (realTail ⌊√(n:ℝ)⌋₊ + 5e-8) + 2.964e-6 * y at htail
  rw [floor_sqrt_nat] at htail
  have hratio : L / y ≤ (0.00089 : ℝ) := by
    calc
      _ ≤ (28:ℝ) / 31622 := div_le_div₀ (by norm_num) hLhi (by norm_num) hy
      _ ≤ _ := by norm_num
  have hcap : 10.36 * y * S ≤ (0.5 * S) * (y*L) := by
    have hc : (10.36 : ℝ) ≤ 0.5 * L := by linarith only [hLlo]
    calc
      _ ≤ (0.5 * L) * y * S :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hypos.le) hS
      _ = _ := by ring
  have hySq : y*y = x := Real.mul_self_sqrt hx.le
  have hden := mul_pos hypos hL
  have hend : 1 / x * (y*L) = L/y := by
    apply (eq_div_iff hypos.ne').mpr
    calc
      _ = 1 / x * (y*y) * L := by ring
      _ = _ := by rw [hySq]; field_simp
  apply le_of_mul_le_mul_right _ hden
  calc
    _ = 1 + L/y := by
      rw [add_mul, add_mul, div_mul_cancel₀ _ hden.ne', div_mul_cancel₀ _ hden.ne', hend]
      ring
    _ ≤ 10.36 * y * S + 2.964e-6 * y := by
      change 1.00089 ≤ 10.36 * y * S + 2.964e-6 * y at htail
      linarith only [hratio, htail]
    _ ≤ (0.5 * S)*(y*L) + 2.964e-6 * y := add_le_add hcap le_rfl
    _ = _ := by field_simp [hL.ne']

end MertensSquareBudget


end

section

namespace MertensRemainingBudget

open Real Finset

private theorem log_trillion_upper : log ((10 : ℝ)^12) ≤ 28 := by
  apply (Real.log_le_iff_le_exp (by positivity)).2
  calc
    (10 : ℝ)^12 ≤ (2.7182818283 : ℝ)^28 := by norm_num
    _ ≤ (exp (1 : ℝ))^28 :=
      pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le _
    _ = exp 28 := by rw [← Real.exp_nat_mul]; norm_num


theorem top_relative_budget {x : ℝ} (hlo : 750000000000 ≤ x) (hhi : x ≤ 10^12) :
    (2.89e-6 : ℝ) / log x + 0.06 / (√x * log x) + 1 / x ≤ 2.964e-6 / log x := by
  have hx : 0 < x := (by norm_num : (0 : ℝ) < 750000000000).trans_le hlo
  have hy : (860000 : ℝ) ≤ √x :=
    Real.le_sqrt_of_sq_le ((by norm_num : (860000 : ℝ)^2 ≤ 750000000000).trans hlo)
  have hy0 : 0 < √x := Real.sqrt_pos.mpr hx
  have hL : 0 < log x := Real.log_pos ((by norm_num : (1 : ℝ) < 750000000000).trans_le hlo)
  have hLhi : log x ≤ 28 := (Real.log_le_log hx hhi).trans log_trillion_upper
  have h₁ : (0.06 : ℝ) / √x ≤ (0.06 : ℝ) / 860000 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy
  have h₂ : log x / x ≤ (28 : ℝ) / 750000000000 :=
    div_le_div₀ (by norm_num) hLhi (by norm_num) hlo
  have hmul : 0.06 / (√x * log x) * log x = (0.06 : ℝ) / √x := by
    field_simp [hL.ne', hy0.ne']
  apply le_of_mul_le_mul_right _ hL
  rw [add_mul, add_mul, div_mul_cancel₀ _ hL.ne', div_mul_cancel₀ _ hL.ne', hmul]
  rw [show 1 / x * log x = log x / x by ring]
  linarith only [h₁,h₂]


theorem budget_from_chebyshev {n : ℕ} (data : MertensOuterSquare.enclosure) (h₁₀ : 10^9 ≤ n) (h₁₂ : n ≤ 10^12)
    (hmid : n ≤ 750000000000 → (n : ℝ) - Chebyshev.psi n ≤ 0.94 * √(n : ℝ))
    (htop : 750000000000 < n → (n : ℝ) - Chebyshev.psi n ≤ 2.89e-6 * n) :
    ((n : ℝ) - Chebyshev.psi n) / ((n : ℝ) * log n) +
          0.06 / (√(n : ℝ) * log n) + 1 / (n : ℝ) ≤
      0.5 * (∑ p ∈ (Ioc n.sqrt MertensOuterSquare.H).filter Nat.Prime, 1 / (p : ℝ)^2) +
        2.964e-6 / log n := by
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog : 0 < log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hroot := Real.sqrt_pos.mpr hnpos
  have hs : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hnpos.le
  have hcomp (c : ℝ) (h : (n : ℝ) - Chebyshev.psi n ≤ c * √(n : ℝ)) :
      ((n : ℝ) - Chebyshev.psi n) / ((n : ℝ) * log n) ≤ c / (√(n : ℝ) * log n) := by
    calc
      _ ≤ (c * √(n : ℝ)) / ((n : ℝ) * log n) :=
        div_le_div_of_nonneg_right h (by positivity)
      _ = (c * √(n : ℝ)) / ((√(n : ℝ) * √(n : ℝ)) * log n) := by rw [hs]
      _ = _ := by field_simp [hroot.ne', hlog.ne']
  by_cases hm : n ≤ 750000000000
  · have hpr := MertensSquareBudget.high_range_budget data h₁₀ h₁₂
    exact (add_le_add (add_le_add (hcomp _ (hmid hm)) le_rfl) le_rfl).trans hpr
  · have hb := top_relative_budget (x := (n : ℝ))
      (by exact_mod_cast (le_of_lt (lt_of_not_ge hm)))
      (by exact_mod_cast h₁₂)
    have htail : 0 ≤ 0.5 * (∑ p ∈ (Ioc n.sqrt MertensOuterSquare.H).filter Nat.Prime, 1 / (p : ℝ)^2) :=
      mul_nonneg (by norm_num) (sum_nonneg (fun _ _ => by positivity))
    have htop' : ((n : ℝ) - Chebyshev.psi n) / ((n : ℝ) * log n) ≤ 2.89e-6 / log (n : ℝ) := by
      calc
        _ ≤ (2.89e-6 * (n : ℝ)) / ((n : ℝ) * log n) :=
          div_le_div_of_nonneg_right (htop (lt_of_not_ge hm)) (by positivity)
        _ = _ := by field_simp
    calc
      _ ≤ 2.89e-6 / log (n : ℝ) + 0.06 / (√(n : ℝ) * log n) + 1 / (n : ℝ) :=
        (add_le_add (add_le_add htop' le_rfl) le_rfl)
      _ ≤ 2.964e-6 / log (n : ℝ) := hb
      _ ≤ _ := le_add_of_nonneg_left htail

end MertensRemainingBudget


end

section

/- Endpoint and constant lemmas adapted from Taskc98e29c7c40440bfed306184. Apache-2.0. -/
namespace MertensLowerTransferCheck

open Finset Real

noncomputable abbrev M : ℝ :=
  Real.eulerMascheroniConstant + ∑' p : Nat.Primes,
    (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ))

noncomputable def mainTerm (x : ℝ) : ℝ :=
  Real.log (Real.log x) + M - (2.964e-6 : ℝ) / Real.log x

noncomputable def intSum (n : ℕ) : ℝ :=
  ∑ p ∈ (range n).filter Nat.Prime, 1 / (p : ℝ)

theorem mainTerm_mono {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    mainTerm a ≤ mainTerm b := by
  have hlo := Real.log_pos ha
  have hl := Real.log_le_log (zero_lt_one.trans ha) hab
  have hll := Real.log_le_log hlo hl
  have hd := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2.964e-6) hlo hl
  exact sub_le_sub (add_le_add hll le_rfl) hd

theorem assemble
    (small : ∀ x : ℝ, Real.exp 10 < x → x ≤ (10 : ℝ)^6 →
      mainTerm x ≤ intSum (Nat.ceil x))
    (mid : ∀ x : ℝ, (10 : ℝ)^6 < x → x ≤ (10 : ℝ)^9 →
      mainTerm x ≤ intSum (Nat.ceil x))
    (upper : ∀ n : ℕ, 10^9 < n → n ≤ 10^12 → mainTerm n ≤ intSum n) :
    ∀ x : ℝ, Real.exp 10 < x → x ≤ (10 : ℝ)^12 →
      mainTerm x ≤ intSum (Nat.ceil x) := by
  intro x h₀ hx
  by_cases hs : x ≤ (10 : ℝ)^6
  · exact small x h₀ hs
  by_cases hm : x ≤ (10 : ℝ)^9
  · exact mid x (lt_of_not_ge hs) hm
  have hmin : (10 : ℕ)^9 < Nat.ceil x := Nat.lt_ceil.mpr (by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using lt_of_not_ge hm)
  have hmax : Nat.ceil x ≤ (10 : ℕ)^12 := Nat.ceil_le.mpr (by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hx)
  have hxpos : (1 : ℝ) < x :=
    (by norm_num : (1 : ℝ) ≤ 10^9).trans_lt (lt_of_not_ge hm)
  apply (mainTerm_mono hxpos (Nat.le_ceil x)).trans
  exact upper _ hmin hmax

end MertensLowerTransferCheck


end

section

open Filter Real Finset
open scoped Topology

namespace MertensConditionalCompletion

open MertensLowerTransferCheck

noncomputable def remainder (n : ℕ) : ℝ :=
  ((n : ℝ) - Chebyshev.psi n) / ((n : ℝ) * log n) +
    0.06 / (√(n : ℝ) * log n) + 1 / (n : ℝ) -
    (0.5 * (∑ p ∈ (Ioc n.sqrt MertensOuterSquare.H).filter Nat.Prime, 1 / (p : ℝ)^2) +
      2.964e-6 / log n)


def SignedEstimate (n : ℕ) : Prop :=
  ∃ link : ℝ → ℝ, Tendsto link atTop (𝓝 0) ∧
    ∀ᶠ b in atTop, link b ≤ intSum n - mainTerm n + remainder n

theorem discrete_from_signed {n : ℕ} (data : MertensOuterSquare.enclosure) (hn₁ : 10^9 ≤ n) (hn₂ : n ≤ 10^12)
    (hmid : n ≤ 750000000000 → (n : ℝ) - Chebyshev.psi n ≤ 0.94 * √(n : ℝ))
    (htop : 750000000000 < n → (n : ℝ) - Chebyshev.psi n ≤ 2.89e-6 * n)
    (hsigned : SignedEstimate n) :
    mainTerm n ≤ intSum n := by
  obtain ⟨link, hlimit, hbound⟩ := hsigned
  have hbudget : remainder n ≤ 0 :=
    sub_nonpos.mpr (MertensRemainingBudget.budget_from_chebyshev data hn₁ hn₂ hmid htop)
  have hDom : ∀ᶠ b in atTop, link b ≤ intSum n - mainTerm n := by
    filter_upwards [hbound] with b hb
    exact hb.trans (add_le_of_nonpos_right hbudget)
  exact sub_nonneg.mp (le_of_tendsto hlimit hDom)


theorem target_from_inputs
    (small : ∀ x : ℝ, exp 10 < x → x ≤ (10 : ℝ)^6 →
      mainTerm x ≤ intSum (Nat.ceil x))
    (mid : ∀ x : ℝ, (10 : ℝ)^6 < x → x ≤ (10 : ℝ)^9 →
      mainTerm x ≤ intSum (Nat.ceil x))
    (data : MertensOuterSquare.enclosure)
    (hsigned : ∀ n : ℕ, 10^9 < n → n ≤ 10^12 → SignedEstimate n)
    (hmid : ∀ n : ℕ, 10^9 < n → n ≤ 750000000000 →
      (n : ℝ) - Chebyshev.psi n ≤ 0.94 * √(n : ℝ))
    (htop : ∀ n : ℕ, 750000000000 < n → n ≤ 10^12 →
      (n : ℝ) - Chebyshev.psi n ≤ 2.89e-6 * n) :
    (let M0 : ℝ := Real.eulerMascheroniConstant + ∑' p : Nat.Primes,
      (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ));
      ∀ x : ℝ, Real.exp 10 < x → x ≤ (10 : ℝ)^12 →
        Real.log (Real.log x) + M0 - (2.964e-6 : ℝ) / Real.log x ≤
          ∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) := by
  apply assemble small mid
  intro n hn₁ hn₂
  exact discrete_from_signed data hn₁.le hn₂ (hmid n hn₁)
    (fun hn => htop n hn hn₂) (hsigned n hn₁ hn₂)

end MertensConditionalCompletion


end

section



section

open Finset Real Filter Topology MeasureTheory Asymptotics Mertens


namespace MertensLowerTransfer
noncomputable section

def primeSum (x : ℝ) := ∑ p ∈ (Ioc 0 ⌊x⌋₊).filter Nat.Prime, (1:ℝ)/p
def strictSum (x : ℝ) := ∑ p ∈ (range ⌈x⌉₊).filter Nat.Prime, (1:ℝ)/p
def mertensConstant := Real.eulerMascheroniConstant +
  ∑' p : Nat.Primes, (log (1-1/((p:ℕ):ℝ))+1/((p:ℕ):ℝ))

theorem constant_eq : mertensConstant=M := by
  let g : ℕ→ℝ := fun p => log (1-1/(p:ℝ))+1/(p:ℝ)
  have hid : (∑' p : Nat.Primes, g p.val) = ∑' n : ℕ, M_eq_summand n := by
    change (∑' p : {n : ℕ // n∈{k : ℕ | k.Prime}}, g p.val) = _
    rw [tsum_subtype (s:={k : ℕ | k.Prime}) g]
    apply tsum_congr
    intro n
    by_cases h : n.Prime <;> simp [Set.indicator,g,M_eq_summand,h]
  rw [mertensConstant,show (∑' p : Nat.Primes, (log (1-1/((p:ℕ):ℝ))+1/((p:ℕ):ℝ))) =
    ∑' p : Nat.Primes, g p.val from rfl,hid,tsum_M_eq_summand_eq,γ.eq_eulerMascheroni]
  ring

theorem strict_endpoints (x : ℝ) (hx : 0<x) :
    strictSum x ≤ primeSum x ∧ primeSum x ≤ strictSum x+1/x := by
  classical
  let A := (range ⌈x⌉₊).filter Nat.Prime
  let B := (Ioc 0 ⌊x⌋₊).filter Nat.Prime
  have hAB : A⊆B := by
    intro p hp
    obtain ⟨h,hh⟩ := mem_filter.mp hp
    have hpx : (p:ℝ)<x := Nat.lt_ceil.mp (mem_range.mp h)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hh.pos,(Nat.le_floor_iff hx.le).mpr hpx.le⟩,hh⟩
  have hr (p : ℕ) (hp : p∈B \ A) : (p:ℝ)=x := by
    obtain ⟨hb,ha⟩ := mem_sdiff.mp hp
    obtain ⟨hI,hh⟩ := mem_filter.mp hb
    refine le_antisymm ((Nat.le_floor_iff hx.le).mp (mem_Ioc.mp hI).2) ?_
    by_contra! hl
    exact ha (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr hl),hh⟩)
  have hc : (B \ A).card≤1 := by
    rw [card_le_one]
    intro p hp q hq
    exact_mod_cast (hr p hp).trans (hr q hq).symm
  have hsum := sum_sdiff (f:=fun p : ℕ => 1/(p:ℝ)) hAB
  have hnon : 0≤∑ p ∈ B \ A, 1/(p:ℝ) := sum_nonneg (fun p _ => by positivity)
  have hmax : (∑ p ∈ B \ A, 1/(p:ℝ)) ≤ 1/x := by
    rw [sum_congr rfl (fun (p : ℕ) hp => show 1/(p:ℝ)=1/x by rw [hr p hp]),sum_const,nsmul_eq_mul]
    simpa using mul_le_mul_of_nonneg_right (show ((B \ A).card:ℝ)≤1 by exact_mod_cast hc) (by positivity : 0≤1/x)
  change (∑ p∈A, 1/(p:ℝ)) ≤ (∑ p∈B, 1/(p:ℝ)) ∧
    (∑ p∈B, 1/(p:ℝ)) ≤ (∑ p∈A, 1/(p:ℝ))+1/x
  constructor <;> linarith only [hsum,hnon,hmax]

end

end MertensLowerTransfer

end

section

open Complex ArithmeticFunction Finset SchoenfeldRH SchoenfeldRH.Explicit

/- Smoothed estimate adapted from qmhou, Taskbae69ead3f01988b1d051b0c, revision 12663a811. Apache-2.0. -/
namespace MertensSmoothedMid

theorem zero_weight_le (hRH : RiemannHypothesis) {B : ℝ} (hB : 1/2 ≤ B) :
    zeroSumW B ≤ 1/20 := by
  have hp : 0 < B := by linarith only [hB]
  refine (Summable.tsum_le_tsum ?_ (summable_zeroSumW hRH B hp)
    (summable_zero_inv_norm_sq hRH)).trans (tsum_zero_inv_norm_sq_le hRH)
  intro r
  have hr := riemannXi_zero_re_of_RH hRH r.2
  have hn : 0 < ‖(r : ℂ)‖ := norm_pos_iff.mpr (riemannXi_zero_ne_zero r.2)
  have hm : ‖(r : ℂ)‖ ≤ ‖((B : ℂ) + 1/2) - (r : ℂ)‖ := by
    nlinarith only [norm_sq_of_re_eq_half hr, norm_sq_shift_sub hr B,
      norm_nonneg (((B : ℂ) + 1/2) - (r : ℂ)), hn, mul_nonneg (sub_nonneg.mpr hB) (by linarith only [hB] : 0 ≤ B + 1/2)]
  rw [pow_two]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hn hn)
    (mul_le_mul_of_nonneg_left hm hn.le)


theorem smoothed_pole_error (hRH : RiemannHypothesis) (x : ℝ) (hX2 : 2 ≤ x)
    (lam : ℝ) (hlam : 1 < lam) :
    |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n : ℝ) * (1-((n : ℝ)/x)^(-lam))) +
      x^lam * (LSeries (fun n => ((Λ n : ℝ) : ℂ)) (lam : ℂ)).re - lam*x/(lam-1)|
      ≤ lam * Real.sqrt x / 20 + 3 := by
  have hX : 1 ≤ x := by linarith only [hX2]
  have hX0 : 0 < x := by linarith only [hX2]
  have hl0 : 0 ≤ lam := by linarith only [hlam]
  have hne' : ∀ k : ℕ, trivZero k + ((-lam : ℝ) : ℂ) ≠ 0 := by
    intro k h
    have := congrArg re h
    rw [add_re, trivZero_re, ofReal_re, zero_re] at this
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith
  obtain ⟨hZs, hTs, hE⟩ := MertensMidUpper.RealExplicit.explicit_formula_real x hX (-lam) (Or.inr (by linarith)) hne'
  set S : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n : ℝ) * (1 - ((n : ℝ)/x)^(-lam)) with hS
  have hs : 1 < ((lam : ℝ) : ℂ).re := by rw [ofReal_re]; linarith
  have hξ : riemannXi (lam : ℂ) ≠ 0 := fun h => by linarith [(riemannXi_zero_re_mem h).2]
  have hPZ := (hasSum_hadamard_riemannXi hξ).summable.hasSum
  have hPT := (hasSum_trivZero (s := (lam : ℂ)) (by rw [ofReal_re]; linarith)).summable.hasSum
  have hL := neg_logDeriv_zeta_eq hs
  set a : ℕ → ℂ := fun n => ((Λ n : ℝ) : ℂ) with ha
  have hLS : LSeries a lam = -(deriv riemannZeta lam / riemannZeta lam) := by
    have h1 := LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
    change LSeries a lam = _ at h1
    rw [h1, neg_div]
  set XL : ℂ := (((x : ℝ) ^ lam : ℝ) : ℂ) with hXL
  set Q : ℂ → ℂ := fun w => lam * ((x : ℝ) : ℂ) ^ w / (w * (lam - w)) with hQdef
  have hQ : ∀ w : ℂ, w ≠ 0 → (lam : ℂ) - w ≠ 0 →
      pairE x (-lam) w + XL * (1 / (lam - w) + 1 / w) = Q w := by
    intro w hw0 hwl
    have e : ((x : ℝ) : ℂ) ^ (-(((-lam : ℝ)) : ℂ)) = XL := by
      rw [hXL, ofReal_cpow hX0.le, ofReal_neg, neg_neg]
    have hwl' : w + -(lam : ℂ) ≠ 0 := fun h => hwl (by linear_combination -h)
    have hwl'' : w - (lam : ℂ) ≠ 0 := fun h => hwl (by linear_combination -h)
    unfold pairE
    rw [e]
    simp only [hQdef, ofReal_neg]
    field_simp
    ring
  set Z : ℂ := ∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
    (analyticOrderNatAt riemannXi ρ : ℂ) * pairE x (-lam) ρ with hZdef
  set T : ℂ := ∑' k : ℕ, pairE x (-lam) (trivZero k) with hTdef
  have hρre : ∀ ρ : {ρ : ℂ // riemannXi ρ = 0}, (lam : ℂ) - (ρ : ℂ) ≠ 0 := fun ρ h => by
    have := congrArg re h
    rw [sub_re, ofReal_re, zero_re] at this
    linarith [(riemannXi_zero_re_mem ρ.2).2]
  have hkre : ∀ k : ℕ, (lam : ℂ) - trivZero k ≠ 0 := fun k h => by
    have := congrArg re h
    rw [sub_re, ofReal_re, zero_re, trivZero_re] at this
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith
  have hZQ : HasSum (fun ρ : {ρ : ℂ // riemannXi ρ = 0} => (analyticOrderNatAt riemannXi ρ : ℂ) * Q ρ)
      (Z + XL * ∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
        (analyticOrderNatAt riemannXi ρ : ℂ) * (1 / ((lam : ℂ) - ρ) + 1 / ρ)) := by
    have := hZs.hasSum.add (hPZ.mul_left XL)
    have key : (fun ρ : {ρ : ℂ // riemannXi ρ = 0} => (analyticOrderNatAt riemannXi ρ : ℂ) * Q ρ)
        = fun ρ : {ρ : ℂ // riemannXi ρ = 0} => (analyticOrderNatAt riemannXi ρ : ℂ) * pairE x (-lam) ρ
          + XL * ((analyticOrderNatAt riemannXi ρ : ℂ) * (1 / ((lam : ℂ) - ρ) + 1 / ρ)) :=
      funext fun ρ => by rw [← hQ ρ (riemannXi_zero_ne_zero ρ.2) (hρre ρ)]; ring
    rw [key]
    exact this
  have hTQ : HasSum (fun k : ℕ => Q (trivZero k))
      (T + XL * ∑' k : ℕ, (1 / ((lam : ℂ) - trivZero k) + 1 / trivZero k)) := by
    have := hTs.hasSum.add (hPT.mul_left XL)
    have key : (fun k : ℕ => Q (trivZero k))
        = fun k => pairE x (-lam) (trivZero k)
          + XL * (1 / ((lam : ℂ) - trivZero k) + 1 / trivZero k) :=
      funext fun k => (hQ _ (trivZero_ne_zero k) (hkre k)).symm
    rw [key]
    exact this
  have h1l : (lam : ℂ) - 1 ≠ 0 := fun h => by
    have := congrArg re h
    rw [sub_re, ofReal_re, zero_re, one_re] at this
    linarith
  have hmain : (S : ℂ) + XL * LSeries a lam
      = Q 1 - (Real.log (2 * Real.pi) : ℂ)
        - (∑' ρ : {ρ : ℂ // riemannXi ρ = 0}, (analyticOrderNatAt riemannXi ρ : ℂ) * Q ρ)
        - ∑' k : ℕ, Q (trivZero k) := by
    have e1 : ((1 - (x : ℝ) ^ (-(-lam)) : ℝ) : ℂ) = 1 - XL := by
      rw [hXL, neg_neg]; push_cast; ring
    rw [hZQ.tsum_eq, hTQ.tsum_eq, ← hQ 1 one_ne_zero h1l, hE, e1, hLS, hL]
    ring
   
  set ZQ : ℂ := ∑' ρ : {ρ : ℂ // riemannXi ρ = 0}, (analyticOrderNatAt riemannXi ρ : ℂ) * Q ρ with hZQdef
  set TQ : ℂ := ∑' k : ℕ, Q (trivZero k) with hTQdef
  set Lre : ℝ := (LSeries a lam).re with hLre
  have hQ1 : Q 1 = ((lam * x / (lam - 1) : ℝ) : ℂ) := by
    simp only [hQdef, cpow_one]
    push_cast
    ring
  have hre : S + (x : ℝ) ^ lam * Lre
      = lam * x / (lam - 1) - Real.log (2 * Real.pi) - ZQ.re - TQ.re := by
    have hXLre : (XL * LSeries a lam).re = (x : ℝ) ^ lam * Lre := by rw [hXL, re_ofReal_mul]
    have := congrArg re hmain
    rw [hQ1, ← ofReal_sub] at this
    simp only [add_re, sub_re, ofReal_re, hXLre] at this
    exact this
   
  have hZ : ‖ZQ‖ ≤ lam * Real.sqrt x * zeroSumW (lam - 1 / 2) := by
    refine norm_tsum_zero_le hRH (by linarith) _ _ fun ρ => ?_
    have hρ := riemannXi_zero_re_of_RH hRH ρ.2
    have hnum : ‖((x : ℝ) : ℂ) ^ (ρ : ℂ)‖ = Real.sqrt x := by
      rw [norm_cpow_eq_rpow_re_of_pos hX0, hρ, Real.sqrt_eq_rpow]
    have hden : (lam : ℂ) - (ρ : ℂ) = (((lam - 1 / 2 : ℝ) : ℂ) + 1 / 2) - (ρ : ℂ) := by
      push_cast; ring
    simp only [hQdef]
    rw [norm_mul, Complex.norm_natCast, norm_div, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hl0, hnum, hden]
    apply le_of_eq
    ring
   
  have hQreal : ∀ r : ℝ, Q (r : ℂ) = ((lam * (x : ℝ) ^ r / (r * (lam - r)) : ℝ) : ℂ) := by
    intro r
    simp only [hQdef]
    rw [← ofReal_cpow hX0.le]
    push_cast
    ring
  have hT : -(1 / 3 : ℝ) ≤ TQ.re := by
    have hg : HasSum (fun k : ℕ => -(1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k) (-(1 / 4 : ℝ) * (1 - 1 / 4)⁻¹) :=
      (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hq : HasSum (fun k : ℕ => (Q (trivZero k)).re) TQ.re := by
      have := Complex.reCLM.hasSum hTQ.summable.hasSum
      simpa only [Complex.reCLM_apply] using this
    have hle : ∀ k : ℕ, -(1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k ≤ (Q (trivZero k)).re := by
      intro k
      rw [trivZero_eq_ofReal, hQreal, ofReal_re]
      set r : ℝ := -(2 * ((k : ℝ) + 1)) with hr_def
      have hk : (0 : ℝ) ≤ k := k.cast_nonneg
      have hr : r ≤ -2 := by rw [hr_def]; linarith
      have h2r : (2 : ℝ) ^ r = 1 / 4 * (1 / 4 : ℝ) ^ k := by
        have e : r = -(((2 * (k + 1) : ℕ)) : ℝ) := by rw [hr_def]; push_cast; ring
        rw [e, Real.rpow_neg (by norm_num), Real.rpow_natCast, pow_mul, ← pow_succ' (1 / 4 : ℝ) k,
          ← inv_pow]
        norm_num
      have hxr : (x : ℝ) ^ r ≤ 1 / 4 * (1 / 4 : ℝ) ^ k := by
        rw [← h2r]
        exact Real.rpow_le_rpow_of_nonpos (by norm_num) hX2 (by linarith)
      have hxr0 : 0 ≤ (x : ℝ) ^ r := by positivity
      have e : lam * (x : ℝ) ^ r / (r * (lam - r))
          = -((lam / (lam - r)) * (1 / (-r)) * (x : ℝ) ^ r) := by
        have h1 : r ≠ 0 := by linarith
        have h2 : lam - r ≠ 0 := by linarith
        field_simp
      rw [e, neg_mul, neg_le_neg_iff]
      have hA : lam / (lam - r) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have hA0 : 0 ≤ lam / (lam - r) := div_nonneg hl0 (by linarith)
      have hB : 1 / (-r) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have hB0 : 0 ≤ 1 / (-r) := div_nonneg zero_le_one (by linarith)
      calc lam / (lam - r) * (1 / (-r)) * (x : ℝ) ^ r ≤ 1 * 1 * (1 / 4 * (1 / 4 : ℝ) ^ k) := by
            gcongr
        _ = _ := by ring
    have := hasSum_le hle hg hq
    norm_num at this
    linarith
   
  have hT0 : TQ.re ≤ 0 := by
    have hq : HasSum (fun k : ℕ => (Q (trivZero k)).re) TQ.re := by
      simpa only [Complex.reCLM_apply] using (Complex.reCLM.hasSum hTQ.summable.hasSum)
    refine hasSum_le (g := fun _ : ℕ => (0 : ℝ)) (fun k => ?_) hq hasSum_zero
    rw [trivZero_eq_ofReal, hQreal, ofReal_re]
    have hr : -(2 * ((k : ℝ) + 1)) ≤ 0 := neg_nonpos.mpr (by positivity)
    exact div_nonpos_of_nonneg_of_nonpos (mul_nonneg hl0 (Real.rpow_nonneg hX0.le _))
      (mul_nonpos_of_nonpos_of_nonneg hr (sub_nonneg.mpr (hr.trans hl0)))
  have hw := zero_weight_le hRH (by linarith only [hlam] : 1/2 ≤ lam-1/2)
  have hZsmall := hZ.trans (mul_le_mul_of_nonneg_left hw (mul_nonneg hl0 (Real.sqrt_nonneg x)))
  have hzlo := (neg_le_abs ZQ.re).trans (Complex.abs_re_le_norm ZQ)
  have hzhi := (le_abs_self ZQ.re).trans (Complex.abs_re_le_norm ZQ)
  change |S + x^lam * Lre - lam*x/(lam-1)| ≤ lam * Real.sqrt x / 20 + 3
  apply abs_le.mpr
  exact ⟨by linarith only [hre,hZsmall,hzhi,hT0,log_two_pi_le_two],
         by linarith only [hre,hZsmall,hzlo,hT,log_two_pi_nonneg]⟩

end MertensSmoothedMid

end

section

open scoped BigOperators
open ArithmeticFunction MeasureTheory

namespace MertensSmoothedMid

noncomputable def psiPrefix (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n

noncomputable def smoothedPrimitive (x m : ℝ) : ℝ :=
  ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n : ℝ) * (1-((n : ℝ)/x)^(-m))) +
    x^m * (LSeries (fun n => ((Λ n : ℝ) : ℂ)) (m : ℂ)).re - m*x/(m-1)) /
    (m * x^m)

private theorem psiPrefix_zero_start (x : ℝ) :
    (∑ n ∈ Finset.Icc 0 ⌊x⌋₊, Λ n) = psiPrefix x := by
  symm
  apply Finset.sum_subset (fun n hn => Finset.mem_Icc.mpr
    ⟨Nat.zero_le n, (Finset.mem_Icc.mp hn).2⟩)
  intro n hn hnot
  have hnzero : n = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro hp
    exact hnot (Finset.mem_Icc.mpr ⟨hp, (Finset.mem_Icc.mp hn).2⟩)
  rw [hnzero, vonMangoldt.map_zero]

private theorem primitive_expand {x m : ℝ} (hx : 0 < x) (hm : 1 < m) :
    smoothedPrimitive x m =
      (x^(-m) * psiPrefix x - (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℝ)^(-m) * Λ n) +
        (LSeries (fun n => ((Λ n : ℝ) : ℂ)) (m : ℂ)).re) / m -
      x^(1-m)/(m-1) := by
  have hsum :
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n : ℝ) * (1-((n : ℝ)/x)^(-m))) =
        psiPrefix x - x^m * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℝ)^(-m) * Λ n := by
    unfold psiPrefix
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    rw [Real.div_rpow (Nat.cast_nonneg n) hx.le, Real.rpow_neg hx.le, div_inv_eq_mul]
    ring
  have hpow : x^m * x^(1-m) = x := by
    rw [← Real.rpow_add hx, show m + (1-m) = 1 by ring, Real.rpow_one]
  have hm0 : m ≠ 0 := (zero_lt_one.trans hm).ne'
  have hm1 : m - 1 ≠ 0 := (sub_pos.mpr hm).ne'
  have hxpow : x^m ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have hpole : (m*x/(m-1))/(m*x^m) = x^(1-m)/(m-1) := by
    calc
      _ = (m*(x^m * x^(1-m))/(m-1))/(m*x^m) :=
        congrArg (fun y : ℝ => (m*y/(m-1))/(m*x^m)) hpow.symm
      _ = _ := by field_simp
  unfold smoothedPrimitive
  rw [hsum, sub_div, hpole, Real.rpow_neg hx.le]
  congr 1
  field_simp

private theorem sum_weight_between {a b m : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (n : ℝ)^(-m) * Λ n) =
      (∑ n ∈ Finset.Icc 1 ⌊b⌋₊, (n : ℝ)^(-m) * Λ n) -
      ∑ n ∈ Finset.Icc 1 ⌊a⌋₊, (n : ℝ)^(-m) * Λ n := by
  have ha' : (1 : ℕ) ≤ ⌊a⌋₊ := Nat.le_floor (by exact_mod_cast ((by norm_num : (1 : ℝ) ≤ 2).trans ha))
  have hmono := Nat.floor_mono hab
  have hsplit : Finset.Icc 1 ⌊a⌋₊ ∪ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ = Finset.Icc 1 ⌊b⌋₊ := by
    ext n
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hd : Disjoint (Finset.Icc 1 ⌊a⌋₊) (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊) := by
    apply Finset.disjoint_left.mpr
    intro n h₁ h₂
    exact ((Finset.mem_Ioc.mp h₂).1.not_ge (Finset.mem_Icc.mp h₁).2).elim
  rw [← hsplit, Finset.sum_union hd, add_sub_cancel_left]

theorem smoothedPrimitive_interval {a b m : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) (hm : 1 < m) :
    (∫ t in a..b, (psiPrefix t - t) * t^(-m-1)) =
      smoothedPrimitive a m - smoothedPrimitive b m := by
  have ha0 : 0 < a := (by norm_num : (0 : ℝ) < 2).trans_le ha
  have hb0 : 0 < b := ha0.trans_le hab
  have ht0 {t : ℝ} (ht : t ∈ Set.Icc a b) : 0 < t := ha0.trans_le ht.1
  have hD (r : ℝ) {t : ℝ} (ht : t ∈ Set.Icc a b) :
      HasDerivAt (fun x : ℝ => x^r) (r * t^(r-1)) t := by
    simpa only [id_eq, one_mul] using
      (hasDerivAt_id t).rpow_const (p := r) (Or.inl (ht0 ht).ne')
  have hC (r : ℝ) : ContinuousOn (fun t : ℝ => t^r) (Set.Icc a b) :=
    fun _ ht => (hD r ht).continuousAt.continuousWithinAt
  have hD' (t : ℝ) (ht : t ∈ Set.Icc a b) :
      deriv (fun x : ℝ => x^(-m)) t = -m * t^(-m-1) := (hD (-m) ht).deriv
  have hId : IntegrableOn (deriv (fun x : ℝ => x^(-m))) (Set.Icc a b) :=
    ((hC (-m-1)).const_mul (-m)).integrableOn_Icc.congr_fun
      (fun t ht => (hD' t ht).symm) measurableSet_Icc
  have hPsiInt : IntervalIntegrable (fun t => psiPrefix t * t^(-m-1)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    simpa only [psiPrefix, mul_comm] using
      integrableOn_mul_sum_Icc (m := 1) (fun n => Λ n) ha0.le
        (hC (-m-1)).integrableOn_Icc
  have hPowInt : IntervalIntegrable (fun t : ℝ => t^(-m)) volume a b := by
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (hC (-m)).integrableOn_Icc
  have hAbel := sum_mul_eq_sub_sub_integral_mul (fun n => Λ n)
    (f := fun t : ℝ => t^(-m)) ha0.le hab
    (fun t ht => (hD (-m) ht).differentiableAt) hId
  have hInt :
      (∫ t in Set.Ioc a b,
        deriv (fun x : ℝ => x^(-m)) t * ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, Λ n) =
        -m * ∫ t in a..b, psiPrefix t * t^(-m-1) := by
    calc
      _ = ∫ t in Set.Ioc a b, -m * (psiPrefix t * t^(-m-1)) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro t ht
        dsimp only
        rw [hD' t ⟨ht.1.le, ht.2⟩, psiPrefix_zero_start]
        ring
      _ = _ := by rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const_mul]
  rw [psiPrefix_zero_start, psiPrefix_zero_start, hInt, sum_weight_between ha hab] at hAbel
  have hPowerEq : (∫ t in a..b, t^(-m)) = (b^(1-m) - a^(1-m))/(1-m) := by
    have hn : (0 : ℝ) ∉ Set.uIcc a b := by
      rw [Set.uIcc_of_le hab]
      exact fun h => ha0.not_ge h.1
    rw [integral_rpow (Or.inr ⟨by linarith only [hm], hn⟩),
      show -m + 1 = 1-m by ring]
  have hsplit : (∫ t in a..b, (psiPrefix t - t) * t^(-m-1)) =
      (∫ t in a..b, psiPrefix t * t^(-m-1)) - ∫ t in a..b, t^(-m) := by
    calc
      _ = ∫ t in a..b, psiPrefix t * t^(-m-1) - t^(-m) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hab] at ht
        have he : t * t^(-m-1) = t^(-m) := by
          calc
            _ = t^(1 : ℝ) * t^(-m-1) := by rw [Real.rpow_one]
            _ = _ := by rw [← Real.rpow_add (ht0 ht), show 1 + (-m - 1) = -m by ring]
        dsimp only
        rw [sub_mul, he]
      _ = _ := intervalIntegral.integral_sub hPsiInt hPowInt
  rw [hsplit, hPowerEq, primitive_expand ha0 hm, primitive_expand hb0 hm]
  have hm0 : m ≠ 0 := (zero_lt_one.trans hm).ne'
  have hm1 : m - 1 ≠ 0 := (sub_pos.mpr hm).ne'
  have h1m : 1 - m ≠ 0 := (sub_neg.mpr hm).ne
  field_simp
  linear_combination (m - 1) ^ 2 * hAbel

theorem smoothedPrimitive_abs_le (hRH : RiemannHypothesis) {x m : ℝ}
    (hx : 2 ≤ x) (hm : 1 < m) :
    |smoothedPrimitive x m| ≤ (m * Real.sqrt x / 20 + 3) / (m * x^m) := by
  have hx0 : 0 < x := (by norm_num : (0 : ℝ) < 2).trans_le hx
  have hm0 : 0 < m := zero_lt_one.trans hm
  have hd : 0 < m * x^m := mul_pos hm0 (Real.rpow_pos_of_pos hx0 _)
  unfold smoothedPrimitive
  rw [abs_div, abs_of_pos hd]
  exact div_le_div_of_nonneg_right (smoothed_pole_error hRH x hx m hm) hd.le

end MertensSmoothedMid

end

section

open scoped BigOperators Topology
open ArithmeticFunction Filter MeasureTheory Set

namespace MertensSmoothedMid

private noncomputable def smoothingOrder : ℝ := 17/16

private noncomputable def logFactor (t : ℝ) : ℝ :=
  (Real.log t)⁻¹ + ((Real.log t)⁻¹)^2

private noncomputable def logWeight (t : ℝ) : ℝ := t^((1:ℝ)/16) * logFactor t

private noncomputable def logWeightDeriv (t : ℝ) : ℝ :=
  t^((-15:ℝ)/16) * ((1:ℝ)/16 * logFactor t -
    (((Real.log t)⁻¹)^2 + 2*((Real.log t)⁻¹)^3))

private noncomputable def smoothedErr (t : ℝ) : ℝ :=
  (psiPrefix t - t) * t^(-smoothingOrder-1)

private theorem log_ge_twenty {x : ℝ} (hx : (10:ℝ)^9 ≤ x) : 20 ≤ Real.log x := by
  have hle : Real.log ((2:ℝ)^29) ≤ Real.log x :=
    Real.log_le_log (by positivity) ((by norm_num : (2:ℝ)^29 ≤ (10:ℝ)^9).trans hx)
  rw [Real.log_pow] at hle
  norm_num only [Nat.cast_ofNat] at hle
  linarith only [hle, Real.log_two_gt_d9]

private theorem hasDerivAt_logWeight {x : ℝ} (hx : 1 < x) :
    HasDerivAt logWeight (logWeightDeriv x) x := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hL : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  have hD : HasDerivAt (fun y : ℝ => (Real.log y)⁻¹)
      (-(x⁻¹) / (Real.log x)^2) x := (Real.hasDerivAt_log hx0.ne').inv hL
  have hU := hD.add (hD.pow 2)
  have hR : HasDerivAt (fun t : ℝ => t^((1:ℝ)/16))
      ((1:ℝ)/16 * x^((-15:ℝ)/16)) x := by
    simpa only [id_eq, one_mul, show (1:ℝ)/16 - 1 = -15/16 by norm_num] using
      (hasDerivAt_id x).rpow_const (p := (1:ℝ)/16) (Or.inl hx0.ne')
  have he : x^((1:ℝ)/16) * x⁻¹ = x^((-15:ℝ)/16) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hx0, show (1:ℝ)/16 + -1 = -15/16 by norm_num]
  convert hR.mul hU using 1
  · rfl
  unfold logWeightDeriv logFactor
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  rw [show (-(15/16):ℝ) = -15/16 by ring, ← he]
  simp only [Pi.add_apply, Pi.pow_apply]
  field_simp
  ring

private theorem smoothedErr_integrable {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable smoothedErr volume a b := by
  have ha0 : 0 < a := (by norm_num : (0:ℝ) < 2).trans_le ha
  have hD (t : ℝ) (ht : t ∈ Icc a b) : 0 < t := ha0.trans_le ht.1
  have hp : ContinuousOn (fun t : ℝ => t^(-smoothingOrder-1)) (Icc a b) := by
    intro t ht
    exact ((hasDerivAt_id t).rpow_const (Or.inl (hD t ht).ne')).continuousAt.continuousWithinAt
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  have hpInt : IntegrableOn (fun t => psiPrefix t * t^(-smoothingOrder-1)) (Icc a b) := by
    simpa only [psiPrefix, mul_comm] using integrableOn_mul_sum_Icc (m := 1)
      (fun n => Λ n) ha0.le hp.integrableOn_Icc
  have hProd := (continuous_id.continuousOn.mul hp).integrableOn_Icc (μ := volume)
  convert hpInt.sub hProd using 1
  ext t
  exact sub_mul _ _ _

private theorem smoothedErr_right_continuous (t : ℝ) (ht : 0 < t) :
    ContinuousWithinAt smoothedErr (Ici t) t := by
  have hfloor : (fun x : ℝ => ⌊x⌋₊) =ᶠ[𝓝[≥] t] fun _ => ⌊t⌋₊ := by
    have hlo : ∀ᶠ x in 𝓝[≥] t, t ≤ x := self_mem_nhdsWithin
    have hhi : ∀ᶠ x in 𝓝[≥] t, x < (⌊t⌋₊ : ℝ)+1 :=
      (eventually_lt_nhds (Nat.lt_floor_add_one t)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hlo, hhi] with x htx hxf
    apply le_antisymm _ (Nat.floor_mono htx)
    exact Nat.le_of_lt_succ ((Nat.floor_lt (ht.le.trans htx)).2 (by exact_mod_cast hxf))
  have hpsi : ContinuousWithinAt psiPrefix (Ici t) t := by
    apply continuousWithinAt_const.congr_of_eventuallyEq
    · exact (hfloor.fun_comp (fun k : ℕ => ∑ n ∈ Finset.Icc 1 k, (Λ n : ℝ)))
    · rfl
  exact (hpsi.sub continuousWithinAt_id).mul
    ((hasDerivAt_id t).rpow_const (p := -smoothingOrder-1) (Or.inl ht.ne')).continuousAt.continuousWithinAt

private theorem smoothedErr_measurable : Measurable smoothedErr := by
  have hpsi : Measurable psiPrefix :=
    (measurable_of_countable (fun k : ℕ => ∑ n ∈ Finset.Icc 1 k, (Λ n : ℝ))).comp Nat.measurable_floor
  let r := -smoothingOrder-1
  let f : ℝ → ℝ := fun x => Real.exp (Real.log x * r)
  have hf : Measurable f := (Real.measurable_log.mul_const _).exp
  have hform : (fun x : ℝ => x^r) =
      (Ioi 0).piecewise f ((Iio 0).piecewise (fun x => f x * Real.cos (r * Real.pi))
        (fun _ => (0:ℝ)^r)) := by
    ext x
    rcases lt_trichotomy x 0 with h | rfl | h
    · simp only [Set.piecewise, ite_eq_right (show x ∉ Ioi (0:ℝ) from not_lt_of_ge h.le),
        ite_eq_left (show x ∈ Iio (0:ℝ) from h), Real.rpow_def_of_neg h, f]
    · simp only [Set.piecewise, mem_Ioi, mem_Iio, lt_self_iff_false, ite_false]
    · simp only [Set.piecewise, ite_eq_left (show x ∈ Ioi (0:ℝ) from h), Real.rpow_def_of_pos h, f]
  have hr : Measurable (fun x : ℝ => x^r) := hform ▸
    (hf.piecewise measurableSet_Ioi ((hf.mul_const _).piecewise measurableSet_Iio measurable_const))
  exact (hpsi.sub measurable_id).mul hr

private theorem primitive_continuous {a b : ℝ} (ha2 : 2 ≤ a) (hab : a ≤ b) :
    ContinuousOn (fun t => smoothedPrimitive t smoothingOrder) (uIcc a b) := by
  have hI := smoothedErr_integrable ha2 hab
  have hm : 1 < smoothingOrder := by norm_num [smoothingOrder]
  let F := fun t => smoothedPrimitive t smoothingOrder
  have hF (t : ℝ) (ht : a ≤ t) : F t = F a - ∫ s in a..t, smoothedErr s := by
    have he := smoothedPrimitive_interval ha2 ht hm
    change (∫ s in a..t, smoothedErr s) = F a - F t at he
    linarith only [he]
  have hi : IntegrableOn smoothedErr (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hI
  have hc := (continuousOn_const (c := F a)).sub
    (intervalIntegral.continuousOn_primitive_interval hi)
  apply hc.congr
  intro t ht
  rw [uIcc_of_le hab] at ht
  exact hF t ht.1

private theorem logWeightDeriv_continuous {a b : ℝ} (ha2 : 2 ≤ a) (hab : a ≤ b) :
    ContinuousOn logWeightDeriv (uIcc a b) := by
  have h1 {t : ℝ} (ht : t ∈ Icc a b) : 1 < t :=
    ((by norm_num : (1:ℝ) < 2).trans_le ha2).trans_le ht.1
  rw [uIcc_of_le hab]
  have hl : ContinuousOn Real.log (Icc a b) := fun t ht =>
    (Real.continuousAt_log (zero_lt_one.trans (h1 ht)).ne').continuousWithinAt
  have hinv := hl.inv₀ (fun t ht => (Real.log_pos (h1 ht)).ne')
  have hr : ContinuousOn (fun t : ℝ => t^((-15:ℝ)/16)) (Icc a b) := fun t ht =>
    ((hasDerivAt_id t).rpow_const
      (Or.inl (zero_lt_one.trans (h1 ht)).ne')).continuousAt.continuousWithinAt
  exact hr.mul (((hinv.add (hinv.pow 2)).const_mul _).sub
    ((hinv.pow 2).add ((hinv.pow 3).const_mul 2)))

private theorem weighted_primitive_formula {a b : ℝ} (ha : (10:ℝ)^9 ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, logWeight t * smoothedErr t) =
      logWeight a * smoothedPrimitive a smoothingOrder -
      logWeight b * smoothedPrimitive b smoothingOrder +
        ∫ t in a..b, logWeightDeriv t * smoothedPrimitive t smoothingOrder := by
  have ha2 : 2 ≤ a := (by norm_num : (2:ℝ) ≤ (10:ℝ)^9).trans ha
  have hm : 1 < smoothingOrder := by norm_num [smoothingOrder]
  have h1 {t : ℝ} (ht : t ∈ Icc a b) : 1 < t :=
    ((by norm_num : (1:ℝ) < 2).trans_le ha2).trans_le ht.1
  have hI : IntervalIntegrable smoothedErr volume a b := smoothedErr_integrable ha2 hab
  let F := fun t => smoothedPrimitive t smoothingOrder
  have hF (t : ℝ) (ht : a ≤ t) : F t = F a - ∫ s in a..t, smoothedErr s := by
    have he := smoothedPrimitive_interval ha2 ht hm
    change (∫ s in a..t, smoothedErr s) = F a - F t at he
    linarith only [he]
  have hFC := primitive_continuous ha2 hab
  have hWC : ContinuousOn logWeight (uIcc a b) := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact (hasDerivAt_logWeight (h1 ht)).continuousAt.continuousWithinAt
  have hWD := logWeightDeriv_continuous ha2 hab
  have hFD (t : ℝ) (ht : t ∈ Ioo (min a b) (max a b)) :
      HasDerivWithinAt F (-smoothedErr t) (Ioi t) t := by
    rw [min_eq_left hab, max_eq_right hab] at ht
    have ht2 := ha2.trans ht.1.le
    have htpos := (by norm_num : (0:ℝ) < 2).trans_le ht2
    have hder := intervalIntegral.integral_hasDerivWithinAt_right
      (s := Ici t) (t := Ioi t) (smoothedErr_integrable ha2 ht.1.le)
      (smoothedErr_measurable.aestronglyMeasurable.stronglyMeasurableAtFilter)
      ((smoothedErr_right_continuous t htpos).mono Ioi_subset_Ici_self)
    apply ((hder.const_sub (F a)).mono Ioi_subset_Ici_self).congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin (s := Ioi t)] with y hy
      exact hF y (ht.1.le.trans hy.le)
    · exact hF t ht.1.le
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
    (u := logWeight) (v := F) hWC hFC
    (fun t ht => by
      rw [min_eq_left hab, max_eq_right hab] at ht
      exact (hasDerivAt_logWeight (h1 ⟨ht.1.le, ht.2.le⟩)).hasDerivWithinAt)
    hFD hWD.intervalIntegrable hI.neg
  simp only [mul_neg, intervalIntegral.integral_neg] at hparts
  change _ = logWeight a * F a - logWeight b * F b + _
  linarith only [hparts]

private noncomputable def errCoeff : ℝ := 501/10000

private theorem log_inv_bounds {t : ℝ} (ht : (10:ℝ)^9 ≤ t) :
    0 ≤ (Real.log t)⁻¹ ∧ (Real.log t)⁻¹ ≤ 1/20 := by
  have hl := log_ge_twenty ht
  have hl' : 0 < Real.log t := (by norm_num : (0:ℝ) < 20).trans_le hl
  exact ⟨(inv_pos.mpr hl').le, by simpa only [one_div] using
    (inv_le_inv₀ hl' (by norm_num : (0:ℝ) < 20)).mpr hl⟩

private theorem logFactor_bounds {t : ℝ} (ht : (10:ℝ)^9 ≤ t) :
    0 ≤ logFactor t ∧ logFactor t ≤ (21:ℝ)/20 / Real.log t := by
  obtain ⟨h0, h1⟩ := log_inv_bounds ht
  have h2 : ((Real.log t)⁻¹)^2 ≤ (1/20 : ℝ) * (Real.log t)⁻¹ := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right h1 h0
  unfold logFactor
  refine ⟨add_nonneg h0 (sq_nonneg _), ?_⟩
  rw [div_eq_mul_inv]
  linarith only [h2]

private theorem logFactor_antitone {a t : ℝ} (ha : (10:ℝ)^9 ≤ a) (ht : a ≤ t) :
    logFactor t ≤ logFactor a := by
  have ha0 : 0 < a := (by norm_num : (0:ℝ) < (10:ℝ)^9).trans_le ha
  have hLa : 0 < Real.log a := (by norm_num : (0:ℝ) < 20).trans_le (log_ge_twenty ha)
  have hL := Real.log_le_log ha0 ht
  have hi := (inv_le_inv₀ (hLa.trans_le hL) hLa).mpr hL
  exact add_le_add hi (pow_le_pow_left₀ (inv_pos.mpr (hLa.trans_le hL)).le hi 2)

private theorem logWeightDeriv_bounds {t : ℝ} (ht : (10:ℝ)^9 ≤ t) :
    0 ≤ logWeightDeriv t ∧ logWeightDeriv t ≤ (1:ℝ)/16 * logFactor t * t^((-15:ℝ)/16) := by
  let u := (Real.log t)⁻¹
  obtain ⟨h0, h1⟩ := log_inv_bounds ht
  change 0 ≤ u at h0
  change u ≤ 1/20 at h1
  have h2 : u^2 ≤ (1/20 : ℝ)*u := by rw [pow_two]; exact mul_le_mul_of_nonneg_right h1 h0
  have h3 : u+2*u^2 ≤ 1/16 := by linarith only [h1, h2]
  have h4 : u^2+2*u^3 ≤ (1:ℝ)/16 * (u+u^2) := by
    calc
      _ = u*(u+2*u^2) := by ring
      _ ≤ u*(1/16) := mul_le_mul_of_nonneg_left h3 h0
      _ ≤ _ := by linarith only [sq_nonneg u]
  have hp : 0 ≤ t^((-15:ℝ)/16) := Real.rpow_nonneg
    ((by norm_num : (0:ℝ) ≤ (10:ℝ)^9).trans ht) _
  refine ⟨mul_nonneg hp (sub_nonneg.mpr h4), ?_⟩
  unfold logWeightDeriv
  rw [mul_comm ((1:ℝ)/16 * logFactor t)]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hp

private theorem smoothedPrimitive_decay (hRH : RiemannHypothesis) {t : ℝ} (ht : (10:ℝ)^9 ≤ t) :
    |smoothedPrimitive t smoothingOrder| ≤ errCoeff * t^((1:ℝ)/2-smoothingOrder) := by
  have ht2 : 2 ≤ t := (by norm_num : (2:ℝ) ≤ (10:ℝ)^9).trans ht
  have ht0 : 0 < t := (by norm_num : (0:ℝ) < 2).trans_le ht2
  have hm : 1 < smoothingOrder := by norm_num [smoothingOrder]
  have hroot : (30000:ℝ) ≤ Real.sqrt t := by
    calc
      _ = Real.sqrt (30000^2) := by rw [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 30000)]
      _ ≤ _ := Real.sqrt_le_sqrt ((by norm_num : (30000:ℝ)^2 ≤ (10:ℝ)^9).trans ht)
  have hmul : (30000:ℝ) ≤ smoothingOrder * Real.sqrt t := by
    have hh := mul_le_mul_of_nonneg_right hm.le (Real.sqrt_nonneg t)
    rw [one_mul] at hh
    exact hroot.trans hh
  have hc : smoothingOrder * Real.sqrt t / 20 + 3 ≤ errCoeff * (smoothingOrder * Real.sqrt t) := by
    unfold errCoeff
    linarith only [hmul]
  have hp : 0 < t^smoothingOrder := Real.rpow_pos_of_pos ht0 _
  have hm0 : 0 < smoothingOrder := zero_lt_one.trans hm
  refine (smoothedPrimitive_abs_le hRH ht2 hm).trans
    ((div_le_div_of_nonneg_right hc (mul_nonneg hm0.le hp.le)).trans ?_)
  rw [Real.rpow_sub ht0, ← Real.sqrt_eq_rpow]
  field_simp
  exact le_rfl

private theorem err_weight_eq {t : ℝ} (ht : (10:ℝ)^9 ≤ t) :
    logWeight t * smoothedErr t =
      (Chebyshev.psi t - t) * ((Real.log t+1)/(t^2*Real.log t^2)) := by
  have ht0 : 0 < t := (by norm_num : (0:ℝ) < (10:ℝ)^9).trans_le ht
  have hlog0 : 0 < Real.log t := (by norm_num : (0:ℝ) < 20).trans_le (log_ge_twenty ht)
  have hpsi : psiPrefix t = Chebyshev.psi t := by
    rfl
  have hpow : t^((1:ℝ)/16)*t^(-smoothingOrder-1) = (t^2)⁻¹ := by
    rw [← Real.rpow_add ht0, show (1:ℝ)/16+(-smoothingOrder-1) = -(2:ℝ) by norm_num [smoothingOrder],
      Real.rpow_neg ht0.le, show (2:ℝ) = (2:ℕ) by norm_num, Real.rpow_natCast]
  have hlog : logFactor t = (Real.log t+1)/Real.log t^2 := by
    unfold logFactor
    field_simp
  unfold logWeight smoothedErr
  rw [hpsi, hlog]
  calc
    _ = (Chebyshev.psi t-t)*((t^((1:ℝ)/16)*t^(-smoothingOrder-1))*((Real.log t+1)/Real.log t^2)) := by
      ring
    _ = _ := by
      rw [hpow]
      field_simp

private theorem endpoint_bound (hRH : RiemannHypothesis) {t : ℝ} (ht : (10:ℝ)^9 ≤ t) :
    |logWeight t * smoothedPrimitive t smoothingOrder| ≤
      errCoeff * logFactor t * t^(-(1:ℝ)/2) := by
  have ht0 : 0 < t := (by norm_num : (0:ℝ) < (10:ℝ)^9).trans_le ht
  have hW : 0 ≤ logWeight t :=
    mul_nonneg (Real.rpow_nonneg ht0.le _) (logFactor_bounds ht).1
  rw [abs_mul, abs_of_nonneg hW]
  refine (mul_le_mul_of_nonneg_left (smoothedPrimitive_decay hRH ht) hW).trans ?_
  unfold logWeight
  calc
    _ = errCoeff * logFactor t * (t^((1:ℝ)/16) * t^((1:ℝ)/2-smoothingOrder)) := by ring
    _ ≤ _ := by rw [← Real.rpow_add ht0, show (1:ℝ)/16+(1/2-smoothingOrder) = -1/2 by norm_num [smoothingOrder]]

private theorem weighted_deriv_bound (hRH : RiemannHypothesis) {a t : ℝ}
    (ha : (10:ℝ)^9 ≤ a) (hat : a ≤ t) :
    logWeightDeriv t * smoothedPrimitive t smoothingOrder ≤
      errCoeff * (1/16) * logFactor a * t^(-(3:ℝ)/2) := by
  have ht := ha.trans hat
  have ht0 : 0 < t := (by norm_num : (0:ℝ) < (10:ℝ)^9).trans_le ht
  have hE : 0 ≤ errCoeff := by norm_num [errCoeff]
  have hwd := logWeightDeriv_bounds ht
  refine (mul_le_mul_of_nonneg_left (le_abs_self _) hwd.1).trans ?_
  refine (mul_le_mul hwd.2 (smoothedPrimitive_decay hRH ht) (abs_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (logFactor_bounds ht).1) (Real.rpow_nonneg ht0.le _))).trans ?_
  calc
    _ = errCoeff * (1/16) * logFactor t * (t^((-15:ℝ)/16) * t^((1:ℝ)/2-smoothingOrder)) := by ring
    _ = errCoeff * (1/16) * logFactor t * t^(-(3:ℝ)/2) := by
      rw [← Real.rpow_add ht0,
        show (-15:ℝ)/16+(1/2-smoothingOrder) = -3/2 by norm_num [smoothingOrder]]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (logFactor_antitone ha hat) (by positivity)) (Real.rpow_nonneg ht0.le _)

private theorem inverseHalf_eq (t : ℝ) (ht : 0 ≤ t) :
    t^(-(1:ℝ)/2) = (Real.sqrt t)⁻¹ := by
  rw [neg_div, Real.rpow_neg ht, ← Real.sqrt_eq_rpow]


theorem smoothedWeightedTail_finite (hRH : RiemannHypothesis) {a b : ℝ}
    (ha : (10:ℝ)^9 ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, (Chebyshev.psi t-t) * ((Real.log t+1)/(t^2*Real.log t^2))) ≤
      0.06 / (Real.sqrt a * Real.log a) + b^(-(1:ℝ)/2) := by
  have ha2 : 2 ≤ a := (by norm_num : (2:ℝ) ≤ (10:ℝ)^9).trans ha
  have hb := ha.trans hab
  have ha0 : 0 < a := (by norm_num : (0:ℝ) < 2).trans_le ha2
  have hl0 : 0 < Real.log a := (by norm_num : (0:ℝ) < 20).trans_le (log_ge_twenty ha)
  have hroot0 : 0 < Real.sqrt a := Real.sqrt_pos_of_pos ha0
  have hE : 0 ≤ errCoeff := by norm_num [errCoeff]
  have hE' : errCoeff ≤ 1 := by norm_num [errCoeff]
  have hB : 0 ≤ b^(-(1:ℝ)/2) := Real.rpow_nonneg (ha0.le.trans hab) _
  have hterm (t : ℝ) (ht : (10:ℝ)^9 ≤ t) : errCoeff * logFactor t ≤ 1 := by
    have hU := (logFactor_bounds ht).2
    rw [div_eq_mul_inv] at hU
    have hi := (log_inv_bounds ht).2
    have hu1 : logFactor t ≤ 1 := by linarith only [hU, hi]
    exact (mul_le_mul hE' hu1 (logFactor_bounds ht).1 zero_le_one).trans (by rw [one_mul])
  have hbEnd : -(logWeight b * smoothedPrimitive b smoothingOrder) ≤ b^(-(1:ℝ)/2) :=
    (neg_le_abs _).trans ((endpoint_bound hRH hb).trans
      ((mul_le_mul_of_nonneg_right (hterm b hb) hB).trans (by rw [one_mul])))
  have hleftEnd : logWeight a * smoothedPrimitive a smoothingOrder ≤
      errCoeff * logFactor a * a^(-(1:ℝ)/2) :=
    (le_abs_self _).trans (endpoint_bound hRH ha)
  have hintegrableLower :
      IntervalIntegrable (fun t => logWeightDeriv t * smoothedPrimitive t smoothingOrder) volume a b :=
    ((logWeightDeriv_continuous ha2 hab).mul (primitive_continuous ha2 hab)).intervalIntegrable
  have hV : ContinuousOn (fun t : ℝ => t^(-(3:ℝ)/2)) (uIcc a b) := by
    rw [uIcc_of_le hab]
    intro t ht
    exact ((hasDerivAt_id t).rpow_const (Or.inl (ha0.trans_le ht.1).ne')).continuousAt.continuousWithinAt
  have hK : 0 ≤ errCoeff * (1/16) * logFactor a :=
    mul_nonneg (mul_nonneg hE (by norm_num)) (logFactor_bounds ha).1
  have hi :
      (∫ t in a..b, logWeightDeriv t * smoothedPrimitive t smoothingOrder) ≤
        errCoeff * (1/16) * logFactor a * (2*a^(-(1:ℝ)/2)) := by
    refine (intervalIntegral.integral_mono_on hab hintegrableLower (hV.const_mul _).intervalIntegrable
      (fun t ht => weighted_deriv_bound hRH ha ht.1)).trans ?_
    rw [intervalIntegral.integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ hK
    have hn : (0:ℝ) ∉ uIcc a b := by
      rw [uIcc_of_le hab]
      exact fun ht => ha0.not_ge ht.1
    rw [integral_rpow (Or.inr ⟨by norm_num, hn⟩),
      show -(3:ℝ)/2+1 = -(1:ℝ)/2 by norm_num]
    linarith only [hB]
  have hmain :
      errCoeff * logFactor a * a^(-(1:ℝ)/2) +
        errCoeff * (1/16) * logFactor a * (2*a^(-(1:ℝ)/2)) ≤
        0.06 / (Real.sqrt a * Real.log a) := by
    calc
      _ = (errCoeff*(9/8))*logFactor a*a^(-(1:ℝ)/2) := by ring
      _ ≤ (errCoeff*(9/8))*((21:ℝ)/20/Real.log a)*a^(-(1:ℝ)/2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (logFactor_bounds ha).2 (by positivity))
          (Real.rpow_nonneg ha0.le _)
      _ = (errCoeff*(9/8)*(21/20))/(Real.sqrt a*Real.log a) := by
        rw [inverseHalf_eq a ha0.le]
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (by norm_num [errCoeff]) (mul_nonneg hroot0.le hl0.le)
  calc
    _ = ∫ t in a..b, logWeight t * smoothedErr t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hab] at ht
      exact (err_weight_eq (ha.trans ht.1)).symm
    _ ≤ _ := by
      rw [weighted_primitive_formula ha hab]
      linarith only [hleftEnd, hbEnd, hi, hmain]

theorem smoothedWeightedTail (hRH : RiemannHypothesis) {a : ℝ} (ha : (10:ℝ)^9 ≤ a) :
    ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ b ≥ a,
      (∫ t in a..b, (Chebyshev.psi t-t) * ((Real.log t+1)/(t^2*Real.log t^2))) ≤
        0.06 / (Real.sqrt a * Real.log a) + e b :=
  ⟨fun b => b^(-(1:ℝ)/2), by
      simpa only [neg_div] using tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2),
    fun _ hb => smoothedWeightedTail_finite hRH ha hb⟩

end MertensSmoothedMid

end

section

open Finset Real ArithmeticFunction

namespace MertensSmoothedMid

noncomputable def mangoldtHarmonic (n : ℕ) : ℝ := vonMangoldt n / ((n : ℝ) * Real.log n)

private theorem prime_weight {p : ℕ} (hp : p.Prime) : mangoldtHarmonic p = 1 / (p : ℝ) := by
  have ht : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  rw [mangoldtHarmonic, vonMangoldt_apply_prime hp]
  field_simp [(log_pos ht).ne', (zero_lt_one.trans ht).ne']

private theorem square_weight {p : ℕ} (hp : p.Prime) :
    mangoldtHarmonic (p^2) = (1/2 : ℝ) * (1/(p : ℝ)^2) := by
  have ht : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  rw [mangoldtHarmonic, vonMangoldt_apply_pow (by decide : 2 ≠ 0), vonMangoldt_apply_prime hp,
    Nat.cast_pow, log_pow]
  field_simp [(log_pos ht).ne', (zero_lt_one.trans ht).ne']
  ring


theorem prime_square_correction (X Y H : ℕ) (hX : 1 ≤ X) (hH : H^2 ≤ Y) :
    (∑ p ∈ (Ioc X Y).filter Nat.Prime, 1/(p : ℝ)) +
      (1/2 : ℝ) * (∑ p ∈ (Ioc X.sqrt H).filter Nat.Prime, 1/(p : ℝ)^2) ≤
      ∑ n ∈ Ioc X Y, mangoldtHarmonic n := by
  classical
  let primes := (Ioc X Y).filter Nat.Prime
  let roots := (Ioc X.sqrt H).filter Nat.Prime
  let squares := roots.image (fun p => p^2)
  have disjoint_sets : Disjoint primes squares := by
    apply Finset.disjoint_left.mpr
    intro n hn hs
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hs
    exact (Nat.Prime.not_prime_pow (by decide : 2 ≤ 2)) (Finset.mem_filter.mp hn).2
  have inside : primes ∪ squares ⊆ Ioc X Y := by
    intro n hn
    rcases Finset.mem_union.mp hn with hp | hs
    · exact (Finset.mem_filter.mp hp).1
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
      have hr := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_Ioc.mpr ⟨Nat.sqrt_lt'.mp hr.1, (Nat.pow_le_pow_left hr.2 2).trans hH⟩
  have hpr : (∑ p ∈ primes, 1/(p : ℝ)) = ∑ p ∈ primes, mangoldtHarmonic p :=
    Finset.sum_congr rfl (fun p hp => (prime_weight (Finset.mem_filter.mp hp).2).symm)
  have hsq : (1/2 : ℝ) * (∑ p ∈ roots, 1/(p : ℝ)^2) = ∑ n ∈ squares, mangoldtHarmonic n := by
    rw [Finset.mul_sum]
    change _ = ∑ n ∈ roots.image (fun p => p^2), mangoldtHarmonic n
    rw [Finset.sum_image (fun p _ q _ he => by nlinarith only [he, Nat.zero_le p, Nat.zero_le q])]
    exact Finset.sum_congr rfl (fun p hp => (square_weight (Finset.mem_filter.mp hp).2).symm)
  change (∑ p ∈ primes, _) + (1/2 : ℝ) * (∑ p ∈ roots, _) ≤ _
  rw [hpr, hsq, ← Finset.sum_union disjoint_sets]
  apply Finset.sum_le_sum_of_subset_of_nonneg inside
  intro n hn _
  have h1 : 1 < (n : ℝ) := by exact_mod_cast hX.trans_lt (Finset.mem_Ioc.mp hn).1
  exact div_nonneg vonMangoldt_nonneg (mul_nonneg (Nat.cast_nonneg n) (log_nonneg h1.le))

end MertensSmoothedMid

end

section

open Finset Real MeasureTheory MertensMidUpper.GoldbachMertensSum
open scoped Interval

namespace MertensSmoothedMid

private theorem psi_prefix (t : ℝ) :
    Chebyshev.psi t = ∑ n ∈ Icc 0 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n := by
  have hi : Icc 0 ⌊t⌋₊ = insert 0 (Ioc 0 ⌊t⌋₊) := by
    ext n
    simp only [mem_Icc, mem_insert, mem_Ioc]
    omega
  rw [Chebyshev.psi, hi, sum_insert (by simp only [mem_Ioc, lt_self_iff_false, false_and, not_false_eq_true])]
  rw [ArithmeticFunction.map_zero, zero_add]

theorem harmonic_increment {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, mangoldtHarmonic n) - (log (log b) - log (log a)) =
      (Chebyshev.psi b - b)*w b - (Chebyshev.psi a-a)*w a +
      ∫ t in a..b, (Chebyshev.psi t-t)*g t := by
  have hdiff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ w t :=
    fun t ht => (w_hasDerivAt (ha.trans ht.1)).differentiableAt
  have hderiv : IntegrableOn (deriv w) (Set.Icc a b) := by
    apply ((g_continuousOn ha).neg.congr ?_).integrableOn_Icc
    intro t ht
    exact (w_hasDerivAt (ha.trans ht.1)).deriv
  have h := sum_mul_eq_sub_sub_integral_mul ArithmeticFunction.vonMangoldt
    (show 0 ≤ a by linarith only [ha]) hab hdiff hderiv
  rw [← intervalIntegral.integral_of_le hab] at h
  simp_rw [← psi_prefix] at h
  have hw (n : ℕ) : mangoldtHarmonic n = w n * ArithmeticFunction.vonMangoldt n := by
    dsimp only [mangoldtHarmonic, w]
    ring
  have hneg : (∫ t in a..b, deriv w t * Chebyshev.psi t) = -(∫ t in a..b, Chebyshev.psi t*g t) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    change deriv w t * Chebyshev.psi t = -(Chebyshev.psi t * g t)
    rw [(w_hasDerivAt (ha.trans ht.1)).deriv]
    ring
  have hi : IntervalIntegrable (fun t => Chebyshev.psi t*g t) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    have hgi : IntegrableOn g (Set.Icc a b) volume := (g_continuousOn ha).integrableOn_Icc
    have hsi := integrableOn_mul_sum_Icc (m := 0) ArithmeticFunction.vonMangoldt
      (show 0 ≤ a by linarith only [ha]) hgi
    simpa only [← psi_prefix, mul_comm] using hsi
  have hbase := MertensMidUpper.GoldbachMertensSmooth.baseline ha hab
  change b*w b - a*w a + (∫ t in a..b, t*g t) = _ at hbase
  have hsub : (∫ t in a..b, (Chebyshev.psi t-t)*g t) =
      (∫ t in a..b, Chebyshev.psi t*g t) - (∫ t in a..b, t*g t) := by
    simp only [sub_mul]
    exact intervalIntegral.integral_sub hi (MertensMidUpper.GoldbachMertensSmooth.baseline_integrable ha hab)
  simp_rw [hw]
  rw [hsub]
  rw [hneg] at h
  linarith only [h, hbase]

end MertensSmoothedMid

end

section

open Finset Filter Topology Real MeasureTheory Asymptotics Mertens MertensLowerTransfer
open MertensMidUpper.GoldbachMertensSum
open scoped Interval

namespace MertensSmoothedMid

private theorem prime_sum_increment {a b : ℝ} (hab : a ≤ b) :
    (∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, 1/(p : ℝ)) = primeSum b-primeSum a := by
  unfold primeSum
  have eq : (Ioc 0 ⌊b⌋₊).filter Nat.Prime =
      (Ioc 0 ⌊a⌋₊).filter Nat.Prime ∪ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
    rw [← filter_union, Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.floor_mono hab)]
  have hd := (Ioc_disjoint_Ioc_of_le (le_refl ⌊a⌋₊)).mono
    (filter_subset Nat.Prime (Ioc 0 ⌊a⌋₊)) (filter_subset Nat.Prime (Ioc ⌊a⌋₊ ⌊b⌋₊))
  rw [eq, sum_union hd]
  ring

theorem closed_signed_estimate (hRH : RiemannHypothesis) {n : ℕ}
    (hn : (10 : ℕ)^9 ≤ n) : MertensConditionalCompletion.SignedEstimate n := by
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hn_pos : 0 < (n : ℝ) := by linarith only [hn₂]
  have hn9 : (10 : ℝ)^9 ≤ n := by exact_mod_cast (show (10 : ℕ)^9 ≤ n by omega)
  obtain ⟨e, he0, he⟩ := smoothedWeightedTail hRH hn9
  have hE : Tendsto E₂p atTop (𝓝 0) := (isLittleO_one_iff ℝ).mp E₂p.bound'
  have hinv : Tendsto (fun b : ℝ => (log 4+4)/log b) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  let link : ℝ → ℝ := fun b => E₂p b - (log 4+4)/log b - e b
  have hlim : Tendsto link atTop (𝓝 0) := by
    simpa only [link, sub_zero] using (hE.sub hinv).sub he0
  refine ⟨link, hlim, ?_⟩
  filter_upwards [eventually_ge_atTop (n : ℝ),
    eventually_ge_atTop (((MertensOuterSquare.H : ℕ)^2 : ℕ) : ℝ)] with b hnb hHb
  have hH : (MertensOuterSquare.H : ℕ)^2 ≤ ⌊b⌋₊ := Nat.le_floor hHb
  have hcor := prime_square_correction n ⌊b⌋₊ MertensOuterSquare.H (by omega) hH
  have hinc := harmonic_increment hn₂ hnb
  have hsum := prime_sum_increment hnb
  rw [Nat.floor_natCast] at hinc hsum
  rw [hsum] at hcor
  have hstrict := (strict_endpoints n hn_pos).2
  have hbias : E₂p b = primeSum b - log (log b) - mertensConstant := by
    rw [constant_eq]
    rfl
  have hlarge : (Chebyshev.psi b-b)*w b ≤ (log 4+4)/log b := by
    have hb0 := hn_pos.trans_le hnb
    have hlb : 0 < log b := Real.log_pos (by linarith only [hn₂,hnb])
    rw [w, ← div_eq_mul_one_div, div_le_div_iff₀ (mul_pos hb0 hlb) hlb]
    have hψb := Chebyshev.psi_le_const_mul_self hb0.le
    exact (mul_le_mul_of_nonneg_right ((sub_le_self _ hb0.le).trans hψb) hlb.le).trans_eq (by ring)
  have hweight := he b hnb
  change (∫ t in (n:ℝ)..b, (Chebyshev.psi t-t)*g t) ≤
    0.06 / (√(n:ℝ)*log n) + e b at hweight
  have hw : ((n : ℝ) - Chebyshev.psi n) / ((n : ℝ) * log n) =
      -((Chebyshev.psi n - n) * w n) := by rw [w]; ring
  dsimp only [link, MertensConditionalCompletion.remainder, MertensLowerTransferCheck.mainTerm]
  rw [hbias, hw]
  have hSumN : MertensLowerTransferCheck.intSum n = strictSum n := by
    simp only [MertensLowerTransferCheck.intSum, strictSum, Nat.ceil_natCast]
  rw [hSumN]
  change _ ≤ strictSum n - (log (log n) + mertensConstant - 2.964e-6 / log n) + _
  linear_combination hcor + hinc + hstrict + hweight + hlarge

end MertensSmoothedMid

end


namespace MertensConditionalCompletion

open Real MertensLowerTransferCheck


theorem target_from_relative_chebyshev
    (small : ∀ x : ℝ, exp 10 < x → x ≤ (10 : ℝ)^6 →
      mainTerm x ≤ intSum (Nat.ceil x))
    (mid : ∀ x : ℝ, (10 : ℝ)^6 < x → x ≤ (10 : ℝ)^9 →
      mainTerm x ≤ intSum (Nat.ceil x))
    (data : MertensOuterSquare.enclosure)
    (hmid : ∀ n : ℕ, 10^9 < n → n ≤ 750000000000 →
      (n : ℝ) - Chebyshev.psi n ≤ 0.94 * √(n : ℝ))
    (htop : ∀ n : ℕ, 750000000000 < n → n ≤ 10^12 →
      (n : ℝ) - Chebyshev.psi n ≤ 2.89e-6 * n) :
    (let M0 : ℝ := Real.eulerMascheroniConstant + ∑' p : Nat.Primes,
      (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ));
      ∀ x : ℝ, Real.exp 10 < x → x ≤ (10 : ℝ)^12 →
        Real.log (Real.log x) + M0 - (2.964e-6 : ℝ) / Real.log x ≤
          ∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) :=
  target_from_inputs small mid data
    (fun _ hn _ => MertensSmoothedMid.closed_signed_estimate riemannHypothesis hn.le) hmid htop

end MertensConditionalCompletion


end

section

open Real

namespace MertensConditionalCompletion

theorem high_chebyshev_from_abs
    (bound : ∀ x : ℝ, 750000000000 < x → x ≤ (10 : ℝ)^12 →
      |Chebyshev.psi x - x| ≤ 0.94 * √x) :
    ∀ n : ℕ, 750000000000 < n → n ≤ 10^12 →
      (n : ℝ) - Chebyshev.psi n ≤ 2.89e-6 * n := by
  intro n hlo hhi
  have hxlo : (750000000000 : ℝ) < n := by exact_mod_cast hlo
  have hxhi : (n : ℝ) ≤ (10 : ℝ)^12 := by exact_mod_cast hhi
  have hroot : (860000 : ℝ) ≤ √(n : ℝ) := Real.le_sqrt_of_sq_le
    ((by norm_num : (860000 : ℝ)^2 ≤ 750000000000).trans hxlo.le)
  have hscale : (0.94 : ℝ) ≤ 2.89e-6 * √(n : ℝ) := by linarith only [hroot]
  have hpsi : (n : ℝ) - Chebyshev.psi n ≤ 0.94 * √(n : ℝ) := by
    have hr := (abs_le.mp (bound n hxlo hxhi)).1
    linarith only [hr]
  calc
    _ ≤ 0.94 * √(n : ℝ) := hpsi
    _ ≤ (2.89e-6 * √(n : ℝ)) * √(n : ℝ) :=
      mul_le_mul_of_nonneg_right hscale (Real.sqrt_nonneg _)
    _ = _ := by
      rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]

end MertensConditionalCompletion


end

private theorem midLower : (let M0 : ℝ := Real.eulerMascheroniConstant + ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ)); ∀ x : ℝ, Real.exp 10 < x → x ≤ (10 : ℝ) ^ 12 → Real.log (Real.log x) + M0 - (2.964e-6 : ℝ) / Real.log x ≤ (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ))) := by
  apply MertensConditionalCompletion.target_from_relative_chebyshev
  · intro x hx hx₁
    exact (Conjectures.Cuts.Task405ad22f3ddbf08b772029c0 x hx hx₁).1
  · intro x hx hx₁
    exact (Conjectures.Cuts.Task13c79ee6587a766928235438 x hx hx₁).1
  · intro n hn hb
    have hN := Conjectures.Cuts.Task13c79ee6587a766928235438 (n : ℝ) (by exact_mod_cast hn) (by exact_mod_cast hb)
    simpa only [MertensOuterSquare.sumBelow, Nat.ceil_natCast] using hN
  · intro n hlo hhi
    have h := MertensMidUpper.psi_range (x := n)
      (by exact_mod_cast (show 10 ^ 8 ≤ n by omega))
      (by exact_mod_cast (show n ≤ 10 ^ 12 by omega))
    linarith only [(abs_le.mp h).1]
  · apply MertensConditionalCompletion.high_chebyshev_from_abs
    intro x hlo hhi
    exact MertensMidUpper.psi_range ((by norm_num : (10 : ℝ) ^ 8 ≤ 750000000000).trans hlo.le) hhi

private theorem twoSided :
    let M0 : ℝ := Real.eulerMascheroniConstant + ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ)); ∀ x : ℝ, Real.exp 10 < x → x ≤ (10 : ℝ) ^ 12 → Real.log (Real.log x) + M0 - (2.964e-6 : ℝ) / Real.log x ≤ (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ∧ (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤ Real.log (Real.log x) + M0 + 2 / (Real.sqrt x * Real.log x) := by
  intro M0 x hlo hhi
  exact ⟨midLower x hlo hhi, midUpper x hlo hhi⟩

end MertensPiecewiseProof

private theorem _base_63ea67f6 :
    have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); have x2 : ℝ → ℝ := fun (x2 : ℝ) => 2964e-9 / Real.log x2; have x3 : ℝ → ℝ := fun (x3 : ℝ) => if x3 > (10 : ℝ) ^ (12 : ℕ) then 6836e-9 / Real.log x3 else if Real.log x3 > (10 : ℝ) then (2 : ℝ) / (√x3 * Real.log x3) else if Real.log x3 > 8.9 then 1614e-6 else (1 : ℝ); ∀ (x4 : ℝ), Real.exp (10 : ℝ) < x4 → x4 ≤ (10 : ℝ) ^ (12 : ℕ) → Real.log (Real.log x4) + x1 - x2 x4 ≤ ∑ x6 ∈ Finset.range ⌈x4⌉₊ with Nat.Prime x6, (1 : ℝ) / ↑x6 ∧ ∑ x6 ∈ Finset.range ⌈x4⌉₊ with Nat.Prime x6, (1 : ℝ) / ↑x6 ≤ Real.log (Real.log x4) + x1 + x3 x4 := by
  intro M0 lowerError upperError x hlo hhi
  have hlog : 10 < Real.log x := (Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans hlo)).2 hlo
  have h := MertensPiecewiseProof.twoSided x hlo hhi
  exact ⟨h.1, by simpa only [upperError, if_neg (not_lt.mpr hhi), if_pos hlog] using h.2⟩

theorem Conjectures.Cuts.Task2677fc7831c997f6b9ec9485 : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); have x2 : ℝ → ℝ := fun (x2 : ℝ) => 2964e-9 / Real.log x2; have x3 : ℝ → ℝ := fun (x3 : ℝ) => if x3 > (10 : ℝ) ^ (12 : ℕ) then 6836e-9 / Real.log x3 else if Real.log x3 > (10 : ℝ) then (2 : ℝ) / (√x3 * Real.log x3) else if Real.log x3 > 8.9 then 1614e-6 else (1 : ℝ); ∀ (x4 : ℝ), (2 : ℝ) ≤ x4 → x4 ≤ (10 : ℝ) ^ (12 : ℕ) → Real.log (Real.log x4) + x1 - x2 x4 ≤ ∑ x6 ∈ Finset.range ⌈x4⌉₊ with Nat.Prime x6, (1 : ℝ) / (↑x6 : ℝ) ∧ ∑ x6 ∈ Finset.range ⌈x4⌉₊ with Nat.Prime x6, (1 : ℝ) / (↑x6 : ℝ) ≤ Real.log (Real.log x4) + x1 + x3 x4) := by
  dsimp only
  intro x hx2 hx12
  by_cases h : Real.exp (10 : ℝ) < x
  · have hbig := _base_63ea67f6 x h hx12
    simpa only [] using hbig
  · have hle : x ≤ Real.exp (10 : ℝ) := le_of_not_gt h
    have hsm := (Conjectures.Goldbach.MertensSmallRangeCert).2 x hx2 hle
    have hnot12 : ¬ x > (10 : ℝ) ^ (12 : ℕ) := not_lt.mpr hx12
    have hnot10 : ¬ Real.log x > (10 : ℝ) := by
      have hpos : (0 : ℝ) < x := by linarith
      have hlog : Real.log x ≤ (10 : ℝ) := (Real.log_le_iff_le_exp hpos).mpr hle
      exact not_lt.mpr hlog
    rw [if_neg hnot12, if_neg hnot10]
    have h2964 : (2964e-9 : ℝ) = (2.964e-6 : ℝ) := by norm_num
    have h1614 : (1614e-6 : ℝ) = (1.614e-3 : ℝ) := by norm_num
    rw [h2964, h1614]
    exact hsm
