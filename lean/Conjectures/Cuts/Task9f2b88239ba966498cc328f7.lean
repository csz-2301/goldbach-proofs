import Mathlib
import Main
import Conjectures.Cuts.Taskeceaf3483a0ccb96f1573838
import Conjectures.Cuts.Task37c554ff148b52930367d702
import Conjectures.Cuts.Task1a84cf0e5a18f577266c9f75
import Conjectures.Cuts.Task405ad22f3ddbf08b772029c0
import Conjectures.Cuts.Task13c79ee6587a766928235438
import Conjectures.Cuts.Task7297637066adea8289a754b2
import Conjectures.Cuts.Refute381823bab84c203ff962aeb2
import Conjectures.Goldbach.RhSchoenfeldPsi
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

theorem mertens_upper_int_22026 :
    have M0 : ℝ := Real.eulerMascheroniConstant +
      ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ))
    ∀ m : ℕ, 22026 ≤ m → m < 10 ^ 12 →
      (∑ p ∈ (Finset.range (m + 1)).filter Nat.Prime, (1 : ℝ) / p) ≤
        Real.log (Real.log m) + M0 + 2 / (Real.sqrt m * Real.log m) :=
  MertensMidUpper.integer_upper

private theorem _base_mid_upper :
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

theorem Conjectures.Cuts.Task9f2b88239ba966498cc328f7 : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℕ), (22026 : ℕ) ≤ x2 → x2 < (10 : ℕ) ^ (12 : ℕ) → ∑ x5 ∈ Finset.range (x2 + (1 : ℕ)) with Nat.Prime x5, (1 : ℝ) / ↑x5 ≤ Real.log (Real.log ↑x2) + x1 + (2 : ℝ) / (√↑x2 * Real.log ↑x2)) := by
  exact mertens_upper_int_22026
