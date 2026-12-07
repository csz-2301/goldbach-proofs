import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Finset

namespace Conjectures.Goldbach.B22FixedTargetProgression_aux

/-- An exact solution varies along the primitive integral direction of its row. -/
theorem primitive_line {a b p l p₀ l₀ n : ℤ} (hb : b ≠ 0)
    (hc : IsCoprime a b) (hbase : a * p₀ + b * l₀ = n) :
    a * p + b * l = n ↔ ∃ j : ℤ, p = p₀ + b * j ∧ l = l₀ - a * j := by
  constructor
  · intro h
    have hdiff : a * (p - p₀) = b * (l₀ - l) := by linear_combination h - hbase
    have hdiv : b ∣ p - p₀ := hc.symm.dvd_of_dvd_mul_left ⟨l₀ - l, hdiff⟩
    obtain ⟨j, hp⟩ := hdiv
    have hprod : b * (l₀ - l - a * j) = 0 := by rw [hp] at hdiff; linear_combination -hdiff
    have hl := (mul_eq_zero.mp hprod).resolve_left hb
    refine ⟨j, ?_, ?_⟩ <;> omega
  · rintro ⟨j, rfl, rfl⟩
    linear_combination hbase

theorem fixed_target_line {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {p l p₀ l₀ n : ℤ} (hbase : (a : ℤ) * p₀ + (b : ℤ) * l₀ = n) :
    let g := a.gcd b
    (a : ℤ) * p + (b : ℤ) * l = n ↔
      ∃ j : ℤ, p = p₀ + (↑(b / g) : ℤ) * j ∧ l = l₀ - (↑(a / g) : ℤ) * j := by
  let g := a.gcd b
  let A := a / g
  let B := b / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have hgz : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have hB : 0 < B := by simpa only [B, g, Nat.gcd_comm a b] using Nat.div_gcd_pos_of_pos_left a hb
  have hBc : (↑B : ℤ) ≠ 0 := by exact_mod_cast hB.ne'
  have hac : (g : ℤ) * A = a := by exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hbc : (g : ℤ) * B = b := by exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hcop : IsCoprime (↑A : ℤ) (↑B : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact Nat.coprime_div_gcd_div_gcd hg
  have htarget :
      (a : ℤ) * p + (b : ℤ) * l = n ↔
        (↑A : ℤ) * p + (↑B : ℤ) * l = (↑A : ℤ) * p₀ + (↑B : ℤ) * l₀ := by
    rw [← hbase, ← hac, ← hbc]
    simp only [mul_assoc, ← mul_add, mul_right_inj' hgz]
  exact htarget.trans (primitive_line hBc hcop rfl)

/-- Count an arbitrary finite subset of one affine progression inside a symmetric window. -/
theorem affine_window_card_le (J : Finset ℤ) {step offset : ℤ} (hstep : 0 < step) (R : ℕ)
    (hwindow : ∀ j ∈ J, |offset + step * j| ≤ (R : ℤ)) :
    J.card ≤ (2 * R) / step.toNat + 1 := by
  classical
  rcases J.eq_empty_or_nonempty with hJ | hJ
  · simp [hJ]
  let base := J.min' hJ
  have hbase := (abs_le.mp (hwindow base (min'_mem J hJ))).1
  have hdiv (j : ℤ) (hj : j ∈ J) : j - base ≤ (2 * (R : ℤ)) / step := by
    have h := (abs_le.mp (hwindow j hj)).2
    have hm : (j - base) * step ≤ 2 * (R : ℤ) := by nlinarith only [hbase, h]
    calc
      j - base = ((j - base) * step) / step := by simp [hstep.ne']
      _ ≤ _ := Int.ediv_le_ediv hstep hm
  have hJ' : J ⊆ Icc base (base + 2 * (R : ℤ) / step) := by
    intro j hj
    exact mem_Icc.mpr ⟨min'_le J j hj, by linarith only [hdiv j hj]⟩
  have hcard := card_le_card hJ'
  rw [Int.card_Icc] at hcard
  have hnum : base + 2 * (R : ℤ) / step + 1 - base =
      (((2 * R) / step.toNat + 1 : ℕ) : ℤ) := by
    push_cast
    rw [Int.toNat_of_nonneg hstep.le]
    ring
  simpa only [hnum, Int.toNat_natCast] using hcard

/-- The two very short linear combinations can be counted at the same fixed target. -/
theorem near_ratio_card_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {u v : ℕ} (hu : 0 < u) (n : ℤ) (R : ℕ) (S : Finset (ℤ × ℤ))
    (hS : ∀ x ∈ S, (a : ℤ) * x.1 + (b : ℤ) * x.2 = n ∧
      |(u : ℤ) * x.1 - (v : ℤ) * x.2| ≤ (R : ℤ)) :
    S.card ≤ (2 * R) / (u * (b / a.gcd b) + v * (a / a.gcd b)) + 1 := by
  classical
  rcases S.eq_empty_or_nonempty with hS0 | ⟨base, hbase⟩
  · simp [hS0]
  let A := a / a.gcd b
  let B := b / a.gcd b
  have hB : 0 < B := by simpa only [B, Nat.gcd_comm a b] using Nat.div_gcd_pos_of_pos_left a hb
  have hBz : (B : ℤ) ≠ 0 := by exact_mod_cast hB.ne'
  let j (x : ℤ × ℤ) : ℤ := (x.1 - base.1) / B
  have hline (x : ℤ × ℤ) (hx : x ∈ S) :
      x.1 = base.1 + (B : ℤ) * j x ∧ x.2 = base.2 - (A : ℤ) * j x := by
    obtain ⟨k, h1, h2⟩ := (fixed_target_line ha hb (hS base hbase).1).mp (hS x hx).1
    change x.1 = base.1 + (B : ℤ) * k at h1
    change x.2 = base.2 - (A : ℤ) * k at h2
    have hj : j x = k := Int.ediv_eq_of_eq_mul_right hBz (by rw [h1]; ring)
    exact hj.symm ▸ ⟨h1, h2⟩
  have hcard : (S.image j).card = S.card := by
    apply card_image_of_injOn
    intro x hx y hy he
    exact Prod.ext (by rw [(hline x hx).1, (hline y hy).1, he])
      (by rw [(hline x hx).2, (hline y hy).2, he])
  let step := u * B + v * A
  have hstep : 0 < step := Nat.lt_of_lt_of_le (Nat.mul_pos hu hB) (Nat.le_add_right ..)
  have hstepz : (0 : ℤ) < step := by exact_mod_cast hstep
  let offset := (u : ℤ) * base.1 - (v : ℤ) * base.2
  have hwindow : ∀ k ∈ S.image j, |offset + (step : ℤ) * k| ≤ (R : ℤ) := by
    intro k hk
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hk
    have hc := (hS x hx).2
    rw [(hline x hx).1, (hline x hx).2] at hc
    have harg : offset + (step : ℤ) * j x =
        (u : ℤ) * (base.1 + (B : ℤ) * j x) - (v : ℤ) * (base.2 - (A : ℤ) * j x) := by
      dsimp only [offset, step]
      push_cast
      ring
    rwa [harg]
  have hbound := affine_window_card_le (S.image j) hstepz R hwindow
  rw [hcard, Int.toNat_natCast] at hbound
  exact hbound

end Conjectures.Goldbach.B22FixedTargetProgression_aux

/-- Uniform local count for the near-ratio region of the exact target. -/
theorem Conjectures.Goldbach.B22FixedTargetProgression {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {u v : ℕ} (hu : 0 < u) (n : ℤ) (R : ℕ) (S : Finset (ℤ × ℤ))
    (hS : ∀ x ∈ S, (a : ℤ) * x.1 + (b : ℤ) * x.2 = n ∧
      |(u : ℤ) * x.1 - (v : ℤ) * x.2| ≤ (R : ℤ)) :
    S.card ≤ (2 * R) / (u * (b / a.gcd b) + v * (a / a.gcd b)) + 1 :=
  Conjectures.Goldbach.B22FixedTargetProgression_aux.near_ratio_card_le ha hb hu n R S hS
