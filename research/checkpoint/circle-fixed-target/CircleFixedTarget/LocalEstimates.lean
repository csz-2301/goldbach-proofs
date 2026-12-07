import CircleFixedTarget.Kernel

open Finset

namespace CircleFixedTarget

noncomputable section

theorem b22_small_gcd {q n a b p r : ℕ} (hq : q.Prime) (hn : n = 2 * q)
    (ha : 0 < a) (haq : a < q) (h : a * p + b * r = n) :
    a.gcd b = 1 ∨ a.gcd b = 2 := by
  have hd : a.gcd b ∣ 2 * q := by
    rw [← hn, ← h]
    exact Nat.dvd_add ((Nat.gcd_dvd_left a b).trans (dvd_mul_right a p))
      ((Nat.gcd_dvd_right a b).trans (dvd_mul_right b r))
  have hgq : a.gcd b < q := (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)).trans_lt haq
  have hcop : q.Coprime (a.gcd b) :=
    hq.coprime_iff_not_dvd.mpr (fun hv => not_le_of_gt hgq
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left b ha) hv))
  exact (Nat.dvd_prime Nat.prime_two).mp (hcop.symm.dvd_of_dvd_mul_right hd)

def primeRow (n a b : ℕ) : ℝ :=
  ∑ p ∈ range (n + 1), ∑ r ∈ range (n + 1),
    if p.Prime ∧ r.Prime ∧ n < p ^ 2 ∧ n < r ^ 2 ∧ a * p + b * r = n then
      Real.log p * Real.log r
    else 0

theorem primeRow_nonneg (n a b : ℕ) : 0 ≤ primeRow n a b := by
  unfold primeRow
  refine sum_nonneg fun p _ => sum_nonneg fun r _ => ?_
  split
  · rename_i h
    exact mul_nonneg (Real.log_nonneg (by exact_mod_cast h.1.pos))
      (Real.log_nonneg (by exact_mod_cast h.2.1.pos))
  · rfl

/-- The weighted square-to-absolute-moment step used before the low/high count split. -/
theorem tilted_cauchy {ι : Type*} (S : Finset ι) (w a : ι → ℝ)
    (hw : ∀ i ∈ S, 0 < w i) :
    (∑ i ∈ S, |a i|) ^ 2 ≤
      (∑ i ∈ S, w i * (a i) ^ 2) * ∑ i ∈ S, (w i)⁻¹ := by
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul S
    (fun i hi => mul_nonneg (hw i hi).le (sq_nonneg _))
    (fun i hi => inv_nonneg.mpr (hw i hi).le) ?_
  intro i hi
  rw [sq_abs]
  calc
    _ = (w i * (a i) ^ 2) * (w i)⁻¹ := by field_simp [(hw i hi).ne']
    _ ≤ _ := le_rfl

def shortMass (n : ℕ) (A : Finset ℕ) : ℝ :=
  ∑ a ∈ A, |mobiusWeight n a| / (a : ℝ)

def exactPrimeWindow (n : ℕ) (A B : Finset ℕ) : ℝ :=
  ∑ a ∈ A, ∑ b ∈ B, mobiusWeight n a * mobiusWeight n b * primeRow n a b

/-- The Selberg row majorant is the analytic input. The conclusion retains both sharp weights. -/
theorem exact_window_bound (n : ℕ) (A B : Finset ℕ) (C : ℝ)
    (row : ∀ a ∈ A, ∀ b ∈ B, primeRow n a b ≤ C * (n : ℝ) / a / b) :
    |exactPrimeWindow n A B| ≤ C * (n : ℝ) * shortMass n A * shortMass n B := by
  unfold exactPrimeWindow shortMass
  calc
    _ ≤ ∑ a ∈ A, |∑ b ∈ B, mobiusWeight n a * mobiusWeight n b * primeRow n a b| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ A, ∑ b ∈ B, |mobiusWeight n a * mobiusWeight n b * primeRow n a b| :=
      sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ A, ∑ b ∈ B,
          C * (n : ℝ) * (|mobiusWeight n a| / (a : ℝ)) *
            (|mobiusWeight n b| / (b : ℝ)) := by
      refine sum_le_sum fun a ha => sum_le_sum fun b hb => ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (primeRow_nonneg n a b)]
      calc
        _ ≤ (|mobiusWeight n a| * |mobiusWeight n b|) * (C * (n : ℝ) / a / b) :=
          mul_le_mul_of_nonneg_left (row a ha b hb) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = _ := by ring
    _ = _ := by
      calc
        _ = ∑ a ∈ A, C * (n : ℝ) * (|mobiusWeight n a| / (a : ℝ)) *
            ∑ b ∈ B, |mobiusWeight n b| / (b : ℝ) := by simp only [mul_sum]
        _ = _ := by rw [← sum_mul, ← mul_sum]

/-- The pilot rate follows from the two one-dimensional short masses and the same prime rows. -/
theorem exact_window_rate (n : ℕ) (A B : Finset ℕ) {C L δ W₁ W₂ R : ℝ}
    (hC : 0 ≤ C) (hL : 0 < L)
    (row : ∀ a ∈ A, ∀ b ∈ B, primeRow n a b ≤ C * (n : ℝ) / a / b)
    (ha : shortMass n A ≤ W₁ * L ^ (-δ) * R) (hb : shortMass n B ≤ W₂ * L ^ (-δ) * R) :
    |exactPrimeWindow n A B| ≤ C * (n : ℝ) * W₁ * W₂ * L ^ (-2 * δ) * R ^ 2 := by
  have mass_nonneg (S : Finset ℕ) : 0 ≤ shortMass n S :=
    sum_nonneg fun a _ => div_nonneg (abs_nonneg _) (Nat.cast_nonneg a)
  have hprod := mul_le_mul ha hb (mass_nonneg B) ((mass_nonneg A).trans ha)
  calc
    _ ≤ C * (n : ℝ) * shortMass n A * shortMass n B := exact_window_bound n A B C row
    _ = C * (n : ℝ) * (shortMass n A * shortMass n B) := mul_assoc _ _ _
    _ ≤ C * (n : ℝ) * ((W₁ * L ^ (-δ) * R) * (W₂ * L ^ (-δ) * R)) :=
      mul_le_mul_of_nonneg_left hprod (mul_nonneg hC (Nat.cast_nonneg n))
    _ = C * (n : ℝ) * W₁ * W₂ * (L ^ (-δ) * L ^ (-δ)) * R ^ 2 := by ring
    _ = _ := by rw [← Real.rpow_add hL, show -δ + -δ = -2 * δ by ring]

/-- The two Cauchy bounds use the same exact support exponent. -/
theorem tilt_exponents {β : ℝ} (hβ : 0 < β) (hlog : β * Real.log 2 = 1) :
    let u := β / 2
    let δ := 1 - β + β * Real.log β
    2 * u - 2 - β * Real.log u = -δ ∧
      2 * u - 2 + β - 1 - β * Real.log (β * u) = -2 * δ := by
  dsimp
  rw [Real.log_mul hβ.ne' (by positivity : (β / 2) ≠ 0),
    Real.log_div hβ.ne' (by norm_num : (2 : ℝ) ≠ 0)]
  exact ⟨by linear_combination hlog, by linear_combination hlog⟩

/-- The exact short-divisor cutoff annihilates a composite with a sufficiently small cofactor.
    The input w may be the smooth auxiliary cutoff. -/
theorem mobius_model_zero_of_large_prime {p s : ℕ} (hp : p.Prime) (hs : 1 < s)
    (w : ℕ → ℝ) (hOne : ∀ d : ℕ, d ∣ s → w d = 1) (hZero : ∀ d, p ≤ d → w d = 0) :
    (∑ d ∈ (p * s).divisors, mu d * w d) = 0 := by
  have hsubset : s.divisors ⊆ (p * s).divisors := by
    intro d hd
    exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd).trans (dvd_mul_left s p),
      Nat.ne_of_gt (Nat.mul_pos hp.pos (by omega))⟩
  rw [← sum_subset hsubset]
  · have h : (∑ d ∈ s.divisors, mu d) = 0 := by
      unfold mu
      exact_mod_cast (show (∑ d ∈ s.divisors, ArithmeticFunction.moebius d) = 0 by
        rw [← ArithmeticFunction.coe_mul_zeta_apply (f := ArithmeticFunction.moebius),
          ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply_ne (by omega)])
    exact (sum_congr rfl fun d hd => by rw [hOne d (Nat.dvd_of_mem_divisors hd), mul_one]).trans h
  · intro d hd hds
    have hpD : p ∣ d := by
      by_contra hnd
      have hcp : d.Coprime p := (hp.coprime_iff_not_dvd.mpr hnd).symm
      have hdv := hcp.dvd_of_dvd_mul_left (Nat.dvd_of_mem_divisors hd)
      exact hds (Nat.mem_divisors.mpr ⟨hdv, by omega⟩)
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd)
      (Nat.mul_pos hp.pos (by omega))
    rw [hZero d (Nat.le_of_dvd hdpos hpD), mul_zero]

theorem smooth_model_zero {p s : ℕ} {D : ℝ} (hp : p.Prime) (hs : 1 < s)
    (hD : 0 < D) (hsD : (s : ℝ) ≤ D) (hpD : 2 * D ≤ (p : ℝ))
    (w : ℝ → ℝ) (hOne : ∀ t, 0 ≤ t → t ≤ 1 → w t = 1)
    (hZero : ∀ t, 2 ≤ t → w t = 0) :
    (∑ d ∈ (p * s).divisors, mu d * w ((d : ℝ) / D)) = 0 := by
  apply mobius_model_zero_of_large_prime hp hs
  · intro d hd
    have hd' : (d : ℝ) ≤ s := by exact_mod_cast Nat.le_of_dvd (by omega) hd
    exact hOne _ (div_nonneg (Nat.cast_nonneg _) hD.le) ((div_le_one hD).mpr (hd'.trans hsD))
  · intro d hd
    have hd' : (p : ℝ) ≤ d := by exact_mod_cast hd
    exact hZero _ ((le_div_iff₀ hD).mpr (hpD.trans hd'))

/-- The two progression regroupings overlap throughout the open interval from the B22 note. -/
theorem b22_scale_overlap {ℓ : ℝ} (h₀ : 5 / 24 < ℓ) (h₁ : ℓ < 61 / 288) :
    13 / 48 + ℓ < 1 / 2 ∧ 2 / 3 - ℓ < 13 / 48 + ℓ ∧
    2 * (1 / 16) + 3 * (2 / 3 - ℓ) < 1 + 1 / 2 ∧
    1 / 2 < 35 / 48 - ℓ ∧
    (7 / 2) * ℓ - 43 / 192 < 35 / 48 - ℓ ∧ 35 / 48 - ℓ < 1 / 3 + ℓ := by
  constructor <;> try linarith
  constructor <;> try linarith
  constructor <;> try linarith
  constructor <;> try linarith
  constructor <;> linarith

/-- The exponent tests from Jain's Proposition 3, with positive slack for the analytic error. -/
def progressionScale (m k l r : ℝ) : Prop :=
  let θ : ℝ := 7 / 32
  m + k + l = 1 ∧ 0 < k ∧ k + l < 2 / 3 ∧ l < m ∧ m < r ∧ r < k + l ∧
    2 * k + 3 * l < 1 + r ∧
    (7 - 4 * θ) * k + (4 - θ) * l < 2 - 2 * θ + (2 + θ) * r ∧
    7 * k + 4 * l + θ < 2 + 2 * r

theorem b22_first_regrouping {r : ℝ} (h₀ : 4997 / 10000 ≤ r) (h₁ : r ≤ 517 / 1000) :
    progressionScale (577 / 1200) (1 / 16) (137 / 300) r := by
  unfold progressionScale
  norm_num
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem b22_second_regrouping {r : ℝ} (h₀ : 1033 / 2000 ≤ r) (h₁ : r ≤ 271 / 500) :
    progressionScale (137 / 300) (21 / 100) (1 / 3) r := by
  unfold progressionScale
  norm_num
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- The local B33 exponent transfer is a budget only. The ten-moment input is separate. -/
theorem b33_tenth_exponent {α β : ℝ} (hα : α ≤ 1049 / 2000) (hβ : β ≤ 231 / 500) :
    1 / 2 + (3 / 5) * α + (2 / 5) * β ≤ 1999 / 2000 := by linarith

theorem b23_short_step_exponent : (1 : ℚ) / 16 + 111 / 256 = 127 / 256 := by norm_num

theorem b11_near_gap_exponents :
    (1 : ℚ) / 4 + 1 / 4 < 1 ∧ 23 / 32 + 1 / 4 < 1 := by norm_num

end

end CircleFixedTarget
