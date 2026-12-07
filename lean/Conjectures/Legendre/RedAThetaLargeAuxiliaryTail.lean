import Mathlib

theorem Conjectures.Legendre.RedAThetaLargeAuxiliaryTail : (by
  classical
  exact
    let beta (q d m : ℕ) : ℝ :=
      if m % q = 1 then
        ArithmeticFunction.vonMangoldt m *
          (if d ∣ m then 1 else if ∃ j ∈ Finset.range d, j ^ 2 % d = m % d then 0 else 2)
      else 0
    let H (x : ℝ) (m : ℕ) : ℝ := max 0 ((m : ℝ)⁻¹ - x⁻¹)
    ∃ K : ℝ, 0 < K ∧ ∀ w : ℕ → ℝ, (∀ m, 0 ≤ w m ∧ w m ≤ 2) →
      ∀ d : ℕ, d.Prime → d % 18480 = 9239 →
        ∀ x : ℝ, 2 ≤ x → Real.sqrt x ≤ (d : ℝ) →
          |∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (w m - 1) * beta 18480 d m * H x m| ≤
            K * (d : ℝ)^2 / x ^ (3 / 4 : ℝ)) := by
  classical
  intro beta₀ H₀
  refine ⟨144, by norm_num, ?_⟩
  intro w hw d _ _ x hx hxd
  set n := ⌊x⌋₊ with hn
  have hx0 : 0 < x := by linarith
  have hn2 : 2 ≤ n := by
    rw [hn]
    exact Nat.le_floor hx
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnle : (n : ℝ) ≤ x := by
    rw [hn]
    exact Nat.floor_le (le_of_lt hx0)
  have hx34 : 0 < x ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hterm : ∀ m ∈ Finset.Icc 1 n,
      |(w m - 1) * beta₀ 18480 d m * H₀ x m| ≤
        2 * (ArithmeticFunction.vonMangoldt m * (m : ℝ)⁻¹) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hLam : 0 ≤ ArithmeticFunction.vonMangoldt m := ArithmeticFunction.vonMangoldt_nonneg
    have hw1 : |w m - 1| ≤ 1 :=
      abs_le.mpr ⟨by linarith [(hw m).1], by linarith [(hw m).2]⟩
    have hH0 : 0 ≤ H₀ x m := le_max_left 0 _
    have hH1 : H₀ x m ≤ (m : ℝ)⁻¹ :=
      max_le (inv_nonneg.mpr (le_of_lt hmpos))
        (sub_le_self _ (inv_nonneg.mpr (le_of_lt hx0)))
    have hHabs : |H₀ x m| ≤ (m : ℝ)⁻¹ := by
      rw [abs_of_nonneg hH0]
      exact hH1
    have hdef : beta₀ 18480 d m =
        if m % 18480 = 1 then
          ArithmeticFunction.vonMangoldt m *
            (if d ∣ m then 1 else if ∃ j ∈ Finset.range d, j ^ 2 % d = m % d then 0 else 2)
        else 0 := rfl
    have hbeta : |beta₀ 18480 d m| ≤ 2 * ArithmeticFunction.vonMangoldt m := by
      rw [hdef]
      by_cases h1 : m % 18480 = 1
      · rw [if_pos h1]
        by_cases h2 : d ∣ m
        · rw [if_pos h2, mul_one, abs_of_nonneg hLam]
          linarith
        · rw [if_neg h2]
          by_cases h3 : ∃ j ∈ Finset.range d, j ^ 2 % d = m % d
          · rw [if_pos h3, mul_zero, abs_zero]
            linarith
          · rw [if_neg h3, abs_of_nonneg (mul_nonneg hLam (by norm_num))]
            linarith
      · rw [if_neg h1, abs_zero]
        linarith
    rw [abs_mul, abs_mul]
    have h12 : |w m - 1| * |beta₀ 18480 d m| ≤
        1 * (2 * ArithmeticFunction.vonMangoldt m) :=
      mul_le_mul hw1 hbeta (abs_nonneg _) (by norm_num)
    calc |w m - 1| * |beta₀ 18480 d m| * |H₀ x m|
        ≤ (1 * (2 * ArithmeticFunction.vonMangoldt m)) * (m : ℝ)⁻¹ :=
          mul_le_mul h12 hHabs (abs_nonneg _) (mul_nonneg (by norm_num) (by linarith))
      _ = 2 * (ArithmeticFunction.vonMangoldt m * (m : ℝ)⁻¹) := by ring
  have hsum1 : |∑ m ∈ Finset.Icc 1 n, (w m - 1) * beta₀ 18480 d m * H₀ x m|
      ≤ ∑ m ∈ Finset.Icc 1 n, 2 * (ArithmeticFunction.vonMangoldt m * (m : ℝ)⁻¹) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
  have hsum2 : ∑ m ∈ Finset.Icc 1 n, 2 * (ArithmeticFunction.vonMangoldt m * (m : ℝ)⁻¹)
      = 2 * ∑ m ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt m * (m : ℝ)⁻¹ := by
    rw [← Finset.mul_sum]
  have hLamSum : ∑ m ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt m * (m : ℝ)⁻¹
      ≤ Real.log n * ∑ m ∈ Finset.Icc 1 n, (m : ℝ)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmn : m ≤ n := (Finset.mem_Icc.mp hm).2
    have h1 : ArithmeticFunction.vonMangoldt m ≤ Real.log n :=
      (ArithmeticFunction.vonMangoldt_le_log (n := m)).trans
        (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hmn))
    exact mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (Nat.cast_nonneg m))
  have hharm : ∑ m ∈ Finset.Icc 1 n, (m : ℝ)⁻¹ ≤ 1 + Real.log n := by
    have h := harmonic_le_one_add_log n
    rw [harmonic_eq_sum_Icc] at h
    simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
    exact h
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (Nat.one_le_cast.mpr hn1)
  have hlog8 : Real.log n ≤ 8 * (n : ℝ) ^ (1 / 8 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hnpos (1 / 8 : ℝ))
    rw [Real.log_rpow hnpos (1 / 8 : ℝ)] at h
    have hnn : 0 ≤ (n : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_nonneg (le_of_lt hnpos) _
    linarith
  have hn8 : 1 ≤ (n : ℝ) ^ (1 / 8 : ℝ) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr hn1) (by norm_num)
  have hq : (n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hnpos, show (1 / 8 : ℝ) + 1 / 8 = 1 / 4 by norm_num]
  have hprod : Real.log n * (1 + Real.log n) ≤ 72 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : 1 + Real.log n ≤ 9 * (n : ℝ) ^ (1 / 8 : ℝ) := by linarith
    calc Real.log n * (1 + Real.log n)
        ≤ (8 * (n : ℝ) ^ (1 / 8 : ℝ)) * (9 * (n : ℝ) ^ (1 / 8 : ℝ)) :=
          mul_le_mul hlog8 h1 (by linarith)
            (mul_nonneg (by norm_num) (Real.rpow_nonneg (le_of_lt hnpos) _))
      _ = 72 * ((n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ)) := by ring
      _ = 72 * (n : ℝ) ^ (1 / 4 : ℝ) := by rw [hq]
  have hS : |∑ m ∈ Finset.Icc 1 n, (w m - 1) * beta₀ 18480 d m * H₀ x m|
      ≤ 144 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    calc |∑ m ∈ Finset.Icc 1 n, (w m - 1) * beta₀ 18480 d m * H₀ x m|
        ≤ ∑ m ∈ Finset.Icc 1 n, 2 * (ArithmeticFunction.vonMangoldt m * (m : ℝ)⁻¹) := hsum1
      _ = 2 * ∑ m ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt m * (m : ℝ)⁻¹ := hsum2
      _ ≤ 2 * (Real.log n * ∑ m ∈ Finset.Icc 1 n, (m : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left hLamSum (by norm_num)
      _ ≤ 2 * (Real.log n * (1 + Real.log n)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hharm hlog0) (by norm_num)
      _ ≤ 2 * (72 * (n : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod (by norm_num)
      _ = 144 * (n : ℝ) ^ (1 / 4 : ℝ) := by ring
  have hn4 : (n : ℝ) ^ (1 / 4 : ℝ) ≤ x ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (le_of_lt hnpos) hnle (by norm_num)
  have hxd2 : x ≤ (d : ℝ) ^ 2 := (Real.sqrt_le_iff.mp hxd).2
  have hfinal : 144 * x ^ (1 / 4 : ℝ) ≤ 144 * (d : ℝ) ^ 2 / x ^ (3 / 4 : ℝ) := by
    rw [le_div_iff₀ hx34]
    have hmul : x ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) = x := by
      rw [← Real.rpow_add hx0, show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.rpow_one]
    calc 144 * x ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ)
        = 144 * (x ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ)) := by ring
      _ = 144 * x := by rw [hmul]
      _ ≤ 144 * (d : ℝ) ^ 2 := by linarith
  linarith
