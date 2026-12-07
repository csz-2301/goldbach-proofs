import Conjectures.Goldbach.B22SmallGcdExteriorReduction

open Finset GoldbachTransitionSquare GoldbachBandExponent
open Conjectures.Goldbach.B22ExtendedExteriorReduction_aux
open Conjectures.Goldbach.B22SmallGcdExteriorReduction_aux

namespace Conjectures.Goldbach.B22CoreWindowEnergy_aux

noncomputable section

theorem quotient_window_card_le {a x y : ℕ} (ha : 0 < a) (hxy : x ≤ y) :
    ((Ioc (x / a) (y / a)).card : ℝ) ≤ ((y : ℝ) - x) / a + 1 := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hdiv : x / a ≤ y / a := Nat.div_le_div_right hxy
  have hx : (x : ℝ) < (((x / a : ℕ) : ℝ) + 1) * (a : ℝ) := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self (x / a))
  have hy : ((y / a : ℕ) : ℝ) * a ≤ (y : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self y a
  rw [Nat.card_Ioc, Nat.cast_sub hdiv]
  have hxl : (x : ℝ) / a ≤ ((x / a : ℕ) : ℝ) + 1 :=
    (div_le_iff₀ haR).mpr hx.le
  have hyl : ((y / a : ℕ) : ℝ) ≤ (y : ℝ) / a := (le_div_iff₀ haR).mpr hy
  rw [sub_div]
  linarith

/-- The short variable contributes its harmonic square sum to a physical window. -/
theorem core_window_bound {n U A B x y : ℕ} (hB : B ≤ n)
    (hxy : x ≤ y) (hyn : y ≤ n) :
    (∑ m ∈ Ioc x y, (core n U A B m)^2) ≤
      (logScale n)^2 * ((y : ℝ) - x + B) *
        ∑ a ∈ Ioc A B, (lowMoebiusWeight U a)^2 / (a : ℝ) := by
  classical
  let L := logScale n
  have hset : (Icc 1 n).filter (fun m => x < m ∧ m ≤ y) = Ioc x y := by
    ext m
    simp only [mem_filter, mem_Icc, mem_Ioc]
    omega
  have hrow : (Icc 1 n).filter (fun a => A < a ∧ a ≤ B) = Ioc A B := by
    ext a
    simp only [mem_filter, mem_Icc, mem_Ioc]
    omega
  calc
    _ = ∑ m ∈ Icc 1 n, ∑ a ∈ m.divisors,
          if (A < a ∧ a ≤ B) ∧ (x < a * (m / a) ∧ a * (m / a) ≤ y) ∧ U < m / a
          then (lowMoebiusWeight U a * largePrimeWeight n (m / a))^2 else 0 := by
      rw [← hset, sum_filter]
      refine sum_congr rfl fun m hm => ?_
      by_cases hxy' : x < m ∧ m ≤ y
      · rw [ite_eq_left hxy', core_coefficient_square n U A B m (mem_Icc.mp hm).1 (mem_Icc.mp hm).2]
        refine sum_congr rfl fun a ha => ?_
        rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)]
        simp [hxy'.1, hxy'.2, and_assoc]
      · rw [ite_eq_right hxy']
        symm
        refine sum_eq_zero fun a ha => ?_
        rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)]
        simp [hxy']
    _ = ∑ a ∈ Ioc A B, (lowMoebiusWeight U a)^2 *
          ∑ p ∈ Ioc (x / a) (y / a), if U < p then (largePrimeWeight n p)^2 else 0 := by
      rw [finite_divisor_hyperbola n (fun a p =>
        if (A < a ∧ a ≤ B) ∧ (x < a * p ∧ a * p ≤ y) ∧ U < p
        then (lowMoebiusWeight U a * largePrimeWeight n p)^2 else 0), ← hrow, sum_filter]
      refine sum_congr rfl fun a ha => ?_
      by_cases hA : A < a ∧ a ≤ B
      · have ha0 : 0 < a := (mem_Icc.mp ha).1
        have hrange : (Icc 1 (n / a)).filter (fun p => x < a * p ∧ a * p ≤ y) =
            Ioc (x / a) (y / a) := by
          ext p
          simp only [mem_filter, mem_Icc, mem_Ioc, Nat.div_lt_iff_lt_mul ha0,
            Nat.le_div_iff_mul_le ha0, mul_comm a p]
          constructor
          · exact fun h => h.2
          · intro h
            have hp : 0 < p := Nat.pos_of_ne_zero (by
              intro hp
              simp [hp] at h)
            exact ⟨⟨hp, h.2.trans hyn⟩, h⟩
        rw [ite_eq_left hA, ← hrange, sum_filter, mul_sum]
        refine sum_congr rfl fun p _ => ?_
        by_cases hp : x < a * p ∧ a * p ≤ y <;> by_cases hU : U < p <;> simp [hA, hp, hU, mul_pow]
      · rw [ite_eq_right hA]
        exact sum_eq_zero fun _ _ => by simp [hA]
    _ ≤ ∑ a ∈ Ioc A B, L^2 * ((y : ℝ) - x + B) * ((lowMoebiusWeight U a)^2 / (a : ℝ)) := by
      refine sum_le_sum fun a ha => ?_
      have ha0 : 0 < a := (Nat.zero_le _).trans_lt (mem_Ioc.mp ha).1
      have haR : (0 : ℝ) < a := by exact_mod_cast ha0
      have haB : (a : ℝ) ≤ B := by exact_mod_cast (mem_Ioc.mp ha).2
      have hpoint (p : ℕ) (hp : p ∈ Ioc (x / a) (y / a)) :
          (largePrimeWeight n p)^2 ≤ L^2 := by
        have hp0 : 0 < p := (Nat.zero_le _).trans_lt (mem_Ioc.mp hp).1
        have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
        have hpn : p ≤ n := ((mem_Ioc.mp hp).2.trans (Nat.div_le_self ..)).trans hyn
        have hpnR : (p : ℝ) ≤ n := by exact_mod_cast hpn
        have hAbs := (abs_largePrimeWeight_le n p).trans
          (ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hpR hpnR))
        have hAbs' : |largePrimeWeight n p| ≤ L := by dsimp [L, logScale]; linarith
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hAbs' 2
      have hs : (∑ p ∈ Ioc (x / a) (y / a), if U < p then (largePrimeWeight n p)^2 else 0) ≤
          ((y : ℝ) - x + B) / a * L^2 := by
        calc
          _ ≤ ∑ p ∈ Ioc (x / a) (y / a), L^2 := by
            refine sum_le_sum fun p hp => ?_
            split_ifs
            · exact hpoint p hp
            · positivity
          _ ≤ _ := by
            rw [sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ((quotient_window_card_le ha0 hxy).trans ?_) (sq_nonneg _)
            rw [add_div]
            have hb : (1 : ℝ) ≤ (B : ℝ) / a := (le_div_iff₀ haR).mpr (by simpa using haB)
            exact add_le_add le_rfl hb
      refine (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans_eq ?_
      ring
    _ = _ := by rw [mul_sum]

theorem b22_harmonic_bound {n : ℕ} (hn : 1 ≤ n) :
    (∑ a ∈ Ioc (cutoffL n) (cutoffB n), (lowMoebiusWeight (cutoffU n) a)^2 / (a : ℝ)) ≤
      5 * (logScale n)^2 := by
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hfloor {r : ℝ} (hr : r ≤ 1) : ⌊(n : ℝ)^r⌋₊ ≤ n := by
    have h : (⌊(n : ℝ)^r⌋₊ : ℝ) ≤ n := (Nat.floor_le (by positivity)).trans
      ((Real.rpow_le_rpow_of_exponent_le hnr hr).trans_eq (Real.rpow_one _))
    exact_mod_cast h
  have hU : cutoffU n ≤ n := hfloor (r := 1/16) (by norm_num)
  have hL : 1 ≤ cutoffL n := (Nat.one_le_floor_iff _).mpr (Real.one_le_rpow hnr (by norm_num))
  have hB : cutoffB n ≤ n := hfloor (r := 1/3) (by norm_num)
  have hU2 : cutoffU n ^ 2 ≤ cutoffL n := by
    unfold cutoffL
    apply (Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg n) _)).mpr
    push_cast
    calc
      _ ≤ ((n : ℝ)^(1/16 : ℝ))^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) 2
      _ = (n : ℝ)^(1/8 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hnr (by norm_num)
  exact short_moebius_harmonic_le hn hU hL hB hU2

end
end Conjectures.Goldbach.B22CoreWindowEnergy_aux

open Conjectures.Goldbach.B22CoreWindowEnergy_aux in
/-- The bound used for changing endpoints in the B22 long prime signal. -/
theorem Conjectures.Goldbach.B22CoreWindowEnergy {n x y : ℕ} (hn : 1 ≤ n)
    (hxy : x ≤ y) (hyn : y ≤ n) :
    (∑ m ∈ Ioc x y, (core n (cutoffU n) (cutoffL n) (cutoffB n) m)^2) ≤
      5 * ((y : ℝ) - x + cutoffB n) * (logScale n)^4 := by
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : (cutoffB n : ℝ) ≤ (n : ℝ) :=
    (Nat.floor_le (by positivity)).trans
      ((Real.rpow_le_rpow_of_exponent_le hnr (by norm_num : (1/3 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have hxyR : (x : ℝ) ≤ y := by exact_mod_cast hxy
  refine (core_window_bound (by exact_mod_cast hb) hxy hyn).trans ?_
  exact (mul_le_mul_of_nonneg_left (b22_harmonic_bound hn)
    (mul_nonneg (sq_nonneg _) (add_nonneg (sub_nonneg.mpr hxyR) (Nat.cast_nonneg _)))).trans_eq (by ring)
