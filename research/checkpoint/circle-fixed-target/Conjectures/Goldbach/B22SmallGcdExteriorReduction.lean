import Conjectures.Goldbach.B22LargeGcdArcSaving

open Finset MeasureTheory Filter
open GoldbachTransitionSquare GoldbachBandExponent
open Conjectures.Goldbach.B22ExtendedExteriorReduction_aux
open scoped Topology

namespace Conjectures.Goldbach.B22SmallGcdExteriorReduction_aux

noncomputable section

/-- Below the spectrum cutoff, two distinct short factors cannot both leave a
prime cofactor greater than the square root. Thus the coefficient square is
a sum of squares over the valid factorizations. -/
theorem core_coefficient_square (n U lo hi m : ℕ) (hm : 0 < m) (hmn : m ≤ n) :
    (core n U lo hi m)^2 = ∑ a ∈ m.divisors,
      if lo < a ∧ a ≤ hi ∧ U < m / a then
        (lowMoebiusWeight U a * largePrimeWeight n (m / a))^2 else 0 := by
  classical
  let T := m.divisors.filter (fun a =>
    (lo < a ∧ a ≤ hi ∧ U < m / a) ∧ (n.sqrt < m / a ∧ (m / a).Prime))
  let g (a : ℕ) := lowMoebiusWeight U a * largePrimeWeight n (m / a)
  have hsub : T ⊆ m.divisors.filter (fun a => lo < a ∧ a ≤ hi ∧ U < m / a) :=
    fun _ ha => mem_filter.mpr ⟨(mem_filter.mp ha).1, (mem_filter.mp ha).2.1⟩
  have hzero (a : ℕ) (ha : a ∈ m.divisors.filter (fun a => lo < a ∧ a ≤ hi ∧ U < m / a))
      (hnT : a ∉ T) : g a = 0 := by
    by_cases hb : n.sqrt < m / a
    · have hp : ¬ (m / a).Prime := fun hp =>
        hnT (mem_filter.mpr ⟨(mem_filter.mp ha).1, (mem_filter.mp ha).2, hb, hp⟩)
      simp [g, largePrimeWeight, primeWeight, hb, hp]
    · simp [g, largePrimeWeight, hb]
  have hs : (core n U lo hi m) = ∑ a ∈ T, g a := by
    exact (sum_subset hsub hzero).symm
  have hcard : T.card ≤ 1 := by
    rw [card_le_one_iff]
    intro a b ha hb
    obtain ⟨ha, _, hasqrt, hap⟩ := mem_filter.mp ha
    obtain ⟨hb, _, hbsqrt, hbp⟩ := mem_filter.mp hb
    exact unique_large_prime_cofactor hm hmn (Nat.dvd_of_mem_divisors ha)
      (Nat.dvd_of_mem_divisors hb) hap hbp hasqrt hbsqrt
  have hsum : (∑ a ∈ T, g a)^2 = ∑ a ∈ T, (g a)^2 := by
    rcases T.eq_empty_or_nonempty with h | ⟨a, ha⟩
    · simp [h]
    · have heq : T = {a} := eq_singleton_iff_unique_mem.mpr
        ⟨ha, fun _ hb => (card_le_one_iff.mp hcard) hb ha⟩
      simp [heq]
  rw [hs, hsum, ← sum_filter]
  exact sum_subset hsub (fun a ha hnT => by rw [hzero a ha hnT]; norm_num)

theorem large_prime_square_sum_le {n U X : ℕ} (hX : X ≤ n) :
    (∑ b ∈ Icc 1 X, if U < b then (largePrimeWeight n b)^2 else 0) ≤
      Real.log 4 * (X : ℝ) * logScale n := by
  have hL : 0 ≤ logScale n := by
    cases n with
    | zero => simp [logScale]
    | succ n => exact zero_le_one.trans (logScale_ge_one (Nat.succ_pos _))
  calc
    _ ≤ ∑ b ∈ Icc 1 X, if b.Prime then Real.log b * logScale n else 0 := by
      refine sum_le_sum fun b hb => ?_
      have hbn : b ≤ n := (mem_Icc.mp hb).2.trans hX
      have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (mem_Icc.mp hb).1
      have hl := Real.log_nonneg hb1
      have hbcast : (b : ℝ) ≤ n := by exact_mod_cast hbn
      have hlog : Real.log b ≤ logScale n := by
        unfold logScale
        linarith [Real.log_le_log (show (0 : ℝ) < b by linarith) hbcast]
      by_cases hp : b.Prime
      · by_cases hbU : U < b <;> by_cases hbS : n.sqrt < b <;>
          simp only [largePrimeWeight, primeWeight, hp, hbU, hbS, ite_true, ite_false] <;>
          first
          | simpa only [sq] using mul_le_mul_of_nonneg_left hlog hl
          | simpa only [zero_pow (show (2 : ℕ) ≠ 0 by decide)] using mul_nonneg hl hL
      · simp [hp, largePrimeWeight, primeWeight]
    _ = Chebyshev.theta (X : ℝ) * logScale n := by
      have hset : Ioc (0 : ℕ) X = Icc 1 X := by
        ext b
        simp only [mem_Ioc, mem_Icc]
        omega
      rw [Chebyshev.theta, Nat.floor_natCast, hset, sum_mul, sum_filter]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg _)) hL

set_option maxHeartbeats 800000 in
/-- Chebyshev supplies one logarithm for the prime cofactor. The remaining
energy is the harmonic square sum of the short Möbius coefficient. -/
theorem core_energy_le (n U lo hi : ℕ) (hhi : hi ≤ n) :
    (∑ m ∈ range (n+1), (core n U lo hi m)^2) ≤
      Real.log 4 * (n : ℝ) * logScale n *
        ∑ a ∈ Ioc lo hi, (lowMoebiusWeight U a)^2 / (a : ℝ) := by
  classical
  have hzero : core n U lo hi 0 = 0 := by simp [core, band]
  have hset : (range (n+1)).erase 0 = Icc 1 n := by
    ext m
    simp only [mem_erase, mem_range, mem_Icc]
    omega
  rw [← sum_erase_add _ _ (mem_range.mpr (Nat.succ_pos n)), hzero, zero_pow (by decide), add_zero, hset]
  calc
    _ = ∑ m ∈ Icc 1 n, ∑ a ∈ m.divisors, if lo < a ∧ a ≤ hi ∧ U < m / a then
        (lowMoebiusWeight U a * largePrimeWeight n (m / a))^2 else 0 :=
      sum_congr rfl fun m hm => core_coefficient_square n U lo hi m (mem_Icc.mp hm).1 (mem_Icc.mp hm).2
    _ = ∑ a ∈ Icc 1 n, ∑ b ∈ Icc 1 (n/a), if lo < a ∧ a ≤ hi ∧ U < b then
        (lowMoebiusWeight U a * largePrimeWeight n b)^2 else 0 :=
      finite_divisor_hyperbola n (fun a b => if lo < a ∧ a ≤ hi ∧ U < b then
        (lowMoebiusWeight U a * largePrimeWeight n b)^2 else 0)
    _ = ∑ a ∈ Ioc lo hi, (lowMoebiusWeight U a)^2 *
        ∑ b ∈ Icc 1 (n/a), if U < b then (largePrimeWeight n b)^2 else 0 := by
      have hband : (Icc 1 n).filter (fun a => lo < a ∧ a ≤ hi) = Ioc lo hi := by
        ext a
        simp only [mem_filter, mem_Icc, mem_Ioc]
        omega
      rw [← hband, sum_filter]
      refine sum_congr rfl fun a _ => ?_
      by_cases ha : lo < a ∧ a ≤ hi
      · rw [ite_eq_left ha, mul_sum]
        refine sum_congr rfl fun b _ => ?_
        by_cases hb : U < b
        · simp [ha.1, ha.2, hb, mul_pow]
        · simp [hb]
      · simp [← and_assoc, ha]
    _ ≤ ∑ a ∈ Ioc lo hi, Real.log 4 * (n : ℝ) * logScale n *
        ((lowMoebiusWeight U a)^2 / (a : ℝ)) := by
      refine sum_le_sum fun a ha => ?_
      have ha' : (0 : ℝ) < a := by exact_mod_cast
        (show 0 < a from (Nat.zero_le lo).trans_lt (mem_Ioc.mp ha).1)
      have hL : 0 ≤ logScale n := zero_le_one.trans (logScale_ge_one
        ((show 1 ≤ a from (Nat.zero_le lo).trans_lt (mem_Ioc.mp ha).1).trans
          ((mem_Ioc.mp ha).2.trans hhi)))
      have hdiv : ((n/a : ℕ) : ℝ) ≤ (n : ℝ) / a := (le_div_iff₀ ha').mpr (by
        exact_mod_cast Nat.div_mul_le_self n a)
      calc
        _ ≤ (lowMoebiusWeight U a)^2 * (Real.log 4 * ((n/a : ℕ) : ℝ) * logScale n) :=
          mul_le_mul_of_nonneg_left (large_prime_square_sum_le (U := U) (Nat.div_le_self n a))
            (sq_nonneg _)
        _ ≤ (lowMoebiusWeight U a)^2 * (Real.log 4 * ((n : ℝ)/a) * logScale n) := by
          gcongr
        _ = _ := by ring
    _ = _ := by rw [mul_sum]


theorem lowMoebiusWeight_eq_neg_shortSieve (U a : ℕ) (ha : 1 < a) :
    lowMoebiusWeight U a = -shortSieve U a := by
  let μ (d : ℕ) := (ArithmeticFunction.moebius d : ℝ)
  have hsum : (∑ d ∈ a.divisors, μ d) = 0 := by
    unfold μ
    exact_mod_cast (show (∑ d ∈ a.divisors, ArithmeticFunction.moebius d) = 0 by
      rw [← ArithmeticFunction.coe_mul_zeta_apply (f := ArithmeticFunction.moebius),
        ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply_ne (by omega)])
  have hset : a.divisors.filter (fun d => d ≤ U) = (Icc 1 U).filter (fun d => d ∣ a) := by
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 (by omega), h.2⟩, h.1.1⟩,
      fun h => ⟨⟨h.2, by omega⟩, h.1.2⟩⟩
  have h := sum_filter_add_sum_filter_not a.divisors (fun d => U < d) μ
  simp only [not_lt] at h
  rw [hsum, hset] at h
  apply eq_neg_iff_add_eq_zero.mpr
  change (∑ d ∈ a.divisors.filter (fun d => U < d), μ d) +
    (∑ d ∈ Icc 1 U, if d ∣ a then μ d else 0) = 0
  rw [← sum_filter]
  exact h

private theorem sum_range_succ_of_zero (u : ℕ → ℝ) (X : ℕ) (h0 : u 0 = 0) :
    (∑ a ∈ range (X+1), u a) = ∑ a ∈ Icc 1 X, u a := by
  have hset : (range (X+1)).erase 0 = Icc 1 X := by
    ext a
    simp only [mem_erase, mem_range, mem_Icc]
    omega
  rw [← sum_erase_add _ _ (mem_range.mpr (Nat.succ_pos X)), h0, add_zero, hset]

/-- An upper bound by C times the length for each initial segment gives an upper
bound by C times the harmonic sum for the reciprocal-weighted sum. -/
theorem reciprocal_weight_le {u : ℕ → ℝ} {C : ℝ} {B : ℕ} (h0 : u 0 = 0)
    (hprefix : ∀ X ≤ B, (∑ a ∈ Icc 1 X, u a) ≤ C * (X : ℝ)) :
    (∑ a ∈ Icc 1 B, u a / (a : ℝ)) ≤ C * (harmonic B : ℝ) := by
  let f (a : ℕ) := (a : ℝ)⁻¹
  let v (a : ℕ) := if a = 0 then 0 else C
  have hv (X : ℕ) : (∑ a ∈ range (X + 1), v a) = C * (X : ℝ) := by
    rw [sum_range_succ_of_zero v X (by simp [v])]
    calc
      _ = ∑ _a ∈ Icc 1 X, C := sum_congr rfl fun a ha => ite_eq_right (by
        have := (mem_Icc.mp ha).1
        omega)
      _ = _ := by simp [Nat.card_Icc, mul_comm]
  have hp (X : ℕ) (hX : X ≤ B) :
      (∑ a ∈ range (X + 1), u a) ≤ ∑ a ∈ range (X + 1), v a := by
    rw [sum_range_succ_of_zero u X h0, hv X]
    exact hprefix X hX
  by_cases hB : B = 0
  · simp [hB]
  have hB' : 1 < B + 1 := by omega
  have hleft := sum_Ico_by_parts f u hB'
  have hright := sum_Ico_by_parts f v hB'
  simp only [smul_eq_mul, Nat.add_sub_cancel, range_one, sum_singleton, h0, show v 0 = 0 by
    simp [v], mul_zero, sub_zero] at hleft hright
  have hle : (∑ a ∈ Ico 1 (B + 1), f a * u a) ≤
      ∑ a ∈ Ico 1 (B + 1), f a * v a := by
    rw [hleft, hright]
    apply sub_le_sub
    · exact mul_le_mul_of_nonneg_left (hp B le_rfl) (by positivity)
    · refine sum_le_sum fun a ha => ?_
      have ha1 := (mem_Ico.mp ha).1
      have ha' : (0 : ℝ) < a := by exact_mod_cast ha1
      have haStep : (a : ℝ) ≤ (a + 1 : ℕ) := by exact_mod_cast Nat.le_succ a
      have hf : f (a+1) - f a ≤ 0 := sub_nonpos.mpr (inv_anti₀ ha' haStep)
      exact mul_le_mul_of_nonpos_left (hp a (mem_Ico.mp ha).2.le) hf
  have hset : Ico (1 : ℕ) (B + 1) = Icc 1 B := by
    ext a
    simp only [mem_Ico, mem_Icc, Nat.lt_succ_iff]
  rw [hset] at hle
  refine (le_of_eq (sum_congr rfl fun a _ => by simp only [f, div_eq_mul_inv, mul_comm])).trans
    (hle.trans_eq ?_)
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  simp [f, v, (Nat.ne_of_gt (mem_Icc.mp ha).1), mul_comm]

theorem short_moebius_harmonic_le {n U lo hi : ℕ} (hn : 1 ≤ n)
    (hU : U ≤ n) (hlo : 1 ≤ lo) (hhi : hi ≤ n) (hcut : U^2 ≤ lo) :
    (∑ a ∈ Ioc lo hi, (lowMoebiusWeight U a)^2 / (a : ℝ)) ≤ 5 * (logScale n)^2 := by
  let u (a : ℕ) := if lo < a then (shortSieve U a)^2 else 0
  have hlogOfLe (X : ℕ) (hX : X ≤ n) : 1 + Real.log X ≤ logScale n := by
    cases X with
    | zero => simpa using logScale_ge_one hn
    | succ X =>
      have hXR : ((X + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hX
      have hx0 : (0 : ℝ) < (X + 1 : ℕ) := by positivity
      unfold logScale
      exact add_le_add_right (Real.log_le_log hx0 hXR) 1
  have hlog := hlogOfLe U hU
  have hpref (X : ℕ) (_hX : X ≤ hi) :
      (∑ a ∈ Icc 1 X, u a) ≤ (5 * logScale n) * (X : ℝ) := by
    by_cases hx : lo < X
    · have hU2 : (U : ℝ)^2 ≤ X := by exact_mod_cast hcut.trans hx.le
      have hL : 1 ≤ logScale n := logScale_ge_one hn
      calc
        _ ≤ ∑ a ∈ Icc 1 X, (shortSieve U a)^2 := by
          refine sum_le_sum fun a _ => ?_
          unfold u
          split_ifs
          · rfl
          · positivity
        _ ≤ _ := (shortSieve_l2 X U).trans (by
          nlinarith only [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg X),
            mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg X), hU2])
    · have hz : (∑ a ∈ Icc 1 X, u a) = 0 := sum_eq_zero fun a ha =>
        ite_eq_right (not_lt_of_ge ((mem_Icc.mp ha).2.trans (le_of_not_gt hx)))
      rw [hz]
      have := logScale_ge_one hn
      positivity
  have hsum : (∑ a ∈ Ioc lo hi, (lowMoebiusWeight U a)^2 / (a : ℝ)) =
      ∑ a ∈ Icc 1 hi, u a / (a : ℝ) := by
    have hset : (Icc 1 hi).filter (fun a => lo < a) = Ioc lo hi := by
      ext a
      simp only [mem_filter, mem_Icc, mem_Ioc]
      omega
    rw [← hset, sum_filter]
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : lo < a
    · simp [u, ha, lowMoebiusWeight_eq_neg_shortSieve U a (hlo.trans_lt ha)]
    · simp [u, ha]
  rw [hsum]
  calc
    _ ≤ (5 * logScale n) * (harmonic hi : ℝ) :=
      reciprocal_weight_le (B := hi) (by simp [u]) hpref
    _ ≤ (5 * logScale n) * logScale n := by
      have := logScale_ge_one hn
      exact mul_le_mul_of_nonneg_left ((harmonic_le_one_add_log hi).trans (hlogOfLe hi hhi))
        (by positivity)
    _ = _ := by ring


theorem wide_subset (n H : ℕ) {a b : ℕ} (hab : a ≤ b) :
    wide n a H ⊆ wide n b H := by
  rintro t ⟨q, j, hq, hqa, hj, hcop, hdist⟩
  exact ⟨q, j, hq, hqa.trans hab, hj, hcop, hdist⟩

theorem shell_pair_bound_on (n H hi lo : ℕ) (hn : 0 < n) (hlo : 1 ≤ lo)
    (w : ℕ → ℝ) {s : Set ℝ} (hs : MeasurableSet s) (hsub : s ⊆ wide n hi H \ wide n lo H) :
    ‖pairIntegral s n w w‖ ≤
      2 * ((H : ℝ) / (((lo+1 : ℕ) : ℝ)*n)) *
        ((Real.pi * (n+1 : ℕ) + (hi : ℝ)^2) * ∑ k ∈ range (n+1), (w k)^2) := by
  let t := Set.Ioc (0 : ℝ) 1 ∩ s
  let c := fun k => (w k : ℂ)
  have ht : MeasurableSet t := measurableSet_Ioc.inter hs
  have hunit : t ⊆ Set.Icc 0 1 := fun _ hx => ⟨hx.1.1.le, hx.1.2⟩
  have hcover (x : ℝ) (hx : x ∈ t) :=
    GoldbachB22Band.denominator_shell_cover n H hi lo hn hlo (x := x) (hsub hx.2)
  have he := GoldbachB22Band.window_energy (n+1) hi c
    (r := (H : ℝ) / (((lo+1 : ℕ) : ℝ)*n)) (by positivity) t ht hunit hcover
  have hnorm (x : ℝ) :
      ‖fourierSum n w x * fourierSum n w x * GoldbachTransitionSquare.phase (-(n:ℝ)*x)‖ =
        ‖GoldbachB22Band.spectrum (n+1) c x‖^2 := by
    rw [norm_mul, norm_mul, GoldbachTransitionSquare.norm_phase, mul_one, sq]
    rfl
  change ‖intervalIntegral (s.indicator _) 0 1 volume‖ ≤ _
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator hs]
  calc
    _ ≤ ∫ x in t, ‖fourierSum n w x * fourierSum n w x *
        GoldbachTransitionSquare.phase (-(n:ℝ)*x)‖ := norm_integral_le_integral_norm _
    _ = ∫ x in t, ‖GoldbachB22Band.spectrum (n+1) c x‖^2 := by simp_rw [hnorm]
    _ ≤ _ := by simpa only [c, Complex.norm_real, Real.norm_eq_abs, sq_abs] using he

/-- The integrated large-sieve budget for a denominator band also controls
every measurable restriction of the band. -/
theorem denominator_shell_bound_on (n H lo hi : ℕ) (hn : 0 < n) (hlo : 1 ≤ lo)
    (horder : lo ≤ hi) (w : ℕ → ℝ) {s : Set ℝ} (hs : MeasurableSet s)
    (hsub : s ⊆ wide n hi H \ wide n lo H) :
    ‖pairIntegral s n w w‖ ≤
      2 * ((H : ℝ) / n) * (∑ k ∈ range (n+1), (w k)^2) *
        (2 * (Real.pi * (n+1 : ℕ)) / lo + 4 * (2 * (hi : ℝ) - lo)) := by
  let E := ∑ k ∈ range (n+1), (w k)^2
  let A := Real.pi * (n+1 : ℕ)
  let K := 2 * ((H : ℝ) / n) * E
  let part (i : ℕ) := s ∩ wide n i H
  let shell (i j : ℕ) := pairIntegral (part j \ part i) n w w
  have meas (i : ℕ) : MeasurableSet (part i) := hs.inter (wide_measurable ..)
  have hm {a b : ℕ} (hab : a ≤ b) : part a ⊆ part b :=
    fun _ ht => ⟨ht.1, wide_subset n H hab ht.2⟩
  have ht : part hi \ part lo = s := by
    ext t
    exact ⟨fun ht => ht.1.1, fun ht =>
      ⟨⟨ht, (hsub ht).1⟩, fun ht' => (hsub ht).2 ht'.2⟩⟩
  have hE : 0 ≤ E := sum_nonneg fun _ _ => sq_nonneg _
  have hA : 0 ≤ A := by positivity
  have hK : 0 ≤ K := by positivity
  rw [← ht]
  apply dyadic_shell_bound shell A K hA hK _ _ hlo horder
  · intro a b c hab hbc
    exact pairIntegral_diff_split n w (meas a) (meas b) (meas c) (hm hab) (hm hbc)
  · intro a b ha
    have har : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have ha' : (a : ℝ) ≤ (a+1 : ℕ) := by exact_mod_cast Nat.le_succ a
    have hden : (H : ℝ) / (((a + 1 : ℕ) : ℝ) * n) ≤ (H : ℝ) / ((a : ℝ) * n) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos har hnr)
        (mul_le_mul_of_nonneg_right ha' hnr.le)
    calc
      _ ≤ 2 * ((H : ℝ) / (((a + 1 : ℕ) : ℝ) * n)) * ((A + (b : ℝ)^2) * E) :=
        shell_pair_bound_on n H b a hn ha w ((meas b).diff (meas a)) (fun _ ht' =>
          ⟨ht'.1.2, fun h => ht'.2 ⟨ht'.1.1, h⟩⟩)
      _ ≤ 2 * ((H : ℝ) / ((a : ℝ) * n)) * ((A + (b : ℝ)^2) * E) := by gcongr
      _ = K * (A / a + (b : ℝ)^2 / a) := by
        dsimp only [K]
        field_simp [har.ne', hnr.ne']


private theorem floor_rpow_le_self {n : ℕ} {e : ℝ} (hn : 1 ≤ n) (he : e ≤ 1) :
    ⌊(n : ℝ)^e⌋₊ ≤ n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h := (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) e)).trans
    ((Real.rpow_le_rpow_of_exponent_le hn' he).trans_eq (Real.rpow_one _))
  exact_mod_cast h

theorem b22_core_energy_le {n : ℕ} (hn : 1 ≤ n) :
    (∑ m ∈ range (n+1), (core n (cutoffU n) (cutoffL n) (cutoffB n) m)^2) ≤
      5 * Real.log 4 * (n : ℝ) * (logScale n)^3 := by
  have hu : cutoffU n ≤ n := floor_rpow_le_self hn (by norm_num)
  have hb : cutoffB n ≤ n := floor_rpow_le_self hn (by norm_num)
  have hlo : 1 ≤ cutoffL n := (Nat.one_le_floor_iff _).mpr
    (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num))
  have hU2 : cutoffU n ^ 2 ≤ cutoffL n := by
    apply (Nat.le_floor_iff (by positivity)).mpr
    push_cast
    calc
      _ ≤ ((n : ℝ)^(1/16 : ℝ))^2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) 2
      _ = (n : ℝ)^(1/8 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)
  have hL : 0 ≤ logScale n := zero_le_one.trans (logScale_ge_one hn)
  calc
    _ ≤ Real.log 4 * (n : ℝ) * logScale n *
        (∑ a ∈ Ioc (cutoffL n) (cutoffB n), (lowMoebiusWeight (cutoffU n) a)^2 / (a : ℝ)) :=
      core_energy_le n (cutoffU n) (cutoffL n) (cutoffB n) hb
    _ ≤ Real.log 4 * (n : ℝ) * logScale n * (5 * (logScale n)^2) :=
      mul_le_mul_of_nonneg_left (short_moebius_harmonic_le hn hu hlo hb hU2) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 2048 in
/-- The prime powers and primes up to the square root have power-saving
energy, uniformly over the lower cutoffs. -/
theorem full_sub_core_power_energy :
    ∃ K : ℝ, 0 < K ∧ ∀ (n U lo hi : ℕ), 1 ≤ n → (hi : ℝ) ≤ (n : ℝ)^(1/3 : ℝ) →
      (∑ m ∈ range (n+1), (full n U lo hi m - core n U lo hi m)^2) ≤
        K * (n : ℝ)^(113/128 : ℝ) := by
  obtain ⟨C, hC, hdiv⟩ := TypeTwoDiagonal.fine_divisor_envelope
  let D := max C 128
  have hD : 1 ≤ D := by dsimp [D]; linarith [le_max_right C (128 : ℝ)]
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  refine ⟨8 * D^6, by positivity, fun n U lo hi hn hhi => ?_⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let X := (n : ℝ)^(1/128 : ℝ)
  have hX : 1 ≤ X := Real.one_le_rpow hn' (by norm_num)
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  have hpow (j : ℕ) : X^j = (n : ℝ)^((j : ℝ)/128) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    congr 1
    ring
  have hl0 : 0 ≤ Real.log n := Real.log_nonneg hn'
  have hl : Real.log n ≤ D * X := by
    calc
      _ ≤ X / (1/128 : ℝ) := Real.log_le_rpow_div (Nat.cast_nonneg n) (by norm_num)
      _ = 128 * X := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) hX0.le
  have hhi' : (hi : ℝ) ≤ X^43 := by
    rw [hpow]
    exact hhi.trans (Real.rpow_le_rpow_of_exponent_le hn' (by norm_num))
  have hsqrt : (n.sqrt : ℝ) ≤ X^64 := by
    rw [hpow]
    exact (Real.nat_sqrt_le_real_sqrt (a := n)).trans_eq (by rw [Real.sqrt_eq_rpow]; norm_num)
  have hroot : Real.sqrt n = X^64 := by rw [hpow, Real.sqrt_eq_rpow]; norm_num
  have hT (m : ℕ) (hm : m ≤ n) : (m.divisors.card : ℝ) ≤ D * X := by
    refine (hdiv n m hm).trans (mul_le_mul (le_max_left ..) ?_ (by positivity) hD0.le)
    exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
  have hA : (D * X)^2 * Real.log n ≤ D^3 * X^3 := by
    calc
      _ ≤ (D * X)^2 * (D * X) := mul_le_mul_of_nonneg_left hl (sq_nonneg _)
      _ = _ := by ring
  have hstop : (hi : ℝ) * (n.sqrt : ℝ) + 1 ≤ 2 * X^107 := by
    calc
      _ ≤ X^43 * X^64 + 1 := by gcongr
      _ ≤ X^107 + X^107 := by
        rw [← pow_add]
        exact add_le_add le_rfl (one_le_pow₀ hX)
      _ = _ := by ring
  have hfirst : ((D * X)^2 * Real.log n) *
      ((D * X) * ((hi : ℝ) * (2 * Real.sqrt n * Real.log n))) ≤ 2 * D^6 * X^113 := by
    calc
      _ ≤ (D^3 * X^3) * ((D * X) * (X^43 * (2 * X^64 * (D * X)))) := by
        rw [hroot]
        gcongr
      _ = 2 * D^5 * X^112 := by ring
      _ ≤ _ := mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD (by decide)) (by norm_num))
        (pow_le_pow_right₀ hX (by decide)) (by positivity) (by positivity)
  have hsecond : ((hi : ℝ) * (n.sqrt : ℝ) + 1) * ((D * X)^2 * Real.log n)^2 ≤
      2 * D^6 * X^113 := by
    calc
      _ ≤ (2 * X^107) * (D^3 * X^3)^2 := by gcongr
      _ = _ := by ring
  have hb := full_sub_core_energy n U lo hi hn (T := D * X) (by positivity) hT
  push_cast at hb
  calc
    _ ≤ _ := hb
    _ ≤ 2 * (2 * D^6 * X^113 + 2 * D^6 * X^113) :=
      mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) (by norm_num)
    _ = _ := by rw [show X^113 = (n : ℝ)^(113/128 : ℝ) by exact_mod_cast hpow 113]; ring

theorem b22_weight_log_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (∑ m ∈ range (n+1), (weight n m)^2) ≤ C * (n : ℝ) * (logScale n)^3 := by
  obtain ⟨K, hK, herror⟩ := full_sub_core_power_energy
  refine ⟨10 * Real.log 4 + 2 * K, by positivity, fun n hn => ?_⟩
  let v := core n (cutoffU n) (cutoffL n) (cutoffB n)
  have hdiff : (∑ m ∈ range (n+1), (weight n m - v m)^2) ≤ K * (n : ℝ) := by
    refine (herror n (cutoffU n) (cutoffL n) (cutoffB n) hn (Nat.floor_le (by positivity))).trans ?_
    apply mul_le_mul_of_nonneg_left _ hK.le
    exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (show (113/128 : ℝ) ≤ 1 by
      norm_num)).trans_eq (Real.rpow_one _)
  have hL : 1 ≤ (logScale n)^3 := one_le_pow₀ (logScale_ge_one hn)
  calc
    _ ≤ ∑ m ∈ range (n+1), 2 * ((v m)^2 + (weight n m - v m)^2) := by
      refine sum_le_sum fun m _ => ?_
      nlinarith only [sq_nonneg (2 * v m - weight n m)]
    _ = 2 * ((∑ m ∈ range (n+1), (v m)^2) +
        ∑ m ∈ range (n+1), (weight n m - v m)^2) := by rw [← mul_sum, sum_add_distrib]
    _ ≤ 2 * (5 * Real.log 4 * (n : ℝ) * (logScale n)^3 +
        K * (n : ℝ) * (logScale n)^3) := by
      apply mul_le_mul_of_nonneg_left (add_le_add (b22_core_energy_le hn) ?_) (by norm_num)
      exact hdiff.trans (le_mul_of_one_le_right (by positivity) hL)
    _ = _ := by ring

/-- The coefficient truncation only removes terms from the energy. -/
theorem b22_interior_log_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (∑ m ∈ range (n+1), (interiorWeight n m)^2) ≤ C * (n : ℝ) * (logScale n)^3 := by
  obtain ⟨C, hC, h⟩ := b22_weight_log_energy
  refine ⟨C, hC, fun n hn => (sum_le_sum (fun m _ => ?_)).trans (h n hn)⟩
  unfold interiorWeight
  split_ifs <;> first | exact le_rfl | simpa using sq_nonneg (weight n m)

/-- Enlarge the denominator cutoff at the original height by two powers of
the logarithmic scale. -/
def refinedDenom (n : ℕ) : ℕ :=
  max (ceilingDenom n) ⌊(n : ℝ) / ((height n : ℝ) * (logScale n)^4)⌋₊

theorem extendedDenom_le_refined {n : ℕ} (hn : 2 ≤ n) :
    extendedDenom n ≤ refinedDenom n := by
  have hH : (0 : ℝ) < height n := by exact_mod_cast height_pos hn
  have hL := logScale_ge_one (show 1 ≤ n by omega)
  unfold extendedDenom refinedDenom
  refine max_le_max le_rfl (Nat.floor_mono ?_)
  apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by decide)) hH.le

theorem ceiling_ge_one {n : ℕ} (hn : 1 ≤ n) : 1 ≤ ceilingDenom n := by
  have hc : 1 ≤ cutoffB n := (Nat.one_le_floor_iff _).mpr
    (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num))
  exact hc.trans (le_max_left ..)

private theorem ceilingDenom_bounds {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ)^(5/12 : ℝ) / 2 ≤ (ceilingDenom n : ℝ) ∧
      (ceilingDenom n : ℝ) ≤ (n : ℝ)^(5/12 : ℝ) := by
  have hone : (1 : ℝ) ≤ ceilingDenom n := by exact_mod_cast ceiling_ge_one hn
  have hfloor : (⌊(n : ℝ)^(5/12 : ℝ)⌋₊ : ℝ) ≤ ceilingDenom n := by
    exact_mod_cast le_max_right (cutoffB n) ⌊(n : ℝ)^(5/12 : ℝ)⌋₊
  refine ⟨by linarith [Nat.lt_floor_add_one ((n : ℝ)^(5/12 : ℝ))], ?_⟩
  unfold ceilingDenom
  rw [Nat.cast_max]
  apply max_le _ (Nat.floor_le (by positivity))
  exact (Nat.floor_le (by positivity)).trans
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num))

theorem ceiling_height_bounds {n : ℕ} (hn : 2 ≤ n) :
    (height n : ℝ) / (ceilingDenom n : ℝ) ≤
        8192 * (n : ℝ)^(-(1/12 : ℝ)) * (logScale n)^2 ∧
      (height n : ℝ) / n * (ceilingDenom n : ℝ) ≤
        4096 * (n : ℝ)^(-(1/12 : ℝ)) * (logScale n)^2 := by
  have hn1 : 1 ≤ n := by omega
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnp : (0 : ℝ) < n := zero_lt_one.trans_le hn'
  obtain ⟨hlower, hupper⟩ := ceilingDenom_bounds hn1
  have hheight := height_bound hn
  constructor
  · calc
      _ ≤ (4096 * (n : ℝ)^(1/3 : ℝ) * (logScale n)^2) / ((n : ℝ)^(5/12 : ℝ) / 2) :=
        div_le_div₀ (by positivity) hheight (by positivity) hlower
      _ = 8192 * ((n : ℝ)^(1/3 : ℝ) / (n : ℝ)^(5/12 : ℝ)) * (logScale n)^2 := by ring
      _ = _ := by rw [← Real.rpow_sub hnp]; norm_num
  · calc
      _ ≤ (4096 * (n : ℝ)^(1/3 : ℝ) * (logScale n)^2) / n * (n : ℝ)^(5/12 : ℝ) := by
        gcongr
      _ = 4096 * ((n : ℝ)^((1/3 : ℝ) + 5/12) / (n : ℝ)^((1 : ℝ))) * (logScale n)^2 := by
        rw [Real.rpow_add hnp, Real.rpow_one]
        ring
      _ ≤ _ := by
        rw [← Real.rpow_sub hnp]
        gcongr
        norm_num

theorem refinedDenom_budget {n : ℕ} (hn : 2 ≤ n) :
    (height n : ℝ) / n * (refinedDenom n : ℝ) ≤
      (height n : ℝ) / n * (ceilingDenom n : ℝ) + 1 / (logScale n)^4 := by
  let x := (n : ℝ) / ((height n : ℝ) * (logScale n)^4)
  have hH : (0 : ℝ) < height n := by exact_mod_cast height_pos hn
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hL : 0 < logScale n := zero_lt_one.trans_le (logScale_ge_one (by omega))
  have hx : 0 ≤ x := by positivity
  have hD : (refinedDenom n : ℝ) ≤ (ceilingDenom n : ℝ) + x := by
    change ((max (ceilingDenom n) ⌊x⌋₊ : ℕ) : ℝ) ≤ _
    rw [Nat.cast_max]
    exact max_le (le_add_of_nonneg_right hx)
      ((Nat.floor_le hx).trans (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  calc
    _ ≤ (height n : ℝ) / n * ((ceilingDenom n : ℝ) + x) := by gcongr
    _ = _ := by
      dsimp only [x]
      field_simp [hH.ne', hnr.ne', hL.ne']

private theorem logScale_grows : Tendsto logScale atTop atTop :=
  tendsto_atTop_mono (fun n => show Real.log (n : ℝ) ≤ 1 + Real.log n by linarith)
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem inv_logScale_tendsto : Tendsto (fun n : ℕ => (logScale n)⁻¹) atTop (𝓝 0) :=
  logScale_grows.inv_tendsto_atTop

theorem logScale_pow_mul_neg_rpow_tendsto (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => (logScale n)^k * (n : ℝ)^(-a)) atTop (𝓝 0) := by
  let τ : ℝ := a / (2 * ((k : ℝ) + 1))
  have hτ : 0 < τ := by positivity
  have hexp : (k : ℝ) * τ ≤ a / 2 := by
    dsimp [τ]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  let K : ℝ := (1 + 1/τ)^k
  have hl : Tendsto (fun n : ℕ => (n : ℝ)^(-(a / 2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (half_pos ha)).comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n : ℕ => K * (n : ℝ)^(-(a / 2))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := K)).mul hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hL := logScale_ge_one hn
    exact mul_nonneg (pow_nonneg (zero_le_one.trans hL) _) (Real.rpow_nonneg (by positivity) _)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hnp := zero_lt_one.trans_le hnr
    have hL := logScale_ge_one hn
    have hL' : logScale n ≤ (1 + 1/τ) * (n : ℝ)^τ := by
      have h1 := Real.one_le_rpow hnr hτ.le
      have hlog := Real.log_le_rpow_div (x := (n : ℝ)) hnp.le hτ
      unfold logScale
      linarith only [h1, hlog, show (1 + 1/τ) * (n : ℝ)^τ =
        (n : ℝ)^τ + (n : ℝ)^τ / τ by ring]
    calc
      _ ≤ ((1 + 1/τ) * (n : ℝ)^τ)^k * (n : ℝ)^(-a) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hL) hL' k) (by positivity)
      _ = K * (n : ℝ)^(τ * (k : ℝ) - a) := by
        have hp : ((n : ℝ)^τ)^k = (n : ℝ)^(τ * (k : ℝ)) := by
          rw [Real.rpow_mul hnp.le, Real.rpow_natCast]
        rw [mul_pow, hp, mul_assoc, ← Real.rpow_add hnp, sub_eq_add_neg]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hnr (by linarith)) (by positivity)

set_option maxHeartbeats 800000 in
/-- A uniform bound for the exact truncated B22 weight on every measurable
subset of the enlarged band. -/
theorem refined_band_bound {n : ℕ} (hn : 2 ≤ n) {C : ℝ} (hC : 0 < C)
    (hE : (∑ m ∈ range (n+1), (interiorWeight n m)^2) ≤ C * (n : ℝ) * (logScale n)^3)
    {s : Set ℝ} (hs : MeasurableSet s)
    (hsub : s ⊆ wide n (refinedDenom n) (height n) \ wide n (ceilingDenom n) (height n)) :
    ‖pairIntegral s n (interiorWeight n) (interiorWeight n)‖ ≤ (n : ℝ) *
      (C * (327680 * (logScale n)^5 * (n : ℝ)^(-(1/12 : ℝ)) + 16 / logScale n)) := by
  let B := ceilingDenom n
  let D := refinedDenom n
  let L := logScale n
  let E := ∑ m ∈ range (n+1), (interiorWeight n m)^2
  have hn1 : 1 ≤ n := by omega
  have hBp : (0 : ℝ) < B := by exact_mod_cast (show 0 < B from ceiling_ge_one hn1)
  have hBD : B ≤ D := le_max_left ..
  have hBD' : (B : ℝ) ≤ D := by exact_mod_cast hBD
  have hnp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hL : 0 < L := zero_lt_one.trans_le (logScale_ge_one hn1)
  have inner := denominator_shell_bound_on n (height n) B D (by omega) (ceiling_ge_one hn1)
    hBD (interiorWeight n) hs hsub
  obtain ⟨hHB, hHBN⟩ := ceiling_height_bounds hn
  have hcap := (refinedDenom_budget hn).trans (add_le_add hHBN le_rfl)
  have hpi : Real.pi * (n + 1 : ℕ) ≤ 8 * (n : ℝ) := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr Real.pi_lt_four.le) (show 0 ≤ (n : ℝ) + 1 by positivity)]
  have hs' : 0 ≤ 2 * (Real.pi * (n + 1 : ℕ)) / B + 4 * (2 * (D : ℝ) - B) := by
    exact add_nonneg (by positivity) (mul_nonneg (by norm_num)
      (by linarith [Nat.cast_nonneg D (α := ℝ)]))
  calc
    _ ≤ 2 * ((height n : ℝ) / n) * E *
        (2 * (Real.pi * (n + 1 : ℕ)) / B + 4 * (2 * (D : ℝ) - B)) := inner
    _ ≤ 2 * ((height n : ℝ) / n) * (C * (n : ℝ) * L^3) *
        (16 * (n : ℝ) / B + 8 * (D : ℝ)) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hE (by positivity)) _ hs' (by positivity)
      apply add_le_add
      · apply div_le_div_of_nonneg_right _ hBp.le
        linarith only [hpi]
      · linarith [Nat.cast_nonneg B (α := ℝ)]
    _ = (n : ℝ) * (C * (32 * L^3 * ((height n : ℝ) / B) +
        16 * L^3 * ((height n : ℝ) / n * D))) := by field_simp [hBp.ne', hnp.ne']; ring
    _ ≤ (n : ℝ) * (C * (32 * L^3 * (8192 * (n : ℝ)^(-(1/12 : ℝ)) * L^2) +
        16 * L^3 * (4096 * (n : ℝ)^(-(1/12 : ℝ)) * L^2 + 1 / L^4))) := by
      gcongr
    _ = _ := by
      change _ = (n : ℝ) * (C * (327680 * L^5 * (n : ℝ)^(-(1/12 : ℝ)) + 16 / L))
      field_simp [hL.ne']
      ring

theorem refined_band_eventually_small (e : ℝ) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ s : Set ℝ, MeasurableSet s →
      s ⊆ wide n (refinedDenom n) (height n) \ wide n (ceilingDenom n) (height n) →
      ‖pairIntegral s n (interiorWeight n) (interiorWeight n)‖ ≤ e * (n : ℝ) := by
  obtain ⟨C, hC, hE⟩ := b22_interior_log_energy
  have hlim : Tendsto (fun n : ℕ =>
      C * (327680 * ((logScale n)^5 * (n : ℝ)^(-(1/12 : ℝ))) + 16 * (logScale n)⁻¹)) atTop
      (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (tendsto_const_nhds (x := C)).mul
      (((tendsto_const_nhds (x := (327680 : ℝ))).mul
        (logScale_pow_mul_neg_rpow_tendsto 5 (by norm_num : (0 : ℝ) < 1/12))).add
        ((tendsto_const_nhds (x := (16 : ℝ))).mul inv_logScale_tendsto))
  filter_upwards [eventually_ge_atTop 2, hlim.eventually_lt_const he] with n hn hsmall
  intro s hs hsub
  refine (refined_band_bound hn hC (hE n (by omega)) hs hsub).trans ?_
  rw [mul_comm e]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  simpa only [← mul_assoc, div_eq_mul_inv] using hsmall.le

open Conjectures.Goldbach.B22LargeGcdArcSaving_aux

/-- Keep the original small-common-divisor mask and remove its portion
covered at the improved cutoff. -/
def terminalSmallGcdMask (n : ℕ) : Set ℝ :=
  (exterior n \ largeGcdArcs n) \ wide n (refinedDenom n) (height n)

def terminalSmallGcdValue (n : ℕ) : ℂ :=
  pairIntegral (terminalSmallGcdMask n) n (interiorWeight n) (interiorWeight n)

def removedSmallGcdBand (n : ℕ) : Set ℝ :=
  (exterior n \ largeGcdArcs n) ∩ wide n (refinedDenom n) (height n)

theorem smallGcdValue_split (n : ℕ) :
    smallGcdValue n =
      pairIntegral (removedSmallGcdBand n) n (interiorWeight n) (interiorWeight n) +
      terminalSmallGcdValue n := by
  let s := exterior n \ largeGcdArcs n
  have hs : MeasurableSet s := (wide_measurable ..).compl.diff (largeGcdArcs_measurable n)
  have hb : MeasurableSet (removedSmallGcdBand n) := hs.inter (wide_measurable ..)
  have hrest : s \ removedSmallGcdBand n = terminalSmallGcdMask n := by
    ext t
    simp only [removedSmallGcdBand, terminalSmallGcdMask, s, Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  simpa only [Set.sdiff_empty, hrest, terminalSmallGcdValue, s, smallGcdValue] using
    pairIntegral_diff_split n (interiorWeight n) (A := ∅) MeasurableSet.empty hb hs
      (Set.empty_subset _) Set.inter_subset_left

theorem smallGcd_iff_terminal :
    smallEven smallGcdValue ↔ smallEven terminalSmallGcdValue := by
  have herror (e : ℝ) (he : 0 < e) :
      ∀ᶠ n : ℕ in atTop, ‖smallGcdValue n - terminalSmallGcdValue n‖ ≤ e * (n : ℝ) := by
    filter_upwards [refined_band_eventually_small e he] with n hn
    rw [smallGcdValue_split, add_sub_cancel_right]
    apply hn (removedSmallGcdBand n)
    · exact ((wide_measurable ..).compl.diff (largeGcdArcs_measurable n)).inter (wide_measurable ..)
    · intro t ht
      exact ⟨ht.2, fun hw => ht.1.1 (wide_subset n (height n) (le_max_left ..) hw)⟩
  exact ⟨smallEven_transfer (fun e he => (herror e he).mono (fun n hn => by rwa [norm_sub_rev])),
    smallEven_transfer herror⟩

theorem terminal_angle_has_small_gcd_fraction {n : ℕ} (hn : 2 ≤ n) {t : ℝ}
    (htunit : t ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ terminalSmallGcdMask n) :
    ∃ q a : ℕ, refinedDenom n < q ∧ q ≤ dirichletDenom n ∧ a ≤ q ∧ a.Coprime q ∧
      |t-(a : ℝ)/q| ≤ cellRadius n (height n) q ∧
      (q.gcd n : ℝ) ≤ (n : ℝ)^(1/24 : ℝ) := by
  obtain ⟨q, a, hlo, hhi, ha, hcop, hdist, hgcd⟩ :=
    retained_angle_has_small_gcd_fraction hn htunit ht.1
  refine ⟨q, a, ?_, hhi, ha, hcop, hdist, hgcd⟩
  by_contra! hq
  exact ht.2 ⟨q, a, by omega, hq, ha, hcop, hdist⟩

theorem refinedDenom_eventually :
    ∀ᶠ n : ℕ in atTop,
      refinedDenom n = ⌊(n : ℝ) / ((height n : ℝ) * (logScale n)^4)⌋₊ ∧
      extendedDenom n < refinedDenom n ∧ refinedDenom n < dirichletDenom n := by
  have hlim : Tendsto (fun n : ℕ => 4096 * ((logScale n)^6 * (n : ℝ)^(-(1/12 : ℝ))))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (4096 : ℝ))).mul
      (logScale_pow_mul_neg_rpow_tendsto 6 (by norm_num : (0 : ℝ) < 1/12))
  filter_upwards [eventually_ge_atTop 2, logScale_grows.eventually_ge_atTop 2,
    hlim.eventually_lt_const (show (0 : ℝ) < 1/4 by norm_num)] with n hn hL hsmall
  let H : ℝ := height n
  let L := logScale n
  let x := (n : ℝ) / (H * L^4)
  have hH : 0 < H := by dsimp [H]; exact_mod_cast height_pos hn
  have hL0 : 0 < L := by linarith
  have hnp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hx : 0 < x := by positivity
  have hB : (1 : ℝ) ≤ ceilingDenom n := by exact_mod_cast ceiling_ge_one (by omega : 1 ≤ n)
  have hBbudget : H / n * (ceilingDenom n : ℝ) * L^4 < 1/4 := by
    refine (mul_le_mul_of_nonneg_right (ceiling_height_bounds hn).2 (by positivity : 0 ≤ L^4)).trans_lt ?_
    convert hsmall using 1
    change 4096 * (n : ℝ)^(-(1/12 : ℝ)) * L^2 * L^4 = 4096 * (L^6 * (n : ℝ)^(-(1/12 : ℝ)))
    ring
  have hBquarter : (ceilingDenom n : ℝ) < x / 4 := by
    apply (mul_lt_mul_iff_right₀ (show 0 < H / n * L^4 by positivity)).mp
    calc
      _ = H / n * (ceilingDenom n : ℝ) * L^4 := by ring
      _ < 1/4 := hBbudget
      _ = _ := by dsimp only [x]; field_simp [hH.ne', hL0.ne', hnp.ne']
  have hxhalf : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one x]
  have hnew : refinedDenom n = ⌊x⌋₊ := by
    unfold refinedDenom
    apply max_eq_right
    exact_mod_cast hBquarter.le.trans (by linarith : x / 4 ≤ (⌊x⌋₊ : ℝ))
  have hL2 : (4 : ℝ) ≤ L^2 := by nlinarith only [sq_nonneg (L - 2), hL]
  have hold : (extendedDenom n : ℝ) ≤ x / 4 := by
    unfold extendedDenom
    rw [Nat.cast_max]
    refine max_le hBquarter.le ((Nat.floor_le (by positivity)).trans ?_)
    calc
      (n : ℝ) / (H * L^6) = x / L^2 := by dsimp only [x]; field_simp [hH.ne', hL0.ne']
      _ ≤ x / 4 := div_le_div_of_nonneg_left hx.le (by norm_num) hL2
  refine ⟨hnew, ?_, ?_⟩
  · rw [hnew]
    exact_mod_cast hold.trans_lt ((show x / 4 < x / 2 by linarith).trans_le hxhalf)
  · rw [hnew]
    have hL4 : (1 : ℝ) < L^4 := by nlinarith only [sq_nonneg (L^2 - 4), hL2]
    have hdir : (n : ℝ) / H ≤ (dirichletDenom n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈(n : ℝ) / H⌉₊)
    have hxdir : x < (n : ℝ) / H := by
      dsimp [x]
      exact div_lt_div_of_pos_left hnp hH (by simpa using mul_lt_mul_of_pos_left hL4 hH)
    exact_mod_cast (Nat.floor_le hx.le).trans_lt (hxdir.trans_le hdir)

end
end Conjectures.Goldbach.B22SmallGcdExteriorReduction_aux

open Conjectures.Goldbach.B22LargeGcdArcSaving_aux in
open Conjectures.Goldbach.B22SmallGcdExteriorReduction_aux in
set_option maxHeartbeats 1200000 in
theorem Conjectures.Goldbach.B22SmallGcdExteriorReduction_aux.frozen_iff_terminal :
    (let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
    let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t))
    let Q := fun n : ℕ => (Nat.log 2 (n+2))^2
    let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊
    let H := fun n : ℕ => 256 * Q₁ n * Q n
    let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}
    let Λ := ArithmeticFunction.vonMangoldt
    let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ)
    let U := fun n : ℕ => ⌊(n:ℝ)^(1/16:ℝ)⌋₊
    let B₁ := fun n : ℕ => ⌊(n:ℝ)^(1/4:ℝ)⌋₊
    let B₂ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊
    let τ₂ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => B₁ n < a ∧ a ≤ B₂ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a)
    let Jdeep := fun (n : ℕ) (u v : ℕ → ℝ) => intervalIntegral (fun t => (wideArcs n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n:ℝ)*x)) t) (0:ℝ) 1 MeasureTheory.volume
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → ‖Jdeep n (τ₂ n) (τ₂ n)‖ ≤ e * (n : ℝ)) ↔ smallEven terminalSmallGcdValue :=
  frozen_iff_smallGcd.trans smallGcd_iff_terminal

open Conjectures.Goldbach.B22LargeGcdArcSaving_aux in
open Conjectures.Goldbach.B22SmallGcdExteriorReduction_aux in
/-- The frozen B22 estimate reduces exactly to the signed terminal small
common divisor integral, with the original weights and phase. -/
theorem Conjectures.Goldbach.B22SmallGcdExteriorReduction :
    smallEven fullValue ↔ smallEven terminalSmallGcdValue :=
  full_iff_smallGcd.trans smallGcd_iff_terminal
