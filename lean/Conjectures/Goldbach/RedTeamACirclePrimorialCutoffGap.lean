import Mathlib
import Main
import Conjectures.Goldbach.RedTeamBCircleSignedMiss
import Conjectures.Goldbach.FareyCubeSqrtDensityRatio

-- BEGIN COMMON
namespace PCGap
noncomputable section

/-- The primes up to y. -/
def PP (y : ℕ) : Finset ℕ := (Finset.range (y + 1)).filter Nat.Prime

/-- The weight of a prime in the singular series: 1 / (p - 1). -/
def xw (p : ℕ) : ℝ := 1 / ((p : ℝ) - 1)

/-- The product of 1 + 1 / (p - 1) over a set of primes. -/
def G (s : Finset ℕ) : ℝ := ∏ p ∈ s, (1 + xw p)

/-- The part of the divisor sum of the primorial that sits above the cutoff Q, written with sets of
primes: the sum over the sets T of primes up to y with product above Q of the product of the weights. -/
def Hi (y Q : ℕ) : ℝ :=
  ∑ T ∈ (PP y).powerset.filter (fun T => Q < ∏ p ∈ T, p), ∏ p ∈ T, xw p

/-- The primorial in the shape of the frozen statement. -/
def prim (y : ℕ) : ℕ := ∏ p ∈ (Finset.Icc 2 y).filter Nat.Prime, p

/-- The indicator of the divisors of m, weighted by the divisor. -/
def dvdId (m : ℤ) : ArithmeticFunction ℝ :=
  ⟨fun b => if (b : ℤ) ∣ m then (b : ℝ) else 0, by simp⟩

/-- The Ramanujan sum as a function of the modulus. -/
def rr (m : ℤ) : ArithmeticFunction ℝ :=
  ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) * dvdId m

/-- The coefficient of the singular series at the modulus q. -/
def gS (m : ℤ) : ArithmeticFunction ℝ :=
  ⟨fun q => ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * rr m q / (q.totient : ℝ) ^ 2, by simp⟩

end
end PCGap
-- END COMMON

-- Parts C1 and C2 below carry copies of lemmas that are private in the merged module
-- Conjectures.Goldbach.RedTeamBCircleSignedMiss (alexa-lin): the geometry of the arcs, the prime model
-- and the Ramanujan-sum coefficients, restated without the window hypothesis. Part C4 uses the theorem
-- of Mertens from Conjectures.Goldbach.FareyCubeSqrtDensityRatio (caesar_wei).

-- BEGIN BODY C1
namespace PCGap
open P5Signed MeasureTheory
open scoped BigOperators ArithmeticFunction.Moebius

-- Component C1. The two blocks below are copied from the merged module
-- Conjectures.Goldbach.RedTeamBCircleSignedMiss (namespace P5Signed): its geometry block and its
-- prime-model block, with every copied name starting with c1_. The merged theorems use the window
-- only through 0 ≤ u, u ≤ 2, 2 * (2 * Q) ^ 2 < n and Q ≤ n; geo and pm state these directly.

section c1_geometry_block
open Finset

-- Arc indicators and endpoint integrals adapted from TwistedPrimeSumGRH.MajorArcDesk
-- by JasperHuwww in Crescent12138/goldbach-grh-circle-toolkit.
theorem c1_geometry_mem {t c r : ℝ} : t ∈ Set.Icc (c - r) (c + r) ↔ |t - c| ≤ r := by
  rw [Set.mem_Icc, abs_le]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

theorem c1_geometry_unique {M Q q a q' a' : ℕ} {u t : ℝ} (hu : u ≤ 2)
    (hQM : 2 * (2 * Q) ^ 2 < M) (hq : 1 ≤ q) (hqQ : q ≤ Q)
    (hq' : 1 ≤ q') (hqQ' : q' ≤ Q) (ha : a.Coprime q) (ha' : a'.Coprime q')
    (ht : |t - a / q| ≤ rad M Q q u) (ht' : |t - a' / q'| ≤ rad M Q q' u) :
    q = q' ∧ a = a' := by
  have hr (s : ℕ) : rad M Q s u ≤ ((2 * Q : ℕ) : ℝ) / (s * M) := by
    unfold rad
    push_cast
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg Q))
      (by positivity)
  have heq : a * q' = a' * q := by
    by_contra hne
    have hsep := Conjectures.Goldbach.ArcDisjoint a a' q q' (2 * Q) M t
      hq hq' (by omega) (by omega) hQM hne (ht.trans (hr q))
    exact hsep.not_ge (ht'.trans (hr q'))
  have h1 : q ∣ q' := ha.symm.dvd_of_dvd_mul_left ⟨a', by rw [heq]; ring⟩
  have h2 : q' ∣ q := ha'.symm.dvd_of_dvd_mul_left ⟨a, by rw [← heq]; ring⟩
  obtain rfl := Nat.dvd_antisymm h1 h2
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hq heq⟩

theorem c1_geometry_indicator {M Q : ℕ} {u : ℝ} (hu : u ≤ 2) (hQM : 2 * (2 * Q) ^ 2 < M) (f : ℝ → ℂ) (t : ℝ) :
    (A M Q u).indicator f t =
      ∑ q ∈ Icc 1 Q, ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
        (Set.Icc ((a : ℝ) / q - rad M Q q u) ((a : ℝ) / q + rad M Q q u)).indicator f t := by
  by_cases ht : t ∈ A M Q u
  · obtain ⟨q0, a0, hq1, hqQ, haq, hc, habs⟩ := ht
    have habs' : |t - a0 / q0| ≤ rad M Q q0 u := habs
    rw [Set.indicator_of_mem (show t ∈ A M Q u from ⟨q0, a0, hq1, hqQ, haq, hc, habs⟩),
      Finset.sum_eq_single_of_mem q0 (mem_Icc.mpr ⟨hq1, hqQ⟩),
      Finset.sum_eq_single_of_mem a0 (mem_filter.mpr ⟨mem_range.mpr (by omega), hc⟩),
      Set.indicator_of_mem (c1_geometry_mem.mpr habs')]
    · intro a ha hne
      apply Set.indicator_of_notMem
      intro hmem
      have := c1_geometry_unique hu hQM hq1 hqQ hq1 hqQ (mem_filter.mp ha).2 hc
        (c1_geometry_mem.mp hmem) habs'
      exact hne this.2
    · intro q hq hne
      apply sum_eq_zero
      intro a ha
      apply Set.indicator_of_notMem
      intro hmem
      obtain ⟨hq1', hqQ'⟩ := mem_Icc.mp hq
      have := c1_geometry_unique hu hQM hq1' hqQ' hq1 hqQ (mem_filter.mp ha).2 hc
        (c1_geometry_mem.mp hmem) habs'
      exact hne this.1
  · rw [Set.indicator_of_notMem ht]
    symm
    apply sum_eq_zero
    intro q hq
    apply sum_eq_zero
    intro a ha
    apply Set.indicator_of_notMem
    intro hmem
    obtain ⟨hq1, hqQ⟩ := mem_Icc.mp hq
    obtain ⟨har, hc⟩ := mem_filter.mp ha
    exact ht ⟨q, a, hq1, hqQ, by have := mem_range.mp har; omega, hc,
      c1_geometry_mem.mp hmem⟩

theorem c1_geometry_indicator_integrable {f : ℝ → ℂ} (hf : Continuous f) {S : Set ℝ}
    (hS : MeasurableSet S) : IntervalIntegrable (S.indicator f) volume 0 1 :=
  intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp (hf.intervalIntegrable 0 1)).indicator hS)

theorem c1_geometry_sum_integrable {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℂ}
    (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume 0 1) :
    IntervalIntegrable (fun t => ∑ i ∈ s, g i t) volume 0 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
      simp_rw [sum_insert hi]
      exact (hg i (mem_insert_self i s)).add (ih fun j hj => hg j (mem_insert_of_mem hj))

theorem c1_geometry_inner {f : ℝ → ℂ} {lo hi : ℝ} (hlo : 0 < lo) (hle : lo ≤ hi)
    (hhi : hi ≤ 1) :
    ∫ t in (0 : ℝ)..1, (Set.Icc lo hi).indicator f t = ∫ t in lo..hi, f t := by
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.setIntegral_indicator
    measurableSet_Icc, show Set.Ioc (0 : ℝ) 1 ∩ Set.Icc lo hi = Set.Icc lo hi by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc]
      constructor
      · rintro ⟨_, h⟩; exact h
      · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, by linarith⟩, h1, h2⟩,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]

theorem c1_geometry_left {f : ℝ → ℂ} {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    ∫ t in (0 : ℝ)..1, (Set.Icc (0 - r) (0 + r)).indicator f t = ∫ t in (0 : ℝ)..r, f t := by
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.setIntegral_indicator
    measurableSet_Icc, show Set.Ioc (0 : ℝ) 1 ∩ Set.Icc (0 - r) (0 + r) = Set.Ioc 0 r by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc]
      constructor
      · rintro ⟨⟨h1, _⟩, _, h4⟩; exact ⟨h1, by linarith⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by linarith⟩, by linarith, by linarith⟩,
    ← intervalIntegral.integral_of_le hr]

theorem c1_geometry_right {f : ℝ → ℂ} {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    ∫ t in (0 : ℝ)..1, (Set.Icc (1 - r) (1 + r)).indicator f t = ∫ t in (1 - r)..1, f t := by
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.setIntegral_indicator
    measurableSet_Icc, show Set.Ioc (0 : ℝ) 1 ∩ Set.Icc (1 - r) (1 + r) = Set.Icc (1 - r) 1 by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc]
      constructor
      · rintro ⟨⟨_, h2⟩, h3, _⟩; exact ⟨h3, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, h2⟩, h1, by linarith⟩,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]

theorem c1_geometry_integral {M Q : ℕ} {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 2)
    (hQM : 2 * (2 * Q) ^ 2 < M) {f : ℝ → ℂ}
    (hf : Continuous f) (hper : Function.Periodic f 1) :
    ∫ t in (0 : ℝ)..1, (A M Q u).indicator f t =
      ∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (fun a => a.Coprime q),
        ∫ α in ((a : ℝ) / q - rad M Q q u)..((a : ℝ) / q + rad M Q q u), f α := by
  have hM : 0 < M := by omega
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hwidth : u * Q < M := calc
    u * Q ≤ 2 * (Q : ℝ) := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg Q)
    _ < M := by
      exact_mod_cast (show 2 * Q < M by nlinarith [Nat.le_mul_self (2 * Q)])
  have hii : ∀ q a : ℕ, IntervalIntegrable
      ((Set.Icc ((a : ℝ) / q - rad M Q q u) ((a : ℝ) / q + rad M Q q u)).indicator f) volume 0 1 :=
    fun q a => c1_geometry_indicator_integrable hf measurableSet_Icc
  simp_rw [c1_geometry_indicator hu hQM f]
  rw [intervalIntegral.integral_finsetSum fun q _ =>
    c1_geometry_sum_integrable _ fun a _ => hii q a]
  refine sum_congr rfl fun q hq => ?_
  rw [intervalIntegral.integral_finsetSum fun a _ => hii q a]
  obtain ⟨hq1, hqQ⟩ := mem_Icc.mp hq
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hr0 : 0 ≤ rad M Q q u := by unfold rad; positivity
  have hrq : rad M Q q u * q < 1 := by
    unfold rad
    rw [div_mul_eq_mul_div, div_lt_one (by positivity), mul_comm (q : ℝ) M]
    exact mul_lt_mul_of_pos_right hwidth (by positivity)
  rcases Nat.lt_or_ge q 2 with hq2 | hq2
  · -- q = 1: the arcs at 0 and 1 fold into the arc around 0
    have hq1' : q = 1 := by omega
    subst hq1'
    have hr1 : rad M Q 1 u < 1 := by simpa using hrq
    have hf2 : (range (1 + 1)).filter (fun a => a.Coprime 1) = range 2 :=
      Finset.filter_true_of_mem fun a _ => Nat.coprime_one_right a
    have hf1 : (range 1).filter (fun a => a.Coprime 1) = range 1 :=
      Finset.filter_true_of_mem fun a _ => Nat.coprime_one_right a
    rw [hf2, hf1, sum_range_succ, sum_range_one, sum_range_one]
    simp only [Nat.cast_zero, Nat.cast_one, div_one]
    rw [c1_geometry_left hr0 hr1.le, c1_geometry_right hr0 hr1]
    have hshift : ∫ t in (1 - rad M Q 1 u)..1, f t = ∫ t in (0 - rad M Q 1 u)..0, f t := by
      have h := intervalIntegral.integral_comp_add_right f (1 : ℝ) (a := 0 - rad M Q 1 u) (b := 0)
      have hp : ∀ x : ℝ, f (x + 1) = f x := hper
      simp only [hp] at h
      rw [h]; congr 1 <;> ring
    rw [hshift, add_comm, intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _), zero_add]
  · -- q ≥ 2: a = 0 and a = q are not coprime to q, the other arcs lie inside (0, 1)
    have hnq : ¬ q.Coprime q := by rw [Nat.coprime_self]; omega
    rw [Finset.range_add_one, filter_insert, ite_eq_right hnq]
    refine sum_congr rfl fun a ha => ?_
    obtain ⟨har, hc⟩ := mem_filter.mp ha
    have ha1 : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with h0 | h0
      · subst h0; rw [Nat.coprime_zero_left] at hc; omega
      · exact h0
    have haq : a + 1 ≤ q := mem_range.mp har
    have ha1r : (1 : ℝ) ≤ a := by exact_mod_cast ha1
    have haqr : (a : ℝ) + 1 ≤ q := by exact_mod_cast haq
    have hq0 : (0 : ℝ) < q := by linarith
    apply c1_geometry_inner
    · rw [sub_pos, lt_div_iff₀ hq0]; nlinarith
    · linarith
    · rw [div_add' _ _ _ hq0.ne', div_le_one hq0]; nlinarith

theorem c1_geometry_mode (m : ℤ) (x : ℝ) :
    e ((m : ℝ) * (x + 1)) = e ((m : ℝ) * x) := by
  have ha : e ((m : ℝ) * x + m) = e ((m : ℝ) * x) * e m :=
    Conjectures.Goldbach.MinorSavingIffMajorUpper_aux.phase_add _ _
  have hm : e m = 1 := by
    unfold e
    rw [← Complex.exp_int_mul_two_pi_mul_I m]
    congr 1
    push_cast
    ring
  rw [mul_add, mul_one, ha, hm, mul_one]

theorem c1_geometry_periodic (n : ℕ) : Function.Periodic (f n) 1 := by
  intro x
  have hs : S n (x + 1) = S n x := by
    unfold S
    refine sum_congr rfl fun k _ => ?_
    rw [show e ((k : ℝ) * (x + 1)) = e ((k : ℝ) * x) by
      simpa only [Int.cast_natCast] using c1_geometry_mode (k : ℤ) x]
  have he : e (-(n : ℝ) * (x + 1)) = e (-(n : ℝ) * x) := by
    simpa only [Int.cast_neg, Int.cast_natCast] using c1_geometry_mode (-(n : ℤ)) x
  simp only [f, hs, he]

end c1_geometry_block

-- Residue class decomposition and Abel summation adapted from the contributors to
-- Conjectures.Goldbach.MajorArcAbelApproximation in the goldbach-proofs repository.
noncomputable def c1_prime_model_classSum (n q r : ℕ) (β : ℝ) : ℂ :=
  ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % q = r), (w k : ℂ) * P5Signed.e ((k : ℝ) * β)

theorem c1_prime_model_class_split_aux_norm_abelE (x : ℝ) : ‖P5Signed.e x‖ = 1 := by
  unfold P5Signed.e
  have hre : (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I).re = 0 := by simp
  rw [Complex.norm_exp, hre, Real.exp_zero]

theorem c1_prime_model_class_split_aux_abelE_add (x y : ℝ) :
    P5Signed.e (x + y) = P5Signed.e x * P5Signed.e y := by
  unfold P5Signed.e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem c1_prime_model_class_split_aux_abelE_int_shift (x : ℝ) (m : ℕ) :
    P5Signed.e (x + (m : ℝ)) = P5Signed.e x := by
  rw [c1_prime_model_class_split_aux_abelE_add]
  have h1 : P5Signed.e (m : ℝ) = 1 := by
    unfold P5Signed.e
    have h2 : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I)
        = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [h2]
    exact Complex.exp_nat_mul_two_pi_mul_I m
  rw [h1, mul_one]

theorem c1_prime_model_class_split_aux_phase_mod (k q a : ℕ) (hq : 1 ≤ q) :
    P5Signed.e ((k : ℝ) * (a : ℝ) / q) = P5Signed.e (((k % q : ℕ) : ℝ) * (a : ℝ) / q) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hk : (k : ℝ) = (q : ℝ) * ((k / q : ℕ) : ℝ) + ((k % q : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod k q).symm
  have hkey : (k : ℝ) * (a : ℝ) / q
      = ((k % q : ℕ) : ℝ) * (a : ℝ) / q + (((k / q) * a : ℕ) : ℝ) := by
    rw [hk]
    push_cast
    field_simp
    ring
  rw [hkey, c1_prime_model_class_split_aux_abelE_int_shift]

theorem c1_prime_model_class_split_aux_w_nonneg (k : ℕ) : 0 ≤ w k := by
  unfold w
  split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast h.one_le)
  · exact le_rfl

theorem c1_prime_model_class_split_aux_norm_abelC (n q r : ℕ) (β : ℝ) :
    ‖c1_prime_model_classSum n q r β‖
      ≤ ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % q = r), w k := by
  unfold c1_prime_model_classSum
  refine le_trans (norm_sum_le _ _) ?_
  refine Finset.sum_le_sum ?_
  intro k _
  have h1 : ‖(w k : ℂ) * P5Signed.e ((k : ℝ) * β)‖ = w k := by
    rw [norm_mul, c1_prime_model_class_split_aux_norm_abelE, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (c1_prime_model_class_split_aux_w_nonneg k)]
  exact le_of_eq h1

theorem c1_prime_model_class_split_aux_complete_phase_sum (m a : ℕ) (hm : 0 < m) :
    ∑ b ∈ Finset.range m, P5Signed.e ((a : ℝ) * (b : ℝ) / m) =
      if m ∣ a then (m : ℂ) else 0 := by
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * a / m)
  have hz : z = 1 ↔ m ∣ a :=
    Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hm.ne'
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hpow (b : ℕ) : P5Signed.e ((a : ℝ) * (b : ℝ) / m) = z ^ b := by
    rw [← Complex.exp_nat_mul]
    unfold P5Signed.e
    push_cast
    congr 1
    field_simp
  simp_rw [hpow]
  by_cases h : m ∣ a
  · simp [h, hz.mpr h]
  · simp only [h, ite_false]
    have hzm : z ^ m = 1 := by
      rw [← Complex.exp_nat_mul]
      have harg : (m : ℂ) * (2 * Real.pi * Complex.I * a / m) =
          a * (2 * Real.pi * Complex.I) := by
        field_simp
      rw [harg]
      exact Complex.exp_nat_mul_two_pi_mul_I a
    have hsum := geom_sum_mul z m
    rw [hzm, sub_self] at hsum
    exact (mul_eq_zero.mp hsum).resolve_right
      (sub_ne_zero.mpr (fun hz1 => h (hz.mp hz1)))

theorem c1_prime_model_class_split_aux_coprime_indicator (q b : ℕ) (hq : 0 < q) :
    (∑ d ∈ q.divisors, if d ∣ b then (ArithmeticFunction.moebius d : ℂ) else 0) =
      if Nat.Coprime b q then 1 else 0 := by
  have hg : Nat.gcd b q ≠ 0 := (Nat.gcd_pos_of_pos_right b hq).ne'
  have hs : q.divisors.filter (fun d => d ∣ b) = (Nat.gcd b q).divisors := by
    ext d
    simp [Nat.mem_divisors, hq.ne', hg, Nat.dvd_gcd_iff, and_comm]
  rw [← Finset.sum_filter, hs]
  have h := DFunLike.congr_fun
    (ArithmeticFunction.coe_zeta_mul_coe_moebius (R := ℂ)) (Nat.gcd b q)
  simpa only [ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.one_apply,
    ArithmeticFunction.intCoe_apply, Nat.Coprime] using h

theorem c1_prime_model_class_split_aux_multiples_phase_sum (q a d : ℕ) (hq : 0 < q) (hd : d ∣ q) :
    ∑ b ∈ (Finset.range q).filter (fun b => d ∣ b),
        P5Signed.e ((a : ℝ) * (b : ℝ) / q) =
      if q / d ∣ a then ((q / d : ℕ) : ℂ) else 0 := by
  obtain ⟨m, rfl⟩ := hd
  have hd : 0 < d := Nat.pos_of_mul_pos_right hq
  have hm : 0 < m := Nat.pos_of_mul_pos_left hq
  rw [Nat.mul_div_cancel_left _ hd, ← c1_prime_model_class_split_aux_complete_phase_sum m a hm]
  symm
  apply Finset.sum_nbij' (d * ·) (· / d)
  · intro j hj
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hj) hd),
        dvd_mul_right d j⟩
  · intro k hk
    apply Finset.mem_range.mpr
    exact (Nat.div_lt_iff_lt_mul hd).mpr
      (by simpa [Nat.mul_comm] using Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
  · intro j _
    exact Nat.mul_div_cancel_left j hd
  · intro k hk
    exact Nat.mul_div_cancel' (Finset.mem_filter.mp hk).2
  · intro j _
    unfold P5Signed.e
    push_cast
    congr 1
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp

theorem c1_prime_model_class_split_aux_ramanujan_sum (q a : ℕ) (hq : 0 < q) :
    ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
        P5Signed.e ((a : ℝ) * (b : ℝ) / q) =
      ∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        (if q / d ∣ a then ((q / d : ℕ) : ℂ) else 0) := by
  calc
    _ = ∑ b ∈ Finset.range q,
        (∑ d ∈ q.divisors,
          if d ∣ b then (ArithmeticFunction.moebius d : ℂ) else 0) *
          P5Signed.e ((a : ℝ) * (b : ℝ) / q) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro b _
      rw [c1_prime_model_class_split_aux_coprime_indicator q b hq]
      by_cases h : Nat.Coprime b q <;> simp [h]
    _ = ∑ d ∈ q.divisors, ∑ b ∈ Finset.range q,
        (if d ∣ b then (ArithmeticFunction.moebius d : ℂ) else 0) *
          P5Signed.e ((a : ℝ) * (b : ℝ) / q) := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [← c1_prime_model_class_split_aux_multiples_phase_sum q a d hq (Nat.dvd_of_mem_divisors hd),
        Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : d ∣ b <;> simp [h]

theorem c1_prime_model_class_split_aux_ramanujan_divisor_formula (q a : ℕ) (hq : 0 < q) :
    ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
        P5Signed.e ((a : ℝ) * (b : ℝ) / q) =
      ∑ d ∈ q.divisors,
        if d ∣ a then
          (d : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ)
        else 0 := by
  rw [c1_prime_model_class_split_aux_ramanujan_sum q a hq]
  let f : ℕ → ℂ := fun d =>
    if d ∣ a then (d : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) else 0
  calc
    (∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        (if q / d ∣ a then ((q / d : ℕ) : ℂ) else 0)) =
        ∑ d ∈ q.divisors, f (q / d) := by
      apply Finset.sum_congr rfl
      intro d hd
      have hcomp : q / (q / d) = d :=
        Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hq.ne'
      unfold f
      rw [hcomp]
      by_cases ha : q / d ∣ a <;> simp [ha]
      ring
    _ = ∑ d ∈ q.divisors, f d := Nat.sum_div_divisors q f
    _ = ∑ d ∈ q.divisors,
        if d ∣ a then
          (d : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ)
        else 0 := rfl

theorem c1_prime_model_class_split_aux_ramanujan (q a : ℕ) (hq : 1 ≤ q) (ha : Nat.Coprime a q) :
    ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        P5Signed.e ((r : ℝ) * (a : ℝ) / q) = (ArithmeticFunction.moebius q : ℂ) := by
  have hqpos : 0 < q := by omega
  have hcomm : ∀ r : ℕ, P5Signed.e ((r : ℝ) * (a : ℝ) / q) = P5Signed.e ((a : ℝ) * (r : ℝ) / q) := by
    intro r
    unfold P5Signed.e
    congr 1
    push_cast
    ring
  simp_rw [hcomm]
  rw [c1_prime_model_class_split_aux_ramanujan_divisor_formula q a hqpos]
  have h_one : 1 ∈ q.divisors := by
    simp [Nat.mem_divisors, hqpos.ne']
  rw [Finset.sum_eq_single_of_mem 1 h_one]
  · simp
  · intro d hd hne
    by_cases hdh : d ∣ a
    · have hd_one : d = 1 :=
        Nat.eq_one_of_dvd_coprimes ha hdh (Nat.dvd_of_mem_divisors hd)
      exact (hne hd_one).elim
    · simp [hdh]

theorem c1_prime_model_class_split (n q a : ℕ) (β : ℝ) (hq : 1 ≤ q) (ha : Nat.Coprime a q) :
    ‖(∑ k ∈ Finset.range (n + 1), (w k : ℂ) * P5Signed.e ((k : ℝ) * ((a : ℝ) / q + β)))
        - ((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) * v n β‖
      ≤ (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          ‖c1_prime_model_classSum n q r β - (1 / (Nat.totient q : ℂ)) * v n β‖)
        + ∑ r ∈ (Finset.range q).filter (fun r => ¬ Nat.Coprime r q),
          ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % q = r), w k := by
  have hqpos : 0 < q := by omega
  have hq0 : q ≠ 0 := hqpos.ne'
  have hfiber : (∑ k ∈ Finset.range (n + 1),
        (w k : ℂ) * P5Signed.e ((k : ℝ) * ((a : ℝ) / q + β)))
      = ∑ r ∈ Finset.range q, P5Signed.e ((r : ℝ) * (a : ℝ) / q) * c1_prime_model_classSum n q r β := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.range (n + 1))
      (t := Finset.range q) (g := fun k => k % q)
      (fun k _ => Finset.mem_range.mpr (Nat.mod_lt k hqpos))]
    simp only [c1_prime_model_classSum]
    refine Finset.sum_congr rfl ?_
    intro r _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k hk
    rw [Finset.mem_filter] at hk
    have hkr : k % q = r := hk.2
    have h1 : P5Signed.e ((k : ℝ) * ((a : ℝ) / q + β))
        = P5Signed.e ((k : ℝ) * (a : ℝ) / q) * P5Signed.e ((k : ℝ) * β) := by
      rw [← c1_prime_model_class_split_aux_abelE_add]
      congr 1
      ring
    rw [h1, c1_prime_model_class_split_aux_phase_mod k q a hq, hkr]
    ring
  have hram := c1_prime_model_class_split_aux_ramanujan q a hq ha
  have hcop : (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        P5Signed.e ((r : ℝ) * (a : ℝ) / q) * c1_prime_model_classSum n q r β)
      = (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          P5Signed.e ((r : ℝ) * (a : ℝ) / q)
            * (c1_prime_model_classSum n q r β - (1 / (Nat.totient q : ℂ)) * v n β))
        + ((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) * v n β := by
    have h1 : (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          P5Signed.e ((r : ℝ) * (a : ℝ) / q)
            * (c1_prime_model_classSum n q r β - (1 / (Nat.totient q : ℂ)) * v n β))
        = (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
            P5Signed.e ((r : ℝ) * (a : ℝ) / q) * c1_prime_model_classSum n q r β)
          - (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
              P5Signed.e ((r : ℝ) * (a : ℝ) / q)) * ((1 / (Nat.totient q : ℂ)) * v n β) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro r _
      ring
    rw [h1, hram]
    ring
  have hdecomp : (∑ r ∈ Finset.range q, P5Signed.e ((r : ℝ) * (a : ℝ) / q) * c1_prime_model_classSum n q r β)
        - ((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) * v n β
      = (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          P5Signed.e ((r : ℝ) * (a : ℝ) / q)
            * (c1_prime_model_classSum n q r β - (1 / (Nat.totient q : ℂ)) * v n β))
        + ∑ r ∈ (Finset.range q).filter (fun r => ¬ Nat.Coprime r q),
          P5Signed.e ((r : ℝ) * (a : ℝ) / q) * c1_prime_model_classSum n q r β := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range q) (fun r => Nat.Coprime r q)
      (fun r => P5Signed.e ((r : ℝ) * (a : ℝ) / q) * c1_prime_model_classSum n q r β)]
    rw [hcop]
    ring
  rw [hfiber, hdecomp]
  refine le_trans (norm_add_le _ _) ?_
  refine add_le_add ?_ ?_
  · refine le_trans (norm_sum_le _ _) ?_
    refine Finset.sum_le_sum ?_
    intro r _
    refine le_of_eq ?_
    rw [norm_mul, c1_prime_model_class_split_aux_norm_abelE, one_mul]
  · refine le_trans (norm_sum_le _ _) ?_
    refine Finset.sum_le_sum ?_
    intro r _
    calc ‖P5Signed.e ((r : ℝ) * (a : ℝ) / q) * c1_prime_model_classSum n q r β‖
        = ‖P5Signed.e ((r : ℝ) * (a : ℝ) / q)‖ * ‖c1_prime_model_classSum n q r β‖ := norm_mul _ _
      _ = ‖c1_prime_model_classSum n q r β‖ := by rw [c1_prime_model_class_split_aux_norm_abelE, one_mul]
      _ ≤ ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % q = r), w k :=
          c1_prime_model_class_split_aux_norm_abelC n q r β

theorem c1_prime_model_abel_class_aux_summation (d z : ℕ → ℂ) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, d k * z k)
      = (∑ k ∈ Finset.Icc 1 n, d k) * z n
        - ∑ m ∈ Finset.range n, (∑ k ∈ Finset.Icc 1 m, d k) * (z (m + 1) - z m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
      Finset.sum_range_succ, ih]
    ring

theorem c1_prime_model_abel_class (n q r : ℕ) (β e : ℝ) (_hq : 1 ≤ q) (he : 0 ≤ e)
    (h : ∀ m : ℕ, 1 ≤ m → m ≤ n →
      |(∑ k ∈ (Finset.range (m + 1)).filter (fun k => k % q = r), w k)
        - (m : ℝ) / (Nat.totient q : ℝ)| ≤ e) :
    ‖c1_prime_model_classSum n q r β - (1 / (Nat.totient q : ℂ)) * v n β‖
      ≤ e * (1 + 2 * Real.pi * (n : ℝ) * |β|) := by
  have hrange : ∀ m : ℕ, Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
    intro m
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hzero : (0 : ℕ) ∉ Finset.Icc 1 n := by simp
  have hW0 : w 0 = 0 := by simp [w]
  have hsum_eq : ∀ m : ℕ,
      (∑ k ∈ (Finset.range (m + 1)).filter (fun k => k % q = r), w k)
        = ∑ k ∈ Finset.Icc 1 m, (if k % q = r then w k else 0) := by
    intro m
    rw [Finset.sum_filter, hrange m, Finset.sum_insert (by simp [Finset.mem_Icc])]
    have h0 : (if (0 : ℕ) % q = r then w 0 else 0) = 0 := by
      split_ifs with hz
      · exact hW0
      · rfl
    rw [h0, zero_add]
  have hC : (∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % q = r),
        (w k : ℂ) * P5Signed.e ((k : ℝ) * β))
      = ∑ k ∈ Finset.Icc 1 n, ((if k % q = r then w k else 0 : ℝ) : ℂ)
          * P5Signed.e ((k : ℝ) * β) := by
    rw [Finset.sum_filter, hrange n, Finset.sum_insert hzero]
    have h0 : (if (0 : ℕ) % q = r then (w 0 : ℂ) * P5Signed.e (((0 : ℕ) : ℝ) * β) else 0) = 0 := by
      split_ifs with hz
      · simp [hW0]
      · rfl
    rw [h0, zero_add]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k % q = r <;> simp [hk]
  have hterm : ∀ k : ℕ,
      (((if k % q = r then w k else 0) - 1 / (Nat.totient q : ℝ) : ℝ) : ℂ)
          * P5Signed.e ((k : ℝ) * β)
        = ((if k % q = r then w k else 0 : ℝ) : ℂ) * P5Signed.e ((k : ℝ) * β)
          - (1 / (Nat.totient q : ℂ)) * P5Signed.e ((k : ℝ) * β) := by
    intro k
    have hsplit : (((if k % q = r then w k else 0) - 1 / (Nat.totient q : ℝ) : ℝ) : ℂ)
        = ((if k % q = r then w k else 0 : ℝ) : ℂ) - (1 / (Nat.totient q : ℂ)) := by
      rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
    rw [hsplit, sub_mul]
  have key : c1_prime_model_classSum n q r β - (1 / (Nat.totient q : ℂ)) * v n β
      = ∑ k ∈ Finset.Icc 1 n,
          (((if k % q = r then w k else 0) - 1 / (Nat.totient q : ℝ) : ℝ) : ℂ)
            * P5Signed.e ((k : ℝ) * β) := by
    simp only [c1_prime_model_classSum, v]
    rw [hC, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    exact (hterm k).symm
  have hcard : ∀ m : ℕ, (Finset.Icc 1 m).card = m := by
    intro m
    rw [Nat.card_Icc]
    omega
  have hD : ∀ m : ℕ,
      (∑ k ∈ Finset.Icc 1 m,
        (((if k % q = r then w k else 0) - 1 / (Nat.totient q : ℝ) : ℝ) : ℂ))
        = (((∑ k ∈ Finset.Icc 1 m, (if k % q = r then w k else 0))
            - (m : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) := by
    intro m
    rw [← Complex.ofReal_sum, Complex.ofReal_inj]
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcard m, nsmul_eq_mul]
    ring
  have hDnorm : ∀ m : ℕ, m ≤ n →
      ‖∑ k ∈ Finset.Icc 1 m,
        (((if k % q = r then w k else 0) - 1 / (Nat.totient q : ℝ) : ℝ) : ℂ)‖ ≤ e := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | hm1
    · rw [Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty, norm_zero]
      exact he
    · rw [hD m, Complex.norm_real, Real.norm_eq_abs]
      have hh := h m hm1 hm
      rwa [hsum_eq m] at hh
  have hE : ∀ x : ℝ, ‖P5Signed.e x‖ = 1 := by
    intro x
    rw [P5Signed.e, Complex.norm_exp_ofReal_mul_I]
  have hEadd : ∀ x y : ℝ, P5Signed.e (x + y) = P5Signed.e x * P5Signed.e y := by
    intro x y
    simp only [P5Signed.e, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hEsub : ‖P5Signed.e β - 1‖ ≤ 2 * Real.pi * |β| := by
    have h2 : P5Signed.e β - 1
        = Complex.exp (Complex.I * ((2 * Real.pi * β : ℝ) : ℂ)) - 1 := by
      rw [P5Signed.e, mul_comm]
    have h3 : |2 * Real.pi * β| = 2 * Real.pi * |β| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
    calc ‖P5Signed.e β - 1‖
        = ‖Complex.exp (Complex.I * ((2 * Real.pi * β : ℝ) : ℂ)) - 1‖ := by rw [h2]
      _ ≤ ‖(2 * Real.pi * β : ℝ)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
      _ = 2 * Real.pi * |β| := by rw [Real.norm_eq_abs, h3]
  have hzdiff : ∀ m : ℕ,
      ‖P5Signed.e (((m + 1 : ℕ) : ℝ) * β) - P5Signed.e ((m : ℝ) * β)‖ ≤ 2 * Real.pi * |β| := by
    intro m
    have h1 : (((m + 1 : ℕ) : ℝ) * β) = (m : ℝ) * β + β := by
      push_cast
      ring
    rw [h1, hEadd]
    have h2 : P5Signed.e ((m : ℝ) * β) * P5Signed.e β - P5Signed.e ((m : ℝ) * β)
        = P5Signed.e ((m : ℝ) * β) * (P5Signed.e β - 1) := by ring
    rw [h2, norm_mul, hE, one_mul]
    exact hEsub
  rw [key, c1_prime_model_abel_class_aux_summation]
  have hb1 : ‖(∑ k ∈ Finset.Icc 1 n,
        (((if k % q = r then w k else 0) - 1 / (Nat.totient q : ℝ) : ℝ) : ℂ))
      * P5Signed.e ((n : ℝ) * β)‖ ≤ e := by
    rw [norm_mul, hE, mul_one]
    exact hDnorm n le_rfl
  have hb2 : ‖∑ m ∈ Finset.range n, (∑ k ∈ Finset.Icc 1 m,
        (((if k % q = r then w k else 0) - 1 / (Nat.totient q : ℝ) : ℝ) : ℂ))
      * (P5Signed.e (((m + 1 : ℕ) : ℝ) * β) - P5Signed.e ((m : ℝ) * β))‖
      ≤ (n : ℝ) * (e * (2 * Real.pi * |β|)) := by
    calc ‖∑ m ∈ Finset.range n, (∑ k ∈ Finset.Icc 1 m,
          (((if k % q = r then w k else 0) - 1 / (Nat.totient q : ℝ) : ℝ) : ℂ))
        * (P5Signed.e (((m + 1 : ℕ) : ℝ) * β) - P5Signed.e ((m : ℝ) * β))‖
        ≤ ∑ m ∈ Finset.range n, ‖(∑ k ∈ Finset.Icc 1 m,
            (((if k % q = r then w k else 0) - 1 / (Nat.totient q : ℝ) : ℝ) : ℂ))
          * (P5Signed.e (((m + 1 : ℕ) : ℝ) * β) - P5Signed.e ((m : ℝ) * β))‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.range n, e * (2 * Real.pi * |β|) := by
          apply Finset.sum_le_sum
          intro m hm
          rw [Finset.mem_range] at hm
          rw [norm_mul]
          exact mul_le_mul (hDnorm m (le_of_lt hm)) (hzdiff m) (norm_nonneg _) he
      _ = (n : ℝ) * (e * (2 * Real.pi * |β|)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc ‖(∑ k ∈ Finset.Icc 1 n,
        (((if k % q = r then w k else 0) - 1 / (Nat.totient q : ℝ) : ℝ) : ℂ))
      * P5Signed.e ((n : ℝ) * β)
      - ∑ m ∈ Finset.range n, (∑ k ∈ Finset.Icc 1 m,
        (((if k % q = r then w k else 0) - 1 / (Nat.totient q : ℝ) : ℝ) : ℂ))
      * (P5Signed.e (((m + 1 : ℕ) : ℝ) * β) - P5Signed.e ((m : ℝ) * β))‖
      ≤ ‖(∑ k ∈ Finset.Icc 1 n,
        (((if k % q = r then w k else 0) - 1 / (Nat.totient q : ℝ) : ℝ) : ℂ))
      * P5Signed.e ((n : ℝ) * β)‖
        + ‖∑ m ∈ Finset.range n, (∑ k ∈ Finset.Icc 1 m,
        (((if k % q = r then w k else 0) - 1 / (Nat.totient q : ℝ) : ℝ) : ℂ))
      * (P5Signed.e (((m + 1 : ℕ) : ℝ) * β) - P5Signed.e ((m : ℝ) * β))‖ := norm_sub_le _ _
    _ ≤ e + (n : ℝ) * (e * (2 * Real.pi * |β|)) := add_le_add hb1 hb2
    _ = e * (1 + 2 * Real.pi * (n : ℝ) * |β|) := by ring

theorem c1_prime_model_noncoprime_weight_aux_reindex (n q : ℕ) (hq : 1 ≤ q) :
    (∑ r ∈ (Finset.range q).filter (fun r => ¬ Nat.Coprime r q),
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % q = r), w k)
      = ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ Nat.Coprime (k % q) q), w k := by
  have hq0 : 0 < q := hq
  have hswap : (∑ r ∈ (Finset.range q).filter (fun r => ¬ Nat.Coprime r q),
        ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % q = r), w k)
      = ∑ k ∈ Finset.range (n + 1), ∑ r ∈ (Finset.range q).filter (fun r => ¬ Nat.Coprime r q),
          if k % q = r then w k else 0 := by
    calc (∑ r ∈ (Finset.range q).filter (fun r => ¬ Nat.Coprime r q),
          ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % q = r), w k)
        = ∑ r ∈ (Finset.range q).filter (fun r => ¬ Nat.Coprime r q),
          ∑ k ∈ Finset.range (n + 1), if k % q = r then w k else 0 := by
          apply Finset.sum_congr rfl
          intro r _
          exact Finset.sum_filter (s := Finset.range (n + 1)) (fun k => k % q = r) w
      _ = ∑ k ∈ Finset.range (n + 1), ∑ r ∈ (Finset.range q).filter (fun r => ¬ Nat.Coprime r q),
          if k % q = r then w k else 0 := Finset.sum_comm
  rw [hswap]
  have hinner : ∀ k ∈ Finset.range (n + 1),
      (∑ r ∈ (Finset.range q).filter (fun r => ¬ Nat.Coprime r q),
        if k % q = r then w k else 0)
        = if ¬ Nat.Coprime (k % q) q then w k else 0 := by
    intro k _
    have hlt : k % q < q := Nat.mod_lt k hq0
    by_cases hc : Nat.Coprime (k % q) q
    · rw [ite_eq_right (fun h => h hc)]
      apply Finset.sum_eq_zero
      intro r hr
      have hrn : ¬ Nat.Coprime r q := (Finset.mem_filter.mp hr).2
      rw [ite_eq_right (fun h => hrn (by rw [← h]; exact hc))]
    · rw [ite_eq_left hc]
      have hmem : k % q ∈ (Finset.range q).filter (fun r => ¬ Nat.Coprime r q) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hc⟩
      have hsingle := Finset.sum_eq_single
        (s := (Finset.range q).filter (fun r => ¬ Nat.Coprime r q))
        (f := fun r => if k % q = r then w k else 0) (k % q)
        (fun b _ hne => ite_eq_right (fun h => hne h.symm))
        (fun hnot => absurd hmem hnot)
      simpa using hsingle
  calc (∑ k ∈ Finset.range (n + 1), ∑ r ∈ (Finset.range q).filter (fun r => ¬ Nat.Coprime r q),
          if k % q = r then w k else 0)
      = ∑ k ∈ Finset.range (n + 1), if ¬ Nat.Coprime (k % q) q then w k else 0 :=
        Finset.sum_congr rfl hinner
    _ = ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ Nat.Coprime (k % q) q), w k :=
        (Finset.sum_filter (s := Finset.range (n + 1))
          (fun k => ¬ Nat.Coprime (k % q) q) w).symm

theorem c1_prime_model_noncoprime_weight_aux_primes (n q : ℕ) (hq : 1 ≤ q) :
    (∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ Nat.Coprime (k % q) q), w k)
      ≤ ∑ p ∈ q.primeFactors, Real.log (p : ℝ) := by
  have hq0 : 0 < q := hq
  have hqne : q ≠ 0 := ne_of_gt hq0
  have hsub : ((Finset.range (n + 1)).filter (fun k => ¬ Nat.Coprime (k % q) q)).filter Nat.Prime
      ⊆ q.primeFactors := by
    intro k hk
    have hk1 : k ∈ (Finset.range (n + 1)).filter (fun k => ¬ Nat.Coprime (k % q) q) :=
      (Finset.mem_filter.mp hk).1
    have hkp : Nat.Prime k := (Finset.mem_filter.mp hk).2
    have hknc : ¬ Nat.Coprime (k % q) q := (Finset.mem_filter.mp hk1).2
    have hcop : Nat.Coprime k q → Nat.Coprime (k % q) q := by
      intro h
      rw [Nat.coprime_iff_gcd_eq_one] at h ⊢
      rw [Nat.gcd_comm] at h
      rw [Nat.gcd_rec q k] at h
      exact h
    have hdv : k ∣ q := by
      by_contra hcon
      exact hknc (hcop ((Nat.Prime.coprime_iff_not_dvd hkp).mpr hcon))
    exact Nat.mem_primeFactors.mpr ⟨hkp, hdv, hqne⟩
  have hnonneg : ∀ p ∈ q.primeFactors, (0 : ℝ) ≤ Real.log (p : ℝ) := by
    intro p hp
    have hpp : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
    exact Real.log_nonneg (by exact_mod_cast (Nat.Prime.one_lt hpp).le)
  calc (∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ Nat.Coprime (k % q) q), w k)
      = ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ Nat.Coprime (k % q) q),
          if Nat.Prime k then Real.log (k : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro k hk
        rfl
    _ = ∑ k ∈ ((Finset.range (n + 1)).filter (fun k => ¬ Nat.Coprime (k % q) q)).filter Nat.Prime,
          Real.log (k : ℝ) :=
        (Finset.sum_filter (s := (Finset.range (n + 1)).filter (fun k => ¬ Nat.Coprime (k % q) q))
          Nat.Prime (fun k => Real.log (k : ℝ))).symm
    _ ≤ ∑ p ∈ q.primeFactors, Real.log (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => hnonneg i hi)

theorem c1_prime_model_noncoprime_weight_aux_log (q : ℕ) (hq : 1 ≤ q) :
    (∑ p ∈ q.primeFactors, Real.log (p : ℝ)) ≤ Real.log (q : ℝ) := by
  have hq0 : 0 < q := hq
  have hpos : ∀ p ∈ q.primeFactors, (0 : ℝ) < (p : ℝ) := by
    intro p hp
    have hpp : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
    exact_mod_cast Nat.Prime.pos hpp
  have hle : (∏ p ∈ q.primeFactors, p) ≤ q :=
    Nat.le_of_dvd hq0 (Nat.prod_primeFactors_dvd q)
  have hcast : (∏ p ∈ q.primeFactors, (p : ℝ)) ≤ (q : ℝ) := by
    rw [← Nat.cast_prod]
    exact Nat.cast_le.mpr hle
  calc (∑ p ∈ q.primeFactors, Real.log (p : ℝ))
      = Real.log (∏ p ∈ q.primeFactors, (p : ℝ)) :=
        (Real.log_prod (s := q.primeFactors) (f := fun p => (p : ℝ))
          (fun p hp => ne_of_gt (hpos p hp))).symm
    _ ≤ Real.log (q : ℝ) := Real.log_le_log (Finset.prod_pos hpos) hcast

theorem c1_prime_model_noncoprime_weight (n q : ℕ) (hq : 1 ≤ q) :
    (∑ r ∈ (Finset.range q).filter (fun r => ¬ Nat.Coprime r q),
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % q = r), w k)
      ≤ Real.log (q : ℝ) := by
  rw [c1_prime_model_noncoprime_weight_aux_reindex n q hq]
  exact (c1_prime_model_noncoprime_weight_aux_primes n q hq).trans (c1_prime_model_noncoprime_weight_aux_log q hq)

theorem c1_prime_model_theta_sum (m : ℕ) :
    ∑ k ∈ Finset.range (m+1), w k = Chebyshev.theta m := by
  rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast, Finset.sum_filter]
  simp only [Nat.range_succ_eq_Icc_zero, w]

-- The contribution from higher prime powers in one class is at most the global excess.
theorem c1_prime_model_power_error (m : ℕ) (F : Finset ℕ)
    (hF : F ⊆ Finset.range (m+1)) :
    |(∑ k ∈ F, w k) - ∑ k ∈ F, ArithmeticFunction.vonMangoldt k| ≤
      Chebyshev.psi m - Chebyshev.theta m := by
  have h (k : ℕ) : w k ≤ ArithmeticFunction.vonMangoldt k := by
    unfold w
    split_ifs with hk
    · rw [ArithmeticFunction.vonMangoldt_apply_prime hk]
    · exact ArithmeticFunction.vonMangoldt_nonneg
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Finset.sum_le_sum fun k _ => h k)),
    ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k ∈ Finset.range (m+1), (ArithmeticFunction.vonMangoldt k - w k) :=
      Finset.sum_le_sum_of_subset_of_nonneg hF (fun k _ _ => sub_nonneg.mpr (h k))
    _ = _ := by rw [Finset.sum_sub_distrib, c1_prime_model_theta_sum, Chebyshev.psi_eq_sum_Icc,
                  Nat.floor_natCast, Nat.range_succ_eq_Icc_zero]

theorem c1_prime_model_discrepancy :
    ∃ A : ℝ, 0 < A ∧ ∀ (n q : ℕ), 2 ≤ n → 1 ≤ Real.log n → 1 ≤ q → q ≤ n →
    ∀ m : ℕ, 1 ≤ m → m ≤ n → ∀ r < q, r.Coprime q →
      |(∑ k ∈ (Finset.range (m+1)).filter (fun k => k % q = r), w k) -
        (m : ℝ) / q.totient| ≤ A * Real.sqrt n * (Real.log n)^2 := by
  obtain ⟨C, hC, hG⟩ := prime_progressions
  refine ⟨9*C+3, by positivity, ?_⟩
  intro n q hn hL hq hqn m hm hmn r hr hc
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have ht : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hs : 1 ≤ Real.sqrt n := (Real.one_le_sqrt).mpr (by linarith)
  have hLsq : 1 ≤ (Real.log n)^2 := one_le_pow₀ hL
  have hlog : Real.log m ≤ Real.log n := Real.log_le_log (by linarith) hmn'
  let F := (Finset.range (m+1)).filter (fun k => k % q = r)
  by_cases hsmall : m = 1
  · subst m
    have hz : ∑ k ∈ F, w k = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hk' := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      interval_cases k <;> simp [w]
    change |(∑ k ∈ F, w k) - (1 : ℕ) / (q.totient : ℝ)| ≤ _
    rw [hz]
    simp only [Nat.cast_one, zero_sub, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 1 / (q.totient : ℝ))]
    calc
      _ ≤ 1 := (div_le_one (by linarith)).mpr ht
      _ ≤ (9*C+3) * Real.sqrt n * (Real.log n)^2 := by
        exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hs) hLsq
  · have hg := hG q r m hq hc (by omega)
    rw [Nat.mod_eq_of_lt hr] at hg
    have harg : 2 * (q : ℝ) * m ≤ (n : ℝ)^3 := by
      calc 2 * (q : ℝ) * m ≤ (n : ℝ) * n * n := by gcongr
           _ = _ := by ring
    have harg1 : 1 ≤ 2 * (q : ℝ) * m :=
      one_le_mul_of_one_le_of_one_le (by linarith) hm'
    have hlog' := Real.log_le_log (zero_lt_one.trans_le harg1) harg
    rw [Real.log_pow] at hlog'
    have hg' : |(∑ k ∈ F, ArithmeticFunction.vonMangoldt k) - (m : ℝ) / q.totient| ≤
        C * Real.sqrt n * (3 * Real.log n)^2 := by
      apply hg.trans
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmn') hC.le)
        (pow_le_pow_left₀ (Real.log_nonneg harg1) (by simpa using hlog') 2)
        (sq_nonneg _) (by positivity)
    have hp := (c1_prime_model_power_error m F (Finset.filter_subset _ _)).trans
      (Chebyshev.psi_sub_theta_le hm')
    have hp' : |(∑ k ∈ F, w k) - ∑ k ∈ F, ArithmeticFunction.vonMangoldt k| ≤
        2 * Real.sqrt n * (Real.log n)^2 := by
      apply hp.trans
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmn') (by norm_num))
        (hlog.trans (by nlinarith only [hL, sq_nonneg (Real.log n - 1)]))
        (Real.log_nonneg hm') (by positivity)
    have hh := abs_sub_le (∑ k ∈ F, w k) (∑ k ∈ F, ArithmeticFunction.vonMangoldt k)
      ((m : ℝ) / q.totient)
    refine hh.trans ((add_le_add hp' hg').trans ?_)
    nlinarith only [mul_nonneg (Real.sqrt_nonneg (n : ℝ)) (sq_nonneg (Real.log n))]

theorem c1_prime_model_abel (n q a : ℕ) (b D : ℝ) (hq : 1 ≤ q)
    (ha : a.Coprime q) (hD : 0 ≤ D)
    (hap : ∀ m : ℕ, 1 ≤ m → m ≤ n → ∀ r < q, r.Coprime q →
      |(∑ k ∈ (Finset.range (m+1)).filter (fun k => k % q = r), w k) -
        (m : ℝ) / q.totient| ≤ D) :
    ‖S n ((a : ℝ)/q+b) - (mq q : ℂ) * v n b‖ ≤
      Real.log q + q.totient * D * (1 + 2 * Real.pi * n * |b|) := by
  have hs := c1_prime_model_class_split n q a b hq ha
  have hn := c1_prime_model_noncoprime_weight n q hq
  have hab (r) (hr : r ∈ num q) :
      ‖c1_prime_model_classSum n q r b - (1 / (q.totient : ℂ)) * v n b‖ ≤
        D * (1 + 2 * Real.pi * n * |b|) := by
    obtain ⟨hr, hc⟩ := Finset.mem_filter.mp hr
    exact c1_prime_model_abel_class n q r b D hq hD
      (fun m hm hmn => hap m hm hmn r (Finset.mem_range.mp hr) hc)
  have hcard : (num q).card = q.totient := by
    rw [Nat.totient_eq_card_coprime]
    congr 1
    exact Finset.filter_congr fun r _ => Nat.coprime_comm
  have hsum := Finset.sum_le_card_nsmul _ _ _ hab
  rw [hcard, nsmul_eq_mul] at hsum
  unfold mq
  push_cast
  apply hs.trans
  change (∑ r ∈ num q, _) + _ ≤ _
  linarith only [hsum, hn]

-- On each arc the denominator cancels the reciprocal denominator in its width.
theorem c1_prime_model_pointwise :
    ∃ K : ℝ, 0 < K ∧ ∀ n Q q a : ℕ, ∀ u b : ℝ, 2 ≤ n → 1 ≤ Real.log n →
      q ∈ den Q → Q ≤ n → a.Coprime q → u ≤ 2 → |b| ≤ rad n Q q u →
      ‖S n ((a : ℝ) / q + b) - (mq q : ℂ) * v n b‖ ≤
        K * Real.sqrt n * (Real.log n)^2 * Q := by
  obtain ⟨A, hA, hdisc⟩ := c1_prime_model_discrepancy
  refine ⟨1 + (1 + 4*Real.pi)*A, by positivity, ?_⟩
  intro n Q q a u b hn hL hq hQn ha hu hb
  obtain ⟨hq, hqQ⟩ := Finset.mem_Icc.mp hq
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hqQR : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
  have ht : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have hb' := (le_div_iff₀ (mul_pos hqR hnR)).mp hb
  have hwidth : (q : ℝ) * (1 + 2*Real.pi*n*|b|) ≤ (1 + 4*Real.pi) * Q := by
    have hx : |b| * ((q : ℝ) * n) ≤ 2 * Q :=
      hb'.trans (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg Q))
    linarith only [hqQR, mul_le_mul_of_nonneg_left hx (show 0 ≤ 2*Real.pi by positivity)]
  let D := A * Real.sqrt n * (Real.log n)^2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hmain := c1_prime_model_abel n q a b D hq ha hD (hdisc n q hn hL hq (hqQ.trans hQn))
  have hs : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ n))
  have hfactor := one_le_mul_of_one_le_of_one_le hs (one_le_pow₀ hL (n := 2))
  have hlog : Real.log q ≤ Real.sqrt n * (Real.log n)^2 * Q := by
    calc Real.log q ≤ q := Real.log_le_self (le_of_lt hqR)
         _ ≤ Q := hqQR
         _ ≤ _ := le_mul_of_one_le_left (by positivity) hfactor
  calc
    _ ≤ _ := hmain
    _ = Real.log q + D * ((q.totient : ℝ) * (1+2*Real.pi*n*|b|)) := by ring
    _ ≤ Real.sqrt n * (Real.log n)^2 * Q + D * ((1+4*Real.pi)*Q) := by
      apply add_le_add hlog
      apply mul_le_mul_of_nonneg_left _ hD
      exact (mul_le_mul_of_nonneg_right ht (by positivity)).trans hwidth
    _ = _ := by dsimp [D]; ring

theorem c1_prime_model_sum_norm (n q : ℕ) (x b : ℝ) (hq : 1 ≤ q) :
    ‖S n x + (mq q : ℂ) * v n b‖ ≤ (Real.log 4 + 1) * n := by
  have hS : ‖S n x‖ ≤ Real.log 4 * n := by
    unfold S
    refine (norm_sum_le _ _).trans ?_
    simpa only [norm_mul, c1_prime_model_class_split_aux_norm_abelE, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (c1_prime_model_class_split_aux_w_nonneg _),
      c1_prime_model_theta_sum] using (Chebyshev.theta_le_log4_mul_x (x := n) (by positivity))
  have hv : ‖v n b‖ ≤ n := by
    unfold v
    refine (norm_sum_le _ _).trans ?_
    simp [c1_prime_model_class_split_aux_norm_abelE, Nat.card_Icc]
  have ht : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hm : ‖(mq q : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, mq, abs_div, abs_of_nonneg (Nat.cast_nonneg q.totient : (0 : ℝ) ≤ _)]
    apply (div_le_one (by linarith)).mpr
    exact le_trans (by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := q))) ht
  calc
    _ ≤ ‖S n x‖ + ‖(mq q : ℂ) * v n b‖ := norm_add_le _ _
    _ ≤ Real.log 4 * n + 1 * n := by
      rw [norm_mul]
      exact add_le_add hS (mul_le_mul hm hv (norm_nonneg _) zero_le_one)
    _ = _ := by ring

noncomputable def c1_prime_model_arc (n q a : ℕ) (b : ℝ) : ℂ :=
  ((mq q : ℂ) * v n b)^2 * e (-(n : ℝ) * ((a : ℝ)/q + b))

theorem c1_prime_model_integral_eq (n Q q : ℕ) (u : ℝ) :
    coeff n q * (∫ b in -(rad n Q q u)..(rad n Q q u), (v n b)^2 * e (-(n : ℝ)*b)) =
    ∑ a ∈ num q, ∫ b in -(rad n Q q u)..(rad n Q q u), c1_prime_model_arc n q a b := by
  unfold coeff
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro b _
  unfold c1_prime_model_arc
  rw [mul_add, c1_prime_model_class_split_aux_abelE_add]
  ring

theorem c1_prime_model_integrand_estimate (n q a : ℕ) (b B : ℝ)
    (hq : 1 ≤ q) (hb : ‖S n ((a : ℝ)/q+b) - (mq q : ℂ) * v n b‖ ≤ B) :
    ‖f n ((a : ℝ)/q+b) - c1_prime_model_arc n q a b‖ ≤ B * ((Real.log 4 + 1) * n) := by
  unfold f c1_prime_model_arc
  rw [← sub_mul, norm_mul, c1_prime_model_class_split_aux_norm_abelE, mul_one,
    sq_sub_sq, norm_mul]
  rw [mul_comm]
  exact mul_le_mul hb (c1_prime_model_sum_norm n q _ _ hq) (norm_nonneg _) ((norm_nonneg _).trans hb)

-- The total length at any one denominator is at most four times Q divided by n.
theorem c1_prime_model_integrate (n Q : ℕ) (u B : ℝ)
    (hn : 0 < n) (hu : 0 ≤ u) (hu' : u ≤ 2) (hB : 0 ≤ B)
    (hpoint : ∀ q ∈ den Q, ∀ a ∈ num q, ∀ b : ℝ, |b| ≤ rad n Q q u →
      ‖f n ((a : ℝ)/q+b) - c1_prime_model_arc n q a b‖ ≤ B) :
    |actual n Q u - model n Q u| ≤ 4 * B * Q^2 / n := by
  let X (q a : ℕ) := ∫ b in -(rad n Q q u)..(rad n Q q u), f n ((a : ℝ)/q+b)
  let Y (q a : ℕ) := ∫ b in -(rad n Q q u)..(rad n Q q u), c1_prime_model_arc n q a b
  have hqsum (q : ℕ) (hq : q ∈ den Q) :
      ‖∑ a ∈ num q, (X q a - Y q a)‖ ≤ 4 * B * Q / n := by
    have hq0 := (Finset.mem_Icc.mp hq).1
    have hqr : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q from hq0)
    have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
    have hrad : 0 ≤ rad n Q q u := by unfold rad; positivity
    have harc (a : ℕ) (ha : a ∈ num q) : ‖X q a - Y q a‖ ≤ B * (2 * rad n Q q u) := by
      have hf : Continuous (fun b : ℝ => f n ((a : ℝ)/q+b)) := by unfold f S e; fun_prop
      have hy : Continuous (c1_prime_model_arc n q a) := by
        unfold c1_prime_model_arc v e
        fun_prop
      dsimp only [X, Y]
      rw [← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hy.intervalIntegrable _ _)]
      have hh := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := -rad n Q q u) (b := rad n Q q u) (C := B)
        (f := fun b : ℝ => f n ((a : ℝ)/q+b) - c1_prime_model_arc n q a b) (by
          intro b hb
          rw [Set.uIoc_of_le (by linarith only [hrad])] at hb
          exact hpoint q hq a ha b (abs_le.mpr ⟨hb.1.le, hb.2⟩))
      simpa only [sub_neg_eq_add, abs_of_nonneg (add_nonneg hrad hrad), two_mul] using hh
    have hc : ((num q).card : ℝ) ≤ q := by
      exact_mod_cast (Finset.card_filter_le (Finset.range q) (fun a => a.Coprime q)).trans_eq
        (Finset.card_range q)
    calc
      _ ≤ ∑ a ∈ num q, ‖X q a - Y q a‖ := norm_sum_le _ _
      _ ≤ (num q).card * (B * (2 * rad n Q q u)) := by
        simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul _ _ _ harc
      _ ≤ q * (B * (2 * rad n Q q u)) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = 2 * B * u * Q / n := by unfold rad; field_simp
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ hnr.le
        exact mul_le_mul_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_left hu' hB])
          (Nat.cast_nonneg Q)
  have hm : model n Q u = (∑ q ∈ den Q, ∑ a ∈ num q, Y q a).re := by
    unfold model
    simp_rw [c1_prime_model_integral_eq]
    rfl
  rw [hm]
  change |(∑ q ∈ den Q, ∑ a ∈ num q, X q a).re - _| ≤ _
  rw [← Complex.sub_re, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ _ := Complex.abs_re_le_norm _
    _ ≤ ∑ q ∈ den Q, ‖∑ a ∈ num q, (X q a - Y q a)‖ := norm_sum_le _ _
    _ ≤ (den Q).card * (4 * B * Q / n) := by
      simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul _ _ _ hqsum
    _ = _ := by simp [den, Nat.card_Icc]; ring

/-- Geometry: for disjoint arcs the major-arc integral is the sum of the arc integrals. -/
theorem geo (n Q : ℕ) (u : ℝ) (hu0 : 0 ≤ u) (hu : u ≤ 2) (hQ : 2 * (2 * Q) ^ 2 < n) :
    P5Signed.major n Q u = P5Signed.actual n Q u := by
  have hf : Continuous (f n) := by unfold f S e; fun_prop
  unfold major actual
  apply congrArg Complex.re
  rw [c1_geometry_integral hu0 hu hQ hf (c1_geometry_periodic n)]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ => ?_
  rw [intervalIntegral.integral_comp_add_left, sub_eq_add_neg]

/-- Prime model without the window: the arc integrals against their model. -/
theorem pm : ∃ K : ℝ, 0 < K ∧ ∀ n Q : ℕ, ∀ u : ℝ, 2 ≤ n → 1 ≤ Real.log n → Q ≤ n → 0 ≤ u → u ≤ 2 →
    |P5Signed.actual n Q u - P5Signed.model n Q u| ≤
      K * Real.sqrt n * (Q : ℝ) ^ 3 * (Real.log n) ^ 2 := by
  obtain ⟨K, hK, hpoint⟩ := c1_prime_model_pointwise
  refine ⟨4*K*(Real.log 4+1), by positivity, ?_⟩
  intro n Q u hn hL hQn hu hu'
  have hn' : 0 < n := by omega
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn'.ne'
  let B := K * Real.sqrt n * (Real.log n)^2 * Q * ((Real.log 4 + 1) * n)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  apply (c1_prime_model_integrate n Q u B hn' hu hu' hB ?_).trans
  · apply le_of_eq
    dsimp [B]
    field_simp
  · intro q hq a ha b hb
    exact c1_prime_model_integrand_estimate n q a b _ (Finset.mem_Icc.mp hq).1
      (hpoint n Q q a u b hn hL hq hQn (Finset.mem_filter.mp ha).2 hu' hb)
end PCGap
-- END BODY C1

-- BEGIN BODY C2
namespace PCGap
open Finset Complex ArithmeticFunction
noncomputable section

-- The character identities below are adapted from JasperHuwww,
-- TwistedPrimeSumGRH.TwistedPrimeSumGRH, TwistedPrimeSumGRH.MajorArcGRH and
-- TwistedPrimeSumGRH.MajorArcSingular in the goldbach-grh-circle-toolkit repository
-- (through the series_tail and completion blocks of the merged signed-miss module).

theorem c2_ex_add (s t : ℝ) : P5Signed.e (s + t) = P5Signed.e s * P5Signed.e t := by
  unfold P5Signed.e; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem c2_ex_int (k : ℤ) : P5Signed.e k = 1 := by
  unfold P5Signed.e
  rw [Complex.exp_eq_one_iff]; exact ⟨k, by push_cast; ring⟩

theorem c2_ex_add_int (t : ℝ) (k : ℤ) : P5Signed.e (t + k) = P5Signed.e t := by
  rw [c2_ex_add, c2_ex_int, mul_one]

theorem c2_ex_nat_mul (n : ℕ) (t : ℝ) : P5Signed.e (n * t) = P5Signed.e t ^ n := by
  induction n with
  | zero => simp [P5Signed.e]
  | succ n ih => rw [pow_succ, ← ih, ← c2_ex_add]; congr 1; push_cast; ring

theorem c2_ex_eq_one_iff (t : ℝ) : P5Signed.e t = 1 ↔ ∃ k : ℤ, t = k := by
  unfold P5Signed.e
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h2 : ((t : ℂ)) * (2 * Real.pi * Complex.I) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [← hk]; push_cast; ring
    have := mul_right_cancel₀ hpi h2
    exact_mod_cast this
  · rintro ⟨k, rfl⟩; exact ⟨k, by push_cast; ring⟩

theorem c2_geom_ex_zero (m : ℕ) (t : ℝ) (hm : ∃ k : ℤ, (m : ℝ) * t = k) (hne : ¬ ∃ k : ℤ, t = k) :
    ∑ n ∈ range m, P5Signed.e (n * t) = 0 := by
  have hz : P5Signed.e t ≠ 1 := fun h => hne ((c2_ex_eq_one_iff t).mp h)
  have hzm : P5Signed.e t ^ m = 1 := by
    obtain ⟨k, hk⟩ := hm; rw [← c2_ex_nat_mul, hk, c2_ex_int]
  simp_rw [c2_ex_nat_mul]
  rw [geom_sum_eq hz, hzm, sub_self, zero_div]

theorem c2_aux_sum_moebius_dvd_eq (n q : ℕ) (hq : q ≠ 0) :
    ∑ d ∈ q.divisors, (if d ∣ n then (ArithmeticFunction.moebius d : ℂ) else 0) =
      if n.Coprime q then 1 else 0 := by
  rw [← Finset.sum_filter]
  have h1 : q.divisors.filter (fun d => d ∣ n) = (Nat.gcd n q).divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨hdq, _⟩, hdn⟩
      exact ⟨⟨hdn, hdq⟩, Nat.gcd_ne_zero_right hq⟩
    · rintro ⟨⟨hdn, hdq⟩, _⟩
      exact ⟨⟨hdq, hq⟩, hdn⟩
  rw [h1]
  have h2 := congrArg (fun f : ArithmeticFunction ℤ => f (Nat.gcd n q))
    ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h2
  have h3 : ∑ d ∈ (Nat.gcd n q).divisors, (ArithmeticFunction.moebius d : ℂ) =
      ((∑ d ∈ (Nat.gcd n q).divisors, ArithmeticFunction.moebius d : ℤ) : ℂ) := by
    push_cast
    rfl
  rw [h3, h2]
  unfold Nat.Coprime
  split_ifs <;> simp

theorem c2_aux_sum_filter_dvd_range {q d : ℕ} (hd : 0 < d) (hdq : d ∣ q) (f : ℕ → ℂ) :
    ∑ n ∈ (range q).filter (fun n => d ∣ n), f n = ∑ s ∈ range (q / d), f (d * s) := by
  obtain ⟨m, rfl⟩ := hdq
  rw [Nat.mul_div_cancel_left m hd]
  refine Finset.sum_nbij' (fun n : ℕ => n / d) (fun s : ℕ => d * s) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    simp only [Finset.mem_range]
    obtain ⟨hnq, k, rfl⟩ := hn
    rw [Nat.mul_div_cancel_left k hd]
    exact Nat.lt_of_mul_lt_mul_left hnq
  · intro s hs
    simp only [Finset.mem_range] at hs
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.mul_lt_mul_of_pos_left hs hd, Dvd.intro s rfl⟩
  · intro n hn
    simp only [Finset.mem_filter] at hn
    exact Nat.mul_div_cancel' hn.2
  · intro s _
    exact Nat.mul_div_cancel_left s hd
  · intro n hn
    simp only [Finset.mem_filter] at hn
    rw [Nat.mul_div_cancel' hn.2]

theorem c2_aux_sum_coprime_eq_sum_divisors {q : ℕ} (hq : q ≠ 0) (f : ℕ → ℂ) :
    ∑ n ∈ (range q).filter (fun n => n.Coprime q), f n =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) * ∑ s ∈ range (q / d), f (d * s) := by
  rw [Finset.sum_filter]
  have step1 : ∀ n ∈ range q, (if n.Coprime q then f n else 0) =
      ∑ d ∈ q.divisors, (if d ∣ n then (ArithmeticFunction.moebius d : ℂ) * f n else 0) := by
    intro n _
    have h1 : ∑ d ∈ q.divisors, (if d ∣ n then (ArithmeticFunction.moebius d : ℂ) * f n else 0) =
        (∑ d ∈ q.divisors, (if d ∣ n then (ArithmeticFunction.moebius d : ℂ) else 0)) * f n := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      split_ifs <;> simp
    rw [h1, c2_aux_sum_moebius_dvd_eq n q hq]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl step1, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  rw [Nat.mem_divisors] at hd
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd.1 (Nat.pos_of_ne_zero hq)
  rw [← Finset.sum_filter, ← Finset.mul_sum, c2_aux_sum_filter_dvd_range hd0 hd.1 f]

/-- The Ramanujan sum written with the additive characters. -/
def c2_cq (q : ℕ) (m : ℤ) : ℂ :=
  ∑ a ∈ (range q).filter (fun a => a.Coprime q), P5Signed.e (-((m : ℝ) * ((a : ℝ) / q)))

theorem c2_dvdId_apply (m : ℤ) (b : ℕ) : dvdId m b = if (b : ℤ) ∣ m then (b : ℝ) else 0 := rfl

theorem c2_isMultiplicative_dvdId (m : ℤ) : (dvdId m).IsMultiplicative := by
  refine ⟨by simp [c2_dvdId_apply], fun {a b} hab => ?_⟩
  simp only [c2_dvdId_apply]
  have hiff : (a : ℤ) * (b : ℤ) ∣ m ↔ (a : ℤ) ∣ m ∧ (b : ℤ) ∣ m := by
    constructor
    · intro h; exact ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩
    · rintro ⟨h1, h2⟩; exact (Nat.isCoprime_iff_coprime.mpr hab).mul_dvd h1 h2
  by_cases h1 : (a : ℤ) ∣ m <;> by_cases h2 : (b : ℤ) ∣ m <;>
    simp [Nat.cast_mul, hiff, h1, h2]

theorem c2_isMultiplicative_rr (m : ℤ) : (rr m).IsMultiplicative :=
  isMultiplicative_moebius.intCast.mul (c2_isMultiplicative_dvdId m)

theorem c2_rr_apply (m : ℤ) (q : ℕ) :
    rr m q = ∑ d ∈ q.divisors, ((moebius d : ℤ) : ℝ) * dvdId m (q / d) := by
  unfold rr
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun x y => ((moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) x * dvdId m y)]
  simp [intCoe_apply]

theorem c2_cq_eq_rr {q : ℕ} (hq : 0 < q) (m : ℤ) : c2_cq q m = ((rr m q : ℝ) : ℂ) := by
  unfold c2_cq
  rw [c2_aux_sum_coprime_eq_sum_divisors (by omega)
    (fun a : ℕ => P5Signed.e (-((m : ℝ) * ((a : ℝ) / q)))), c2_rr_apply]
  push_cast
  refine sum_congr rfl fun d hd => ?_
  congr 1
  obtain ⟨hdq, -⟩ := Nat.mem_divisors.mp hd
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  have hde : q = d * (q / d) := (Nat.mul_div_cancel' hdq).symm
  set e := q / d with he
  have he0 : 0 < e := Nat.div_pos (Nat.le_of_dvd hq hdq) hd0
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have heR : (0 : ℝ) < e := by exact_mod_cast he0
  have hfun : ∀ s : ℕ, P5Signed.e (-((m : ℝ) * ((d : ℝ) * (s : ℝ) / q))) =
      P5Signed.e ((s : ℝ) * (-(m : ℝ) / e)) := by
    intro s; congr 1; rw [hde]; push_cast; field_simp
  simp_rw [hfun]
  rw [c2_dvdId_apply]
  split_ifs with hdiv
  · obtain ⟨k, hk⟩ := hdiv
    have h1 : ∀ s : ℕ, P5Signed.e ((s : ℝ) * (-(m : ℝ) / e)) = 1 := by
      intro s
      rw [show (s : ℝ) * (-(m : ℝ) / e) = ((-(s * k) : ℤ) : ℝ) by
        rw [hk]; push_cast; field_simp]
      exact c2_ex_int _
    simp [h1]
  · rw [c2_geom_ex_zero e _ ⟨-m, by field_simp; push_cast; ring⟩ ?_]
    · simp
    · rintro ⟨k, hk⟩
      apply hdiv
      refine ⟨-k, ?_⟩
      have : (m : ℝ) = (e : ℝ) * (-(k : ℝ)) := by
        field_simp at hk; linarith
      exact_mod_cast this

theorem c2_gS_apply (m : ℤ) (q : ℕ) :
    gS m q = ((moebius q : ℤ) : ℝ) ^ 2 * rr m q / (q.totient : ℝ) ^ 2 := rfl

theorem gS_mult (m : ℤ) : (gS m).IsMultiplicative := by
  refine ⟨by simp [c2_gS_apply, (c2_isMultiplicative_rr m).map_one], fun {a b} hab => ?_⟩
  simp only [c2_gS_apply]
  rw [isMultiplicative_moebius.map_mul_of_coprime hab,
    (c2_isMultiplicative_rr m).map_mul_of_coprime hab, Nat.totient_mul hab]
  push_cast; ring

theorem gS_not_squarefree (m : ℤ) (q : ℕ) (h : ¬ Squarefree q) : gS m q = 0 := by
  rw [c2_gS_apply, ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
  simp

theorem gS_prime (m : ℤ) {p : ℕ} (hp : p.Prime) :
    gS m p = (if (p : ℤ) ∣ m then ((p : ℝ) - 1) else -1) / ((p : ℝ) - 1) ^ 2 := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have h1 : dvdId m 1 = 1 := by simp [c2_dvdId_apply]
  rw [c2_gS_apply, moebius_apply_prime hp, Nat.totient_prime hp, c2_rr_apply, Nat.Prime.sum_divisors hp,
    Nat.div_self hp.pos, Nat.div_one, moebius_apply_prime hp, moebius_apply_one, h1, c2_dvdId_apply,
    Nat.cast_sub hp.one_lt.le]
  split_ifs with h <;> push_cast <;> ring

theorem coeff_eq (n q : ℕ) (hq : 0 < q) : P5Signed.coeff n q = ((gS (n : ℤ) q : ℝ) : ℂ) := by
  unfold P5Signed.coeff P5Signed.num
  have h := c2_cq_eq_rr hq (n : ℤ)
  simp only [c2_cq, Int.cast_natCast, ← neg_mul] at h
  rw [h, c2_gS_apply, P5Signed.mq]
  push_cast
  ring

-- The second half: the Parseval bound for the exponential sum v.

theorem c2_norm_ex (t : ℝ) : ‖P5Signed.e t‖ = 1 := by
  unfold P5Signed.e; rw [Complex.norm_exp_ofReal_mul_I]

theorem c2_conj_ex (t : ℝ) : (starRingEnd ℂ) (P5Signed.e t) = P5Signed.e (-t) := by
  unfold P5Signed.e
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem c2_continuous_ex : Continuous P5Signed.e := by
  unfold P5Signed.e
  exact Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)

theorem c2_continuous_v (n : ℕ) : Continuous (P5Signed.v n) := by
  unfold P5Signed.v
  exact continuous_finsetSum _ fun k _ => c2_continuous_ex.comp (continuous_const.mul continuous_id)

theorem c2_integral_ex_int (k : ℤ) :
    ∫ η in (-(1 / 2 : ℝ))..(1 / 2), P5Signed.e ((k : ℝ) * η) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp [P5Signed.e]; norm_num
  · have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    have hc : ((2 * Real.pi * k : ℝ) : ℂ) * Complex.I ≠ 0 := by
      refine mul_ne_zero ?_ Complex.I_ne_zero
      exact_mod_cast mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hk'
    have hfun : (fun η : ℝ => P5Signed.e ((k : ℝ) * η)) =
        fun η : ℝ => Complex.exp ((((2 * Real.pi * k : ℝ) : ℂ) * Complex.I) * η) := by
      ext η; unfold P5Signed.e; congr 1; push_cast; ring
    rw [hfun, integral_exp_mul_complex hc]
    have e1 : Complex.exp ((((2 * Real.pi * k : ℝ) : ℂ) * Complex.I) * ((1 / 2 : ℝ) : ℂ)) =
        P5Signed.e ((k : ℝ) / 2) := by unfold P5Signed.e; congr 1; push_cast; ring
    have e2 : Complex.exp ((((2 * Real.pi * k : ℝ) : ℂ) * Complex.I) * ((-(1 / 2) : ℝ) : ℂ)) =
        P5Signed.e (-(k : ℝ) / 2) := by unfold P5Signed.e; congr 1; push_cast; ring
    rw [e1, e2]
    have e3 : P5Signed.e ((k : ℝ) / 2) = P5Signed.e (-(k : ℝ) / 2) := by
      rw [← c2_ex_add_int (-(k : ℝ) / 2) k]; congr 1; ring
    rw [e3, sub_self, zero_div]

/-- The squared norm of v as a double sum of characters. -/
theorem c2_norm_v_sq (n : ℕ) (b : ℝ) :
    ((‖P5Signed.v n b‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ Icc 1 n, ∑ j ∈ Icc 1 n, P5Signed.e ((((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * b) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj']
  unfold P5Signed.v
  rw [map_sum, Finset.sum_mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [c2_conj_ex, ← c2_ex_add]
  congr 1
  push_cast
  ring

/-- Parseval for v: the integral of the squared norm over a full period is the number of terms. -/
theorem c2_integral_norm_v_sq (n : ℕ) :
    ∫ b in (-(1 / 2 : ℝ))..(1 / 2), ‖P5Signed.v n b‖ ^ 2 = (n : ℝ) := by
  have hc : ∀ k : ℤ, Continuous fun η : ℝ => P5Signed.e ((k : ℝ) * η) :=
    fun k => c2_continuous_ex.comp (continuous_const.mul continuous_id)
  have hin : ∀ i ∈ Icc 1 n,
      (∑ j ∈ Icc 1 n, if (i : ℤ) = (j : ℤ) then (1 : ℂ) else 0) = 1 := by
    intro i hi
    simp only [Nat.cast_inj]
    rw [Finset.sum_ite_eq]
    simp [hi]
  have h : ((∫ b in (-(1 / 2 : ℝ))..(1 / 2), ‖P5Signed.v n b‖ ^ 2 : ℝ) : ℂ) = (n : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [c2_norm_v_sq]
    rw [intervalIntegral.integral_finsetSum fun i _ =>
      (continuous_finsetSum _ fun j _ => hc _).intervalIntegrable _ _]
    simp_rw [intervalIntegral.integral_finsetSum fun j _ => (hc _).intervalIntegrable _ _,
      c2_integral_ex_int, sub_eq_zero]
    rw [Finset.sum_congr rfl hin]
    simp
  exact_mod_cast h

/-- The integral over a symmetric window inside the period is at most n in norm. -/
theorem c2_norm_J_le (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) :
    ‖∫ b in -r..r, (P5Signed.v n b) ^ 2 * P5Signed.e (-(n : ℝ) * b)‖ ≤ (n : ℝ) := by
  have hcont : Continuous fun b : ℝ => ‖P5Signed.v n b‖ ^ 2 := ((c2_continuous_v n).norm).pow 2
  calc ‖∫ b in -r..r, (P5Signed.v n b) ^ 2 * P5Signed.e (-(n : ℝ) * b)‖
      ≤ ∫ b in -r..r, ‖(P5Signed.v n b) ^ 2 * P5Signed.e (-(n : ℝ) * b)‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by linarith)
    _ = ∫ b in -r..r, ‖P5Signed.v n b‖ ^ 2 := by
        refine intervalIntegral.integral_congr fun b _ => ?_
        simp only [norm_mul, norm_pow, c2_norm_ex, mul_one]
    _ ≤ ∫ b in (-(1 / 2 : ℝ))..(1 / 2), ‖P5Signed.v n b‖ ^ 2 :=
        intervalIntegral.integral_mono_interval (by linarith) (by linarith) hr
          (Filter.Eventually.of_forall fun b => by positivity) (hcont.intervalIntegrable _ _)
    _ = (n : ℝ) := c2_integral_norm_v_sq n

/-- The radius at u = 1 lies in [0, 1/2] when 2 Q ≤ n. -/
theorem c2_rad_bounds (n Q q : ℕ) (hn : 1 ≤ n) (hQ : 2 * Q ≤ n) (hq : 1 ≤ q) :
    0 ≤ P5Signed.rad n Q q 1 ∧ P5Signed.rad n Q q 1 ≤ 1 / 2 := by
  unfold P5Signed.rad
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ' : 2 * (Q : ℝ) ≤ n := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hpos : (0 : ℝ) < (q : ℝ) * n := by positivity
  have hqn : (n : ℝ) ≤ (q : ℝ) * n := by nlinarith
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hpos]
  linarith

/-- The model at u = 1 is at most n times the sum of the absolute coefficients. -/
theorem model_le (n Q : ℕ) (hn : 1 ≤ n) (hQ : 2 * Q ≤ n) :
    P5Signed.model n Q 1 ≤ (n : ℝ) * ∑ q ∈ Finset.Icc 1 Q, |gS (n : ℤ) q| := by
  unfold P5Signed.model P5Signed.den
  refine le_trans (Complex.re_le_norm _) (le_trans (norm_sum_le _ _) ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q hq => ?_
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
  obtain ⟨h0, h1⟩ := c2_rad_bounds n Q q hn hQ hq1
  rw [norm_mul, coeff_eq n q hq1, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (c2_norm_J_le n h0 h1) (abs_nonneg _)

end
end PCGap
-- END BODY C2

-- BEGIN BODY C3
namespace PCGap
open Finset
noncomputable section

/-! ### The set of primes up to y and the primorial -/

theorem c3_mem_PP {y p : ℕ} : p ∈ PP y ↔ p ≤ y ∧ p.Prime := by
  simp only [PP, mem_filter, mem_range, Nat.lt_succ_iff]

theorem c3_PP_prime {y p : ℕ} (hp : p ∈ PP y) : p.Prime := (c3_mem_PP.mp hp).2

theorem c3_PP_mono {y z : ℕ} (h : y ≤ z) : PP y ⊆ PP z := by
  intro p hp
  have h1 := c3_mem_PP.mp hp
  exact c3_mem_PP.mpr ⟨h1.1.trans h, h1.2⟩

theorem c3_Icc_eq (y : ℕ) : (Finset.Icc 2 y).filter Nat.Prime = PP y := by
  ext p
  simp only [PP, mem_filter, mem_Icc, mem_range]
  constructor
  · rintro ⟨⟨_, h⟩, hp⟩
    exact ⟨by omega, hp⟩
  · rintro ⟨h, hp⟩
    exact ⟨⟨hp.two_le, by omega⟩, hp⟩

theorem c3_prim_eq (y : ℕ) : prim y = ∏ p ∈ PP y, p := by
  unfold prim
  rw [c3_Icc_eq]

theorem c3_prim_eq_primorial (y : ℕ) : prim y = primorial y := by
  rw [c3_prim_eq]
  rfl

theorem c3_primeFactors_prim (y : ℕ) : (prim y).primeFactors = PP y := by
  rw [c3_prim_eq]
  exact Nat.primeFactors_prod (fun p hp => c3_PP_prime hp)

theorem c3_prim_ne_zero (y : ℕ) : prim y ≠ 0 := by
  rw [c3_prim_eq]
  exact Finset.prod_ne_zero_iff.mpr (fun p hp => (c3_PP_prime hp).ne_zero)

theorem c3_xw_pos {p : ℕ} (hp : p.Prime) : 0 < xw p := by
  unfold xw
  have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  exact one_div_pos.mpr (by linarith)

theorem c3_G_nonneg (y : ℕ) : 0 ≤ G (PP y) := by
  unfold G
  exact Finset.prod_nonneg (fun p hp => by linarith [c3_xw_pos (c3_PP_prime hp)])

/-! ### The singular series of the primorial -/

/-- The defect of a factor of the twin product is at most 1 / (k - 1) ^ 2. -/
theorem c3_twin_defect (k : ℕ) : 1 - P5Signed.twin k ≤ 1 / ((k : ℝ) - 1) ^ 2 := by
  unfold P5Signed.twin
  split_ifs with h
  · linarith
  · have h0 : (0 : ℝ) ≤ 1 / ((k : ℝ) - 1) ^ 2 := by positivity
    linarith

/-- The finite products over range N tend to the infinite product. -/
theorem c3_tendsto :
    Filter.Tendsto (fun N : ℕ => ∏ k ∈ range N, P5Signed.twin k) Filter.atTop
      (nhds (∏' p : ℕ, P5Signed.twin p)) :=
  P5Signed.ProductProof.twin_convergence.1.hasProd.tendsto_prod_nat

/-- A finite product of numbers 1 - a i with a i in [0, 1] is at least 1 minus the sum. -/
theorem c3_prod_ge (s : Finset ℕ) (a : ℕ → ℝ) (h0 : ∀ i ∈ s, 0 ≤ a i)
    (h1 : ∀ i ∈ s, a i ≤ 1) : 1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    have hj0 : 0 ≤ a j := h0 j (mem_insert_self _ _)
    have ih' : 1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) :=
      ih (fun i hi => h0 i (mem_insert_of_mem hi)) (fun i hi => h1 i (mem_insert_of_mem hi))
    have hP : ∏ i ∈ s, (1 - a i) ≤ 1 :=
      Finset.prod_le_one₀ (fun i hi => sub_nonneg.mpr (h1 i (mem_insert_of_mem hi)))
        (fun i hi => by linarith [h0 i (mem_insert_of_mem hi)])
    have hm : 0 ≤ a j * (1 - ∏ i ∈ s, (1 - a i)) := mul_nonneg hj0 (sub_nonneg.mpr hP)
    nlinarith

/-- One step of the telescoping bound. -/
theorem c3_tele_step (x : ℝ) (hx : 1 < x) : 1 / x ^ 2 ≤ 1 / (x - 1) - 1 / x := by
  have h1 : 0 < x - 1 := by linarith
  have h0 : 0 < x := by linarith
  rw [div_sub_div _ _ h1.ne' h0.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- The telescoping bound for the sum of 1 / (k - 1) ^ 2 over y < k < N. -/
theorem c3_tele (y : ℕ) (hy : 3 ≤ y) (N : ℕ) (hN : y + 1 ≤ N) :
    ∑ k ∈ Ico (y + 1) N, 1 / ((k : ℝ) - 1) ^ 2 ≤ 1 / ((y : ℝ) - 1) - 1 / ((N : ℝ) - 2) := by
  induction N, hN using Nat.le_induction with
  | base =>
    have e : ((y + 1 : ℕ) : ℝ) - 2 = (y : ℝ) - 1 := by
      push_cast
      ring
    rw [Finset.Ico_self, Finset.sum_empty, e]
    linarith
  | succ N hN ih =>
    rw [Finset.sum_Ico_succ_top hN]
    have h4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 4 ≤ N)
    have hstep := c3_tele_step ((N : ℝ) - 1) (by linarith)
    have e : ((N + 1 : ℕ) : ℝ) - 2 = (N : ℝ) - 1 := by
      push_cast
      ring
    have e2 : (N : ℝ) - 1 - 1 = (N : ℝ) - 2 := by ring
    rw [e]
    rw [e2] at hstep
    linarith

/-- The same sum is at most 1 / (y - 1). -/
theorem c3_tele_le (y : ℕ) (hy : 3 ≤ y) (N : ℕ) (hN : y + 1 ≤ N) :
    ∑ k ∈ Ico (y + 1) N, 1 / ((k : ℝ) - 1) ^ 2 ≤ 1 / ((y : ℝ) - 1) := by
  have h4 := c3_tele y hy N hN
  have h5 : (0 : ℝ) ≤ 1 / ((N : ℝ) - 2) := by
    have h6 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 4 ≤ N)
    exact div_nonneg (by norm_num) (by linarith)
  linarith

/-- The product of the factors over y < k < N is at least 1 - 1 / (y - 1). -/
theorem c3_tail (y : ℕ) (hy : 3 ≤ y) (N : ℕ) (hN : y + 1 ≤ N) :
    1 - 1 / ((y : ℝ) - 1) ≤ ∏ k ∈ Ico (y + 1) N, P5Signed.twin k := by
  have h1 : 1 - ∑ k ∈ Ico (y + 1) N, (1 - P5Signed.twin k) ≤
      ∏ k ∈ Ico (y + 1) N, (1 - (1 - P5Signed.twin k)) :=
    c3_prod_ge (Ico (y + 1) N) (fun k => 1 - P5Signed.twin k)
      (fun k _ => sub_nonneg.mpr (P5Signed.ProductProof.twin_unit k).2)
      (fun k _ => by linarith [(P5Signed.ProductProof.twin_unit k).1])
  have h2 : ∏ k ∈ Ico (y + 1) N, (1 - (1 - P5Signed.twin k)) =
      ∏ k ∈ Ico (y + 1) N, P5Signed.twin k :=
    Finset.prod_congr rfl (fun k _ => by ring)
  have h3 : ∑ k ∈ Ico (y + 1) N, (1 - P5Signed.twin k) ≤
      ∑ k ∈ Ico (y + 1) N, 1 / ((k : ℝ) - 1) ^ 2 :=
    Finset.sum_le_sum (fun k _ => c3_twin_defect k)
  have h4 := c3_tele_le y hy N hN
  rw [h2] at h1
  linarith

/-- The product of the factors up to y is nonnegative. -/
theorem c3_head_nonneg (y : ℕ) : 0 ≤ ∏ k ∈ range (y + 1), P5Signed.twin k :=
  Finset.prod_nonneg (fun k _ => (P5Signed.ProductProof.twin_unit k).1)

/-- The infinite product is at least the product up to y times 1 - 1 / (y - 1). -/
theorem c3_C0_ge (y : ℕ) (hy : 3 ≤ y) :
    (∏ k ∈ range (y + 1), P5Signed.twin k) * (1 - 1 / ((y : ℝ) - 1)) ≤
      ∏' p : ℕ, P5Signed.twin p := by
  refine ge_of_tendsto c3_tendsto ?_
  filter_upwards [Filter.eventually_ge_atTop (y + 1)] with N hN
  rw [← Finset.prod_range_mul_prod_Ico P5Signed.twin hN]
  exact mul_le_mul_of_nonneg_left (c3_tail y hy N hN) (c3_head_nonneg y)

/-- The infinite product is at most the product up to y. -/
theorem c3_C0_le (y : ℕ) :
    ∏' p : ℕ, P5Signed.twin p ≤ ∏ k ∈ range (y + 1), P5Signed.twin k := by
  refine le_of_tendsto c3_tendsto ?_
  filter_upwards [Filter.eventually_ge_atTop (y + 1)] with N hN
  rw [← Finset.prod_range_mul_prod_Ico P5Signed.twin hN]
  have h1 : ∏ k ∈ Ico (y + 1) N, P5Signed.twin k ≤ 1 :=
    Finset.prod_le_one₀ (fun k _ => (P5Signed.ProductProof.twin_unit k).1)
      (fun k _ => (P5Signed.ProductProof.twin_unit k).2)
  exact mul_le_of_le_one_right (c3_head_nonneg y) h1

/-- The local identity (1 - 1 / (x - 1) ^ 2) (x - 1) / (x - 2) = 1 + 1 / (x - 1). -/
theorem c3_factor_real (x : ℝ) (hx : 3 ≤ x) :
    (1 - 1 / (x - 1) ^ 2) * ((x - 1) / (x - 2)) = 1 + 1 / (x - 1) := by
  have h1 : x - 1 ≠ 0 := (by linarith : (0 : ℝ) < x - 1).ne'
  have h2 : x - 2 ≠ 0 := (by linarith : (0 : ℝ) < x - 2).ne'
  field_simp
  ring

/-- The primes up to y are 2 and the primes p with 2 < p up to y. -/
theorem c3_primes_split (y : ℕ) (hy : 2 ≤ y) :
    (range (y + 1)).filter Nat.Prime =
      insert 2 ((range (y + 1)).filter (fun p => Nat.Prime p ∧ 2 < p)) := by
  ext p
  simp only [mem_filter, mem_range, mem_insert]
  constructor
  · rintro ⟨h1, h2⟩
    rcases Nat.lt_or_ge 2 p with h | h
    · exact Or.inr ⟨h1, h2, h⟩
    · exact Or.inl (le_antisymm h h2.two_le)
  · rintro (h | ⟨h1, h2, _⟩)
    · subst h
      exact ⟨by omega, Nat.prime_two⟩
    · exact ⟨h1, h2⟩

/-- The finite identity: 2 times the factors up to y times the local factors of the singular
series is the product of 1 + 1 / (p - 1) over the primes up to y. -/
theorem c3_finite (y : ℕ) (hy : 2 ≤ y) :
    2 * (∏ k ∈ range (y + 1), P5Signed.twin k) *
      ∏ p ∈ (prim y).primeFactors.filter (fun p => 2 < p),
        ((p : ℝ) - 1) / ((p : ℝ) - 2) = G (PP y) := by
  have hT : (prim y).primeFactors.filter (fun p => 2 < p) =
      (range (y + 1)).filter (fun p => Nat.Prime p ∧ 2 < p) := by
    rw [c3_primeFactors_prim, PP, Finset.filter_filter]
  have hF : ∏ k ∈ range (y + 1), P5Signed.twin k =
      ∏ k ∈ (range (y + 1)).filter (fun p => Nat.Prime p ∧ 2 < p),
        (1 - 1 / ((k : ℝ) - 1) ^ 2) := by
    rw [Finset.prod_filter]
    rfl
  have hE : G (PP y) = 2 * ∏ p ∈ (range (y + 1)).filter (fun p => Nat.Prime p ∧ 2 < p),
      (1 + 1 / ((p : ℝ) - 1)) := by
    unfold G PP
    rw [c3_primes_split y hy, Finset.prod_insert (by simp)]
    unfold xw
    norm_num
  rw [hT, hF, hE, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl (fun p hp => ?_)
  have h2 : 2 < p := (Finset.mem_filter.mp hp).2.2
  have h3n : 3 ≤ p := by omega
  exact c3_factor_real (p : ℝ) (by exact_mod_cast h3n)

/-- The real arithmetic behind the two bounds of the singular series. -/
theorem c3_ss_arith (H C F t s : ℝ) (hF : 0 ≤ F) (hH : 0 ≤ H) (h1 : H * t ≤ C) (h2 : C ≤ H)
    (hs : s ≤ t) : 2 * H * F * s ≤ 2 * C * F ∧ 2 * C * F ≤ 2 * H * F := by
  have h3 : H * s ≤ C := (mul_le_mul_of_nonneg_left hs hH).trans h1
  have h4 : H * s * F ≤ C * F := mul_le_mul_of_nonneg_right h3 hF
  have h5 : C * F ≤ H * F := mul_le_mul_of_nonneg_right h2 hF
  constructor
  · linarith
  · linarith

/-! ### The absolute sum of a multiplicative function of singular-series type -/

/-- The majorant weight at a prime: 1 / (p - 1) up to y and 1 / (p - 1) ^ 2 above y. -/
def c3_h (y p : ℕ) : ℝ := if p ≤ y then xw p else xw p ^ 2

theorem c3_h_nonneg (y : ℕ) {p : ℕ} (hp : p.Prime) : 0 ≤ c3_h y p := by
  unfold c3_h
  split_ifs with h
  · exact (c3_xw_pos hp).le
  · exact sq_nonneg _

theorem c3_h_low {y p : ℕ} (hp : p ≤ y) : c3_h y p = xw p := by
  simp only [c3_h, hp, ↓reduceIte]

theorem c3_h_high {y p : ℕ} (hp : y < p) : c3_h y p = 1 / ((p : ℝ) - 1) ^ 2 := by
  have hn : ¬ p ≤ y := by omega
  simp only [c3_h, hn, ↓reduceIte, xw]
  rw [one_div, one_div, inv_pow]

theorem c3_abs_le_h (g : ArithmeticFunction ℝ) (y : ℕ)
    (h1 : ∀ p, p.Prime → p ≤ y → g p = xw p)
    (h2 : ∀ p, p.Prime → y < p → |g p| ≤ xw p ^ 2) {p : ℕ} (hp : p.Prime) :
    |g p| ≤ c3_h y p := by
  unfold c3_h
  split_ifs with h
  · rw [h1 p hp h, abs_of_pos (c3_xw_pos hp)]
  · exact h2 p hp (by omega)

/-- A multiplicative function at a squarefree number is the product over its prime factors. -/
theorem c3_abs_sqfree (g : ArithmeticFunction ℝ) (hg : g.IsMultiplicative) {q : ℕ}
    (hq : Squarefree q) : |g q| = ∏ p ∈ q.primeFactors, |g p| := by
  rw [← Finset.abs_prod,
    ← hg.map_prod_of_subset_primeFactors q q.primeFactors (Finset.Subset.refl _),
    Nat.prod_primeFactors_of_squarefree hq]

/-- Step 1: the sum over the moduli up to Q is at most the sum of the majorant over the sets of
primes up to y + Q with product at most Q. -/
theorem c3_step1 (g : ArithmeticFunction ℝ) (hg : g.IsMultiplicative)
    (hsq : ∀ q, ¬ Squarefree q → g q = 0) (y : ℕ)
    (h1 : ∀ p, p.Prime → p ≤ y → g p = xw p)
    (h2 : ∀ p, p.Prime → y < p → |g p| ≤ xw p ^ 2) (Q : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q, |g q| ≤
      ∑ T ∈ (PP (y + Q)).powerset.filter (fun T => ¬ Q < ∏ p ∈ T, p), ∏ p ∈ T, c3_h y p := by
  have e1 : ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree, |g q| = ∑ q ∈ Finset.Icc 1 Q, |g q| := by
    apply Finset.sum_filter_of_ne
    intro q _ hne
    by_contra hns
    exact hne (by rw [hsq q hns, abs_zero])
  have e2 : ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree, |g q| ≤
      ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree, ∏ p ∈ q.primeFactors, c3_h y p := by
    apply Finset.sum_le_sum
    intro q hq
    rw [c3_abs_sqfree g hg (mem_filter.mp hq).2]
    exact Finset.prod_le_prod₀ (fun p _ => abs_nonneg _)
      (fun p hp => c3_abs_le_h g y h1 h2 (Nat.prime_of_mem_primeFactors hp))
  have hinj : Set.InjOn Nat.primeFactors (((Finset.Icc 1 Q).filter Squarefree : Finset ℕ) : Set ℕ) := by
    intro a ha b hb hab
    have ha' : Squarefree a := (mem_filter.mp (Finset.mem_coe.mp ha)).2
    have hb' : Squarefree b := (mem_filter.mp (Finset.mem_coe.mp hb)).2
    calc a = ∏ p ∈ a.primeFactors, p := (Nat.prod_primeFactors_of_squarefree ha').symm
      _ = ∏ p ∈ b.primeFactors, p := by rw [hab]
      _ = b := Nat.prod_primeFactors_of_squarefree hb'
  have e3 : ∑ T ∈ ((Finset.Icc 1 Q).filter Squarefree).image Nat.primeFactors,
      ∏ p ∈ T, c3_h y p =
      ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree, ∏ p ∈ q.primeFactors, c3_h y p :=
    Finset.sum_image hinj
  have e4 : ∑ T ∈ ((Finset.Icc 1 Q).filter Squarefree).image Nat.primeFactors,
      ∏ p ∈ T, c3_h y p ≤
      ∑ T ∈ (PP (y + Q)).powerset.filter (fun T => ¬ Q < ∏ p ∈ T, p), ∏ p ∈ T, c3_h y p := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro T hT
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hT
      obtain ⟨hq1, hq2⟩ := mem_filter.mp hq
      have hqQ : q ≤ Q := (mem_Icc.mp hq1).2
      refine mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩
      · intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hle := Nat.le_of_mem_primeFactors hp
        exact c3_mem_PP.mpr ⟨by omega, hpp⟩
      · rw [Nat.prod_primeFactors_of_squarefree hq2]
        omega
    · intro T hT _
      have hTU := mem_powerset.mp (mem_filter.mp hT).1
      exact Finset.prod_nonneg (fun p hp => c3_h_nonneg y (c3_PP_prime (hTU hp)))
  linarith

/-- Step 2: the sets inside the primes up to y give the low part of the divisor sum; the other sets
are bounded by the full sum over the larger set of primes minus the full sum over the primes up to
y. -/
theorem c3_step2 (y Q : ℕ) :
    ∑ T ∈ (PP (y + Q)).powerset.filter (fun T => ¬ Q < ∏ p ∈ T, p), ∏ p ∈ T, c3_h y p ≤
      (G (PP y) - Hi y Q) + (∏ p ∈ PP (y + Q), (1 + c3_h y p) - G (PP y)) := by
  have hsub : PP y ⊆ PP (y + Q) := c3_PP_mono (Nat.le_add_right y Q)
  have hGA : ∑ T ∈ (PP y).powerset, ∏ p ∈ T, c3_h y p = G (PP y) := by
    unfold G
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl (fun T hT => ?_)
    refine Finset.prod_congr rfl (fun p hp => ?_)
    exact c3_h_low (c3_mem_PP.mp (mem_powerset.mp hT hp)).1
  rw [← Finset.sum_filter_add_sum_filter_not
    ((PP (y + Q)).powerset.filter (fun T => ¬ Q < ∏ p ∈ T, p)) (fun T => T ⊆ PP y)]
  apply add_le_add
  · have hset : ((PP (y + Q)).powerset.filter (fun T => ¬ Q < ∏ p ∈ T, p)).filter
        (fun T => T ⊆ PP y) = (PP y).powerset.filter (fun T => ¬ Q < ∏ p ∈ T, p) := by
      ext T
      simp only [mem_filter, mem_powerset]
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩
        exact ⟨h3, h2⟩
      · rintro ⟨h3, h2⟩
        exact ⟨⟨h3.trans hsub, h2⟩, h3⟩
    rw [hset]
    have hval : ∑ T ∈ (PP y).powerset.filter (fun T => ¬ Q < ∏ p ∈ T, p), ∏ p ∈ T, c3_h y p =
        ∑ T ∈ (PP y).powerset.filter (fun T => ¬ Q < ∏ p ∈ T, p), ∏ p ∈ T, xw p := by
      refine Finset.sum_congr rfl (fun T hT => ?_)
      refine Finset.prod_congr rfl (fun p hp => ?_)
      exact c3_h_low (c3_mem_PP.mp (mem_powerset.mp (mem_filter.mp hT).1 hp)).1
    have hsplit := Finset.sum_filter_add_sum_filter_not (PP y).powerset
      (fun T => Q < ∏ p ∈ T, p) (fun T => ∏ p ∈ T, xw p)
    have hG : G (PP y) = ∑ T ∈ (PP y).powerset, ∏ p ∈ T, xw p := Finset.prod_one_add (PP y)
    rw [hval]
    unfold Hi
    linarith
  · have hsubset : ((PP (y + Q)).powerset.filter (fun T => ¬ Q < ∏ p ∈ T, p)).filter
        (fun T => ¬ T ⊆ PP y) ⊆ (PP (y + Q)).powerset \ (PP y).powerset := by
      intro T hT
      obtain ⟨hT1, hT2⟩ := mem_filter.mp hT
      exact mem_sdiff.mpr ⟨(mem_filter.mp hT1).1, fun hc => hT2 (mem_powerset.mp hc)⟩
    have hnn : ∀ T ∈ (PP (y + Q)).powerset \ (PP y).powerset,
        T ∉ ((PP (y + Q)).powerset.filter (fun T => ¬ Q < ∏ p ∈ T, p)).filter
          (fun T => ¬ T ⊆ PP y) → 0 ≤ ∏ p ∈ T, c3_h y p := by
      intro T hT _
      have hTU := mem_powerset.mp (mem_sdiff.mp hT).1
      exact Finset.prod_nonneg (fun p hp => c3_h_nonneg y (c3_PP_prime (hTU hp)))
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsubset hnn
    have h2 := Finset.sum_sdiff (Finset.powerset_mono.mpr hsub)
      (f := fun T => ∏ p ∈ T, c3_h y p)
    have h3 : ∏ p ∈ PP (y + Q), (1 + c3_h y p) =
        ∑ T ∈ (PP (y + Q)).powerset, ∏ p ∈ T, c3_h y p := Finset.prod_one_add (PP (y + Q))
    linarith

/-- The exponential on [0, 1/2] is at most 1 + 2 t. -/
theorem c3_exp_bound (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : Real.exp t ≤ 1 + 2 * t := by
  have h2 := Real.exp_bound_div_one_sub_of_interval h0 (by linarith)
  have h3 : 1 / (1 - t) ≤ 1 + 2 * t := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg h0 (by linarith : (0 : ℝ) ≤ 1 - 2 * t)]
  linarith

/-- Step 3: the product of the majorant factors over the primes up to y + Q is at most the product
over the primes up to y times 1 + 2 / (y - 1). -/
theorem c3_step3 (y Q : ℕ) (hy : 3 ≤ y) :
    ∏ p ∈ PP (y + Q), (1 + c3_h y p) ≤ G (PP y) * (1 + 2 / ((y : ℝ) - 1)) := by
  have hsub : PP y ⊆ PP (y + Q) := c3_PP_mono (Nat.le_add_right y Q)
  have hy3 : (3 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have hA : ∏ p ∈ PP y, (1 + c3_h y p) = G (PP y) := by
    unfold G
    refine Finset.prod_congr rfl (fun p hp => ?_)
    rw [c3_h_low (c3_mem_PP.mp hp).1]
  have hgt : ∀ p ∈ PP (y + Q) \ PP y, y < p := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := mem_sdiff.mp hp
    by_contra hc
    exact hp2 (c3_mem_PP.mpr ⟨by omega, c3_PP_prime hp1⟩)
  have hB : ∏ p ∈ PP (y + Q) \ PP y, (1 + c3_h y p) =
      ∏ p ∈ PP (y + Q) \ PP y, (1 + 1 / ((p : ℝ) - 1) ^ 2) := by
    refine Finset.prod_congr rfl (fun p hp => ?_)
    rw [c3_h_high (hgt p hp)]
  have hsum : ∑ p ∈ PP (y + Q) \ PP y, 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / ((y : ℝ) - 1) := by
    have hss : PP (y + Q) \ PP y ⊆ Ico (y + 1) (y + Q + 1) := by
      intro p hp
      have h1 := hgt p hp
      have h2 := (c3_mem_PP.mp (mem_sdiff.mp hp).1).1
      exact mem_Ico.mpr ⟨by omega, by omega⟩
    have h1 : ∑ p ∈ PP (y + Q) \ PP y, 1 / ((p : ℝ) - 1) ^ 2 ≤
        ∑ k ∈ Ico (y + 1) (y + Q + 1), 1 / ((k : ℝ) - 1) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hss (fun k _ _ => by positivity)
    exact h1.trans (c3_tele_le y hy (y + Q + 1) (by omega))
  have hsum0 : 0 ≤ ∑ p ∈ PP (y + Q) \ PP y, 1 / ((p : ℝ) - 1) ^ 2 :=
    Finset.sum_nonneg (fun p _ => by positivity)
  have hhalf : 1 / ((y : ℝ) - 1) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hP : ∏ p ∈ PP (y + Q) \ PP y, (1 + c3_h y p) ≤ 1 + 2 / ((y : ℝ) - 1) := by
    rw [hB]
    have h1 := Real.prod_one_add_le_exp_sum (PP (y + Q) \ PP y)
      (f := fun p : ℕ => 1 / ((p : ℝ) - 1) ^ 2) (fun p => by positivity)
    have h2 := c3_exp_bound _ hsum0 (hsum.trans hhalf)
    have h3 : 2 / ((y : ℝ) - 1) = 2 * (1 / ((y : ℝ) - 1)) := by ring
    rw [h3]
    linarith
  rw [← Finset.prod_sdiff hsub, hA, mul_comm]
  exact mul_le_mul_of_nonneg_left hP (c3_G_nonneg y)

/-! ### The four statements of the component -/

/-- A multiplicative function supported on squarefree numbers, equal to 1/(p-1) at the primes up to y
and at most 1/(p-1)^2 in absolute value at the larger primes: its absolute sum up to Q is at most the
full divisor sum of the primorial, times 1 + 2/(y-1), minus the part of that sum above Q. -/
theorem arith_bound (g : ArithmeticFunction ℝ) (hg : g.IsMultiplicative)
    (hsq : ∀ q, ¬ Squarefree q → g q = 0) (y : ℕ) (hy : 3 ≤ y)
    (h1 : ∀ p, p.Prime → p ≤ y → g p = xw p)
    (h2 : ∀ p, p.Prime → y < p → |g p| ≤ xw p ^ 2) (Q : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q, |g q| ≤ G (PP y) * (1 + 2 / ((y : ℝ) - 1)) - Hi y Q := by
  have s1 := c3_step1 g hg hsq y h1 h2 Q
  have s2 := c3_step2 y Q
  have s3 := c3_step3 y Q hy
  linarith

/-- The singular series of the primorial against the full divisor sum. -/
theorem ss_bounds (y : ℕ) (hy : 3 ≤ y) :
    G (PP y) * (1 - 2 / (y : ℝ)) ≤ P5Signed.ss (prim y) ∧ P5Signed.ss (prim y) ≤ G (PP y) := by
  have hF : 0 ≤ ∏ p ∈ (prim y).primeFactors.filter (fun p => 2 < p),
      ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    refine Finset.prod_nonneg (fun p hp => ?_)
    have h2 : 2 < p := (Finset.mem_filter.mp hp).2
    have h3n : 3 ≤ p := by omega
    have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h3n
    exact div_nonneg (by linarith) (by linarith)
  have hfin := c3_finite y (by omega)
  have hy3 : (3 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have hcmp : 1 - 2 / (y : ℝ) ≤ 1 - 1 / ((y : ℝ) - 1) := by
    have h : 1 / ((y : ℝ) - 1) ≤ 2 / (y : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    linarith
  have h := c3_ss_arith _ _ _ _ _ hF (c3_head_nonneg y) (c3_C0_ge y hy) (c3_C0_le y) hcmp
  unfold P5Signed.ss
  rw [← hfin]
  exact h

theorem prim_facts (y : ℕ) (hy : 2 ≤ y) :
    Even (prim y) ∧ (∀ p : ℕ, p.Prime → ((p : ℤ) ∣ ((prim y : ℕ) : ℤ) ↔ p ≤ y)) ∧ prim y ≤ 4 ^ y := by
  refine ⟨?_, ?_, ?_⟩
  · rw [even_iff_two_dvd, c3_prim_eq]
    exact Finset.dvd_prod_of_mem _ (c3_mem_PP.mpr ⟨hy, Nat.prime_two⟩)
  · intro p hp
    rw [Int.natCast_dvd_natCast]
    constructor
    · intro h
      have hm : p ∈ (prim y).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, h, c3_prim_ne_zero y⟩
      rw [c3_primeFactors_prim] at hm
      exact (c3_mem_PP.mp hm).1
    · intro h
      rw [c3_prim_eq]
      exact Finset.dvd_prod_of_mem _ (c3_mem_PP.mpr ⟨h, hp⟩)
  · rw [c3_prim_eq_primorial]
    exact primorial_le_four_pow y

theorem G_ge_one (y : ℕ) : 1 ≤ G (PP y) := by
  unfold G
  exact Finset.one_le_prod₀ (fun p hp => by linarith [c3_xw_pos (c3_PP_prime hp)])

end
end PCGap
-- END BODY C3

-- BEGIN BODY C4
namespace PCGap
open Finset
open ErdosStraus.PrimeEstimates.Mertens (primesUpTo mem_primesUpTo primeReciprocalSum
  mertensSecondConstant mertensSecond)
noncomputable section

/-- The k-th elementary symmetric sum of the weights x over the set P. -/
def c4_es (x : ℕ → ℝ) (P : Finset ℕ) (k : ℕ) : ℝ := ∑ T ∈ P.powersetCard k, ∏ p ∈ T, x p

theorem c4_es_zero (x : ℕ → ℝ) (P : Finset ℕ) : c4_es x P 0 = 1 := by
  simp [c4_es]

theorem c4_es_empty (x : ℕ → ℝ) (k : ℕ) : c4_es x ∅ (k + 1) = 0 := by
  unfold c4_es
  rw [Finset.powersetCard_eq_empty.mpr (by simp), Finset.sum_empty]

theorem c4_es_nonneg {x : ℕ → ℝ} {P : Finset ℕ} (hx : ∀ p ∈ P, 0 ≤ x p) (k : ℕ) :
    0 ≤ c4_es x P k :=
  Finset.sum_nonneg fun _ hT => Finset.prod_nonneg fun p hp =>
    hx p ((Finset.mem_powersetCard.mp hT).1 hp)

/-- The recursion of the elementary symmetric sums when one element is added to the set. -/
theorem c4_es_insert (x : ℕ → ℝ) {P : Finset ℕ} {a : ℕ} (ha : a ∉ P) (k : ℕ) :
    c4_es x (insert a P) (k + 1) = c4_es x P (k + 1) + x a * c4_es x P k := by
  have hdis : Disjoint (P.powersetCard (k + 1)) ((P.powersetCard k).image (insert a)) := by
    rw [Finset.disjoint_left]
    intro T hT hT'
    obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hT'
    exact ha ((Finset.mem_powersetCard.mp hT).1 (Finset.mem_insert_self a U))
  have hinj : ∀ T ∈ P.powersetCard k, ∀ U ∈ P.powersetCard k,
      insert a T = insert a U → T = U := by
    intro T hT U hU h
    have haT : a ∉ T := fun h => ha ((Finset.mem_powersetCard.mp hT).1 h)
    have haU : a ∉ U := fun h => ha ((Finset.mem_powersetCard.mp hU).1 h)
    rw [← Finset.erase_insert haT, ← Finset.erase_insert haU, h]
  unfold c4_es
  rw [Finset.powersetCard_succ_insert ha, Finset.sum_union hdis, Finset.sum_image hinj,
    Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro T hT
  have haT : a ∉ T := fun h => ha ((Finset.mem_powersetCard.mp hT).1 h)
  rw [Finset.prod_insert haT]

/-- The real inequality behind the step of the recursion. -/
theorem c4_step_real {E0 E1 E2 a S δ κ : ℝ} (ha : 0 ≤ a) (haδ : a ≤ δ) (hE0 : 0 ≤ E0)
    (h1 : E1 * (S - (κ + 1) * δ) ≤ (κ + 1 + 1) * E2) (h0 : E0 * (S - κ * δ) ≤ (κ + 1) * E1) :
    (E1 + a * E0) * (a + S - (κ + 1) * δ) ≤ (κ + 1 + 1) * (E2 + a * E1) := by
  have h2 : a * E0 * (a - δ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha hE0) (by linarith)
  have h3 : a * (E0 * (S - κ * δ)) ≤ a * ((κ + 1) * E1) := mul_le_mul_of_nonneg_left h0 ha
  nlinarith [h1, h2, h3]

/-- The inequality between consecutive elementary symmetric sums of nonnegative weights that are
all at most δ: e_k (S - k δ) ≤ (k + 1) e_(k+1), with S the sum of the weights. -/
theorem c4_es_step {x : ℕ → ℝ} {δ : ℝ} (P : Finset ℕ) (hx : ∀ p ∈ P, 0 ≤ x p)
    (hδ : ∀ p ∈ P, x p ≤ δ) (k : ℕ) :
    c4_es x P k * (∑ p ∈ P, x p - (k : ℝ) * δ) ≤ ((k : ℝ) + 1) * c4_es x P (k + 1) := by
  induction P using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp [c4_es_zero, c4_es_empty]
    | succ k => simp [c4_es_empty]
  | insert a P ha ih =>
    have hxP : ∀ p ∈ P, 0 ≤ x p := fun p hp => hx p (Finset.mem_insert_of_mem hp)
    have hδP : ∀ p ∈ P, x p ≤ δ := fun p hp => hδ p (Finset.mem_insert_of_mem hp)
    have hxa := hx a (Finset.mem_insert_self a P)
    have hδa := hδ a (Finset.mem_insert_self a P)
    rw [Finset.sum_insert ha]
    cases k with
    | zero =>
      have h0 := ih hxP hδP 0
      rw [c4_es_zero] at h0
      rw [c4_es_insert x ha 0, c4_es_zero, c4_es_zero]
      simp only [Nat.cast_zero, zero_mul, sub_zero, zero_add, one_mul] at h0 ⊢
      linarith
    | succ k =>
      have h1 := ih hxP hδP (k + 1)
      have h0 := ih hxP hδP k
      rw [c4_es_insert x ha (k + 1), c4_es_insert x ha k]
      push_cast at h1 ⊢
      exact c4_step_real hxa hδa (c4_es_nonneg hxP k) h1 h0

/-- The real inequality behind the lower bound of the elementary symmetric sums. -/
theorem c4_lower_real {S δ κ E0 E1 F : ℝ} (hS : 0 ≤ S) (hκ : 0 ≤ κ) (hF : 0 ≤ F)
    (h1 : F ≤ E0) (h2 : E0 * (S - κ * δ) ≤ (κ + 1) * E1) (h3 : κ * δ ≤ S / 2) :
    F * (S / 2) / (κ + 1) ≤ E1 := by
  rw [div_le_iff₀ (by linarith)]
  have h4 : F * (S / 2) ≤ E0 * (S - κ * δ) :=
    mul_le_mul h1 (by linarith) (by linarith) (hF.trans h1)
  linarith

/-- The lower bound of the elementary symmetric sums: e_k ≥ (S / 2) ^ k / k! as long as
k δ ≤ S / 2. -/
theorem c4_es_lower {x : ℕ → ℝ} {δ : ℝ} (P : Finset ℕ) (hx : ∀ p ∈ P, 0 ≤ x p)
    (hδ : ∀ p ∈ P, x p ≤ δ) (hδ0 : 0 ≤ δ) (K : ℕ)
    (hK : (K : ℝ) * δ ≤ (∑ p ∈ P, x p) / 2) (k : ℕ) (hk : k ≤ K) :
    ((∑ p ∈ P, x p) / 2) ^ k / (k.factorial : ℝ) ≤ c4_es x P k := by
  induction k with
  | zero => simp [c4_es_zero]
  | succ k ih =>
    have h1 := ih (by omega)
    have h2 := c4_es_step P hx hδ k
    have hkK : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : k ≤ K)
    have h3 : (k : ℝ) * δ ≤ (∑ p ∈ P, x p) / 2 :=
      (mul_le_mul_of_nonneg_right hkK hδ0).trans hK
    have hS : 0 ≤ ∑ p ∈ P, x p := Finset.sum_nonneg hx
    have hF : 0 ≤ ((∑ p ∈ P, x p) / 2) ^ k / (k.factorial : ℝ) := by positivity
    have h4 := c4_lower_real hS (Nat.cast_nonneg k) hF h1 h2 h3
    have h5 : ((∑ p ∈ P, x p) / 2) ^ (k + 1) / ((k + 1).factorial : ℝ) =
        ((∑ p ∈ P, x p) / 2) ^ k / (k.factorial : ℝ) * ((∑ p ∈ P, x p) / 2) / ((k : ℝ) + 1) := by
      rw [Nat.factorial_succ, pow_succ]
      push_cast
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hk2 : (k.factorial : ℝ) ≠ 0 := by positivity
      field_simp
    rw [h5]
    exact h4

/-- Sets of the form T0 ∪ T1 with T0 inside s0 and T1 from a family of subsets of P, for s0 and P
disjoint: the sum of the multiplicative weight over a family containing all of them is at least the
product of the two sums. -/
theorem c4_union_sum {x : ℕ → ℝ} {s0 P : Finset ℕ} (hd : Disjoint s0 P)
    {A F : Finset (Finset ℕ)} (hA : ∀ T ∈ A, T ⊆ P)
    (hF : ∀ T0 ∈ s0.powerset, ∀ T1 ∈ A, T0 ∪ T1 ∈ F)
    (hx : ∀ T ∈ F, 0 ≤ ∏ p ∈ T, x p) :
    (∑ T0 ∈ s0.powerset, ∏ p ∈ T0, x p) * (∑ T1 ∈ A, ∏ p ∈ T1, x p) ≤
      ∑ T ∈ F, ∏ p ∈ T, x p := by
  have key : ∀ X ∈ s0.powerset ×ˢ A, (X.1 ∪ X.2) \ P = X.1 ∧ (X.1 ∪ X.2) ∩ P = X.2 := by
    intro X hX
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hX
    have h1' := Finset.mem_powerset.mp h1
    have h2' := hA _ h2
    constructor
    · ext p
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨h | h, hp⟩
        · exact h
        · exact absurd (h2' h) hp
      · intro h
        exact ⟨Or.inl h, fun hp => Finset.disjoint_left.mp hd (h1' h) hp⟩
    · ext p
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, hp⟩
        · exact absurd hp (Finset.disjoint_left.mp hd (h1' h))
        · exact h
      · intro h
        exact ⟨Or.inr h, h2' h⟩
  have hinj : ∀ X ∈ s0.powerset ×ˢ A, ∀ Y ∈ s0.powerset ×ˢ A,
      X.1 ∪ X.2 = Y.1 ∪ Y.2 → X = Y := by
    intro X hX Y hY hXY
    have hX' := key X hX
    have hY' := key Y hY
    rw [hXY] at hX'
    exact Prod.ext (hX'.1.symm.trans hY'.1) (hX'.2.symm.trans hY'.2)
  have hsub : (s0.powerset ×ˢ A).image (fun X : Finset ℕ × Finset ℕ => X.1 ∪ X.2) ⊆ F := by
    intro T hT
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hX
    exact hF _ h1 _ h2
  calc (∑ T0 ∈ s0.powerset, ∏ p ∈ T0, x p) * (∑ T1 ∈ A, ∏ p ∈ T1, x p)
      = ∑ X ∈ s0.powerset ×ˢ A, (∏ p ∈ X.1, x p) * ∏ p ∈ X.2, x p := by
        rw [Finset.sum_mul_sum, Finset.sum_product]
    _ = ∑ X ∈ s0.powerset ×ˢ A, ∏ p ∈ X.1 ∪ X.2, x p := by
        apply Finset.sum_congr rfl
        intro X hX
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hX
        rw [Finset.prod_union]
        exact Finset.disjoint_of_subset_left (Finset.mem_powerset.mp h1)
          (Finset.disjoint_of_subset_right (hA _ h2) hd)
    _ = ∑ T ∈ (s0.powerset ×ˢ A).image (fun X : Finset ℕ × Finset ℕ => X.1 ∪ X.2),
          ∏ p ∈ T, x p := (Finset.sum_image (f := fun T => ∏ p ∈ T, x p) hinj).symm
    _ ≤ ∑ T ∈ F, ∏ p ∈ T, x p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun T hT _ => hx T hT)

theorem c4_xw_nonneg {p : ℕ} (hp : 1 ≤ p) : 0 ≤ xw p := by
  unfold xw
  have h : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  exact div_nonneg zero_le_one (by linarith)

theorem c4_xw_bounds {p : ℕ} (hp : 2 ≤ p) : 1 / (p : ℝ) ≤ xw p ∧ xw p ≤ 2 / (p : ℝ) := by
  unfold xw
  have h : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  constructor
  · exact one_div_le_one_div_of_le (by linarith) (by linarith)
  · rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith

theorem c4_mem_PP {y p : ℕ} : p ∈ PP y ↔ p ≤ y ∧ p.Prime := by
  unfold PP
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h, hp⟩
    exact ⟨by omega, hp⟩
  · rintro ⟨h, hp⟩
    exact ⟨by omega, hp⟩

/-- A product of K natural numbers that are all at least m is at least m ^ K. -/
theorem c4_prod_ge {T : Finset ℕ} {m K : ℕ} (hT : T.card = K) (h : ∀ p ∈ T, m ≤ p) :
    m ^ K ≤ ∏ p ∈ T, p := by
  rw [← hT, ← Finset.prod_const]
  exact Finset.prod_le_prod h

/-- The part of the divisor sum above Q is at least the product of the whole sum over the
complement of P and the K-th elementary symmetric sum over P, as soon as every product of K
members of P exceeds Q. -/
theorem c4_hi_lower {y Q K : ℕ} {P : Finset ℕ} (hP : P ⊆ PP y)
    (hQ : ∀ T ∈ P.powersetCard K, Q < ∏ p ∈ T, p) :
    G (PP y \ P) * c4_es xw P K ≤ Hi y Q := by
  unfold G Hi c4_es
  rw [Finset.prod_one_add]
  apply c4_union_sum Finset.sdiff_disjoint
  · intro T hT
    exact (Finset.mem_powersetCard.mp hT).1
  · intro T0 hT0 T1 hT1
    have h0 : T0 ⊆ PP y \ P := Finset.mem_powerset.mp hT0
    have h1 : T1 ⊆ P := (Finset.mem_powersetCard.mp hT1).1
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.union_subset (h0.trans Finset.sdiff_subset) (h1.trans hP), ?_⟩
    refine lt_of_lt_of_le (hQ T1 hT1) ?_
    apply Finset.prod_le_prod_of_subset_of_one_le Finset.subset_union_right
    intro p hp _
    rcases Finset.mem_union.mp hp with h | h
    · exact (c4_mem_PP.mp (Finset.sdiff_subset (h0 h))).2.one_lt.le
    · exact (c4_mem_PP.mp (hP (h1 h))).2.one_lt.le
  · intro T hT
    have hT' := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    exact Finset.prod_nonneg fun p hp => c4_xw_nonneg (c4_mem_PP.mp (hT' hp)).2.one_lt.le

theorem c4_G_split {y : ℕ} {P : Finset ℕ} (hP : P ⊆ PP y) : G (PP y) = G (PP y \ P) * G P := by
  unfold G
  exact (Finset.prod_sdiff hP).symm

theorem c4_G_nonneg {s : Finset ℕ} (hs : ∀ p ∈ s, 1 ≤ p) : 0 ≤ G s := by
  unfold G
  exact Finset.prod_nonneg fun p hp => by
    have := c4_xw_nonneg (hs p hp)
    linarith

theorem c4_G_le_exp {s : Finset ℕ} (hs : ∀ p ∈ s, 1 ≤ p) :
    G s ≤ Real.exp (∑ p ∈ s, xw p) := by
  unfold G
  rw [Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro p hp
    have := c4_xw_nonneg (hs p hp)
    linarith
  · intro p _
    have := Real.add_one_le_exp (xw p)
    linarith

/-- The sum of 1 / p over the primes in (a, b]. -/
def c4_rec (a b : ℕ) : ℝ := ∑ p ∈ (Ioc a b).filter Nat.Prime, 1 / (p : ℝ)

/-- The sum of 1 / p over the primes in (a, b] is a difference of two sums over the primes up
to b and up to a. -/
theorem c4_rec_eq {a b : ℕ} (hab : a ≤ b) :
    c4_rec a b = primeReciprocalSum b - primeReciprocalSum a := by
  have hsub : primesUpTo a ⊆ primesUpTo b := fun p hp =>
    mem_primesUpTo.mpr ⟨(mem_primesUpTo.mp hp).1, (mem_primesUpTo.mp hp).2.trans hab⟩
  have hset : (Ioc a b).filter Nat.Prime = primesUpTo b \ primesUpTo a := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, mem_primesUpTo]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      refine ⟨⟨hp, h2⟩, fun h => ?_⟩
      have h3 := h.2
      omega
    · rintro ⟨⟨hp, h2⟩, h3⟩
      refine ⟨⟨?_, h2⟩, hp⟩
      by_contra hle
      exact h3 ⟨hp, by omega⟩
  unfold c4_rec primeReciprocalSum
  rw [hset]
  apply eq_sub_of_add_eq
  exact Finset.sum_sdiff hsub

/-- The gap of the logarithm between two consecutive exponents. -/
theorem c4_gap_real {κ : ℝ} (h1 : 1 ≤ κ) :
    1 / (κ + 1) ≤ Real.log (κ + 1) - Real.log κ ∧ Real.log (κ + 1) - Real.log κ ≤ 1 / κ := by
  have hκ : (0 : ℝ) < κ := by linarith
  have hκ1 : (0 : ℝ) < κ + 1 := by linarith
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hκ1 hκ)
  rw [Real.log_div hκ1.ne' hκ.ne', inv_div] at h
  have h2 : 1 - κ / (κ + 1) = 1 / (κ + 1) := by
    field_simp
    ring
  have h3 := Real.log_le_sub_one_of_pos (div_pos hκ1 hκ)
  rw [Real.log_div hκ1.ne' hκ.ne'] at h3
  have h4 : (κ + 1) / κ - 1 = 1 / κ := by
    field_simp
    ring
  constructor <;> linarith

/-- The two error terms of the theorem of Mertens at the exponents κ and κ + 1, once the logarithm
of the base is at least 8 C. -/
theorem c4_err_real {C L κ : ℝ} (hC : 0 < C) (hL : 8 * C ≤ L) (hκ : 1 ≤ κ) :
    C / (κ * L) ≤ 1 / (4 * (κ + 1)) ∧ C / ((κ + 1) * L) ≤ 1 / (4 * (κ + 1)) := by
  have hL0 : (0 : ℝ) < L := by linarith
  have hκ0 : (0 : ℝ) < κ := by linarith
  have hκ1 : (0 : ℝ) < κ + 1 := by linarith
  constructor
  · rw [div_le_div_iff₀ (mul_pos hκ0 hL0) (by linarith)]
    have h1 : κ * (8 * C) ≤ κ * L := mul_le_mul_of_nonneg_left hL hκ0.le
    have h2 : 0 ≤ C * (κ - 1) := mul_nonneg hC.le (by linarith)
    linarith
  · rw [div_le_div_iff₀ (mul_pos hκ1 hL0) (by linarith)]
    have h1 : (κ + 1) * (8 * C) ≤ (κ + 1) * L := mul_le_mul_of_nonneg_left hL hκ1.le
    have h2 : 0 ≤ C * (κ + 1) := mul_nonneg hC.le hκ1.le
    linarith

/-- The theorem of Mertens at a power of a natural number. -/
theorem c4_at_pow {C : ℝ}
    (hM : ∀ x : ℝ, 2 ≤ x →
      |primeReciprocalSum ⌊x⌋₊ - (Real.log (Real.log x) + mertensSecondConstant)| ≤
        C / Real.log x)
    {z : ℕ} (hz : 2 ≤ z) {k : ℕ} (hk : 1 ≤ k) :
    |primeReciprocalSum (z ^ k) -
        (Real.log (k : ℝ) + Real.log (Real.log (z : ℝ)) + mertensSecondConstant)| ≤
      C / ((k : ℝ) * Real.log (z : ℝ)) := by
  have hz' : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hx : (2 : ℝ) ≤ ((z ^ k : ℕ) : ℝ) := by
    have h2 : 2 ≤ z ^ k := hz.trans (Nat.le_self_pow (by omega) z)
    exact_mod_cast h2
  have h := hM ((z ^ k : ℕ) : ℝ) hx
  rw [Nat.floor_natCast] at h
  have hlog : Real.log ((z ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log (z : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
  have hL : 0 < Real.log (z : ℝ) := Real.log_pos (by linarith)
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [hlog, Real.log_mul hk'.ne' hL.ne'] at h
  exact h

/-- The real inequality behind one range: two estimates of Mertens, the gap of the logarithm
and the two error terms. -/
theorem c4_fin_real {P1 P2 l1 l2 ll M e1 e2 κ : ℝ} (hκ : 2 ≤ κ)
    (h1 : |P1 - (l1 + ll + M)| ≤ e1) (h2 : |P2 - (l2 + ll + M)| ≤ e2)
    (hgap1 : 1 / (κ + 1) ≤ l2 - l1) (hgap2 : l2 - l1 ≤ 1 / κ)
    (he1 : e1 ≤ 1 / (4 * (κ + 1))) (he2 : e2 ≤ 1 / (4 * (κ + 1))) :
    1 / (2 * (κ + 1)) ≤ P2 - P1 ∧ P2 - P1 ≤ 1 := by
  obtain ⟨h1a, h1b⟩ := abs_le.mp h1
  obtain ⟨h2a, h2b⟩ := abs_le.mp h2
  have hk : 1 / (2 * (κ + 1)) = 1 / (κ + 1) - 2 * (1 / (4 * (κ + 1))) := by
    field_simp
    ring
  have hk2 : 1 / κ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hκ
  have hk3 : 1 / (4 * (κ + 1)) ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  constructor <;> linarith

/-- One range of primes, for a base whose logarithm is at least 8 C. -/
theorem c4_range {C : ℝ} (hC : 0 < C)
    (hM : ∀ x : ℝ, 2 ≤ x →
      |primeReciprocalSum ⌊x⌋₊ - (Real.log (Real.log x) + mertensSecondConstant)| ≤
        C / Real.log x)
    {z : ℕ} (hz : 2 ≤ z) (hL : 8 * C ≤ Real.log (z : ℝ)) {k : ℕ} (hk : 2 ≤ k) :
    1 / (2 * ((k : ℝ) + 1)) ≤ c4_rec (z ^ k) (z ^ (k + 1)) ∧
      c4_rec (z ^ k) (z ^ (k + 1)) ≤ 1 := by
  have hle : z ^ k ≤ z ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [c4_rec_eq hle]
  have h1 := c4_at_pow hM hz (k := k) (by omega)
  have h2 := c4_at_pow hM hz (k := k + 1) (by omega)
  have hc : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by
    push_cast
    ring
  rw [hc] at h2
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  obtain ⟨hg1, hg2⟩ := c4_gap_real (κ := (k : ℝ)) (by linarith)
  obtain ⟨he1, he2⟩ := c4_err_real (κ := (k : ℝ)) hC hL (by linarith)
  exact c4_fin_real hk2 h1 h2 hg1 hg2 he1 he2

/-- The theorem of Mertens for the primes between two consecutive powers: for every large z and
every k from 2 on, the sum of 1 / p over the primes in (z ^ k, z ^ (k + 1)] lies between
1 / (2 (k + 1)) and 1. -/
theorem c4_mertens : ∃ z₀ : ℕ, 2 ≤ z₀ ∧ ∀ z : ℕ, z₀ ≤ z → ∀ k : ℕ, 2 ≤ k →
    (1 / (2 * ((k : ℝ) + 1)) ≤ c4_rec (z ^ k) (z ^ (k + 1)) ∧
      c4_rec (z ^ k) (z ^ (k + 1)) ≤ 1) := by
  obtain ⟨C, hC, hM⟩ := mertensSecond
  refine ⟨max 2 ⌈Real.exp (8 * C)⌉₊, le_max_left _ _, ?_⟩
  intro z hz k hk
  have hz2 : 2 ≤ z := (le_max_left _ _).trans hz
  have hzc : ⌈Real.exp (8 * C)⌉₊ ≤ z := (le_max_right _ _).trans hz
  have hzc' : ((⌈Real.exp (8 * C)⌉₊ : ℕ) : ℝ) ≤ (z : ℝ) := by exact_mod_cast hzc
  have hexp : Real.exp (8 * C) ≤ (z : ℝ) := (Nat.le_ceil _).trans hzc'
  have hzpos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hL : 8 * C ≤ Real.log (z : ℝ) := (Real.le_log_iff_exp_le hzpos).mpr hexp
  exact c4_range hC hM hz2 hL hk

/-- The sum of the weights over the primes of a range against the sum of 1 / p. -/
theorem c4_S_bounds (a b : ℕ) :
    c4_rec a b ≤ ∑ p ∈ (Ioc a b).filter Nat.Prime, xw p ∧
      ∑ p ∈ (Ioc a b).filter Nat.Prime, xw p ≤ 2 * c4_rec a b := by
  unfold c4_rec
  constructor
  · apply Finset.sum_le_sum
    intro p hp
    exact (c4_xw_bounds (Finset.mem_filter.mp hp).2.two_le).1
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have h := (c4_xw_bounds (Finset.mem_filter.mp hp).2.two_le).2
    calc xw p ≤ 2 / (p : ℝ) := h
      _ = 2 * (1 / (p : ℝ)) := by ring

/-- Every natural number lies between two consecutive r-th powers. -/
theorem c4_root (r : ℕ) (hr : 1 ≤ r) (y : ℕ) : ∃ z : ℕ, z ^ r ≤ y ∧ y < (z + 1) ^ r := by
  induction y with
  | zero =>
    refine ⟨0, ?_, ?_⟩
    · rw [zero_pow (by omega)]
    · simp
  | succ y ih =>
    obtain ⟨z, h1, h2⟩ := ih
    by_cases h : y + 1 < (z + 1) ^ r
    · exact ⟨z, by omega, h⟩
    · refine ⟨z + 1, by omega, ?_⟩
      have h3 : (z + 1) ^ r < (z + 1 + 1) ^ r := Nat.pow_lt_pow_left (by omega) (by omega)
      omega

/-- The cutoff against a power of z: with y below (z + 1) ^ (B + 2) and z above 2 ^ ((B + 3) B),
every Q up to (2 y + 1) ^ B is below z ^ ((B + 1) (B + 1)). -/
theorem c4_cut {B z y Q : ℕ} (hz : (2 ^ (B + 3)) ^ B < z) (hy : y < (z + 1) ^ (B + 2))
    (hQ : Q ≤ (2 * y + 1) ^ B) : Q < (z ^ (B + 1)) ^ (B + 1) := by
  have hz1 : 1 ≤ z := by omega
  have h1 : (z + 1) ^ (B + 2) ≤ (2 * z) ^ (B + 2) := Nat.pow_le_pow_left (by omega) _
  have h2 : 2 * y + 1 ≤ 2 ^ (B + 3) * z ^ (B + 2) := by
    have h3 : (2 * z) ^ (B + 2) = 2 ^ (B + 2) * z ^ (B + 2) := mul_pow _ _ _
    have h4 : 2 ^ (B + 3) * z ^ (B + 2) = 2 * (2 ^ (B + 2) * z ^ (B + 2)) := by ring
    omega
  have h5 : 0 < (z ^ (B + 2)) ^ B := by positivity
  calc Q ≤ (2 * y + 1) ^ B := hQ
    _ ≤ (2 ^ (B + 3) * z ^ (B + 2)) ^ B := Nat.pow_le_pow_left h2 B
    _ = (2 ^ (B + 3)) ^ B * (z ^ (B + 2)) ^ B := mul_pow _ _ _
    _ < z * (z ^ (B + 2)) ^ B := mul_lt_mul_of_pos_right hz h5
    _ = (z ^ (B + 1)) ^ (B + 1) := by ring

/-- The largest weight against half of the sum of the weights. -/
theorem c4_delta_real {K r z S : ℝ} (hr : 0 < r) (hz : 8 * r * K ≤ z)
    (hz0 : 0 < z) (hS : 1 / (2 * r) ≤ S) : K * (2 / z) ≤ S / 2 := by
  have h1 : K * (2 / z) ≤ 1 / (4 * r) := by
    rw [mul_div_assoc', div_le_div_iff₀ hz0 (by positivity)]
    linarith
  have h2 : 1 / (4 * r) = 1 / (2 * r) / 2 := by
    field_simp
    ring
  linarith

/-- The last real step of the tail estimate. -/
theorem c4_final_real {c0 A GP E H e2 : ℝ} (hc0 : 0 ≤ c0) (hA : 0 ≤ A) (he2 : 0 < e2)
    (hGP : GP ≤ e2) (hE : c0 ≤ E) (hH : A * E ≤ H) : c0 / e2 * (A * GP) ≤ H := by
  have h0 : 0 ≤ c0 / e2 * A := mul_nonneg (div_nonneg hc0 he2.le) hA
  have h1 : c0 / e2 * A * GP ≤ c0 / e2 * A * e2 := mul_le_mul_of_nonneg_left hGP h0
  have h2 : c0 / e2 * A * e2 = A * c0 := by
    field_simp
  have h3 : A * c0 ≤ A * E := mul_le_mul_of_nonneg_left hE hA
  have h4 : c0 / e2 * (A * GP) = c0 / e2 * A * GP := by ring
  linarith

/-- The tail estimate for one y, with all conditions on the root z of y spelled out. -/
theorem c4_core {B z y Q : ℕ} (hz2 : 2 ≤ z) (hz8 : 8 * (B + 2) * (B + 1) ≤ z)
    (hzc : (2 ^ (B + 3)) ^ B < z) (hzy : z ^ (B + 2) ≤ y) (hyz : y < (z + 1) ^ (B + 2))
    (hQ : Q ≤ (2 * y + 1) ^ B)
    (hm1 : 1 / (2 * ((B : ℝ) + 2)) ≤ c4_rec (z ^ (B + 1)) (z ^ (B + 2)))
    (hm2 : c4_rec (z ^ (B + 1)) (z ^ (B + 2)) ≤ 1) :
    (1 / (4 * ((B : ℝ) + 2))) ^ (B + 1) / ((B + 1).factorial : ℝ) / Real.exp 2 * G (PP y) ≤
      Hi y Q := by
  have hmem : ∀ p ∈ (Ioc (z ^ (B + 1)) (z ^ (B + 2))).filter Nat.Prime,
      p.Prime ∧ z ^ (B + 1) < p ∧ p ≤ z ^ (B + 2) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp
    exact ⟨hp.2, hp.1.1, hp.1.2⟩
  have hPsub : (Ioc (z ^ (B + 1)) (z ^ (B + 2))).filter Nat.Prime ⊆ PP y := fun p hp =>
    c4_mem_PP.mpr ⟨(hmem p hp).2.2.trans hzy, (hmem p hp).1⟩
  have hcut : Q < (z ^ (B + 1)) ^ (B + 1) := c4_cut hzc hyz hQ
  have hQT : ∀ T ∈ ((Ioc (z ^ (B + 1)) (z ^ (B + 2))).filter Nat.Prime).powersetCard (B + 1),
      Q < ∏ p ∈ T, p := by
    intro T hT
    obtain ⟨hTP, hTc⟩ := Finset.mem_powersetCard.mp hT
    exact lt_of_lt_of_le hcut (c4_prod_ge hTc fun p hp => (hmem p (hTP hp)).2.1.le)
  have hH := c4_hi_lower hPsub hQT
  have hx : ∀ p ∈ (Ioc (z ^ (B + 1)) (z ^ (B + 2))).filter Nat.Prime, 0 ≤ xw p :=
    fun p hp => c4_xw_nonneg (hmem p hp).1.one_lt.le
  have hzpos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hδ : ∀ p ∈ (Ioc (z ^ (B + 1)) (z ^ (B + 2))).filter Nat.Prime, xw p ≤ 2 / (z : ℝ) := by
    intro p hp
    obtain ⟨hpp, hp1, _⟩ := hmem p hp
    have hzp : z ≤ p := (Nat.le_self_pow (by omega) z).trans hp1.le
    have hzp' : (z : ℝ) ≤ (p : ℝ) := by exact_mod_cast hzp
    exact (c4_xw_bounds hpp.two_le).2.trans
      (div_le_div_of_nonneg_left (by norm_num) hzpos hzp')
  obtain ⟨hS1, hS2⟩ := c4_S_bounds (z ^ (B + 1)) (z ^ (B + 2))
  have hSlow := hm1.trans hS1
  have hSup : ∑ p ∈ (Ioc (z ^ (B + 1)) (z ^ (B + 2))).filter Nat.Prime, xw p ≤ 2 :=
    hS2.trans (by linarith)
  have hz8' : 8 * ((B : ℝ) + 2) * ((B + 1 : ℕ) : ℝ) ≤ (z : ℝ) := by
    have h : ((8 * (B + 2) * (B + 1) : ℕ) : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz8
    push_cast at h ⊢
    linarith
  have hKδ := c4_delta_real (by positivity) hz8' hzpos hSlow
  have hE := c4_es_lower _ hx hδ (by positivity) (B + 1) hKδ (B + 1) le_rfl
  have hE' : (1 / (4 * ((B : ℝ) + 2))) ^ (B + 1) / ((B + 1).factorial : ℝ) ≤
      c4_es xw ((Ioc (z ^ (B + 1)) (z ^ (B + 2))).filter Nat.Prime) (B + 1) := by
    refine le_trans ?_ hE
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    have h2 : 1 / (4 * ((B : ℝ) + 2)) = 1 / (2 * ((B : ℝ) + 2)) / 2 := by
      field_simp
      ring
    linarith
  have hGP : G ((Ioc (z ^ (B + 1)) (z ^ (B + 2))).filter Nat.Prime) ≤ Real.exp 2 :=
    (c4_G_le_exp fun p hp => (hmem p hp).1.one_lt.le).trans (Real.exp_le_exp.mpr hSup)
  have hA : 0 ≤ G (PP y \ (Ioc (z ^ (B + 1)) (z ^ (B + 2))).filter Nat.Prime) :=
    c4_G_nonneg fun p hp => (c4_mem_PP.mp (Finset.sdiff_subset hp)).2.one_lt.le
  rw [c4_G_split hPsub]
  exact c4_final_real (by positivity) hA (Real.exp_pos 2) hGP hE' hH

/-- The part of the divisor sum above a cutoff of size (2y+1)^B is a positive proportion of the whole. -/
theorem tail_lower (B : ℕ) (hB : 2 ≤ B) :
    ∃ c : ℝ, 0 < c ∧ ∃ Y : ℕ, ∀ y ≥ Y, ∀ Q : ℕ, Q ≤ (2 * y + 1) ^ B → c * G (PP y) ≤ Hi y Q := by
  obtain ⟨z₀, hz₀, hmert⟩ := c4_mertens
  refine ⟨(1 / (4 * ((B : ℝ) + 2))) ^ (B + 1) / ((B + 1).factorial : ℝ) / Real.exp 2,
    by positivity,
    (z₀ + 8 * (B + 2) * (B + 1) + (2 ^ (B + 3)) ^ B + 1) ^ (B + 2), ?_⟩
  intro y hy Q hQ
  obtain ⟨z, hz1, hz2⟩ := c4_root (B + 2) (by omega) y
  have hzZ : z₀ + 8 * (B + 2) * (B + 1) + (2 ^ (B + 3)) ^ B + 1 ≤ z := by
    by_contra hlt
    have h1 : z + 1 ≤ z₀ + 8 * (B + 2) * (B + 1) + (2 ^ (B + 3)) ^ B + 1 := by omega
    have h2 := Nat.pow_le_pow_left h1 (B + 2)
    omega
  obtain ⟨hm1, hm2⟩ := hmert z (by omega) (B + 1) (by omega)
  have hc : ((B + 1 : ℕ) : ℝ) + 1 = (B : ℝ) + 2 := by
    push_cast
    ring
  rw [hc] at hm1
  exact c4_core (by omega) (by omega) (by omega) hz1 hz2 hQ hm1 hm2

/-- The real inequality behind the window: a real x with x ^ 14 at least 2 ^ 112 and a number f
between x - 1 and x. -/
theorem c4_window_real {x f : ℝ} (hx : 0 ≤ x) (h : (2 : ℝ) ^ 112 ≤ x ^ 14) (hf1 : f ≤ x)
    (hf0 : 0 ≤ f) (hf2 : x < f + 1) : x ^ 14 ≤ f ^ 16 ∧ f ^ 12 ≤ x ^ 14 := by
  have hx8 : (2 : ℝ) ^ 8 ≤ x := by
    by_contra hge
    have hlt : x < (2 : ℝ) ^ 8 := not_le.mp hge
    have h1 : x ^ 14 < ((2 : ℝ) ^ 8) ^ 14 := pow_lt_pow_left₀ hlt hx (by norm_num)
    have h2 : ((2 : ℝ) ^ 8) ^ 14 = 2 ^ 112 := by norm_num
    linarith
  have hx8' : (256 : ℝ) ≤ x := by
    have h2 : ((2 : ℝ) ^ 8) = 256 := by norm_num
    linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  constructor
  · have hfx : x / 2 ≤ f := by linarith
    have h1 : (x / 2) ^ 16 ≤ f ^ 16 := pow_le_pow_left₀ (by positivity) hfx 16
    have h3 : (x / 2) ^ 16 = x ^ 14 * (x ^ 2 / 2 ^ 16) := by ring
    have h4 : (1 : ℝ) ≤ x ^ 2 / 2 ^ 16 := by
      rw [le_div_iff₀ (by positivity)]
      have h5 := pow_le_pow_left₀ (by positivity) hx8 2
      calc (1 : ℝ) * 2 ^ 16 = (2 ^ 8) ^ 2 := by norm_num
        _ ≤ x ^ 2 := h5
    have h2 : x ^ 14 ≤ (x / 2) ^ 16 := by
      rw [h3]
      exact le_mul_of_one_le_right (by positivity) h4
    exact h2.trans h1
  · calc f ^ 12 ≤ x ^ 12 := pow_le_pow_left₀ hf0 hf1 12
      _ ≤ x ^ 14 := pow_le_pow_right₀ hx1 (by norm_num)

/-- The primorial of the statement is the primorial of Mathlib. -/
theorem c4_prim_eq (y : ℕ) : prim y = primorial y := by
  unfold prim primorial
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, h2⟩, hp⟩
    exact ⟨by omega, hp⟩
  · rintro ⟨h, hp⟩
    exact ⟨⟨hp.two_le, by omega⟩, hp⟩

/-- The real inequality behind the growth of the primorial. -/
theorem c4_growth_real {M t L P : ℝ} {k : ℕ} (ht : 0 < t) (hP : 0 < P) (hL : L = Real.log P)
    (h1 : 1 / 2 < L / t) (h2 : M * 2 ^ k ≤ Real.exp (t / 2) / (t / 2) ^ k) : M * t ^ k ≤ P := by
  have h3 : t / 2 < L := by
    rw [lt_div_iff₀ ht] at h1
    linarith
  have h4 : Real.exp (t / 2) ≤ P := by
    rw [← Real.exp_log hP, ← hL]
    exact Real.exp_le_exp.mpr h3.le
  have h5 : (0 : ℝ) < (t / 2) ^ k := by positivity
  rw [le_div_iff₀ h5] at h2
  have h6 : M * 2 ^ k * (t / 2) ^ k = M * t ^ k := by
    rw [mul_assoc, ← mul_pow]
    congr 2
    ring
  linarith

/-- The primorial beats every fixed power. -/
theorem prim_growth (M k : ℕ) : ∃ Y : ℕ, ∀ y ≥ Y, M * y ^ k ≤ prim y := by
  have h1 : ∀ᶠ n : ℕ in Filter.atTop, (1 / 2 : ℝ) < Real.log (primorial n) / n :=
    Nat.tendsto_log_primorial_div_atTop.eventually (lt_mem_nhds (by norm_num))
  have h2 : ∀ᶠ x : ℝ in Filter.atTop, (M : ℝ) * 2 ^ k ≤ Real.exp x / x ^ k :=
    (Real.tendsto_exp_div_pow_atTop k).eventually_ge_atTop _
  have h3 : ∀ᶠ n : ℕ in Filter.atTop,
      (M : ℝ) * 2 ^ k ≤ Real.exp ((n : ℝ) / 2) / ((n : ℝ) / 2) ^ k :=
    (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2)).eventually h2
  obtain ⟨Y, hY⟩ := Filter.eventually_atTop.mp
    (h1.and (h3.and (Filter.eventually_gt_atTop 0)))
  refine ⟨Y, fun y hy => ?_⟩
  obtain ⟨ha, hb, hc⟩ := hY y hy
  have hy0 : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hc
  have hP : (0 : ℝ) < ((primorial y : ℕ) : ℝ) := by exact_mod_cast primorial_pos y
  have h := c4_growth_real hy0 hP rfl ha hb
  rw [c4_prim_eq]
  exact_mod_cast h

/-- The cutoff floor(n^(1/14)) lies in the window of the merged theorem. -/
theorem q1_window : ∃ N : ℕ, ∀ n ≥ N,
    n ≤ ⌊(n : ℝ) ^ (1 / 14 : ℝ)⌋₊ ^ 16 ∧ ⌊(n : ℝ) ^ (1 / 14 : ℝ)⌋₊ ^ 12 ≤ n := by
  refine ⟨2 ^ 112, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hx : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 14 : ℝ) := Real.rpow_nonneg hn0 _
  have hx14 : ((n : ℝ) ^ (1 / 14 : ℝ)) ^ 14 = (n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]
    norm_num
  have hn' : (2 : ℝ) ^ 112 ≤ ((n : ℝ) ^ (1 / 14 : ℝ)) ^ 14 := by
    rw [hx14]
    exact_mod_cast hn
  obtain ⟨h1, h2⟩ := c4_window_real hx hn' (Nat.floor_le hx) (Nat.cast_nonneg _)
    (Nat.lt_floor_add_one _)
  rw [hx14] at h1 h2
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
end
end PCGap
-- END BODY C4

-- BEGIN BODY ASM
namespace PCGap

/-- The base of the low cutoff is at most 2y+1. -/
theorem asm_log2 (y : ℕ) (hy : 2 ≤ y) : Nat.log 2 (prim y + 2) ≤ 2 * y + 1 := by
  have h4 := (prim_facts y hy).2.2
  have hpow : (4 : ℕ) ^ y = 2 ^ (2 * y) := by rw [pow_mul]; norm_num
  have h2 : 2 ≤ 2 ^ (2 * y) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (2 * y) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hlt : prim y + 2 < 2 ^ (2 * y + 2) := by
    have h5 : 2 ^ (2 * y + 2) = 4 * 2 ^ (2 * y) := by rw [pow_add]; ring
    omega
  have h6 := Nat.log_lt_of_lt_pow (by omega : prim y + 2 ≠ 0) hlt
  omega

theorem asm_pow (y : ℝ) (B : ℕ) :
    ((3 * y) ^ B) ^ 3 * y ^ 2 = 27 ^ B * y ^ (3 * B + 2) := by
  have h27 : (27 : ℝ) ^ B = 3 ^ (3 * B) := by rw [pow_mul]; norm_num
  rw [h27]
  ring

/-- The error of the prime model against a small multiple of n. -/
theorem asm_e1 {K c sn n Q L y : ℝ} (B : ℕ) (hK : 0 < K) (hc : 0 < c) (hsn : 0 ≤ sn)
    (hsq : sn * sn = n) (hQ0 : 0 ≤ Q) (hQ : Q ≤ (3 * y) ^ B) (hL0 : 0 ≤ L) (hL : L ≤ 3 * y)
    (hy : 0 ≤ y) (hbig : 72 * K * 27 ^ B / c * y ^ (3 * B + 2) ≤ sn) :
    K * sn * Q ^ 3 * L ^ 2 ≤ c / 8 * n := by
  have hy3 : 0 ≤ 3 * y := by linarith
  have hQ3 : Q ^ 3 ≤ ((3 * y) ^ B) ^ 3 := pow_le_pow_left₀ hQ0 hQ 3
  have hL2 : L ^ 2 ≤ 9 * y ^ 2 := by nlinarith
  have hprod : Q ^ 3 * L ^ 2 ≤ ((3 * y) ^ B) ^ 3 * (9 * y ^ 2) :=
    mul_le_mul hQ3 hL2 (by positivity) (by positivity)
  have hrew : ((3 * y) ^ B) ^ 3 * (9 * y ^ 2) = 9 * (27 ^ B * y ^ (3 * B + 2)) := by
    rw [← asm_pow y B]; ring
  have hZ0 : (0 : ℝ) ≤ 27 ^ B * y ^ (3 * B + 2) := by positivity
  have hbig' : 72 * K * (27 ^ B * y ^ (3 * B + 2)) ≤ c * sn := by
    have h := mul_le_mul_of_nonneg_left hbig hc.le
    have e : c * (72 * K * 27 ^ B / c * y ^ (3 * B + 2)) = 72 * K * (27 ^ B * y ^ (3 * B + 2)) := by
      field_simp
    rw [e] at h
    exact h
  have h1 : K * sn * Q ^ 3 * L ^ 2 ≤ K * sn * (9 * (27 ^ B * y ^ (3 * B + 2))) := by
    calc K * sn * Q ^ 3 * L ^ 2 = K * sn * (Q ^ 3 * L ^ 2) := by ring
      _ ≤ K * sn * (((3 * y) ^ B) ^ 3 * (9 * y ^ 2)) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = K * sn * (9 * (27 ^ B * y ^ (3 * B + 2))) := by rw [hrew]
  have h2 : sn * (72 * K * (27 ^ B * y ^ (3 * B + 2))) ≤ sn * (c * sn) :=
    mul_le_mul_of_nonneg_left hbig' hsn
  have h3 : sn * (c * sn) = c * n := by rw [← hsq]; ring
  nlinarith [h1, h2, h3]

/-- The error of the merged theorem against a small multiple of n. -/
theorem asm_e2 {C c L n : ℝ} (hC : 0 < C) (hc : 0 < c) (hn : 0 ≤ n) (hL : 8 * C / c + 1 ≤ L) :
    C * n / L ^ 2 ≤ c / 8 * n := by
  have h0 : 0 < 8 * C / c := by positivity
  have hL1 : 1 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  have h8 : 8 * C ≤ c * L := by
    have h : 8 * C / c ≤ L := by linarith
    have h' := (div_le_iff₀ hc).mp h
    linarith
  have h9 : 8 * C ≤ c * L ^ 2 := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h9 hn]

theorem asm_e3 {c y : ℝ} (hc : 0 < c) (hy : 16 / c + 3 ≤ y) :
    0 ≤ 2 / y ∧ 2 / y + 2 / (y - 1) ≤ c / 4 := by
  have h16 : 0 < 16 / c := by positivity
  have hy1 : 0 < y - 1 := by linarith
  have hy0 : 0 < y := by linarith
  have hcy : 16 ≤ c * (y - 1) := by
    have h : 16 / c ≤ y - 1 := by linarith
    have h' := (div_le_iff₀ hc).mp h
    linarith
  have hb : 2 / (y - 1) ≤ c / 8 := by
    rw [div_le_iff₀ hy1]; linarith
  have ha : 2 / y ≤ c / 8 := by
    rw [div_le_iff₀ hy0]; nlinarith
  exact ⟨by positivity, by linarith⟩

/-- The final combination, with real variables only. -/
theorem asm_real {n G s H a b c m1 m0 act mdl sumg e1 e2 : ℝ} (hn : 0 ≤ n) (hG : 1 ≤ G)
    (hc : 0 < c) (h1 : n * s - e2 ≤ m1) (h2 : m0 = act) (h3 : |act - mdl| ≤ e1)
    (h4 : mdl ≤ n * sumg) (h5 : sumg ≤ G * (1 + b) - H) (h6 : c * G ≤ H)
    (h7 : G * (1 - a) ≤ s) (h8 : s ≤ G) (he1 : e1 ≤ c / 8 * n) (he2 : e2 ≤ c / 8 * n)
    (_ha : 0 ≤ a) (hab : a + b ≤ c / 4) :
    c / 4 * n * s ≤ m1 - m0 := by
  have h3' := (abs_le.mp h3).2
  have p1 : n * sumg ≤ n * (G * (1 + b) - H) := mul_le_mul_of_nonneg_left h5 hn
  have p2 : n * (c * G) ≤ n * H := mul_le_mul_of_nonneg_left h6 hn
  have p3 : n * (G * (1 - a)) ≤ n * s := mul_le_mul_of_nonneg_left h7 hn
  have p4 : n * s ≤ n * G := mul_le_mul_of_nonneg_left h8 hn
  have hP : 0 ≤ n * G := by positivity
  have p5 : n * 1 ≤ n * G := mul_le_mul_of_nonneg_left hG hn
  have p6 : (n * G) * (a + b) ≤ (n * G) * (c / 4) := mul_le_mul_of_nonneg_left hab hP
  have p7 : c / 4 * (n * s) ≤ c / 4 * (n * G) := mul_le_mul_of_nonneg_left p4 (by positivity)
  have p8 : c / 4 * (n * 1) ≤ c / 4 * (n * G) := mul_le_mul_of_nonneg_left p5 (by positivity)
  have p9 : 0 ≤ c * (n * G) := mul_nonneg hc.le hP
  nlinarith [p1, p2, p3, p6, p7, p8, p9]

/-- The second part of the frozen statement, in the names of the merged module. -/
theorem final : ∀ B : ℕ, 2 ≤ B → ∃ c : ℝ, 0 < c ∧ ∃ Y : ℕ, 2 ≤ Y ∧ ∀ y ≥ Y,
      c * ((prim y : ℕ) : ℝ) * P5Signed.ss (prim y) ≤
        P5Signed.major (prim y) ⌊((prim y : ℕ) : ℝ) ^ (1 / 14 : ℝ)⌋₊ 1 -
          P5Signed.major (prim y) ((Nat.log 2 (prim y + 2)) ^ B) 1 := by
  intro B hB
  obtain ⟨c₁, hc₁, Y₁, htail⟩ := tail_lower B hB
  obtain ⟨K, hK, hpm⟩ := pm
  obtain ⟨-, -, C, hC, N₀, hsr⟩ := P5Signed.signed_result
  obtain ⟨N₁, hwin⟩ := q1_window
  obtain ⟨Ya, hYa⟩ := prim_growth (8 * 9 ^ B + 1) (2 * B)
  obtain ⟨Yb, hYb⟩ := prim_growth (N₀ + N₁ + ⌈Real.exp (8 * C / c₁ + 1)⌉₊ + 3) 0
  obtain ⟨Yd, hYd⟩ := prim_growth ((⌈72 * K * 27 ^ B / c₁⌉₊) ^ 2) (6 * B + 4)
  refine ⟨c₁ / 4, by positivity, max (max (max Y₁ Ya) (max Yb Yd)) (⌈16 / c₁⌉₊ + 3), ?_, ?_⟩
  · exact le_trans (by omega) (le_max_right _ _)
  intro y hy
  simp only [ge_iff_le, max_le_iff] at hy
  obtain ⟨⟨⟨hy1, hya⟩, hyb, hyd⟩, hy16⟩ := hy
  have hy3 : 3 ≤ y := by omega
  have hy2 : 2 ≤ y := by omega
  obtain ⟨heven, hdvd, h4y⟩ := prim_facts y hy2
  have hlog2 := asm_log2 y hy2
  obtain ⟨F7a, F7b⟩ := ss_bounds y hy3
  have hnb := hYb y hyb
  have hga := hYa y hya
  have hgd := hYd y hyd
  generalize prim y = n at *
  rw [pow_zero, mul_one] at hnb
  have hnN₀ : N₀ ≤ n := by omega
  have hnN₁ : N₁ ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  have hnE : ⌈Real.exp (8 * C / c₁ + 1)⌉₊ ≤ n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogL : 8 * C / c₁ + 1 ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le hnpos]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hnE)
  have hlog1 : 1 ≤ Real.log (n : ℝ) := by
    have h0 : 0 < 8 * C / c₁ := by positivity
    linarith
  -- the low cutoff
  have hQ₀le : (Nat.log 2 (n + 2)) ^ B ≤ (2 * y + 1) ^ B := Nat.pow_le_pow_left hlog2 B
  generalize (Nat.log 2 (n + 2)) ^ B = Q₀ at *
  have hQ₀3 : Q₀ ≤ (3 * y) ^ B := hQ₀le.trans (Nat.pow_le_pow_left (by omega) B)
  have hgeo : 2 * (2 * Q₀) ^ 2 < n := by
    have h2 : Q₀ * Q₀ ≤ 9 ^ B * y ^ (2 * B) := by
      calc Q₀ * Q₀ ≤ (3 * y) ^ B * (3 * y) ^ B := Nat.mul_le_mul hQ₀3 hQ₀3
        _ = 9 ^ B * y ^ (2 * B) := by
          rw [← mul_pow, show 3 * y * (3 * y) = 9 * y ^ 2 by ring, mul_pow, ← pow_mul]
    have h3 : 0 < y ^ (2 * B) := by positivity
    calc 2 * (2 * Q₀) ^ 2 = 8 * (Q₀ * Q₀) := by ring
      _ ≤ 8 * (9 ^ B * y ^ (2 * B)) := Nat.mul_le_mul_left 8 h2
      _ < 8 * (9 ^ B * y ^ (2 * B)) + y ^ (2 * B) := Nat.lt_add_of_pos_right h3
      _ = (8 * 9 ^ B + 1) * y ^ (2 * B) := by ring
      _ ≤ n := hga
  have h2Q : 2 * Q₀ ≤ n := by
    rcases Nat.eq_zero_or_pos Q₀ with h | h
    · rw [h]; omega
    · have h5 : 2 * Q₀ ≤ (2 * Q₀) ^ 2 := Nat.le_self_pow (by norm_num) _
      omega
  have hQn : Q₀ ≤ n := by omega
  -- the high cutoff
  obtain ⟨hw16, hw12⟩ := hwin n hnN₁
  generalize ⌊(n : ℝ) ^ (1 / 14 : ℝ)⌋₊ = Q₁ at *
  have hmin := ((hsr n hnN₀ heven).2 Q₁ hw16 hw12 1 (by norm_num) (by norm_num)).1
  have hsplit := P5Signed.split_proved.1 n Q₁ 1
  have F1 : (n : ℝ) * P5Signed.ss n - C * n / (Real.log n) ^ 2 ≤ P5Signed.major n Q₁ 1 := by
    have h := (abs_le.mp hmin).2
    linarith
  have F2 : P5Signed.major n Q₀ 1 = P5Signed.actual n Q₀ 1 :=
    geo n Q₀ 1 (by norm_num) (by norm_num) hgeo
  have F3 := hpm n Q₀ 1 (by omega) hlog1 hQn (by norm_num) (by norm_num)
  have F4 := model_le n Q₀ (by omega) h2Q
  have F5 := arith_bound (gS (n : ℤ)) (gS_mult _) (gS_not_squarefree _) y hy3
    (by
      intro p hp hpy
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
        have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
        linarith
      rw [gS_prime _ hp, if_pos ((hdvd p hp).mpr hpy)]
      unfold xw
      rw [div_eq_div_iff (by positivity) hp1.ne']
      ring)
    (by
      intro p hp hpy
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
        have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
        linarith
      rw [gS_prime _ hp, if_neg (fun h => by have h' := (hdvd p hp).mp h; omega)]
      unfold xw
      rw [abs_div, abs_neg, abs_one, abs_of_pos (by positivity), one_div_pow])
    Q₀
  have F6 := htail y hy1 Q₀ hQ₀le
  have F8 := G_ge_one y
  -- the error terms
  have hsn0 := Real.sqrt_nonneg (n : ℝ)
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hnpos.le
  have hQ₀r : ((Q₀ : ℕ) : ℝ) ≤ (3 * (y : ℝ)) ^ B := by exact_mod_cast hQ₀3
  have hy0 : (0 : ℝ) ≤ (y : ℝ) := Nat.cast_nonneg y
  have hLr : Real.log (n : ℝ) ≤ 3 * (y : ℝ) := by
    have h1 : (n : ℝ) ≤ (4 : ℝ) ^ y := by exact_mod_cast h4y
    have h2 := Real.log_le_log hnpos h1
    rw [Real.log_pow] at h2
    have h3 : Real.log 4 ≤ 3 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
      linarith
    nlinarith
  have hbig : 72 * K * 27 ^ B / c₁ * (y : ℝ) ^ (3 * B + 2) ≤ Real.sqrt (n : ℝ) := by
    generalize hM : ⌈72 * K * 27 ^ B / c₁⌉₊ = M at hgd
    have h1 : (M * y ^ (3 * B + 2)) ^ 2 ≤ n := by
      have e : (M * y ^ (3 * B + 2)) ^ 2 = M ^ 2 * y ^ (6 * B + 4) := by ring
      rw [e]; exact hgd
    have h2 : ((M * y ^ (3 * B + 2) : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast h1
    have h3 : ((M * y ^ (3 * B + 2) : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
      Real.le_sqrt_of_sq_le h2
    have h4 : 72 * K * 27 ^ B / c₁ ≤ (M : ℝ) := by rw [← hM]; exact Nat.le_ceil _
    calc 72 * K * 27 ^ B / c₁ * (y : ℝ) ^ (3 * B + 2)
        ≤ (M : ℝ) * (y : ℝ) ^ (3 * B + 2) := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = ((M * y ^ (3 * B + 2) : ℕ) : ℝ) := by push_cast; ring
      _ ≤ Real.sqrt (n : ℝ) := h3
  have E1 := asm_e1 B hK hc₁ hsn0 hsq (Nat.cast_nonneg Q₀) hQ₀r (by linarith) hLr hy0 hbig
  have E2 := asm_e2 hC hc₁ hnpos.le hlogL
  have hyr : 16 / c₁ + 3 ≤ (y : ℝ) := by
    have h1 : ((⌈16 / c₁⌉₊ + 3 : ℕ) : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy16
    have h2 := Nat.le_ceil (16 / c₁)
    push_cast at h1
    linarith
  obtain ⟨E3a, E3b⟩ := asm_e3 hc₁ hyr
  exact asm_real hnpos.le F8 hc₁ F1 F2 F3 F4 F5 F6 F7a F7b E1 E2 E3a E3b

end PCGap
-- END BODY ASM

theorem Conjectures.Goldbach.RedTeamACirclePrimorialCutoffGap : (by
  classical
  exact
    let w := fun k : ℕ => if k.Prime then Real.log k else 0
    let e := fun x : ℝ => Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)
    let S := fun (n : ℕ) (t : ℝ) => ∑ k ∈ Finset.range (n+1), (w k : ℂ) * e (k*t)
    let A := fun (n Q : ℕ) (r : ℕ → ℕ → ℝ) => {t : ℝ | ∃ q a : ℕ,
      1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧ |t - (a:ℝ)/q| ≤ r q a * Q / ((q:ℝ)*n)}
    let R := fun n : ℕ => ∑ k ∈ Finset.range (n+1), w k * w (n-k)
    let twin := fun p : ℕ => if p.Prime ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
    let ss := fun n : ℕ => 2 * (∏' p : ℕ, twin p) *
      ∏ p ∈ n.primeFactors.filter (2 < ·), (((p:ℝ)-1)/((p:ℝ)-2))
    let minor := fun (n Q : ℕ) (u : ℝ) =>
      (intervalIntegral ((A n Q (fun _ _ => u))ᶜ.indicator
        (fun t => (S n t)^2 * e (-(n:ℝ)*t))) (0:ℝ) 1 MeasureTheory.volume).re
    let major := fun (n Q : ℕ) (u : ℝ) =>
      (intervalIntegral ((A n Q (fun _ _ => u)).indicator
        (fun t => (S n t)^2 * e (-(n:ℝ)*t))) (0:ℝ) 1 MeasureTheory.volume).re
    ((∀ n : ℕ, 4 ≤ n → Even n → (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n) →
      ∀ Q : ℕ, ∀ u : ℝ, minor n Q u = -major n Q u) ∧
    Multipliable twin ∧ ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, Even n →
      1 ≤ ss n ∧ ∀ Q : ℕ, n ≤ Q^16 → Q^12 ≤ n → ∀ u : ℝ, 1/2 ≤ u → u ≤ 2 →
        |minor n Q u - (R n - n * ss n)| ≤ C*n/(Real.log n)^2 ∧
        ((¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n) →
          |minor n Q u + n * ss n| ≤ C*n/(Real.log n)^2)) ∧
    ∀ B : ℕ, 2 ≤ B → ∃ c : ℝ, 0 < c ∧ ∃ Y : ℕ, 2 ≤ Y ∧ ∀ y ≥ Y,
      let n := ∏ p ∈ (Finset.Icc 2 y).filter Nat.Prime, p
      let Q₀ := (Nat.log 2 (n+2))^B
      let Q₁ := ⌊(n:ℝ)^(1/14:ℝ)⌋₊
      c*(n:ℝ)*ss n ≤ major n Q₁ 1 - major n Q₀ 1) := by
  exact ⟨Conjectures.Goldbach.RedTeamBCircleSignedMiss, PCGap.final⟩
