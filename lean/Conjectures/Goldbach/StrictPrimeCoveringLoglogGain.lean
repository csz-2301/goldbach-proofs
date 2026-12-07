import Mathlib
import Conjectures.Goldbach.CentralSieveUpper

/-! strict-prime-covering-loglog-gain, solver 1 part: L4 (Rankin), L5 (greedy factor),
L6 (primes in (y/2, y]) and L8 (parameter asymptotics). -/

namespace SPCL

open scoped BigOperators
open Finset

noncomputable section

-- @@ L4
noncomputable def s1_l4_weight (sigma : ℝ) : ℕ →* ℝ where
  toFun n := (n : ℝ) ^ (-sigma)
  map_one' := by simp
  map_mul' m n := by
    rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]

def s1_l4_emb (z y : ℕ) :
    {n // n ∈ Nat.smoothNumbersUpTo z y} ↪ y.smoothNumbers where
  toFun n := ⟨n.1, (Nat.mem_smoothNumbersUpTo.mp n.2).2⟩
  inj' a b h := by
    apply Subtype.ext
    exact congrArg (fun x : y.smoothNumbers => (x : ℕ)) h

def s1_l4_subFinset (z y : ℕ) : Finset y.smoothNumbers :=
  (Nat.smoothNumbersUpTo z y).attach.map (s1_l4_emb z y)

theorem s1_l4_card_subFinset (z y : ℕ) :
    (s1_l4_subFinset z y).card = (Nat.smoothNumbersUpTo z y).card := by
  simp [s1_l4_subFinset]

theorem s1_l4_mem_subFinset {z y : ℕ} {m : y.smoothNumbers} :
    m ∈ s1_l4_subFinset z y ↔ m.1 ≤ z := by
  constructor
  · intro hm
    rw [s1_l4_subFinset, Finset.mem_map] at hm
    rcases hm with ⟨a, _ha, hma⟩
    rw [← hma]
    exact (Nat.mem_smoothNumbersUpTo.mp a.2).1
  · intro hm
    rw [s1_l4_subFinset, Finset.mem_map]
    let a : {n // n ∈ Nat.smoothNumbersUpTo z y} :=
      ⟨m.1, Nat.mem_smoothNumbersUpTo.mpr ⟨hm, m.2⟩⟩
    refine ⟨a, Finset.mem_attach _ _, ?_⟩
    apply Subtype.ext
    rfl

theorem s1_l4_rankin {sigma : ℝ} (hsigma : 0 < sigma) (z y : ℕ) :
    ((Nat.smoothNumbersUpTo z y).card : ℝ) ≤
      (z : ℝ) ^ sigma * ∏ p ∈ y.primesBelow, (1 - (p : ℝ) ^ (-sigma))⁻¹ := by
  by_cases hz : z = 0
  · subst z
    have hempty : Nat.smoothNumbersUpTo 0 y = ∅ := by
      ext n
      simp only [Nat.mem_smoothNumbersUpTo, Finset.notMem_empty, iff_false]
      rintro ⟨hn, hsmooth⟩
      exact hsmooth.1 (Nat.eq_zero_of_le_zero hn)
    rw [hempty]
    simp [Real.zero_rpow hsigma.ne']
  have heuler :=
    EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
      (f := s1_l4_weight sigma)
      (fun {p} hp => by
        change |(p : ℝ) ^ (-sigma)| < 1
        have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
        rw [abs_of_pos (Real.rpow_pos_of_pos hp0 _)]
        rw [Real.rpow_neg hp0.le]
        exact inv_lt_one_of_one_lt₀
          (Real.one_lt_rpow (by exact_mod_cast hp.one_lt) hsigma)) y
  have hpoint (m : y.smoothNumbers) (hm : m ∈ s1_l4_subFinset z y) :
      (1 : ℝ) ≤ (z : ℝ) ^ sigma * s1_l4_weight sigma m := by
    have hmpos : 0 < (m : ℕ) := Nat.pos_of_ne_zero m.property.1
    have hmposR : 0 < (m : ℝ) := by exact_mod_cast hmpos
    have hmz : (m : ℝ) ≤ (z : ℝ) := by
      exact_mod_cast (s1_l4_mem_subFinset.mp hm)
    have hpowers : (m : ℝ) ^ sigma ≤ (z : ℝ) ^ sigma :=
      Real.rpow_le_rpow hmposR.le hmz hsigma.le
    change 1 ≤ (z : ℝ) ^ sigma * (m : ℝ) ^ (-sigma)
    rw [Real.rpow_neg hmposR.le]
    calc
      (1 : ℝ) = (m : ℝ) ^ sigma * ((m : ℝ) ^ sigma)⁻¹ := by
        exact (mul_inv_cancel₀ (Real.rpow_pos_of_pos hmposR sigma).ne').symm
      _ ≤ (z : ℝ) ^ sigma * ((m : ℝ) ^ sigma)⁻¹ :=
        mul_le_mul_of_nonneg_right hpowers
          (inv_nonneg.mpr (Real.rpow_nonneg hmposR.le _))
  calc
    ((Nat.smoothNumbersUpTo z y).card : ℝ)
        = ∑ _m ∈ s1_l4_subFinset z y, (1 : ℝ) := by
          simp [s1_l4_card_subFinset]
    _ ≤ ∑ m ∈ s1_l4_subFinset z y, (z : ℝ) ^ sigma * s1_l4_weight sigma m := by
      gcongr with m hm
      exact hpoint m hm
    _ = (z : ℝ) ^ sigma * ∑ m ∈ s1_l4_subFinset z y, s1_l4_weight sigma m := by
      rw [Finset.mul_sum]
    _ ≤ (z : ℝ) ^ sigma * ∑' m : y.smoothNumbers, s1_l4_weight sigma m := by
      gcongr
      exact heuler.2.summable.sum_le_tsum (s1_l4_subFinset z y)
        (fun _m _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = (z : ℝ) ^ sigma * ∏ p ∈ y.primesBelow, (1 - (p : ℝ) ^ (-sigma))⁻¹ := by
      rw [heuler.2.tsum_eq]
      simp [s1_l4_weight]

theorem s1_l4_inv_le_exp (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 5 / 7) :
    (1 - x)⁻¹ ≤ Real.exp (7 / 2 * x) := by
  have hpos : 0 < (1 - x)⁻¹ := inv_pos.mpr (by linarith)
  have hlog := Real.log_le_sub_one_of_pos hpos
  have hkey : (1 - x)⁻¹ - 1 ≤ 7 / 2 * x := by
    rw [inv_eq_one_div, div_sub_one (by linarith), div_le_iff₀ (by linarith)]
    nlinarith
  calc (1 - x)⁻¹ = Real.exp (Real.log (1 - x)⁻¹) := (Real.exp_log hpos).symm
    _ ≤ Real.exp (7 / 2 * x) := Real.exp_le_exp.mpr (by linarith)

theorem s1_l4_log_ge_two (z : ℕ) (hz : 8 ≤ z) : 2 ≤ Real.log z := by
  have hz8 : (8 : ℝ) ≤ z := by exact_mod_cast hz
  have he := Real.exp_one_lt_d9
  have he0 := Real.exp_pos 1
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  rw [Real.le_log_iff_exp_le (by linarith), h2]
  nlinarith

theorem s1_l4_recip_sum (z : ℕ) :
    ∑ p ∈ (z + 1).primesBelow, (1 : ℝ) / p ≤ 1 + Real.log z := by
  have h1 : ∑ p ∈ (z + 1).primesBelow, (1 : ℝ) / p ≤ ∑ i ∈ Finset.Icc 1 z, (1 : ℝ) / i := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      rw [Nat.mem_primesBelow] at hp
      rw [Finset.mem_Icc]
      exact ⟨hp.2.one_lt.le, by omega⟩
    · intro i _ _
      positivity
  have h2 : ∑ i ∈ Finset.Icc 1 z, (1 : ℝ) / i = (harmonic z : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    simp [one_div]
  have h3 := harmonic_le_one_add_log z
  linarith

theorem s1_l4_term (z p : ℕ) (hz : 8 ≤ z) (hp : p.Prime) (hpz : p ≤ z) :
    0 ≤ (p : ℝ) ^ (-(1 - 1 / Real.log z)) ∧
      (p : ℝ) ^ (-(1 - 1 / Real.log z)) ≤ 5 / 7 ∧
      (p : ℝ) ^ (-(1 - 1 / Real.log z)) ≤ Real.exp 1 * (1 / (p : ℝ)) := by
  have hL := s1_l4_log_ge_two z hz
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hpzR : (p : ℝ) ≤ z := by exact_mod_cast hpz
  set L := Real.log z with hLdef
  have hLpos : 0 < L := by linarith
  have hinvL : 1 / L ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hLpos (by norm_num)]; linarith
  have hσ : 1 / 2 ≤ 1 - 1 / L := by linarith
  refine ⟨Real.rpow_nonneg hp0.le _, ?_, ?_⟩
  · rw [Real.rpow_neg hp0.le]
    have hs : (7 : ℝ) / 5 ≤ Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    have hA : (2 : ℝ) ^ (1 / (2 : ℝ)) ≤ (2 : ℝ) ^ (1 - 1 / L) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ
    have hB : (2 : ℝ) ^ (1 - 1 / L) ≤ (p : ℝ) ^ (1 - 1 / L) :=
      Real.rpow_le_rpow (by norm_num) hp2 (by linarith)
    rw [← Real.sqrt_eq_rpow] at hA
    have hC : (7 : ℝ) / 5 ≤ (p : ℝ) ^ (1 - 1 / L) := by linarith
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  · have hsplit : -(1 - 1 / L) = 1 / L + (-1) := by ring
    rw [hsplit, Real.rpow_add hp0, Real.rpow_neg_one, Real.rpow_def_of_pos hp0]
    have hlogp : Real.log p ≤ L := Real.log_le_log hp0 hpzR
    have h1 : Real.log p * (1 / L) ≤ 1 := by
      rw [mul_one_div, div_le_one hLpos]; exact hlogp
    rw [one_div (p : ℝ)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h1) (inv_nonneg.mpr hp0.le)

theorem s1_l4_prod (z : ℕ) (hz : 8 ≤ z) :
    ∏ p ∈ (z + 1).primesBelow, (1 - (p : ℝ) ^ (-(1 - 1 / Real.log z)))⁻¹ ≤
      Real.exp 14 * (z : ℝ) ^ 10 := by
  have hzpos : (0 : ℝ) < z := by
    have : (8 : ℝ) ≤ z := by exact_mod_cast hz
    linarith
  have hL := s1_l4_log_ge_two z hz
  set σ := 1 - 1 / Real.log z with hσdef
  have hterm : ∀ p ∈ (z + 1).primesBelow,
      0 ≤ (p : ℝ) ^ (-σ) ∧ (p : ℝ) ^ (-σ) ≤ 5 / 7 ∧
        (p : ℝ) ^ (-σ) ≤ Real.exp 1 * (1 / (p : ℝ)) := by
    intro p hp
    rw [Nat.mem_primesBelow] at hp
    exact s1_l4_term z p hz hp.2 (by omega)
  have hstep1 : ∏ p ∈ (z + 1).primesBelow, (1 - (p : ℝ) ^ (-σ))⁻¹ ≤
      ∏ p ∈ (z + 1).primesBelow, Real.exp (7 / 2 * (p : ℝ) ^ (-σ)) := by
    apply Finset.prod_le_prod₀
    · intro p hp
      have := hterm p hp
      exact (inv_pos.mpr (by linarith)).le
    · intro p hp
      have := hterm p hp
      exact s1_l4_inv_le_exp _ this.1 this.2.1
  rw [← Real.exp_sum] at hstep1
  have hsum : ∑ p ∈ (z + 1).primesBelow, 7 / 2 * (p : ℝ) ^ (-σ) ≤
      7 / 2 * Real.exp 1 * ∑ p ∈ (z + 1).primesBelow, (1 : ℝ) / p := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have := hterm p hp
    nlinarith
  have hrec := s1_l4_recip_sum z
  have hrec0 : 0 ≤ ∑ p ∈ (z + 1).primesBelow, (1 : ℝ) / p :=
    Finset.sum_nonneg (fun p _ => by positivity)
  have he := Real.exp_one_lt_d9
  have he0 := Real.exp_pos 1
  have hc : 7 / 2 * Real.exp 1 ≤ 10 := by linarith
  have hbound : 7 / 2 * Real.exp 1 * ∑ p ∈ (z + 1).primesBelow, (1 : ℝ) / p ≤
      10 + 10 * Real.log z := by
    have := mul_le_mul hc hrec hrec0 (by norm_num)
    linarith
  have hz10 : Real.exp (10 * Real.log z) = (z : ℝ) ^ 10 := by
    rw [show (10 : ℝ) * Real.log z = ((10 : ℕ) : ℝ) * Real.log z by norm_num,
      Real.exp_nat_mul, Real.exp_log hzpos]
  calc ∏ p ∈ (z + 1).primesBelow, (1 - (p : ℝ) ^ (-σ))⁻¹
      ≤ Real.exp (∑ p ∈ (z + 1).primesBelow, 7 / 2 * (p : ℝ) ^ (-σ)) := hstep1
    _ ≤ Real.exp (10 + 10 * Real.log z) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp 10 * (z : ℝ) ^ 10 := by rw [Real.exp_add, hz10]
    _ ≤ Real.exp 14 * (z : ℝ) ^ 10 := by
      gcongr
      norm_num

/-- L4: Rankin's bound for z-smooth numbers with sigma = 1 - 1/log z. -/
theorem rankin_smooth (N z : ℕ) (hz : 8 ≤ z) (hN : 1 ≤ N) :
    ((Nat.smoothNumbersUpTo N (z + 1)).card : ℝ) ≤
      Real.exp 14 * (z : ℝ) ^ 10 * N * Real.exp (-Real.log N / Real.log z) := by
  have hL := s1_l4_log_ge_two z hz
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hσ : 0 < 1 - 1 / Real.log z := by
    have : 1 / Real.log z ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hR := s1_l4_rankin hσ N (z + 1)
  have hP := s1_l4_prod z hz
  have hpow : (N : ℝ) ^ (1 - 1 / Real.log z) = N * Real.exp (-Real.log N / Real.log z) := by
    rw [Real.rpow_def_of_pos hNpos,
      show Real.log N * (1 - 1 / Real.log z) = Real.log N + (-Real.log N / Real.log z) by ring,
      Real.exp_add, Real.exp_log hNpos]
  have hpow0 : 0 ≤ (N : ℝ) ^ (1 - 1 / Real.log z) := Real.rpow_nonneg hNpos.le _
  calc ((Nat.smoothNumbersUpTo N (z + 1)).card : ℝ)
      ≤ (N : ℝ) ^ (1 - 1 / Real.log z) *
          ∏ p ∈ (z + 1).primesBelow, (1 - (p : ℝ) ^ (-(1 - 1 / Real.log z)))⁻¹ := hR
    _ ≤ (N : ℝ) ^ (1 - 1 / Real.log z) * (Real.exp 14 * (z : ℝ) ^ 10) :=
      mul_le_mul_of_nonneg_left hP hpow0
    _ = Real.exp 14 * (z : ℝ) ^ 10 * N * Real.exp (-Real.log N / Real.log z) := by
      rw [hpow]; ring

-- @@ L5
/-- Helper: primes in (sqrt t, t] contribute at most 4 to the reciprocal sum. -/
theorem s1_l5_block (t : ℕ) (ht : 2 ≤ t) :
    ∑ p ∈ t.primesLE.filter (fun p => ¬ p ≤ Nat.sqrt t), (1 : ℝ) / p ≤ 4 := by
  have hlogt : 0 < Real.log t := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
  have key : ∀ p ∈ t.primesLE.filter (fun p => ¬ p ≤ Nat.sqrt t),
      (1 : ℝ) / p ≤ (2 / Real.log t) * (Real.log p / p) := by
    intro p hp
    rw [Finset.mem_filter, Nat.mem_primesLE] at hp
    obtain ⟨⟨_, hpr⟩, hps⟩ := hp
    have hp0 : (0:ℝ) < p := by exact_mod_cast hpr.pos
    have hlt : t < p ^ 2 := by
      have h1 := Nat.lt_succ_sqrt' t
      have h2 : Nat.succ (Nat.sqrt t) ≤ p := by omega
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_left h2 2)
    have hlog : Real.log t ≤ 2 * Real.log p := by
      have : Real.log (t:ℝ) ≤ Real.log ((p:ℝ) ^ 2) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < t)) (by exact_mod_cast hlt.le)
      rw [Real.log_pow] at this
      push_cast at this
      linarith
    have heq : (2 / Real.log t) * (Real.log p / p) = (2 * Real.log p / Real.log t) / p := by
      field_simp
    rw [heq]
    apply div_le_div_of_nonneg_right _ hp0.le
    rw [le_div_iff₀ hlogt]
    linarith
  calc ∑ p ∈ t.primesLE.filter (fun p => ¬ p ≤ Nat.sqrt t), (1 : ℝ) / p
      ≤ ∑ p ∈ t.primesLE.filter (fun p => ¬ p ≤ Nat.sqrt t),
          (2 / Real.log t) * (Real.log p / p) := Finset.sum_le_sum key
    _ = (2 / Real.log t) *
          ∑ p ∈ t.primesLE.filter (fun p => ¬ p ≤ Nat.sqrt t), Real.log p / p := by
        rw [Finset.mul_sum]
    _ ≤ (2 / Real.log t) * ∑ p ∈ t.primesLE, Real.log p / p := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro p hp _
        have h1 := (Nat.mem_primesLE.mp hp).2
        have h2 : (1:ℝ) ≤ p := by exact_mod_cast h1.one_le
        exact div_nonneg (Real.log_nonneg h2) (by linarith)
    _ ≤ (2 / Real.log t) * (2 * Real.log t) :=
        mul_le_mul_of_nonneg_left (CentralSelberg.weighted_harmonic t (by omega)) (by positivity)
    _ = 4 := by field_simp; ring

/-- Helper: square-root recursion step for the prime reciprocal sum. -/
theorem s1_l5_split (t : ℕ) (ht : 2 ≤ t) :
    ∑ p ∈ t.primesLE, (1 : ℝ) / p ≤ ∑ p ∈ (Nat.sqrt t).primesLE, (1 : ℝ) / p + 4 := by
  rw [← Finset.sum_filter_add_sum_filter_not t.primesLE (fun p => p ≤ Nat.sqrt t)]
  have h : t.primesLE.filter (fun p => p ≤ Nat.sqrt t) = (Nat.sqrt t).primesLE := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨_, hp⟩, hs⟩
      exact ⟨hs, hp⟩
    · rintro ⟨hs, hp⟩
      exact ⟨⟨hs.trans (Nat.sqrt_le_self t), hp⟩, hs⟩
  rw [h]
  linarith [s1_l5_block t ht]

/-- Helper: log t exceeds 1 for t at least 3. -/
theorem s1_l5_one_lt_log (t : ℕ) (ht : 3 ≤ t) : 1 < Real.log t := by
  rw [Real.lt_log_iff_exp_lt (by positivity)]
  have h1 := Real.exp_one_lt_d9
  have h2 : (3:ℝ) ≤ t := by exact_mod_cast ht
  norm_num at h1
  linarith

/-- Helper: the explicit form of the reciprocal sum bound with A = 10. -/
theorem s1_l5_main : ∀ t : ℕ, 3 ≤ t →
    ∑ p ∈ t.primesLE, (1 : ℝ) / p ≤ 10 + 6 * Real.log (Real.log t) := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro ht
  have hlog1 := s1_l5_one_lt_log t ht
  by_cases h9 : t < 9
  · have hll : 0 ≤ Real.log (Real.log t) := Real.log_nonneg hlog1.le
    have hsum : ∑ p ∈ t.primesLE, (1 : ℝ) / p ≤ (t.primesLE.card : ℝ) := by
      have := Finset.sum_le_card_nsmul t.primesLE (fun p => (1 : ℝ) / p) 1 (by
        intro p hp
        have h1 : (1:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le
        rw [div_le_one (by linarith)]
        exact h1)
      simpa using this
    have hcard : t.primesLE.card ≤ t + 1 := by
      rw [Nat.primesLE_eq_filter_range]
      exact (Finset.card_filter_le _ _).trans (by simp)
    have hcardR : (t.primesLE.card : ℝ) ≤ 9 := by
      have : t.primesLE.card ≤ 9 := by omega
      exact_mod_cast this
    linarith
  · have h9' : 9 ≤ t := by omega
    have hs3 : 3 ≤ Nat.sqrt t := Nat.le_sqrt'.mpr (by norm_num; omega)
    have hst : Nat.sqrt t < t := Nat.sqrt_lt_self (by omega)
    have hih := ih (Nat.sqrt t) hst hs3
    have hlogs := s1_l5_one_lt_log (Nat.sqrt t) hs3
    have h2s : 2 * Real.log (Nat.sqrt t) ≤ Real.log t := by
      have hsq : ((Nat.sqrt t : ℕ) : ℝ) ^ 2 ≤ (t : ℝ) := by exact_mod_cast Nat.sqrt_le' t
      have := Real.log_le_log (by positivity) hsq
      rw [Real.log_pow] at this
      push_cast at this
      linarith
    have hll : Real.log (Real.log (Nat.sqrt t)) ≤ Real.log (Real.log t) - Real.log 2 := by
      rw [← Real.log_div (by linarith) (by norm_num)]
      exact Real.log_le_log (by linarith) (by linarith)
    have hl2 := Real.log_two_gt_d9
    have hsplit := s1_l5_split t (by omega)
    norm_num at hl2
    linarith

/-- Helper: (1 - x)⁻¹ ≤ exp (2 x) on [0, 1/2]. -/
theorem s1_l5_inv_le_exp (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    (1 - x)⁻¹ ≤ Real.exp (2 * x) := by
  have hpos : 0 < 1 - x := by linarith
  rw [inv_eq_one_div, div_le_iff₀ hpos]
  have he := Real.add_one_le_exp (2 * x)
  nlinarith [mul_nonneg (sub_nonneg.mpr he) hpos.le, mul_nonneg h0 (by linarith : (0:ℝ) ≤ 1 - 2 * x)]

/-- Helper: positivity of the Euler factor product. -/
theorem s1_l5_prod_pos (n : ℕ) : 0 < ∏ q ∈ n.primesLE, (1 - (q:ℝ)⁻¹) := by
  apply Finset.prod_pos
  intro q hq
  have h2 : (2:ℝ) ≤ q := by exact_mod_cast (Nat.mem_primesLE.mp hq).2.two_le
  have : (q:ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h2
  linarith

/-- Mertens-type upper bound for the prime reciprocal sum, by square-root recursion. -/
theorem prime_recip_le : ∃ A : ℝ, ∀ t : ℕ, 3 ≤ t →
    ∑ p ∈ t.primesLE, (1 : ℝ) / p ≤ A + 6 * Real.log (Real.log t) := by
  exact ⟨10, s1_l5_main⟩

/-- L5: the greedy pigeonhole factor over the primes in (t, z]. -/
theorem greedy_factor : ∃ C : ℝ, 0 < C ∧ ∀ t z : ℕ, 3 ≤ t → t ≤ z →
    ∏ q ∈ (Finset.Ioc t z).filter Nat.Prime, (1 - 1 / ((q : ℝ) - 1)) ≤
      C * Real.log t ^ 12 / Real.log z := by
  refine ⟨Real.exp 20, Real.exp_pos _, fun t z ht htz => ?_⟩
  set I := (Finset.Ioc t z).filter Nat.Prime with hI
  have hlogt := s1_l5_one_lt_log t ht
  have hlogz : 0 < Real.log z := by linarith [s1_l5_one_lt_log z (by omega)]
  have h1 : ∏ q ∈ I, (1 - 1 / ((q : ℝ) - 1)) ≤ ∏ q ∈ I, (1 - (q:ℝ)⁻¹) := by
    apply Finset.prod_le_prod₀
    · intro q hq
      have htq : t < q := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
      have hq4 : (4:ℝ) ≤ q := by exact_mod_cast (by omega : 4 ≤ q)
      rw [sub_nonneg, div_le_one (by linarith)]
      linarith
    · intro q hq
      have htq : t < q := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
      have hq4 : (4:ℝ) ≤ q := by exact_mod_cast (by omega : 4 ≤ q)
      have : (q:ℝ)⁻¹ ≤ 1 / ((q:ℝ) - 1) := by
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (by linarith) (by linarith)
      linarith
  have hsplit : ∏ q ∈ z.primesLE, (1 - (q:ℝ)⁻¹) =
      (∏ q ∈ t.primesLE, (1 - (q:ℝ)⁻¹)) * ∏ q ∈ I, (1 - (q:ℝ)⁻¹) := by
    have hdisj : Disjoint t.primesLE I := by
      rw [Finset.disjoint_left]
      intro q hq hqI
      have h1 := (Nat.mem_primesLE.mp hq).1
      have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hqI).1).1
      omega
    have hunion : z.primesLE = t.primesLE ∪ I := by
      ext q
      simp only [Finset.mem_union, Nat.mem_primesLE, hI, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨hqz, hq⟩
        by_cases hqt : q ≤ t
        · exact Or.inl ⟨hqt, hq⟩
        · exact Or.inr ⟨⟨by omega, hqz⟩, hq⟩
      · rintro (⟨hqt, hq⟩ | ⟨⟨_, hqz⟩, hq⟩)
        · exact ⟨hqt.trans htz, hq⟩
        · exact ⟨hqz, hq⟩
    rw [hunion, Finset.prod_union hdisj]
  have hPt_pos := s1_l5_prod_pos t
  have hPz_pos := s1_l5_prod_pos z
  have hQ : ∏ q ∈ I, (1 - (q:ℝ)⁻¹) =
      (∏ q ∈ z.primesLE, (1 - (q:ℝ)⁻¹)) * (∏ q ∈ t.primesLE, (1 - (q:ℝ)⁻¹))⁻¹ := by
    rw [hsplit, mul_comm, ← mul_assoc, inv_mul_cancel₀ hPt_pos.ne', one_mul]
  have hPz : ∏ q ∈ z.primesLE, (1 - (q:ℝ)⁻¹) ≤ 1 / Real.log z := by
    have H := CentralSelberg.harmonic_product z
    rw [Finset.prod_inv_distrib] at H
    have hlz1 : Real.log z ≤ Real.log ((z:ℝ) + 1) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < z)) (by linarith)
    rw [le_div_iff₀ hlogz]
    calc (∏ q ∈ z.primesLE, (1 - (q:ℝ)⁻¹)) * Real.log z
        ≤ (∏ q ∈ z.primesLE, (1 - (q:ℝ)⁻¹)) * (∏ q ∈ z.primesLE, (1 - (q:ℝ)⁻¹))⁻¹ :=
          mul_le_mul_of_nonneg_left (hlz1.trans H) hPz_pos.le
      _ = 1 := mul_inv_cancel₀ hPz_pos.ne'
  have hPt : (∏ q ∈ t.primesLE, (1 - (q:ℝ)⁻¹))⁻¹ ≤ Real.exp 20 * Real.log t ^ 12 := by
    rw [← Finset.prod_inv_distrib]
    calc ∏ q ∈ t.primesLE, (1 - (q:ℝ)⁻¹)⁻¹
        ≤ ∏ q ∈ t.primesLE, Real.exp (2 * (1 / (q:ℝ))) := by
          apply Finset.prod_le_prod₀
          · intro q hq
            have h2 : (2:ℝ) ≤ q := by exact_mod_cast (Nat.mem_primesLE.mp hq).2.two_le
            have : (q:ℝ)⁻¹ ≤ 1 / 2 := by
              rw [inv_eq_one_div]
              exact one_div_le_one_div_of_le (by norm_num) h2
            exact inv_nonneg.mpr (by linarith)
          · intro q hq
            have h2 : (2:ℝ) ≤ q := by exact_mod_cast (Nat.mem_primesLE.mp hq).2.two_le
            rw [← inv_eq_one_div]
            apply s1_l5_inv_le_exp
            · positivity
            · rw [inv_eq_one_div]
              exact one_div_le_one_div_of_le (by norm_num) h2
      _ = Real.exp (2 * ∑ q ∈ t.primesLE, (1:ℝ) / q) := by
          rw [Finset.mul_sum, Real.exp_sum]
      _ ≤ Real.exp (2 * (10 + 6 * Real.log (Real.log t))) :=
          Real.exp_le_exp.mpr (by linarith [s1_l5_main t ht])
      _ = Real.exp 20 * Real.log t ^ 12 := by
          rw [show 2 * (10 + 6 * Real.log (Real.log t)) =
              20 + ((12:ℕ):ℝ) * Real.log (Real.log t) by push_cast; ring]
          rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by linarith)]
  calc ∏ q ∈ I, (1 - 1 / ((q : ℝ) - 1)) ≤ ∏ q ∈ I, (1 - (q:ℝ)⁻¹) := h1
    _ = (∏ q ∈ z.primesLE, (1 - (q:ℝ)⁻¹)) * (∏ q ∈ t.primesLE, (1 - (q:ℝ)⁻¹))⁻¹ := hQ
    _ ≤ (1 / Real.log z) * (Real.exp 20 * Real.log t ^ 12) :=
        mul_le_mul hPz hPt (inv_nonneg.mpr hPt_pos.le) (by positivity)
    _ = Real.exp 20 * Real.log t ^ 12 / Real.log z := by ring

-- @@ L6
theorem s1_l6_card (a b : ℕ) (h : a ≤ b) :
    ((Finset.Ioc a b).filter Nat.Prime).card + Nat.primeCounting a = Nat.primeCounting b := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_eq_filter_Ioc_zero, Nat.primesLE_eq_filter_Ioc_zero,
    ← Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le a) h, Finset.filter_union,
    Finset.card_union_of_disjoint, add_comm]
  exact Finset.disjoint_filter_filter (Finset.Ioc_disjoint_Ioc_of_le le_rfl)

theorem s1_l6_tendsto : Filter.Tendsto
    (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x)) Filter.atTop (nhds 1) := by
  have h := Nat.isEquivalent_primeCounting
  rw [Asymptotics.isEquivalent_iff_tendsto_one] at h
  · exact h
  · filter_upwards [Filter.eventually_gt_atTop 1] with x hx
    exact div_ne_zero (by linarith) (Real.log_pos hx).ne'

theorem s1_l6_ev : ∀ᶠ x : ℝ in Filter.atTop,
    (19 / 20 : ℝ) < (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x) ∧
      (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x) < 21 / 20 :=
  s1_l6_tendsto.eventually (Ioo_mem_nhds (by norm_num) (by norm_num))

/-- L6: primes in (y/2, y], from the prime number theorem. -/
theorem large_primes : ∃ y₁ : ℕ, ∀ y : ℕ, y₁ ≤ y →
    (y : ℝ) / (3 * Real.log y) ≤ (((Finset.Ioc (y / 2) y).filter Nat.Prime).card : ℝ) := by
  have h1 := tendsto_natCast_atTop_atTop.eventually s1_l6_ev
  have h2 := (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0:ℝ) < 2)).eventually
    s1_l6_ev
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (h1.and (h2.and (Filter.eventually_ge_atTop (2 ^ 20 : ℕ))))
  refine ⟨N, fun y hy => ?_⟩
  obtain ⟨⟨hA, -⟩, ⟨-, hB⟩, hy20⟩ := hN y hy
  simp only [Nat.floor_natCast] at hA hB
  have hfl : ⌊(y : ℝ) / 2⌋₊ = y / 2 := by
    rw [Nat.floor_div_ofNat, Nat.floor_natCast]
  rw [hfl] at hB
  have hcard := s1_l6_card (y / 2) y (Nat.div_le_self y 2)
  have hcardR : (((Finset.Ioc (y / 2) y).filter Nat.Prime).card : ℝ) =
      (Nat.primeCounting y : ℝ) - (Nat.primeCounting (y / 2) : ℝ) := by
    rw [← hcard]; push_cast; ring
  rw [hcardR]
  have hyR : (2 : ℝ) ^ 20 ≤ (y : ℝ) := by exact_mod_cast hy20
  have hy1 : (1 : ℝ) < y := by linarith
  have hy0 : (0 : ℝ) < y := by linarith
  set L := Real.log y with hLdef
  have hL : 0 < L := Real.log_pos hy1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLge : 20 * Real.log 2 ≤ L := by
    have h := Real.log_le_log (by positivity) hyR
    rw [Real.log_pow] at h
    exact_mod_cast h
  have hL2 : Real.log ((y : ℝ) / 2) = L - Real.log 2 := Real.log_div hy0.ne' (by norm_num)
  rw [hL2] at hB
  have hL2ge : (19 / 20) * L ≤ L - Real.log 2 := by linarith
  have hL2pos : 0 < L - Real.log 2 := by linarith
  set a := (Nat.primeCounting y : ℝ)
  set b := (Nat.primeCounting (y / 2) : ℝ)
  set u := (y : ℝ) / L with hu
  have hupos : 0 < u := div_pos hy0 hL
  have hA' : (19 / 20) * u < a := (lt_div_iff₀ hupos).mp hA
  have hB' : b < (21 / 20) * ((y : ℝ) / 2 / (L - Real.log 2)) :=
    (div_lt_iff₀ (div_pos (by linarith) hL2pos)).mp hB
  have hle : (y : ℝ) / 2 / (L - Real.log 2) ≤ (y : ℝ) / 2 / ((19 / 20) * L) :=
    div_le_div_of_nonneg_left (by linarith) (by positivity) hL2ge
  have heq : (y : ℝ) / 2 / ((19 / 20) * L) = u * (10 / 19) := by
    rw [hu]; field_simp; ring
  have heq2 : (y : ℝ) / (3 * L) = u / 3 := by
    rw [hu]; field_simp
  rw [heq2]
  nlinarith

-- @@ L8a
theorem s1_l8a_exp_bound (L : ℝ) (hL : 160000 ≤ L) :
    8 * L ^ 2 + 3 ≤ Real.exp (Real.sqrt L / 4) := by
  have hs0 : 0 ≤ Real.sqrt L := Real.sqrt_nonneg L
  have hs2 : Real.sqrt L ^ 2 = L := Real.sq_sqrt (by linarith)
  set s := Real.sqrt L with hs
  have hs400 : 400 ≤ s := by nlinarith
  have hexp := Real.pow_div_factorial_le_exp (x := s / 4) (by positivity) 8
  have hfact : ((Nat.factorial 8 : ℕ) : ℝ) = 40320 := by
    norm_num [Nat.factorial]
  rw [hfact] at hexp
  have hv : (25600000000 : ℝ) ≤ s ^ 4 := by
    have : (400:ℝ) ^ 4 ≤ s ^ 4 := pow_le_pow_left₀ (by norm_num) hs400 4
    norm_num at this
    linarith
  have hL2 : L ^ 2 = s ^ 4 := by rw [← hs2]; ring
  have h8 : (s / 4) ^ 8 / 40320 = (s ^ 4) * (s ^ 4) / 2642411520 := by ring
  rw [h8] at hexp
  rw [hL2]
  have : 8 * s ^ 4 + 3 ≤ s ^ 4 * s ^ 4 / 2642411520 := by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  linarith

/-- L8, side conditions on the parameters. -/
theorem params_basic (K : ℕ) : ∃ y₁ : ℕ, ∀ y : ℕ, y₁ ≤ y →
    let X : ℝ := (y:ℝ) * Real.log (y:ℝ) * Real.log (Real.log (y:ℝ))
    let N : ℕ := 2 ^ (Nat.log 2 ⌊X⌋₊ + 1)
    let w : ℕ := y / 2
    let t : ℕ := N / w + 1
    let z : ℕ := ⌊Real.exp (Real.sqrt (Real.log (y:ℝ)) / 4)⌋₊
    3 ≤ t ∧ t < z ∧ 8 ≤ z ∧ z < w ∧ X < N ∧ (N : ℝ) ≤ 2 * X + 2 ∧ 2 ≤ N ∧
      K ≤ Nat.log 2 ⌊X⌋₊ + 1 := by
  refine ⟨max (2 ^ K) ⌈Real.exp 160000⌉₊, fun y hy => ?_⟩
  intro X N w t z
  have hXd : X = (y:ℝ) * Real.log (y:ℝ) * Real.log (Real.log (y:ℝ)) := rfl
  have hNd : N = 2 ^ (Nat.log 2 ⌊X⌋₊ + 1) := rfl
  have hwd : w = y / 2 := rfl
  have htd : t = N / w + 1 := rfl
  have hzd : z = ⌊Real.exp (Real.sqrt (Real.log (y:ℝ)) / 4)⌋₊ := rfl
  clear_value X N w t z
  have hyK : 2 ^ K ≤ y := le_trans (le_max_left _ _) hy
  have hyE : Real.exp 160000 ≤ (y:ℝ) := Nat.ceil_le.1 (le_trans (le_max_right _ _) hy)
  have hy1 : (160001 : ℝ) ≤ y := by linarith [Real.add_one_le_exp (160000:ℝ)]
  have hy1n : 160001 ≤ y := by exact_mod_cast hy1
  have hy0 : (0:ℝ) < y := by linarith
  set L := Real.log (y:ℝ) with hLd
  have hL : 160000 ≤ L := by
    have := Real.log_le_log (Real.exp_pos _) hyE
    rwa [Real.log_exp] at this
  have hlogL1 : 1 ≤ Real.log L := by
    have he : Real.exp 1 ≤ L := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos _) he
    rwa [Real.log_exp] at this
  have hlogLle : Real.log L ≤ L := Real.log_le_self (by linarith)
  have hLlog : 160000 ≤ L * Real.log L := by nlinarith only [hL, hlogL1]
  have hXge : 160000 * (y:ℝ) ≤ X := by
    have := mul_le_mul_of_nonneg_left hLlog hy0.le
    rw [hXd, mul_assoc]
    linarith
  have hXle : X ≤ (y:ℝ) * L ^ 2 := by
    have := mul_le_mul_of_nonneg_left hlogLle (by positivity : 0 ≤ (y:ℝ) * L)
    rw [hXd]
    nlinarith only [this]
  have hX0 : 0 ≤ X := by linarith
  set m := ⌊X⌋₊ with hmd
  have hmX : (m:ℝ) ≤ X := Nat.floor_le hX0
  have hXm : X < m + 1 := Nat.lt_floor_add_one X
  have hym : y ≤ m := Nat.le_floor (by linarith : (y:ℝ) ≤ X)
  have hm0 : m ≠ 0 := by omega
  have hmN : m < N := by rw [hNd]; exact Nat.lt_pow_succ_log_self (by norm_num) m
  have hNm : N ≤ 2 * m := by
    rw [hNd, pow_succ]
    have := Nat.pow_log_le_self 2 hm0
    omega
  have hN2 : 2 ≤ N := by omega
  have hK : K ≤ Nat.log 2 m + 1 := by
    have := Nat.le_log_of_pow_le (by norm_num : 1 < 2) (le_trans hyK hym)
    omega
  have hw2 : 2 * w ≤ y := by omega
  have hw3 : y ≤ 2 * w + 1 := by omega
  have hw0 : 0 < w := by omega
  have hwR : (y:ℝ) ≤ 2 * w + 1 := by exact_mod_cast hw3
  have h3t : 3 ≤ t := by
    have : 2 ≤ N / w := (Nat.le_div_iff_mul_le hw0).2 (by omega)
    omega
  have hNR : (N:ℝ) ≤ 2 * X + 2 := by
    have : (N:ℝ) ≤ 2 * m := by exact_mod_cast hNm
    linarith
  have hXN : X < N := by
    have : ((m + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hmN
    push_cast at this
    linarith
  have hwpos : (0:ℝ) < w := by exact_mod_cast hw0
  have hdiv : (N:ℝ) / w ≤ 8 * L ^ 2 + 1 := by
    rw [div_le_iff₀ hwpos]
    have hA : L ^ 2 * ((y:ℝ) - 1) ≤ L ^ 2 * (2 * w) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg L)
    have hB : 0 ≤ L ^ 2 * ((y:ℝ) - 2) := mul_nonneg (sq_nonneg L) (by linarith)
    nlinarith only [hNR, hXle, hA, hB, hwR, hy1]
  have hcast : ((N / w : ℕ) : ℝ) ≤ (N:ℝ) / w := Nat.cast_div_le
  have htR : (t:ℝ) = ((N / w : ℕ) : ℝ) + 1 := by rw [htd, Nat.cast_add, Nat.cast_one]
  have hEb := s1_l8a_exp_bound L hL
  have htz : t < z := by
    rw [hzd]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self t)
      (Nat.le_floor (by push_cast; linarith only [hEb, hcast, htR, hdiv]))
  have h8L : (8:ℝ) ≤ 8 * L ^ 2 + 3 := by nlinarith only [hL]
  have h8z : 8 ≤ z := by
    rw [hzd]
    exact Nat.le_floor (by push_cast; linarith only [h8L, hEb])
  have hzR : (z:ℝ) ≤ Real.exp (Real.sqrt L / 4) := by
    rw [hzd]; exact Nat.floor_le (Real.exp_pos _).le
  have hb : Real.exp (L / 2) * Real.exp (L / 2) = y := by
    rw [← Real.exp_add, add_halves, hLd, Real.exp_log hy0]
  have hsL : Real.sqrt L / 4 ≤ L / 2 := by
    have : Real.sqrt L ≤ L := Real.sqrt_le_iff.2 ⟨by linarith only [hL], by nlinarith only [hL]⟩
    linarith only [this, hL]
  have hab : Real.exp (Real.sqrt L / 4) ≤ Real.exp (L / 2) := Real.exp_le_exp.2 hsL
  have hbpos : 0 < Real.exp (L / 2) := Real.exp_pos _
  have hb400 : 400 ≤ Real.exp (L / 2) := by nlinarith only [hb, hy1, hbpos]
  have hzw' : (z:ℝ) + 1 ≤ w := by
    nlinarith only [hzR, hab, hwR, hb, hb400,
      mul_nonneg (by linarith only [hb400] : (0:ℝ) ≤ Real.exp (L / 2) - 3) hbpos.le]
  have hzw : z < w := by
    have : z + 1 ≤ w := by exact_mod_cast hzw'
    omega
  exact ⟨h3t, htz, h8z, hzw, hXN, hNR, hN2, hK⟩

-- @@ L8b
lemma s1_l8b_A (C3 C5 y L s ℓ Nr tr zr : ℝ) (h3 : 0 < C3) (h5 : 0 < C5) (hy : 0 < y)
    (hL0 : 0 < L) (hs : 0 < s) (hℓ : 0 ≤ ℓ) (hN : Nr ≤ 2 * y * L * ℓ)
    (hlN : L ≤ Real.log Nr) (ht0 : 0 ≤ Real.log tr) (ht : Real.log tr ≤ 2 * ℓ)
    (hlz : s / 8 ≤ Real.log zr) (hG : 12 * 65536 * C3 * C5 * ℓ ^ 13 ≤ s) :
    C3 * Nr / Real.log Nr ^ 2 * (C5 * Real.log tr ^ 12 / Real.log zr) ≤ y / (12 * L) := by
  have hlz0 : 0 < Real.log zr := lt_of_lt_of_le (by positivity) hlz
  have hL' : L ≠ 0 := hL0.ne'
  have hs' : s ≠ 0 := hs.ne'
  calc C3 * Nr / Real.log Nr ^ 2 * (C5 * Real.log tr ^ 12 / Real.log zr)
      ≤ C3 * (2 * y * L * ℓ) / L ^ 2 * (C5 * (2 * ℓ) ^ 12 / (s / 8)) := by
        gcongr
    _ = y / (12 * L) * (12 * 65536 * C3 * C5 * ℓ ^ 13 / s) := by
        field_simp
        ring
    _ ≤ y / (12 * L) * 1 := by
        gcongr
        rw [div_le_one hs]
        exact hG
    _ = y / (12 * L) := mul_one _

lemma s1_l8b_B (y L s ℓ Nr zr : ℝ) (hy : 0 < y) (hL0 : 0 < L) (hLs : L = s ^ 2) (hs : 0 < s)
    (hℓ : 0 ≤ ℓ) (hN0 : 0 < Nr) (hN : Nr ≤ 2 * y * L * ℓ) (hlN : L ≤ Real.log Nr)
    (hz0 : 0 ≤ zr) (hz : zr ≤ Real.exp (s / 4)) (hlz0 : 0 < Real.log zr)
    (hlz : Real.log zr ≤ s / 4)
    (hG : 24 * Real.exp 14 * L ^ 2 * ℓ ≤ Real.exp (3 / 2 * s)) :
    Real.exp 14 * zr ^ 10 * Nr * Real.exp (-Real.log Nr / Real.log zr) ≤ y / (12 * L) := by
  have hL' : L ≠ 0 := hL0.ne'
  have h2 : Real.exp (-Real.log Nr / Real.log zr) ≤ Real.exp (-(4 * s)) := by
    rw [Real.exp_le_exp, neg_div, neg_le_neg_iff, le_div_iff₀ hlz0]
    nlinarith [mul_le_mul_of_nonneg_left hlz hs.le]
  have h3 : Real.exp (s / 4) ^ 10 * Real.exp (-(4 * s)) = Real.exp (-(3 / 2 * s)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have h4 : Real.exp (-(3 / 2 * s)) * Real.exp (3 / 2 * s) = 1 := by
    rw [← Real.exp_add]
    simp
  calc Real.exp 14 * zr ^ 10 * Nr * Real.exp (-Real.log Nr / Real.log zr)
      ≤ Real.exp 14 * Real.exp (s / 4) ^ 10 * (2 * y * L * ℓ) * Real.exp (-(4 * s)) := by
        gcongr
    _ = y / (12 * L) * (24 * Real.exp 14 * L ^ 2 * ℓ) * Real.exp (-(3 / 2 * s)) := by
        rw [← h3]
        field_simp
        ring
    _ ≤ y / (12 * L) * Real.exp (3 / 2 * s) * Real.exp (-(3 / 2 * s)) := by
        gcongr
    _ = y / (12 * L) := by
        rw [mul_assoc, mul_comm (Real.exp (3 / 2 * s)), h4, mul_one]

lemma s1_l8b_core (C3 C5 y s ℓ Nr tr zr : ℝ) (h3 : 0 < C3) (h5 : 0 < C5) (hy : 0 < y)
    (hs : 0 < s) (hL : Real.log y = s ^ 2) (hℓ : 0 ≤ ℓ) (hN0 : 0 < Nr)
    (hN : Nr ≤ 2 * y * s ^ 2 * ℓ) (hlN : s ^ 2 ≤ Real.log Nr) (ht0 : 0 ≤ Real.log tr)
    (ht : Real.log tr ≤ 2 * ℓ) (hz0 : 0 ≤ zr) (hz : zr ≤ Real.exp (s / 4))
    (hlz1 : s / 8 ≤ Real.log zr) (hlz2 : Real.log zr ≤ s / 4)
    (hG1 : 12 * 65536 * C3 * C5 * ℓ ^ 13 ≤ s)
    (hG2 : 24 * Real.exp 14 * (s ^ 2) ^ 2 * ℓ ≤ Real.exp (3 / 2 * s))
    (hG3 : 12 * s ^ 2 * (Real.exp (s / 4) + 1) ≤ y) :
    C3 * Nr / Real.log Nr ^ 2 * (C5 * Real.log tr ^ 12 / Real.log zr) +
        Real.exp 14 * zr ^ 10 * Nr * Real.exp (-Real.log Nr / Real.log zr) + zr + 1 <
      y / (3 * Real.log y) := by
  rw [hL]
  have hL0 : 0 < s ^ 2 := by positivity
  have hlz0 : 0 < Real.log zr := lt_of_lt_of_le (by positivity) hlz1
  have hA := s1_l8b_A C3 C5 y (s ^ 2) s ℓ Nr tr zr h3 h5 hy hL0 hs hℓ hN hlN ht0 ht hlz1 hG1
  have hB := s1_l8b_B y (s ^ 2) s ℓ Nr zr hy hL0 rfl hs hℓ hN0 hN hlN hz0 hz hlz0 hlz2 hG2
  have hZ : zr + 1 ≤ y / (12 * s ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hz hL0.le]
  have hpos : 0 < y / (12 * s ^ 2) := by positivity
  have heq : y / (3 * s ^ 2) = 4 * (y / (12 * s ^ 2)) := by
    rw [mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]
    ring
  linarith

lemma s1_l8b_G1 (K : ℝ) (hK : 0 < K) :
    ∃ S : ℝ, ∀ s : ℝ, S ≤ s → K * Real.log (s ^ 2) ^ 13 ≤ s := by
  refine ⟨Real.exp (K * 2 ^ 13 * (Nat.factorial 14 : ℝ)), fun s hs => ?_⟩
  have hF : (0 : ℝ) < (Nat.factorial 14 : ℝ) := by positivity
  have hs0 : 0 < s := lt_of_lt_of_le (Real.exp_pos _) hs
  have hσ : K * 2 ^ 13 * (Nat.factorial 14 : ℝ) ≤ Real.log s := by
    rw [Real.le_log_iff_exp_le hs0]
    exact hs
  have hσ0 : 0 < Real.log s := lt_of_lt_of_le (by positivity) hσ
  have h14 : Real.log s ^ 14 / (Nat.factorial 14 : ℝ) ≤ s := by
    have := Real.pow_div_factorial_le_exp _ hσ0.le 14
    rwa [Real.exp_log hs0] at this
  have h14' : Real.log s ^ 14 ≤ (Nat.factorial 14 : ℝ) * s := by
    rw [div_le_iff₀ hF] at h14
    linarith
  rw [Real.log_pow]
  push_cast
  have key : K * (2 * Real.log s) ^ 13 * Real.log s ≤ s * Real.log s := by
    calc K * (2 * Real.log s) ^ 13 * Real.log s = K * 2 ^ 13 * Real.log s ^ 14 := by ring
      _ ≤ K * 2 ^ 13 * ((Nat.factorial 14 : ℝ) * s) := by gcongr
      _ = (K * 2 ^ 13 * (Nat.factorial 14 : ℝ)) * s := by ring
      _ ≤ Real.log s * s := by gcongr
      _ = s * Real.log s := by ring
  exact le_of_mul_le_mul_right key hσ0

lemma s1_l8b_G2 : ∃ S : ℝ, ∀ s : ℝ, S ≤ s →
    24 * Real.exp 14 * (s ^ 2) ^ 2 * Real.log (s ^ 2) ≤ Real.exp (3 / 2 * s) := by
  refine ⟨5040 * 24 * Real.exp 14 + 1, fun s hs => ?_⟩
  have he : 0 < Real.exp 14 := Real.exp_pos _
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  have hlog : Real.log (s ^ 2) ≤ s ^ 2 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < s ^ 2)
    linarith
  have h7 : s ^ 7 / (Nat.factorial 7 : ℝ) ≤ Real.exp s := Real.pow_div_factorial_le_exp _ hs0.le 7
  have hf7 : (Nat.factorial 7 : ℝ) = 5040 := by
    rw [show Nat.factorial 7 = 5040 by rfl]
    norm_num
  rw [hf7, div_le_iff₀ (by norm_num)] at h7
  have hes : Real.exp s ≤ Real.exp (3 / 2 * s) := Real.exp_le_exp.mpr (by linarith)
  have hlog0 : 0 ≤ Real.log (s ^ 2) := Real.log_nonneg (by nlinarith)
  calc 24 * Real.exp 14 * (s ^ 2) ^ 2 * Real.log (s ^ 2)
      ≤ 24 * Real.exp 14 * (s ^ 2) ^ 2 * s ^ 2 := by gcongr
    _ = (5040 * 24 * Real.exp 14) * s ^ 6 / 5040 := by ring
    _ ≤ s * s ^ 6 / 5040 := by gcongr; linarith
    _ = s ^ 7 / 5040 := by ring
    _ ≤ Real.exp s := by rw [div_le_iff₀ (by norm_num)]; linarith
    _ ≤ Real.exp (3 / 2 * s) := hes

lemma s1_l8b_G3 : ∃ S : ℝ, ∀ s : ℝ, S ≤ s →
    12 * s ^ 2 * (Real.exp (s / 4) + 1) ≤ Real.exp (s ^ 2) := by
  refine ⟨10, fun s hs => ?_⟩
  have hL : 100 ≤ s ^ 2 := by nlinarith
  have h1 : Real.exp (s / 4) ≤ Real.exp (s ^ 2 / 4) := Real.exp_le_exp.mpr (by nlinarith)
  have h2 : 1 ≤ Real.exp (s ^ 2 / 4) := Real.one_le_exp (by positivity)
  have h3 : 1 + 3 * s ^ 2 / 4 + (3 * s ^ 2 / 4) ^ 2 / 2 ≤ Real.exp (3 * s ^ 2 / 4) :=
    Real.quadratic_le_exp_of_nonneg (by positivity)
  have h4 : 24 * s ^ 2 ≤ Real.exp (3 * s ^ 2 / 4) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hL) (sq_nonneg s)]
  have h5 : Real.exp (s ^ 2) = Real.exp (s ^ 2 / 4) * Real.exp (3 * s ^ 2 / 4) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h5]
  calc 12 * s ^ 2 * (Real.exp (s / 4) + 1) ≤ 12 * s ^ 2 * (2 * Real.exp (s ^ 2 / 4)) := by
        gcongr
        linarith
    _ = Real.exp (s ^ 2 / 4) * (24 * s ^ 2) := by ring
    _ ≤ Real.exp (s ^ 2 / 4) * Real.exp (3 * s ^ 2 / 4) := by gcongr

lemma s1_l8b_G4 (s : ℝ) (hs : 32 ≤ s) :
    1 ≤ Real.log (s ^ 2) ∧ 8 * s ^ 2 * Real.log (s ^ 2) + 1 ≤ (s ^ 2) ^ 2 := by
  have hs0 : 0 < s := by linarith
  have hlog : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hs0
  have hl1 : (1 : ℝ) ≤ Real.log s := by
    rw [Real.le_log_iff_exp_le hs0]
    have := Real.exp_one_lt_three
    linarith
  rw [Real.log_pow]
  push_cast
  constructor
  · linarith
  · calc 8 * s ^ 2 * (2 * Real.log s) + 1 ≤ 8 * s ^ 2 * (2 * (s - 1)) + 1 := by gcongr
      _ ≤ (s ^ 2) ^ 2 := by
        nlinarith [mul_nonneg (pow_pos hs0 3).le (by linarith : (0:ℝ) ≤ s - 16),
          sq_nonneg (s - 1)]

/-- L8, the final asymptotic inequality. -/
theorem params_main (C3 C5 : ℝ) (h3 : 0 < C3) (h5 : 0 < C5) : ∃ y₁ : ℕ, ∀ y : ℕ, y₁ ≤ y →
    let X : ℝ := (y:ℝ) * Real.log (y:ℝ) * Real.log (Real.log (y:ℝ))
    let N : ℕ := 2 ^ (Nat.log 2 ⌊X⌋₊ + 1)
    let w : ℕ := y / 2
    let t : ℕ := N / w + 1
    let z : ℕ := ⌊Real.exp (Real.sqrt (Real.log (y:ℝ)) / 4)⌋₊
    C3 * N / Real.log N ^ 2 * (C5 * Real.log t ^ 12 / Real.log z) +
        Real.exp 14 * (z : ℝ) ^ 10 * N * Real.exp (-Real.log N / Real.log z) + z + 1 <
      (y : ℝ) / (3 * Real.log y) := by
  obtain ⟨S1, hS1⟩ := s1_l8b_G1 (12 * 65536 * C3 * C5) (by positivity)
  obtain ⟨S2, hS2⟩ := s1_l8b_G2
  obtain ⟨S3, hS3⟩ := s1_l8b_G3
  obtain ⟨S, hS1', hS2', hS3', hS32⟩ : ∃ S : ℝ, S1 ≤ S ∧ S2 ≤ S ∧ S3 ≤ S ∧ 32 ≤ S :=
    ⟨max (max S1 S2) (max S3 32), le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _), le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _)⟩
  refine ⟨⌈Real.exp (S ^ 2)⌉₊, fun y hy => ?_⟩
  intro X N w t z
  have hX_def : X = (y : ℝ) * Real.log (y : ℝ) * Real.log (Real.log (y : ℝ)) := rfl
  have hN_def : N = 2 ^ (Nat.log 2 ⌊X⌋₊ + 1) := rfl
  have hw_def : w = y / 2 := rfl
  have ht_def : t = N / w + 1 := rfl
  have hz_def : z = ⌊Real.exp (Real.sqrt (Real.log (y : ℝ)) / 4)⌋₊ := rfl
  have hyR : Real.exp (S ^ 2) ≤ (y : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hy)
  have hy0 : 0 < (y : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hyR
  have hSS : (1 : ℝ) ≤ S ^ 2 := by nlinarith
  have hy2 : (2 : ℝ) ≤ y := by
    have := Real.add_one_le_exp (S ^ 2)
    linarith
  have hLS : S ^ 2 ≤ Real.log y := (Real.le_log_iff_exp_le hy0).mpr hyR
  have hS0 : 0 < S := by linarith
  have hL0 : 0 ≤ Real.log (y : ℝ) := le_trans (by positivity) hLS
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = Real.sqrt (Real.log (y : ℝ)) := ⟨_, rfl⟩
  have hLs : Real.log (y : ℝ) = s ^ 2 := by rw [hs_def, Real.sq_sqrt hL0]
  have hSs : S ≤ s := by
    rw [hs_def]
    exact (Real.le_sqrt hS0.le hL0).mpr hLS
  have hs32 : 32 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  obtain ⟨ℓ, hℓ_def⟩ : ∃ ℓ : ℝ, ℓ = Real.log (s ^ 2) := ⟨_, rfl⟩
  obtain ⟨hℓ1, hG4⟩ := s1_l8b_G4 s hs32
  rw [← hℓ_def] at hℓ1 hG4
  have hG1 := hS1 s (by linarith)
  have hG2 := hS2 s (by linarith)
  have hG3 := hS3 s (by linarith)
  rw [← hℓ_def] at hG1 hG2
  have hey : Real.exp (s ^ 2) = y := by rw [← hLs, Real.exp_log hy0]
  rw [hey] at hG3
  have hX : X = (y : ℝ) * s ^ 2 * ℓ := by rw [hX_def, hLs, hℓ_def]
  have hs2 : (1 : ℝ) ≤ s ^ 2 := by nlinarith
  have hXy : (y : ℝ) ≤ X := by
    rw [hX]
    calc (y : ℝ) = y * 1 * 1 := by ring
      _ ≤ y * s ^ 2 * ℓ := by gcongr
  have hX1 : (1 : ℝ) ≤ X := by linarith
  have hfl : ⌊X⌋₊ ≠ 0 := (Nat.floor_pos.mpr hX1).ne'
  have hN1 : ⌊X⌋₊ < N := by
    rw [hN_def]
    exact Nat.lt_pow_succ_log_self (by norm_num) _
  have hN2 : N ≤ 2 * ⌊X⌋₊ := by
    rw [hN_def, pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hfl)
  have hNR : (N : ℝ) ≤ 2 * X := by
    have h1 : (N : ℝ) ≤ 2 * (⌊X⌋₊ : ℝ) := by exact_mod_cast hN2
    have h2 := Nat.floor_le (by linarith : (0 : ℝ) ≤ X)
    linarith
  have hXN : X < N := by
    have h1 := Nat.lt_floor_add_one X
    have h2 : ((⌊X⌋₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN1
    push_cast at h2
    linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hN : (N : ℝ) ≤ 2 * y * s ^ 2 * ℓ := by
    rw [hX] at hNR
    linarith
  have hlN : s ^ 2 ≤ Real.log N := by
    rw [← hLs]
    exact Real.log_le_log hy0 (by linarith)
  have hw : (y : ℝ) ≤ 2 * (w : ℝ) + 1 := by
    have : y ≤ 2 * w + 1 := by
      rw [hw_def]
      omega
    exact_mod_cast this
  have hw1 : (y : ℝ) ≤ 4 * w := by linarith
  have hw0 : (0 : ℝ) < w := by linarith
  have ht1 : (1 : ℝ) ≤ t := by
    rw [ht_def]
    exact_mod_cast Nat.le_add_left 1 (N / w)
  have hℓ0 : (0 : ℝ) ≤ ℓ := by linarith
  have htle : (t : ℝ) ≤ 8 * s ^ 2 * ℓ + 1 := by
    rw [ht_def]
    push_cast
    have h1 : ((N / w : ℕ) : ℝ) ≤ (N : ℝ) / w := Nat.cast_div_le
    have h2 : (N : ℝ) / w ≤ 8 * s ^ 2 * ℓ := by
      rw [div_le_iff₀ hw0]
      nlinarith [mul_le_mul_of_nonneg_left hw1 (by positivity : (0 : ℝ) ≤ 2 * s ^ 2 * ℓ)]
    linarith
  have hlt : Real.log t ≤ 2 * ℓ := by
    have h1 : (t : ℝ) ≤ (s ^ 2) ^ 2 := le_trans htle hG4
    calc Real.log t ≤ Real.log ((s ^ 2) ^ 2) := Real.log_le_log (by linarith) h1
      _ = 2 * ℓ := by
        rw [Real.log_pow, hℓ_def]
        norm_num
  have hlt0 : 0 ≤ Real.log t := Real.log_nonneg ht1
  rw [← hs_def] at hz_def
  have hz : (z : ℝ) ≤ Real.exp (s / 4) := by
    rw [hz_def]
    exact Nat.floor_le (Real.exp_pos _).le
  have hz1 : Real.exp (s / 4) < z + 1 := by
    rw [hz_def]
    exact Nat.lt_floor_add_one _
  have hu : (2 : ℝ) ≤ Real.exp (s / 8) := by
    have := Real.add_one_le_exp (s / 8)
    linarith
  have hu2 : Real.exp (s / 4) = Real.exp (s / 8) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hu2] at hz1
  have hzu : Real.exp (s / 8) ≤ z := by
    have hmul := mul_le_mul_of_nonneg_left hu (by linarith : (0 : ℝ) ≤ Real.exp (s / 8))
    linarith only [hmul, hz1, hu]
  have hz0' : (0 : ℝ) < z := lt_of_lt_of_le (Real.exp_pos _) hzu
  have hlz1 : s / 8 ≤ Real.log z := by
    have := Real.log_le_log (Real.exp_pos _) hzu
    rwa [Real.log_exp] at this
  have hlz2 : Real.log z ≤ s / 4 := by
    have := Real.log_le_log hz0' hz
    rwa [Real.log_exp] at this
  exact s1_l8b_core C3 C5 (y : ℝ) s ℓ (N : ℝ) (t : ℝ) (z : ℝ) h3 h5 hy0 hs0 hLs hℓ0 hN0 hN hlN
    hlt0 hlt hz0'.le hz hlz1 hlz2 hG1 hG2 hG3

-- @@ L8
/-- L8: the parameters and the final asymptotic inequality. -/
theorem params (C3 C5 : ℝ) (h3 : 0 < C3) (h5 : 0 < C5) (K : ℕ) :
    ∃ y₁ : ℕ, 16 ≤ y₁ ∧ ∀ y : ℕ, y₁ ≤ y →
      let X : ℝ := (y : ℝ) * Real.log (y : ℝ) * Real.log (Real.log (y : ℝ))
      let N : ℕ := 2 ^ (Nat.log 2 ⌊X⌋₊ + 1)
      let w : ℕ := y / 2
      let t : ℕ := N / w + 1
      let z : ℕ := ⌊Real.exp (Real.sqrt (Real.log (y : ℝ)) / 4)⌋₊
      K ≤ Nat.log 2 ⌊X⌋₊ + 1 ∧ 3 ≤ t ∧ t < z ∧ 8 ≤ z ∧ z < w ∧ X < (N : ℝ) ∧
        (N : ℝ) ≤ 2 * X + 2 ∧ 2 ≤ N ∧
        C3 * (N : ℝ) / Real.log (N : ℝ) ^ 2 * (C5 * Real.log (t : ℝ) ^ 12 / Real.log (z : ℝ)) +
          Real.exp 14 * (z : ℝ) ^ 10 * (N : ℝ) * Real.exp (-Real.log (N : ℝ) / Real.log (z : ℝ)) +
          (z : ℝ) + 1 < (y : ℝ) / (3 * Real.log (y : ℝ)) := by
  obtain ⟨y₁, hy₁⟩ := params_basic K
  obtain ⟨y₂, hy₂⟩ := params_main C3 C5 h3 h5
  refine ⟨max 16 (max y₁ y₂), le_max_left _ _, fun y hy => ?_⟩
  have h1 := hy₁ y (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hy)
  have h2 := hy₂ y (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hy)
  exact ⟨h1.2.2.2.2.2.2.2, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.1, h2⟩

-- @@ end
end

end SPCL

/-! Strict prime covering with a log log gain (solver 2 part: L1 structure, L2 greedy, L3 Goldbach count,
L7 Hall assignment, assembly). Solver 1 part (L4 Rankin, L5 greedy factor, L6 large primes, L8 params) is
stubbed in Region STUB1 and replaced by the real file at merge time. -/

namespace SPCL

open Finset Filter

noncomputable section

/-! ### Region L3 -/

open OAI.Problem337 in
theorem cov_s_PP : ∃ X : ℕ, ∀ n ≥ X, 2 ∣ n →
    ((PrimePairSieve.primePairs n).card : ℝ) * (Real.log n)^2 ≤
      4096 * (n:ℝ) * CentralSelberg.singular n + 18 * n := by
  obtain ⟨X,hX⟩ := eventually_atTop.mp CentralSelberg.scales
  refine ⟨max X 2, ?_⟩
  intro n hn he'
  have hn2 : 2 ≤ n := (le_max_right ..).trans hn
  have hn0 : 0<n := by omega
  obtain ⟨y,hy,hlog,herr⟩ := hX n ((le_max_left ..).trans hn)
  have zpos : 1≤ y^8 := Nat.one_le_pow _ _ (by omega)
  let D := GoldbachSelberg.denominator n (primorial y) (y^8)
  have hD : 0<D := GoldbachSelberg.denominator_pos n _ he' (squarefree_primorial _) zpos
  have hsing := CentralSelberg.singular_one_le n
  have hDen : (Real.log n)^2 ≤ 4096 * CentralSelberg.singular n * D := by
    have hp : 0≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1≤n by omega))
    have hsq := pow_le_pow_left₀ hp hlog 2
    have hEu := CentralSelberg.euler_mass n y he' hn0
    have hcut := CentralSelberg.retained n y he' hy
    change _ ≤ 2*CentralSelberg.singular n * CentralSelberg.mass n y at hEu
    change CentralSelberg.mass n y ≤ 2*D at hcut
    nlinarith only [hsq,hEu,mul_le_mul_of_nonneg_left hcut (a := CentralSelberg.singular n) (by linarith)]
  have first : (((n-1:ℕ):ℝ)/D)*(Real.log n)^2 ≤ 4096*(n:ℝ)*CentralSelberg.singular n := by
    have hnle : ((n-1:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    calc
      _ ≤ ((n:ℝ)/D)*(Real.log n)^2 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnle hD.le) (sq_nonneg _)
      _ ≤ ((n:ℝ)/D)*(4096*CentralSelberg.singular n*D) := mul_le_mul_of_nonneg_left hDen (by positivity)
      _ = _ := by field_simp
  have hcard : ((Nat.primesLE y).card:ℝ) ≤ y := by
    exact_mod_cast Finset.card_le_card (s := y.primesLE) (t := Icc 1 y) (fun p hp =>
      Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).one_le,(Nat.mem_primesLE.mp hp).1⟩) |>.trans_eq (by simp)
  have hs := GoldbachSelberg.primePairs_le n (primorial y) he' (squarefree_primorial _) zpos
  rw [primeFactors_primorial] at hs
  change _ ≤ ((n-1:ℕ):ℝ)/D + _ + _ at hs
  have heP := mul_le_mul_of_nonneg_right hs (sq_nonneg (Real.log n))
  have hbc := mul_le_mul_of_nonneg_right hcard (sq_nonneg (Real.log n))
  nlinarith only [heP, hbc, herr, first]

theorem cov_s_sing (k : ℕ) (hk : k ≠ 0) : CentralSelberg.singular (2^k) = 1 := by
  unfold CentralSelberg.singular
  rw [Nat.primeFactors_prime_pow hk Nat.prime_two, Finset.filter_singleton]
  simp

theorem cov_pp_bound : ∃ K : ℕ, ∀ k ≥ K,
    ((OAI.Problem337.PrimePairSieve.primePairs (2 ^ k)).card : ℝ) *
      (Real.log ((2 ^ k : ℕ) : ℝ)) ^ 2 ≤ 4114 * ((2 ^ k : ℕ) : ℝ) := by
  obtain ⟨X, hX⟩ := cov_s_PP
  refine ⟨X + 1, fun k hk => ?_⟩
  have hk0 : k ≠ 0 := by omega
  have hXle : X ≤ 2^k := le_trans (by omega) (Nat.lt_two_pow_self (n := k)).le
  have h := hX (2^k) hXle (dvd_pow_self 2 hk0)
  rw [cov_s_sing k hk0] at h
  push_cast at h ⊢
  linarith

/-! ### Region L1 -/

theorem cov_mod_eq_iff_dvd {N p q : ℕ} (hpN : p ≤ N) : p % q = N % q ↔ q ∣ N - p := by
  exact Nat.modEq_iff_dvd' hpN

theorem cov_s_odd_dvd {m q : ℕ} (hm : ¬ 2 ∣ m) (hq : q.Prime) (hqm : q ∣ m) : 2 < q := by
  rcases hq.two_le.lt_or_eq with h | h
  · exact h
  · subst h
    exact absurd hqm hm

theorem cov_structure (N t z w p : ℕ) (hNeven : 2 ∣ N) (htw : N < t * (w + 1))
    (hp : p.Prime) (hp2 : 2 < p) (hpN : p < N)
    (hcov : ∀ q : ℕ, q.Prime → 2 < q → (q ≤ t ∨ (z < q ∧ q ≤ w)) → ¬ q ∣ N - p) :
    (N - p).Prime ∨ (N - p) ∈ Nat.smoothNumbersUpTo N (z + 1) := by
  have hpodd : ¬ 2 ∣ p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
    omega
  have hmodd : ¬ 2 ∣ N - p := by
    intro h
    apply hpodd
    have h' := Nat.dvd_sub hNeven h
    rwa [Nat.sub_sub_self hpN.le] at h'
  have hm0 : N - p ≠ 0 := by omega
  by_cases hbig : ∃ P : ℕ, P.Prime ∧ w < P ∧ P ∣ N - p
  · left
    obtain ⟨P, hP, hwP, s, hs⟩ := hbig
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hs
      exact hm0 hs
    have hst : s < t := by
      have h1 : s * (w + 1) ≤ s * P := Nat.mul_le_mul_left s hwP
      have h2 : s * P = N - p := by rw [hs, mul_comm]
      have h3 : s * (w + 1) < t * (w + 1) := by omega
      exact Nat.lt_of_mul_lt_mul_right h3
    have hs1 : s = 1 := by
      by_contra hne
      have hr := Nat.minFac_prime hne
      have hrs : s.minFac ∣ s := Nat.minFac_dvd s
      have hrm : s.minFac ∣ N - p := by
        rw [hs]
        exact Dvd.dvd.mul_left hrs P
      have hr2 := cov_s_odd_dvd hmodd hr hrm
      have hrle : s.minFac ≤ s := Nat.minFac_le (Nat.pos_of_ne_zero hs0)
      exact hcov _ hr hr2 (Or.inl (by omega)) hrm
    rw [hs, hs1, mul_one]
    exact hP
  · right
    simp only [not_exists, not_and] at hbig
    rw [Nat.mem_smoothNumbersUpTo]
    refine ⟨by omega, ?_⟩
    rw [Nat.mem_smoothNumbers]
    refine ⟨hm0, fun q hq => ?_⟩
    have hqp := Nat.prime_of_mem_primeFactorsList hq
    have hqd := Nat.dvd_of_mem_primeFactorsList hq
    have hq2 := cov_s_odd_dvd hmodd hqp hqd
    have hqw : q ≤ w := by
      by_contra h
      exact hbig q hqp (by omega) hqd
    by_contra h
    exact hcov q hqp hq2 (Or.inr ⟨by omega, hqw⟩) hqd

/-! ### Region L2 -/

theorem cov_greedy (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ 3 ≤ q) (W : Finset ℕ)
    (hW : ∀ p ∈ W, ∀ q ∈ Q, ¬ q ∣ p) :
    ∃ g : ℕ → ℕ, (∀ q ∈ Q, 0 < g q ∧ g q < q) ∧
      ((W.filter (fun p => ∀ q ∈ Q, p % q ≠ g q)).card : ℝ) ≤
        (W.card : ℝ) * ∏ q ∈ Q, (1 - 1 / ((q : ℝ) - 1)) := by
  classical
  induction Q using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp⟩
  | insert q Q hqQ ih =>
    have hQ' : ∀ q' ∈ Q, q'.Prime ∧ 3 ≤ q' := fun q' hq' => hQ q' (Finset.mem_insert_of_mem hq')
    have hW' : ∀ p ∈ W, ∀ q' ∈ Q, ¬ q' ∣ p := fun p hp q' hq' =>
      hW p hp q' (Finset.mem_insert_of_mem hq')
    obtain ⟨g, hg, hcard⟩ := ih hQ' hW'
    have hq3 : 3 ≤ q := (hQ q (Finset.mem_insert_self q Q)).2
    set W1 := W.filter (fun p => ∀ q' ∈ Q, p % q' ≠ g q') with hW1
    have hmaps : ∀ p ∈ W1, p % q ∈ Finset.Ioo 0 q := by
      intro p hp
      have hpW : p ∈ W := (Finset.mem_filter.mp hp).1
      have hndvd : ¬ q ∣ p := hW p hpW q (Finset.mem_insert_self q Q)
      rw [Finset.mem_Ioo]
      refine ⟨Nat.pos_of_ne_zero (fun h => hndvd (Nat.dvd_of_mod_eq_zero h)), Nat.mod_lt _ (by omega)⟩
    have hne : (Finset.Ioo 0 q).Nonempty := ⟨1, by rw [Finset.mem_Ioo]; omega⟩
    have hIoo : ((Finset.Ioo 0 q).card : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.card_Ioo, Nat.sub_zero]
      have : 1 ≤ q := by omega
      rw [Nat.cast_sub this, Nat.cast_one]
    have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
      linarith
    obtain ⟨b, hb, hbcard⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
      (b := (W1.card : ℝ) / ((q : ℝ) - 1)) hmaps hne (by
        rw [nsmul_eq_mul, hIoo]
        rw [mul_div_cancel₀ _ hq1.ne'])
    refine ⟨Function.update g q b, ?_, ?_⟩
    · intro q' hq'
      rcases Finset.mem_insert.mp hq' with h | h
      · subst h
        rw [Function.update_self]
        exact Finset.mem_Ioo.mp hb
      · have hne' : q' ≠ q := fun h' => hqQ (h' ▸ h)
        rw [Function.update_of_ne hne']
        exact hg q' h
    · have hsub : W.filter (fun p => ∀ q' ∈ insert q Q, p % q' ≠ Function.update g q b q') ⊆
          W1.filter (fun p => ¬ (p % q = b)) := by
        intro p hp
        rw [Finset.mem_filter] at hp
        rw [Finset.mem_filter, hW1, Finset.mem_filter]
        refine ⟨⟨hp.1, fun q' hq' => ?_⟩, ?_⟩
        · have hne' : q' ≠ q := fun h' => hqQ (h' ▸ hq')
          have := hp.2 q' (Finset.mem_insert_of_mem hq')
          rwa [Function.update_of_ne hne'] at this
        · have := hp.2 q (Finset.mem_insert_self q Q)
          rwa [Function.update_self] at this
      have hc1 := Finset.card_le_card hsub
      have hc2 := Finset.card_filter_add_card_filter_not (s := W1) (fun p => p % q = b)
      have hc1' : ((W.filter (fun p => ∀ q' ∈ insert q Q, p % q' ≠
          Function.update g q b q')).card : ℝ) ≤ ((W1.filter (fun p => ¬ (p % q = b))).card : ℝ) := by
        exact_mod_cast hc1
      have hc2' : ((W1.filter (fun p => p % q = b)).card : ℝ) +
          ((W1.filter (fun p => ¬ (p % q = b))).card : ℝ) = (W1.card : ℝ) := by
        exact_mod_cast hc2
      have hfac0 : 0 ≤ 1 - 1 / ((q : ℝ) - 1) := by
        rw [sub_nonneg, div_le_one hq1]
        have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
        linarith
      have hW1le : (W1.card : ℝ) * (1 - 1 / ((q : ℝ) - 1)) ≤
          ((W.card : ℝ) * ∏ q ∈ Q, (1 - 1 / ((q : ℝ) - 1))) * (1 - 1 / ((q : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_right hcard hfac0
      rw [Finset.prod_insert hqQ]
      have hkey : ((W1.filter (fun p => ¬ (p % q = b))).card : ℝ) ≤
          (W1.card : ℝ) * (1 - 1 / ((q : ℝ) - 1)) := by
        have : (W1.card : ℝ) * (1 - 1 / ((q : ℝ) - 1)) =
            (W1.card : ℝ) - (W1.card : ℝ) / ((q : ℝ) - 1) := by ring
        rw [this]
        linarith
      calc ((W.filter (fun p => ∀ q' ∈ insert q Q, p % q' ≠ Function.update g q b q')).card : ℝ)
          ≤ (W1.card : ℝ) * (1 - 1 / ((q : ℝ) - 1)) := hc1'.trans hkey
        _ ≤ ((W.card : ℝ) * ∏ q ∈ Q, (1 - 1 / ((q : ℝ) - 1))) * (1 - 1 / ((q : ℝ) - 1)) := hW1le
        _ = (W.card : ℝ) * ((1 - 1 / ((q : ℝ) - 1)) * ∏ q ∈ Q, (1 - 1 / ((q : ℝ) - 1))) := by ring

/-! ### Region L7 -/

theorem cov_hall (V L : Finset ℕ) (h : V.card + 1 ≤ L.card) :
    ∃ f : ℕ → ℕ, (∀ p ∈ V, f p ∈ L ∧ f p ≠ p) ∧ Set.InjOn f V := by
  classical
  obtain ⟨g, hg, hgt⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun p : V => L.erase (p : ℕ))).1 (by
      intro s
      rcases s.eq_empty_or_nonempty with hs | ⟨p0, hp0⟩
      · simp [hs]
      · have h1 : s.card ≤ V.card := by
          calc s.card ≤ (Finset.univ : Finset V).card := Finset.card_le_univ s
            _ = V.card := by simp
        have h2 : (L.erase (p0 : ℕ)).card ≤ (s.biUnion (fun p : V => L.erase (p : ℕ))).card :=
          Finset.card_le_card (Finset.subset_biUnion_of_mem (fun p : V => L.erase (p : ℕ)) hp0)
        have h3 : L.card - 1 ≤ (L.erase (p0 : ℕ)).card := Finset.pred_card_le_card_erase
        omega)
  refine ⟨fun x => if hx : x ∈ V then g ⟨x, hx⟩ else 0, ?_, ?_⟩
  · intro p hp
    have hm := hgt ⟨p, hp⟩
    simp only [hp, ↓reduceDIte]
    exact ⟨Finset.mem_of_mem_erase hm, Finset.ne_of_mem_erase hm⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_coe.1 hx, Finset.mem_coe.1 hy, ↓reduceDIte] at hxy
    exact congrArg Subtype.val (hg hxy)

/-! ### Region ASM -/

theorem cov_a_not_dvd_two_pow {q : ℕ} (hq : q.Prime) (hq2 : 2 < q) (k : ℕ) : ¬ q ∣ 2 ^ k := by
  intro h
  have h2 : q ∣ 2 := hq.dvd_of_dvd_pow h
  have := Nat.le_of_dvd (by norm_num) h2
  omega

theorem cov_a_mod_pos {q : ℕ} (hq : q.Prime) (hq2 : 2 < q) (k : ℕ) : 0 < 2 ^ k % q := by
  rcases Nat.eq_zero_or_pos (2 ^ k % q) with h | h
  · exact absurd (Nat.dvd_of_mod_eq_zero h) (cov_a_not_dvd_two_pow hq hq2 k)
  · exact h

theorem cov_a_prime_mod_pos {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p) :
    0 < p % q := by
  rcases Nat.eq_zero_or_pos (p % q) with h | h
  · exfalso
    have hd := Nat.dvd_of_mod_eq_zero h
    rcases (Nat.dvd_prime hp).1 hd with h1 | h1
    · exact hq.one_lt.ne' h1
    · exact hne h1
  · exact h

theorem cov_a_W_card (N t z w : ℕ) (W : Finset ℕ) (hNeven : 2 ∣ N) (htw : N < t * (w + 1))
    (hW : ∀ p ∈ W, p.Prime ∧ 2 < p ∧ p < N ∧
      ∀ q : ℕ, q.Prime → 2 < q → (q ≤ t ∨ (z < q ∧ q ≤ w)) → ¬ q ∣ N - p) :
    W.card ≤ (OAI.Problem337.PrimePairSieve.primePairs N).card +
      (Nat.smoothNumbersUpTo N (z + 1)).card := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not (s := W) (fun p => (N - p).Prime)
  have h1 : (W.filter (fun p => (N - p).Prime)).card ≤
      (OAI.Problem337.PrimePairSieve.primePairs N).card := by
    apply Finset.card_le_card
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hpW, hNp⟩ := hp
    obtain ⟨hp, hp2, hpN, -⟩ := hW p hpW
    unfold OAI.Problem337.PrimePairSieve.primePairs
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp.one_lt.le, by omega⟩, hp, hNp⟩
  have h2 : (W.filter (fun p => ¬ (N - p).Prime)).card ≤
      (Nat.smoothNumbersUpTo N (z + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun p => N - p)
    · intro p hp
      have hp' : p ∈ W.filter (fun p => ¬ (N - p).Prime) := hp
      rw [Finset.mem_filter] at hp'
      obtain ⟨hpW, hNp⟩ := hp'
      obtain ⟨hp, hp2, hpN, hcov⟩ := hW p hpW
      rcases cov_structure N t z w p hNeven htw hp hp2 hpN hcov with h | h
      · exact absurd h hNp
      · exact h
    · intro p hp p' hp' hpp'
      have hp1 : p ∈ W.filter (fun p => ¬ (N - p).Prime) := hp
      have hp1' : p' ∈ W.filter (fun p => ¬ (N - p).Prime) := hp'
      rw [Finset.mem_filter] at hp1 hp1'
      have hpN := (hW p hp1.1).2.2.1
      have hpN' := (hW p' hp1'.1).2.2.1
      have hpp'' : N - p = N - p' := hpp'
      omega
  omega

theorem cov_a_prod_bounds (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 3 ≤ q) :
    0 ≤ ∏ q ∈ Q, (1 - 1 / ((q : ℝ) - 1)) ∧ ∏ q ∈ Q, (1 - 1 / ((q : ℝ) - 1)) ≤ 1 := by
  have hfac0 : ∀ q ∈ Q, 0 ≤ 1 - 1 / ((q : ℝ) - 1) := by
    intro q hq
    have h3 : (3 : ℝ) ≤ q := by exact_mod_cast hQ q hq
    have : 1 / ((q : ℝ) - 1) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    linarith
  refine ⟨Finset.prod_nonneg hfac0, Finset.prod_le_one₀ hfac0 ?_⟩
  intro q hq
  have h3 : (3 : ℝ) ≤ q := by exact_mod_cast hQ q hq
  have : 0 ≤ 1 / ((q : ℝ) - 1) := by
    apply div_nonneg
    · norm_num
    · linarith
  linarith

theorem cov_a_real (Wc P S pr B G E Z T : ℝ) (hW : Wc ≤ P + S) (hP0 : 0 ≤ P) (hS0 : 0 ≤ S)
    (hpr0 : 0 ≤ pr) (hpr1 : pr ≤ 1) (hprB : pr ≤ B) (hPG : P ≤ G) (hB0 : 0 ≤ B) (hSE : S ≤ E)
    (hfin : G * B + E + Z + 1 < T) : Wc * pr + Z + 1 < T := by
  have e1 : Wc * pr ≤ (P + S) * pr := mul_le_mul_of_nonneg_right hW hpr0
  have e2 : P * pr ≤ P * B := mul_le_mul_of_nonneg_left hprB hP0
  have e3 : P * B ≤ G * B := mul_le_mul_of_nonneg_right hPG hB0
  have e4 : S * pr ≤ S := mul_le_of_le_one_right hS0 hpr1
  nlinarith

theorem cov_a_construct (y N t z w : ℕ) (X : ℝ)
    (hw : w = y / 2) (ht3 : 3 ≤ t) (htz : t < z) (hzw : z < w)
    (hXN : X < (N : ℝ)) (hNpos : ∀ q : ℕ, q.Prime → 2 < q → 0 < N % q)
    (hcnt : ∀ W : Finset ℕ, (∀ p ∈ W, p.Prime ∧ 2 < p ∧ p < N ∧
        ∀ q : ℕ, q.Prime → 2 < q → (q ≤ t ∨ (z < q ∧ q ≤ w)) → ¬ q ∣ N - p) →
      (W.card : ℝ) * ∏ q ∈ (Finset.Ioc t z).filter Nat.Prime, (1 - 1 / ((q : ℝ) - 1)) + z + 1 <
        (((Finset.Ioc (y / 2) y).filter Nat.Prime).card : ℝ)) :
    ∃ a : ℕ → ℕ,
        (∀ q : ℕ, q.Prime → 2 < q → q ≤ y → 0 < a q ∧ a q < q) ∧
        (∀ p : ℕ, p.Prime → 2 < p → (p : ℝ) ≤ X →
          ∃ q : ℕ, q.Prime ∧ 2 < q ∧ q ≤ y ∧ q ≠ p ∧ p % q = a q) := by
  have hfl : ∀ p : ℕ, 0 < p → p ∈ Finset.range (⌊X⌋₊ + 1) → p < N := by
    intro p hp0 hp
    rw [Finset.mem_range, Nat.lt_succ_iff] at hp
    have h1 : (p : ℝ) ≤ X := (Nat.le_floor_iff' (by omega)).1 hp
    have h2 : (p : ℝ) < (N : ℝ) := lt_of_le_of_lt h1 hXN
    exact_mod_cast h2
  set Q : Finset ℕ := (Finset.Ioc t z).filter Nat.Prime with hQdef
  set W : Finset ℕ := (Finset.range (⌊X⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ z < p ∧
      ∀ q ≤ w, q.Prime → 2 < q → (q ≤ t ∨ z < q) → p % q ≠ N % q)
    with hWdef
  have hQ : ∀ q ∈ Q, q.Prime ∧ 3 ≤ q := by
    intro q hq
    rw [hQdef, Finset.mem_filter, Finset.mem_Ioc] at hq
    exact ⟨hq.2, by omega⟩
  have hWQ : ∀ p ∈ W, ∀ q ∈ Q, ¬ q ∣ p := by
    intro p hp q hq hdvd
    rw [hWdef, Finset.mem_filter] at hp
    rw [hQdef, Finset.mem_filter, Finset.mem_Ioc] at hq
    rcases (Nat.dvd_prime hp.2.1).1 hdvd with h1 | h1
    · exact hq.2.one_lt.ne' h1
    · omega
  obtain ⟨g, hg, hgcard⟩ := cov_greedy Q hQ W hWQ
  set a0 : ℕ → ℕ := fun q => if q ≤ t then N % q else if q ≤ z then g q else N % q
    with ha0
  set V : Finset ℕ := (Finset.range (⌊X⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧
      ∀ q ≤ w, q.Prime → 2 < q → q ≠ p → p % q ≠ a0 q) with hVdef
  set L : Finset ℕ := (Finset.Ioc (y / 2) y).filter Nat.Prime with hLdef
  have hWprop : ∀ p ∈ W, p.Prime ∧ 2 < p ∧ p < N ∧
      ∀ q : ℕ, q.Prime → 2 < q → (q ≤ t ∨ (z < q ∧ q ≤ w)) → ¬ q ∣ N - p := by
    intro p hp
    rw [hWdef, Finset.mem_filter] at hp
    obtain ⟨hpr, hp, hp2, hzp, hcov⟩ := hp
    have hpN : p < N := hfl p (by omega) hpr
    refine ⟨hp, hp2, hpN, ?_⟩
    intro q hq hq2 hqr hdvd
    have hmod : p % q = N % q := (cov_mod_eq_iff_dvd hpN.le).2 hdvd
    have hqw : q ≤ w := by omega
    exact hcov q hqw hq hq2 (by omega) hmod
  have hVsub : V ⊆ Finset.Icc 1 z ∪ W.filter (fun p => ∀ q ∈ Q, p % q ≠ g q) := by
    intro p hp
    rw [hVdef, Finset.mem_filter] at hp
    obtain ⟨hpr, hp, hp2, hcov⟩ := hp
    rw [Finset.mem_union]
    by_cases hpz : p ≤ z
    · left
      rw [Finset.mem_Icc]
      omega
    · right
      rw [Finset.mem_filter]
      constructor
      · rw [hWdef, Finset.mem_filter]
        refine ⟨hpr, hp, hp2, by omega, ?_⟩
        intro q hqw hq hq2 hqr hmod
        have hqp : q ≠ p := by
          intro hqp
          subst hqp
          rw [Nat.mod_self] at hmod
          have := hNpos q hq hq2
          omega
        apply hcov q hqw hq hq2 hqp
        rw [hmod]
        rcases hqr with hqt | hzq
        · simp only [ha0, hqt, ↓reduceIte]
        · have h1 : ¬ q ≤ t := by omega
          have h2 : ¬ q ≤ z := by omega
          simp only [ha0, h1, h2, ↓reduceIte]
      · intro q hq hmod
        rw [hQdef, Finset.mem_filter, Finset.mem_Ioc] at hq
        have hqw : q ≤ w := by omega
        apply hcov q hqw hq.2 (by omega) (by omega)
        have h1 : ¬ q ≤ t := by omega
        have h2 : q ≤ z := hq.1.2
        simp only [ha0, h1, h2, ↓reduceIte]
        exact hmod
  have hVcard : V.card + 1 ≤ L.card := by
    have h1 : V.card ≤ z + (W.filter (fun p => ∀ q ∈ Q, p % q ≠ g q)).card := by
      calc V.card ≤ (Finset.Icc 1 z ∪ W.filter (fun p => ∀ q ∈ Q, p % q ≠ g q)).card :=
            Finset.card_le_card hVsub
        _ ≤ (Finset.Icc 1 z).card + (W.filter (fun p => ∀ q ∈ Q, p % q ≠ g q)).card :=
            Finset.card_union_le _ _
        _ = z + (W.filter (fun p => ∀ q ∈ Q, p % q ≠ g q)).card := by
            rw [Nat.card_Icc]
            omega
    have h2 := hcnt W hWprop
    have h3 : (V.card : ℝ) ≤ z + (W.filter (fun p => ∀ q ∈ Q, p % q ≠ g q)).card := by
      exact_mod_cast h1
    have h4 : ((V.card + 1 : ℕ) : ℝ) < L.card := by
      push_cast
      linarith
    exact_mod_cast h4.le
  obtain ⟨f, hfL, hfinj⟩ := cov_hall V L hVcard
  refine ⟨fun q => if q ≤ w then a0 q else
      if q ∈ V.image f then Function.invFunOn f (V : Set ℕ) q % q else 1, ?_, ?_⟩
  · intro q hq hq2 hqy
    by_cases hqw : q ≤ w
    · simp only [hqw, ↓reduceIte]
      by_cases hqt : q ≤ t
      · simp only [ha0, hqt, ↓reduceIte]
        exact ⟨hNpos q hq hq2, Nat.mod_lt _ (by omega)⟩
      · by_cases hqz : q ≤ z
        · simp only [ha0, hqt, hqz, ↓reduceIte]
          apply hg q
          rw [hQdef, Finset.mem_filter, Finset.mem_Ioc]
          exact ⟨⟨by omega, hqz⟩, hq⟩
        · simp only [ha0, hqt, hqz, ↓reduceIte]
          exact ⟨hNpos q hq hq2, Nat.mod_lt _ (by omega)⟩
    · simp only [hqw, ↓reduceIte]
      by_cases hqi : q ∈ V.image f
      · simp only [hqi, ↓reduceIte]
        rw [Finset.mem_image] at hqi
        obtain ⟨p, hpV, rfl⟩ := hqi
        have hinv : Function.invFunOn f (V : Set ℕ) (f p) = p :=
          hfinj.leftInvOn_invFunOn (Finset.mem_coe.2 hpV)
        rw [hinv]
        have hpV' := hpV
        rw [hVdef, Finset.mem_filter] at hpV'
        exact ⟨cov_a_prime_mod_pos hpV'.2.1 hq (hfL p hpV).2, Nat.mod_lt _ (by omega)⟩
      · simp only [hqi, ↓reduceIte]
        omega
  · intro p hp hp2 hpX
    have hpr : p ∈ Finset.range (⌊X⌋₊ + 1) := by
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact (Nat.le_floor_iff' (by omega)).2 hpX
    by_cases hpV : p ∈ V
    · have hfp := hfL p hpV
      have hfpL := hfp.1
      rw [hLdef, Finset.mem_filter, Finset.mem_Ioc] at hfpL
      refine ⟨f p, hfpL.2, by omega, hfpL.1.2, hfp.2, ?_⟩
      have hqw : ¬ f p ≤ w := by omega
      have hqi : f p ∈ V.image f := Finset.mem_image_of_mem f hpV
      have hinv : Function.invFunOn f (V : Set ℕ) (f p) = p :=
        hfinj.leftInvOn_invFunOn (Finset.mem_coe.2 hpV)
      simp only [hqw, hqi, hinv, ↓reduceIte]
    · have hnot : ¬ (p.Prime ∧ 2 < p ∧
          ∀ q ≤ w, q.Prime → 2 < q → q ≠ p → p % q ≠ a0 q) := by
        intro h
        apply hpV
        rw [hVdef, Finset.mem_filter]
        exact ⟨hpr, h⟩
      push Not at hnot
      obtain ⟨q, hqw, hq, hq2, hqp, hmod⟩ := hnot hp hp2
      refine ⟨q, hq, hq2, by omega, hqp, ?_⟩
      have hqw' : q ≤ w := by omega
      simp only [hqw', ↓reduceIte]
      exact hmod

theorem cov_main :
    ∃ c : ℝ, 0 < c ∧ ∃ y₀ : ℕ, 16 ≤ y₀ ∧ ∀ y : ℕ, y₀ ≤ y →
      ∃ a : ℕ → ℕ,
        (∀ q : ℕ, q.Prime → 2 < q → q ≤ y → 0 < a q ∧ a q < q) ∧
        (∀ p : ℕ, p.Prime → 2 < p →
          (p : ℝ) ≤ c * (y : ℝ) * Real.log (y : ℝ) * Real.log (Real.log (y : ℝ)) →
          ∃ q : ℕ, q.Prime ∧ 2 < q ∧ q ≤ y ∧ q ≠ p ∧ p % q = a q) := by
  obtain ⟨C5, hC5, hgf⟩ := greedy_factor
  obtain ⟨K, hK⟩ := cov_pp_bound
  obtain ⟨y1, hy1⟩ := large_primes
  obtain ⟨y2, hy2, hpar⟩ := params 4114 C5 (by norm_num) hC5 K
  refine ⟨1, one_pos, max y2 y1, le_trans hy2 (le_max_left _ _), ?_⟩
  intro y hy
  have hbig := hy1 y (le_trans (le_max_right _ _) hy)
  obtain ⟨hKk, ht3, htz, hz8, hzw, hXN, -, hN2, hfin⟩ := hpar y (le_trans (le_max_left _ _) hy)
  set X : ℝ := (y : ℝ) * Real.log (y : ℝ) * Real.log (Real.log (y : ℝ)) with hX
  set k : ℕ := Nat.log 2 ⌊X⌋₊ + 1 with hk
  set w : ℕ := y / 2 with hw
  set t : ℕ := 2 ^ k / w + 1 with ht
  set z : ℕ := ⌊Real.exp (Real.sqrt (Real.log (y : ℝ)) / 4)⌋₊ with hz
  have hw0 : 0 < w := by omega
  have htw : 2 ^ k < t * (w + 1) := by
    have h1 := Nat.lt_div_mul_add (a := 2 ^ k) hw0
    have h2 : 2 ^ k / w * w + w = t * w := by
      rw [ht]
      ring
    have h3 : t * w ≤ t * (w + 1) := Nat.mul_le_mul_left _ (Nat.le_succ w)
    calc 2 ^ k < 2 ^ k / w * w + w := h1
      _ = t * w := h2
      _ ≤ t * (w + 1) := h3
  have hNeven : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
  have hNpos : ∀ q : ℕ, q.Prime → 2 < q → 0 < 2 ^ k % q := fun q hq hq2 =>
    cov_a_mod_pos hq hq2 k
  have hQ3 : ∀ q ∈ (Finset.Ioc t z).filter Nat.Prime, 3 ≤ q := by
    intro q hq
    rw [Finset.mem_filter, Finset.mem_Ioc] at hq
    omega
  have hpr := cov_a_prod_bounds _ hQ3
  have hN1 : (1 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < 2 ^ k)
  have hlogN : 0 < Real.log ((2 ^ k : ℕ) : ℝ) := Real.log_pos hN1
  have hpb := hK k hKk
  have hPG : ((OAI.Problem337.PrimePairSieve.primePairs (2 ^ k)).card : ℝ) ≤
      4114 * ((2 ^ k : ℕ) : ℝ) / Real.log ((2 ^ k : ℕ) : ℝ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    exact hpb
  have hz1 : (1 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 1 < z)
  have hlogz : 0 < Real.log (z : ℝ) := Real.log_pos hz1
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 1 ≤ t)
  have hlogt : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg ht1
  have hB0 : 0 ≤ C5 * Real.log (t : ℝ) ^ 12 / Real.log (z : ℝ) := by positivity
  have hgfz := hgf t z ht3 htz.le
  have hrk := rankin_smooth (2 ^ k) z hz8 (by omega)
  have hfin' := lt_of_lt_of_le hfin hbig
  obtain ⟨a, ha1, ha2⟩ := cov_a_construct y (2 ^ k) t z w X hw ht3 htz hzw hXN hNpos (by
    intro W hW
    have hWc := cov_a_W_card (2 ^ k) t z w W hNeven htw hW
    have hWc' : (W.card : ℝ) ≤ ((OAI.Problem337.PrimePairSieve.primePairs (2 ^ k)).card : ℝ) +
        ((Nat.smoothNumbersUpTo (2 ^ k) (z + 1)).card : ℝ) := by
      exact_mod_cast hWc
    exact cov_a_real _ _ _ _ _ _ _ _ _ hWc' (Nat.cast_nonneg _) (Nat.cast_nonneg _) hpr.1 hpr.2
      hgfz hPG hB0 hrk hfin')
  refine ⟨a, ha1, fun p hp hp2 hpX => ha2 p hp hp2 ?_⟩
  rw [hX]
  linarith

end

end SPCL

/-! ### Region FINAL -/

theorem Conjectures.Goldbach.StrictPrimeCoveringLoglogGain : (by
  classical
  exact
    ∃ c : ℝ, 0 < c ∧ ∃ y₀ : ℕ, 16 ≤ y₀ ∧ ∀ y : ℕ, y₀ ≤ y →
      ∃ a : ℕ → ℕ,
        (∀ q : ℕ, q.Prime → 2 < q → q ≤ y → 0 < a q ∧ a q < q) ∧
        (∀ p : ℕ, p.Prime → 2 < p →
          (p : ℝ) ≤ c * (y : ℝ) * Real.log (y : ℝ) * Real.log (Real.log (y : ℝ)) →
          ∃ q : ℕ, q.Prime ∧ 2 < q ∧ q ≤ y ∧ q ≠ p ∧ p % q = a q)) := by
  exact SPCL.cov_main
