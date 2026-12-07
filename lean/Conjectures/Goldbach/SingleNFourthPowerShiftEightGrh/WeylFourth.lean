import Mathlib
import Conjectures.Goldbach.SingleNMajorMainAndSieveL2

/-!
# Fourth-power Weyl inequality and minor-arc bound

Proves the elementary divisor bound `τ(n) ≤ C_δ n^δ`, Dirichlet's approximation
theorem, the reciprocal-distance sum over a progression, and three-step Weyl
differencing for `F4 M α = ∑_{m=1}^M e(2 m^4 α)`.
-/

namespace Conjectures.Goldbach.SingleNFourthPowerShiftEightGrh.WeylFourth

open scoped BigOperators
open Finset Filter Topology MeasureTheory
open Conjectures.Goldbach.SingleNMajorMainAndSieveL2Aux

noncomputable section

/-- The fourth-power exponential sum `∑_{m=1}^M e(2 m^4 α)`. -/
def F4 (M : ℕ) (α : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 M, e (2 * ((m : ℝ) ^ 4) * α)

lemma F4_continuous (M : ℕ) : Continuous (F4 M) := by
  unfold F4
  refine continuous_sum_complex _ fun m _ => ?_
  exact continuous_e.comp (continuous_const.mul continuous_id)

lemma F4_periodic (M : ℕ) : Function.Periodic (F4 M) 1 := by
  intro α
  unfold F4
  refine Finset.sum_congr rfl fun m _ => ?_
  have h : 2 * ((m : ℝ) ^ 4) * (α + 1) = 2 * ((m : ℝ) ^ 4) * α + (((2 * m ^ 4 : ℕ) : ℤ) : ℝ) := by
    push_cast
    ring
  rw [h, e_add, e_int, mul_one]

lemma norm_F4_le (M : ℕ) (α : ℝ) : ‖F4 M α‖ ≤ (M : ℝ) := by
  unfold F4
  calc ‖∑ m ∈ Finset.Icc 1 M, e (2 * ((m : ℝ) ^ 4) * α)‖
      ≤ ∑ m ∈ Finset.Icc 1 M, ‖e (2 * ((m : ℝ) ^ 4) * α)‖ := norm_sum_le _ _
    _ = ∑ _m ∈ Finset.Icc 1 M, (1 : ℝ) := Finset.sum_congr rfl fun _ _ => norm_e _
    _ = (M : ℝ) := by simp

/-! ## Section 1: Elementary divisor bound `τ(n) ≤ C_δ n^δ` -/

lemma nat_add_one_le_two_pow (a : ℕ) : (a + 1 : ℝ) ≤ (2 : ℝ) ^ a := by
  induction a with
  | zero => norm_num
  | succ k ih =>
    push_cast
    rw [pow_succ]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    linarith

lemma divisor_prime_factor_le (δ : ℝ) (hδ : 0 < δ) (p a : ℕ) (hp : p.Prime) :
    ((a + 1 : ℕ) : ℝ) / (((p ^ a : ℕ) : ℝ) ^ δ) ≤
      if (p : ℝ) ≤ (2 : ℝ) ^ (1 / δ) then max 1 (1 / (δ * Real.log 2)) else 1 := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hpa_pos : (0 : ℝ) < ((p ^ a : ℕ) : ℝ) ^ δ :=
    Real.rpow_pos_of_pos (by exact_mod_cast pow_pos hp.pos a) δ
  have hrpow_eq : ((p ^ a : ℕ) : ℝ) ^ δ = ((p : ℝ) ^ δ) ^ a := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) a, ← Real.rpow_mul hp_pos.le,
      mul_comm, Real.rpow_mul hp_pos.le, Real.rpow_natCast]
  split_ifs with hple
  · set η : ℝ := δ * Real.log 2
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hη : 0 < η := mul_pos hδ hlog2
    have hpow_ge : 1 + (a : ℝ) * η ≤ ((p ^ a : ℕ) : ℝ) ^ δ := by
      have hlogp : Real.log 2 ≤ Real.log (p : ℝ) := Real.log_le_log (by norm_num) hp2
      have hexp_eq : ((p ^ a : ℕ) : ℝ) ^ δ = Real.exp ((a : ℝ) * (δ * Real.log (p : ℝ))) := by
        rw [Nat.cast_pow, Real.rpow_def_of_pos (pow_pos hp_pos a), Real.log_pow]
        congr 1; ring
      rw [hexp_eq]
      calc 1 + (a : ℝ) * η ≤ Real.exp ((a : ℝ) * η) := by linarith [Real.add_one_le_exp ((a : ℝ) * η)]
        _ ≤ Real.exp ((a : ℝ) * (δ * Real.log (p : ℝ))) := by
            apply Real.exp_le_exp.mpr
            dsimp only [η]
            have h1 : δ * Real.log 2 ≤ δ * Real.log (p : ℝ) := mul_le_mul_of_nonneg_left hlogp hδ.le
            exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg a)
    rw [div_le_iff₀ hpa_pos]
    have hmax1 : 1 ≤ max 1 (1 / η) := le_max_left _ _
    have hmax2 : 1 / η ≤ max 1 (1 / η) := le_max_right _ _
    have hηmul : 1 ≤ max 1 (1 / η) * η := by
      have := mul_le_mul_of_nonneg_right hmax2 hη.le
      rwa [one_div_mul_cancel hη.ne'] at this
    have hlin : ((a + 1 : ℕ) : ℝ) ≤ max 1 (1 / η) * (1 + (a : ℝ) * η) := by
      push_cast
      have ha_nn : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
      nlinarith
    exact hlin.trans (mul_le_mul_of_nonneg_left hpow_ge (le_trans (by norm_num) hmax1))
  · push_neg at hple
    have h2le : (2 : ℝ) ≤ (p : ℝ) ^ δ := by
      have h1 : ((2 : ℝ) ^ (1 / δ)) ^ δ ≤ (p : ℝ) ^ δ :=
        Real.rpow_le_rpow (by positivity) hple.le hδ.le
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hδ.ne', Real.rpow_one] at h1
      exact h1
    rw [div_le_one hpa_pos, hrpow_eq]
    calc ((a + 1 : ℕ) : ℝ) = (a : ℝ) + 1 := by push_cast; ring
      _ ≤ (2 : ℝ) ^ a := nat_add_one_le_two_pow a
      _ ≤ ((p : ℝ) ^ δ) ^ a := pow_le_pow_left₀ (by norm_num) h2le a

lemma card_divisors_le_rpow (δ : ℝ) (hδ : 0 < δ) :
    ∃ C_div : ℝ, 0 < C_div ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_div * (n : ℝ) ^ δ := by
  set B : ℕ := ⌈(2 : ℝ) ^ (1 / δ)⌉₊
  set P : Finset ℕ := (Finset.Icc 2 B).filter Nat.Prime
  set K : ℝ := max 1 (1 / (δ * Real.log 2))
  have hK1 : 1 ≤ K := le_max_left _ _
  refine ⟨K ^ P.card, pow_pos (by linarith) _, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hcard : (n.divisors.card : ℝ) =
      ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by
    rw [Nat.card_divisors hn0, Nat.cast_prod]
  have hn_prod : ((n : ℕ) : ℝ) ^ δ =
      ∏ p ∈ n.primeFactors, (((p ^ n.factorization p : ℕ) : ℝ) ^ δ) := by
    have hfac : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      have h := Nat.prod_factorization_pow_eq_self hn0
      simpa [Finsupp.prod, Nat.support_factorization] using h.symm
    conv_lhs => rw [hfac, Nat.cast_prod]
    have hprod_rpow : ∀ s : Finset ℕ, (∏ p ∈ s, ((p ^ n.factorization p : ℕ) : ℝ)) ^ δ =
        ∏ p ∈ s, (((p ^ n.factorization p : ℕ) : ℝ) ^ δ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert p t hpt ih =>
        rw [Finset.prod_insert hpt, Finset.prod_insert hpt,
          Real.mul_rpow (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _), ih]
    exact hprod_rpow n.primeFactors
  have hn_rpow_pos : (0 : ℝ) < (n : ℝ) ^ δ := Real.rpow_pos_of_pos (by positivity) δ
  rw [← div_le_iff₀ hn_rpow_pos, hcard, hn_prod, ← Finset.prod_div_distrib]
  calc ∏ p ∈ n.primeFactors, (((n.factorization p + 1 : ℕ) : ℝ) / (((p ^ n.factorization p : ℕ) : ℝ) ^ δ))
      ≤ ∏ p ∈ n.primeFactors, (if (p : ℝ) ≤ (2 : ℝ) ^ (1 / δ) then K else 1) := by
        refine Finset.prod_le_prod₀ (fun p _ => by positivity) fun p hp => ?_
        exact divisor_prime_factor_le δ hδ p (n.factorization p) (Nat.prime_of_mem_primeFactors hp)
    _ = ∏ _p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ (2 : ℝ) ^ (1 / δ)), K := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    _ = K ^ (n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ (2 : ℝ) ^ (1 / δ))).card := by
        rw [Finset.prod_const]
    _ ≤ K ^ P.card := by
        apply pow_le_pow_right₀ hK1
        apply Finset.card_le_card
        intro p hp
        obtain ⟨hpf, hple⟩ := Finset.mem_filter.mp hp
        have hpr := Nat.prime_of_mem_primeFactors hpf
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, ?_⟩, hpr⟩
        have hleB : (p : ℝ) ≤ (B : ℝ) := hple.trans (Nat.le_ceil _)
        exact_mod_cast hleB

/-! ## Section 2: Dirichlet's approximation theorem -/

lemma dirichlet_approx (α : ℝ) (Q : ℕ) (hQ : 1 ≤ Q) :
    ∃ q : ℕ, ∃ a : ℤ, 1 ≤ q ∧ q ≤ Q ∧ Int.gcd a q = 1 ∧
      |α - (a : ℝ) / (q : ℝ)| < 1 / ((q : ℝ) * (Q : ℝ)) := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := by positivity
  let f : Fin (Q + 1) → Fin Q := fun k =>
    ⟨⌊(Q : ℝ) * Int.fract ((k.val : ℝ) * α)⌋₊, by
      have hfr := Int.fract_lt_one ((k.val : ℝ) * α)
      have hmul : (Q : ℝ) * Int.fract ((k.val : ℝ) * α) < (Q : ℝ) := by nlinarith
      exact (Nat.floor_lt (mul_nonneg hQpos.le (Int.fract_nonneg _))).mpr hmul⟩
  have hcard : Fintype.card (Fin Q) < Fintype.card (Fin (Q + 1)) := by simp
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hdiff : ∃ j1 j2 : ℕ, j1 < j2 ∧ j2 ≤ Q ∧
      |Int.fract ((j2 : ℝ) * α) - Int.fract ((j1 : ℝ) * α)| < 1 / (Q : ℝ) := by
    have hval_eq : ⌊(Q : ℝ) * Int.fract ((i.val : ℝ) * α)⌋₊ =
        ⌊(Q : ℝ) * Int.fract ((j.val : ℝ) * α)⌋₊ := congrArg Fin.val hfeq
    set m := ⌊(Q : ℝ) * Int.fract ((i.val : ℝ) * α)⌋₊
    have hi_lo : (m : ℝ) ≤ (Q : ℝ) * Int.fract ((i.val : ℝ) * α) :=
      Nat.floor_le (mul_nonneg hQpos.le (Int.fract_nonneg _))
    have hi_hi : (Q : ℝ) * Int.fract ((i.val : ℝ) * α) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hj_lo : (m : ℝ) ≤ (Q : ℝ) * Int.fract ((j.val : ℝ) * α) := by
      rw [hval_eq]; exact Nat.floor_le (mul_nonneg hQpos.le (Int.fract_nonneg _))
    have hj_hi : (Q : ℝ) * Int.fract ((j.val : ℝ) * α) < (m : ℝ) + 1 := by
      rw [hval_eq]; exact Nat.lt_floor_add_one _
    have habs_mul : |(Q : ℝ) * (Int.fract ((j.val : ℝ) * α) - Int.fract ((i.val : ℝ) * α))| < 1 := by
      rw [mul_sub, abs_lt]
      constructor <;> linarith
    have habs : |Int.fract ((j.val : ℝ) * α) - Int.fract ((i.val : ℝ) * α)| < 1 / (Q : ℝ) := by
      rw [abs_mul, abs_of_pos hQpos] at habs_mul
      rw [lt_div_iff₀ hQpos]
      linarith
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact ⟨i.val, j.val, hlt, Nat.le_of_lt_succ j.isLt, habs⟩
    · refine ⟨j.val, i.val, hgt, Nat.le_of_lt_succ i.isLt, ?_⟩
      rwa [abs_sub_comm]
  obtain ⟨j1, j2, hlt, hj2Q, habs⟩ := hdiff
  set q' : ℕ := j2 - j1
  set a' : ℤ := ⌊(j2 : ℝ) * α⌋ - ⌊(j1 : ℝ) * α⌋
  have hq'1 : 1 ≤ q' := by omega
  have hq'Q : q' ≤ Q := by omega
  have hlin : (q' : ℝ) * α - (a' : ℝ) = Int.fract ((j2 : ℝ) * α) - Int.fract ((j1 : ℝ) * α) := by
    dsimp only [q', a', Int.fract]
    rw [Nat.cast_sub hlt.le, Int.cast_sub]
    ring
  have hq'abs : |(q' : ℝ) * α - (a' : ℝ)| < 1 / (Q : ℝ) := by rwa [hlin]
  set g : ℕ := Int.gcd a' q'
  have hg_dvd_q : g ∣ q' := Int.ofNat_dvd.mp (Int.gcd_dvd_right a' (q' : ℤ))
  have hg_dvd_a : (g : ℤ) ∣ a' := Int.gcd_dvd_left a' (q' : ℤ)
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd_q (by omega)
  set q : ℕ := q' / g
  set a : ℤ := a' / (g : ℤ)
  have hq_mul : q * g = q' := Nat.div_mul_cancel hg_dvd_q
  have ha_mul : a * (g : ℤ) = a' := Int.ediv_mul_cancel hg_dvd_a
  have hq1 : 1 ≤ q := by
    by_contra h
    have hq0 : q = 0 := Nat.eq_zero_of_not_pos (by omega)
    rw [hq0, zero_mul] at hq_mul
    omega
  have hqQ : q ≤ Q := (Nat.div_le_self q' g).trans hq'Q
  have hcop : Int.gcd a q = 1 := by
    have h1 : Int.gcd (a * (g : ℤ)) ((q * g : ℕ) : ℤ) = g := by rw [ha_mul, hq_mul]
    have h2 : Int.gcd (a * (g : ℤ)) ((q * g : ℕ) : ℤ) = Int.gcd a q * g := by
      unfold Int.gcd
      rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast, Int.natAbs_natCast, Nat.gcd_mul_right]
    rw [h2] at h1
    exact Nat.eq_of_mul_eq_mul_right hg_pos (by simpa using h1)
  refine ⟨q, a, hq1, hqQ, hcop, ?_⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hgposR : (0 : ℝ) < (g : ℝ) := by positivity
  have hg1R : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
  have hfactor : (q' : ℝ) * α - (a' : ℝ) = (g : ℝ) * ((q : ℝ) * α - (a : ℝ)) := by
    have hqR : (q' : ℝ) = (q : ℝ) * (g : ℝ) := by exact_mod_cast hq_mul.symm
    have haR : (a' : ℝ) = (a : ℝ) * (g : ℝ) := by exact_mod_cast ha_mul.symm
    rw [hqR, haR]; ring
  have hqabs : |(q : ℝ) * α - (a : ℝ)| < 1 / (Q : ℝ) := by
    rw [hfactor, abs_mul, abs_of_pos hgposR] at hq'abs
    have hle : |(q : ℝ) * α - (a : ℝ)| ≤ (g : ℝ) * |(q : ℝ) * α - (a : ℝ)| :=
      le_mul_of_one_le_left (abs_nonneg _) hg1R
    exact hle.trans_lt hq'abs
  have hdiv : |α - (a : ℝ) / (q : ℝ)| = |(q : ℝ) * α - (a : ℝ)| / (q : ℝ) := by
    rw [show α - (a : ℝ) / (q : ℝ) = ((q : ℝ) * α - (a : ℝ)) / (q : ℝ) by
      field_simp [hqpos.ne'], abs_div, abs_of_pos hqpos]
  rw [hdiv, div_lt_div_iff₀ hqpos (mul_pos hqpos hQpos)]
  have h1 := (lt_div_iff₀ hQpos).mp hqabs
  nlinarith

/-! ## Section 3: Distance to nearest integer and geometric progression sum -/

/-- Distance from a real number to the nearest integer. -/
def distInt (x : ℝ) : ℝ := |x - (round x : ℝ)|

lemma distInt_nonneg (x : ℝ) : 0 ≤ distInt x := abs_nonneg _

lemma distInt_le_half (x : ℝ) : distInt x ≤ 1 / 2 := abs_sub_round x

lemma distInt_le_abs_sub_int (x : ℝ) (k : ℤ) : distInt x ≤ |x - (k : ℝ)| := by
  unfold distInt
  by_cases hk : k = round x
  · rw [hk]
  · have hge1 : (1 : ℝ) ≤ |(round x : ℝ) - (k : ℝ)| := by
      have hne : round x - k ≠ 0 := sub_ne_zero.mpr (Ne.symm hk)
      have habs : (1 : ℤ) ≤ |round x - k| := Int.one_le_abs hne
      have hcast : (1 : ℝ) ≤ ((|round x - k| : ℤ) : ℝ) := by exact_mod_cast habs
      simpa using hcast
    have hhalf : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
    have htri : |(round x : ℝ) - (k : ℝ)| ≤ |x - (round x : ℝ)| + |x - (k : ℝ)| := by
      have heq : (round x : ℝ) - (k : ℝ) = -(x - (round x : ℝ)) + (x - (k : ℝ)) := by ring
      rw [heq]
      exact (abs_add_le _ _).trans (by rw [abs_neg])
    linarith

lemma distInt_add_int (x : ℝ) (k : ℤ) : distInt (x + (k : ℝ)) = distInt x := by
  have h1 : distInt (x + (k : ℝ)) ≤ distInt x := by
    have := distInt_le_abs_sub_int (x + (k : ℝ)) (round x + k)
    push_cast at this
    simpa [distInt, add_sub_add_right_eq_sub] using this
  have h2 : distInt x ≤ distInt (x + (k : ℝ)) := by
    have := distInt_le_abs_sub_int x (round (x + (k : ℝ)) - k)
    push_cast at this
    have heq : x - ((round (x + (k : ℝ)) : ℝ) - (k : ℝ)) = (x + (k : ℝ)) - (round (x + (k : ℝ)) : ℝ) := by ring
    rwa [heq] at this
  exact le_antisymm h1 h2

lemma distInt_tri (x y : ℝ) : distInt x - |y| ≤ distInt (x + y) := by
  have h := distInt_le_abs_sub_int x (round (x + y))
  have htri : |x - (round (x + y) : ℝ)| ≤ |(x + y) - (round (x + y) : ℝ)| + |y| := by
    have heq : x - (round (x + y) : ℝ) = ((x + y) - (round (x + y) : ℝ)) + (-y) := by ring
    rw [heq]
    exact (abs_add_le _ _).trans (by rw [abs_neg])
  unfold distInt at h ⊢
  linarith

lemma norm_e_sub_one_ge_distInt (x : ℝ) : 4 * distInt x ≤ ‖e x - 1‖ := by
  set β : ℝ := x - (round x : ℝ)
  have heq : e x = e β := by
    have hx : x = β + (round x : ℝ) := by dsimp only [β]; ring
    rw [hx, e_add, e_int, mul_one]
  rw [heq]
  exact norm_e_sub_one_ge (distInt_le_half x)

/-- Truncated reciprocal distance `min(M, 1 / (2 ‖x‖))`. -/
def recDist (M : ℝ) (x : ℝ) : ℝ :=
  if distInt x = 0 then M else min M (1 / (2 * distInt x))

lemma recDist_nonneg {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : 0 ≤ recDist M x := by
  unfold recDist
  split_ifs with h
  · exact hM
  · exact le_min hM (div_nonneg zero_le_one (mul_nonneg zero_le_two (distInt_nonneg x)))

lemma recDist_le_left (M x : ℝ) : recDist M x ≤ M := by
  unfold recDist
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

lemma recDist_le_inv {M x : ℝ} (hpos : 0 < distInt x) :
    recDist M x ≤ 1 / (2 * distInt x) := by
  unfold recDist
  rw [if_neg hpos.ne']
  exact min_le_right _ _

lemma recDist_add_int (M x : ℝ) (k : ℤ) : recDist M (x + (k : ℝ)) = recDist M x := by
  unfold recDist
  rw [distInt_add_int]

lemma norm_sum_e_Icc_le (L : ℕ) (M : ℝ) (hLM : (L : ℝ) ≤ M) (α : ℝ) :
    ‖∑ m ∈ Finset.Icc 1 L, e ((m : ℝ) * α)‖ ≤ recDist M α := by
  have htriv : ‖∑ m ∈ Finset.Icc 1 L, e ((m : ℝ) * α)‖ ≤ M := by
    calc ‖∑ m ∈ Finset.Icc 1 L, e ((m : ℝ) * α)‖
        ≤ ∑ m ∈ Finset.Icc 1 L, ‖e ((m : ℝ) * α)‖ := norm_sum_le _ _
      _ = (L : ℝ) := by
          rw [Finset.sum_congr rfl fun _ _ => norm_e _, Finset.sum_const, Nat.card_Icc,
            Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
      _ ≤ M := hLM
  unfold recDist
  split_ifs with hd0
  · exact htriv
  · refine le_min htriv ?_
    have hd_pos : 0 < distInt α := lt_of_le_of_ne (distInt_nonneg α) (Ne.symm hd0)
    have hden_ge : 4 * distInt α ≤ ‖e α - 1‖ := norm_e_sub_one_ge_distInt α
    have hne : e α - 1 ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hden_ge
      linarith
    have htele : (∑ m ∈ Finset.Icc 1 L, e ((m : ℝ) * α)) * (e α - 1) =
        e (((L + 1 : ℕ) : ℝ) * α) - e α := by
      clear hLM htriv
      induction L with
      | zero => simp
      | succ k ih =>
        have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp), add_mul, ih]
        have hstep : e (((k + 1 : ℕ) : ℝ) * α) * e α = e (((k + 1 + 1 : ℕ) : ℝ) * α) := by
          rw [← e_add]; congr 1; push_cast; ring
        calc e (((k + 1 : ℕ) : ℝ) * α) * (e α - 1) + (e (((k + 1 : ℕ) : ℝ) * α) - e α)
            = e (((k + 1 : ℕ) : ℝ) * α) * e α - e α := by ring
          _ = e (((k + 1 + 1 : ℕ) : ℝ) * α) - e α := by rw [hstep]
    have hnum : ‖e (((L + 1 : ℕ) : ℝ) * α) - e α‖ ≤ 2 := by
      calc ‖e (((L + 1 : ℕ) : ℝ) * α) - e α‖
          ≤ ‖e (((L + 1 : ℕ) : ℝ) * α)‖ + ‖e α‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_e, norm_e]; norm_num
    have hmul_le : ‖∑ m ∈ Finset.Icc 1 L, e ((m : ℝ) * α)‖ * (4 * distInt α) ≤ 2 := by
      calc ‖∑ m ∈ Finset.Icc 1 L, e ((m : ℝ) * α)‖ * (4 * distInt α)
          ≤ ‖∑ m ∈ Finset.Icc 1 L, e ((m : ℝ) * α)‖ * ‖e α - 1‖ :=
            mul_le_mul_of_nonneg_left hden_ge (norm_nonneg _)
        _ = ‖(∑ m ∈ Finset.Icc 1 L, e ((m : ℝ) * α)) * (e α - 1)‖ := (norm_mul _ _).symm
        _ = ‖e (((L + 1 : ℕ) : ℝ) * α) - e α‖ := by rw [htele]
        _ ≤ 2 := hnum
    rw [le_div_iff₀ (by positivity)]
    linarith

/-! ## Section 4: Reciprocal-distance sum over a progression -/

/-- Distance of `u ∈ ZMod q` to `0` on the discrete circle. -/
def zmodDist (q : ℕ) (u : ZMod q) : ℕ := min u.val (q - u.val)

lemma distInt_zmod_eq (q : ℕ) [NeZero q] (z : ℤ) :
    distInt ((z : ℝ) / (q : ℝ)) = (zmodDist q (z : ZMod q) : ℝ) / (q : ℝ) := by
  have hqpos_nat : 0 < q := NeZero.pos q
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  set u : ZMod q := (z : ZMod q)
  have hu_lt : u.val < q := ZMod.val_lt u
  have hcong : ∃ k : ℤ, z = (u.val : ℤ) + k * (q : ℤ) := by
    have h1 : ((u.val : ℤ) : ZMod q) = (z : ZMod q) := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have h2 : (q : ℤ) ∣ (z - (u.val : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, h1, sub_self]
    obtain ⟨k, hk⟩ := h2
    exact ⟨k, by linarith⟩
  obtain ⟨k, hk⟩ := hcong
  have hshift : (z : ℝ) / (q : ℝ) = (u.val : ℝ) / (q : ℝ) + (k : ℝ) := by
    have hkR : (z : ℝ) = (u.val : ℝ) + (k : ℝ) * (q : ℝ) := by exact_mod_cast hk
    rw [hkR]; field_simp [hqpos.ne']
  rw [hshift, distInt_add_int]
  set x : ℝ := (u.val : ℝ) / (q : ℝ)
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := (div_lt_one hqpos).mpr (by exact_mod_cast hu_lt)
  have hle_min : distInt x ≤ (zmodDist q u : ℝ) / (q : ℝ) := by
    dsimp only [zmodDist]
    by_cases hhalf : u.val ≤ q - u.val
    · rw [min_eq_left hhalf]
      have h0 := distInt_le_abs_sub_int x 0
      rw [Int.cast_zero, sub_zero, abs_of_nonneg hx0] at h0
      exact h0
    · rw [min_eq_right (le_of_not_ge hhalf)]
      have h1 := distInt_le_abs_sub_int x 1
      have heq : |x - ((1 : ℤ) : ℝ)| = ((q - u.val : ℕ) : ℝ) / (q : ℝ) := by
        rw [Int.cast_one, abs_of_nonpos (by linarith), Nat.cast_sub hu_lt.le]
        dsimp only [x]; field_simp [hqpos.ne']; ring
      rwa [heq] at h1
  have hge_min : (zmodDist q u : ℝ) / (q : ℝ) ≤ distInt x := by
    unfold distInt
    set r : ℤ := round x
    have hr_bound : |(r : ℝ) - x| ≤ 1 / 2 := by rw [abs_sub_comm]; exact abs_sub_round x
    have hr_ge : -1 < (r : ℝ) := by linarith [(abs_le.mp hr_bound).1]
    have hr_lt : (r : ℝ) < 2 := by linarith [(abs_le.mp hr_bound).2]
    have hr_cases : r = 0 ∨ r = 1 := by
      have h1 : (-1 : ℤ) < r := by exact_mod_cast hr_ge
      have h2 : r < (2 : ℤ) := by exact_mod_cast hr_lt
      omega
    rcases hr_cases with hr0 | hr1
    · rw [hr0, Int.cast_zero, sub_zero, abs_of_nonneg hx0]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.min_le_left u.val (q - u.val)) hqpos.le
    · rw [hr1, Int.cast_one, abs_of_nonpos (by linarith)]
      have heq : -(x - 1) = ((q - u.val : ℕ) : ℝ) / (q : ℝ) := by
        rw [Nat.cast_sub hu_lt.le]; dsimp only [x]; field_simp [hqpos.ne']; ring
      rw [heq]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.min_le_right u.val (q - u.val)) hqpos.le
  exact le_antisymm hle_min hge_min

lemma card_zmodDist_le_two (q k : ℕ) [NeZero q] :
    (Finset.univ.filter (fun u : ZMod q => zmodDist q u = k)).card ≤ 2 := by
  have hsub : Finset.univ.filter (fun u : ZMod q => zmodDist q u = k) ⊆
      ({(k : ZMod q), -((k : ZMod q))} : Finset (ZMod q)) := by
    intro u hu
    have hk : min u.val (q - u.val) = k := (Finset.mem_filter.mp hu).2
    have hlt : u.val < q := ZMod.val_lt u
    rcases min_cases u.val (q - u.val) with ⟨h1, _⟩ | ⟨h2, _⟩
    · rw [h1] at hk
      rw [Finset.mem_insert, ← hk, ZMod.natCast_zmod_val]
      exact Or.inl rfl
    · rw [h2] at hk
      rw [Finset.mem_insert, Finset.mem_singleton]
      right
      have hsum : (u.val : ZMod q) + (k : ZMod q) = 0 := by
        rw [← Nat.cast_add, show u.val + k = q by omega, ZMod.natCast_self]
      rw [ZMod.natCast_zmod_val] at hsum
      exact eq_neg_of_add_eq_zero_left hsum
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

lemma sum_recDist_block_le {q : ℕ} (hq : 1 ≤ q) {a : ℤ} (hcop : Int.gcd a q = 1)
    {α M : ℝ} (hM : 0 ≤ M) (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2)) (b : ℕ) :
    ∑ r ∈ Finset.Icc 1 q, recDist M (((b * q + r : ℕ) : ℝ) * α) ≤
      5 * M + 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
  haveI : NeZero q := ⟨by omega⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  set θ : ℝ := α - (a : ℝ) / (q : ℝ)
  have hθ : |θ| ≤ 1 / ((q : ℝ) ^ 2) := happrox
  set βb : ℝ := (b : ℝ) * (q : ℝ) * θ
  set kb : ℤ := round ((q : ℝ) * βb)
  set δb : ℝ := βb - (kb : ℝ) / (q : ℝ)
  have hδb : |δb| ≤ 1 / (2 * (q : ℝ)) := by
    have h1 : |(q : ℝ) * βb - (kb : ℝ)| ≤ 1 / 2 := abs_sub_round _
    have heq : δb = ((q : ℝ) * βb - (kb : ℝ)) / (q : ℝ) := by
      dsimp only [δb]; field_simp [hqpos.ne']
    rw [heq, abs_div, abs_of_pos hqpos, div_le_div_iff₀ hqpos (by positivity)]
    nlinarith
  let φ : ℕ → ZMod q := fun r => ((r : ℤ) * a + kb : ZMod q)
  have hφ_bij : ∀ u : ZMod q, ∃! r ∈ Finset.Icc 1 q, φ r = u := by
    have hu_nat : IsUnit (a.natAbs : ZMod q) := (ZMod.isUnit_iff_coprime a.natAbs q).mpr (by
      have h := hcop; unfold Int.gcd at h; exact h)
    have hu_unit : IsUnit (a : ZMod q) := by
      rcases Int.natAbs_eq a with ha | ha
      · rw [ha, Int.cast_natCast]; exact hu_nat
      · rw [ha, Int.cast_neg, Int.cast_natCast]; exact hu_nat.neg
    obtain ⟨ua, hua⟩ := hu_unit
    intro u
    set w : ZMod q := ua⁻¹.val * (u - (kb : ZMod q))
    set r0 : ℕ := if w.val = 0 then q else w.val
    have hr0_mem : r0 ∈ Finset.Icc 1 q := by
      dsimp only [r0]
      split_ifs with h0
      · exact Finset.mem_Icc.mpr ⟨hq, le_rfl⟩
      · have hlt := ZMod.val_lt w
        exact Finset.mem_Icc.mpr ⟨by omega, hlt.le⟩
    have hr0_cast : (r0 : ZMod q) = w := by
      dsimp only [r0]
      split_ifs with h0
      · rw [ZMod.natCast_self]
        exact (ZMod.val_eq_zero w).mp h0 |>.symm
      · exact ZMod.natCast_zmod_val w
    refine ⟨r0, ⟨hr0_mem, ?_⟩, ?_⟩
    · dsimp only [φ]
      rw [Int.cast_natCast, hr0_cast, ← hua]
      dsimp only [w]
      calc (ua⁻¹ : (ZMod q)ˣ).val * (u - (kb : ZMod q)) * (ua : (ZMod q)ˣ).val + (kb : ZMod q)
          = ((ua⁻¹ : (ZMod q)ˣ).val * (ua : (ZMod q)ˣ).val) * (u - (kb : ZMod q)) + (kb : ZMod q) := by ring
        _ = 1 * (u - (kb : ZMod q)) + (kb : ZMod q) := by rw [Units.inv_mul]
        _ = u := by ring
    · intro r ⟨hr_mem, hru⟩
      have hmul : ((r : ZMod q) - (r0 : ZMod q)) * (ua : (ZMod q)ˣ).val = 0 := by
        dsimp only [φ] at hru
        rw [Int.cast_natCast, ← hua] at hru
        have hr0_eq : (r0 : ZMod q) * (ua : (ZMod q)ˣ).val + (kb : ZMod q) = u := by
          rw [hr0_cast]
          dsimp only [w]
          calc (ua⁻¹ : (ZMod q)ˣ).val * (u - (kb : ZMod q)) * (ua : (ZMod q)ˣ).val + (kb : ZMod q)
              = ((ua⁻¹ : (ZMod q)ˣ).val * (ua : (ZMod q)ˣ).val) * (u - (kb : ZMod q)) + (kb : ZMod q) := by ring
            _ = 1 * (u - (kb : ZMod q)) + (kb : ZMod q) := by rw [Units.inv_mul]
            _ = u := by ring
        linear_combination hru - hr0_eq
      have hrc : (r : ZMod q) = (r0 : ZMod q) := by
        have hmul2 := congrArg (· * (ua⁻¹ : (ZMod q)ˣ).val) hmul
        simp only [mul_assoc, Units.mul_inv, mul_one, zero_mul] at hmul2
        exact sub_eq_zero.mp hmul2
      have hmod : r % q = r0 % q := (ZMod.natCast_eq_natCast_iff r r0 q).mp hrc
      obtain ⟨hr1, hrq⟩ := Finset.mem_Icc.mp hr_mem
      obtain ⟨hr01, hr0q⟩ := Finset.mem_Icc.mp hr0_mem
      by_cases h1 : r = q <;> by_cases h2 : r0 = q
      · rw [h1, h2]
      · rw [h1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · rw [h2, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; exact hmod
  -- Pointwise bound per r in terms of zmodDist q (φ r)
  have hpt : ∀ r ∈ Finset.Icc 1 q,
      recDist M (((b * q + r : ℕ) : ℝ) * α) ≤
        if zmodDist q (φ r) ≤ 2 then M else (q : ℝ) / (zmodDist q (φ r) : ℝ) := by
    intro r hr
    split_ifs with hdle
    · exact recDist_le_left M _
    · have hd3 : 3 ≤ zmodDist q (φ r) := by omega
      have hdR : (3 : ℝ) ≤ (zmodDist q (φ r) : ℝ) := by exact_mod_cast hd3
      have hdecomp : ((b * q + r : ℕ) : ℝ) * α =
          (((r : ℤ) * a + kb : ℤ) : ℝ) / (q : ℝ) + (δb + (r : ℝ) * θ) + ((b : ℤ) * a : ℤ) := by
        dsimp only [δb, βb, θ]
        push_cast
        field_simp [hqpos.ne']
        ring
      have hdist_eq : distInt (((b * q + r : ℕ) : ℝ) * α) =
          distInt ((((r : ℤ) * a + kb : ℤ) : ℝ) / (q : ℝ) + (δb + (r : ℝ) * θ)) := by
        rw [hdecomp, distInt_add_int]
      have hrθ : |(r : ℝ) * θ| ≤ 1 / (q : ℝ) := by
        have hrq : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).2
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg r)]
        calc (r : ℝ) * |θ| ≤ (q : ℝ) * (1 / ((q : ℝ) ^ 2)) := mul_le_mul hrq hθ (abs_nonneg _) hqpos.le
          _ = 1 / (q : ℝ) := by field_simp [hqpos.ne']
      have herr : |δb + (r : ℝ) * θ| ≤ 3 / (2 * (q : ℝ)) := by
        calc |δb + (r : ℝ) * θ| ≤ |δb| + |(r : ℝ) * θ| := abs_add_le _ _
          _ ≤ 1 / (2 * (q : ℝ)) + 1 / (q : ℝ) := add_le_add hδb hrθ
          _ = 3 / (2 * (q : ℝ)) := by field_simp [hqpos.ne']; ring
      have hdist_ge : (zmodDist q (φ r) : ℝ) / (2 * (q : ℝ)) ≤
          distInt (((b * q + r : ℕ) : ℝ) * α) := by
        rw [hdist_eq]
        have htri := distInt_tri ((((r : ℤ) * a + kb : ℤ) : ℝ) / (q : ℝ)) (δb + (r : ℝ) * θ)
        have hz := distInt_zmod_eq q ((r : ℤ) * a + kb)
        have hcast_eq : (((r : ℤ) * a + kb : ℤ) : ZMod q) = φ r := by
          dsimp only [φ]; push_cast; rfl
        rw [hcast_eq] at hz
        rw [hz] at htri
        have hsub_ge : (zmodDist q (φ r) : ℝ) / (2 * (q : ℝ)) ≤
            (zmodDist q (φ r) : ℝ) / (q : ℝ) - 3 / (2 * (q : ℝ)) := by
          rw [show (zmodDist q (φ r) : ℝ) / (q : ℝ) - 3 / (2 * (q : ℝ)) =
            (2 * (zmodDist q (φ r) : ℝ) - 3) / (2 * (q : ℝ)) by field_simp [hqpos.ne']]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        linarith
      have hdist_pos : 0 < distInt (((b * q + r : ℕ) : ℝ) * α) :=
        lt_of_lt_of_le (by positivity) hdist_ge
      calc recDist M (((b * q + r : ℕ) : ℝ) * α)
          ≤ 1 / (2 * distInt (((b * q + r : ℕ) : ℝ) * α)) := recDist_le_inv hdist_pos
        _ ≤ 1 / (2 * ((zmodDist q (φ r) : ℝ) / (2 * (q : ℝ)))) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
        _ = (q : ℝ) / (zmodDist q (φ r) : ℝ) := by field_simp [hqpos.ne']
  -- Push sum from Icc 1 q to ZMod q via bijection φ
  have hsum_zmod : ∑ r ∈ Finset.Icc 1 q,
      (if zmodDist q (φ r) ≤ 2 then M else (q : ℝ) / (zmodDist q (φ r) : ℝ)) =
      ∑ u : ZMod q, (if zmodDist q u ≤ 2 then M else (q : ℝ) / (zmodDist q u : ℝ)) := by
    refine Finset.sum_bij (fun r _ => φ r) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro r1 hr1 r2 hr2 heq
      obtain ⟨r', _, huniq⟩ := hφ_bij (φ r1)
      have h1 := huniq r1 ⟨hr1, rfl⟩
      have h2 := huniq r2 ⟨hr2, heq.symm⟩
      rw [h1, h2]
    · intro u _
      obtain ⟨r, ⟨hr, hru⟩, _⟩ := hφ_bij u
      exact ⟨r, hr, hru⟩
  have hsmall_card : (Finset.univ.filter (fun u : ZMod q => zmodDist q u ≤ 2)).card ≤ 5 := by
    have hsub : Finset.univ.filter (fun u : ZMod q => zmodDist q u ≤ 2) ⊆
        (Finset.univ.filter (fun u : ZMod q => zmodDist q u = 0)) ∪
        ((Finset.univ.filter (fun u : ZMod q => zmodDist q u = 1)) ∪
        (Finset.univ.filter (fun u : ZMod q => zmodDist q u = 2))) := by
      intro u hu
      have hle : zmodDist q u ≤ 2 := (Finset.mem_filter.mp hu).2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have h0 : (Finset.univ.filter (fun u : ZMod q => zmodDist q u = 0)).card ≤ 1 := by
      have hsub0 : Finset.univ.filter (fun u : ZMod q => zmodDist q u = 0) ⊆ ({0} : Finset (ZMod q)) := by
        intro u hu
        have h0' : min u.val (q - u.val) = 0 := (Finset.mem_filter.mp hu).2
        have hlt := ZMod.val_lt u
        have huv : u.val = 0 := by omega
        exact Finset.mem_singleton.mpr ((ZMod.val_eq_zero u).mp huv)
      exact (Finset.card_le_card hsub0).trans (by simp)
    have h1 := card_zmodDist_le_two q 1
    have h2 := card_zmodDist_le_two q 2
    calc (Finset.univ.filter (fun u : ZMod q => zmodDist q u ≤ 2)).card
        ≤ ((Finset.univ.filter (fun u : ZMod q => zmodDist q u = 0)) ∪
            ((Finset.univ.filter (fun u : ZMod q => zmodDist q u = 1)) ∪
            (Finset.univ.filter (fun u : ZMod q => zmodDist q u = 2)))).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ.filter (fun u : ZMod q => zmodDist q u = 0)).card +
            ((Finset.univ.filter (fun u : ZMod q => zmodDist q u = 1)).card +
            (Finset.univ.filter (fun u : ZMod q => zmodDist q u = 2)).card) :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
      _ ≤ 5 := by omega
  have hlarge_sum : ∑ u ∈ Finset.univ.filter (fun u : ZMod q => ¬ zmodDist q u ≤ 2),
      (q : ℝ) / (zmodDist q u : ℝ) ≤ 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    have hfib : ∑ u ∈ Finset.univ.filter (fun u : ZMod q => ¬ zmodDist q u ≤ 2),
        (q : ℝ) / (zmodDist q u : ℝ) =
        ∑ k ∈ Finset.Icc 1 q,
          ∑ u ∈ (Finset.univ.filter (fun u : ZMod q => ¬ zmodDist q u ≤ 2)).filter (fun u => zmodDist q u = k),
            (q : ℝ) / (zmodDist q u : ℝ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun u : ZMod q => zmodDist q u)]
      intro u hu
      have hgt : 2 < zmodDist q u := Nat.lt_of_not_ge (Finset.mem_filter.mp hu).2
      have hle : zmodDist q u ≤ q := (Nat.min_le_left _ _).trans (ZMod.val_lt u).le
      exact Finset.mem_Icc.mpr ⟨by omega, hle⟩
    rw [hfib]
    calc ∑ k ∈ Finset.Icc 1 q,
          ∑ u ∈ (Finset.univ.filter (fun u : ZMod q => ¬ zmodDist q u ≤ 2)).filter (fun u => zmodDist q u = k),
            (q : ℝ) / (zmodDist q u : ℝ)
        ≤ ∑ k ∈ Finset.Icc 1 q, 2 * ((q : ℝ) / (k : ℝ)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hcongr : ∑ u ∈ (Finset.univ.filter (fun u : ZMod q => ¬ zmodDist q u ≤ 2)).filter (fun u => zmodDist q u = k),
              (q : ℝ) / (zmodDist q u : ℝ) =
              (((Finset.univ.filter (fun u : ZMod q => ¬ zmodDist q u ≤ 2)).filter (fun u => zmodDist q u = k)).card : ℝ) *
                ((q : ℝ) / (k : ℝ)) := by
            rw [Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2],
              Finset.sum_const, nsmul_eq_mul]
          rw [hcongr]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hsub : (Finset.univ.filter (fun u : ZMod q => ¬ zmodDist q u ≤ 2)).filter (fun u => zmodDist q u = k) ⊆
              Finset.univ.filter (fun u : ZMod q => zmodDist q u = k) := fun u hu =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
          exact_mod_cast (Finset.card_le_card hsub).trans (card_zmodDist_le_two q k)
      _ = 2 * (q : ℝ) * ∑ k ∈ Finset.Icc 1 q, (1 : ℝ) / (k : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 2 * (q : ℝ) * (Real.log (q : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (harmonic_sum_le_log_add_one q hq) (by positivity)
      _ = 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by ring
  calc ∑ r ∈ Finset.Icc 1 q, recDist M (((b * q + r : ℕ) : ℝ) * α)
      ≤ ∑ r ∈ Finset.Icc 1 q,
          (if zmodDist q (φ r) ≤ 2 then M else (q : ℝ) / (zmodDist q (φ r) : ℝ)) :=
        Finset.sum_le_sum hpt
    _ = ∑ u : ZMod q, (if zmodDist q u ≤ 2 then M else (q : ℝ) / (zmodDist q u : ℝ)) := hsum_zmod
    _ = (∑ u ∈ Finset.univ.filter (fun u : ZMod q => zmodDist q u ≤ 2), M) +
        (∑ u ∈ Finset.univ.filter (fun u : ZMod q => ¬ zmodDist q u ≤ 2),
          (q : ℝ) / (zmodDist q u : ℝ)) := by
        rw [Finset.sum_ite]
    _ ≤ 5 * M + 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
        refine add_le_add ?_ hlarge_sum
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsmall_card) hM

lemma sum_recDist_le {H q : ℕ} (hq : 1 ≤ q) {a : ℤ} (hcop : Int.gcd a q = 1)
    {α M : ℝ} (hM : 0 ≤ M) (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2)) :
    ∑ h ∈ Finset.Icc 1 H, recDist M ((h : ℝ) * α) ≤
      ((H : ℝ) / (q : ℝ) + 1) * (5 * M + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))) := by
  have hsub : Finset.Icc 1 H ⊆ Finset.Icc 1 ((H / q + 1) * q) := by
    intro h hh
    obtain ⟨h1, hH⟩ := Finset.mem_Icc.mp hh
    have hlt : H < (H / q + 1) * q := by
      have := Nat.lt_div_mul_add (a := H) (b := q) (by omega)
      nlinarith
    exact Finset.mem_Icc.mpr ⟨h1, hH.trans hlt.le⟩
  have hpart : ∑ h ∈ Finset.Icc 1 ((H / q + 1) * q), recDist M ((h : ℝ) * α) =
      ∑ b ∈ Finset.range (H / q + 1), ∑ r ∈ Finset.Icc 1 q, recDist M (((b * q + r : ℕ) : ℝ) * α) := by
    rw [← Finset.sum_product']
    refine (Finset.sum_bij (fun p _ => p.1 * q + p.2) ?_ ?_ ?_ (fun _ _ => rfl)).symm
    · intro p hp
      obtain ⟨hb, hr⟩ := Finset.mem_product.mp hp
      have hb_lt := Finset.mem_range.mp hb
      obtain ⟨hr1, hrq⟩ := Finset.mem_Icc.mp hr
      refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
      have h1 : p.1 * q + p.2 ≤ p.1 * q + q := Nat.add_le_add_left hrq _
      have h2 : (p.1 + 1) * q ≤ (H / q + 1) * q := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hb_lt)
      linarith
    · intro p1 hp1 p2 hp2 heq
      obtain ⟨_, hr1⟩ := Finset.mem_product.mp hp1
      obtain ⟨_, hr2⟩ := Finset.mem_product.mp hp2
      obtain ⟨hr1a, hr1b⟩ := Finset.mem_Icc.mp hr1
      obtain ⟨hr2a, hr2b⟩ := Finset.mem_Icc.mp hr2
      have heq' : p1.1 * q + (p1.2 - 1) = p2.1 * q + (p2.2 - 1) := by omega
      have hmod := congrArg (· % q) heq'
      simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : p1.2 - 1 < q),
        Nat.mod_eq_of_lt (by omega : p2.2 - 1 < q)] at hmod
      have h2eq : p1.2 = p2.2 := by omega
      have h1eq : p1.1 = p2.1 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) (by omega)
      exact Prod.ext h1eq h2eq
    · intro h hh
      obtain ⟨h1, hhi⟩ := Finset.mem_Icc.mp hh
      refine ⟨((h - 1) / q, (h - 1) % q + 1), ?_, ?_⟩
      · rw [Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
        refine ⟨?_, by omega, Nat.succ_le_of_lt (Nat.mod_lt _ (by omega))⟩
        exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      · have hdm : (h - 1) / q * q + (h - 1) % q = h - 1 := by
          rw [mul_comm]; exact Nat.div_add_mod (h - 1) q
        dsimp only
        omega
  have hdiv_le : ((H / q + 1 : ℕ) : ℝ) ≤ (H : ℝ) / (q : ℝ) + 1 := by
    push_cast
    have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
    have h1 : ((H / q : ℕ) : ℝ) ≤ (H : ℝ) / (q : ℝ) := by
      rw [le_div_iff₀ hqpos]
      exact_mod_cast Nat.div_mul_le_self H q
    linarith
  have hblk_nn : 0 ≤ 5 * M + 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    have hlog_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
    positivity
  calc ∑ h ∈ Finset.Icc 1 H, recDist M ((h : ℝ) * α)
      ≤ ∑ h ∈ Finset.Icc 1 ((H / q + 1) * q), recDist M ((h : ℝ) * α) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => recDist_nonneg hM _
    _ = ∑ b ∈ Finset.range (H / q + 1), ∑ r ∈ Finset.Icc 1 q, recDist M (((b * q + r : ℕ) : ℝ) * α) :=
        hpart
    _ ≤ ∑ _b ∈ Finset.range (H / q + 1), (5 * M + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))) :=
        Finset.sum_le_sum fun b _ => sum_recDist_block_le hq hcop hM happrox b
    _ = ((H / q + 1 : ℕ) : ℝ) * (5 * M + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ((H : ℝ) / (q : ℝ) + 1) * (5 * M + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))) :=
        mul_le_mul_of_nonneg_right hdiv_le hblk_nn

/-! ## Section 5: Three-step Weyl differencing for `F4` -/

lemma conj_e_aux (t : ℝ) : starRingEnd ℂ (e t) = e (-t) := by
  unfold e
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1; push_cast; ring

lemma weyl_diff_step (L M : ℕ) (hLM : L ≤ M) (g : ℕ → ℝ) :
    ‖∑ m ∈ Finset.Icc 1 L, e (g m)‖ ^ 2 ≤
      (M : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 M, ‖∑ m ∈ Finset.Icc 1 (L - h), e (g (m + h) - g m)‖ := by
  set S : ℂ := ∑ m ∈ Finset.Icc 1 L, e (g m)
  have hsq : ((‖S‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ Finset.Icc 1 L ×ˢ Finset.Icc 1 L, e (g p.1 - g p.2) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    have hconj : starRingEnd ℂ S = ∑ m2 ∈ Finset.Icc 1 L, e (-g m2) := by
      dsimp only [S]
      rw [map_sum]
      exact Finset.sum_congr rfl fun m2 _ => conj_e_aux _
    rw [hconj]
    dsimp only [S]
    rw [Finset.sum_mul, Finset.sum_product]
    refine Finset.sum_congr rfl fun m1 _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m2 _ => (e_sub _ _).symm
  -- Partition L × L into diagonal, m1 > m2, and m1 < m2
  set P := Finset.Icc 1 L ×ˢ Finset.Icc 1 L
  have hsplit : ∑ p ∈ P, e (g p.1 - g p.2) =
      (∑ p ∈ P.filter (fun p => p.1 = p.2), e (g p.1 - g p.2)) +
      (∑ p ∈ P.filter (fun p => p.2 < p.1), e (g p.1 - g p.2)) +
      (∑ p ∈ P.filter (fun p => p.1 < p.2), e (g p.1 - g p.2)) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not P (fun p => p.1 = p.2) (fun p => e (g p.1 - g p.2))).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not (P.filter (fun p => ¬ p.1 = p.2))
      (fun p => p.2 < p.1) (fun p => e (g p.1 - g p.2))).symm
    have hgt : (P.filter (fun p => ¬ p.1 = p.2)).filter (fun p => p.2 < p.1) =
        P.filter (fun p => p.2 < p.1) := by
      ext p; simp only [Finset.mem_filter]; constructor
      · rintro ⟨⟨hp, _⟩, hlt⟩; exact ⟨hp, hlt⟩
      · rintro ⟨hp, hlt⟩; exact ⟨⟨hp, ne_of_gt hlt⟩, hlt⟩
    have hlt : (P.filter (fun p => ¬ p.1 = p.2)).filter (fun p => ¬ p.2 < p.1) =
        P.filter (fun p => p.1 < p.2) := by
      ext p; simp only [Finset.mem_filter]; constructor
      · rintro ⟨⟨hp, hne⟩, hnot⟩; exact ⟨hp, lt_of_le_of_ne (Nat.le_of_not_lt hnot) hne⟩
      · rintro ⟨hp, hlt⟩; exact ⟨⟨hp, ne_of_lt hlt⟩, Nat.not_lt.mpr hlt.le⟩
    rw [h1, h2, hgt, hlt, add_assoc]
  have hdiag : ∑ p ∈ P.filter (fun p => p.1 = p.2), e (g p.1 - g p.2) = (L : ℂ) := by
    have hcongr : ∑ p ∈ P.filter (fun p => p.1 = p.2), e (g p.1 - g p.2) =
        ∑ _p ∈ P.filter (fun p => p.1 = p.2), (1 : ℂ) :=
      Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2, sub_self, e_zero]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (P.filter (fun p => p.1 = p.2)).card = L := by
      have hbij : (P.filter (fun p => p.1 = p.2)).card = (Finset.Icc 1 L).card := by
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        · intro p1 hp1 p2 hp2 heq
          have h1 := (Finset.mem_filter.mp hp1).2
          have h2 := (Finset.mem_filter.mp hp2).2
          exact Prod.ext heq (by omega)
        · intro m hm
          exact ⟨(m, m), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm, hm⟩, rfl⟩, rfl⟩
      rw [hbij, Nat.card_Icc, Nat.add_sub_cancel]
    rw [hcard]
  have hupper : ∑ p ∈ P.filter (fun p => p.2 < p.1), e (g p.1 - g p.2) =
      ∑ h ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Icc 1 (L - h), e (g (m + h) - g m) := by
    rw [← Finset.sum_sigma (Finset.Icc 1 M) (fun h => Finset.Icc 1 (L - h)) (fun x => e (g (x.2 + x.1) - g x.2))]
    refine Finset.sum_bij (fun p _ => ⟨p.1 - p.2, p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hP, hlt⟩ := Finset.mem_filter.mp hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hP
      obtain ⟨h1a, h1b⟩ := Finset.mem_Icc.mp h1
      obtain ⟨h2a, h2b⟩ := Finset.mem_Icc.mp h2
      rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc]
      dsimp only
      exact ⟨⟨by omega, by omega⟩, ⟨h2a, by omega⟩⟩
    · intro p1 hp1 p2 hp2 heq
      have hlt1 := (Finset.mem_filter.mp hp1).2
      have hlt2 := (Finset.mem_filter.mp hp2).2
      have hfst : p1.1 - p1.2 = p2.1 - p2.2 := congrArg Sigma.fst heq
      have hsnd : p1.2 = p2.2 := by simpa using congrArg Sigma.snd heq
      exact Prod.ext (by omega) hsnd
    · intro x hx
      obtain ⟨hh, hm⟩ := Finset.mem_sigma.mp hx
      obtain ⟨hh1, _⟩ := Finset.mem_Icc.mp hh
      obtain ⟨hm1, hmhi⟩ := Finset.mem_Icc.mp hm
      refine ⟨(x.2 + x.1, x.2), ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        exact ⟨⟨⟨by omega, by omega⟩, ⟨hm1, by omega⟩⟩, by omega⟩
      · ext
        · dsimp only; omega
        · rfl
    · intro p hp
      have hlt := (Finset.mem_filter.mp hp).2
      dsimp only
      rw [Nat.add_sub_of_le hlt.le]
  have hlower : ∑ p ∈ P.filter (fun p => p.1 < p.2), e (g p.1 - g p.2) =
      starRingEnd ℂ (∑ p ∈ P.filter (fun p => p.2 < p.1), e (g p.1 - g p.2)) := by
    rw [map_sum]
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hP, hlt⟩ := Finset.mem_filter.mp hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hP
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩
    · intro p1 _ p2 _ heq
      exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    · intro q hq
      obtain ⟨hQ, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hQ
      exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩, rfl⟩
    · intro p _
      dsimp only
      rw [conj_e_aux, neg_sub]
  have hnorm_eq : ‖S‖ ^ 2 = ‖((‖S‖ ^ 2 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  rw [hnorm_eq, hsq, hsplit, hdiag, hlower, hupper]
  set T : ℂ := ∑ h ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Icc 1 (L - h), e (g (m + h) - g m)
  calc ‖(L : ℂ) + T + starRingEnd ℂ T‖
      ≤ ‖(L : ℂ) + T‖ + ‖starRingEnd ℂ T‖ := norm_add_le _ _
    _ ≤ (‖(L : ℂ)‖ + ‖T‖) + ‖T‖ := by
        rw [RCLike.norm_conj]
        exact add_le_add (norm_add_le _ _) le_rfl
    _ = (L : ℝ) + 2 * ‖T‖ := by rw [Complex.norm_natCast]; ring
    _ ≤ (M : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 M, ‖∑ m ∈ Finset.Icc 1 (L - h), e (g (m + h) - g m)‖ := by
        have hLM_R : (L : ℝ) ≤ (M : ℝ) := by exact_mod_cast hLM
        have hT : ‖T‖ ≤ ∑ h ∈ Finset.Icc 1 M, ‖∑ m ∈ Finset.Icc 1 (L - h), e (g (m + h) - g m)‖ :=
          norm_sum_le _ _
        linarith

lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  simpa using h

lemma third_diff_fourth_power (m h1 h2 h3 : ℕ) (α : ℝ) :
    (2 * (((m + h1 + h2 + h3 : ℕ) : ℝ) ^ 4) * α - 2 * (((m + h1 + h2 : ℕ) : ℝ) ^ 4) * α) -
    (2 * (((m + h1 + h3 : ℕ) : ℝ) ^ 4) * α - 2 * (((m + h1 : ℕ) : ℝ) ^ 4) * α) -
    ((2 * (((m + h2 + h3 : ℕ) : ℝ) ^ 4) * α - 2 * (((m + h2 : ℕ) : ℝ) ^ 4) * α) -
     (2 * (((m + h3 : ℕ) : ℝ) ^ 4) * α - 2 * (((m : ℕ) : ℝ) ^ 4) * α)) =
    (m : ℝ) * (((48 * h1 * h2 * h3 : ℕ) : ℝ) * α) +
      24 * (h1 : ℝ) * (h2 : ℝ) * (h3 : ℝ) * ((h1 : ℝ) + (h2 : ℝ) + (h3 : ℝ)) * α := by
  push_cast
  ring

lemma norm_F4_pow8_le (M : ℕ) (hM : 1 ≤ M) (α : ℝ) :
    ‖F4 M α‖ ^ 8 ≤
      712 * (M : ℝ) ^ 7 +
        1024 * (M : ℝ) ^ 4 *
          ∑ h1 ∈ Finset.Icc 1 M, ∑ h2 ∈ Finset.Icc 1 M, ∑ h3 ∈ Finset.Icc 1 M,
            recDist (M : ℝ) (((48 * h1 * h2 * h3 : ℕ) : ℝ) * α) := by
  have hMpos : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  let g0 : ℕ → ℝ := fun m => 2 * ((m : ℝ) ^ 4) * α
  let g1 : ℕ → ℕ → ℝ := fun h1 m => g0 (m + h1) - g0 m
  let g2 : ℕ → ℕ → ℕ → ℝ := fun h1 h2 m => g1 h1 (m + h2) - g1 h1 m
  let g3 : ℕ → ℕ → ℕ → ℕ → ℝ := fun h1 h2 h3 m => g2 h1 h2 (m + h3) - g2 h1 h2 m
  let S1 : ℕ → ℂ := fun h1 => ∑ m ∈ Finset.Icc 1 (M - h1), e (g1 h1 m)
  let S2 : ℕ → ℕ → ℂ := fun h1 h2 => ∑ m ∈ Finset.Icc 1 (M - h1 - h2), e (g2 h1 h2 m)
  let S3 : ℕ → ℕ → ℕ → ℂ := fun h1 h2 h3 =>
    ∑ m ∈ Finset.Icc 1 (M - h1 - h2 - h3), e (g3 h1 h2 h3 m)
  -- Step 1
  have hstep1 : ‖F4 M α‖ ^ 2 ≤ (M : ℝ) + 2 * ∑ h1 ∈ Finset.Icc 1 M, ‖S1 h1‖ :=
    weyl_diff_step M M le_rfl g0
  have hpow4_1 : ‖F4 M α‖ ^ 4 ≤ 2 * (M : ℝ) ^ 2 + 8 * (M : ℝ) * ∑ h1 ∈ Finset.Icc 1 M, ‖S1 h1‖ ^ 2 := by
    have hsq1 := pow_le_pow_left₀ (sq_nonneg _) hstep1 2
    have hcs1 : (∑ h1 ∈ Finset.Icc 1 M, ‖S1 h1‖) ^ 2 ≤
        (M : ℝ) * ∑ h1 ∈ Finset.Icc 1 M, ‖S1 h1‖ ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (Finset.Icc 1 M) (fun h1 => ‖S1 h1‖)
    have h2ab : ((M : ℝ) + 2 * ∑ h1 ∈ Finset.Icc 1 M, ‖S1 h1‖) ^ 2 ≤
        2 * (M : ℝ) ^ 2 + 8 * (∑ h1 ∈ Finset.Icc 1 M, ‖S1 h1‖) ^ 2 := by
      nlinarith [sq_nonneg ((M : ℝ) - 2 * ∑ h1 ∈ Finset.Icc 1 M, ‖S1 h1‖)]
    have h4eq : (‖F4 M α‖ ^ 2) ^ 2 = ‖F4 M α‖ ^ 4 := by ring
    rw [h4eq] at hsq1
    nlinarith
  -- Step 2
  have hstep2 : ∀ h1 ∈ Finset.Icc 1 M,
      ‖S1 h1‖ ^ 2 ≤ (M : ℝ) + 2 * ∑ h2 ∈ Finset.Icc 1 M, ‖S2 h1 h2‖ := fun h1 _ =>
    weyl_diff_step (M - h1) M (Nat.sub_le M h1) (g1 h1)
  have hpow4_2 : ‖F4 M α‖ ^ 4 ≤
      10 * (M : ℝ) ^ 3 + 16 * (M : ℝ) * ∑ h1 ∈ Finset.Icc 1 M, ∑ h2 ∈ Finset.Icc 1 M, ‖S2 h1 h2‖ := by
    have hsum1 : ∑ h1 ∈ Finset.Icc 1 M, ‖S1 h1‖ ^ 2 ≤
        (M : ℝ) ^ 2 + 2 * ∑ h1 ∈ Finset.Icc 1 M, ∑ h2 ∈ Finset.Icc 1 M, ‖S2 h1 h2‖ := by
      calc ∑ h1 ∈ Finset.Icc 1 M, ‖S1 h1‖ ^ 2
          ≤ ∑ h1 ∈ Finset.Icc 1 M, ((M : ℝ) + 2 * ∑ h2 ∈ Finset.Icc 1 M, ‖S2 h1 h2‖) :=
            Finset.sum_le_sum hstep2
        _ = (M : ℝ) ^ 2 + 2 * ∑ h1 ∈ Finset.Icc 1 M, ∑ h2 ∈ Finset.Icc 1 M, ‖S2 h1 h2‖ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
              nsmul_eq_mul, ← Finset.mul_sum]; ring
    have hM2_le_M3 : (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 3 := by nlinarith
    nlinarith
  -- Square Step 2
  have hpow8_1 : ‖F4 M α‖ ^ 8 ≤
      200 * (M : ℝ) ^ 6 +
        512 * (M : ℝ) ^ 4 * ∑ h1 ∈ Finset.Icc 1 M, ∑ h2 ∈ Finset.Icc 1 M, ‖S2 h1 h2‖ ^ 2 := by
    have hsq2 := pow_le_pow_left₀ (by positivity) hpow4_2 2
    have h8eq : (‖F4 M α‖ ^ 4) ^ 2 = ‖F4 M α‖ ^ 8 := by ring
    rw [h8eq] at hsq2
    set D : ℝ := ∑ h1 ∈ Finset.Icc 1 M, ∑ h2 ∈ Finset.Icc 1 M, ‖S2 h1 h2‖
    have hcs2 : D ^ 2 ≤ (M : ℝ) ^ 2 * ∑ h1 ∈ Finset.Icc 1 M, ∑ h2 ∈ Finset.Icc 1 M, ‖S2 h1 h2‖ ^ 2 := by
      have hprod : D = ∑ p ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M, ‖S2 p.1 p.2‖ :=
        (Finset.sum_product (Finset.Icc 1 M) (Finset.Icc 1 M) (fun p => ‖S2 p.1 p.2‖)).symm
      have hprod2 : ∑ h1 ∈ Finset.Icc 1 M, ∑ h2 ∈ Finset.Icc 1 M, ‖S2 h1 h2‖ ^ 2 =
          ∑ p ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M, ‖S2 p.1 p.2‖ ^ 2 :=
        (Finset.sum_product (Finset.Icc 1 M) (Finset.Icc 1 M) (fun p => ‖S2 p.1 p.2‖ ^ 2)).symm
      rw [hprod, hprod2]
      have h := sq_sum_le_card_mul_sum_sq (Finset.Icc 1 M ×ˢ Finset.Icc 1 M) (fun p => ‖S2 p.1 p.2‖)
      simpa [sq] using h
    have h2ab : (10 * (M : ℝ) ^ 3 + 16 * (M : ℝ) * D) ^ 2 ≤
        200 * (M : ℝ) ^ 6 + 512 * (M : ℝ) ^ 2 * D ^ 2 := by
      nlinarith [sq_nonneg (10 * (M : ℝ) ^ 3 - 16 * (M : ℝ) * D)]
    nlinarith [sq_nonneg (M : ℝ)]
  -- Step 3
  have hstep3 : ∀ h1 ∈ Finset.Icc 1 M, ∀ h2 ∈ Finset.Icc 1 M,
      ‖S2 h1 h2‖ ^ 2 ≤ (M : ℝ) + 2 * ∑ h3 ∈ Finset.Icc 1 M, ‖S3 h1 h2 h3‖ := fun h1 _ h2 _ =>
    weyl_diff_step (M - h1 - h2) M ((Nat.sub_le _ _).trans (Nat.sub_le _ _)) (g2 h1 h2)
  have hS3_le : ∀ h1 h2 h3 : ℕ,
      ‖S3 h1 h2 h3‖ ≤ recDist (M : ℝ) (((48 * h1 * h2 * h3 : ℕ) : ℝ) * α) := by
    intro h1 h2 h3
    set c : ℝ := 24 * (h1 : ℝ) * (h2 : ℝ) * (h3 : ℝ) * ((h1 : ℝ) + (h2 : ℝ) + (h3 : ℝ)) * α
    have hfactor : S3 h1 h2 h3 = e c *
        ∑ m ∈ Finset.Icc 1 (M - h1 - h2 - h3), e ((m : ℝ) * (((48 * h1 * h2 * h3 : ℕ) : ℝ) * α)) := by
      dsimp only [S3]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← e_add, add_comm c]
      congr 1
      dsimp only [g3, g2, g1, g0, c]
      have hre := third_diff_fourth_power m h1 h2 h3 α
      have ha1 : m + h3 + h2 + h1 = m + h1 + h2 + h3 := by omega
      have ha2 : m + h3 + h1 = m + h1 + h3 := by omega
      have ha3 : m + h2 + h1 = m + h1 + h2 := by omega
      have ha4 : m + h3 + h2 = m + h2 + h3 := by omega
      rw [ha1, ha2, ha3, ha4]
      linarith
    rw [hfactor, norm_mul, norm_e, one_mul]
    have hle : ((M - h1 - h2 - h3 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : M - h1 - h2 - h3 ≤ M)
    exact norm_sum_e_Icc_le (M - h1 - h2 - h3) (M : ℝ) hle (((48 * h1 * h2 * h3 : ℕ) : ℝ) * α)
  have hsum2 : ∑ h1 ∈ Finset.Icc 1 M, ∑ h2 ∈ Finset.Icc 1 M, ‖S2 h1 h2‖ ^ 2 ≤
      (M : ℝ) ^ 3 +
        2 * ∑ h1 ∈ Finset.Icc 1 M, ∑ h2 ∈ Finset.Icc 1 M, ∑ h3 ∈ Finset.Icc 1 M,
          recDist (M : ℝ) (((48 * h1 * h2 * h3 : ℕ) : ℝ) * α) := by
    calc ∑ h1 ∈ Finset.Icc 1 M, ∑ h2 ∈ Finset.Icc 1 M, ‖S2 h1 h2‖ ^ 2
        ≤ ∑ h1 ∈ Finset.Icc 1 M, ∑ h2 ∈ Finset.Icc 1 M,
            ((M : ℝ) + 2 * ∑ h3 ∈ Finset.Icc 1 M, ‖S3 h1 h2 h3‖) :=
          Finset.sum_le_sum fun h1 hh1 => Finset.sum_le_sum fun h2 hh2 => hstep3 h1 hh1 h2 hh2
      _ ≤ ∑ h1 ∈ Finset.Icc 1 M, ∑ h2 ∈ Finset.Icc 1 M,
            ((M : ℝ) + 2 * ∑ h3 ∈ Finset.Icc 1 M,
              recDist (M : ℝ) (((48 * h1 * h2 * h3 : ℕ) : ℝ) * α)) :=
          Finset.sum_le_sum fun h1 _ => Finset.sum_le_sum fun h2 _ =>
            (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h3 _ => hS3_le h1 h2 h3) (by norm_num)))
      _ = (M : ℝ) ^ 3 +
            2 * ∑ h1 ∈ Finset.Icc 1 M, ∑ h2 ∈ Finset.Icc 1 M, ∑ h3 ∈ Finset.Icc 1 M,
              recDist (M : ℝ) (((48 * h1 * h2 * h3 : ℕ) : ℝ) * α) := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
            nsmul_eq_mul, ← Finset.mul_sum]
          ring
  have hM6_le_M7 : (M : ℝ) ^ 6 ≤ (M : ℝ) ^ 7 := by
    have h6nn : (0 : ℝ) ≤ (M : ℝ) ^ 6 := by positivity
    nlinarith
  nlinarith [show (0 : ℝ) ≤ (M : ℝ) ^ 4 by positivity]

/-! ## Section 6: Minor-arc sup bound for `F4` -/

lemma triple_prod_fiber_card_le (M h : ℕ) (hh : 1 ≤ h) :
    (((Finset.Icc 1 M ×ˢ Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter
      (fun t => 48 * t.1 * t.2.1 * t.2.2 = h)).card : ℝ) ≤
      (h.divisors.card : ℝ) ^ 2 := by
  have hcard : ((Finset.Icc 1 M ×ˢ Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter
      (fun t => 48 * t.1 * t.2.1 * t.2.2 = h)).card ≤
      (h.divisors ×ˢ h.divisors).card := by
    refine Finset.card_le_card_of_injOn (fun t => (t.1, t.2.1)) ?_ ?_
    · intro t ht
      have heq : 48 * t.1 * t.2.1 * t.2.2 = h := (Finset.mem_filter.mp ht).2
      rw [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors]
      refine ⟨⟨⟨48 * t.2.1 * t.2.2, by linarith⟩, by omega⟩,
        ⟨⟨48 * t.1 * t.2.2, by linarith⟩, by omega⟩⟩
    · intro t1 ht1 t2 ht2 hpair
      obtain ⟨hM1, heq1⟩ := Finset.mem_filter.mp ht1
      obtain ⟨hM2, heq2⟩ := Finset.mem_filter.mp ht2
      dsimp only at hpair
      have h1eq : t1.1 = t2.1 := (Prod.mk.inj hpair).1
      have h2eq : t1.2.1 = t2.2.1 := (Prod.mk.inj hpair).2
      have ht1_pos : 0 < 48 * t1.1 * t1.2.1 := by
        have ha := (Finset.mem_Icc.mp (Finset.mem_product.mp hM1).1).1
        have hb := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp hM1).2).1).1
        positivity
      have h3eq : t1.2.2 = t2.2.2 := by
        have hmul : (48 * t1.1 * t1.2.1) * t1.2.2 = (48 * t1.1 * t1.2.1) * t2.2.2 := by
          rw [h1eq, h2eq] at heq1 ⊢; linarith
        exact Nat.eq_of_mul_eq_mul_left ht1_pos hmul
      exact Prod.ext h1eq (Prod.ext h2eq h3eq)
  rw [Finset.card_product] at hcard
  have hcast : (((Finset.Icc 1 M ×ˢ Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter
      (fun t => 48 * t.1 * t.2.1 * t.2.2 = h)).card : ℝ) ≤ ((h.divisors.card * h.divisors.card : ℕ) : ℝ) := by
    exact_mod_cast hcard
  simpa [sq] using hcast

lemma weyl_minor_arc_pow8_bound {δ C_div : ℝ} (hδ : 0 < δ) (hCdiv : 0 < C_div)
    (hdiv : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_div * (n : ℝ) ^ δ)
    {M R₀ Q q : ℕ} {a : ℤ} {α : ℝ}
    (hR₀ : 1 ≤ R₀) (hRM : R₀ ≤ M) (hq_lo : R₀ < q) (hq_hi : q ≤ Q)
    (hQM : (Q : ℝ) ≤ (M : ℝ) ^ 4 / (R₀ : ℝ))
    (hcop : Int.gcd a q = 1) (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2)) :
    ‖F4 M α‖ ^ 8 ≤
      (712 + 720000 * C_div ^ 2 * (48 : ℝ) ^ (2 * δ)) *
        ((M : ℝ) ^ (8 + 6 * δ) * (1 + Real.log (M : ℝ)) / (R₀ : ℝ)) := by
  have hM1 : 1 ≤ M := hR₀.trans hRM
  have hMpos : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hRpos : (1 : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hR₀
  have hRM_R : (R₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hRM
  have hqpos : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hqR : (R₀ : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_lo.le
  have hqM4 : (q : ℝ) ≤ (M : ℝ) ^ 4 / (R₀ : ℝ) := (by exact_mod_cast hq_hi : (q : ℝ) ≤ (Q : ℝ)).trans hQM
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg hMpos
  -- Group triple sum by h = 48 * h1 * h2 * h3 ∈ Icc 1 (48 * M^3)
  set H : ℕ := 48 * M ^ 3
  have htriple : ∑ h1 ∈ Finset.Icc 1 M, ∑ h2 ∈ Finset.Icc 1 M, ∑ h3 ∈ Finset.Icc 1 M,
      recDist (M : ℝ) (((48 * h1 * h2 * h3 : ℕ) : ℝ) * α) ≤
      (C_div ^ 2 * (48 : ℝ) ^ (2 * δ) * (M : ℝ) ^ (6 * δ)) *
        ∑ h ∈ Finset.Icc 1 H, recDist (M : ℝ) ((h : ℝ) * α) := by
    have hprod : ∑ h1 ∈ Finset.Icc 1 M, ∑ h2 ∈ Finset.Icc 1 M, ∑ h3 ∈ Finset.Icc 1 M,
        recDist (M : ℝ) (((48 * h1 * h2 * h3 : ℕ) : ℝ) * α) =
        ∑ t ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M ×ˢ Finset.Icc 1 M,
          recDist (M : ℝ) (((48 * t.1 * t.2.1 * t.2.2 : ℕ) : ℝ) * α) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun h1 _ => ?_
      rw [Finset.sum_product]
    rw [hprod]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.Icc 1 M ×ˢ Finset.Icc 1 M ×ˢ Finset.Icc 1 M)
      (t := Finset.Icc 1 H) (g := fun t => 48 * t.1 * t.2.1 * t.2.2)]
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun h hh => ?_
      obtain ⟨hh1, hhH⟩ := Finset.mem_Icc.mp hh
      rw [Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2],
        Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (recDist_nonneg (by positivity) _)
      have hfib := triple_prod_fiber_card_le M h hh1
      have hd := hdiv h hh1
      have hdsq : (h.divisors.card : ℝ) ^ 2 ≤ C_div ^ 2 * ((h : ℝ) ^ δ) ^ 2 := by
        have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hd 2
        rwa [mul_pow] at h1
      have hpow_le : ((h : ℝ) ^ δ) ^ 2 ≤ (48 : ℝ) ^ (2 * δ) * (M : ℝ) ^ (6 * δ) := by
        rw [← Real.rpow_natCast ((h : ℝ) ^ δ) 2, ← Real.rpow_mul (Nat.cast_nonneg h)]
        have hhR : (h : ℝ) ≤ (48 : ℝ) * (M : ℝ) ^ 3 := by
          have : (h : ℝ) ≤ (H : ℝ) := by exact_mod_cast hhH
          simpa [H] using this
        calc (h : ℝ) ^ (δ * (2 : ℕ))
            ≤ ((48 : ℝ) * (M : ℝ) ^ 3) ^ (2 * δ) := by
              rw [show δ * ((2 : ℕ) : ℝ) = 2 * δ by push_cast; ring]
              exact Real.rpow_le_rpow (Nat.cast_nonneg h) hhR (by positivity)
          _ = (48 : ℝ) ^ (2 * δ) * ((M : ℝ) ^ 3) ^ (2 * δ) :=
              Real.mul_rpow (by norm_num) (by positivity)
          _ = (48 : ℝ) ^ (2 * δ) * (M : ℝ) ^ (6 * δ) := by
              congr 1
              rw [← Real.rpow_natCast (M : ℝ) 3, ← Real.rpow_mul (by positivity)]
              congr 1; push_cast; ring
      exact hfib.trans (hdsq.trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hpow_le (sq_nonneg C_div)))
    · intro t ht
      obtain ⟨h1, h23⟩ := Finset.mem_product.mp ht
      obtain ⟨h2, h3⟩ := Finset.mem_product.mp h23
      obtain ⟨h1a, h1b⟩ := Finset.mem_Icc.mp h1
      obtain ⟨h2a, h2b⟩ := Finset.mem_Icc.mp h2
      obtain ⟨h3a, h3b⟩ := Finset.mem_Icc.mp h3
      refine Finset.mem_Icc.mpr ⟨Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega)) (by omega), ?_⟩
      dsimp only [H]
      have hprod_le : t.1 * t.2.1 * t.2.2 ≤ M * M * M :=
        Nat.mul_le_mul (Nat.mul_le_mul h1b h2b) h3b
      have hm3 : M * M * M = M ^ 3 := by ring
      nlinarith
  -- Apply sum_recDist_le and expand the product cleanly
  have hrec := sum_recDist_le (H := H) (by omega : 1 ≤ q) hcop (M := (M : ℝ)) (by positivity) happrox
  have hlogq : Real.log (q : ℝ) ≤ 4 * Real.log (M : ℝ) := by
    have hqleM4 : (q : ℝ) ≤ (M : ℝ) ^ 4 :=
      hqM4.trans (div_le_self (by positivity) hRpos)
    calc Real.log (q : ℝ) ≤ Real.log ((M : ℝ) ^ 4) := Real.log_le_log (by positivity) hqleM4
      _ = 4 * Real.log (M : ℝ) := by rw [Real.log_pow]; push_cast; ring
  have hsum_rec_bound : ∑ h ∈ Finset.Icc 1 H, recDist (M : ℝ) ((h : ℝ) * α) ≤
      700 * (1 + Real.log (M : ℝ)) * ((M : ℝ) ^ 4 / (R₀ : ℝ)) := by
    have hHR : (H : ℝ) = 48 * (M : ℝ) ^ 3 := by dsimp only [H]; push_cast; ring
    have hexpand : ((H : ℝ) / (q : ℝ) + 1) * (5 * (M : ℝ) + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))) =
        240 * (M : ℝ) ^ 4 / (q : ℝ) + 96 * (M : ℝ) ^ 3 * (1 + Real.log (q : ℝ)) +
        5 * (M : ℝ) + 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
      rw [hHR]; field_simp [show (q : ℝ) ≠ 0 by positivity]; ring
    have ht1 : 240 * (M : ℝ) ^ 4 / (q : ℝ) ≤ 240 * ((M : ℝ) ^ 4 / (R₀ : ℝ)) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hqR) (by norm_num)
    have hM3_le : (M : ℝ) ^ 3 ≤ (M : ℝ) ^ 4 / (R₀ : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (M : ℝ)) 3]
    have hM1_le : (M : ℝ) ≤ (M : ℝ) ^ 4 / (R₀ : ℝ) := by
      have : (M : ℝ) ≤ (M : ℝ) ^ 3 := by nlinarith [sq_nonneg (M : ℝ)]
      exact this.trans hM3_le
    have h1log : 1 + Real.log (q : ℝ) ≤ 4 * (1 + Real.log (M : ℝ)) := by linarith
    have ht2 : 96 * (M : ℝ) ^ 3 * (1 + Real.log (q : ℝ)) ≤
        384 * (1 + Real.log (M : ℝ)) * ((M : ℝ) ^ 4 / (R₀ : ℝ)) := by
      have h1 : (M : ℝ) ^ 3 * (1 + Real.log (q : ℝ)) ≤
          ((M : ℝ) ^ 4 / (R₀ : ℝ)) * (4 * (1 + Real.log (M : ℝ))) :=
        mul_le_mul hM3_le h1log (by linarith [Real.log_nonneg hqpos]) (by positivity)
      linarith
    have ht3 : 5 * (M : ℝ) ≤ 5 * (1 + Real.log (M : ℝ)) * ((M : ℝ) ^ 4 / (R₀ : ℝ)) := by
      have : (M : ℝ) ≤ (1 + Real.log (M : ℝ)) * ((M : ℝ) ^ 4 / (R₀ : ℝ)) :=
        hM1_le.trans (le_mul_of_one_le_left (by positivity) (by linarith))
      linarith
    have ht4 : 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) ≤
        8 * (1 + Real.log (M : ℝ)) * ((M : ℝ) ^ 4 / (R₀ : ℝ)) := by
      have h1 : (q : ℝ) * (1 + Real.log (q : ℝ)) ≤
          ((M : ℝ) ^ 4 / (R₀ : ℝ)) * (4 * (1 + Real.log (M : ℝ))) :=
        mul_le_mul hqM4 h1log (by linarith [Real.log_nonneg hqpos]) (by positivity)
      linarith
    have ht1' : 240 * ((M : ℝ) ^ 4 / (R₀ : ℝ)) ≤
        240 * (1 + Real.log (M : ℝ)) * ((M : ℝ) ^ 4 / (R₀ : ℝ)) := by
      nlinarith [show (0 : ℝ) ≤ (M : ℝ) ^ 4 / (R₀ : ℝ) by positivity]
    calc ∑ h ∈ Finset.Icc 1 H, recDist (M : ℝ) ((h : ℝ) * α)
        ≤ ((H : ℝ) / (q : ℝ) + 1) * (5 * (M : ℝ) + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))) := hrec
      _ = 240 * (M : ℝ) ^ 4 / (q : ℝ) + 96 * (M : ℝ) ^ 3 * (1 + Real.log (q : ℝ)) +
          5 * (M : ℝ) + 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := hexpand
      _ ≤ 700 * (1 + Real.log (M : ℝ)) * ((M : ℝ) ^ 4 / (R₀ : ℝ)) := by
          linarith [show (0 : ℝ) ≤ (1 + Real.log (M : ℝ)) * ((M : ℝ) ^ 4 / (R₀ : ℝ)) by positivity]
  -- Combine with norm_F4_pow8_le
  have hpow8 := norm_F4_pow8_le M hM1 α
  have hM7_le : (M : ℝ) ^ 7 ≤ (M : ℝ) ^ (8 + 6 * δ) * (1 + Real.log (M : ℝ)) / (R₀ : ℝ) := by
    have hM8_ge : (M : ℝ) ^ 8 ≤ (M : ℝ) ^ (8 + 6 * δ) := by
      rw [← Real.rpow_natCast (M : ℝ) 8]
      exact Real.rpow_le_rpow_of_exponent_le hMpos (by push_cast; linarith)
    have hM7_R : (M : ℝ) ^ 7 * (R₀ : ℝ) ≤ (M : ℝ) ^ 8 := by
      have : (M : ℝ) ^ 7 * (R₀ : ℝ) ≤ (M : ℝ) ^ 7 * (M : ℝ) :=
        mul_le_mul_of_nonneg_left hRM_R (by positivity)
      linarith [show (M : ℝ) ^ 7 * (M : ℝ) = (M : ℝ) ^ 8 by ring]
    rw [le_div_iff₀ (by positivity)]
    calc (M : ℝ) ^ 7 * (R₀ : ℝ) ≤ (M : ℝ) ^ 8 := hM7_R
      _ ≤ (M : ℝ) ^ (8 + 6 * δ) := hM8_ge
      _ ≤ (M : ℝ) ^ (8 + 6 * δ) * (1 + Real.log (M : ℝ)) :=
          le_mul_of_one_le_right (by positivity) (by linarith)
  have hM_comb : (M : ℝ) ^ 4 * (M : ℝ) ^ (6 * δ) * (M : ℝ) ^ 4 = (M : ℝ) ^ (8 + 6 * δ) := by
    have h1 : (M : ℝ) ^ 4 * (M : ℝ) ^ 4 = (M : ℝ) ^ (8 : ℝ) := by
      rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    calc (M : ℝ) ^ 4 * (M : ℝ) ^ (6 * δ) * (M : ℝ) ^ 4
        = ((M : ℝ) ^ 4 * (M : ℝ) ^ 4) * (M : ℝ) ^ (6 * δ) := by ring
      _ = (M : ℝ) ^ (8 : ℝ) * (M : ℝ) ^ (6 * δ) := by rw [h1]
      _ = (M : ℝ) ^ (8 + 6 * δ) := (Real.rpow_add (by positivity) 8 (6 * δ)).symm
  have hmain_term : 1024 * (M : ℝ) ^ 4 *
      ∑ h1 ∈ Finset.Icc 1 M, ∑ h2 ∈ Finset.Icc 1 M, ∑ h3 ∈ Finset.Icc 1 M,
        recDist (M : ℝ) (((48 * h1 * h2 * h3 : ℕ) : ℝ) * α) ≤
      720000 * C_div ^ 2 * (48 : ℝ) ^ (2 * δ) *
        ((M : ℝ) ^ (8 + 6 * δ) * (1 + Real.log (M : ℝ)) / (R₀ : ℝ)) := by
    calc _ ≤ 1024 * (M : ℝ) ^ 4 *
            ((C_div ^ 2 * (48 : ℝ) ^ (2 * δ) * (M : ℝ) ^ (6 * δ)) *
              (700 * (1 + Real.log (M : ℝ)) * ((M : ℝ) ^ 4 / (R₀ : ℝ)))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact htriple.trans (mul_le_mul_of_nonneg_left hsum_rec_bound (by positivity))
      _ = (1024 * 700) * C_div ^ 2 * (48 : ℝ) ^ (2 * δ) *
            (((M : ℝ) ^ 4 * (M : ℝ) ^ (6 * δ) * (M : ℝ) ^ 4) * (1 + Real.log (M : ℝ)) / (R₀ : ℝ)) := by
          ring
      _ = 716800 * C_div ^ 2 * (48 : ℝ) ^ (2 * δ) *
            ((M : ℝ) ^ (8 + 6 * δ) * (1 + Real.log (M : ℝ)) / (R₀ : ℝ)) := by
          rw [hM_comb]; ring
      _ ≤ 720000 * C_div ^ 2 * (48 : ℝ) ^ (2 * δ) *
            ((M : ℝ) ^ (8 + 6 * δ) * (1 + Real.log (M : ℝ)) / (R₀ : ℝ)) := by
          gcongr; norm_num
  calc ‖F4 M α‖ ^ 8
      ≤ 712 * (M : ℝ) ^ 7 +
          1024 * (M : ℝ) ^ 4 *
            ∑ h1 ∈ Finset.Icc 1 M, ∑ h2 ∈ Finset.Icc 1 M, ∑ h3 ∈ Finset.Icc 1 M,
              recDist (M : ℝ) (((48 * h1 * h2 * h3 : ℕ) : ℝ) * α) := hpow8
    _ ≤ 712 * ((M : ℝ) ^ (8 + 6 * δ) * (1 + Real.log (M : ℝ)) / (R₀ : ℝ)) +
          720000 * C_div ^ 2 * (48 : ℝ) ^ (2 * δ) *
            ((M : ℝ) ^ (8 + 6 * δ) * (1 + Real.log (M : ℝ)) / (R₀ : ℝ)) :=
        (add_le_add (mul_le_mul_of_nonneg_left hM7_le (by norm_num)) hmain_term)
    _ = (712 + 720000 * C_div ^ 2 * (48 : ℝ) ^ (2 * δ)) *
          ((M : ℝ) ^ (8 + 6 * δ) * (1 + Real.log (M : ℝ)) / (R₀ : ℝ)) := by ring

end

end Conjectures.Goldbach.SingleNFourthPowerShiftEightGrh.WeylFourth
