import Mathlib

/-!
# Elementary Weyl k = 3 minor-arc bound for single-N cubic Goldbach shifts

Self-contained proofs of:
1. Pointwise divisor bound `d(n) <= C * n^eta`.
2. Dirichlet rational approximation theorem.
3. Geometric exponential sum bound and linear sum over `min(M, 1 / (2 * distToInt(n * theta)))`.
4. Two-step Weyl differencing for `F3 M alpha = sum_{m=1}^M e(2 * m^3 * alpha)`.
5. Minor-arc upper bound on `(1/Q, 1 + 1/Q] \ majorSet`.
-/

namespace Conjectures.Goldbach.SingleNCubicShiftFourGrh.WeylMinor

open scoped BigOperators
open Finset Filter

noncomputable section

/-! ## Section 1: Basic exponential character and distance to nearest integer -/

def e (t : ℝ) : ℂ := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

lemma e_zero : e 0 = 1 := by simp [e]

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma e_sub (x y : ℝ) : e (x - y) = e x * e (-y) := by
  rw [sub_eq_add_neg, e_add]

lemma norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)

lemma e_int (k : ℤ) : e (k : ℝ) = 1 := by
  unfold e
  have h : (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma e_add_int (x : ℝ) (k : ℤ) : e (x + (k : ℝ)) = e x := by
  rw [e_add, e_int, mul_one]

lemma conj_e (x : ℝ) : starRingEnd ℂ (e x) = e (-x) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma continuous_e : Continuous e := by
  unfold e
  exact Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)

lemma continuous_sum_complex {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s his ih =>
    have hrew : (fun x => ∑ j ∈ insert i s, f j x) =
        (fun x => f i x + ∑ j ∈ s, f j x) := by
      ext x; exact Finset.sum_insert his
    rw [hrew]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

def S3 (M : ℕ) (θ : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 M, e ((m : ℝ) ^ 3 * θ)

def F3 (M : ℕ) (α : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 M, e (2 * (m : ℝ) ^ 3 * α)

lemma F3_eq_S3 (M : ℕ) (α : ℝ) : F3 M α = S3 M (2 * α) := by
  unfold F3 S3
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  ring

lemma F3_continuous (M : ℕ) : Continuous (F3 M) := by
  unfold F3
  exact continuous_sum_complex _ fun m _ =>
    continuous_e.comp (continuous_const.mul continuous_id)

lemma F3_periodic (M : ℕ) : Function.Periodic (F3 M) 1 := by
  intro α
  unfold F3
  refine Finset.sum_congr rfl fun m _ => ?_
  have harg : 2 * (m : ℝ) ^ 3 * (α + 1) = 2 * (m : ℝ) ^ 3 * α + ((2 * m ^ 3 : ℤ) : ℝ) := by
    push_cast; ring
  rw [harg, e_add_int]

lemma norm_F3_le (M : ℕ) (α : ℝ) : ‖F3 M α‖ ≤ (M : ℝ) := by
  unfold F3
  calc ‖∑ m ∈ Finset.Icc 1 M, e (2 * (m : ℝ) ^ 3 * α)‖
      ≤ ∑ m ∈ Finset.Icc 1 M, ‖e (2 * (m : ℝ) ^ 3 * α)‖ := norm_sum_le _ _
    _ = ∑ _m ∈ Finset.Icc 1 M, (1 : ℝ) := Finset.sum_congr rfl fun _ _ => norm_e _
    _ = (M : ℝ) := by simp

def distToInt (x : ℝ) : ℝ := |x - (round x : ℝ)|

lemma distToInt_nonneg (x : ℝ) : 0 ≤ distToInt x := abs_nonneg _

lemma distToInt_le_half (x : ℝ) : distToInt x ≤ 1 / 2 := abs_sub_round x

lemma distToInt_le_abs_sub (x : ℝ) (k : ℤ) : distToInt x ≤ |x - (k : ℝ)| :=
  round_le x k

lemma distToInt_add_int (x : ℝ) (k : ℤ) : distToInt (x + (k : ℝ)) = distToInt x := by
  apply le_antisymm
  · have h := distToInt_le_abs_sub (x + (k : ℝ)) (round x + k)
    refine h.trans_eq ?_
    unfold distToInt
    push_cast
    ring_nf
  · have h := distToInt_le_abs_sub x (round (x + (k : ℝ)) - k)
    refine h.trans_eq ?_
    unfold distToInt
    push_cast
    ring_nf

lemma distToInt_sub_le (x y : ℝ) : distToInt x - |y| ≤ distToInt (x + y) := by
  have h1 : distToInt x ≤ |x - (round (x + y) : ℝ)| := distToInt_le_abs_sub x (round (x + y))
  have h2 : |x - (round (x + y) : ℝ)| ≤ |x + y - (round (x + y) : ℝ)| + |y| := by
    have heq : x - (round (x + y) : ℝ) = (x + y - (round (x + y) : ℝ)) - y := by ring
    rw [heq]
    exact abs_sub _ _
  unfold distToInt at *
  linarith

def minTerm (M : ℕ) (θ : ℝ) : ℝ :=
  min (M : ℝ) (if distToInt θ = 0 then (M : ℝ) else 1 / (2 * distToInt θ))

lemma minTerm_nonneg (M : ℕ) (θ : ℝ) : 0 ≤ minTerm M θ := by
  unfold minTerm
  apply le_min (Nat.cast_nonneg M)
  split_ifs
  · exact Nat.cast_nonneg M
  · have h := distToInt_nonneg θ
    positivity

lemma minTerm_le_M (M : ℕ) (θ : ℝ) : minTerm M θ ≤ (M : ℝ) :=
  min_le_left _ _

lemma minTerm_le_inv (M : ℕ) (θ : ℝ) (hpos : 0 < distToInt θ) :
    minTerm M θ ≤ 1 / (2 * distToInt θ) := by
  unfold minTerm
  simp [hpos.ne']

/-! ## Section 2: Pointwise divisor bound `d(n) <= C * n^eta` -/

lemma nat_add_one_le_two_pow (a : ℕ) : a + 1 ≤ 2 ^ a := by
  induction a with
  | zero => norm_num
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ]
    omega

lemma div_two_rpow_le (η : ℝ) (hη : 0 < η) (a : ℕ) :
    ((a + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (η * (a : ℝ)) ≤ 1 + 1 / (η * Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (η * (a : ℝ)) := by positivity
  have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ (η * (a : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Real.one_le_exp (by positivity)
  have hexp : η * (a : ℝ) * Real.log 2 + 1 ≤ (2 : ℝ) ^ (η * (a : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h := Real.add_one_le_exp (Real.log 2 * (η * (a : ℝ)))
    linarith
  rw [div_le_iff₀ h2pos]
  have hpos_prod : 0 < η * Real.log 2 := mul_pos hη hlog2
  have ha_le : (a : ℝ) ≤ (2 : ℝ) ^ (η * (a : ℝ)) / (η * Real.log 2) := by
    rw [le_div_iff₀ hpos_prod]
    linarith
  push_cast
  calc (a : ℝ) + 1
      ≤ (2 : ℝ) ^ (η * (a : ℝ)) / (η * Real.log 2) + (2 : ℝ) ^ (η * (a : ℝ)) := by linarith
    _ = (1 + 1 / (η * Real.log 2)) * (2 : ℝ) ^ (η * (a : ℝ)) := by ring

lemma prime_factor_divisor_ratio (η : ℝ) (hη : 0 < η) {p a : ℕ} (hp : p.Prime) :
    ((a + 1 : ℕ) : ℝ) / ((p : ℝ) ^ a) ^ η ≤
      if p ≤ ⌈(2 : ℝ) ^ (1 / η)⌉₊ then 1 + 1 / (η * Real.log 2) else 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hpow_eq : ((p : ℝ) ^ a) ^ η = (p : ℝ) ^ (η * (a : ℝ)) := by
    rw [← Real.rpow_natCast (p : ℝ) a, ← Real.rpow_mul hp_pos.le, mul_comm]
  rw [hpow_eq]
  split_ifs with hsmall
  · have h2le : (2 : ℝ) ^ (η * (a : ℝ)) ≤ (p : ℝ) ^ (η * (a : ℝ)) :=
      Real.rpow_le_rpow (by norm_num) hp_ge2 (by positivity)
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) h2le).trans
      (div_two_rpow_le η hη a)
  · push Not at hsmall
    have h2_le_p : (2 : ℝ) ^ (1 / η) ≤ (p : ℝ) := by
      have h1 : (⌈(2 : ℝ) ^ (1 / η)⌉₊ : ℝ) ≤ (p : ℝ) := by exact_mod_cast hsmall.le
      exact (Nat.le_ceil _).trans h1
    have h2_le_pη : (2 : ℝ) ≤ (p : ℝ) ^ η := by
      have h1 := Real.rpow_le_rpow (by positivity) h2_le_p hη.le
      rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hη.ne',
        Real.rpow_one] at h1
    have hpow2 : (2 : ℝ) ^ a ≤ (p : ℝ) ^ (η * (a : ℝ)) := by
      rw [Real.rpow_mul hp_pos.le, Real.rpow_natCast]
      exact pow_le_pow_left₀ (by norm_num) h2_le_pη a
    have ha2 : ((a + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ a := by
      exact_mod_cast nat_add_one_le_two_pow a
    rw [div_le_one (by positivity)]
    exact ha2.trans hpow2

lemma prod_rpow_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) (y : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ y = ∏ i ∈ s, (f i) ^ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma card_divisors_le_rpow (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ η := by
  set P₀ : ℕ := ⌈(2 : ℝ) ^ (1 / η)⌉₊
  set K : ℝ := 1 + 1 / (η * Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK1 : 1 ≤ K := by
    dsimp only [K]
    have : 0 < 1 / (η * Real.log 2) := by positivity
    linarith
  refine ⟨K ^ P₀, by positivity, ?_⟩
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hfac_prod : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) := by
    have hnat : n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
      simpa [Finsupp.prod, Nat.support_factorization] using (Nat.prod_factorization_pow_eq_self hn0).symm
    conv_lhs => rw [hnat]
    push_cast
    rfl
  have hrpow_prod : (n : ℝ) ^ η = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) ^ η := by
    rw [hfac_prod, prod_rpow_of_nonneg _ _ η (fun p _ => by positivity)]
  rw [← div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ η)]
  rw [Nat.card_divisors hn0, Nat.cast_prod, hrpow_prod, ← Finset.prod_div_distrib]
  have hle1 : ∏ p ∈ n.primeFactors,
      ((n.factorization p + 1 : ℕ) : ℝ) / ((p : ℝ) ^ (n.factorization p)) ^ η ≤
      ∏ p ∈ n.primeFactors, (if p ≤ P₀ then K else 1) := by
    refine Finset.prod_le_prod₀ (fun p _ => by positivity) fun p hp => ?_
    exact prime_factor_divisor_ratio η hη (Nat.prime_of_mem_primeFactors hp)
  refine hle1.trans ?_
  rw [← Finset.prod_filter]
  have hsub : n.primeFactors.filter (fun p => p ≤ P₀) ⊆ Finset.Icc 1 P₀ := fun p hp => by
    obtain ⟨hpf, hle⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hpf).one_le, hle⟩
  calc ∏ _p ∈ n.primeFactors.filter (fun p => p ≤ P₀), K
      = K ^ (n.primeFactors.filter (fun p => p ≤ P₀)).card := by simp
    _ ≤ K ^ (Finset.Icc 1 P₀).card := pow_le_pow_right₀ hK1 (Finset.card_le_card hsub)
    _ = K ^ P₀ := by simp

/-! ## Section 3: Dirichlet rational approximation theorem -/

lemma dirichlet_approx (α : ℝ) (Q : ℕ) (hQ : 1 ≤ Q) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧ ∃ a : ℤ, Int.gcd a q = 1 ∧
      |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (Q : ℝ)) := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  let g : Fin (Q + 1) → Fin Q := fun k =>
    ⟨⌊(Q : ℝ) * Int.fract ((k.1 : ℝ) * α)⌋₊, by
      have hf := Int.fract_lt_one ((k.1 : ℝ) * α)
      have hmul : (Q : ℝ) * Int.fract ((k.1 : ℝ) * α) < (Q : ℝ) := by nlinarith
      exact (Nat.floor_lt (by have := Int.fract_nonneg ((k.1 : ℝ) * α); positivity)).mpr hmul⟩
  have hcard : Fintype.card (Fin Q) < Fintype.card (Fin (Q + 1)) := by simp
  obtain ⟨k₁, k₂, hne, hgeq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
  have hpair : ∃ i j : ℕ, i < j ∧ j ≤ Q ∧
      ⌊(Q : ℝ) * Int.fract ((i : ℝ) * α)⌋₊ = ⌊(Q : ℝ) * Int.fract ((j : ℝ) * α)⌋₊ := by
    have hval : ⌊(Q : ℝ) * Int.fract ((k₁.1 : ℝ) * α)⌋₊ =
        ⌊(Q : ℝ) * Int.fract ((k₂.1 : ℝ) * α)⌋₊ := congrArg Fin.val hgeq
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨k₁.1, k₂.1, hlt, Nat.lt_succ_iff.mp k₂.2, hval⟩
    · exact ⟨k₂.1, k₁.1, hgt, Nat.lt_succ_iff.mp k₁.2, hval.symm⟩
  obtain ⟨i, j, hij, hjQ, hfl⟩ := hpair
  set q₀ : ℕ := j - i
  have hq₀1 : 1 ≤ q₀ := by omega
  have hq₀Q : q₀ ≤ Q := by omega
  set a₀ : ℤ := ⌊(j : ℝ) * α⌋ - ⌊(i : ℝ) * α⌋
  have hdiff_lt : |(q₀ : ℝ) * α - (a₀ : ℝ)| < 1 / (Q : ℝ) := by
    have heq : (q₀ : ℝ) * α - (a₀ : ℝ) =
        Int.fract ((j : ℝ) * α) - Int.fract ((i : ℝ) * α) := by
      have hj_eq : (q₀ : ℝ) = (j : ℝ) - (i : ℝ) := by
        dsimp only [q₀]; rw [Nat.cast_sub hij.le]
      dsimp only [a₀, Int.fract]
      push_cast
      rw [hj_eq]
      ring
    rw [heq]
    set B : ℕ := ⌊(Q : ℝ) * Int.fract ((i : ℝ) * α)⌋₊
    have hi_lo : (B : ℝ) ≤ (Q : ℝ) * Int.fract ((i : ℝ) * α) :=
      Nat.floor_le (by have := Int.fract_nonneg ((i : ℝ) * α); positivity)
    have hi_hi : (Q : ℝ) * Int.fract ((i : ℝ) * α) < (B : ℝ) + 1 := Nat.lt_floor_add_one _
    have hB_eq : B = ⌊(Q : ℝ) * Int.fract ((j : ℝ) * α)⌋₊ := hfl
    have hj_lo : (B : ℝ) ≤ (Q : ℝ) * Int.fract ((j : ℝ) * α) := by
      rw [hB_eq]
      exact Nat.floor_le (by have := Int.fract_nonneg ((j : ℝ) * α); positivity)
    have hj_hi : (Q : ℝ) * Int.fract ((j : ℝ) * α) < (B : ℝ) + 1 := by
      rw [hB_eq]; exact Nat.lt_floor_add_one _
    have hQdiff : |(Q : ℝ) * (Int.fract ((j : ℝ) * α) - Int.fract ((i : ℝ) * α))| < 1 := by
      rw [abs_lt]
      constructor <;> nlinarith
    rw [abs_mul, abs_of_pos hQpos] at hQdiff
    exact (lt_div_iff₀' hQpos).mpr hQdiff
  -- Reduce a₀ / q₀ to lowest terms
  set d : ℕ := Int.gcd a₀ q₀
  have hd_pos : 0 < d := by
    dsimp only [d]
    exact Nat.pos_of_ne_zero (fun h => by
      have := Int.gcd_eq_zero_iff.mp h
      omega)
  have hd_dvd_q : d ∣ q₀ := Int.ofNat_dvd.mp (Int.gcd_dvd_right (a := a₀) (b := (q₀ : ℤ)))
  have hd_dvd_a : (d : ℤ) ∣ a₀ := Int.gcd_dvd_left (a := a₀) (b := (q₀ : ℤ))
  set q : ℕ := q₀ / d
  set a : ℤ := a₀ / (d : ℤ)
  have hq_mul : d * q = q₀ := Nat.mul_div_cancel' hd_dvd_q
  have ha_mul : (d : ℤ) * a = a₀ := Int.mul_ediv_cancel' hd_dvd_a
  have hq1 : 1 ≤ q := by
    by_contra hlt
    have hq0 : q = 0 := Nat.eq_zero_of_not_pos (fun h => hlt h)
    rw [hq0, mul_zero] at hq_mul
    omega
  have hqQ : q ≤ Q := (Nat.div_le_self q₀ d).trans hq₀Q
  have hcop : Int.gcd a q = 1 := by
    have h1 : Int.gcd ((d : ℤ) * a) ((d : ℤ) * (q : ℤ)) = d * Int.gcd a q := by
      rw [Int.gcd_mul_left, Int.natAbs_natCast]
    have hqZ : (d : ℤ) * (q : ℤ) = (q₀ : ℤ) := by exact_mod_cast hq_mul
    rw [ha_mul, hqZ] at h1
    have h2 : d * 1 = d * Int.gcd a q := by simpa [d] using h1
    exact (Nat.mul_left_cancel hd_pos h2).symm
  refine ⟨q, hq1, hqQ, a, hcop, ?_⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hq₀pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀1
  have hdposR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hfrac : (a : ℝ) / (q : ℝ) = (a₀ : ℝ) / (q₀ : ℝ) := by
    have haR : (a₀ : ℝ) = (d : ℝ) * (a : ℝ) := by exact_mod_cast ha_mul.symm
    have hqR : (q₀ : ℝ) = (d : ℝ) * (q : ℝ) := by exact_mod_cast hq_mul.symm
    rw [haR, hqR]
    field_simp [hdposR.ne', hqpos.ne']
  rw [hfrac]
  have hdiv : |α - (a₀ : ℝ) / (q₀ : ℝ)| = |(q₀ : ℝ) * α - (a₀ : ℝ)| / (q₀ : ℝ) := by
    rw [show α - (a₀ : ℝ) / (q₀ : ℝ) = ((q₀ : ℝ) * α - (a₀ : ℝ)) / (q₀ : ℝ) by
      field_simp [hq₀pos.ne'], abs_div, abs_of_pos hq₀pos]
  rw [hdiv]
  have hstep1 : |(q₀ : ℝ) * α - (a₀ : ℝ)| / (q₀ : ℝ) ≤ (1 / (Q : ℝ)) / (q₀ : ℝ) :=
    div_le_div_of_nonneg_right hdiff_lt.le hq₀pos.le
  refine hstep1.trans ?_
  rw [div_div, mul_comm (Q : ℝ) (q₀ : ℝ)]
  have hqle : (q : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast Nat.div_le_self q₀ d
  exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hqle hQpos.le)

/-! ## Section 4: Geometric exponential sum and linear reciprocal-distance sum -/

lemma norm_e_sub_one_ge (θ : ℝ) : 4 * distToInt θ ≤ ‖e θ - 1‖ := by
  set u : ℝ := θ - (round θ : ℝ)
  have hu_eq : e θ = e u := by
    have h1 : θ = u + (round θ : ℝ) := by dsimp only [u]; ring
    rw [h1, e_add_int]
  rw [hu_eq]
  have hdist : distToInt θ = |u| := rfl
  have hu_half : |u| ≤ 1 / 2 := distToInt_le_half θ
  have hsin_eq : ‖e u - 1‖ = 2 * Real.sin (Real.pi * |u|) := by
    have hfactor : e u - 1 = e (u / 2) * (e (u / 2) - e (-(u / 2))) := by
      rw [mul_sub, ← e_add, ← e_add]
      have h1 : u / 2 + u / 2 = u := by ring
      have h2 : u / 2 + -(u / 2) = 0 := by ring
      rw [h1, h2, e_zero]
    rw [hfactor, norm_mul, norm_e, one_mul]
    have hdiff : e (u / 2) - e (-(u / 2)) =
        (2 * Complex.I) * ((Real.sin (Real.pi * u) : ℝ) : ℂ) := by
      unfold e
      set t : ℝ := Real.pi * u
      have ha : (((2 * Real.pi * (u / 2) : ℝ) : ℂ) * Complex.I) = (t : ℂ) * Complex.I := by
        dsimp only [t]; push_cast; ring
      have hb : (((2 * Real.pi * (-(u / 2)) : ℝ) : ℂ) * Complex.I) = ((-t : ℝ) : ℂ) * Complex.I := by
        dsimp only [t]; push_cast; ring
      rw [ha, hb, Complex.exp_mul_I, Complex.exp_mul_I]
      simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
      ring
    rw [hdiff, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    have hsin_abs : |Real.sin (Real.pi * u)| = Real.sin (Real.pi * |u|) := by
      rcases le_or_gt 0 u with hu0 | hu0
      · rw [abs_of_nonneg hu0, abs_of_nonneg]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
          (by nlinarith [Real.pi_pos, abs_of_nonneg hu0])
      · rw [abs_of_neg hu0]
        have hsin_neg : Real.sin (Real.pi * u) = -Real.sin (Real.pi * (-u)) := by
          rw [mul_neg, Real.sin_neg, neg_neg]
        rw [hsin_neg, abs_neg, abs_of_nonneg]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
          (by nlinarith [Real.pi_pos, abs_of_neg hu0])
    rw [hsin_abs]
  rw [hsin_eq, hdist]
  have hle := Real.mul_le_sin (x := Real.pi * |u|) (by positivity)
    (by nlinarith [Real.pi_pos])
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have h2 : 2 * (2 / Real.pi * (Real.pi * |u|)) = 4 * |u| := by field_simp [hpi]; ring
  linarith

lemma norm_geom_e_le (L : ℕ) (θ : ℝ) :
    ‖∑ m ∈ Finset.Icc 1 L, e ((m : ℝ) * θ)‖ ≤ minTerm L θ := by
  have htriv : ‖∑ m ∈ Finset.Icc 1 L, e ((m : ℝ) * θ)‖ ≤ (L : ℝ) := by
    calc ‖∑ m ∈ Finset.Icc 1 L, e ((m : ℝ) * θ)‖
        ≤ ∑ m ∈ Finset.Icc 1 L, ‖e ((m : ℝ) * θ)‖ := norm_sum_le _ _
      _ = ∑ _m ∈ Finset.Icc 1 L, (1 : ℝ) := Finset.sum_congr rfl fun _ _ => norm_e _
      _ = (L : ℝ) := by simp
  unfold minTerm
  apply le_min htriv
  split_ifs with h0
  · exact htriv
  · have hdpos : 0 < distToInt θ := lt_of_le_of_ne (distToInt_nonneg θ) (Ne.symm h0)
    have htele_all : ∀ K : ℕ, (∑ m ∈ Finset.Icc 1 K, e ((m : ℝ) * θ)) * (e θ - 1) =
        e (((K + 1 : ℕ) : ℝ) * θ) - e θ := by
      intro K
      induction K with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), add_mul, ih]
        have hstep : e (((k + 1 : ℕ) : ℝ) * θ) * e θ = e (((k + 2 : ℕ) : ℝ) * θ) := by
          rw [← e_add]; congr 1; push_cast; ring
        rw [mul_sub, mul_one, hstep]
        ring
    have htele := htele_all L
    have hnorm_prod : ‖∑ m ∈ Finset.Icc 1 L, e ((m : ℝ) * θ)‖ * ‖e θ - 1‖ ≤ 2 := by
      rw [← norm_mul, htele]
      calc ‖e (((L + 1 : ℕ) : ℝ) * θ) - e θ‖
          ≤ ‖e (((L + 1 : ℕ) : ℝ) * θ)‖ + ‖e θ‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [norm_e, norm_e]
        _ = 2 := by norm_num
    have hlb := norm_e_sub_one_ge θ
    have h4 : ‖∑ m ∈ Finset.Icc 1 L, e ((m : ℝ) * θ)‖ * (4 * distToInt θ) ≤ 2 :=
      (mul_le_mul_of_nonneg_left hlb (norm_nonneg _)).trans hnorm_prod
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * distToInt θ)]
    linarith

lemma harmonic_sum_le_log_add_one (N : ℕ) (hN : 1 ≤ N) :
    ∑ j ∈ Finset.Icc 1 N, (1 : ℝ) / (j : ℝ) ≤ Real.log (N : ℝ) + 1 := by
  induction N with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · have hk1 : 1 ≤ k := by omega
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
      have hih := ih hk1
      have hlog : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        rw [← Real.log_div (by positivity) hkpos.ne']
        have h1 : 1 - ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
          have hinv := Real.one_sub_inv_le_log_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) / (k : ℝ))
          simpa [inv_div] using hinv
        have h2 : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        linarith
      linarith

lemma sum_minTerm_block (M q Q : ℕ) (a : ℤ) (θ : ℝ) (b : ℕ)
    (hM : 1 ≤ M) (hq : 1 ≤ q) (hqQ : q ≤ Q) (hcop : Int.gcd a q = 1)
    (happrox : |θ - (a : ℝ) / (q : ℝ)| ≤ 2 / ((q : ℝ) * (Q : ℝ))) :
    ∑ r ∈ Finset.range q, minTerm M (((b * q + r : ℕ) : ℝ) * θ) ≤
      6 * (M : ℝ) + (q : ℝ) * (Real.log (q : ℝ) + 2) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (hq.trans hqQ)
  have hq_le_Q : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hqQ
  set δ : ℝ := θ - (a : ℝ) / (q : ℝ)
  set c_b : ℝ := (q : ℝ) * ((b * q : ℕ) : ℝ) * θ
  set k_b : ℤ := ⌊c_b⌋
  set η_b : ℝ := c_b - (k_b : ℝ)
  have hη0 : 0 ≤ η_b := sub_nonneg.mpr (Int.floor_le c_b)
  have hη1 : η_b < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one c_b)
  -- Map r -> u = ((k_b + r * a) mod q).toNat in range q
  let ufn : ℕ → ℕ := fun r => Int.toNat (Int.emod (k_b + (r : ℤ) * a) (q : ℤ))
  have hufn_mem : ∀ r ∈ Finset.range q, ufn r ∈ Finset.range q := fun r _ => by
    rw [Finset.mem_range]
    have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
    have hlt : Int.emod (k_b + (r : ℤ) * a) (q : ℤ) < (q : ℤ) :=
      Int.emod_lt_of_pos (k_b + (r : ℤ) * a) hqZ
    have hnn : 0 ≤ Int.emod (k_b + (r : ℤ) * a) (q : ℤ) :=
      Int.emod_nonneg (k_b + (r : ℤ) * a) hqZ.ne'
    have hcast : ((ufn r : ℕ) : ℤ) = Int.emod (k_b + (r : ℤ) * a) (q : ℤ) :=
      Int.toNat_of_nonneg hnn
    omega
  have hufn_inj : Set.InjOn ufn (Finset.range q : Set ℕ) := by
    intro r₁ hr₁ r₂ hr₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
    have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
    have hnn₁ : 0 ≤ Int.emod (k_b + (r₁ : ℤ) * a) (q : ℤ) :=
      Int.emod_nonneg (k_b + (r₁ : ℤ) * a) hqZ.ne'
    have hnn₂ : 0 ≤ Int.emod (k_b + (r₂ : ℤ) * a) (q : ℤ) :=
      Int.emod_nonneg (k_b + (r₂ : ℤ) * a) hqZ.ne'
    have heqZ : Int.emod (k_b + (r₁ : ℤ) * a) (q : ℤ) = Int.emod (k_b + (r₂ : ℤ) * a) (q : ℤ) := by
      have h := congrArg (Nat.cast (R := ℤ)) heq
      dsimp only [ufn] at h
      rwa [Int.toNat_of_nonneg hnn₁, Int.toNat_of_nonneg hnn₂] at h
    have hdvd : (q : ℤ) ∣ ((r₁ : ℤ) - (r₂ : ℤ)) * a := by
      have hsub : ((r₁ : ℤ) - (r₂ : ℤ)) * a = (k_b + (r₁ : ℤ) * a) - (k_b + (r₂ : ℤ) * a) := by ring
      rw [hsub, Int.dvd_iff_emod_eq_zero]
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp heqZ
    have hcop' : IsCoprime (q : ℤ) a := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
      have h1 : Int.gcd a (q : ℤ) = Int.gcd a q := rfl
      rw [h1, hcop]
    have hdvd2 : (q : ℤ) ∣ (r₁ : ℤ) - (r₂ : ℤ) := by
      rw [mul_comm] at hdvd
      exact hcop'.dvd_of_dvd_mul_left hdvd
    rcases hdvd2 with ⟨t, ht⟩
    have hlt1 : -((q : ℤ)) < (r₁ : ℤ) - (r₂ : ℤ) := by omega
    have hlt2 : (r₁ : ℤ) - (r₂ : ℤ) < (q : ℤ) := by omega
    have ht0 : t = 0 := by nlinarith
    rw [ht0, mul_zero] at ht
    omega
  -- Pointwise bound in terms of u = ufn r
  let boundU : ℕ → ℝ := fun u =>
    if u < 3 ∨ q - 3 ≤ u then (M : ℝ)
    else (q : ℝ) / (2 * ((min u (q - 1 - u) - 2 : ℕ) : ℝ))
  have hpt : ∀ r ∈ Finset.range q, minTerm M (((b * q + r : ℕ) : ℝ) * θ) ≤ boundU (ufn r) := by
    intro r hr
    have hrq : r < q := Finset.mem_range.mp hr
    set u := ufn r
    dsimp only [boundU]
    split_ifs with hbad
    · exact minTerm_le_M M _
    · push Not at hbad
      obtain ⟨hu3, huq3⟩ := hbad
      have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
      have hnn : 0 ≤ Int.emod (k_b + (r : ℤ) * a) (q : ℤ) :=
        Int.emod_nonneg (k_b + (r : ℤ) * a) hqZ.ne'
      have huZ : (u : ℤ) = Int.emod (k_b + (r : ℤ) * a) (q : ℤ) := Int.toNat_of_nonneg hnn
      set tZ : ℤ := Int.ediv (k_b + (r : ℤ) * a) (q : ℤ)
      have hdecomp : k_b + (r : ℤ) * a = (q : ℤ) * tZ + (u : ℤ) := by
        rw [huZ]; exact (Int.mul_ediv_add_emod _ _).symm
      have harg : ((b * q + r : ℕ) : ℝ) * θ =
          ((u : ℝ) + η_b) / (q : ℝ) + (tZ : ℝ) + (r : ℝ) * δ := by
        have hdecompR : (k_b : ℝ) + (r : ℝ) * (a : ℝ) = (q : ℝ) * (tZ : ℝ) + (u : ℝ) := by
          exact_mod_cast hdecomp
        have hcb : (b : ℝ) * (q : ℝ) * θ = ((k_b : ℝ) + η_b) / (q : ℝ) := by
          have h1 : ((b * q : ℕ) : ℝ) * θ = ((k_b : ℝ) + η_b) / (q : ℝ) := by
            dsimp only [η_b, c_b]
            field_simp [hqpos.ne']; ring
          simpa [Nat.cast_mul] using h1
        have hθ : θ = (a : ℝ) / (q : ℝ) + δ := by dsimp only [δ]; ring
        push_cast
        rw [add_mul, hcb, hθ]
        field_simp [hqpos.ne']
        linarith
      have hdist_u : ((min u (q - 1 - u) : ℕ) : ℝ) / (q : ℝ) ≤
          distToInt (((u : ℝ) + η_b) / (q : ℝ)) := by
        have h0 : 0 ≤ ((u : ℝ) + η_b) / (q : ℝ) := by positivity
        have h1 : ((u : ℝ) + η_b) / (q : ℝ) < 1 := by
          rw [div_lt_one hqpos]
          have hu_lt : u < q := by omega
          have huR : (u : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hu_lt
          linarith
        have hdist_eq : ∀ z : ℤ,
            ((min u (q - 1 - u) : ℕ) : ℝ) / (q : ℝ) ≤ |((u : ℝ) + η_b) / (q : ℝ) - (z : ℝ)| := by
          intro z
          rcases le_or_gt z 0 with hz0 | hz1
          · have hzR : (z : ℝ) ≤ 0 := by exact_mod_cast hz0
            rw [abs_of_nonneg (by linarith)]
            have hm : ((min u (q - 1 - u) : ℕ) : ℝ) ≤ (u : ℝ) := by exact_mod_cast min_le_left u _
            calc ((min u (q - 1 - u) : ℕ) : ℝ) / (q : ℝ)
                ≤ (u : ℝ) / (q : ℝ) := div_le_div_of_nonneg_right hm hqpos.le
              _ ≤ ((u : ℝ) + η_b) / (q : ℝ) := div_le_div_of_nonneg_right (by linarith) hqpos.le
              _ ≤ ((u : ℝ) + η_b) / (q : ℝ) - (z : ℝ) := by linarith
          · have hzR : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
            rw [abs_of_nonpos (by linarith)]
            have hm : ((min u (q - 1 - u) : ℕ) : ℝ) ≤ ((q - 1 - u : ℕ) : ℝ) := by
              exact_mod_cast min_le_right u _
            have hqsub : ((q - 1 - u : ℕ) : ℝ) = (q : ℝ) - 1 - (u : ℝ) := by
              rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
            calc ((min u (q - 1 - u) : ℕ) : ℝ) / (q : ℝ)
                ≤ ((q : ℝ) - 1 - (u : ℝ)) / (q : ℝ) := by
                  rw [← hqsub]; exact div_le_div_of_nonneg_right hm hqpos.le
              _ ≤ ((q : ℝ) - ((u : ℝ) + η_b)) / (q : ℝ) :=
                  div_le_div_of_nonneg_right (by linarith) hqpos.le
              _ = 1 - ((u : ℝ) + η_b) / (q : ℝ) := by field_simp [hqpos.ne']
              _ ≤ -(((u : ℝ) + η_b) / (q : ℝ) - (z : ℝ)) := by linarith
        exact hdist_eq (round (((u : ℝ) + η_b) / (q : ℝ)))
      have hrδ : |(r : ℝ) * δ| ≤ 2 / (q : ℝ) := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg r)]
        have hr_le : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hrq.le
        calc (r : ℝ) * |δ|
            ≤ (q : ℝ) * (2 / ((q : ℝ) * (Q : ℝ))) := mul_le_mul hr_le happrox (abs_nonneg _) hqpos.le
          _ = 2 / (Q : ℝ) := by field_simp [hqpos.ne']
          _ ≤ 2 / (q : ℝ) := div_le_div_of_nonneg_left (by norm_num) hqpos hq_le_Q
      have hmin_ge3 : 3 ≤ min u (q - 1 - u) := le_min hu3 (by omega)
      have hdist_final : (((min u (q - 1 - u) - 2 : ℕ) : ℝ)) / (q : ℝ) ≤
          distToInt (((b * q + r : ℕ) : ℝ) * θ) := by
        rw [harg]
        have htri := distToInt_sub_le (((u : ℝ) + η_b) / (q : ℝ) + (tZ : ℝ)) ((r : ℝ) * δ)
        rw [distToInt_add_int] at htri
        have hcast : ((min u (q - 1 - u) - 2 : ℕ) : ℝ) = ((min u (q - 1 - u) : ℕ) : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega)]; norm_num
        rw [hcast, sub_div]
        linarith
      have hd_pos : 0 < distToInt (((b * q + r : ℕ) : ℝ) * θ) := by
        have h1 : (0 : ℝ) < (((min u (q - 1 - u) - 2 : ℕ) : ℝ)) / (q : ℝ) := by
          have : 1 ≤ min u (q - 1 - u) - 2 := by omega
          positivity
        exact h1.trans_le hdist_final
      refine (minTerm_le_inv M _ hd_pos).trans ?_
      have hdenom_pos : (0 : ℝ) < 2 * ((((min u (q - 1 - u) - 2 : ℕ) : ℝ)) / (q : ℝ)) := by
        have : 1 ≤ min u (q - 1 - u) - 2 := by omega
        positivity
      calc 1 / (2 * distToInt (((b * q + r : ℕ) : ℝ) * θ))
          ≤ 1 / (2 * ((((min u (q - 1 - u) - 2 : ℕ) : ℝ)) / (q : ℝ))) :=
            one_div_le_one_div_of_le hdenom_pos (mul_le_mul_of_nonneg_left hdist_final (by norm_num))
        _ = (q : ℝ) / (2 * ((min u (q - 1 - u) - 2 : ℕ) : ℝ)) := by
            field_simp [hqpos.ne']
  have hsum_u : ∑ r ∈ Finset.range q, minTerm M (((b * q + r : ℕ) : ℝ) * θ) ≤
      ∑ u ∈ Finset.range q, boundU u := by
    calc ∑ r ∈ Finset.range q, minTerm M (((b * q + r : ℕ) : ℝ) * θ)
        ≤ ∑ r ∈ Finset.range q, boundU (ufn r) := Finset.sum_le_sum hpt
      _ = ∑ u ∈ (Finset.range q).image ufn, boundU u := (Finset.sum_image hufn_inj).symm
      _ ≤ ∑ u ∈ Finset.range q, boundU u := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) (fun u _ _ => ?_)
          · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hu
            exact hufn_mem r hr
          · dsimp only [boundU]; split_ifs <;> positivity
  refine hsum_u.trans ?_
  -- Split Finset.range q into bad (<= 6 elements) and good
  set badSet := (Finset.range q).filter (fun u => u < 3 ∨ q - 3 ≤ u)
  set goodSet := (Finset.range q).filter (fun u => ¬ (u < 3 ∨ q - 3 ≤ u))
  have hsplit : ∑ u ∈ Finset.range q, boundU u =
      (∑ u ∈ badSet, boundU u) + (∑ u ∈ goodSet, boundU u) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  have hbad_card : badSet.card ≤ 6 := by
    have hsub : badSet ⊆ Finset.range 3 ∪ Finset.Ico (q - 3) q := fun u hu => by
      obtain ⟨hur, hcond⟩ := Finset.mem_filter.mp hu
      have huq := Finset.mem_range.mp hur
      rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      rcases hcond with h1 | h2
      · exact Or.inl h1
      · exact Or.inr ⟨h2, huq⟩
    calc badSet.card
        ≤ (Finset.range 3 ∪ Finset.Ico (q - 3) q).card := Finset.card_le_card hsub
      _ ≤ (Finset.range 3).card + (Finset.Ico (q - 3) q).card := Finset.card_union_le _ _
      _ ≤ 3 + 3 := by simp; omega
      _ = 6 := by norm_num
  have hbad_sum : ∑ u ∈ badSet, boundU u ≤ 6 * (M : ℝ) := by
    calc ∑ u ∈ badSet, boundU u
        = ∑ _u ∈ badSet, (M : ℝ) := by
          refine Finset.sum_congr rfl fun u hu => ?_
          have hcond : u < 3 ∨ q - 3 ≤ u := (Finset.mem_filter.mp hu).2
          dsimp only [boundU]; simp only [hcond, ite_true]
      _ = (badSet.card : ℝ) * (M : ℝ) := by simp
      _ ≤ 6 * (M : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hbad_card) (Nat.cast_nonneg M)
  have hgood_sum : ∑ u ∈ goodSet, boundU u ≤ (q : ℝ) * (Real.log (q : ℝ) + 2) := by
    set goodL := goodSet.filter (fun u => u ≤ q - 1 - u)
    set goodR := goodSet.filter (fun u => ¬ (u ≤ q - 1 - u))
    have hgsplit : ∑ u ∈ goodSet, boundU u = (∑ u ∈ goodL, boundU u) + (∑ u ∈ goodR, boundU u) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hgsplit]
    have hL : ∑ u ∈ goodL, boundU u ≤ (q : ℝ) / 2 * (Real.log (q : ℝ) + 1) := by
      have hstep : ∑ u ∈ goodL, boundU u =
          ∑ u ∈ goodL, ((q : ℝ) / 2) * ((1 : ℝ) / ((u - 2 : ℕ) : ℝ)) := by
        refine Finset.sum_congr rfl fun u hu => ?_
        obtain ⟨hg, hle⟩ := Finset.mem_filter.mp hu
        have hnot := (Finset.mem_filter.mp hg).2
        dsimp only [boundU]
        simp only [hnot, ite_false, min_eq_left hle]
        ring
      rw [hstep, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hinj : Set.InjOn (fun u : ℕ => u - 2) (goodL : Set ℕ) := by
        intro u₁ hu₁ u₂ hu₂ heq
        dsimp only at heq
        have h1 : 3 ≤ u₁ := by
          have := (Finset.mem_filter.mp (Finset.mem_filter.mp hu₁).1).2; omega
        have h2 : 3 ≤ u₂ := by
          have := (Finset.mem_filter.mp (Finset.mem_filter.mp hu₂).1).2; omega
        omega
      calc ∑ u ∈ goodL, (1 : ℝ) / ((u - 2 : ℕ) : ℝ)
          = ∑ j ∈ goodL.image (fun u : ℕ => u - 2), (1 : ℝ) / (j : ℝ) :=
            (Finset.sum_image (f := fun j : ℕ => (1 : ℝ) / (j : ℝ)) hinj).symm
        _ ≤ ∑ j ∈ Finset.Icc 1 q, (1 : ℝ) / (j : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun _ _ _ => by positivity)
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
            have h1 := Finset.mem_filter.mp (Finset.mem_filter.mp hu).1
            have huq := Finset.mem_range.mp h1.1
            have hu3 : 3 ≤ u := by have := h1.2; omega
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        _ ≤ Real.log (q : ℝ) + 1 := harmonic_sum_le_log_add_one q hq
    have hR : ∑ u ∈ goodR, boundU u ≤ (q : ℝ) / 2 * (Real.log (q : ℝ) + 1) := by
      have hstep : ∑ u ∈ goodR, boundU u =
          ∑ u ∈ goodR, ((q : ℝ) / 2) * ((1 : ℝ) / ((q - 1 - u - 2 : ℕ) : ℝ)) := by
        refine Finset.sum_congr rfl fun u hu => ?_
        obtain ⟨hg, hgt⟩ := Finset.mem_filter.mp hu
        have hnot := (Finset.mem_filter.mp hg).2
        dsimp only [boundU]
        simp only [hnot, ite_false, min_eq_right (by omega : q - 1 - u ≤ u)]
        ring
      rw [hstep, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hinj : Set.InjOn (fun u : ℕ => q - 1 - u - 2) (goodR : Set ℕ) := by
        intro u₁ hu₁ u₂ hu₂ heq
        dsimp only at heq
        have h1 : u₁ < q - 3 := by
          have := (Finset.mem_filter.mp (Finset.mem_filter.mp hu₁).1).2; omega
        have h2 : u₂ < q - 3 := by
          have := (Finset.mem_filter.mp (Finset.mem_filter.mp hu₂).1).2; omega
        omega
      calc ∑ u ∈ goodR, (1 : ℝ) / ((q - 1 - u - 2 : ℕ) : ℝ)
          = ∑ j ∈ goodR.image (fun u : ℕ => q - 1 - u - 2), (1 : ℝ) / (j : ℝ) :=
            (Finset.sum_image (f := fun j : ℕ => (1 : ℝ) / (j : ℝ)) hinj).symm
        _ ≤ ∑ j ∈ Finset.Icc 1 q, (1 : ℝ) / (j : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun _ _ _ => by positivity)
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
            have h1 := Finset.mem_filter.mp (Finset.mem_filter.mp hu).1
            have huq3 : u < q - 3 := by have := h1.2; omega
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        _ ≤ Real.log (q : ℝ) + 1 := harmonic_sum_le_log_add_one q hq
    linarith
  linarith

lemma sum_minTerm_le (M B q Q : ℕ) (a : ℤ) (θ : ℝ)
    (hM : 1 ≤ M) (hq : 1 ≤ q) (hqQ : q ≤ Q) (hcop : Int.gcd a q = 1)
    (happrox : |θ - (a : ℝ) / (q : ℝ)| ≤ 2 / ((q : ℝ) * (Q : ℝ))) :
    ∑ n ∈ Finset.Icc 1 B, minTerm M ((n : ℝ) * θ) ≤
      ((B : ℝ) / (q : ℝ) + 1) * (6 * (M : ℝ) + (q : ℝ) * (Real.log (q : ℝ) + 2)) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  set K : ℕ := B / q + 1
  have hsub : Finset.Icc 1 B ⊆ (Finset.range K ×ˢ Finset.range q).image (fun p => p.1 * q + p.2) := by
    intro n hn
    have hnB : n ≤ B := (Finset.mem_Icc.mp hn).2
    rw [Finset.mem_image]
    refine ⟨(n / q, Nat.mod n q), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (Nat.div_le_div_right hnB), Nat.mod_lt n (by omega)⟩
    · rw [mul_comm]; exact Nat.div_add_mod n q
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * q + p.2)
      ((Finset.range K ×ˢ Finset.range q : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    dsimp only at heq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp₁ hp₂
    have hd : p₁.1 = p₂.1 := by
      have h1 : (p₁.1 * q + p₁.2) / q = p₁.1 := by
        rw [mul_comm p₁.1 q, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hp₁.2, add_zero]
      have h2 : (p₂.1 * q + p₂.2) / q = p₂.1 := by
        rw [mul_comm p₂.1 q, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hp₂.2, add_zero]
      rw [← h1, ← h2, heq]
    have hr : p₁.2 = p₂.2 := by rw [hd] at heq; omega
    exact Prod.ext hd hr
  have hle1 : ∑ n ∈ Finset.Icc 1 B, minTerm M ((n : ℝ) * θ) ≤
      ∑ b ∈ Finset.range K, ∑ r ∈ Finset.range q, minTerm M (((b * q + r : ℕ) : ℝ) * θ) := by
    calc ∑ n ∈ Finset.Icc 1 B, minTerm M ((n : ℝ) * θ)
        ≤ ∑ n ∈ (Finset.range K ×ˢ Finset.range q).image (fun p => p.1 * q + p.2),
            minTerm M ((n : ℝ) * θ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => minTerm_nonneg M _
      _ = ∑ p ∈ Finset.range K ×ˢ Finset.range q, minTerm M (((p.1 * q + p.2 : ℕ) : ℝ) * θ) :=
          Finset.sum_image hinj
      _ = ∑ b ∈ Finset.range K, ∑ r ∈ Finset.range q, minTerm M (((b * q + r : ℕ) : ℝ) * θ) :=
          Finset.sum_product _ _ _
  refine hle1.trans ?_
  have hblk : ∑ b ∈ Finset.range K, ∑ r ∈ Finset.range q, minTerm M (((b * q + r : ℕ) : ℝ) * θ) ≤
      (K : ℝ) * (6 * (M : ℝ) + (q : ℝ) * (Real.log (q : ℝ) + 2)) := by
    calc ∑ b ∈ Finset.range K, ∑ r ∈ Finset.range q, minTerm M (((b * q + r : ℕ) : ℝ) * θ)
        ≤ ∑ _b ∈ Finset.range K, (6 * (M : ℝ) + (q : ℝ) * (Real.log (q : ℝ) + 2)) :=
          Finset.sum_le_sum fun b _ => sum_minTerm_block M q Q a θ b hM hq hqQ hcop happrox
      _ = (K : ℝ) * (6 * (M : ℝ) + (q : ℝ) * (Real.log (q : ℝ) + 2)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine hblk.trans ?_
  have hKle : (K : ℝ) ≤ (B : ℝ) / (q : ℝ) + 1 := by
    dsimp only [K]
    push_cast
    have hdiv : ((B / q : ℕ) : ℝ) ≤ (B : ℝ) / (q : ℝ) := by
      rw [le_div_iff₀ hqpos]
      exact_mod_cast Nat.div_mul_le_self B q
    linarith
  have hpos2 : 0 ≤ 6 * (M : ℝ) + (q : ℝ) * (Real.log (q : ℝ) + 2) := by
    have hlog0 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
    positivity
  exact mul_le_mul_of_nonneg_right hKle hpos2

/-! ## Section 5: Two-step Weyl differencing for degree 3 -/

lemma weyl_diff_step (f : ℕ → ℝ) (M : ℕ) :
    ‖∑ m ∈ Finset.Icc 1 M, e (f m)‖ ^ 2 ≤
      (M : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 M,
        ‖∑ m ∈ Finset.Icc 1 (M - h), e (f (m + h) - f m)‖ := by
  have hsq : (‖∑ m ∈ Finset.Icc 1 M, e (f m)‖ ^ 2 : ℝ) =
      ((∑ m ∈ Finset.Icc 1 M, e (f m)) * starRingEnd ℂ (∑ m ∈ Finset.Icc 1 M, e (f m))).re := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hsq, map_sum, Finset.sum_mul]
  have hexp : ∑ x ∈ Finset.Icc 1 M, e (f x) * ∑ y ∈ Finset.Icc 1 M, starRingEnd ℂ (e (f y)) =
      ∑ p ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M, e (f p.1 - f p.2) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [conj_e, ← e_sub]
  rw [hexp]
  set diag := (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p => p.1 = p.2)
  set upper := (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p => p.2 < p.1)
  set lower := (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p => p.1 < p.2)
  have hsplit : ∑ p ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M, e (f p.1 - f p.2) =
      (∑ p ∈ diag, e (f p.1 - f p.2)) + (∑ p ∈ upper, e (f p.1 - f p.2)) +
        (∑ p ∈ lower, e (f p.1 - f p.2)) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 M ×ˢ Finset.Icc 1 M)
      (fun p : ℕ × ℕ => p.1 = p.2) (fun p => e (f p.1 - f p.2))).symm
    rw [h1]
    have h2 := (Finset.sum_filter_add_sum_filter_not
      ((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p : ℕ × ℕ => p.1 ≠ p.2))
      (fun p : ℕ × ℕ => p.2 < p.1) (fun p => e (f p.1 - f p.2))).symm
    rw [h2, add_assoc]
    congr 1
    · congr 1
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext p; simp only [upper, Finset.mem_filter]
        exact ⟨fun ⟨⟨hp, _⟩, hlt⟩ => ⟨hp, hlt⟩, fun ⟨hp, hlt⟩ => ⟨⟨hp, by omega⟩, hlt⟩⟩
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext p; simp only [lower, Finset.mem_filter]
        exact ⟨fun ⟨⟨hp, hne⟩, hnot⟩ => ⟨hp, by omega⟩, fun ⟨hp, hlt⟩ => ⟨⟨hp, by omega⟩, by omega⟩⟩
  rw [hsplit, Complex.add_re, Complex.add_re]
  have hdiag : (∑ p ∈ diag, e (f p.1 - f p.2)).re = (M : ℝ) := by
    have h1 : ∑ p ∈ diag, e (f p.1 - f p.2) = ∑ _p ∈ diag, (1 : ℂ) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have heq := (Finset.mem_filter.mp hp).2
      rw [heq, sub_self, e_zero]
    rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : diag.card = M := by
      have hbij : diag = (Finset.Icc 1 M).image (fun m => (m, m)) := by
        ext ⟨a, b⟩
        simp only [diag, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
        constructor
        · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl⟩
        · rintro ⟨m, hm, h⟩; injection h with h1 h2; subst h1; subst h2; exact ⟨⟨hm, hm⟩, rfl⟩
      rw [hbij, Finset.card_image_of_injective _ (fun a b h => by injection h)]
      simp
    rw [hcard, Complex.natCast_re]
  have hlower_eq : (∑ p ∈ lower, e (f p.1 - f p.2)).re = (∑ p ∈ upper, e (f p.1 - f p.2)).re := by
    have hswap : ∑ p ∈ lower, e (f p.1 - f p.2) = starRingEnd ℂ (∑ p ∈ upper, e (f p.1 - f p.2)) := by
      rw [map_sum]
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hpr, hlt⟩ := Finset.mem_filter.mp hp
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpr
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩
      · intro p₁ _ p₂ _ h; injection h with h1 h2; exact Prod.ext h2 h1
      · intro p hp
        obtain ⟨hpr, hlt⟩ := Finset.mem_filter.mp hp
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpr
        exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩, rfl⟩
      · intro p _
        dsimp only
        rw [conj_e, neg_sub]
    rw [hswap, Complex.conj_re]
  have hupper_eq : ∑ p ∈ upper, e (f p.1 - f p.2) =
      ∑ h ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Icc 1 (M - h), e (f (m + h) - f m) := by
    have hsig : ∑ h ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Icc 1 (M - h), e (f (m + h) - f m) =
        ∑ x ∈ (Finset.Icc 1 M).sigma (fun h => Finset.Icc 1 (M - h)), e (f (x.2 + x.1) - f x.2) :=
      (Finset.sum_sigma (Finset.Icc 1 M) (fun h => Finset.Icc 1 (M - h))
        (fun x => e (f (x.2 + x.1) - f x.2))).symm
    rw [hsig]
    refine Finset.sum_bij (fun p _ => ⟨p.1 - p.2, p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpr, hlt⟩ := Finset.mem_filter.mp hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpr
      rw [Finset.mem_Icc] at h1 h2
      rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc]
      dsimp only
      exact ⟨⟨by omega, by omega⟩, ⟨h2.1, by omega⟩⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have hlt₁ := (Finset.mem_filter.mp hp₁).2
      have hlt₂ := (Finset.mem_filter.mp hp₂).2
      have hfst : p₁.1 - p₁.2 = p₂.1 - p₂.2 := congrArg Sigma.fst heq
      have hsnd : p₁.2 = p₂.2 := by
        simpa using (eq_of_heq (Sigma.mk.inj heq).2)
      exact Prod.ext (by omega) hsnd
    · intro x hx
      rcases x with ⟨xh, xm⟩
      rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hx
      dsimp only at hx
      refine ⟨(xm + xh, xm), ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        exact ⟨⟨⟨by omega, by omega⟩, ⟨hx.2.1, by omega⟩⟩, by omega⟩
      · dsimp only; congr 1; omega
    · intro p hp
      have hlt := (Finset.mem_filter.mp hp).2
      dsimp only
      have hadd : p.2 + (p.1 - p.2) = p.1 := by omega
      rw [hadd]
  rw [hdiag, hlower_eq, hupper_eq]
  have hre : (∑ h ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Icc 1 (M - h), e (f (m + h) - f m)).re ≤
      ∑ h ∈ Finset.Icc 1 M, ‖∑ m ∈ Finset.Icc 1 (M - h), e (f (m + h) - f m)‖ := by
    exact (Complex.re_le_norm _).trans (norm_sum_le _ _)
  linarith

lemma weyl_cubic_fourth_pow_le (M : ℕ) (θ : ℝ) :
    ‖S3 M θ‖ ^ 4 ≤ 10 * (M : ℝ) ^ 3 +
      16 * (M : ℝ) * ∑ h₁ ∈ Finset.Icc 1 M, ∑ h₂ ∈ Finset.Icc 1 M,
        minTerm M (((6 * h₁ * h₂ : ℕ) : ℝ) * θ) := by
  have h1 := weyl_diff_step (fun m : ℕ => (m : ℝ) ^ 3 * θ) M
  change ‖S3 M θ‖ ^ 2 ≤ (M : ℝ) + 2 * ∑ h₁ ∈ Finset.Icc 1 M,
      ‖∑ m ∈ Finset.Icc 1 (M - h₁), e (((m + h₁ : ℕ) : ℝ) ^ 3 * θ - (m : ℝ) ^ 3 * θ)‖ at h1
  set A : ℝ := ∑ h₁ ∈ Finset.Icc 1 M,
      ‖∑ m ∈ Finset.Icc 1 (M - h₁), e (((m + h₁ : ℕ) : ℝ) ^ 3 * θ - (m : ℝ) ^ 3 * θ)‖
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hsq1 : ‖S3 M θ‖ ^ 4 ≤ 2 * (M : ℝ) ^ 2 + 8 * A ^ 2 := by
    have hpow : (‖S3 M θ‖ ^ 2) ^ 2 ≤ ((M : ℝ) + 2 * A) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) h1 2
    have h4 : ‖S3 M θ‖ ^ 4 = (‖S3 M θ‖ ^ 2) ^ 2 := by ring
    rw [h4]
    nlinarith [sq_nonneg ((M : ℝ) - 2 * A)]
  have hcs : A ^ 2 ≤ (M : ℝ) * ∑ h₁ ∈ Finset.Icc 1 M,
      ‖∑ m ∈ Finset.Icc 1 (M - h₁), e (((m + h₁ : ℕ) : ℝ) ^ 3 * θ - (m : ℝ) ^ 3 * θ)‖ ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 M) (fun _ => (1 : ℝ))
      (fun h₁ => ‖∑ m ∈ Finset.Icc 1 (M - h₁),
        e (((m + h₁ : ℕ) : ℝ) ^ 3 * θ - (m : ℝ) ^ 3 * θ)‖)
    simpa [A] using h
  have hinner : ∀ h₁ ∈ Finset.Icc 1 M,
      ‖∑ m ∈ Finset.Icc 1 (M - h₁), e (((m + h₁ : ℕ) : ℝ) ^ 3 * θ - (m : ℝ) ^ 3 * θ)‖ ^ 2 ≤
        (M : ℝ) + 2 * ∑ h₂ ∈ Finset.Icc 1 M, minTerm M (((6 * h₁ * h₂ : ℕ) : ℝ) * θ) := by
    intro h₁ _
    have h2 := weyl_diff_step (fun m : ℕ => ((m + h₁ : ℕ) : ℝ) ^ 3 * θ - (m : ℝ) ^ 3 * θ) (M - h₁)
    refine h2.trans ?_
    have hMsub : ((M - h₁ : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M h₁
    have hsum2 : ∑ h₂ ∈ Finset.Icc 1 (M - h₁),
        ‖∑ m ∈ Finset.Icc 1 (M - h₁ - h₂),
          e ((((m + h₂ + h₁ : ℕ) : ℝ) ^ 3 * θ - ((m + h₂ : ℕ) : ℝ) ^ 3 * θ) -
             (((m + h₁ : ℕ) : ℝ) ^ 3 * θ - (m : ℝ) ^ 3 * θ))‖ ≤
        ∑ h₂ ∈ Finset.Icc 1 M, minTerm M (((6 * h₁ * h₂ : ℕ) : ℝ) * θ) := by
      calc ∑ h₂ ∈ Finset.Icc 1 (M - h₁),
            ‖∑ m ∈ Finset.Icc 1 (M - h₁ - h₂),
              e ((((m + h₂ + h₁ : ℕ) : ℝ) ^ 3 * θ - ((m + h₂ : ℕ) : ℝ) ^ 3 * θ) -
                 (((m + h₁ : ℕ) : ℝ) ^ 3 * θ - (m : ℝ) ^ 3 * θ))‖
          ≤ ∑ h₂ ∈ Finset.Icc 1 (M - h₁), minTerm M (((6 * h₁ * h₂ : ℕ) : ℝ) * θ) := by
            refine Finset.sum_le_sum fun h₂ _ => ?_
            have hphase : ∑ m ∈ Finset.Icc 1 (M - h₁ - h₂),
                e ((((m + h₂ + h₁ : ℕ) : ℝ) ^ 3 * θ - ((m + h₂ : ℕ) : ℝ) ^ 3 * θ) -
                   (((m + h₁ : ℕ) : ℝ) ^ 3 * θ - (m : ℝ) ^ 3 * θ)) =
                e ((3 * (h₁ : ℝ) * (h₂ : ℝ) ^ 2 + 3 * (h₁ : ℝ) ^ 2 * (h₂ : ℝ)) * θ) *
                  ∑ m ∈ Finset.Icc 1 (M - h₁ - h₂), e ((m : ℝ) * (((6 * h₁ * h₂ : ℕ) : ℝ) * θ)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [← e_add]
              congr 1
              push_cast
              ring
            rw [hphase, norm_mul, norm_e, one_mul]
            refine (norm_geom_e_le (M - h₁ - h₂) (((6 * h₁ * h₂ : ℕ) : ℝ) * θ)).trans ?_
            have hLle : ((M - h₁ - h₂ : ℕ) : ℝ) ≤ (M : ℝ) := by
              exact_mod_cast (Nat.sub_le _ _).trans (Nat.sub_le _ _)
            unfold minTerm
            apply le_min
            · exact (min_le_left _ _).trans hLle
            · split_ifs with h0
              · exact (min_le_left _ _).trans hLle
              · exact min_le_right _ _
        _ ≤ ∑ h₂ ∈ Finset.Icc 1 M, minTerm M (((6 * h₁ * h₂ : ℕ) : ℝ) * θ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun h₂ hh₂ => ?_)
              (fun _ _ _ => minTerm_nonneg M _)
            rw [Finset.mem_Icc] at hh₂ ⊢
            exact ⟨hh₂.1, hh₂.2.trans (Nat.sub_le M h₁)⟩
    linarith
  have hsum_in : ∑ h₁ ∈ Finset.Icc 1 M,
      ‖∑ m ∈ Finset.Icc 1 (M - h₁), e (((m + h₁ : ℕ) : ℝ) ^ 3 * θ - (m : ℝ) ^ 3 * θ)‖ ^ 2 ≤
      (M : ℝ) ^ 2 + 2 * ∑ h₁ ∈ Finset.Icc 1 M, ∑ h₂ ∈ Finset.Icc 1 M,
        minTerm M (((6 * h₁ * h₂ : ℕ) : ℝ) * θ) := by
    calc ∑ h₁ ∈ Finset.Icc 1 M,
          ‖∑ m ∈ Finset.Icc 1 (M - h₁), e (((m + h₁ : ℕ) : ℝ) ^ 3 * θ - (m : ℝ) ^ 3 * θ)‖ ^ 2
        ≤ ∑ h₁ ∈ Finset.Icc 1 M,
            ((M : ℝ) + 2 * ∑ h₂ ∈ Finset.Icc 1 M, minTerm M (((6 * h₁ * h₂ : ℕ) : ℝ) * θ)) :=
          Finset.sum_le_sum hinner
      _ = (M : ℝ) ^ 2 + 2 * ∑ h₁ ∈ Finset.Icc 1 M, ∑ h₂ ∈ Finset.Icc 1 M,
            minTerm M (((6 * h₁ * h₂ : ℕ) : ℝ) * θ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          simp [sq]
  have hM2_le_M3 : (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 3 := by
    by_cases hM0 : M = 0
    · subst hM0; simp
    · have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hM0
      nlinarith
  have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  nlinarith

lemma sum_h1_h2_minTerm_le (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (θ : ℝ), 1 ≤ M →
      ∑ h₁ ∈ Finset.Icc 1 M, ∑ h₂ ∈ Finset.Icc 1 M,
          minTerm M (((6 * h₁ * h₂ : ℕ) : ℝ) * θ) ≤
        C * (M : ℝ) ^ (2 * η) * ∑ n ∈ Finset.Icc (1 : ℕ) (6 * M ^ 2), minTerm M ((n : ℝ) * θ) := by
  obtain ⟨Cd, hCd, hdiv⟩ := card_divisors_le_rpow η hη
  refine ⟨Cd * (6 : ℝ) ^ η, by positivity, ?_⟩
  intro M θ hM
  rw [← Finset.sum_product']
  have hmap : ∀ p ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M, 6 * p.1 * p.2 ∈ Finset.Icc (1 : ℕ) (6 * M ^ 2) := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    rw [Finset.mem_Icc] at h1 h2 ⊢
    refine ⟨by nlinarith, ?_⟩
    have hmul : p.1 * p.2 ≤ M * M := Nat.mul_le_mul h1.2 h2.2
    nlinarith [sq M]
  have hfib : ∑ p ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M, minTerm M (((6 * p.1 * p.2 : ℕ) : ℝ) * θ) =
      ∑ n ∈ Finset.Icc (1 : ℕ) (6 * M ^ 2),
        (((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p => 6 * p.1 * p.2 = n)).card : ℝ) *
          minTerm M ((n : ℝ) * θ) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun n _ => ?_
    calc ∑ p ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p => 6 * p.1 * p.2 = n),
            minTerm M (((6 * p.1 * p.2 : ℕ) : ℝ) * θ)
        = ∑ _p ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p => 6 * p.1 * p.2 = n),
            minTerm M ((n : ℝ) * θ) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [(Finset.mem_filter.mp hp).2]
      _ = _ := by simp
  rw [hfib, Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  obtain ⟨hn1, hn6⟩ := Finset.mem_Icc.mp hn
  have hcard_le : ((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p => 6 * p.1 * p.2 = n)).card ≤
      n.divisors.card := by
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1)
        (((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p => 6 * p.1 * p.2 = n)) : Set (ℕ × ℕ)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      dsimp only at heq
      have h1 := Finset.mem_filter.mp hp₁
      have h2 := Finset.mem_filter.mp hp₂
      have hp1pos : 0 < p₁.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp h1.1).1).1
      have hmul : 6 * p₁.1 * p₁.2 = 6 * p₁.1 * p₂.2 := by rw [h1.2, ← h2.2, heq]
      exact Prod.ext heq (Nat.eq_of_mul_eq_mul_left (by omega : 0 < 6 * p₁.1) hmul)
    have hsub : ((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p => 6 * p.1 * p.2 = n)).image
        (fun p => p.1) ⊆ n.divisors := by
      intro d hd
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
      have heq := (Finset.mem_filter.mp hp).2
      rw [Nat.mem_divisors]
      exact ⟨⟨6 * p.2, by linarith⟩, by omega⟩
    calc ((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p => 6 * p.1 * p.2 = n)).card
        = (((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p => 6 * p.1 * p.2 = n)).image
            (fun p => p.1)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ n.divisors.card := Finset.card_le_card hsub
  have hcardR : (((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p => 6 * p.1 * p.2 = n)).card : ℝ) ≤
      Cd * (6 : ℝ) ^ η * (M : ℝ) ^ (2 * η) := by
    have h1 : (((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p => 6 * p.1 * p.2 = n)).card : ℝ) ≤
        (n.divisors.card : ℝ) := by exact_mod_cast hcard_le
    refine h1.trans ((hdiv n hn1).trans ?_)
    have hn_le : (n : ℝ) ≤ 6 * (M : ℝ) ^ 2 := by exact_mod_cast hn6
    have hrpow : (n : ℝ) ^ η ≤ (6 * (M : ℝ) ^ 2) ^ η :=
      Real.rpow_le_rpow (by positivity) hn_le hη.le
    have hprod : (6 * (M : ℝ) ^ 2) ^ η = (6 : ℝ) ^ η * (M : ℝ) ^ (2 * η) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (M : ℝ) 2,
        ← Real.rpow_mul (Nat.cast_nonneg M)]
      norm_num
    rw [hprod] at hrpow
    nlinarith [hCd]
  exact mul_le_mul_of_nonneg_right hcardR (minTerm_nonneg M _)

/-! ## Section 6: Final Weyl k = 3 minor-arc theorem -/

lemma weyl_cubic_minor_bound (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M R₀ Q : ℕ) (α : ℝ),
      2 ≤ M → 2 ≤ R₀ → R₀ ≤ M → 2 * R₀ < Q → R₀ * Q ≤ M ^ 3 →
      1 / (Q : ℝ) < α → α ≤ 1 + 1 / (Q : ℝ) →
      (∀ q ∈ Finset.Icc 1 R₀, ∀ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        |α - (a : ℝ) / (q : ℝ)| > 1 / ((q : ℝ) * (Q : ℝ))) →
      ‖F3 M α‖ ≤ C * (M : ℝ) ^ (1 + η) * (Real.log (M : ℝ) + 2) ^ (1 / 4 : ℝ) *
        (R₀ : ℝ) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨Cd, hCd, hsum_div⟩ := sum_h1_h2_minTerm_le (2 * η) (by positivity)
  set K₄ : ℝ := 10 + 16 * Cd * 500
  refine ⟨K₄ ^ (1 / 4 : ℝ), by positivity, ?_⟩
  intro M R₀ Q α hM2 hR₀2 hR₀M h2R₀Q hR₀QM3 hαlo hαhi hminor
  have hQM3 : Q ≤ M ^ 3 := le_trans (Nat.le_mul_of_pos_left Q (by omega : 0 < R₀)) hR₀QM3
  have hQ1 : 1 ≤ Q := by omega
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hR₀pos : (0 : ℝ) < (R₀ : ℝ) := by exact_mod_cast (by omega : 0 < R₀)
  obtain ⟨q, hq1, hqQ, a, hcop, happrox⟩ := dirichlet_approx α Q hQ1
  -- Show R₀ < q
  have hq_gt : R₀ < q := by
    by_contra hle
    push Not at hle
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have ha1 : 1 ≤ a := by
      by_contra ha0
      push Not at ha0
      have haR : (a : ℝ) ≤ 0 := by exact_mod_cast (show a ≤ 0 by omega)
      have hdiv0 : (a : ℝ) / (q : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg haR hqpos.le
      have hle_α : α ≤ (a : ℝ) / (q : ℝ) + 1 / ((q : ℝ) * (Q : ℝ)) := by
        linarith [(abs_le.mp happrox).2]
      have h1q : 1 / ((q : ℝ) * (Q : ℝ)) ≤ 1 / (Q : ℝ) :=
        one_div_le_one_div_of_le hQpos (by
          have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
          nlinarith)
      linarith
    have haq : a ≤ (q : ℤ) := by
      by_contra hgt
      push Not at hgt
      have ha_ge : (q : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast (show (q : ℤ) + 1 ≤ a by omega)
      have hge_α : (a : ℝ) / (q : ℝ) - 1 / ((q : ℝ) * (Q : ℝ)) ≤ α := by
        linarith [(abs_le.mp happrox).1]
      have h1 : 1 + 1 / (q : ℝ) ≤ (a : ℝ) / (q : ℝ) := by
        rw [show (1 : ℝ) + 1 / (q : ℝ) = ((q : ℝ) + 1) / (q : ℝ) by field_simp [hqpos.ne']]
        exact div_le_div_of_nonneg_right ha_ge hqpos.le
      have h2 : 1 / (q : ℝ) - 1 / ((q : ℝ) * (Q : ℝ)) ≤ 1 / (Q : ℝ) := by linarith
      have hmul := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (q : ℝ) * (Q : ℝ))
      have h3 : (1 / (q : ℝ) - 1 / ((q : ℝ) * (Q : ℝ))) * ((q : ℝ) * (Q : ℝ)) = (Q : ℝ) - 1 := by
        field_simp [hqpos.ne', hQpos.ne']
      have h4 : (1 / (Q : ℝ)) * ((q : ℝ) * (Q : ℝ)) = (q : ℝ) := by
        field_simp [hQpos.ne']
      have h5 : (q : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hle
      have h6 : 2 * (R₀ : ℝ) + 1 ≤ (Q : ℝ) := by exact_mod_cast h2R₀Q
      linarith only [hmul, h3, h4, h5, h6, hR₀pos]
    have ha_nat : a.toNat ∈ (Finset.Icc 1 q).filter (fun x => Nat.Coprime x q) := by
      rw [Finset.mem_filter, Finset.mem_Icc]
      have haeq : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (by omega)
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      unfold Nat.Coprime
      have hg : Nat.gcd a.toNat q = Int.gcd a q := by
        rw [← haeq]; rfl
      rw [hg, hcop]
    have hgt_err := hminor q (Finset.mem_Icc.mpr ⟨hq1, hle⟩) a.toNat ha_nat
    have haR : (a.toNat : ℝ) = (a : ℝ) := by
      have : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    rw [haR] at hgt_err
    linarith
  -- Pass from α to θ = 2 * α: reduce (2 * a) / q to a' / q' with q / 2 <= q' <= q
  set g2 : ℕ := Int.gcd (2 * a) q
  have hg2_pos : 0 < g2 := by
    dsimp only [g2]
    exact Nat.pos_of_ne_zero (fun h => by have := Int.gcd_eq_zero_iff.mp h; omega)
  have hg2_dvd_2 : g2 ∣ 2 := by
    have h1 : (g2 : ℤ) ∣ 2 * a := Int.gcd_dvd_left (a := 2 * a) (b := (q : ℤ))
    have h2 : (g2 : ℤ) ∣ (q : ℤ) := Int.gcd_dvd_right (a := 2 * a) (b := (q : ℤ))
    have hcop' : IsCoprime (g2 : ℤ) a := by
      have hcop_qa : IsCoprime (q : ℤ) a := by
        rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
        exact hcop
      obtain ⟨u, v, huv⟩ := hcop_qa
      obtain ⟨k, hk⟩ := h2
      exact ⟨u * k, v, by linear_combination huv - u * hk⟩
    have h3 : (g2 : ℤ) ∣ 2 := hcop'.dvd_of_dvd_mul_right h1
    exact_mod_cast h3
  have hg2_le2 : g2 ≤ 2 := Nat.le_of_dvd (by norm_num) hg2_dvd_2
  set q' : ℕ := q / g2
  set a' : ℤ := (2 * a) / (g2 : ℤ)
  have hq'_mul : g2 * q' = q :=
    Nat.mul_div_cancel' (Int.ofNat_dvd.mp (Int.gcd_dvd_right (a := 2 * a) (b := (q : ℤ))))
  have ha'_mul : (g2 : ℤ) * a' = 2 * a :=
    Int.mul_ediv_cancel' (Int.gcd_dvd_left (a := 2 * a) (b := (q : ℤ)))
  have hq'1 : 1 ≤ q' := by
    by_contra h0
    have hq'0 : q' = 0 := Nat.eq_zero_of_not_pos (fun h => h0 h)
    rw [hq'0, mul_zero] at hq'_mul; omega
  have hq'Q : q' ≤ Q := (Nat.div_le_self q g2).trans hqQ
  have hq'_lo : (R₀ : ℝ) / 2 ≤ (q' : ℝ) := by
    have h1 : q ≤ 2 * q' := by nlinarith
    have h2 : R₀ ≤ 2 * q' := by omega
    have h2R : (R₀ : ℝ) ≤ 2 * (q' : ℝ) := by exact_mod_cast h2
    linarith
  have hcop' : Int.gcd a' q' = 1 := by
    have h1 : Int.gcd ((g2 : ℤ) * a') ((g2 : ℤ) * (q' : ℤ)) = g2 * Int.gcd a' q' := by
      rw [Int.gcd_mul_left, Int.natAbs_natCast]
    have hqZ : (g2 : ℤ) * (q' : ℤ) = (q : ℤ) := by exact_mod_cast hq'_mul
    rw [ha'_mul, hqZ] at h1
    have h2 : g2 * 1 = g2 * Int.gcd a' q' := by simpa [g2] using h1
    exact (Nat.mul_left_cancel hg2_pos h2).symm
  have happrox' : |2 * α - (a' : ℝ) / (q' : ℝ)| ≤ 2 / ((q' : ℝ) * (Q : ℝ)) := by
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hq'pos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'1
    have hg2pos : (0 : ℝ) < (g2 : ℝ) := by exact_mod_cast hg2_pos
    have hfrac : (a' : ℝ) / (q' : ℝ) = 2 * ((a : ℝ) / (q : ℝ)) := by
      have haR : 2 * (a : ℝ) = (g2 : ℝ) * (a' : ℝ) := by exact_mod_cast ha'_mul.symm
      have hqR : (q : ℝ) = (g2 : ℝ) * (q' : ℝ) := by exact_mod_cast hq'_mul.symm
      rw [mul_div_assoc', haR, hqR]
      field_simp [hg2pos.ne', hq'pos.ne']
    rw [hfrac, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |α - (a : ℝ) / (q : ℝ)|
        ≤ 2 * (1 / ((q : ℝ) * (Q : ℝ))) := mul_le_mul_of_nonneg_left happrox (by norm_num)
      _ = 2 / ((q : ℝ) * (Q : ℝ)) := by ring
      _ ≤ 2 / ((q' : ℝ) * (Q : ℝ)) := by
          refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
          have hq'le : (q' : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.div_le_self q g2
          exact mul_le_mul_of_nonneg_right hq'le hQpos.le
  -- Combine Weyl 4th power bound + divisor bound + linear sum bound
  have hw4 := weyl_cubic_fourth_pow_le M (2 * α)
  rw [← F3_eq_S3] at hw4
  have hdiv := hsum_div M (2 * α) (by omega)
  have hlin := sum_minTerm_le M (6 * M ^ 2) q' Q a' (2 * α) (by omega) hq'1 hq'Q hcop' happrox'
  have hq'pos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'1
  have hlogM0 : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
  have hlogM_ge2 : (2 : ℝ) ≤ Real.log (M : ℝ) + 2 := by linarith
  have hlog_q' : Real.log (q' : ℝ) + 2 ≤ 3 * (Real.log (M : ℝ) + 2) := by
    have hq'M3 : (q' : ℝ) ≤ (M : ℝ) ^ 3 := by exact_mod_cast hq'Q.trans hQM3
    have hl : Real.log (q' : ℝ) ≤ Real.log ((M : ℝ) ^ 3) := Real.log_le_log hq'pos hq'M3
    rw [Real.log_pow] at hl
    norm_num at hl
    linarith only [hl]
  have hR₀_le_M : (R₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hR₀M
  have hq'inv : 1 / (q' : ℝ) ≤ 2 / (R₀ : ℝ) := by
    rw [div_le_div_iff₀ hq'pos hR₀pos]; linarith only [hq'_lo]
  have hq'le_M3_R₀ : (q' : ℝ) ≤ (M : ℝ) ^ 3 / (R₀ : ℝ) := by
    rw [le_div_iff₀ hR₀pos]
    have h1 : q' * R₀ ≤ M ^ 3 := by
      have : R₀ * q' ≤ R₀ * Q := Nat.mul_le_mul_left R₀ hq'Q
      linarith only [this, hR₀QM3]
    exact_mod_cast h1
  have hlin_bound : ∑ n ∈ Finset.Icc (1 : ℕ) (6 * M ^ 2), minTerm M ((n : ℝ) * (2 * α)) ≤
      500 * (M : ℝ) ^ 3 * (Real.log (M : ℝ) + 2) / (R₀ : ℝ) := by
    refine hlin.trans ?_
    have h1 : 6 * (M : ℝ) + (q' : ℝ) * (Real.log (q' : ℝ) + 2) ≤
        6 * (M : ℝ) + 3 * (q' : ℝ) * (Real.log (M : ℝ) + 2) := by
      have hm := mul_le_mul_of_nonneg_left hlog_q' hq'pos.le
      linarith only [hm]
    have h2 : (((6 * M ^ 2 : ℕ) : ℝ) / (q' : ℝ) + 1) *
        (6 * (M : ℝ) + (q' : ℝ) * (Real.log (q' : ℝ) + 2)) ≤
        (6 * (M : ℝ) ^ 2 / (q' : ℝ) + 1) * (6 * (M : ℝ) + 3 * (q' : ℝ) * (Real.log (M : ℝ) + 2)) := by
      push_cast
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    refine h2.trans ?_
    have hexpand : (6 * (M : ℝ) ^ 2 / (q' : ℝ) + 1) *
        (6 * (M : ℝ) + 3 * (q' : ℝ) * (Real.log (M : ℝ) + 2)) =
        36 * (M : ℝ) ^ 3 / (q' : ℝ) + 18 * (M : ℝ) ^ 2 * (Real.log (M : ℝ) + 2) +
          6 * (M : ℝ) + 3 * (q' : ℝ) * (Real.log (M : ℝ) + 2) := by
      field_simp [hq'pos.ne']; ring
    rw [hexpand]
    have hM3nn : 0 ≤ (M : ℝ) ^ 3 := by positivity
    have hM2nn : 0 ≤ (M : ℝ) ^ 2 := by positivity
    have hlog2pos : 0 < Real.log (M : ℝ) + 2 := by linarith only [hlogM_ge2]
    have ht1 : 36 * (M : ℝ) ^ 3 / (q' : ℝ) ≤ 72 * (M : ℝ) ^ 3 * (Real.log (M : ℝ) + 2) / (R₀ : ℝ) := by
      have ha : 36 * (M : ℝ) ^ 3 / (q' : ℝ) ≤ 72 * (M : ℝ) ^ 3 / (R₀ : ℝ) := by
        calc 36 * (M : ℝ) ^ 3 / (q' : ℝ)
            = 36 * (M : ℝ) ^ 3 * (1 / (q' : ℝ)) := by ring
          _ ≤ 36 * (M : ℝ) ^ 3 * (2 / (R₀ : ℝ)) :=
              mul_le_mul_of_nonneg_left hq'inv (by positivity)
          _ = 72 * (M : ℝ) ^ 3 / (R₀ : ℝ) := by ring
      have hb : 72 * (M : ℝ) ^ 3 / (R₀ : ℝ) ≤ 72 * (M : ℝ) ^ 3 * (Real.log (M : ℝ) + 2) / (R₀ : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hR₀pos.le
        have h1le : (1 : ℝ) ≤ Real.log (M : ℝ) + 2 := by linarith only [hlogM_ge2]
        nlinarith only [hM3nn, h1le]
      exact ha.trans hb
    have ht2 : 18 * (M : ℝ) ^ 2 * (Real.log (M : ℝ) + 2) ≤
        18 * (M : ℝ) ^ 3 * (Real.log (M : ℝ) + 2) / (R₀ : ℝ) := by
      rw [le_div_iff₀ hR₀pos]
      have hm := mul_le_mul_of_nonneg_left hR₀_le_M (by positivity : 0 ≤ 18 * (M : ℝ) ^ 2 * (Real.log (M : ℝ) + 2))
      linarith only [hm]
    have ht3 : 6 * (M : ℝ) ≤ 6 * (M : ℝ) ^ 3 * (Real.log (M : ℝ) + 2) / (R₀ : ℝ) := by
      rw [le_div_iff₀ hR₀pos]
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
      have h1 : (R₀ : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith only [hR₀_le_M, hM1, hMpos]
      have h2 : (M : ℝ) * (R₀ : ℝ) ≤ (M : ℝ) ^ 3 := by nlinarith only [h1, hMpos]
      have h3 : (1 : ℝ) ≤ Real.log (M : ℝ) + 2 := by linarith only [hlogM_ge2]
      nlinarith only [h2, h3, hM3nn]
    have ht4 : 3 * (q' : ℝ) * (Real.log (M : ℝ) + 2) ≤
        3 * (M : ℝ) ^ 3 * (Real.log (M : ℝ) + 2) / (R₀ : ℝ) := by
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq'le_M3_R₀ (by norm_num : (0 : ℝ) ≤ 3))
        hlog2pos.le
      refine h.trans_eq ?_
      ring
    have hsum_eq : 72 * (M : ℝ) ^ 3 * (Real.log (M : ℝ) + 2) / (R₀ : ℝ) +
        18 * (M : ℝ) ^ 3 * (Real.log (M : ℝ) + 2) / (R₀ : ℝ) +
        6 * (M : ℝ) ^ 3 * (Real.log (M : ℝ) + 2) / (R₀ : ℝ) +
        3 * (M : ℝ) ^ 3 * (Real.log (M : ℝ) + 2) / (R₀ : ℝ) =
        99 * ((M : ℝ) ^ 3 * (Real.log (M : ℝ) + 2) / (R₀ : ℝ)) := by ring
    have hsum_coeff : 99 * ((M : ℝ) ^ 3 * (Real.log (M : ℝ) + 2) / (R₀ : ℝ)) ≤
        500 * (M : ℝ) ^ 3 * (Real.log (M : ℝ) + 2) / (R₀ : ℝ) := by
      have hnn : 0 ≤ (M : ℝ) ^ 3 * (Real.log (M : ℝ) + 2) / (R₀ : ℝ) := by positivity
      have hm := mul_le_mul_of_nonneg_right (by norm_num : (99 : ℝ) ≤ 500) hnn
      refine hm.trans_eq (by ring)
    linarith only [ht1, ht2, ht3, ht4, hsum_eq, hsum_coeff]
  have hM4eta_ge : (1 : ℝ) ≤ (M : ℝ) ^ (4 * η) := by
    exact Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ M)) (by positivity)
  have hterm1 : 10 * (M : ℝ) ^ 3 ≤
      10 * (M : ℝ) ^ (4 + 4 * η) * (Real.log (M : ℝ) + 2) / (R₀ : ℝ) := by
    rw [le_div_iff₀ hR₀pos]
    have hpow : (M : ℝ) ^ (4 + 4 * η) = (M : ℝ) ^ 4 * (M : ℝ) ^ (4 * η) := by
      rw [Real.rpow_add hMpos, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hpow]
    have hM3R : (M : ℝ) ^ 3 * (R₀ : ℝ) ≤ (M : ℝ) ^ 4 := by
      have hm := mul_le_mul_of_nonneg_left hR₀_le_M (by positivity : 0 ≤ (M : ℝ) ^ 3)
      linarith only [hm]
    have hM4 : (M : ℝ) ^ 4 ≤ (M : ℝ) ^ 4 * (M : ℝ) ^ (4 * η) := by
      have hm := mul_le_mul_of_nonneg_left hM4eta_ge (by positivity : 0 ≤ (M : ℝ) ^ 4)
      linarith only [hm]
    have h1le : (1 : ℝ) ≤ Real.log (M : ℝ) + 2 := by linarith only [hlogM_ge2]
    have hM4eta_nn : 0 ≤ (M : ℝ) ^ 4 * (M : ℝ) ^ (4 * η) := by positivity
    have hmul := mul_le_mul_of_nonneg_left h1le hM4eta_nn
    linarith only [hM3R, hM4, hmul]
  have hterm2 : 16 * (M : ℝ) * ∑ h₁ ∈ Finset.Icc 1 M, ∑ h₂ ∈ Finset.Icc 1 M,
      minTerm M (((6 * h₁ * h₂ : ℕ) : ℝ) * (2 * α)) ≤
      16 * Cd * 500 * (M : ℝ) ^ (4 + 4 * η) * (Real.log (M : ℝ) + 2) / (R₀ : ℝ) := by
    have h1 : 16 * (M : ℝ) * ∑ h₁ ∈ Finset.Icc 1 M, ∑ h₂ ∈ Finset.Icc 1 M,
        minTerm M (((6 * h₁ * h₂ : ℕ) : ℝ) * (2 * α)) ≤
        16 * (M : ℝ) * (Cd * (M : ℝ) ^ (2 * (2 * η)) *
          (500 * (M : ℝ) ^ 3 * (Real.log (M : ℝ) + 2) / (R₀ : ℝ))) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact hdiv.trans (mul_le_mul_of_nonneg_left hlin_bound (by positivity))
    refine h1.trans_eq ?_
    have hpow : (M : ℝ) ^ (4 + 4 * η) = (M : ℝ) * (M : ℝ) ^ (2 * (2 * η)) * (M : ℝ) ^ 3 := by
      rw [show (4 + 4 * η : ℝ) = (1 : ℝ) + 2 * (2 * η) + 3 by ring,
        Real.rpow_add hMpos, Real.rpow_add hMpos, Real.rpow_one]
      norm_cast
    rw [hpow]
    ring
  have hfourth : ‖F3 M α‖ ^ 4 ≤
      K₄ * (M : ℝ) ^ (4 + 4 * η) * (Real.log (M : ℝ) + 2) / (R₀ : ℝ) := by
    calc ‖F3 M α‖ ^ 4
        ≤ 10 * (M : ℝ) ^ 3 + 16 * (M : ℝ) * ∑ h₁ ∈ Finset.Icc 1 M, ∑ h₂ ∈ Finset.Icc 1 M,
            minTerm M (((6 * h₁ * h₂ : ℕ) : ℝ) * (2 * α)) := hw4
      _ ≤ 10 * (M : ℝ) ^ (4 + 4 * η) * (Real.log (M : ℝ) + 2) / (R₀ : ℝ) +
            16 * Cd * 500 * (M : ℝ) ^ (4 + 4 * η) * (Real.log (M : ℝ) + 2) / (R₀ : ℝ) :=
          (add_le_add hterm1 hterm2)
      _ = K₄ * (M : ℝ) ^ (4 + 4 * η) * (Real.log (M : ℝ) + 2) / (R₀ : ℝ) := by
          dsimp only [K₄]; ring
  -- Take 1/4-th power of both sides
  have hfourth_rpow : (‖F3 M α‖ ^ 4) ^ (1 / 4 : ℝ) = ‖F3 M α‖ := by
    rw [← Real.rpow_natCast (‖F3 M α‖) 4, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  have hle_rpow := Real.rpow_le_rpow (by positivity) hfourth (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [hfourth_rpow] at hle_rpow
  refine hle_rpow.trans_eq ?_
  rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hMpos.le, ← Real.rpow_neg_one (R₀ : ℝ), ← Real.rpow_mul hR₀pos.le]
  have he1 : (4 + 4 * η) * (1 / 4 : ℝ) = 1 + η := by ring
  have he2 : (-1 : ℝ) * (1 / 4 : ℝ) = -(1 / 4 : ℝ) := by ring
  rw [he1, he2]

end

end Conjectures.Goldbach.SingleNCubicShiftFourGrh.WeylMinor
