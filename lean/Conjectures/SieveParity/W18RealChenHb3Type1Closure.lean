import Mathlib
-- Divisor growth adapted from Crescent12138, ArithmeticDivisorConstantsKit, Apache-2.0.

open scoped BigOperators

namespace GoldbachCircleToolkit

/-! ### Section 1: Explicit divisor-function growth `τ(n) ≤ C(δ) · n^δ` -/

private lemma real_prod_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs1 := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma real_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have hale := hle a (Finset.mem_insert_self a s)
    have hsle := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hle i (Finset.mem_insert_of_mem hi))
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hale hsle hs0 (ha0.trans hale)

private lemma real_prod_le_prod_of_subset {ι : Type*} {s t : Finset ι} (hst : s ⊆ t) (f : ι → ℝ)
    (h0 : ∀ i ∈ t, 0 ≤ f i) (h1 : ∀ i ∈ t, f i ≤ 1) :
    ∏ i ∈ t, f i ≤ ∏ i ∈ s, f i := by
  classical
  have hsplit : ∏ i ∈ t, f i = (∏ i ∈ s, f i) * (∏ i ∈ t \ s, f i) := by
    rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hst]
  rw [hsplit]
  have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => h0 i (hst hi)
  have hrem1 : ∏ i ∈ t \ s, f i ≤ 1 :=
    real_prod_le_one (t \ s) f (fun i hi => h0 i (Finset.mem_sdiff.mp hi).1)
      (fun i hi => h1 i (Finset.mem_sdiff.mp hi).1)
  nlinarith

/-- For any prime `p`, exponent `k`, and `δ > 0` with `2 ≤ p ^ δ`, we have `k + 1 ≤ (p ^ k) ^ δ`. -/
theorem prime_pow_divisor_div_rpow_le_one {p k : ℕ} {δ : ℝ} (hp : p.Prime)
    (h2 : (2 : ℝ) ≤ (p : ℝ) ^ δ) :
    ((k + 1 : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ) ^ δ ≤ 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hpk_pos : (0 : ℝ) < ((p ^ k : ℕ) : ℝ) ^ δ :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (pow_pos hp.pos k)) δ
  rw [div_le_one hpk_pos]
  have hpow : ((p ^ k : ℕ) : ℝ) ^ δ = ((p : ℝ) ^ δ) ^ k := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, mul_comm,
      Real.rpow_mul hp_pos.le, Real.rpow_natCast]
  rw [hpow]
  have h2k : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
    have hnat : ∀ m : ℕ, m + 1 ≤ 2 ^ m := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ]
        have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
        linarith
    exact_mod_cast hnat k
  exact h2k.trans (pow_le_pow_left₀ (by norm_num) h2 k)

/-- Universal per-prime-power divisor ratio bound: for every prime `p`, `k : ℕ`, and `δ > 0`,
`(k + 1) / (p ^ k) ^ δ ≤ 1 + 1 / (δ * log 2)`. -/
theorem prime_pow_divisor_div_rpow_le_const {p k : ℕ} {δ : ℝ} (hp : p.Prime) (hδ : 0 < δ) :
    ((k + 1 : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ) ^ δ ≤ 1 + 1 / (δ * Real.log 2) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogp : Real.log (2 : ℝ) ≤ Real.log (p : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
  have hden_pos : 0 < δ * Real.log 2 := mul_pos hδ hlog2
  have hpk_ge : (1 : ℝ) + (k : ℝ) * (δ * Real.log 2) ≤ ((p ^ k : ℕ) : ℝ) ^ δ := by
    have heq : ((p ^ k : ℕ) : ℝ) ^ δ = Real.exp ((k : ℝ) * δ * Real.log (p : ℝ)) := by
      rw [Nat.cast_pow, Real.rpow_def_of_pos (pow_pos hp_pos k), Real.log_pow]
      ring_nf
    rw [heq]
    have h1 := Real.add_one_le_exp ((k : ℝ) * δ * Real.log (p : ℝ))
    have h2 : (k : ℝ) * (δ * Real.log 2) ≤ (k : ℝ) * δ * Real.log (p : ℝ) := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have : (k : ℝ) * (δ * Real.log 2) = ((k : ℝ) * δ) * Real.log 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hlogp (mul_nonneg hk0 hδ.le)
    linarith
  have h1_pos : (0 : ℝ) < 1 + (k : ℝ) * (δ * Real.log 2) := by positivity
  have hpk_pos : (0 : ℝ) < ((p ^ k : ℕ) : ℝ) ^ δ := lt_of_lt_of_le h1_pos hpk_ge
  have hstep1 : ((k + 1 : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ) ^ δ ≤
      ((k + 1 : ℕ) : ℝ) / (1 + (k : ℝ) * (δ * Real.log 2)) :=
    div_le_div_of_nonneg_left (by positivity) h1_pos hpk_ge
  refine hstep1.trans ?_
  rw [div_le_iff₀ h1_pos]
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  have hmul : (1 + 1 / (δ * Real.log 2)) * (1 + (k : ℝ) * (δ * Real.log 2)) =
      1 + (k : ℝ) + (k : ℝ) * (δ * Real.log 2) + 1 / (δ * Real.log 2) := by
    field_simp [hden_pos.ne']
    ring
  rw [hmul]
  have hnonneg : (0 : ℝ) ≤ (k : ℝ) * (δ * Real.log 2) + 1 / (δ * Real.log 2) := by positivity
  linarith

/-- Explicit subpolynomial divisor bound: for every `δ > 0`, there is `C > 0` such that
`n.divisors.card ≤ C * n ^ δ` for all `n ≥ 1`. -/
theorem divisor_card_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ δ := by
  let B : ℕ := ⌈(2 : ℝ) ^ (1 / δ)⌉₊
  let S : Finset ℕ := (Finset.Icc 2 B).filter Nat.Prime
  let K : ℝ := 1 + 1 / (δ * Real.log 2)
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hK1 : 1 ≤ K := by
    dsimp only [K]
    have : 0 ≤ 1 / (δ * Real.log 2) := by positivity
    linarith
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  refine ⟨K ^ S.card, pow_pos hKpos S.card, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ δ := Real.rpow_pos_of_pos hnpos δ
  rw [← div_le_iff₀ hrpow_pos]
  have hcard : (n.divisors.card : ℝ) =
      ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by
    rw [Nat.card_divisors hn0, Nat.cast_prod]
  have hn_rpow : (n : ℝ) ^ δ =
      ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℝ) ^ δ := by
    have hfac := Nat.prod_factorization_pow_eq_self hn0
    have hprod : (n.factorization.prod fun p k => p ^ k) =
        ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      rw [Finsupp.prod, Nat.support_factorization]
    rw [hprod] at hfac
    conv_lhs => rw [← hfac]
    rw [Nat.cast_prod]
    have hprod_rpow : ∀ (t : Finset ℕ) (g : ℕ → ℝ), (∀ x ∈ t, 0 ≤ g x) →
        (∏ x ∈ t, g x) ^ δ = ∏ x ∈ t, (g x) ^ δ := by
      intro t g hg
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha,
          Real.mul_rpow (hg a (Finset.mem_insert_self a t))
            (Finset.prod_nonneg fun x hx => hg x (Finset.mem_insert_of_mem hx)),
          ih fun x hx => hg x (Finset.mem_insert_of_mem hx)]
    exact hprod_rpow _ _ (fun p _ => Nat.cast_nonneg _)
  rw [hcard, hn_rpow, ← Finset.prod_div_distrib]
  let f : ℕ → ℝ := fun p =>
    ((n.factorization p + 1 : ℕ) : ℝ) / ((p ^ n.factorization p : ℕ) : ℝ) ^ δ
  change ∏ p ∈ n.primeFactors, f p ≤ K ^ S.card
  have hf_nonneg : ∀ p ∈ n.primeFactors, 0 ≤ f p := fun p _ => by
    dsimp only [f]; positivity
  have hsplit : ∏ p ∈ n.primeFactors, f p =
      (∏ p ∈ n.primeFactors ∩ S, f p) * (∏ p ∈ n.primeFactors \ S, f p) := by
    rw [← Finset.prod_union disjoint_inf_sdiff, Finset.union_comm, Finset.sdiff_union_inter]
  rw [hsplit]
  have htail : ∏ p ∈ n.primeFactors \ S, f p ≤ 1 := by
    refine real_prod_le_one _ _ (fun p hp => hf_nonneg p (Finset.mem_sdiff.mp hp).1) fun p hp => ?_
    have hpmem : p ∈ n.primeFactors := (Finset.mem_sdiff.mp hp).1
    have hpnotS : p ∉ S := (Finset.mem_sdiff.mp hp).2
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hpmem
    have hgtB : B < p := by
      by_contra hle
      have hle' : p ≤ B := not_lt.mp hle
      exact hpnotS (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprime.two_le, hle'⟩, hprime⟩)
    have h2le : (2 : ℝ) ≤ (p : ℝ) ^ δ := by
      have h1 : (2 : ℝ) ^ (1 / δ) ≤ (B : ℝ) := Nat.le_ceil _
      have h2 : (B : ℝ) ≤ (p : ℝ) := by exact_mod_cast hgtB.le
      have h3 : (2 : ℝ) ^ (1 / δ) ≤ (p : ℝ) := h1.trans h2
      have h4 := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) h3 hδ.le
      rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hδ.ne', Real.rpow_one] at h4
    exact prime_pow_divisor_div_rpow_le_one hprime h2le
  have hhead : ∏ p ∈ n.primeFactors ∩ S, f p ≤ K ^ S.card := by
    have h1 : ∏ p ∈ n.primeFactors ∩ S, f p ≤ ∏ _p ∈ n.primeFactors ∩ S, K := by
      refine real_prod_le_prod _ _ _ (fun p hp => hf_nonneg p (Finset.mem_inter.mp hp).1) fun p hp => ?_
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1
      exact prime_pow_divisor_div_rpow_le_const hprime hδ
    rw [Finset.prod_const] at h1
    have hcard_le : (n.primeFactors ∩ S).card ≤ S.card :=
      Finset.card_le_card Finset.inter_subset_right
    exact h1.trans (pow_le_pow_right₀ hK1 hcard_le)
  have hhead_nn : 0 ≤ ∏ p ∈ n.primeFactors ∩ S, f p :=
    Finset.prod_nonneg fun p hp => hf_nonneg p (Finset.mem_inter.mp hp).1
  calc (∏ p ∈ n.primeFactors ∩ S, f p) * (∏ p ∈ n.primeFactors \ S, f p)
      ≤ (∏ p ∈ n.primeFactors ∩ S, f p) * 1 := mul_le_mul_of_nonneg_left htail hhead_nn
    _ = ∏ p ∈ n.primeFactors ∩ S, f p := mul_one _
    _ ≤ K ^ S.card := hhead

/-- Power version of the subpolynomial divisor bound: for every `m ≥ 1` and `δ > 0`,
there exists `C > 0` with `n.divisors.card ^ m ≤ C * n ^ δ` for all `n ≥ 1`. -/
theorem divisor_card_pow_le_rpow {m : ℕ} {δ : ℝ} (hm : 1 ≤ m) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ^ m ≤ C * (n : ℝ) ^ δ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  obtain ⟨C₀, hC₀, hbd⟩ := divisor_card_le_rpow (div_pos hδ hm_pos)
  refine ⟨C₀ ^ m, pow_pos hC₀ m, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) (hbd n hn) m
  have hrpow_pow : ((n : ℝ) ^ (δ / (m : ℝ))) ^ m = (n : ℝ) ^ δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, div_mul_cancel₀ δ hm_pos.ne']
  rw [mul_pow, hrpow_pow] at h1
  exact h1


end GoldbachCircleToolkit

namespace SieveParityDraft.W18
open Finset GoldbachCircleToolkit

lemma abs_mu (n : ℕ) : |(ArithmeticFunction.moebius n:ℝ)|≤1 := by
  by_cases h : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    push_cast
    rw [abs_pow,abs_neg,abs_one,one_pow]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
    norm_num

lemma abs_lambda (n : ℕ) : |(ArithmeticFunction.liouville n:ℝ)|≤1 := by
  by_cases h : n=0
  · simp [h]
  · rw [ArithmeticFunction.liouville_apply (n:=n) h]
    push_cast
    rw [abs_pow,abs_neg,abs_one,one_pow]

theorem absolute_bound (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ H : ℕ,1≤H → ∀ z D : ℝ,1≤z → z≤(H:ℝ) →
      ∀ c : ℕ → ℝ,(∀ r : ℕ,1≤r → |c r|≤(H:ℝ)^(ε/4)) →
      |∑ n∈Icc 1 ⌊z⌋₊,
        (ArithmeticFunction.moebius n:ℝ)*Real.log n*
          (∑ r∈(Icc 1 ⌊D⌋₊).filter (fun r => r∣H-n),c r)*
            (ArithmeticFunction.liouville (H-n):ℝ)| ≤
        C*(H:ℝ)^(1/2+ε)*z := by
  classical
  obtain ⟨C,hC,hτ⟩ := divisor_card_le_rpow (show (0:ℝ)<ε/4 by positivity)
  refine ⟨2*C,by positivity,?_⟩
  intro H hH z D hz hzH c hc
  have hH1 : (1:ℝ)≤H := by exact_mod_cast hH
  have hHpos : (0:ℝ)<H := by linarith
  have hz0 : 0≤z := by linarith
  have hcap : ∀ n∈Icc 1 ⌊z⌋₊,
      |(ArithmeticFunction.moebius n:ℝ)*Real.log n*
          (∑ r∈(Icc 1 ⌊D⌋₊).filter (fun r => r∣H-n),c r)*
            (ArithmeticFunction.liouville (H-n):ℝ)| ≤
      (2*C)*(H:ℝ)^(1/2+ε) := by
    intro n hn
    have hn1 : 1≤n := (mem_Icc.mp hn).1
    have hnf : (n:ℝ)≤(⌊z⌋₊:ℝ) := by exact_mod_cast (mem_Icc.mp hn).2
    have hnz : (n:ℝ)≤z := hnf.trans (Nat.floor_le hz0)
    have hnH : n≤H := by exact_mod_cast hnz.trans hzH
    have hnR : (1:ℝ)≤n := by exact_mod_cast hn1
    have hln : 0≤Real.log (n:ℝ) := Real.log_nonneg hnR
    by_cases hm : H-n=0
    · simp [hm]
      positivity
    · let S := (Icc 1 ⌊D⌋₊).filter (fun r => r∣H-n)
      have hs : S⊆(H-n).divisors := by
        intro r hr
        exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hr).2,hm⟩
      have hτH : ((H-n).divisors.card:ℝ)≤C*(H:ℝ)^(ε/4) := by
        calc
          ((H-n).divisors.card:ℝ)≤C*((H-n:ℕ):ℝ)^(ε/4) := hτ (H-n) (by omega)
          _≤C*(H:ℝ)^(ε/4) := by
            gcongr
            exact_mod_cast Nat.sub_le H n
      have hw : |∑ r∈S,c r|≤C*(H:ℝ)^(ε/2) := by
        calc
          |∑ r∈S,c r|≤∑ r∈S,|c r| := Finset.abs_sum_le_sum_abs _ _
          _≤∑ _r∈S,(H:ℝ)^(ε/4) := by
            apply sum_le_sum
            intro r hr
            exact hc r (mem_Icc.mp (mem_filter.mp hr).1).1
          _=(S.card:ℝ)*(H:ℝ)^(ε/4) := by simp
          _≤((H-n).divisors.card:ℝ)*(H:ℝ)^(ε/4) := by
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hs) (by positivity)
          _≤(C*(H:ℝ)^(ε/4))*(H:ℝ)^(ε/4) := by gcongr
          _=C*(H:ℝ)^(ε/2) := by
            rw [mul_assoc,← Real.rpow_add hHpos]
            congr 1
            ring
      have hlog : Real.log (n:ℝ)≤2*(H:ℝ)^(1/2:ℝ) := by
        calc
          Real.log (n:ℝ)≤Real.log (H:ℝ) := Real.log_le_log (by linarith) (by exact_mod_cast hnH)
          _≤2*(H:ℝ)^(1/2:ℝ) := by
            have h := Real.log_le_rpow_div hHpos.le (show (0:ℝ)<1/2 by norm_num)
            linarith
      rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hln]
      calc
        |(ArithmeticFunction.moebius n:ℝ)| * Real.log n*
            |∑ r∈S,c r| * |(ArithmeticFunction.liouville (H-n):ℝ)|
          ≤1*(2*(H:ℝ)^(1/2:ℝ))*(C*(H:ℝ)^(ε/2))*1 := by
            gcongr
            · exact abs_mu n
            · exact abs_lambda (H-n)
        _=(2*C)*(H:ℝ)^(1/2+ε/2) := by rw [Real.rpow_add hHpos]; ring
        _≤(2*C)*(H:ℝ)^(1/2+ε) := by
          gcongr
          linarith
  calc
    |∑ n∈Icc 1 ⌊z⌋₊,
        (ArithmeticFunction.moebius n:ℝ)*Real.log n*
          (∑ r∈(Icc 1 ⌊D⌋₊).filter (fun r => r∣H-n),c r)*
            (ArithmeticFunction.liouville (H-n):ℝ)|
      ≤∑ n∈Icc 1 ⌊z⌋₊,
        |(ArithmeticFunction.moebius n:ℝ)*Real.log n*
          (∑ r∈(Icc 1 ⌊D⌋₊).filter (fun r => r∣H-n),c r)*
            (ArithmeticFunction.liouville (H-n):ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _≤∑ _n∈Icc 1 ⌊z⌋₊,(2*C)*(H:ℝ)^(1/2+ε) := sum_le_sum hcap
    _=(⌊z⌋₊:ℝ)*((2*C)*(H:ℝ)^(1/2+ε)) := by simp
    _≤z*((2*C)*(H:ℝ)^(1/2+ε)) := by gcongr; exact Nat.floor_le hz0
    _=(2*C)*(H:ℝ)^(1/2+ε)*z := by ring

end SieveParityDraft.W18

theorem Conjectures.SieveParity.W18RealChenHb3Type1Closure : (letI := Classical.propDecidable; (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) → ∀ (θ ε : ℝ), 0 < θ → θ < 1 → 0 < ε → ∃ C H0 : ℝ, 0 < C ∧ Real.exp 2 ≤ H0 ∧ ∀ (H : ℕ) (z D : ℝ) (c : ℕ → ℝ), Even H → H0 ≤ (H : ℝ) → 1 ≤ z → z ≤ (H : ℝ) ^ (1 / 3 : ℝ) → 1 ≤ D → D ≤ (H : ℝ) ^ θ → (∀ r : ℕ, 1 ≤ r → |c r| ≤ (H : ℝ) ^ (ε / 4)) → let W (m : ℕ) : ℝ := ∑ r ∈ (Finset.Icc 1 ⌊D⌋₊).filter (fun r => r ∣ m), c r; |∑ n ∈ Finset.Icc 1 ⌊z⌋₊, (ArithmeticFunction.moebius n : ℝ) * Real.log (n : ℝ) * W (H - n) * (ArithmeticFunction.liouville (H - n) : ℝ)| ≤ C * (H : ℝ) ^ (1 / 2 + ε) * (z + Real.sqrt D)) := by
  classical
  intro _hGRH θ ε _hθ _hθ1 hε
  obtain ⟨C,hC,hbound⟩ := SieveParityDraft.W18.absolute_bound ε hε
  refine ⟨C,Real.exp 2,hC,le_rfl,?_⟩
  intro H z D c _hEven hH hz hzcap _hD _hDcap hc W
  have hH1 : (1:ℝ)≤H := (Real.one_le_exp (by norm_num : (0:ℝ)≤2)).trans hH
  have hzH : z≤(H:ℝ) := by
    calc
      z≤(H:ℝ)^(1/3:ℝ) := hzcap
      _≤(H:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num)
      _=(H:ℝ) := Real.rpow_one _
  have h := hbound H (by exact_mod_cast hH1) z D hz hzH c hc
  have hrhs : C*(H:ℝ)^(1/2+ε)*z≤C*(H:ℝ)^(1/2+ε)*(z+Real.sqrt D) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact le_add_of_nonneg_right (Real.sqrt_nonneg D)
  apply le_trans ?_ hrhs
  dsimp only [W]
  convert h using 1 <;> congr!

