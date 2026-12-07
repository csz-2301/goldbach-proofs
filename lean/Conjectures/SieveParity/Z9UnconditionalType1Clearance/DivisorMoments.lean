import Mathlib

/-!
Elementary divisor, totient, Landrat divisor-root splitting, and box-averaged
shifted-divisor moment bounds for `Z9UnconditionalType1Clearance`.
-/

namespace Z9DivisorMoments

open Real
open scoped BigOperators

lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfgt : ∀ i ∈ t, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hga (ih hft hfgt) (Finset.prod_nonneg hft) (hfa.trans hga)

def tau (n : ℕ) : ℕ := (Nat.divisors n).card

lemma tau_zero : tau 0 = 0 := by
  simp [tau]

lemma tau_one : tau 1 = 1 := by
  simp [tau]

lemma tau_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ tau n := by
  unfold tau
  have h1 : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩
  exact Finset.card_pos.mpr ⟨1, h1⟩

lemma tau_le_of_dvd {a b : ℕ} (hab : a ∣ b) (hb : b ≠ 0) : tau a ≤ tau b := by
  unfold tau
  apply Finset.card_le_card
  intro d hd
  rw [Nat.mem_divisors] at hd ⊢
  exact ⟨dvd_trans hd.1 hab, hb⟩

lemma tau_mul_le (a b : ℕ) : tau (a * b) ≤ tau a * tau b := by
  by_cases ha : a = 0
  · subst ha; simp [tau]
  by_cases hb : b = 0
  · subst hb; simp [tau]
  unfold tau
  rw [← Finset.card_product]
  have hsub : (a * b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun p : ℕ × ℕ => p.1 * p.2) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    rcases Nat.dvd_mul.mp hd.1 with ⟨d₁, d₂, hd₁, hd₂, rfl⟩
    rw [Finset.mem_image]
    refine ⟨(d₁, d₂), Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd₁, ha⟩,
      Nat.mem_divisors.mpr ⟨hd₂, hb⟩⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

lemma tau_prime_pow (p e : ℕ) (hp : Nat.Prime p) : tau (p ^ e) = e + 1 := by
  unfold tau
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

lemma tau_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) : tau (a * b) = tau a * tau b := by
  unfold tau
  exact h.card_divisors_mul

lemma tau_list_prod_le (L : List ℕ) : tau L.prod ≤ (L.map tau).prod := by
  induction L with
  | nil => simp [tau]
  | cons x xs ih =>
    simp only [List.prod_cons, List.map_cons]
    exact (tau_mul_le x xs.prod).trans (Nat.mul_le_mul_left (tau x) ih)

lemma nat_add_one_le_two_pow (e : ℕ) : e + 1 ≤ 2 ^ e := by
  induction e with
  | zero => simp
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega

lemma tau_eq_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    tau n = ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : n = 1
    · subst h1; simp [tau]
    · have hgt : 1 < n := by omega
      let p := n.minFac
      have hp : Nat.Prime p := Nat.minFac_prime (by omega)
      have hpdvd : p ∣ n := Nat.minFac_dvd n
      let e := n.factorization p
      have he_pos : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp hn hpdvd
      have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
      let m := n / p ^ e
      have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
      have hnm : n = p ^ e * m := (Nat.mul_div_cancel' hpe_dvd).symm
      have hm_ne : m ≠ 0 := by intro h0; rw [h0, mul_zero] at hnm; exact hn hnm
      have hm_lt : m < n := by
        have hpe_gt : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
        have hm_pos : 0 < m := Nat.pos_of_ne_zero hm_ne
        nlinarith
      have hnotdvd : ¬ p ∣ m := by
        intro hpm
        have hpe1 : p ^ (e + 1) ∣ n := by
          rcases hpm with ⟨k, hk⟩
          refine ⟨k, ?_⟩
          rw [hnm, hk]; ring
        have hle := Nat.Prime.pow_dvd_iff_le_factorization hp hn |>.mp hpe1
        omega
      have hcop : Nat.Coprime (p ^ e) m := (hp.coprime_iff_not_dvd.mpr hnotdvd).pow_left e
      have hpf_m : p ∉ m.primeFactors := by
        rw [Nat.mem_primeFactors]; intro h; exact hnotdvd h.2.1
      have hpf_eq : n.primeFactors = insert p m.primeFactors := by
        rw [hnm, Nat.primeFactors_mul (pow_ne_zero e hp.ne_zero) hm_ne,
          Nat.primeFactors_pow p (by omega), hp.primeFactors]
        ext q; simp
      have hfac_m : ∀ q ∈ m.primeFactors, n.factorization q = m.factorization q := by
        intro q hq
        have hqp : q ≠ p := fun h => hpf_m (h ▸ hq)
        rw [hnm, Nat.factorization_mul (pow_ne_zero e hp.ne_zero) hm_ne]
        simp [hp.factorization_pow, hqp]
      rw [hnm, tau_mul_coprime hcop, tau_prime_pow p e hp, ih m hm_lt hm_ne, ← hnm,
        hpf_eq, Finset.prod_insert hpf_m]
      congr 1
      exact Finset.prod_congr rfl (fun q hq => by rw [hfac_m q hq])

lemma nat_eq_prod_primeFactors_pow {n : ℕ} (hn : n ≠ 0) :
    (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : n = 1
    · subst h1; simp
    · let p := n.minFac
      have hp : Nat.Prime p := Nat.minFac_prime (by omega)
      have hpdvd : p ∣ n := Nat.minFac_dvd n
      let e := n.factorization p
      have he_pos : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp hn hpdvd
      have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
      let m := n / p ^ e
      have hnm : n = p ^ e * m := (Nat.mul_div_cancel' hpe_dvd).symm
      have hm_ne : m ≠ 0 := by intro h0; rw [h0, mul_zero] at hnm; exact hn hnm
      have hm_lt : m < n := by
        have hpe_gt : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
        have hm_pos : 0 < m := Nat.pos_of_ne_zero hm_ne
        nlinarith
      have hnotdvd : ¬ p ∣ m := by
        intro hpm
        have hpe1 : p ^ (e + 1) ∣ n := by
          rcases hpm with ⟨k, hk⟩
          refine ⟨k, ?_⟩
          rw [hnm, hk]; ring
        have hle := (Nat.Prime.pow_dvd_iff_le_factorization hp hn).mp hpe1
        omega
      have hpf_m : p ∉ m.primeFactors := by
        rw [Nat.mem_primeFactors]; intro h; exact hnotdvd h.2.1
      have hpf_eq : n.primeFactors = insert p m.primeFactors := by
        rw [hnm, Nat.primeFactors_mul (pow_ne_zero e hp.ne_zero) hm_ne,
          Nat.primeFactors_pow p (by omega), hp.primeFactors]
        ext q; simp
      have hfac_m : ∀ q ∈ m.primeFactors, n.factorization q = m.factorization q := by
        intro q hq
        have hqp : q ≠ p := fun h => hpf_m (h ▸ hq)
        rw [hnm, Nat.factorization_mul (pow_ne_zero e hp.ne_zero) hm_ne]
        simp [hp.factorization_pow, hqp]
      have hcast_nm : (n : ℝ) = (p : ℝ) ^ e * (m : ℝ) := by
        have h0 : ((p ^ e * m : ℕ) : ℝ) = (p : ℝ) ^ e * (m : ℝ) := by push_cast; rfl
        rw [← h0, ← hnm]
      rw [hcast_nm, ih m hm_lt hm_ne, hpf_eq, Finset.prod_insert hpf_m]
      congr 1
      exact Finset.prod_congr rfl (fun q hq => by rw [hfac_m q hq])

lemma finset_prod_rpow_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) (y : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ y = ∏ i ∈ s, (f i) ^ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Real.mul_rpow hfa (Finset.prod_nonneg hft), ih hft]

lemma tau_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (tau n : ℝ) ≤ C * (n : ℝ) ^ ε := by
  let P₀ : ℕ := ⌈(2 : ℝ) ^ (1 / ε)⌉₊ + 2
  let M₀ : ℝ := max 1 (2 / (ε * Real.log 2))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM₀_ge1 : 1 ≤ M₀ := le_max_left _ _
  have hM₀_pos : 0 < M₀ := by linarith
  refine ⟨M₀ ^ P₀, pow_pos hM₀_pos P₀, ?_⟩
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [le_iff_lt_or_eq] at hn
  have hdiv_eq : (tau n : ℝ) / (n : ℝ) ^ ε =
      ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) / ((p : ℝ) ^ (ε * (n.factorization p : ℝ))) := by
    have htau : (tau n : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by
      rw [tau_eq_prod_primeFactors hn0, Nat.cast_prod]
    have hnrpow : (n : ℝ) ^ ε = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (ε * (n.factorization p : ℝ)) := by
      rw [nat_eq_prod_primeFactors_pow hn0, finset_prod_rpow_real _ _ _ (fun p _ => by positivity)]
      refine Finset.prod_congr rfl (fun p hp => ?_)
      have hpp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
      rw [← Real.rpow_natCast (p : ℝ) (n.factorization p), ← Real.rpow_mul hpp.le, mul_comm]
    rw [htau, hnrpow, Finset.prod_div_distrib]
  have hterm_le : ∀ p ∈ n.primeFactors,
      ((n.factorization p + 1 : ℕ) : ℝ) / ((p : ℝ) ^ (ε * (n.factorization p : ℝ))) ≤
        if p < P₀ then M₀ else 1 := by
    intro p hp
    have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have he1 : 1 ≤ n.factorization p :=
      Nat.Prime.factorization_pos_of_dvd hpr hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    have hpp : (0 : ℝ) < (p : ℝ) := by linarith
    split_ifs with hlt
    · have hexp_ge : ε * Real.log 2 * (n.factorization p : ℝ) ≤
          (p : ℝ) ^ (ε * (n.factorization p : ℝ)) := by
        have h1 : (2 : ℝ) ^ (ε * (n.factorization p : ℝ)) ≤ (p : ℝ) ^ (ε * (n.factorization p : ℝ)) :=
          Real.rpow_le_rpow (by norm_num) hp2 (by positivity)
        have h2 : (2 : ℝ) ^ (ε * (n.factorization p : ℝ)) =
            Real.exp (ε * Real.log 2 * (n.factorization p : ℝ)) := by
          rw [Real.rpow_def_of_pos (by norm_num)]; ring_nf
        have h3 := Real.add_one_le_exp (ε * Real.log 2 * (n.factorization p : ℝ))
        linarith
      have hnum : ((n.factorization p + 1 : ℕ) : ℝ) ≤ 2 * (n.factorization p : ℝ) := by
        have : (1 : ℝ) ≤ (n.factorization p : ℝ) := by exact_mod_cast he1
        push_cast; linarith
      have hden_pos : 0 < (p : ℝ) ^ (ε * (n.factorization p : ℝ)) := by positivity
      calc
        ((n.factorization p + 1 : ℕ) : ℝ) / ((p : ℝ) ^ (ε * (n.factorization p : ℝ)))
          ≤ (2 * (n.factorization p : ℝ)) / (ε * Real.log 2 * (n.factorization p : ℝ)) :=
            div_le_div₀ (by positivity) hnum (by positivity) hexp_ge
        _ = 2 / (ε * Real.log 2) := by
            have hepos : (n.factorization p : ℝ) ≠ 0 := by positivity
            field_simp [hepos]
        _ ≤ M₀ := le_max_right _ _
    · have hp_ge : (2 : ℝ) ^ (1 / ε) ≤ (p : ℝ) := by
        have h1 : P₀ ≤ p := not_lt.mp hlt
        have h2 : (2 : ℝ) ^ (1 / ε) ≤ (⌈(2 : ℝ) ^ (1 / ε)⌉₊ : ℝ) := Nat.le_ceil _
        have h3 : (⌈(2 : ℝ) ^ (1 / ε)⌉₊ : ℝ) ≤ (P₀ : ℝ) := by dsimp [P₀]; push_cast; linarith
        have h4 : (P₀ : ℝ) ≤ (p : ℝ) := by exact_mod_cast h1
        linarith
      have hpε : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
        have h1 := Real.rpow_le_rpow (by positivity) hp_ge hε.le
        rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one] at h1
        exact h1
      have hpe : ((n.factorization p + 1 : ℕ) : ℝ) ≤ (p : ℝ) ^ (ε * (n.factorization p : ℝ)) := by
        have h1 : ((n.factorization p + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n.factorization p) := by
          exact_mod_cast nat_add_one_le_two_pow (n.factorization p)
        have h2 : (2 : ℝ) ^ (n.factorization p) ≤ ((p : ℝ) ^ ε) ^ (n.factorization p) :=
          pow_le_pow_left₀ (by norm_num) hpε _
        rw [← Real.rpow_natCast ((p : ℝ) ^ ε) _, ← Real.rpow_mul hpp.le] at h2
        exact h1.trans h2
      exact (div_le_one (by positivity)).mpr hpe
  rw [← div_le_iff₀ (by positivity : 0 < (n : ℝ) ^ ε), hdiv_eq]
  have hprod_le :
      (∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) / ((p : ℝ) ^ (ε * (n.factorization p : ℝ)))) ≤
        ∏ p ∈ n.primeFactors, (if p < P₀ then M₀ else 1) := by
    apply finset_prod_le_prod_real
    · intro p _; positivity
    · exact hterm_le
  have hprod_small : (∏ p ∈ n.primeFactors, (if p < P₀ then M₀ else 1)) ≤ M₀ ^ P₀ := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have hsub : n.primeFactors.filter (fun p => p < P₀) ⊆ Finset.range P₀ := by
      intro p hp
      rw [Finset.mem_range]
      exact (Finset.mem_filter.mp hp).2
    have hcard : (n.primeFactors.filter (fun p => p < P₀)).card ≤ P₀ := by
      simpa using Finset.card_le_card hsub
    exact pow_le_pow_right₀ hM₀_ge1 hcard
  exact hprod_le.trans hprod_small

lemma totient_div_eq_prod {n : ℕ} (hn : n ≠ 0) :
    (Nat.totient n : ℝ) / (n : ℝ) = ∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hprod_tot : (Nat.totient n : ℝ) * (∏ p ∈ n.primeFactors, (p : ℝ)) =
      (n : ℝ) * (∏ p ∈ n.primeFactors, ((p : ℝ) - 1)) := by
    have hnat := Nat.totient_mul_prod_primeFactors n
    have hcast : ((n.totient * ∏ p ∈ n.primeFactors, p : ℕ) : ℝ) =
        ((n * ∏ p ∈ n.primeFactors, (p - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast
    rw [hcast]
    congr 1
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
    rw [Nat.cast_sub hp1, Nat.cast_one]
  have hp_pos : (0 : ℝ) < ∏ p ∈ n.primeFactors, (p : ℝ) :=
    Finset.prod_pos (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)
  have hfac : ∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) =
      (∏ p ∈ n.primeFactors, ((p : ℝ) - 1)) / (∏ p ∈ n.primeFactors, (p : ℝ)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    field_simp [hp_ne]
  rw [hfac, div_eq_div_iff hn_pos.ne' hp_pos.ne']
  linarith

lemma totient_mul_ge (a b : ℕ) : Nat.totient a * Nat.totient b ≤ Nat.totient (a * b) := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ha
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hb
  have hreal : (Nat.totient a : ℝ) * (Nat.totient b : ℝ) ≤ (Nat.totient (a * b) : ℝ) := by
    have hdiv : ((Nat.totient a : ℝ) / (a : ℝ)) * ((Nat.totient b : ℝ) / (b : ℝ)) ≤
        (Nat.totient (a * b) : ℝ) / ((a * b : ℕ) : ℝ) := by
      rw [totient_div_eq_prod ha, totient_div_eq_prod hb, totient_div_eq_prod hab,
        Nat.primeFactors_mul ha hb]
      rw [← Finset.prod_union_inter]
      have hle1 : ∏ p ∈ a.primeFactors ∩ b.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) ≤ 1 := by
        conv_rhs => rw [← Finset.prod_const_one (s := a.primeFactors ∩ b.primeFactors)]
        apply finset_prod_le_prod_real
        · intro p hp
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).two_le
          have : (1 : ℝ) / (p : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          linarith
        · intro p hp
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).two_le
          have : (0 : ℝ) ≤ (1 : ℝ) / (p : ℝ) := by positivity
          linarith
      have hnn : 0 ≤ ∏ p ∈ a.primeFactors ∪ b.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := by
        apply Finset.prod_nonneg
        intro p hp
        have hpr : Nat.Prime p := by
          rcases Finset.mem_union.mp hp with h | h
          · exact Nat.prime_of_mem_primeFactors h
          · exact Nat.prime_of_mem_primeFactors h
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
        have : (1 : ℝ) / (p : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        linarith
      nlinarith
    rw [div_mul_div_comm, Nat.cast_mul, div_le_div_iff_of_pos_right (mul_pos ha_pos hb_pos)] at hdiv
    exact hdiv
  exact_mod_cast hreal

lemma sorted_ge_add (L : List ℕ) (hsort : L.Pairwise (· < ·)) :
    ∀ (b : ℕ), (∀ p ∈ L, b ≤ p) → ∀ i (hi : i < L.length), i + b ≤ L[i] := by
  induction L with
  | nil => intro _ _ i hi; simp at hi
  | cons x xs ih =>
    rw [List.pairwise_cons] at hsort
    intro b hgeb i hi
    cases i with
    | zero =>
      simp only [Nat.zero_add, List.getElem_cons_zero]
      exact hgeb x (by simp)
    | succ j =>
      simp only [List.getElem_cons_succ]
      simp only [List.length_cons] at hi
      have hj : j < xs.length := by omega
      have hxb : b ≤ x := hgeb x (by simp)
      have hxs : ∀ p ∈ xs, b + 1 ≤ p := fun p hp => by
        have hlt : x < p := hsort.1 p hp
        omega
      have hrec := ih hsort.2 (b + 1) hxs j hj
      omega

lemma sorted_primes_ge (L : List ℕ) (hsort : L.Pairwise (· < ·)) (hge2 : ∀ p ∈ L, 2 ≤ p) :
    ∀ i (hi : i < L.length), i + 2 ≤ L[i] :=
  sorted_ge_add L hsort 2 hge2

lemma list_map_prod_eq_fin_prod {α : Type*} (L : List α) (f : α → ℝ) :
    (L.map f).prod = ∏ i : Fin L.length, f L[i.1] := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, Fin.prod_univ_succ,
      Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, ih]

lemma finset_prod_eq_list_map_prod {α : Type*} [DecidableEq α] (L : List α) (hnd : L.Nodup) (f : α → ℝ) :
    ∏ x ∈ L.toFinset, f x = (L.map f).prod := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have hnot : x ∉ xs.toFinset := by simpa using hnd.1
    simp only [List.toFinset_cons, Finset.prod_insert hnot, List.map_cons, List.prod_cons, ih hnd.2]

lemma div_totient_le_log {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / (Nat.totient n : ℝ) ≤ 1 + 2 * Real.log (n : ℝ) := by
  have hn0 : n ≠ 0 := by omega
  have htot_pos : (0 : ℝ) < (Nat.totient n : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn0)
  have hprod_tot : (Nat.totient n : ℝ) * (∏ p ∈ n.primeFactors, (p : ℝ)) =
      (n : ℝ) * (∏ p ∈ n.primeFactors, ((p : ℝ) - 1)) := by
    have hnat := Nat.totient_mul_prod_primeFactors n
    have hcast : ((n.totient * ∏ p ∈ n.primeFactors, p : ℕ) : ℝ) =
        ((n * ∏ p ∈ n.primeFactors, (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast
    rw [hcast]
    congr 1
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
    rw [Nat.cast_sub hp1, Nat.cast_one]
  have hden_pos : (0 : ℝ) < ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    refine Finset.prod_pos (fun p hp => ?_)
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith
  have hratio : (n : ℝ) / (Nat.totient n : ℝ) =
      ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
    rw [Finset.prod_div_distrib, div_eq_div_iff htot_pos.ne' hden_pos.ne']
    linarith
  let L : List ℕ := n.primeFactors.sort (· ≤ ·)
  have hL_nodup : L.Nodup := Finset.sort_nodup _ _
  have hL_sorted_le : L.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hL_sorted : L.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hL_sorted_le ⊢
    intro i j hi hj hij
    have hle := hL_sorted_le i j hi hj hij
    have hne : L[i] ≠ L[j] := fun heq => by
      have hidx := (List.Nodup.getElem_inj_iff hL_nodup).mp heq
      omega
    omega
  have hL_mem : ∀ p, p ∈ L ↔ p ∈ n.primeFactors := fun p => Finset.mem_sort _
  have hL_ge2 : ∀ p ∈ L, 2 ≤ p := fun p hp => (Nat.prime_of_mem_primeFactors ((hL_mem p).mp hp)).two_le
  have hprod_eq : ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) =
      ∏ i : Fin L.length, ((L[i.1] : ℝ) / ((L[i.1] : ℝ) - 1)) := by
    have htofin : L.toFinset = n.primeFactors := by
      ext p; simp [L]
    conv_lhs => rw [← htofin]
    rw [finset_prod_eq_list_map_prod L hL_nodup, list_map_prod_eq_fin_prod]
  have hprod_le_card :
      ∏ i : Fin L.length, ((L[i.1] : ℝ) / ((L[i.1] : ℝ) - 1)) ≤ (L.length : ℝ) + 1 := by
    have hterm : ∀ i : Fin L.length,
        ((L[i.1] : ℝ) / ((L[i.1] : ℝ) - 1)) ≤ ((i.1 + 2 : ℕ) : ℝ) / ((i.1 + 1 : ℕ) : ℝ) := by
      intro i
      have hge := sorted_primes_ge L hL_sorted hL_ge2 i.1 i.2
      have hge_r : ((i.1 + 2 : ℕ) : ℝ) ≤ (L[i.1] : ℝ) := by exact_mod_cast hge
      have h1 : (0 : ℝ) < (L[i.1] : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (L[i.1] : ℝ) := by exact_mod_cast hL_ge2 _ (List.getElem_mem i.2)
        linarith
      have h2 : (0 : ℝ) < ((i.1 + 1 : ℕ) : ℝ) := by positivity
      rw [div_le_div_iff₀ h1 h2]
      push_cast at hge_r ⊢
      nlinarith
    have htele : ∀ m : ℕ, ∏ i : Fin m, (((i.1 + 2 : ℕ) : ℝ) / ((i.1 + 1 : ℕ) : ℝ)) = (m : ℝ) + 1 := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih]
        push_cast
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hk1]
        ring
    calc
      ∏ i : Fin L.length, ((L[i.1] : ℝ) / ((L[i.1] : ℝ) - 1))
        ≤ ∏ i : Fin L.length, (((i.1 + 2 : ℕ) : ℝ) / ((i.1 + 1 : ℕ) : ℝ)) := by
          apply finset_prod_le_prod_real
          · intro i _
            have : (2 : ℝ) ≤ (L[i.1] : ℝ) := by exact_mod_cast hL_ge2 _ (List.getElem_mem i.2)
            exact div_nonneg (by linarith) (by linarith)
          · intro i _; exact hterm i
      _ = (L.length : ℝ) + 1 := htele L.length
  have hcard_le : (L.length : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    have h2pow : (2 : ℕ) ^ L.length ≤ n := by
      have h1 : (2 : ℕ) ^ L.length ≤ ∏ p ∈ n.primeFactors, p := by
        have hlen : L.length = n.primeFactors.card := Finset.length_sort _
        rw [hlen, ← Finset.prod_const]
        exact Finset.prod_le_prod' (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      have h2 : (∏ p ∈ n.primeFactors, p) ∣ n := Nat.prod_primeFactors_dvd n
      exact h1.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h2)
    have h2pow_r : ((2 : ℝ) ^ L.length) ≤ (n : ℝ) := by exact_mod_cast h2pow
    have hlog := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) L.length) h2pow_r
    rw [Real.log_pow] at hlog
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith [Nat.cast_nonneg (α := ℝ) L.length]
  rw [hratio, hprod_eq]
  linarith

lemma sum_inv_le_one_add_log (M : ℕ) (hM : 1 ≤ M) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (M : ℝ) := by
  induction M with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; simp
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hsplit, Finset.sum_insert hnotmem]
      have hih := ih hm1
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hlog_step : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hpos : 0 < (m : ℝ) / ((m + 1 : ℕ) : ℝ) := div_pos hmpos hm1pos
        have hle := Real.log_le_sub_one_of_pos hpos
        rw [Real.log_div hmpos.ne' hm1pos.ne'] at hle
        have hdiff : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp; ring
        linarith
      linarith

lemma sum_tau_pow_div_le (m X : ℕ) (hX : 1 ≤ X) :
    ∑ r ∈ Finset.Icc 1 X, ((tau r : ℝ) ^ m) / (r : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ (2 ^ m) := by
  induction m with
  | zero =>
    simp only [pow_zero, pow_one]
    exact sum_inv_le_one_add_log X hX
  | succ k ih =>
    have hstep :
        ∑ r ∈ Finset.Icc 1 X, ((tau r : ℝ) ^ (k + 1)) / (r : ℝ) ≤
          (∑ d ∈ Finset.Icc 1 X, ((tau d : ℝ) ^ k) / (d : ℝ)) ^ 2 := by
      have hexp :
          ∑ r ∈ Finset.Icc 1 X, ((tau r : ℝ) ^ (k + 1)) / (r : ℝ) ≤
            ∑ r ∈ Finset.Icc 1 X, ∑ d ∈ r.divisors,
              (((tau d : ℝ) ^ k) / (d : ℝ)) * (((tau (r / d) : ℝ) ^ k) / ((r / d : ℕ) : ℝ)) := by
        apply Finset.sum_le_sum
        intro r hr
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
        have hpow_sum : ((tau r : ℝ) ^ (k + 1)) / (r : ℝ) =
            ∑ _d ∈ r.divisors, ((tau r : ℝ) ^ k) / (r : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          unfold tau
          rw [pow_succ', mul_div_assoc]
        rw [hpow_sum]
        apply Finset.sum_le_sum
        intro d hd
        have hd_dvd : d ∣ r := (Nat.mem_divisors.mp hd).1
        have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd hr1
        have hmul_eq : d * (r / d) = r := Nat.mul_div_cancel' hd_dvd
        have htau_le : (tau r : ℝ) ≤ (tau d : ℝ) * (tau (r / d) : ℝ) := by
          have := tau_mul_le d (r / d)
          rw [hmul_eq] at this
          exact_mod_cast this
        have htau_pow : (tau r : ℝ) ^ k ≤ (tau d : ℝ) ^ k * (tau (r / d) : ℝ) ^ k := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by positivity) htau_le k
        have hr_cast : (r : ℝ) = (d : ℝ) * ((r / d : ℕ) : ℝ) := by
          exact_mod_cast hmul_eq.symm
        rw [hr_cast, div_mul_div_comm]
        exact div_le_div_of_nonneg_right htau_pow (by positivity)
      have hswap :
          (∑ r ∈ Finset.Icc 1 X, ∑ d ∈ r.divisors,
              (((tau d : ℝ) ^ k) / (d : ℝ)) * (((tau (r / d) : ℝ) ^ k) / ((r / d : ℕ) : ℝ))) ≤
            ∑ p ∈ (Finset.Icc 1 X) ×ˢ (Finset.Icc 1 X),
              (((tau p.1 : ℝ) ^ k) / (p.1 : ℝ)) * (((tau p.2 : ℝ) ^ k) / (p.2 : ℝ)) := by
        rw [Finset.sum_sigma']
        let f : (Σ r : ℕ, ℕ) → ℕ × ℕ := fun x => (x.2, x.1 / x.2)
        have hinj : Set.InjOn f ((Finset.Icc 1 X).sigma Nat.divisors : Set (Σ r : ℕ, ℕ)) := by
          intro x hx y hy hxy
          have hx' := Finset.mem_sigma.mp (Finset.mem_coe.mp hx)
          have hy' := Finset.mem_sigma.mp (Finset.mem_coe.mp hy)
          have h1 : x.2 = y.2 := congrArg Prod.fst hxy
          have h2 : x.1 / x.2 = y.1 / y.2 := congrArg Prod.snd hxy
          have hx_eq : x.1 = x.2 * (x.1 / x.2) := (Nat.mul_div_cancel' (Nat.mem_divisors.mp hx'.2).1).symm
          have hy_eq : y.1 = y.2 * (y.1 / y.2) := (Nat.mul_div_cancel' (Nat.mem_divisors.mp hy'.2).1).symm
          rcases x with ⟨x1, x2⟩
          rcases y with ⟨y1, y2⟩
          simp only at h1 h2 hx_eq hy_eq
          subst h1
          have hfst : x1 = y1 := by rw [hx_eq, hy_eq, h2]
          subst hfst; rfl
        have hmaps : ∀ x ∈ (Finset.Icc 1 X).sigma Nat.divisors, f x ∈ (Finset.Icc 1 X) ×ˢ (Finset.Icc 1 X) := by
          intro x hx
          have hx' := Finset.mem_sigma.mp hx
          have hx1 := Finset.mem_Icc.mp hx'.1
          have hx2 := Nat.mem_divisors.mp hx'.2
          rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
          have hd1 : 1 ≤ x.2 := Nat.pos_of_dvd_of_pos hx2.1 hx1.1
          have hdle : x.2 ≤ X := (Nat.le_of_dvd hx1.1 hx2.1).trans hx1.2
          have hq1 : 1 ≤ x.1 / x.2 := Nat.div_pos (Nat.le_of_dvd hx1.1 hx2.1) hd1
          have hqle : x.1 / x.2 ≤ X := (Nat.div_le_self x.1 x.2).trans hx1.2
          exact ⟨⟨hd1, hdle⟩, ⟨hq1, hqle⟩⟩
        have hsum_img := Finset.sum_image (f := fun p : ℕ × ℕ =>
            (((tau p.1 : ℝ) ^ k) / (p.1 : ℝ)) * (((tau p.2 : ℝ) ^ k) / (p.2 : ℝ)))
            (s := (Finset.Icc 1 X).sigma Nat.divisors) (g := f) hinj
        rw [← hsum_img]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.image_subset_iff.mpr hmaps)
          (fun _ _ _ => by positivity)
      have hsq :
          ∑ p ∈ (Finset.Icc 1 X) ×ˢ (Finset.Icc 1 X),
              (((tau p.1 : ℝ) ^ k) / (p.1 : ℝ)) * (((tau p.2 : ℝ) ^ k) / (p.2 : ℝ)) =
            (∑ d ∈ Finset.Icc 1 X, ((tau d : ℝ) ^ k) / (d : ℝ)) ^ 2 := by
        rw [Finset.sum_product, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun d _ => ?_)
        rw [Finset.mul_sum]
      exact (hexp.trans hswap).trans_eq hsq
    have hnn : 0 ≤ ∑ d ∈ Finset.Icc 1 X, ((tau d : ℝ) ^ k) / (d : ℝ) :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    calc
      ∑ r ∈ Finset.Icc 1 X, ((tau r : ℝ) ^ (k + 1)) / (r : ℝ)
        ≤ (∑ d ∈ Finset.Icc 1 X, ((tau d : ℝ) ^ k) / (d : ℝ)) ^ 2 := hstep
      _ ≤ ((1 + Real.log (X : ℝ)) ^ (2 ^ k)) ^ 2 := pow_le_pow_left₀ hnn ih 2
      _ = (1 + Real.log (X : ℝ)) ^ (2 ^ (k + 1)) := by
          rw [← pow_mul, pow_succ]

lemma sum_inv_totient_le (X : ℕ) (hX : 1 ≤ X) :
    ∑ r ∈ Finset.Icc 1 X, (1 : ℝ) / (Nat.totient r : ℝ) ≤
      (1 + 2 * Real.log (X : ℝ)) * (1 + Real.log (X : ℝ)) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hlog_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  calc
    ∑ r ∈ Finset.Icc 1 X, (1 : ℝ) / (Nat.totient r : ℝ)
      ≤ ∑ r ∈ Finset.Icc 1 X, (1 + 2 * Real.log (X : ℝ)) * ((1 : ℝ) / (r : ℝ)) := by
        apply Finset.sum_le_sum
        intro r hr
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hrle : r ≤ X := (Finset.mem_Icc.mp hr).2
        have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
        have htot := div_totient_le_log hr1
        have hlogr : Real.log (r : ℝ) ≤ Real.log (X : ℝ) :=
          Real.log_le_log hrpos (by exact_mod_cast hrle)
        have h1 : (1 : ℝ) / (Nat.totient r : ℝ) = ((r : ℝ) / (Nat.totient r : ℝ)) * ((1 : ℝ) / (r : ℝ)) := by
          field_simp [hrpos.ne']
        rw [h1]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (1 + 2 * Real.log (X : ℝ)) * ∑ r ∈ Finset.Icc 1 X, (1 : ℝ) / (r : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ (1 + 2 * Real.log (X : ℝ)) * (1 + Real.log (X : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_le_one_add_log X hX) (by linarith)

lemma sum_inv_sq_le_strong (X : ℕ) (hX : 1 ≤ X) :
    ∑ k ∈ Finset.Icc 1 X, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 - 1 / (X : ℝ) := by
  induction X with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; norm_num
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hsplit, Finset.sum_insert hnotmem]
      have hih := ih hm1
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
        have hdiff : 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) = 1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp [hmpos.ne', (show (m : ℝ) + 1 ≠ 0 by positivity)]; ring
        rw [hdiff]
        apply div_le_div_of_nonneg_left zero_le_one (mul_pos hmpos hm1pos)
        push_cast; nlinarith
      linarith

lemma sum_inv_sq_le (X : ℕ) : ∑ k ∈ Finset.Icc 1 X, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 := by
  by_cases hX : X = 0
  · subst hX; simp
  · have h := sum_inv_sq_le_strong X (Nat.one_le_iff_ne_zero.mpr hX)
    have : (0 : ℝ) ≤ 1 / (X : ℝ) := by positivity
    linarith

lemma sum_inv_rpow_three_halves_le_strong (X : ℕ) (hX : 1 ≤ X) :
    ∑ k ∈ Finset.Icc 1 X, (1 : ℝ) / ((k : ℝ) ^ (3 / 2 : ℝ)) ≤ 3 - 2 / Real.sqrt (X : ℝ) := by
  induction X with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; simp; norm_num
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hsplit, Finset.sum_insert hnotmem]
      have hih := ih hm1
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hsq_m : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmpos
      have hsq_m1 : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hm1pos
      have hrpow_eq : ((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) = ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) := by
        rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hm1pos, Real.rpow_one]
      have hstep : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) ≤
          2 / Real.sqrt (m : ℝ) - 2 / Real.sqrt ((m + 1 : ℕ) : ℝ) := by
        rw [hrpow_eq]
        have hdiff_sq : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt (m : ℝ) ^ 2 = 1 := by
          rw [Real.sq_sqrt hm1pos.le, Real.sq_sqrt hmpos.le]; push_cast; ring
        have hsum_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) := by linarith
        have hsub : Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ) =
            1 / (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) := by
          rw [eq_div_iff hsum_pos.ne']; nlinarith
        have hdiff : 2 / Real.sqrt (m : ℝ) - 2 / Real.sqrt ((m + 1 : ℕ) : ℝ) =
            2 / (Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) *
              (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ))) := by
          have h1 : 2 / Real.sqrt (m : ℝ) - 2 / Real.sqrt ((m + 1 : ℕ) : ℝ) =
              2 * (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) /
                (Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) := by
            field_simp [hsq_m.ne', hsq_m1.ne']
          rw [h1, hsub]
          field_simp [hsq_m.ne', hsq_m1.ne', hsum_pos.ne']
        rw [hdiff]
        have hden_le : Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) *
            (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) ≤
            2 * (((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) := by
          have hle1 : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
            Real.sqrt_le_sqrt (by push_cast; linarith)
          have hsq1 : Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) :=
            Real.mul_self_sqrt hm1pos.le
          nlinarith
        have hden_pos : 0 < Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) *
            (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) := by positivity
        rw [div_le_div_iff₀ (by positivity) hden_pos]
        linarith
      linarith

lemma sum_inv_rpow_three_halves_le (X : ℕ) :
    ∑ k ∈ Finset.Icc 1 X, (1 : ℝ) / ((k : ℝ) ^ (3 / 2 : ℝ)) ≤ 3 := by
  by_cases hX : X = 0
  · subst hX; simp
  · have h := sum_inv_rpow_three_halves_le_strong X (Nat.one_le_iff_ne_zero.mpr hX)
    have : (0 : ℝ) ≤ 2 / Real.sqrt (X : ℝ) := by positivity
    linarith

/-- Greedy bin-packing of a list of small factors into products at most `B`. -/
def packBins (B : ℕ) : List ℕ → ℕ → List ℕ
  | [], cur => [cur]
  | p :: ps, cur =>
      if cur * p ≤ B then
        packBins B ps (cur * p)
      else
        cur :: packBins B ps p

lemma packBins_prod (B : ℕ) (L : List ℕ) (cur : ℕ) :
    (packBins B L cur).prod = cur * L.prod := by
  induction L generalizing cur with
  | nil => simp [packBins]
  | cons p ps ih =>
    simp only [packBins, List.prod_cons]
    split_ifs
    · rw [ih (cur * p)]; ring
    · simp only [List.prod_cons, ih p]

lemma packBins_mem_bounds (B : ℕ) (L : List ℕ) (cur : ℕ)
    (hcur1 : 1 ≤ cur) (hcurB : cur ≤ B) (hL1 : ∀ p ∈ L, 1 ≤ p) (hLB : ∀ p ∈ L, p ≤ B) :
    ∀ b ∈ packBins B L cur, 1 ≤ b ∧ b ≤ B := by
  induction L generalizing cur with
  | nil =>
    intro b hb
    simp only [packBins, List.mem_singleton] at hb
    subst hb; exact ⟨hcur1, hcurB⟩
  | cons p ps ih =>
    have hp1 : 1 ≤ p := hL1 p (by simp)
    have hpB : p ≤ B := hLB p (by simp)
    have hps1 : ∀ q ∈ ps, 1 ≤ q := fun q hq => hL1 q (List.mem_cons_of_mem p hq)
    have hpsB : ∀ q ∈ ps, q ≤ B := fun q hq => hLB q (List.mem_cons_of_mem p hq)
    simp only [packBins]
    split_ifs with hle
    · exact ih (cur * p) (by nlinarith) hle hps1 hpsB
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact ⟨hcur1, hcurB⟩
      · exact ih p hp1 hpB hps1 hpsB b hb'

lemma packBins_nonempty (B : ℕ) (L : List ℕ) (cur : ℕ) :
    packBins B L cur ≠ [] := by
  induction L generalizing cur with
  | nil => simp [packBins]
  | cons p ps ih =>
    simp only [packBins]
    split_ifs
    · exact ih (cur * p)
    · simp

lemma packBins_dropLast_gt (B s : ℕ) (hsB : s * s ≤ B) (L : List ℕ) (cur : ℕ)
    (hLs : ∀ p ∈ L, p ≤ s) :
    ∀ b ∈ (packBins B L cur).dropLast, s < b := by
  induction L generalizing cur with
  | nil => simp [packBins]
  | cons p ps ih =>
    have hps : p ≤ s := hLs p (by simp)
    have hpss : ∀ q ∈ ps, q ≤ s := fun q hq => hLs q (List.mem_cons_of_mem p hq)
    simp only [packBins]
    split_ifs with hle
    · exact ih (cur * p) hpss
    · have hne : packBins B ps p ≠ [] := packBins_nonempty B ps p
      have hdl : (cur :: packBins B ps p).dropLast = cur :: (packBins B ps p).dropLast := by
        cases h : packBins B ps p with
        | nil => exact absurd h hne
        | cons x xs => simp [List.dropLast]
      rw [hdl]
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb'
      · have hgt : B < b * p := lt_of_not_ge hle
        nlinarith
      · exact ih p hpss b hb'

lemma list_prod_eq_dropLast_mul_last {L : List ℕ} (h : L ≠ []) :
    L.prod = L.dropLast.prod * L.getLast h := by
  induction L with
  | nil => exact absurd rfl h
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      have hne : y :: ys ≠ [] := by simp
      have hdl : (x :: y :: ys).dropLast = x :: (y :: ys).dropLast := by simp [List.dropLast]
      rw [hdl, List.prod_cons, ih hne, List.prod_cons]
      simp only [List.getLast_cons hne]
      ring

lemma list_perm_filter_append {α : Type*} (p : α → Bool) (L : List α) :
    L.Perm (L.filter p ++ L.filter (fun x => !p x)) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    cases hpx : p x
    · simp only [List.filter_cons, hpx, Bool.not_false, ↓reduceIte]
      exact (List.Perm.cons x ih).trans List.perm_middle.symm
    · simp only [List.filter_cons, hpx, Bool.not_true, ↓reduceIte, List.cons_append]
      exact List.Perm.cons x ih

lemma landrat_divisor_power_bound (θ : ℝ) (P : ℕ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℕ, 1 ≤ v →
      ((tau v : ℝ) ^ P) ≤
        C * ∑ d ∈ (Nat.divisors v).filter (fun d : ℕ => (d : ℝ) ≤ (v : ℝ) ^ θ),
          ((tau d : ℝ) ^ (P * (⌊2 / θ⌋₊ + 1))) := by
  let R : ℕ := ⌊2 / θ⌋₊ + 1
  let Kbig : ℕ := ⌊2 / θ⌋₊
  let C0 : ℝ := ((2 : ℝ) ^ Kbig) ^ P
  let V0 : ℕ := ⌈(4 : ℝ) ^ (2 / θ)⌉₊ + 2
  let Csmall : ℝ := ((V0 : ℝ) ^ P)
  refine ⟨max C0 Csmall, lt_of_lt_of_le (by dsimp [C0]; positivity) (le_max_left _ _), ?_⟩
  intro v hv
  have hv0 : v ≠ 0 := by omega
  have h1_mem : 1 ∈ (Nat.divisors v).filter (fun d : ℕ => (d : ℝ) ≤ (v : ℝ) ^ θ) := by
    rw [Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨one_dvd v, hv0⟩, ?_⟩
    exact_mod_cast Real.one_le_rpow (by exact_mod_cast hv) hθ0.le
  by_cases hv_small : v < V0
  · have htau_le : (tau v : ℝ) ≤ (v : ℝ) := by
      exact_mod_cast (Finset.card_le_card (show v.divisors ⊆ Finset.Icc 1 v from by
        intro d hd; rw [Nat.mem_divisors] at hd; rw [Finset.mem_Icc]
        exact ⟨Nat.pos_of_dvd_of_pos hd.1 hv, Nat.le_of_dvd hv hd.1⟩)).trans (by simp)
    have hsum_ge1 : (1 : ℝ) ≤ ∑ d ∈ (Nat.divisors v).filter (fun d : ℕ => (d : ℝ) ≤ (v : ℝ) ^ θ),
        ((tau d : ℝ) ^ (P * R)) := by
      have hterm1 : (1 : ℝ) ≤ ((tau 1 : ℝ) ^ (P * R)) := by simp [tau_one]
      exact hterm1.trans (Finset.single_le_sum (f := fun d : ℕ => (tau d : ℝ) ^ (P * R))
        (fun _ _ => by positivity) h1_mem)
    have hpow_le : (tau v : ℝ) ^ P ≤ Csmall := by
      dsimp [Csmall]
      exact pow_le_pow_left₀ (by positivity) (htau_le.trans (by exact_mod_cast hv_small.le)) P
    calc
      (tau v : ℝ) ^ P ≤ Csmall * 1 := by linarith
      _ ≤ max C0 Csmall * ∑ d ∈ (Nat.divisors v).filter (fun d : ℕ => (d : ℝ) ≤ (v : ℝ) ^ θ),
            ((tau d : ℝ) ^ (P * R)) :=
        mul_le_mul (le_max_right C0 Csmall) hsum_ge1 zero_le_one (by dsimp [C0]; positivity)
  · have hv_ge : (4 : ℝ) ^ (2 / θ) ≤ (v : ℝ) := by
      have h1 : V0 ≤ v := not_lt.mp hv_small
      have h2 : (4 : ℝ) ^ (2 / θ) ≤ (⌈(4 : ℝ) ^ (2 / θ)⌉₊ : ℝ) := Nat.le_ceil _
      have h3 : (⌈(4 : ℝ) ^ (2 / θ)⌉₊ : ℝ) ≤ (V0 : ℝ) := by dsimp [V0]; push_cast; linarith
      have h4 : (V0 : ℝ) ≤ (v : ℝ) := by exact_mod_cast h1
      linarith
    have hv_rpow_ge4 : (4 : ℝ) ≤ (v : ℝ) ^ (θ / 2) := by
      have h1 := Real.rpow_le_rpow (by positivity) hv_ge (by positivity : 0 ≤ θ / 2)
      rw [← Real.rpow_mul (by norm_num), show (2 / θ) * (θ / 2) = 1 by field_simp [hθ0.ne'],
        Real.rpow_one] at h1
      exact h1
    let s : ℕ := ⌊(v : ℝ) ^ (θ / 2)⌋₊
    let B : ℕ := ⌊(v : ℝ) ^ θ⌋₊
    have hs_ge4 : 4 ≤ s := Nat.le_floor hv_rpow_ge4
    have hs_le_rpow : (s : ℝ) ≤ (v : ℝ) ^ (θ / 2) := Nat.floor_le (by positivity)
    have hrpow_lt_s1 : (v : ℝ) ^ (θ / 2) < (s : ℝ) + 1 := Nat.lt_floor_add_one _
    have hsB : s * s ≤ B := by
      apply Nat.le_floor
      have hsq : ((s * s : ℕ) : ℝ) = (s : ℝ) ^ 2 := by push_cast; ring
      rw [hsq]
      calc
        (s : ℝ) ^ 2 ≤ ((v : ℝ) ^ (θ / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) hs_le_rpow 2
        _ = (v : ℝ) ^ θ := by
            rw [← Real.rpow_natCast ((v : ℝ) ^ (θ / 2)) 2, ← Real.rpow_mul (by positivity)]
            ring_nf
    have hB_le_rpow : (B : ℝ) ≤ (v : ℝ) ^ θ := Nat.floor_le (by positivity)
    let Lall : List ℕ := v.primeFactorsList
    have hLall_prod : Lall.prod = v := Nat.prod_primeFactorsList hv0
    have hLall_prime : ∀ p ∈ Lall, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactorsList hp
    let Lbig : List ℕ := Lall.filter (fun p => decide (s < p))
    let Lsmall : List ℕ := Lall.filter (fun p => decide (p ≤ s))
    have hperm_split : Lall.Perm (Lbig ++ Lsmall) := by
      have h1 := list_perm_filter_append (fun p : ℕ => decide (s < p)) Lall
      have h2 : Lall.filter (fun p => !decide (s < p)) = Lsmall := by
        apply List.filter_congr
        intro p _
        by_cases h : s < p <;> simp [h]
        omega
      rwa [h2] at h1
    have hv_eq_prod : v = Lbig.prod * Lsmall.prod := by
      rw [← hLall_prod, hperm_split.prod_eq, List.prod_append]
    have hbig_len : Lbig.length ≤ Kbig := by
      have hprod_ge : ((v : ℝ) ^ (θ / 2)) ^ Lbig.length ≤ (Lbig.prod : ℝ) := by
        have hstep : ∀ L : List ℕ, (∀ p ∈ L, (v : ℝ) ^ (θ / 2) ≤ (p : ℝ)) →
            ((v : ℝ) ^ (θ / 2)) ^ L.length ≤ (L.prod : ℝ) := by
          intro L hL
          induction L with
          | nil => simp
          | cons x xs ih =>
            simp only [List.length_cons, pow_succ', List.prod_cons, Nat.cast_mul]
            exact mul_le_mul (hL x (by simp)) (ih (fun q hq => hL q (List.mem_cons_of_mem x hq)))
              (by positivity) (by positivity)
        apply hstep
        intro p hp
        have hgt : s < p := of_decide_eq_true (List.mem_filter.mp hp).2
        have hge : (s : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hgt
        linarith
      have hprod_le_v : (Lbig.prod : ℝ) ≤ (v : ℝ) := by
        have h1 : Lbig.prod ∣ v := ⟨Lsmall.prod, hv_eq_prod⟩
        exact_mod_cast Nat.le_of_dvd hv h1
      have hle : ((v : ℝ) ^ (θ / 2)) ^ Lbig.length ≤ (v : ℝ) := hprod_ge.trans hprod_le_v
      rw [← Real.rpow_natCast ((v : ℝ) ^ (θ / 2)) Lbig.length, ← Real.rpow_mul (by positivity)] at hle
      have hv1 : (1 : ℝ) < (v : ℝ) := by
        have : (4 : ℝ) ≤ (v : ℝ) ^ (θ / 2) := hv_rpow_ge4
        by_contra h
        push_neg at h
        have hv_eq1 : (v : ℝ) = 1 := le_antisymm h (by exact_mod_cast hv)
        rw [hv_eq1, Real.one_rpow] at this
        linarith
      have hexp : (θ / 2) * (Lbig.length : ℝ) ≤ 1 := by
        by_contra hgt
        push_neg at hgt
        have hstrict := Real.rpow_lt_rpow_of_exponent_lt hv1 hgt
        rw [Real.rpow_one] at hstrict
        linarith
      have hle_div : (Lbig.length : ℝ) ≤ 2 / θ := by
        rw [le_div_iff₀ hθ0]; linarith
      exact Nat.le_floor hle_div
    have htau_big : tau Lbig.prod ≤ 2 ^ Kbig := by
      have h1 : tau Lbig.prod ≤ (Lbig.map tau).prod := tau_list_prod_le Lbig
      have h2 : (Lbig.map tau).prod ≤ 2 ^ Lbig.length := by
        have hstep : ∀ L : List ℕ, (∀ p ∈ L, Nat.Prime p) → (L.map tau).prod ≤ 2 ^ L.length := by
          intro L hL
          induction L with
          | nil => simp
          | cons x xs ih =>
            simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
            have hx : tau x = 2 := by
              have h := tau_prime_pow x 1 (hL x (by simp))
              simpa using h
            rw [hx]
            exact Nat.mul_le_mul_left 2 (ih (fun q hq => hL q (List.mem_cons_of_mem x hq)))
        exact hstep Lbig (fun p hp => hLall_prime p (List.mem_filter.mp hp).1)
      exact (h1.trans h2).trans (Nat.pow_le_pow_right (by norm_num) hbig_len)
    let bins : List ℕ := packBins B Lsmall 1
    have hbins_ne : bins ≠ [] := packBins_nonempty B Lsmall 1
    have hbins_prod : bins.prod = Lsmall.prod := by
      dsimp [bins]; rw [packBins_prod, one_mul]
    have hbins_bounds : ∀ b ∈ bins, 1 ≤ b ∧ b ≤ B :=
      packBins_mem_bounds B Lsmall 1 le_rfl (by nlinarith)
        (fun p hp => (hLall_prime p (List.mem_filter.mp hp).1).one_le)
        (fun p hp =>
          have hps : p ≤ s := of_decide_eq_true (List.mem_filter.mp hp).2
          by nlinarith)
    have hbins_dl_gt : ∀ b ∈ bins.dropLast, s < b :=
      packBins_dropLast_gt B s hsB Lsmall 1
        (fun p hp => of_decide_eq_true (List.mem_filter.mp hp).2)
    have hbins_len : bins.length ≤ R := by
      have hdl_prod_ge : ((v : ℝ) ^ (θ / 2)) ^ bins.dropLast.length ≤ (bins.dropLast.prod : ℝ) := by
        have hstep : ∀ L : List ℕ, (∀ b ∈ L, (v : ℝ) ^ (θ / 2) ≤ (b : ℝ)) →
            ((v : ℝ) ^ (θ / 2)) ^ L.length ≤ (L.prod : ℝ) := by
          intro L hL
          induction L with
          | nil => simp
          | cons x xs ih =>
            simp only [List.length_cons, pow_succ', List.prod_cons, Nat.cast_mul]
            exact mul_le_mul (hL x (by simp)) (ih (fun q hq => hL q (List.mem_cons_of_mem x hq)))
              (by positivity) (by positivity)
        apply hstep
        intro b hb
        have hgt := hbins_dl_gt b hb
        have hge : (s : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hgt
        linarith
      have hdl_dvd_bins : bins.dropLast.prod ∣ bins.prod :=
        ⟨bins.getLast hbins_ne, list_prod_eq_dropLast_mul_last hbins_ne⟩
      have hdl_le_v : (bins.dropLast.prod : ℝ) ≤ (v : ℝ) := by
        have h1 : bins.dropLast.prod ∣ v := by
          rw [hv_eq_prod, ← hbins_prod]
          exact dvd_mul_of_dvd_right hdl_dvd_bins Lbig.prod
        exact_mod_cast Nat.le_of_dvd hv h1
      have hle : ((v : ℝ) ^ (θ / 2)) ^ bins.dropLast.length ≤ (v : ℝ) :=
        hdl_prod_ge.trans hdl_le_v
      rw [← Real.rpow_natCast ((v : ℝ) ^ (θ / 2)) bins.dropLast.length, ← Real.rpow_mul (by positivity)] at hle
      have hv1 : (1 : ℝ) < (v : ℝ) := by
        by_contra h; push_neg at h
        have hv_eq1 : (v : ℝ) = 1 := le_antisymm h (by exact_mod_cast hv)
        rw [hv_eq1, Real.one_rpow] at hv_rpow_ge4
        linarith
      have hexp : (θ / 2) * (bins.dropLast.length : ℝ) ≤ 1 := by
        by_contra hgt; push_neg at hgt
        have hstrict := Real.rpow_lt_rpow_of_exponent_lt hv1 hgt
        rw [Real.rpow_one] at hstrict; linarith
      have hdl_le : bins.dropLast.length ≤ ⌊2 / θ⌋₊ :=
        Nat.le_floor ((le_div_iff₀ hθ0).mpr (by linarith))
      rw [List.length_dropLast] at hdl_le
      dsimp [R]; omega
    have hbins_dvd : ∀ b ∈ bins, b ∣ v := by
      intro b hb
      have h1 : b ∣ bins.prod := List.dvd_prod hb
      rw [hbins_prod] at h1
      rw [hv_eq_prod]
      exact dvd_mul_of_dvd_right h1 Lbig.prod
    have hex_max : ∃ b_star ∈ bins, ∀ b ∈ bins, tau b ≤ tau b_star := by
      have hne_fin : bins.toFinset.Nonempty := by
        rcases List.exists_mem_of_ne_nil bins hbins_ne with ⟨b0, hb0⟩
        exact ⟨b0, List.mem_toFinset.mpr hb0⟩
      obtain ⟨b_star, hb_mem, hb_max⟩ := Finset.exists_max_image bins.toFinset tau hne_fin
      exact ⟨b_star, List.mem_toFinset.mp hb_mem, fun b hb => hb_max b (List.mem_toFinset.mpr hb)⟩
    obtain ⟨b_star, hb_star_mem, hb_star_max⟩ := hex_max
    have htau_small : tau Lsmall.prod ≤ (tau b_star) ^ R := by
      have h1 : tau Lsmall.prod ≤ (bins.map tau).prod := by
        rw [← hbins_prod]; exact tau_list_prod_le bins
      have h2 : (bins.map tau).prod ≤ (tau b_star) ^ bins.length := by
        have hstep : ∀ L : List ℕ, (∀ b ∈ L, tau b ≤ tau b_star) →
            (L.map tau).prod ≤ (tau b_star) ^ L.length := by
          intro L hL
          induction L with
          | nil => simp
          | cons x xs ih =>
            simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
            exact Nat.mul_le_mul (hL x (by simp)) (ih (fun q hq => hL q (List.mem_cons_of_mem x hq)))
        exact hstep bins hb_star_max
      have hb_star_pos : 1 ≤ tau b_star := tau_pos (hbins_bounds b_star hb_star_mem).1
      exact (h1.trans h2).trans (Nat.pow_le_pow_right hb_star_pos hbins_len)
    have hb_star_in : b_star ∈ (Nat.divisors v).filter (fun d : ℕ => (d : ℝ) ≤ (v : ℝ) ^ θ) := by
      rw [Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨hbins_dvd b_star hb_star_mem, hv0⟩, ?_⟩
      have hbB : (b_star : ℝ) ≤ (B : ℝ) := by exact_mod_cast (hbins_bounds b_star hb_star_mem).2
      exact hbB.trans hB_le_rpow
    have htau_v : (tau v : ℝ) ≤ (2 : ℝ) ^ Kbig * (tau b_star : ℝ) ^ R := by
      have h1 : tau v ≤ tau Lbig.prod * tau Lsmall.prod := by
        rw [hv_eq_prod]; exact tau_mul_le _ _
      have h2 : tau v ≤ 2 ^ Kbig * (tau b_star) ^ R := h1.trans (Nat.mul_le_mul htau_big htau_small)
      exact_mod_cast h2
    have hpow_v : (tau v : ℝ) ^ P ≤ C0 * (tau b_star : ℝ) ^ (P * R) := by
      calc
        (tau v : ℝ) ^ P ≤ ((2 : ℝ) ^ Kbig * (tau b_star : ℝ) ^ R) ^ P :=
          pow_le_pow_left₀ (by positivity) htau_v P
        _ = C0 * (tau b_star : ℝ) ^ (P * R) := by
            dsimp [C0]; rw [mul_pow, ← pow_mul (tau b_star : ℝ), mul_comm R P]
    have hsingle : (tau b_star : ℝ) ^ (P * R) ≤
        ∑ d ∈ (Nat.divisors v).filter (fun d : ℕ => (d : ℝ) ≤ (v : ℝ) ^ θ),
          ((tau d : ℝ) ^ (P * R)) :=
      Finset.single_le_sum (f := fun d : ℕ => (tau d : ℝ) ^ (P * R))
        (fun _ _ => by positivity) hb_star_in
    calc
      (tau v : ℝ) ^ P ≤ C0 * (tau b_star : ℝ) ^ (P * R) := hpow_v
      _ ≤ max C0 Csmall * ∑ d ∈ (Nat.divisors v).filter (fun d : ℕ => (d : ℝ) ≤ (v : ℝ) ^ θ),
            ((tau d : ℝ) ^ (P * R)) :=
        mul_le_mul (le_max_left C0 Csmall) hsingle (by positivity) (by dsimp [C0]; positivity)

lemma card_Ioc_mod_eq_le (L q r : ℕ) (hq : 1 ≤ q) :
    (((Finset.Ioc L (2 * L)).filter (fun n => n % q = r)).card : ℝ) ≤ (L : ℝ) / (q : ℝ) + 1 := by
  let S := (Finset.Ioc L (2 * L)).filter (fun n => n % q = r)
  have htight : S.card ≤ L / q + 1 := by
    by_cases hEmpty : S = ∅
    · simp [hEmpty]
    · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
      let m0 := S.min' hne
      have hm0 : m0 ∈ S := Finset.min'_mem S hne
      have hm0_le : ∀ n ∈ S, m0 ≤ n := fun n hn => Finset.min'_le S n hn
      have hm0_f := Finset.mem_filter.mp hm0
      have hm0_gt : L < m0 := (Finset.mem_Ioc.mp hm0_f.1).1
      have hsub2 : S.image (fun n => (n - m0) / q) ⊆ Finset.range (L / q + 1) := by
        intro k hk
        rw [Finset.mem_image] at hk
        rcases hk with ⟨n, hn, rfl⟩
        have hn_f := Finset.mem_filter.mp hn
        have hn_le : n ≤ 2 * L := (Finset.mem_Ioc.mp hn_f.1).2
        rw [Finset.mem_range]
        have hdiff_le : n - m0 ≤ L := by omega
        have hdiv : (n - m0) / q ≤ L / q := Nat.div_le_div_right hdiff_le
        omega
      have hinj2 : Set.InjOn (fun n : ℕ => (n - m0) / q) (S : Set ℕ) := by
        intro a ha b hb hab
        have haS : a ∈ S := Finset.mem_coe.mp ha
        have hbS : b ∈ S := Finset.mem_coe.mp hb
        have ha_ge : m0 ≤ a := hm0_le a haS
        have hb_ge : m0 ≤ b := hm0_le b hbS
        have ha_mod : a % q = m0 % q := by rw [(Finset.mem_filter.mp haS).2, hm0_f.2]
        have hb_mod : b % q = m0 % q := by rw [(Finset.mem_filter.mp hbS).2, hm0_f.2]
        have ha_dvd : q ∣ (a - m0) := (Nat.modEq_iff_dvd' ha_ge).mp ha_mod.symm
        have hb_dvd : q ∣ (b - m0) := (Nat.modEq_iff_dvd' hb_ge).mp hb_mod.symm
        have ha_eq : q * ((a - m0) / q) = a - m0 := Nat.mul_div_cancel' ha_dvd
        have hb_eq : q * ((b - m0) / q) = b - m0 := Nat.mul_div_cancel' hb_dvd
        dsimp only at hab
        have heq_sub : a - m0 = b - m0 := by rw [← ha_eq, ← hb_eq, hab]
        omega
      rw [← Finset.card_image_of_injOn hinj2]
      exact (Finset.card_le_card hsub2).trans (by simp)
  have hcast : (S.card : ℝ) ≤ ((L / q : ℕ) : ℝ) + 1 := by exact_mod_cast htight
  have hdiv_r : ((L / q : ℕ) : ℝ) ≤ (L : ℝ) / (q : ℝ) := Nat.cast_div_le
  linarith

lemma card_Ioc_dvd_sub_mul_le (N L d m : ℕ) (hd : 1 ≤ d) (hMN : m * (2 * L) ≤ N) :
    (((Finset.Ioc L (2 * L)).filter (fun n => d ∣ (N - m * n))).card : ℝ) ≤
      ((Nat.gcd d m : ℝ) / (d : ℝ)) * (L : ℝ) + 1 := by
  let g := Nat.gcd d m
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left m hd
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_left d m
  have hg_dvd_m : g ∣ m := Nat.gcd_dvd_right d m
  let d' := d / g
  let m' := m / g
  have hd'_pos : 1 ≤ d' := Nat.div_pos (Nat.le_of_dvd hd hg_dvd_d) hg_pos
  have hcop : Nat.Coprime d' m' := Nat.coprime_div_gcd_div_gcd hg_pos
  by_cases hgN : g ∣ N
  · let N' := N / g
    by_cases hEmpty : ((Finset.Ioc L (2 * L)).filter (fun n => d ∣ (N - m * n))) = ∅
    · rw [hEmpty]; simp; positivity
    · obtain ⟨n0, hn0⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
      have hn0_f := Finset.mem_filter.mp hn0
      have hsub : ((Finset.Ioc L (2 * L)).filter (fun n => d ∣ (N - m * n))) ⊆
          ((Finset.Ioc L (2 * L)).filter (fun n => n % d' = n0 % d')) := by
        intro n hn
        have hn_f := Finset.mem_filter.mp hn
        rw [Finset.mem_filter]
        refine ⟨hn_f.1, ?_⟩
        have hmn_le : m * n ≤ N := (Nat.mul_le_mul_left m (Finset.mem_Ioc.mp hn_f.1).2).trans hMN
        have hmn0_le : m * n0 ≤ N := (Nat.mul_le_mul_left m (Finset.mem_Ioc.mp hn0_f.1).2).trans hMN
        have hmod1 : (m * n : ℤ) ≡ (N : ℤ) [ZMOD (d : ℤ)] := by
          have hdvd : (d : ℤ) ∣ ((N : ℤ) - (m : ℤ) * (n : ℤ)) := by
            have h1 : ((N - m * n : ℕ) : ℤ) = (N : ℤ) - (m : ℤ) * (n : ℤ) := by
              rw [Nat.cast_sub hmn_le, Nat.cast_mul]
            rw [← h1]; exact_mod_cast hn_f.2
          exact Int.modEq_iff_dvd.mpr hdvd
        have hmod2 : (m * n0 : ℤ) ≡ (N : ℤ) [ZMOD (d : ℤ)] := by
          have hdvd : (d : ℤ) ∣ ((N : ℤ) - (m : ℤ) * (n0 : ℤ)) := by
            have h1 : ((N - m * n0 : ℕ) : ℤ) = (N : ℤ) - (m : ℤ) * (n0 : ℤ) := by
              rw [Nat.cast_sub hmn0_le, Nat.cast_mul]
            rw [← h1]; exact_mod_cast hn0_f.2
          exact Int.modEq_iff_dvd.mpr hdvd
        have hdiff_dvd : (d : ℤ) ∣ (m : ℤ) * ((n : ℤ) - (n0 : ℤ)) := by
          have h1 : (d : ℤ) ∣ (m : ℤ) * (n0 : ℤ) - (m : ℤ) * (n : ℤ) :=
            Int.modEq_iff_dvd.mp (hmod1.trans hmod2.symm)
          have h2 : (m : ℤ) * ((n : ℤ) - (n0 : ℤ)) = -((m : ℤ) * (n0 : ℤ) - (m : ℤ) * (n : ℤ)) := by ring
          rw [h2]; exact dvd_neg.mpr h1
        have hd_eq : (d : ℤ) = (g : ℤ) * (d' : ℤ) := by exact_mod_cast (Nat.mul_div_cancel' hg_dvd_d).symm
        have hm_eq : (m : ℤ) = (g : ℤ) * (m' : ℤ) := by exact_mod_cast (Nat.mul_div_cancel' hg_dvd_m).symm
        rw [hd_eq, hm_eq, mul_assoc] at hdiff_dvd
        have hd'_dvd : (d' : ℤ) ∣ (m' : ℤ) * ((n : ℤ) - (n0 : ℤ)) :=
          (mul_dvd_mul_iff_left (by exact_mod_cast (show g ≠ 0 by omega) : (g : ℤ) ≠ 0)).mp hdiff_dvd
        have hcop_z : IsCoprime (d' : ℤ) (m' : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
        have hd'_dvd2 : (d' : ℤ) ∣ (n : ℤ) - (n0 : ℤ) := hcop_z.dvd_of_dvd_mul_left hd'_dvd
        have hmodeq_z : (n0 : ℤ) ≡ (n : ℤ) [ZMOD (d' : ℤ)] := Int.modEq_iff_dvd.mpr hd'_dvd2
        have hmodeq_n : n0 ≡ n [MOD d'] := Int.natCast_modEq_iff.mp hmodeq_z
        exact hmodeq_n.symm
      have hcard := card_Ioc_mod_eq_le L d' (n0 % d') hd'_pos
      have hsub_card : (((Finset.Ioc L (2 * L)).filter (fun n => d ∣ (N - m * n))).card : ℝ) ≤
          (((Finset.Ioc L (2 * L)).filter (fun n => n % d' = n0 % d')).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have hdiv_eq : (L : ℝ) / (d' : ℝ) = ((g : ℝ) / (d : ℝ)) * (L : ℝ) := by
        have hd_eq : (d : ℝ) = (g : ℝ) * (d' : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hg_dvd_d).symm
        rw [hd_eq]
        have hg_ne : (g : ℝ) ≠ 0 := by positivity
        have hd'_ne : (d' : ℝ) ≠ 0 := by positivity
        field_simp [hg_ne, hd'_ne]
      linarith
  · have hempty : ((Finset.Ioc L (2 * L)).filter (fun n => d ∣ (N - m * n))) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro n hn hdvd
      have hmn_le : m * n ≤ N := (Nat.mul_le_mul_left m (Finset.mem_Ioc.mp hn).2).trans hMN
      have hg_sub : g ∣ (N - m * n) := dvd_trans hg_dvd_d hdvd
      have hg_mn : g ∣ m * n := dvd_mul_of_dvd_left hg_dvd_m n
      have hN_eq : N = (N - m * n) + m * n := (Nat.sub_add_cancel hmn_le).symm
      exact hgN (hN_eq ▸ dvd_add hg_sub hg_mn)
    rw [hempty]; simp; positivity

theorem box_shifted_divisor_moment (δ : ℝ) (P : ℕ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ (C : ℝ) (E : ℕ) (N₀ : ℝ), 0 < C ∧ Real.exp 2 ≤ N₀ ∧
      ∀ (N M L : ℕ), N₀ ≤ (N : ℝ) → (N : ℝ) ^ δ ≤ (M : ℝ) → (N : ℝ) ^ δ ≤ (L : ℝ) →
        (M : ℝ) * (L : ℝ) ≤ (N : ℝ) / 4 →
        (∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc L (2 * L),
            if m * n < N then (tau (N - m * n) : ℝ) ^ P else 0) / ((M * L : ℕ) : ℝ) ≤
          C * (Real.log (N : ℝ)) ^ E := by
  let θ : ℝ := δ / 4
  have hθ0 : 0 < θ := by dsimp [θ]; linarith
  have hθ1 : θ < 1 := by dsimp [θ]; linarith
  obtain ⟨CL, hCL, hlandrat⟩ := landrat_divisor_power_bound θ P hθ0 hθ1
  let R : ℕ := ⌊2 / θ⌋₊ + 1
  let Q : ℕ := P * R + 1
  let E : ℕ := 2 ^ Q
  refine ⟨4 * CL * (2 ^ E), E, Real.exp 2, by positivity, le_rfl, ?_⟩
  intro N M L hN hM hL hML
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (Real.exp_pos 2) hN
  have hlogN_ge2 : 2 ≤ Real.log (N : ℝ) := by
    rw [← Real.log_exp 2]
    exact Real.log_le_log (Real.exp_pos 2) hN
  have hM_pos : 1 ≤ M := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ δ := Real.one_le_rpow (by linarith [Real.exp_one_gt_d9, Real.exp_le_exp.mpr (show (1 : ℝ) ≤ 2 by norm_num)]) hδ0.le
    exact_mod_cast h1.trans hM
  have hL_pos : 1 ≤ L := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ δ := Real.one_le_rpow (by linarith [Real.exp_one_gt_d9, Real.exp_le_exp.mpr (show (1 : ℝ) ≤ 2 by norm_num)]) hδ0.le
    exact_mod_cast h1.trans hL
  have h4ML : 4 * M * L ≤ N := by
    have h1 : (4 * M * L : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast h1
  let Dcut : ℕ := ⌊(N : ℝ) ^ θ⌋₊
  have hDcut_ge1 : 1 ≤ Dcut := by
    apply Nat.le_floor
    exact Real.one_le_rpow (by linarith [Real.exp_one_gt_d9, Real.exp_le_exp.mpr (show (1 : ℝ) ≤ 2 by norm_num)]) hθ0.le
  have hDcut_le_M : (Dcut : ℝ) ≤ (M : ℝ) := by
    have h1 : (Dcut : ℝ) ≤ (N : ℝ) ^ θ := Nat.floor_le (by positivity)
    have h2 : (N : ℝ) ^ θ ≤ (N : ℝ) ^ δ :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [Real.exp_one_gt_d9, Real.exp_le_exp.mpr (show (1 : ℝ) ≤ 2 by norm_num)]) (by dsimp [θ]; linarith)
    linarith
  have hDcut_le_L : (Dcut : ℝ) ≤ (L : ℝ) := by
    have h1 : (Dcut : ℝ) ≤ (N : ℝ) ^ θ := Nat.floor_le (by positivity)
    have h2 : (N : ℝ) ^ θ ≤ (N : ℝ) ^ δ :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [Real.exp_one_gt_d9, Real.exp_le_exp.mpr (show (1 : ℝ) ≤ 2 by norm_num)]) (by dsimp [θ]; linarith)
    linarith
  have hDcut_le_N : Dcut ≤ N := by
    have h1 : (Dcut : ℝ) ≤ (N : ℝ) := by
      have := hDcut_le_M
      have hM_le_N : (M : ℝ) ≤ (N : ℝ) := by
        have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
        nlinarith
      linarith
    exact_mod_cast h1
  have hinner :
      ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc L (2 * L),
          (if m * n < N then (tau (N - m * n) : ℝ) ^ P else 0) ≤
        CL * ∑ d ∈ Finset.Icc 1 Dcut, ((tau d : ℝ) ^ (P * R)) *
          ∑ m ∈ Finset.Ioc M (2 * M),
            (((Finset.Ioc L (2 * L)).filter (fun n => d ∣ (N - m * n))).card : ℝ) := by
    calc
      ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc L (2 * L),
          (if m * n < N then (tau (N - m * n) : ℝ) ^ P else 0)
        ≤ ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc L (2 * L),
            CL * ∑ d ∈ Finset.Icc 1 Dcut,
              if d ∣ (N - m * n) then (tau d : ℝ) ^ (P * R) else 0 := by
          apply Finset.sum_le_sum; intro m _
          apply Finset.sum_le_sum; intro n _
          split_ifs with hlt
          · have hv1 : 1 ≤ N - m * n := by omega
            have hL_bd := hlandrat (N - m * n) hv1
            apply hL_bd.trans
            apply mul_le_mul_of_nonneg_left _ hCL.le
            rw [← Finset.sum_filter]
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro d hd
              rw [Finset.mem_filter, Nat.mem_divisors] at hd
              rw [Finset.mem_filter, Finset.mem_Icc]
              refine ⟨⟨Nat.pos_of_dvd_of_pos hd.1.1 hv1, ?_⟩, hd.1.1⟩
              apply Nat.le_floor
              have hv_le_N : ((N - m * n : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N (m * n)
              exact hd.2.trans (Real.rpow_le_rpow (by positivity) hv_le_N hθ0.le)
            · intro _ _ _; positivity
          · positivity
      _ = CL * ∑ d ∈ Finset.Icc 1 Dcut, ((tau d : ℝ) ^ (P * R)) *
            ∑ m ∈ Finset.Ioc M (2 * M),
              (((Finset.Ioc L (2 * L)).filter (fun n => d ∣ (N - m * n))).card : ℝ) := by
          have hpull :
              ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc L (2 * L),
                  CL * ∑ d ∈ Finset.Icc 1 Dcut, (if d ∣ (N - m * n) then (tau d : ℝ) ^ (P * R) else 0) =
                CL * ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc L (2 * L),
                  ∑ d ∈ Finset.Icc 1 Dcut, (if d ∣ (N - m * n) then (tau d : ℝ) ^ (P * R) else 0) := by
            simp_rw [← Finset.mul_sum]
          rw [hpull]
          congr 1
          have h1 :
              ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc L (2 * L),
                  ∑ d ∈ Finset.Icc 1 Dcut, (if d ∣ (N - m * n) then (tau d : ℝ) ^ (P * R) else 0) =
                ∑ m ∈ Finset.Ioc M (2 * M), ∑ d ∈ Finset.Icc 1 Dcut,
                  ∑ n ∈ Finset.Ioc L (2 * L), (if d ∣ (N - m * n) then (tau d : ℝ) ^ (P * R) else 0) :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
          have h2 :
              ∑ m ∈ Finset.Ioc M (2 * M), ∑ d ∈ Finset.Icc 1 Dcut,
                  ∑ n ∈ Finset.Ioc L (2 * L), (if d ∣ (N - m * n) then (tau d : ℝ) ^ (P * R) else 0) =
                ∑ d ∈ Finset.Icc 1 Dcut, ∑ m ∈ Finset.Ioc M (2 * M),
                  ∑ n ∈ Finset.Ioc L (2 * L), (if d ∣ (N - m * n) then (tau d : ℝ) ^ (P * R) else 0) :=
            Finset.sum_comm
          rw [h1, h2]
          apply Finset.sum_congr rfl; intro d _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro m _
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hd_inner : ∀ d ∈ Finset.Icc 1 Dcut,
      ∑ m ∈ Finset.Ioc M (2 * M),
          (((Finset.Ioc L (2 * L)).filter (fun n => d ∣ (N - m * n))).card : ℝ) ≤
        4 * ((M * L : ℕ) : ℝ) * (tau d : ℝ) / (d : ℝ) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdle : d ≤ Dcut := (Finset.mem_Icc.mp hd).2
    have hd_le_L : (d : ℝ) ≤ (L : ℝ) := (by exact_mod_cast hdle : (d : ℝ) ≤ (Dcut : ℝ)).trans hDcut_le_L
    have hd_le_M : (d : ℝ) ≤ (M : ℝ) := (by exact_mod_cast hdle : (d : ℝ) ≤ (Dcut : ℝ)).trans hDcut_le_M
    have h1 : ∑ m ∈ Finset.Ioc M (2 * M),
          (((Finset.Ioc L (2 * L)).filter (fun n => d ∣ (N - m * n))).card : ℝ) ≤
        ∑ m ∈ Finset.Ioc M (2 * M), (2 * ((Nat.gcd d m : ℝ) / (d : ℝ)) * (L : ℝ)) := by
      apply Finset.sum_le_sum
      intro m hm
      have hm2M : m ≤ 2 * M := (Finset.mem_Ioc.mp hm).2
      have hmn_le : m * (2 * L) ≤ N := by nlinarith
      have hcard := card_Ioc_dvd_sub_mul_le N L d m hd1 hmn_le
      have h1_le : (1 : ℝ) ≤ ((Nat.gcd d m : ℝ) / (d : ℝ)) * (L : ℝ) := by
        have hg1 : (1 : ℝ) ≤ (Nat.gcd d m : ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_left m hd1
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < (d : ℝ))]
        nlinarith
      linarith
    have h2 : ∑ m ∈ Finset.Ioc M (2 * M), ((Nat.gcd d m : ℝ) / (d : ℝ)) ≤
        2 * (M : ℝ) * (tau d : ℝ) / (d : ℝ) := by
      have hgcd_le : ∀ m ∈ Finset.Ioc M (2 * M),
          (Nat.gcd d m : ℝ) ≤ ∑ g ∈ d.divisors, if g ∣ m then (g : ℝ) else 0 := by
        intro m _
        have hmem : Nat.gcd d m ∈ d.divisors :=
          Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left d m, by omega⟩
        have hself : (Nat.gcd d m : ℝ) = if Nat.gcd d m ∣ m then (Nat.gcd d m : ℝ) else 0 := by
          rw [if_pos (Nat.gcd_dvd_right d m)]
        rw [hself]
        exact Finset.single_le_sum (f := fun g : ℕ => if g ∣ m then (g : ℝ) else 0)
          (fun _ _ => by split_ifs <;> positivity) hmem
      calc
        ∑ m ∈ Finset.Ioc M (2 * M), ((Nat.gcd d m : ℝ) / (d : ℝ))
          = (∑ m ∈ Finset.Ioc M (2 * M), (Nat.gcd d m : ℝ)) / (d : ℝ) := (Finset.sum_div _ _ _).symm
        _ ≤ (∑ m ∈ Finset.Ioc M (2 * M), ∑ g ∈ d.divisors, if g ∣ m then (g : ℝ) else 0) / (d : ℝ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum hgcd_le) (by positivity)
        _ = (∑ g ∈ d.divisors, (g : ℝ) * (((Finset.Ioc M (2 * M)).filter (fun m => g ∣ m)).card : ℝ)) / (d : ℝ) := by
            congr 1
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro g _
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ (∑ g ∈ d.divisors, (2 * (M : ℝ))) / (d : ℝ) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            apply Finset.sum_le_sum
            intro g hg
            have hgdvd : g ∣ d := (Nat.mem_divisors.mp hg).1
            have hg1 : 1 ≤ g := Nat.pos_of_dvd_of_pos hgdvd hd1
            have hgle : (g : ℝ) ≤ (M : ℝ) :=
              (by exact_mod_cast Nat.le_of_dvd hd1 hgdvd : (g : ℝ) ≤ (d : ℝ)).trans hd_le_M
            have hfil : ((Finset.Ioc M (2 * M)).filter (fun m => g ∣ m)) =
                ((Finset.Ioc M (2 * M)).filter (fun m => m % g = 0)) := by
              ext m; simp [Nat.dvd_iff_mod_eq_zero]
            rw [hfil]
            have hcard := card_Ioc_mod_eq_le M g 0 hg1
            have hgpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
            have hmul : (g : ℝ) * ((M : ℝ) / (g : ℝ) + 1) = (M : ℝ) + (g : ℝ) := by
              field_simp [hgpos.ne']
            nlinarith [mul_le_mul_of_nonneg_left hcard hgpos.le]
        _ = 2 * (M : ℝ) * (tau d : ℝ) / (d : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; unfold tau; ring
    calc
      ∑ m ∈ Finset.Ioc M (2 * M),
          (((Finset.Ioc L (2 * L)).filter (fun n => d ∣ (N - m * n))).card : ℝ)
        ≤ 2 * (L : ℝ) * ∑ m ∈ Finset.Ioc M (2 * M), ((Nat.gcd d m : ℝ) / (d : ℝ)) := by
          apply h1.trans_eq
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro m _; ring
      _ ≤ 2 * (L : ℝ) * (2 * (M : ℝ) * (tau d : ℝ) / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 4 * ((M * L : ℕ) : ℝ) * (tau d : ℝ) / (d : ℝ) := by push_cast; ring
  have hML_pos : (0 : ℝ) < ((M * L : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hML_pos]
  have hsum_d :
      ∑ d ∈ Finset.Icc 1 Dcut, ((tau d : ℝ) ^ (P * R)) *
          (4 * ((M * L : ℕ) : ℝ) * (tau d : ℝ) / (d : ℝ)) =
        4 * ((M * L : ℕ) : ℝ) * ∑ d ∈ Finset.Icc 1 Dcut, ((tau d : ℝ) ^ Q) / (d : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro d _
    dsimp [Q]; rw [pow_succ]; ring
  have hsum_Q : ∑ d ∈ Finset.Icc 1 Dcut, ((tau d : ℝ) ^ Q) / (d : ℝ) ≤
      (2 * Real.log (N : ℝ)) ^ E := by
    have h1 := sum_tau_pow_div_le Q Dcut hDcut_ge1
    have hlogD : 1 + Real.log (Dcut : ℝ) ≤ 2 * Real.log (N : ℝ) := by
      have hle : Real.log (Dcut : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by exact_mod_cast hDcut_ge1) (by exact_mod_cast hDcut_le_N)
      linarith
    exact h1.trans (pow_le_pow_left₀ (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ Dcut by exact_mod_cast hDcut_ge1)]) hlogD E)
  calc
    ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc L (2 * L),
        (if m * n < N then (tau (N - m * n) : ℝ) ^ P else 0)
      ≤ CL * ∑ d ∈ Finset.Icc 1 Dcut, ((tau d : ℝ) ^ (P * R)) *
          ∑ m ∈ Finset.Ioc M (2 * M),
            (((Finset.Ioc L (2 * L)).filter (fun n => d ∣ (N - m * n))).card : ℝ) := hinner
    _ ≤ CL * ∑ d ∈ Finset.Icc 1 Dcut, ((tau d : ℝ) ^ (P * R)) *
          (4 * ((M * L : ℕ) : ℝ) * (tau d : ℝ) / (d : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hCL.le
        apply Finset.sum_le_sum; intro d hd
        exact mul_le_mul_of_nonneg_left (hd_inner d hd) (by positivity)
    _ = CL * (4 * ((M * L : ℕ) : ℝ) * ∑ d ∈ Finset.Icc 1 Dcut, ((tau d : ℝ) ^ Q) / (d : ℝ)) := by
        rw [hsum_d]
    _ ≤ CL * (4 * ((M * L : ℕ) : ℝ) * (2 * Real.log (N : ℝ)) ^ E) := by gcongr
    _ = (4 * CL * (2 ^ E)) * (Real.log (N : ℝ)) ^ E * ((M * L : ℕ) : ℝ) := by
        rw [mul_pow]; ring

end Z9DivisorMoments
