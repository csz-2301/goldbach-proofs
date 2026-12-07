import Mathlib
import Conjectures.Goldbach.SingleNGeneral2sEnergyGrh.FareySingularSeries

/-!
Farey arc partition of `[-1/(Q+1), 1 - 1/(Q+1)]`, auxiliary Moebius-totient sums,
and exact comb singular-series CRT factorization for arbitrary even `q ≥ 2`.
-/

open Complex Real MeasureTheory Set Filter Finset
open scoped BigOperators

noncomputable section

namespace SingleN2sMain

/-- Helper bound `∑_{d ≤ M} μ(d)^2 / (d φ(d)) ≤ 3`. -/
lemma sum_mu_sq_div_mul_totient_le (M : ℕ) :
    ∑ d ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius d : ℝ) ^ 2) / ((d : ℝ) * (Nat.totient d : ℝ)) ≤ 3 := by
  have hle_phi : ∀ d ∈ Finset.Icc 1 M,
      ((ArithmeticFunction.moebius d : ℝ) ^ 2) / ((d : ℝ) * (Nat.totient d : ℝ)) ≤
      if d % 2 = 1 then ((ArithmeticFunction.moebius d : ℝ) ^ 2) / (Nat.totient d : ℝ) ^ 2
      else if (d / 2) % 2 = 1 then
        (1 / 2 : ℝ) * (((ArithmeticFunction.moebius (d / 2) : ℝ) ^ 2) / (Nat.totient (d / 2) : ℝ) ^ 2)
      else 0 := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have htot_le : (Nat.totient d : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.totient_le d
    have htot_pos : (0 : ℝ) < (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd1
    split_ifs with hodd hhalf
    · rw [sq (Nat.totient d : ℝ)]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos htot_pos htot_pos) (mul_le_mul_of_nonneg_right htot_le htot_pos.le)
    · by_cases hsq : Squarefree d
      · have h2d : 2 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
        have hcop2 : Nat.Coprime 2 (d / 2) := Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 =>
          Nat.prime_two.not_isUnit (hsq 2 (by rw [← Nat.mul_div_cancel' h2d]; exact mul_dvd_mul_left 2 h2))
        have htot2 : Nat.totient 2 = 1 := by decide
        have htot_eq : Nat.totient d = Nat.totient (d / 2) := by
          conv_lhs => rw [← Nat.mul_div_cancel' h2d]
          rw [Nat.totient_mul hcop2, htot2, one_mul]
        have hd_eq : (d : ℝ) = 2 * ((d / 2 : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' h2d).symm
        have hsq2 : Squarefree (d / 2) := hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd h2d)
        have hμ1 : (ArithmeticFunction.moebius d : ℝ) ^ 2 = 1 := by
          have h := ArithmeticFunction.moebius_apply_of_squarefree hsq
          rw [h]; push_cast; rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
        have hμ2 : (ArithmeticFunction.moebius (d / 2) : ℝ) ^ 2 = 1 := by
          have h := ArithmeticFunction.moebius_apply_of_squarefree hsq2
          rw [h]; push_cast; rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
        rw [hμ1, hμ2, htot_eq, hd_eq]
        have htot2_le : (Nat.totient (d / 2) : ℝ) ≤ ((d / 2 : ℕ) : ℝ) := by exact_mod_cast Nat.totient_le _
        have htot2_pos : (0 : ℝ) < (Nat.totient (d / 2) : ℝ) := by
          exact_mod_cast Nat.totient_pos.mpr (Nat.div_pos (Nat.le_of_dvd hd1 h2d) (by norm_num))
        rw [show (1 / 2 : ℝ) * (1 / (Nat.totient (d / 2) : ℝ) ^ 2) = 1 / (2 * (Nat.totient (d / 2) : ℝ) ^ 2) by ring]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith only [htot2_le, htot2_pos])
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp; positivity
    · have hnot_sq : ¬ Squarefree d := by
        intro hsq
        have h4 : 4 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
        exact Nat.prime_two.not_isUnit (hsq 2 (by simpa using h4))
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sq]; simp
  refine (Finset.sum_le_sum hle_phi).trans ?_
  rw [Finset.sum_ite]
  have h1 := sum_odd_mu_sq_div_totient_sq_lt M
  have h2 : ∑ d ∈ (Finset.Icc 1 M).filter (fun d => ¬ d % 2 = 1),
      (if (d / 2) % 2 = 1 then
        (1 / 2 : ℝ) * (((ArithmeticFunction.moebius (d / 2) : ℝ) ^ 2) / (Nat.totient (d / 2) : ℝ) ^ 2)
      else 0) ≤ 3 / 4 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
    have hinj : ∑ d ∈ ((Finset.Icc 1 M).filter (fun d => ¬ d % 2 = 1)).filter (fun d => (d / 2) % 2 = 1),
        ((ArithmeticFunction.moebius (d / 2) : ℝ) ^ 2) / (Nat.totient (d / 2) : ℝ) ^ 2 ≤
        ∑ m ∈ (Finset.Icc 1 M).filter (fun m => m % 2 = 1),
          ((ArithmeticFunction.moebius m : ℝ) ^ 2) / (Nat.totient m : ℝ) ^ 2 := by
      calc _ = ∑ m ∈ (((Finset.Icc 1 M).filter (fun d => ¬ d % 2 = 1)).filter (fun d => (d / 2) % 2 = 1)).image (fun d => d / 2),
            ((ArithmeticFunction.moebius m : ℝ) ^ 2) / (Nat.totient m : ℝ) ^ 2 := by
              symm; refine Finset.sum_image fun a ha b hb hab => ?_
              have ha' := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
              have hb' := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
              omega
        _ ≤ _ := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun _ _ _ => by positivity)
              obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hm
              have h1' := Finset.mem_filter.mp hd
              have h2' := Finset.mem_filter.mp h1'.1
              have h3' := Finset.mem_Icc.mp h2'.1
              exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h1'.2⟩
    linarith [h1, hinj]
  linarith

/-- Squarefree Euler ratio `m / φ(m) = ∑_{d ∣ m} μ(d)^2 / φ(d)` for every squarefree `m`. -/
lemma squarefree_div_totient_eq_sum {m : ℕ} (hm : Squarefree m) :
    (m : ℝ) / (Nat.totient m : ℝ) =
      ∑ d ∈ m.divisors, ((ArithmeticFunction.moebius d : ℝ) ^ 2) / (Nat.totient d : ℝ) := by
  have h1 : (m : ℝ) = ∏ p ∈ m.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast (Nat.prod_primeFactors_of_squarefree hm).symm
  have h2 : (Nat.totient m : ℝ) = ∏ p ∈ m.primeFactors, ((p : ℝ) - 1) := by
    have hprod : Nat.totient m = ∏ p ∈ m.primeFactors, (p - 1) := by
      have hm_eq := (Nat.prod_primeFactors_of_squarefree hm).symm
      have htot_prod : ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) →
          Nat.totient (∏ p ∈ s, p) = ∏ p ∈ s, (p - 1) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert p s hp ih =>
          intro hpr
          rw [Finset.prod_insert hp, Finset.prod_insert hp]
          have hpp : Nat.Prime p := hpr p (Finset.mem_insert_self p s)
          have hcop : Nat.Coprime p (∏ q ∈ s, q) := Nat.Coprime.prod_right fun q hq =>
            (Nat.coprime_primes hpp (hpr q (Finset.mem_insert_of_mem hq))).mpr (fun heq => hp (heq ▸ hq))
          rw [Nat.totient_mul hcop, Nat.totient_prime hpp, ih fun q hq => hpr q (Finset.mem_insert_of_mem hq)]
      conv_lhs => rw [hm_eq]
      exact htot_prod m.primeFactors fun p hp => (Nat.mem_primeFactors.mp hp).1
    rw [hprod, Nat.cast_prod]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Nat.cast_sub (Nat.mem_primeFactors.mp hp).1.one_le, Nat.cast_one]
  rw [h1, h2, ← Finset.prod_div_distrib]
  have hstep : ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) =
      ∏ p ∈ m.primeFactors, (1 + (1 : ℝ) / ((p : ℝ) - 1)) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
    field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]; ring
  rw [hstep, Finset.prod_one_add]
  refine Finset.sum_bij (fun s _ => ∏ p ∈ s, p) (fun s hs => ?_) (fun s₁ hs₁ s₂ hs₂ heq => ?_) (fun d hd => ?_) (fun s hs => ?_)
  · have hsub : s ⊆ m.primeFactors := Finset.mem_powerset.mp hs
    have hdvd : (∏ p ∈ s, p) ∣ m := by
      rw [← Nat.prod_primeFactors_of_squarefree hm]
      exact Finset.prod_dvd_prod_of_subset s m.primeFactors id hsub
    exact Nat.mem_divisors.mpr ⟨hdvd, hm.ne_zero⟩
  · have hsub1 := Finset.mem_powerset.mp hs₁
    have hsub2 := Finset.mem_powerset.mp hs₂
    ext p; constructor <;> intro hp
    · have hpp := (Nat.mem_primeFactors.mp (hsub1 hp)).1
      have hdvd : p ∣ ∏ q ∈ s₂, q := heq ▸ Finset.dvd_prod_of_mem _ hp
      obtain ⟨q, hq, hpq⟩ := hpp.prime.exists_mem_finset_dvd hdvd
      have hqp := (Nat.mem_primeFactors.mp (hsub2 hq)).1
      rwa [(Nat.prime_dvd_prime_iff_eq hpp hqp).mp hpq]
    · have hpp := (Nat.mem_primeFactors.mp (hsub2 hp)).1
      have hdvd : p ∣ ∏ q ∈ s₁, q := heq.symm ▸ Finset.dvd_prod_of_mem _ hp
      obtain ⟨q, hq, hpq⟩ := hpp.prime.exists_mem_finset_dvd hdvd
      have hqp := (Nat.mem_primeFactors.mp (hsub1 hq)).1
      rwa [(Nat.prime_dvd_prime_iff_eq hpp hqp).mp hpq]
  · have hdm := (Nat.mem_divisors.mp hd).1
    have hsqd : Squarefree d := hm.squarefree_of_dvd hdm
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hdm hm.ne_zero),
      Nat.prod_primeFactors_of_squarefree hsqd⟩
  · have hsub := Finset.mem_powerset.mp hs
    have hpr : ∀ p ∈ s, Nat.Prime p := fun p hp => (Nat.mem_primeFactors.mp (hsub hp)).1
    have hsq : Squarefree (∏ p ∈ s, p) := hm.squarefree_of_dvd (by
      rw [← Nat.prod_primeFactors_of_squarefree hm]; exact Finset.prod_dvd_prod_of_subset s m.primeFactors id hsub)
    have hμ : (ArithmeticFunction.moebius (∏ p ∈ s, p) : ℝ) ^ 2 = 1 := by
      have h := ArithmeticFunction.moebius_apply_of_squarefree hsq
      rw [h]; push_cast; rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    have htot_s : (Nat.totient (∏ p ∈ s, p) : ℝ) = ∏ p ∈ s, ((p : ℝ) - 1) := by
      have htot_prod : ∀ t : Finset ℕ, (∀ p ∈ t, Nat.Prime p) →
          Nat.totient (∏ p ∈ t, p) = ∏ p ∈ t, (p - 1) := by
        intro t
        induction t using Finset.induction_on with
        | empty => intro _; simp
        | insert p t hp ih =>
          intro hpt
          rw [Finset.prod_insert hp, Finset.prod_insert hp]
          have hpp : Nat.Prime p := hpt p (Finset.mem_insert_self p t)
          have hcop : Nat.Coprime p (∏ q ∈ t, q) := Nat.Coprime.prod_right fun q hq =>
            (Nat.coprime_primes hpp (hpt q (Finset.mem_insert_of_mem hq))).mpr (fun heq => hp (heq ▸ hq))
          rw [Nat.totient_mul hcop, Nat.totient_prime hpp, ih fun q hq => hpt q (Finset.mem_insert_of_mem hq)]
      rw [htot_prod s hpr, Nat.cast_prod]
      refine Finset.prod_congr rfl fun p hp => by rw [Nat.cast_sub (hpr p hp).one_le, Nat.cast_one]
    rw [hμ, htot_s, Finset.prod_div_distrib, Finset.prod_const_one]

/-- Exact linear upper bound `∑_{r ≤ M} μ(r)^2 * r / φ(r) ≤ 3 * M` (zero log factor!). -/
lemma sum_mu_sq_mul_self_div_totient_le (M : ℕ) :
    ∑ r ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius r : ℝ) ^ 2) * (r : ℝ) / (Nat.totient r : ℝ) ≤
      3 * (M : ℝ) := by
  have h1 :
      ∑ r ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius r : ℝ) ^ 2) * (r : ℝ) / (Nat.totient r : ℝ) ≤
      ∑ r ∈ Finset.Icc 1 M, ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius d : ℝ) ^ 2) / (Nat.totient d : ℝ) := by
    refine Finset.sum_le_sum fun r _ => ?_
    by_cases hsq : Squarefree r
    · have hμ : (ArithmeticFunction.moebius r : ℝ) ^ 2 = 1 := by
        have h := ArithmeticFunction.moebius_apply_of_squarefree hsq
        rw [h]; push_cast; rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      rw [hμ, one_mul, squarefree_div_totient_eq_sum hsq]
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
      exact Finset.sum_nonneg fun _ _ => by positivity
  have h2 :
      ∑ r ∈ Finset.Icc 1 M, ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius d : ℝ) ^ 2) / (Nat.totient d : ℝ) ≤
      (M : ℝ) * ∑ d ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius d : ℝ) ^ 2) / ((d : ℝ) * (Nat.totient d : ℝ)) := by
    have hrewrite :
        ∑ r ∈ Finset.Icc 1 M, ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius d : ℝ) ^ 2) / (Nat.totient d : ℝ) =
        ∑ d ∈ Finset.Icc 1 M, (((Finset.Icc 1 M).filter (fun r => d ∣ r)).card : ℝ) *
          (((ArithmeticFunction.moebius d : ℝ) ^ 2) / (Nat.totient d : ℝ)) := by
      have hstep : ∀ r ∈ Finset.Icc 1 M,
          ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius d : ℝ) ^ 2) / (Nat.totient d : ℝ) =
          ∑ d ∈ Finset.Icc 1 M, if d ∣ r then ((ArithmeticFunction.moebius d : ℝ) ^ 2) / (Nat.totient d : ℝ) else 0 := by
        intro r hr
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hrM : r ≤ M := (Finset.mem_Icc.mp hr).2
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext d; simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨hdr, _⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos hdr hr1, (Nat.le_of_dvd hr1 hdr).trans hrM⟩, hdr⟩
        · rintro ⟨_, hdr⟩; exact ⟨hdr, by omega⟩
      rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hrewrite, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hcard : ((Finset.Icc 1 M).filter (fun r => d ∣ r)).card ≤ M / d := by
      have hinj : ((Finset.Icc 1 M).filter (fun r => d ∣ r)).card =
          (((Finset.Icc 1 M).filter (fun r => d ∣ r)).image (fun r => r / d)).card := by
        symm; refine Finset.card_image_of_injOn fun a ha b hb hab => ?_
        have hda := (Finset.mem_filter.mp ha).2
        have hdb := (Finset.mem_filter.mp hb).2
        rw [← Nat.mul_div_cancel' hda, ← Nat.mul_div_cancel' hdb, hab]
      rw [hinj]
      refine (Finset.card_le_card (t := Finset.Icc 1 (M / d)) fun k hk => ?_).trans (by simp [Nat.card_Icc])
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hk
      have hrf := Finset.mem_filter.mp hr
      have hrI := Finset.mem_Icc.mp hrf.1
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hrI.1 hrf.2) hd1, Nat.div_le_div_right hrI.2⟩
    have hcardR : (((Finset.Icc 1 M).filter (fun r => d ∣ r)).card : ℝ) ≤ (M : ℝ) / (d : ℝ) := by
      have h1' : (((Finset.Icc 1 M).filter (fun r => d ∣ r)).card : ℝ) ≤ ((M / d : ℕ) : ℝ) := by exact_mod_cast hcard
      have h2' : ((M / d : ℕ) : ℝ) ≤ (M : ℝ) / (d : ℝ) := by
        rw [le_div_iff₀ hdpos]; exact_mod_cast Nat.div_mul_le_self M d
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcardR (show (0 : ℝ) ≤ ((ArithmeticFunction.moebius d : ℝ) ^ 2) / (Nat.totient d : ℝ) by positivity)
    calc _ ≤ (M : ℝ) / (d : ℝ) * (((ArithmeticFunction.moebius d : ℝ) ^ 2) / (Nat.totient d : ℝ)) := hmul
      _ = (M : ℝ) * (((ArithmeticFunction.moebius d : ℝ) ^ 2) / ((d : ℝ) * (Nat.totient d : ℝ))) := by ring
  exact (h1.trans h2).trans ((mul_le_mul_of_nonneg_left (sum_mu_sq_div_mul_totient_le M) (Nat.cast_nonneg M)).trans_eq (by ring))

/-- Recursive construction of Farey arcs `(c, r, leftMed, rightMed)` from `fareyList Q`. -/
def fareyArcsAux (leftMed : ℝ) : List (ℕ × ℕ) → List (ℕ × ℕ × ℝ × ℝ)
  | [] => []
  | [_] => []
  | x :: y :: rest =>
      let rightMed : ℝ := ((x.1 + y.1 : ℕ) : ℝ) / ((x.2 + y.2 : ℕ) : ℝ)
      (x.1, x.2, leftMed, rightMed) :: fareyArcsAux rightMed (y :: rest)

/-- Farey arcs partitioning `[-1/(Q+1), 1 - 1/(Q+1)]`, one per reduced `0 ≤ c < r ≤ Q`. -/
def fareyArcs (Q : ℕ) : List (ℕ × ℕ × ℝ × ℝ) :=
  fareyArcsAux (-(1 / ((Q : ℝ) + 1))) (fareyList Q)

/-- Clean 12-line interval integral telescoping over ANY contiguous list of intervals `[L_i, R_i]`. -/
lemma integral_eq_list_sum_of_chain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E) :
    ∀ (arcs : List (ℕ × ℕ × ℝ × ℝ)) (a b : ℝ),
      (∀ t ∈ arcs, IntervalIntegrable f volume t.2.2.1 t.2.2.2) →
      arcs ≠ [] →
      (∀ t, arcs.head? = some t → t.2.2.1 = a) →
      (∀ t, arcs.getLast? = some t → t.2.2.2 = b) →
      arcs.IsChain (fun t₁ t₂ => t₁.2.2.2 = t₂.2.2.1) →
      ∫ α in a..b, f α = (arcs.map fun t => ∫ α in t.2.2.1..t.2.2.2, f α).sum := by
  intro arcs
  induction arcs with
  | nil => intro _ _ _ hne; exact absurd rfl hne
  | cons t ts ih =>
    intro a b hint _ hhead hlast hchain
    have ha : t.2.2.1 = a := hhead t rfl
    cases ts with
    | nil =>
      have hb : t.2.2.2 = b := hlast t rfl
      simp [ha, hb]
    | cons t' rest =>
      have hrel := List.isChain_cons_cons.mp hchain
      have hlast' : ∀ u, (t' :: rest).getLast? = some u → u.2.2.2 = b := fun u hu =>
        hlast u (by rwa [List.getLast?_cons_cons])
      have hrec := ih t.2.2.2 b (fun u hu => hint u (List.mem_cons_of_mem _ hu)) (List.cons_ne_nil _ _)
        (fun u hu => by simp at hu; subst hu; exact hrel.1.symm) hlast' hrel.2
      have hint_rest : IntervalIntegrable f volume t.2.2.2 b := by
        -- Prove IntervalIntegrable by induction on the same chain!
        clear hrec ih
        suffices ∀ (xs : List (ℕ × ℕ × ℝ × ℝ)) (x y : ℝ),
            (∀ u ∈ xs, IntervalIntegrable f volume u.2.2.1 u.2.2.2) →
            xs ≠ [] → (∀ u, xs.head? = some u → u.2.2.1 = x) →
            (∀ u, xs.getLast? = some u → u.2.2.2 = y) →
            xs.IsChain (fun u₁ u₂ => u₁.2.2.2 = u₂.2.2.1) →
            IntervalIntegrable f volume x y from
          this (t' :: rest) t.2.2.2 b (fun u hu => hint u (List.mem_cons_of_mem _ hu)) (List.cons_ne_nil _ _)
            (fun u hu => by simp at hu; subst hu; exact hrel.1.symm) hlast' hrel.2
        intro xs
        induction xs with
        | nil => intro _ _ _ hne; exact absurd rfl hne
        | cons u us ihu =>
          intro x y hu_int _ hu_h hu_l hu_c
          have hx : u.2.2.1 = x := hu_h u rfl
          cases us with
          | nil =>
            have hy : u.2.2.2 = y := hu_l u rfl
            rw [← hx, ← hy]; exact hu_int u List.mem_cons_self
          | cons v vs =>
            have hrc := List.isChain_cons_cons.mp hu_c
            have h1 : IntervalIntegrable f volume x u.2.2.2 := by rw [← hx]; exact hu_int u List.mem_cons_self
            have h2 := ihu u.2.2.2 y (fun w hw => hu_int w (List.mem_cons_of_mem _ hw)) (List.cons_ne_nil _ _)
              (fun w hw => by simp at hw; subst hw; exact hrc.1.symm)
              (fun w hw => hu_l w (by rwa [List.getLast?_cons_cons])) hrc.2
            exact h1.trans h2
      have h1 : IntervalIntegrable f volume a t.2.2.2 := by rw [← ha]; exact hint t List.mem_cons_self
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 hint_rest, hrec, ← ha]
      simp

/-- Properties of `fareyArcs Q` for every `Q ≥ 1`. -/
structure FareyArcsProps (Q : ℕ) : Prop where
  nonempty : fareyArcs Q ≠ []
  head_left : ∀ t, (fareyArcs Q).head? = some t → t.2.2.1 = -(1 / ((Q : ℝ) + 1))
  last_right : ∀ t, (fareyArcs Q).getLast? = some t → t.2.2.2 = 1 - 1 / ((Q : ℝ) + 1)
  chain : (fareyArcs Q).IsChain (fun t₁ t₂ => t₁.2.2.2 = t₂.2.2.1)
  valid : ∀ t ∈ fareyArcs Q,
    1 ≤ t.2.1 ∧ t.2.1 ≤ Q ∧ t.1 < t.2.1 ∧ Nat.Coprime t.1 t.2.1 ∧
    1 / (2 * (t.2.1 : ℝ) * (Q : ℝ)) ≤ (t.1 : ℝ) / (t.2.1 : ℝ) - t.2.2.1 ∧
    (t.1 : ℝ) / (t.2.1 : ℝ) - t.2.2.1 ≤ 1 / ((t.2.1 : ℝ) * (Q : ℝ)) ∧
    1 / (2 * (t.2.1 : ℝ) * (Q : ℝ)) ≤ t.2.2.2 - (t.1 : ℝ) / (t.2.1 : ℝ) ∧
    t.2.2.2 - (t.1 : ℝ) / (t.2.1 : ℝ) ≤ 1 / ((t.2.1 : ℝ) * (Q : ℝ)) ∧
    -(1 / ((Q : ℝ) + 1)) ≤ t.2.2.1 ∧ t.2.2.2 ≤ 1 - 1 / ((Q : ℝ) + 1)
  nodup_cr : ((fareyArcs Q).map fun t => (t.1, t.2.1)).Nodup
  mem_cr : ∀ c r : ℕ, (c, r) ∈ (fareyArcs Q).map (fun t => (t.1, t.2.1)) ↔
    1 ≤ r ∧ r ≤ Q ∧ c < r ∧ Nat.Coprime c r

private lemma fareyArcsAux_chain (L : List (ℕ × ℕ)) (a : ℝ) :
    (fareyArcsAux a L).IsChain (fun t₁ t₂ => t₁.2.2.2 = t₂.2.2.1) := by
  induction L generalizing a with
  | nil => simp [fareyArcsAux]
  | cons x xs ih =>
    cases xs with
    | nil => simp [fareyArcsAux]
    | cons y rest =>
      cases rest with
      | nil => simp [fareyArcsAux]
      | cons z rest' =>
        dsimp only [fareyArcsAux]
        rw [List.isChain_cons_cons]
        exact ⟨rfl, ih _⟩

private lemma fareyArcsAux_map_cr (L : List (ℕ × ℕ)) (a : ℝ) :
    (fareyArcsAux a L).map (fun t => (t.1, t.2.1)) = L.dropLast := by
  induction L generalizing a with
  | nil => simp [fareyArcsAux]
  | cons x xs ih =>
    cases xs with
    | nil => simp [fareyArcsAux]
    | cons y rest =>
      simp only [fareyArcsAux, List.map_cons, List.dropLast_cons_of_ne_nil (List.cons_ne_nil y rest)]
      rw [ih]

private lemma fareyArcsAux_last_right {Q : ℕ} (hQ : 1 ≤ Q) :
    ∀ (L : List (ℕ × ℕ)) (a : ℝ),
      L.getLast? = some (1, 1) →
      (∀ z ∈ L, 1 ≤ z.2 ∧ z.2 ≤ Q ∧ z.1 ≤ z.2 ∧ Nat.Coprime z.1 z.2) →
      L.IsChain (fun x y => y.1 * x.2 = x.1 * y.2 + 1 ∧ Q < x.2 + y.2) →
      ∀ t, (fareyArcsAux a L).getLast? = some t → t.2.2.2 = 1 - 1 / ((Q : ℝ) + 1) := by
  intro L
  induction L with
  | nil => intro _ _ _ _ _ ht; simp [fareyArcsAux] at ht
  | cons x xs ih =>
    cases xs with
    | nil => intro _ _ _ _ _ ht; simp [fareyArcsAux] at ht
    | cons y rest =>
      intro a hlast hval hadj t ht
      have hrel := List.isChain_cons_cons.mp hadj
      cases rest with
      | nil =>
        have hy : y = (1, 1) := by simp at hlast; exact hlast
        subst hy
        have hx := hval x List.mem_cons_self
        have hxy := hrel.1
        have hx2 : x.2 = Q := by simp at hxy; omega
        have hx1 : x.1 = Q - 1 := by simp at hxy; omega
        simp only [fareyArcsAux, List.getLast?_singleton, Option.some.injEq] at ht
        subst ht
        dsimp only
        rw [hx1, hx2, Nat.sub_add_cancel hQ]
        push_cast
        have hQ1 : (Q : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hQ1]; ring
      | cons z rest' =>
        have ht' : (fareyArcsAux (((x.1 + y.1 : ℕ) : ℝ) / ((x.2 + y.2 : ℕ) : ℝ)) (y :: z :: rest')).getLast? = some t := by
          dsimp only [fareyArcsAux] at ht
          rwa [List.getLast?_cons_cons] at ht
        exact ih _ (by rwa [List.getLast?_cons_cons] at hlast)
          (fun w hw => hval w (List.mem_cons_of_mem _ hw)) hrel.2 t ht'

private lemma fareyArcsAux_valid_step {Q : ℕ} (hQ : 1 ≤ Q) :
    ∀ (L : List (ℕ × ℕ)) (a : ℝ),
      (∀ z ∈ L, 1 ≤ z.2 ∧ z.2 ≤ Q ∧ z.1 ≤ z.2 ∧ Nat.Coprime z.1 z.2) →
      L.IsChain (fun x y => y.1 * x.2 = x.1 * y.2 + 1 ∧ Q < x.2 + y.2) →
      (∀ x xs, L = x :: xs →
        1 / (2 * (x.2 : ℝ) * (Q : ℝ)) ≤ (x.1 : ℝ) / (x.2 : ℝ) - a ∧
        (x.1 : ℝ) / (x.2 : ℝ) - a ≤ 1 / ((x.2 : ℝ) * (Q : ℝ)) ∧
        -(1 / ((Q : ℝ) + 1)) ≤ a) →
      ∀ t ∈ fareyArcsAux a L,
        1 ≤ t.2.1 ∧ t.2.1 ≤ Q ∧ t.1 < t.2.1 ∧ Nat.Coprime t.1 t.2.1 ∧
        1 / (2 * (t.2.1 : ℝ) * (Q : ℝ)) ≤ (t.1 : ℝ) / (t.2.1 : ℝ) - t.2.2.1 ∧
        (t.1 : ℝ) / (t.2.1 : ℝ) - t.2.2.1 ≤ 1 / ((t.2.1 : ℝ) * (Q : ℝ)) ∧
        1 / (2 * (t.2.1 : ℝ) * (Q : ℝ)) ≤ t.2.2.2 - (t.1 : ℝ) / (t.2.1 : ℝ) ∧
        t.2.2.2 - (t.1 : ℝ) / (t.2.1 : ℝ) ≤ 1 / ((t.2.1 : ℝ) * (Q : ℝ)) ∧
        -(1 / ((Q : ℝ) + 1)) ≤ t.2.2.1 ∧ t.2.2.2 ≤ 1 - 1 / ((Q : ℝ) + 1) := by
  intro L
  induction L with
  | nil => intro _ _ _ _ _ ht; simp [fareyArcsAux] at ht
  | cons x xs ih =>
    cases xs with
    | nil => intro _ _ _ _ _ ht; simp [fareyArcsAux] at ht
    | cons y rest =>
      intro a hval hadj ha t ht
      have hrel := List.isChain_cons_cons.mp hadj
      have hxy := hrel.1
      have hx := hval x List.mem_cons_self
      have hy := hval y (List.mem_cons_of_mem _ List.mem_cons_self)
      have ha' := ha x (y :: rest) rfl
      have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
      have hx2pos : (0 : ℝ) < (x.2 : ℝ) := by exact_mod_cast hx.1
      have hy2pos : (0 : ℝ) < (y.2 : ℝ) := by exact_mod_cast hy.1
      have hsum_lo : (Q : ℝ) < (x.2 : ℝ) + (y.2 : ℝ) := by exact_mod_cast hxy.2
      have hsum_hi : (x.2 : ℝ) + (y.2 : ℝ) ≤ 2 * (Q : ℝ) := by
        have h1 : (x.2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hx.2.1
        have h2 : (y.2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hy.2.1
        linarith
      have hdetR : (y.1 : ℝ) * (x.2 : ℝ) - (x.1 : ℝ) * (y.2 : ℝ) = 1 := by
        have h : (y.1 : ℝ) * (x.2 : ℝ) = (x.1 : ℝ) * (y.2 : ℝ) + 1 := by exact_mod_cast hxy.1
        linarith
      let m : ℝ := ((x.1 + y.1 : ℕ) : ℝ) / ((x.2 + y.2 : ℕ) : ℝ)
      have hm_diff_x : m - (x.1 : ℝ) / (x.2 : ℝ) = 1 / ((x.2 : ℝ) * ((x.2 : ℝ) + (y.2 : ℝ))) := by
        dsimp only [m]; push_cast
        rw [div_sub_div _ _ (by positivity) hx2pos.ne', div_eq_div_iff (by positivity) (by positivity)]
        linear_combination ((x.2 : ℝ) * ((x.2 : ℝ) + (y.2 : ℝ))) * hdetR
      have hm_diff_y : (y.1 : ℝ) / (y.2 : ℝ) - m = 1 / ((y.2 : ℝ) * ((x.2 : ℝ) + (y.2 : ℝ))) := by
        dsimp only [m]; push_cast
        rw [div_sub_div _ _ hy2pos.ne' (by positivity), div_eq_div_iff (by positivity) (by positivity)]
        linear_combination ((y.2 : ℝ) * ((x.2 : ℝ) + (y.2 : ℝ))) * hdetR
      have hrm_lo : 1 / (2 * (x.2 : ℝ) * (Q : ℝ)) ≤ m - (x.1 : ℝ) / (x.2 : ℝ) := by
        rw [hm_diff_x]; exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith only [hsum_hi, hx2pos])
      have hrm_hi : m - (x.1 : ℝ) / (x.2 : ℝ) ≤ 1 / ((x.2 : ℝ) * (Q : ℝ)) := by
        rw [hm_diff_x]; exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith only [hsum_lo, hx2pos])
      have hlm_lo : 1 / (2 * (y.2 : ℝ) * (Q : ℝ)) ≤ (y.1 : ℝ) / (y.2 : ℝ) - m := by
        rw [hm_diff_y]; exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith only [hsum_hi, hy2pos])
      have hlm_hi : (y.1 : ℝ) / (y.2 : ℝ) - m ≤ 1 / ((y.2 : ℝ) * (Q : ℝ)) := by
        rw [hm_diff_y]; exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith only [hsum_lo, hy2pos])
      have hx1lt : x.1 < x.2 := by
        have : x.1 * y.2 + 1 = y.1 * x.2 := hxy.1.symm
        have : y.1 * x.2 ≤ y.2 * x.2 := Nat.mul_le_mul_right x.2 hy.2.2.1
        nlinarith [hy.1]
      have hm_le_top : m ≤ 1 - 1 / ((Q : ℝ) + 1) := by
        dsimp only [m]; push_cast
        rw [show 1 - 1 / ((Q : ℝ) + 1) = (Q : ℝ) / ((Q : ℝ) + 1) by field_simp [show (Q : ℝ) + 1 ≠ 0 by positivity]; ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        by_cases hy12 : y.1 = y.2
        · have hy2_eq1 : y.2 = 1 := by
            have := hy.2.2.2; rw [hy12, Nat.coprime_self] at this; exact this
          have hy1_eq1 : y.1 = 1 := by omega
          have hx2_eqQ : x.2 = Q := by omega
          have hx1_eq : x.1 = Q - 1 := by
            have h1 : x.1 * y.2 + 1 = y.1 * x.2 := hxy.1.symm
            rw [hy1_eq1, hy2_eq1] at h1
            omega
          have hx1R : (x.1 : ℝ) = (Q : ℝ) - 1 := by rw [hx1_eq, Nat.cast_sub hQ, Nat.cast_one]
          have hx2R : (x.2 : ℝ) = (Q : ℝ) := by exact_mod_cast hx2_eqQ
          have hy1R : (y.1 : ℝ) = 1 := by exact_mod_cast hy1_eq1
          have hy2R : (y.2 : ℝ) = 1 := by exact_mod_cast hy2_eq1
          rw [hx1R, hx2R, hy1R, hy2R]; linarith
        · have hy1lt : y.1 < y.2 := lt_of_le_of_ne hy.2.2.1 hy12
          have hnum2 : (x.1 + y.1 : ℕ) + 2 ≤ x.2 + y.2 := by omega
          have hnum2R : (x.1 : ℝ) + (y.1 : ℝ) + 2 ≤ (x.2 : ℝ) + (y.2 : ℝ) := by
            have : ((x.1 + y.1 : ℕ) : ℝ) + 2 ≤ ((x.2 + y.2 : ℕ) : ℝ) := by exact_mod_cast hnum2
            push_cast at this; linarith
          nlinarith only [hnum2R, hsum_hi, hQpos]
      unfold fareyArcsAux at ht
      rcases List.mem_cons.mp ht with rfl | ht_tail
      · exact ⟨hx.1, hx.2.1, hx1lt, hx.2.2.2, ha'.1, ha'.2.1, hrm_lo, hrm_hi, ha'.2.2, hm_le_top⟩
      · refine ih m (fun w hw => hval w (List.mem_cons_of_mem _ hw)) hrel.2 ?_ t ht_tail
        intro w ws heq
        injection heq with hwy _
        subst hwy
        have hm_ge : -(1 / ((Q : ℝ) + 1)) ≤ m := by
          have : 0 ≤ m := by dsimp only [m]; positivity
          linarith [show (0 : ℝ) < 1 / ((Q : ℝ) + 1) by positivity]
        exact ⟨hlm_lo, hlm_hi, hm_ge⟩

lemma fareyArcs_props {Q : ℕ} (hQ : 1 ≤ Q) : FareyArcsProps Q := by
  have hinv := fareyList_inv Q hQ
  have hL_cons : ∃ y rest, fareyList Q = (0, 1) :: y :: rest := by
    cases h : fareyList Q with
    | nil => have := hinv.head_eq; rw [h] at this; simp at this
    | cons x xs =>
      have hx : x = (0, 1) := by have := hinv.head_eq; rw [h] at this; injection this
      subst hx
      cases xs with
      | nil => have := hinv.last_eq; rw [h] at this; simp at this
      | cons y rest => exact ⟨y, rest, rfl⟩
  obtain ⟨y₀, rest₀, hfl_eq⟩ := hL_cons
  have hnonempty : fareyArcs Q ≠ [] := by unfold fareyArcs; rw [hfl_eq]; simp [fareyArcsAux]
  have hhead : ∀ t, (fareyArcs Q).head? = some t → t.2.2.1 = -(1 / ((Q : ℝ) + 1)) := by
    intro t ht; unfold fareyArcs at ht; rw [hfl_eq] at ht; simp [fareyArcsAux] at ht; subst ht; simp [one_div]
  have hlast : ∀ t, (fareyArcs Q).getLast? = some t → t.2.2.2 = 1 - 1 / ((Q : ℝ) + 1) :=
    fareyArcsAux_last_right hQ (fareyList Q) _ hinv.last_eq hinv.valid hinv.adj
  have hchain := fareyArcsAux_chain (fareyList Q) (-(1 / ((Q : ℝ) + 1)))
  have hvalid : ∀ t ∈ fareyArcs Q,
      1 ≤ t.2.1 ∧ t.2.1 ≤ Q ∧ t.1 < t.2.1 ∧ Nat.Coprime t.1 t.2.1 ∧
      1 / (2 * (t.2.1 : ℝ) * (Q : ℝ)) ≤ (t.1 : ℝ) / (t.2.1 : ℝ) - t.2.2.1 ∧
      (t.1 : ℝ) / (t.2.1 : ℝ) - t.2.2.1 ≤ 1 / ((t.2.1 : ℝ) * (Q : ℝ)) ∧
      1 / (2 * (t.2.1 : ℝ) * (Q : ℝ)) ≤ t.2.2.2 - (t.1 : ℝ) / (t.2.1 : ℝ) ∧
      t.2.2.2 - (t.1 : ℝ) / (t.2.1 : ℝ) ≤ 1 / ((t.2.1 : ℝ) * (Q : ℝ)) ∧
      -(1 / ((Q : ℝ) + 1)) ≤ t.2.2.1 ∧ t.2.2.2 ≤ 1 - 1 / ((Q : ℝ) + 1) := by
    refine fareyArcsAux_valid_step hQ (fareyList Q) _ hinv.valid hinv.adj ?_
    intro x xs heq
    rw [hfl_eq] at heq; injection heq with hx0 _
    subst hx0
    have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    refine ⟨?_, ?_, le_rfl⟩
    · simp only [Nat.cast_zero, Nat.cast_one, zero_div, zero_sub, neg_neg, mul_one]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    · simp only [Nat.cast_zero, Nat.cast_one, zero_div, zero_sub, neg_neg, one_mul]
      exact div_le_div_of_nonneg_left zero_le_one hQpos (by linarith)
  -- Strict ordering of fareyList Q gives Nodup and exact membership of dropLast!
  have hpair_lt : (fareyList Q).Pairwise (fun x y => x.1 * y.2 < y.1 * x.2) := by
    have hchain_lt : (fareyList Q).IsChain (fun x y => x.1 * y.2 < y.1 * x.2) :=
      hinv.adj.imp fun _ _ h => by omega
    -- Transitivity of x.1 * y.2 < y.1 * x.2 on positive denominators
    have haux : ∀ L : List (ℕ × ℕ),
        (∀ z ∈ L, 1 ≤ z.2) → L.IsChain (fun x y => x.1 * y.2 < y.1 * x.2) →
        L.Pairwise (fun x y => x.1 * y.2 < y.1 * x.2) := by
      intro L
      induction L with
      | nil => intro _ _; exact List.Pairwise.nil
      | cons x xs ih =>
        intro hpos hc
        cases xs with
        | nil => simp
        | cons y rest =>
          have hrel := List.isChain_cons_cons.mp hc
          have hpw := ih (fun z hz => hpos z (List.mem_cons_of_mem _ hz)) hrel.2
          rw [List.pairwise_cons]
          refine ⟨?_, hpw⟩
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hzr
          · exact hrel.1
          · have hyz : y.1 * z.2 < z.1 * y.2 := (List.pairwise_cons.mp hpw).1 z hzr
            have hy_pos : 1 ≤ y.2 := hpos y (List.mem_cons_of_mem _ List.mem_cons_self)
            have hmul : x.1 * z.2 * y.2 < z.1 * x.2 * y.2 := by
              calc x.1 * z.2 * y.2 = (x.1 * y.2) * z.2 := by ring
                _ < (y.1 * x.2) * z.2 := Nat.mul_lt_mul_of_pos_right hrel.1 (hpos z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hzr)))
                _ = (y.1 * z.2) * x.2 := by ring
                _ < (z.1 * y.2) * x.2 := Nat.mul_lt_mul_of_pos_right hyz (hpos x List.mem_cons_self)
                _ = z.1 * x.2 * y.2 := by ring
            exact Nat.lt_of_mul_lt_mul_right hmul
    exact haux (fareyList Q) (fun z hz => (hinv.valid z hz).1) hchain_lt
  have hnodup_fl : (fareyList Q).Nodup := hpair_lt.imp fun h heq => by rw [heq] at h; exact lt_irrefl _ h
  have hmap_dl : (fareyArcs Q).map (fun t => (t.1, t.2.1)) = (fareyList Q).dropLast :=
    fareyArcsAux_map_cr (fareyList Q) _
  have hnodup_cr : ((fareyArcs Q).map fun t => (t.1, t.2.1)).Nodup := by
    rw [hmap_dl]
    exact hnodup_fl.sublist (List.dropLast_sublist _)
  have hmem_cr : ∀ c r : ℕ, (c, r) ∈ (fareyArcs Q).map (fun t => (t.1, t.2.1)) ↔
      1 ≤ r ∧ r ≤ Q ∧ c < r ∧ Nat.Coprime c r := by
    intro c r
    constructor
    · intro hm
      obtain ⟨t, ht, hteq⟩ := List.mem_map.mp hm
      have htv := hvalid t ht
      have h1 : t.1 = c := congrArg Prod.fst hteq
      have h2 : t.2.1 = r := congrArg Prod.snd hteq
      rw [← h1, ← h2]
      exact ⟨htv.1, htv.2.1, htv.2.2.1, htv.2.2.2.1⟩
    · rintro ⟨hr1, hrQ, hcr, hcop⟩
      have hmem_fl : (c, r) ∈ fareyList Q := hinv.complete c r hr1 hrQ hcr.le hcop
      have hne_last : (c, r) ≠ (1, 1) := fun heq => by injection heq with hc hr; omega
      have hsplit : fareyList Q = (fareyList Q).dropLast ++ [(1, 1)] := by
        have hne : fareyList Q ≠ [] := by rw [hfl_eq]; simp
        have h1 := List.dropLast_append_getLast hne
        have h2 : (fareyList Q).getLast hne = (1, 1) := by
          have := hinv.last_eq; rw [List.getLast?_eq_some_getLast hne] at this; injection this
        rw [h2] at h1; exact h1.symm
      rw [hmap_dl]
      rw [hsplit, List.mem_append, List.mem_singleton] at hmem_fl
      exact hmem_fl.resolve_right hne_last
  exact ⟨hnonempty, hhead, hlast, hchain, hvalid, hnodup_cr, hmem_cr⟩

/-- Comb singular-series coefficient `μ(m_j) / φ(m_j)` where `m_j = (q * r) / gcd(c + r * j, q * r)`. -/
def combCoef (q r c j : ℕ) : ℝ :=
  (ArithmeticFunction.moebius ((q * r) / Nat.gcd (c + r * j) (q * r)) : ℝ) /
    (Nat.totient ((q * r) / Nat.gcd (c + r * j) (q * r)) : ℝ)

/-- If `¬ Nat.Coprime q r` and `Nat.Coprime c r`, then `combCoef q r c j = 0` for EVERY `j`! -/
lemma combCoef_eq_zero_of_not_coprime {q r c : ℕ} (hq1 : 1 ≤ q) (hr1 : 1 ≤ r)
    (hcr : Nat.Coprime c r) (hnc : ¬ Nat.Coprime q r) (j : ℕ) :
    combCoef q r c j = 0 := by
  unfold combCoef
  set g : ℕ := Nat.gcd (c + r * j) (q * r)
  set m : ℕ := (q * r) / g
  have hcop_r : Nat.Coprime (c + r * j) r := by
    rw [mul_comm r j, Nat.coprime_add_mul_right_left]; exact hcr
  have hg_eq : g = Nat.gcd (c + r * j) q := by
    dsimp only [g]
    rw [Nat.gcd_comm, hcop_r.symm.gcd_mul_right_cancel q, Nat.gcd_comm]
  have hg_dvd_q : g ∣ q := hg_eq ▸ Nat.gcd_dvd_right _ q
  have hd_ne1 : Nat.gcd q r ≠ 1 := hnc
  set p : ℕ := (Nat.gcd q r).minFac
  have hp : Nat.Prime p := Nat.minFac_prime hd_ne1
  have hpd : p ∣ Nat.gcd q r := Nat.minFac_dvd _
  have hpq : p ∣ q := hpd.trans (Nat.gcd_dvd_left q r)
  have hpr : p ∣ r := hpd.trans (Nat.gcd_dvd_right q r)
  have hp_ndvd_g : ¬ p ∣ g := by
    intro hpg
    have hpa : p ∣ c + r * j := hpg.trans (Nat.gcd_dvd_left _ _)
    have hpc : p ∣ c := (Nat.dvd_add_left (dvd_mul_of_dvd_left hpr j)).mp hpa
    exact hp.not_dvd_one (hcr.gcd_eq_one ▸ Nat.dvd_gcd hpc hpr)
  have hcop_pg : Nat.Coprime p g := hp.coprime_iff_not_dvd.mpr hp_ndvd_g
  have hp_dvd_qg : p ∣ q / g := by
    have hmul : p ∣ g * (q / g) := by rwa [Nat.mul_div_cancel' hg_dvd_q]
    exact hcop_pg.dvd_of_dvd_mul_left hmul
  have hm_eq : m = (q / g) * r := by
    dsimp only [m]
    exact (Nat.div_mul_right_comm hg_dvd_q r).symm
  have hnot_sq : ¬ Squarefree m := by
    intro hsq
    have hp2 : p * p ∣ m := by rw [hm_eq]; exact mul_dvd_mul hp_dvd_qg hpr
    exact hp.not_isUnit (hsq p hp2)
  rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sq]; simp

/-- Helper: `ramanujanSum u n` is always real (`(ramanujanSum u n).im = 0`). -/
lemma ramanujanSum_eq_ofReal_re {u : ℕ} (hu : 1 ≤ u) (n : ℕ) :
    ramanujanSum u n = ((ramanujanSum u n).re : ℂ) := by
  rw [ramanujanSum_eq_moebius_sum hu n]
  have hreal : ∑ d ∈ u.divisors, (if d ∣ n then ((d : ℝ) * (ArithmeticFunction.moebius (u / d) : ℝ) : ℂ) else 0) =
      (((∑ d ∈ u.divisors, if d ∣ n then (d : ℝ) * (ArithmeticFunction.moebius (u / d) : ℝ) else 0) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun d _ => by split_ifs <;> simp
  rw [hreal, Complex.ofReal_re]

/-- Exact sum of `combCoef q r c j ^ 2` over `j ∈ Finset.range q` when `Nat.Coprime q r`. -/
lemma comb_coef_sq_sum_coprime {q r c : ℕ} (hq1 : 1 ≤ q) (hr1 : 1 ≤ r)
    (hqr : Nat.Coprime q r) (hcr : Nat.Coprime c r) :
    ∑ j ∈ Finset.range q, (combCoef q r c j) ^ 2 =
      ((ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2) *
        ∑ u ∈ q.divisors, ((ArithmeticFunction.moebius u : ℝ) ^ 2) / (Nat.totient u : ℝ) := by
  have hterm : ∀ j : ℕ, (combCoef q r c j) ^ 2 =
      ((ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2) *
        (((ArithmeticFunction.moebius (q / Nat.gcd (c + r * j) q) : ℝ) ^ 2) /
          (Nat.totient (q / Nat.gcd (c + r * j) q) : ℝ) ^ 2) := by
    intro j
    unfold combCoef
    have hcop_r : Nat.Coprime (c + r * j) r := by rw [mul_comm r j, Nat.coprime_add_mul_right_left]; exact hcr
    have hg_eq : Nat.gcd (c + r * j) (q * r) = Nat.gcd (c + r * j) q := by
      rw [Nat.gcd_comm, hcop_r.symm.gcd_mul_right_cancel q, Nat.gcd_comm]
    have hg_dvd_q : Nat.gcd (c + r * j) q ∣ q := Nat.gcd_dvd_right _ q
    have hm_eq : (q * r) / Nat.gcd (c + r * j) (q * r) = (q / Nat.gcd (c + r * j) q) * r := by
      rw [hg_eq]; exact (Nat.div_mul_right_comm hg_dvd_q r).symm
    have hcop_ur : Nat.Coprime (q / Nat.gcd (c + r * j) q) r :=
      hqr.coprime_dvd_left (Nat.div_dvd_of_dvd hg_dvd_q)
    rw [hm_eq, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_ur, Nat.totient_mul hcop_ur]
    push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  -- Biject j ∈ range q with b = (c + r * j) % q ∈ range q (since Nat.Coprime r q)!
  haveI : NeZero q := ⟨by omega⟩
  have hbij_q :
      ∑ j ∈ Finset.range q, (((ArithmeticFunction.moebius (q / Nat.gcd (c + r * j) q) : ℝ) ^ 2) /
        (Nat.totient (q / Nat.gcd (c + r * j) q) : ℝ) ^ 2) =
      ∑ b ∈ Finset.range q, (((ArithmeticFunction.moebius (q / Nat.gcd b q) : ℝ) ^ 2) /
        (Nat.totient (q / Nat.gcd b q) : ℝ) ^ 2) := by
    refine Finset.sum_bij (fun j _ => (c + r * j) % q) (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hq1))
      (fun j₁ hj₁ j₂ hj₂ hab => ?_) (fun b hb => ?_) (fun j _ => ?_)
    · have h1 : (c + r * j₁ : ZMod q) = (c + r * j₂ : ZMod q) := by
        have := (ZMod.natCast_eq_natCast_iff' (c + r * j₁) (c + r * j₂) q).mpr hab
        simpa using this
      have h2 : (r : ZMod q) * (j₁ : ZMod q) = (r : ZMod q) * (j₂ : ZMod q) := by
        have := sub_eq_zero.mpr h1; simp only [add_sub_add_left_eq_sub] at this; exact sub_eq_zero.mp this
      have hu : IsUnit (r : ZMod q) := (ZMod.isUnit_iff_coprime r q).mpr hqr.symm
      have hjZ : (j₁ : ZMod q) = (j₂ : ZMod q) := hu.mul_left_cancel h2
      have := congrArg ZMod.val hjZ
      rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hj₁), ZMod.val_natCast_of_lt (Finset.mem_range.mp hj₂)] at this
    · have hu : IsUnit (r : ZMod q) := (ZMod.isUnit_iff_coprime r q).mpr hqr.symm
      let jZ : ZMod q := ((hu.unit⁻¹ : (ZMod q)ˣ) : ZMod q) * ((b : ZMod q) - (c : ZMod q))
      refine ⟨jZ.val, Finset.mem_range.mpr (ZMod.val_lt jZ), ?_⟩
      have heqZ : ((c + r * jZ.val : ℕ) : ZMod q) = (b : ZMod q) := by
        push_cast; rw [ZMod.natCast_zmod_val]; dsimp only [jZ]
        have hmul_u : (r : ZMod q) * ((hu.unit⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
          have h1 : ((hu.unit : (ZMod q)ˣ) : ZMod q) * ((hu.unit⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := Units.mul_inv hu.unit
          rwa [hu.unit_spec] at h1
        rw [← mul_assoc, hmul_u, one_mul, add_sub_cancel]
      have hval := congrArg ZMod.val heqZ
      rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)] at hval
    · have hgcd_mod : Nat.gcd ((c + r * j) % q) q = Nat.gcd (c + r * j) q := by
        rw [← Nat.gcd_rec, Nat.gcd_comm]
      rw [hgcd_mod]
  rw [hbij_q]
  -- Fiberwise by u = q / gcd(b, q) ∈ q.divisors! Each fiber has size φ(u)!
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun b => q / Nat.gcd b q) (t := q.divisors) (fun b _ =>
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right b q), by omega⟩)]
  refine Finset.sum_congr rfl fun u hu => ?_
  have huq : u ∣ q := (Nat.mem_divisors.mp hu).1
  have hu1 : 1 ≤ u := Nat.pos_of_dvd_of_pos huq hq1
  have hcongr : ∀ b ∈ (Finset.range q).filter (fun b => q / Nat.gcd b q = u),
      (((ArithmeticFunction.moebius (q / Nat.gcd b q) : ℝ) ^ 2) / (Nat.totient (q / Nat.gcd b q) : ℝ) ^ 2) =
      (((ArithmeticFunction.moebius u : ℝ) ^ 2) / (Nat.totient u : ℝ) ^ 2) := fun b hb => by
    rw [(Finset.mem_filter.mp hb).2]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.range q).filter (fun b => q / Nat.gcd b q = u)).card = Nat.totient u := by
    have hbij : ((Finset.range q).filter (fun b => q / Nat.gcd b q = u)).card =
        ((Finset.range u).filter (fun v => Nat.Coprime v u)).card := by
      refine Finset.card_bij (fun b _ => b / (q / u)) (fun b hb => ?_) (fun a ha b hb hab => ?_) (fun v hv => ?_)
      · have hbf := Finset.mem_filter.mp hb
        have hbq := Finset.mem_range.mp hbf.1
        have hgd : Nat.gcd b q = q / u := by
          have h1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right b q)
          rw [hbf.2] at h1
          have h2 : u * (q / u) = q := Nat.mul_div_cancel' huq
          have : Nat.gcd b q * u = (q / u) * u := by linarith
          exact Nat.eq_of_mul_eq_mul_right hu1 this
        have hqu_pos : 0 < q / u := Nat.div_pos (Nat.le_of_dvd hq1 huq) hu1
        have hqu_dvd_b : q / u ∣ b := hgd ▸ Nat.gcd_dvd_left b q
        have hlt : b / (q / u) < u := Nat.div_lt_of_lt_mul (by rwa [mul_comm, Nat.mul_div_cancel' huq])
        have hcop_vu : Nat.Coprime (b / (q / u)) u := by
          have := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right b hq1) (m := b) (n := q)
          rwa [hgd, Nat.div_div_self huq (by omega)] at this
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hcop_vu⟩
      · have haf := Finset.mem_filter.mp ha
        have hbf := Finset.mem_filter.mp hb
        have hgd_a : Nat.gcd a q = q / u := by
          have h1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right a q); rw [haf.2] at h1
          have h2 := Nat.mul_div_cancel' huq
          exact Nat.eq_of_mul_eq_mul_right hu1 (by linarith)
        have hgd_b : Nat.gcd b q = q / u := by
          have h1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right b q); rw [hbf.2] at h1
          have h2 := Nat.mul_div_cancel' huq
          exact Nat.eq_of_mul_eq_mul_right hu1 (by linarith)
        have hda : q / u ∣ a := hgd_a ▸ Nat.gcd_dvd_left a q
        have hdb : q / u ∣ b := hgd_b ▸ Nat.gcd_dvd_left b q
        rw [← Nat.mul_div_cancel' hda, ← Nat.mul_div_cancel' hdb, hab]
      · have hvf := Finset.mem_filter.mp hv
        have hvu := Finset.mem_range.mp hvf.1
        have hqu_pos : 0 < q / u := Nat.div_pos (Nat.le_of_dvd hq1 huq) hu1
        refine ⟨(q / u) * v, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, Nat.mul_div_cancel_left v hqu_pos⟩
        · calc (q / u) * v < (q / u) * u := Nat.mul_lt_mul_of_pos_left hvu hqu_pos
            _ = q := by rw [mul_comm, Nat.mul_div_cancel' huq]
        · have hgcd : Nat.gcd ((q / u) * v) q = q / u := by
            conv_lhs => arg 2; rw [← Nat.mul_div_cancel' huq, mul_comm u (q / u)]
            rw [Nat.gcd_mul_left, hvf.2.gcd_eq_one, mul_one]
          rw [hgcd, Nat.div_div_self huq (by omega)]
    rw [hbij, Nat.totient_eq_card_coprime]
    refine congrArg Finset.card (by ext v; simp [Nat.coprime_comm])
  rw [hcard]
  have htot_ne : (Nat.totient u : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hu1).ne'
  field_simp [htot_ne]

/-- Exact CRT factorization of the comb singular series for arbitrary `q ≥ 2`, `(q, r) = 1`, `(c, r) = 1`. -/
lemma comb_sing_series_factor {q r c : ℕ} (hq2 : 2 ≤ q) (hr1 : 1 ≤ r)
    (hqr : Nat.Coprime q r) (hcr : Nat.Coprime c r) (n : ℕ) :
    ∃ q' : ℕ, Nat.Coprime q' r ∧ (q * q') % r = 1 % r ∧
      ∑ j ∈ Finset.range q, (((combCoef q r c j) ^ 2 : ℝ) : ℂ) *
        e (-(((n * (c + r * j) : ℕ) : ℝ) / ((q * r : ℕ) : ℝ))) =
      (((ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2 : ℝ) : ℂ) *
        e (-(((n * (c * q') : ℕ) : ℝ) / (r : ℝ))) * (localSingSeries q n : ℂ) := by
  haveI : NeZero r := ⟨by omega⟩
  haveI : NeZero q := ⟨by omega⟩
  have hq1 : 1 ≤ q := by omega
  -- Bezout: pick q' = ((q : ZMod r)⁻¹).val and r' = ((r : ZMod q)⁻¹).val
  have hu_qr : IsUnit (q : ZMod r) := (ZMod.isUnit_iff_coprime q r).mpr hqr
  have hu_rq : IsUnit (r : ZMod q) := (ZMod.isUnit_iff_coprime r q).mpr hqr.symm
  let q' : ℕ := ((hu_qr.unit⁻¹ : (ZMod r)ˣ) : ZMod r).val
  let r' : ℕ := ((hu_rq.unit⁻¹ : (ZMod q)ˣ) : ZMod q).val
  have hqq' : (q * q') % r = 1 % r := by
    have hZ : ((q * q' : ℕ) : ZMod r) = (1 : ZMod r) := by
      push_cast; dsimp only [q']; rw [ZMod.natCast_zmod_val]
      have h1 : ((hu_qr.unit : (ZMod r)ˣ) : ZMod r) * ((hu_qr.unit⁻¹ : (ZMod r)ˣ) : ZMod r) = 1 := Units.mul_inv hu_qr.unit
      rwa [hu_qr.unit_spec] at h1
    have h1 := congrArg ZMod.val hZ
    have hv1 : (1 : ZMod r).val = 1 % r := by rw [← Nat.cast_one, ZMod.val_natCast]
    rw [ZMod.val_natCast, hv1] at h1
    exact h1
  have hrr' : (r * r') % q = 1 % q := by
    have hZ : ((r * r' : ℕ) : ZMod q) = (1 : ZMod q) := by
      push_cast; dsimp only [r']; rw [ZMod.natCast_zmod_val]
      have h1 : ((hu_rq.unit : (ZMod q)ˣ) : ZMod q) * ((hu_rq.unit⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := Units.mul_inv hu_rq.unit
      rwa [hu_rq.unit_spec] at h1
    have h1 := congrArg ZMod.val hZ
    have hv1 : (1 : ZMod q).val = 1 % q := by rw [← Nat.cast_one, ZMod.val_natCast]
    rw [ZMod.val_natCast, hv1] at h1
    exact h1
  have hcop_q'r : Nat.Coprime q' r := by
    refine (ZMod.isUnit_iff_coprime q' r).mp ?_
    dsimp only [q']; rw [ZMod.natCast_zmod_val]; exact (hu_qr.unit⁻¹).isUnit
  have hcop_r'q : Nat.Coprime r' q := by
    refine (ZMod.isUnit_iff_coprime r' q).mp ?_
    dsimp only [r']; rw [ZMod.natCast_zmod_val]; exact (hu_rq.unit⁻¹).isUnit
  refine ⟨q', hcop_q'r, hqq', ?_⟩
  -- Key CRT additive split: (q * q' + r * r' - 1) is divisible by q * r!
  have hbez : q * r ∣ (q * q' + r * r' - 1) ∧ 1 ≤ q * q' + r * r' := by
    have h1 : r ∣ q * q' + r * r' - 1 := by
      by_cases hr_eq : r = 1
      · rw [hr_eq]; exact one_dvd _
      · have hmod1 : (q * q') % r = 1 := by rw [hqq', Nat.mod_eq_of_lt (by omega)]
        have hpos : 1 ≤ q * q' := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hmod1; simp at hmod1
        have h1' : r ∣ q * q' - 1 := by
          have h := Nat.mod_add_div (q * q') r; rw [hmod1] at h; exact ⟨q * q' / r, by omega⟩
        have h2' : q * q' + r * r' - 1 = (q * q' - 1) + r * r' := by omega
        rw [h2']; exact dvd_add h1' (dvd_mul_right r r')
    have h2 : q ∣ q * q' + r * r' - 1 := by
      have hmod1 : (r * r') % q = 1 := by rw [hrr', Nat.mod_eq_of_lt (by omega)]
      have hpos : 1 ≤ r * r' := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hmod1; simp at hmod1
      have h1' : q ∣ r * r' - 1 := by
        have h := Nat.mod_add_div (r * r') q; rw [hmod1] at h; exact ⟨r * r' / q, by omega⟩
      have h2' : q * q' + r * r' - 1 = q * q' + (r * r' - 1) := by omega
      rw [h2']; exact dvd_add (dvd_mul_right q q') h1'
    have hpos : 1 ≤ q * q' + r * r' := by
      have hmod1 : (r * r') % q = 1 := by rw [hrr', Nat.mod_eq_of_lt (by omega)]
      have hrr_pos : 1 ≤ r * r' := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hmod1; simp at hmod1
      omega
    exact ⟨hqr.mul_dvd_of_dvd_of_dvd h2 h1, hpos⟩
  obtain ⟨K, hK⟩ := hbez.1
  have hphase : ∀ j : ℕ,
      e (-(((n * (c + r * j) : ℕ) : ℝ) / ((q * r : ℕ) : ℝ))) =
      e (-(((n * (c * q') : ℕ) : ℝ) / (r : ℝ))) * e (-(((n * ((c + r * j) * r') : ℕ) : ℝ) / (q : ℝ))) := by
    intro j
    rw [← e_add]
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
    have hmul : (q : ℝ) * (q' : ℝ) + (r : ℝ) * (r' : ℝ) = (q : ℝ) * (r : ℝ) * (K : ℝ) + 1 := by
      have h1 : q * q' + r * r' = q * r * K + 1 := by omega
      have h2 : ((q * q' + r * r' : ℕ) : ℝ) = ((q * r * K + 1 : ℕ) : ℝ) := by exact_mod_cast h1
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using h2
    set shift : ℤ := ((n * (c + r * j) * K : ℕ) : ℤ) - ((n * j * q' : ℕ) : ℤ)
    have harg : -(((n * (c + r * j) : ℕ) : ℝ) / ((q * r : ℕ) : ℝ)) =
        (-(((n * (c * q') : ℕ) : ℝ) / (r : ℝ)) + -(((n * ((c + r * j) * r') : ℕ) : ℝ) / (q : ℝ))) +
        (shift : ℝ) := by
      dsimp only [shift]; push_cast
      field_simp [hqR, hrR]
      linear_combination ((n : ℝ) * ((c : ℝ) + (r : ℝ) * (j : ℝ))) * hmul
    rw [harg, e_periodic]
  have hcoef_sq : ∀ j : ℕ, (((combCoef q r c j) ^ 2 : ℝ) : ℂ) =
      (((ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2 : ℝ) : ℂ) *
        ((((ArithmeticFunction.moebius (q / Nat.gcd ((c + r * j) * r') q) : ℝ) ^ 2) /
          (Nat.totient (q / Nat.gcd ((c + r * j) * r') q) : ℝ) ^ 2 : ℝ) : ℂ) := by
    intro j
    unfold combCoef
    have hcop_r : Nat.Coprime (c + r * j) r := by rw [mul_comm r j, Nat.coprime_add_mul_right_left]; exact hcr
    have hg_eq : Nat.gcd (c + r * j) (q * r) = Nat.gcd (c + r * j) q := by
      rw [Nat.gcd_comm, hcop_r.symm.gcd_mul_right_cancel q, Nat.gcd_comm]
    have hg_r' : Nat.gcd ((c + r * j) * r') q = Nat.gcd (c + r * j) q :=
      hcop_r'q.gcd_mul_right_cancel (c + r * j)
    have hg_dvd_q : Nat.gcd (c + r * j) q ∣ q := Nat.gcd_dvd_right _ q
    have hm_eq : (q * r) / Nat.gcd (c + r * j) (q * r) = (q / Nat.gcd (c + r * j) q) * r := by
      rw [hg_eq]; exact (Nat.div_mul_right_comm hg_dvd_q r).symm
    have hcop_ur : Nat.Coprime (q / Nat.gcd (c + r * j) q) r :=
      hqr.coprime_dvd_left (Nat.div_dvd_of_dvd hg_dvd_q)
    rw [hm_eq, hg_r', ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_ur, Nat.totient_mul hcop_ur]
    push_cast; ring
  have hterm_all : ∀ j : ℕ,
      (((combCoef q r c j) ^ 2 : ℝ) : ℂ) * e (-(((n * (c + r * j) : ℕ) : ℝ) / ((q * r : ℕ) : ℝ))) =
      ((((ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2 : ℝ) : ℂ) *
        e (-(((n * (c * q') : ℕ) : ℝ) / (r : ℝ)))) *
      (((((ArithmeticFunction.moebius (q / Nat.gcd ((c + r * j) * r') q) : ℝ) ^ 2) /
          (Nat.totient (q / Nat.gcd ((c + r * j) * r') q) : ℝ) ^ 2 : ℝ) : ℂ) *
        e (-(((n * ((c + r * j) * r') : ℕ) : ℝ) / (q : ℝ)))) := fun j => by
    rw [hcoef_sq j, hphase j]; ring
  simp_rw [hterm_all, ← Finset.mul_sum]
  congr 1
  -- Biject j ∈ range q with w = ((c + r * j) * r') % q ∈ range q!
  have hbij_w :
      ∑ j ∈ Finset.range q,
        (((((ArithmeticFunction.moebius (q / Nat.gcd ((c + r * j) * r') q) : ℝ) ^ 2) /
          (Nat.totient (q / Nat.gcd ((c + r * j) * r') q) : ℝ) ^ 2 : ℝ) : ℂ) *
          e (-(((n * ((c + r * j) * r') : ℕ) : ℝ) / (q : ℝ)))) =
      ∑ w ∈ Finset.range q,
        (((((ArithmeticFunction.moebius (q / Nat.gcd w q) : ℝ) ^ 2) /
          (Nat.totient (q / Nat.gcd w q) : ℝ) ^ 2 : ℝ) : ℂ) *
          e (-(((n * w : ℕ) : ℝ) / (q : ℝ)))) := by
    refine Finset.sum_bij (fun j _ => ((c + r * j) * r') % q) (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hq1))
      (fun j₁ hj₁ j₂ hj₂ hab => ?_) (fun w hw => ?_) (fun j _ => ?_)
    · have h1 : (((c + r * j₁) * r' : ℕ) : ZMod q) = (((c + r * j₂) * r' : ℕ) : ZMod q) :=
        (ZMod.natCast_eq_natCast_iff' _ _ q).mpr hab
      have hu1 : IsUnit (r' : ZMod q) := (ZMod.isUnit_iff_coprime r' q).mpr hcop_r'q
      push_cast at h1
      have h2 : (c : ZMod q) + (r : ZMod q) * (j₁ : ZMod q) = (c : ZMod q) + (r : ZMod q) * (j₂ : ZMod q) :=
        hu1.mul_right_cancel h1
      have h3 : (r : ZMod q) * (j₁ : ZMod q) = (r : ZMod q) * (j₂ : ZMod q) := by
        have := sub_eq_zero.mpr h2; simp only [add_sub_add_left_eq_sub] at this; exact sub_eq_zero.mp this
      have hjZ : (j₁ : ZMod q) = (j₂ : ZMod q) := hu_rq.mul_left_cancel h3
      have := congrArg ZMod.val hjZ
      rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hj₁), ZMod.val_natCast_of_lt (Finset.mem_range.mp hj₂)] at this
    · let jZ : ZMod q := (w : ZMod q) - (c : ZMod q) * (r' : ZMod q)
      refine ⟨jZ.val, Finset.mem_range.mpr (ZMod.val_lt jZ), ?_⟩
      have hrr'Z : (r : ZMod q) * (r' : ZMod q) = 1 := by
        dsimp only [r']; rw [ZMod.natCast_zmod_val]
        have h1 : ((hu_rq.unit : (ZMod q)ˣ) : ZMod q) * ((hu_rq.unit⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := Units.mul_inv hu_rq.unit
        rwa [hu_rq.unit_spec] at h1
      have heqZ : (((c + r * jZ.val) * r' : ℕ) : ZMod q) = (w : ZMod q) := by
        push_cast; rw [ZMod.natCast_zmod_val]; dsimp only [jZ]
        calc ((c : ZMod q) + (r : ZMod q) * ((w : ZMod q) - (c : ZMod q) * (r' : ZMod q))) * (r' : ZMod q)
            = (c : ZMod q) * (r' : ZMod q) + ((r : ZMod q) * (r' : ZMod q)) * ((w : ZMod q) - (c : ZMod q) * (r' : ZMod q)) := by ring
          _ = (w : ZMod q) := by rw [hrr'Z, one_mul, add_sub_cancel]
      have hval := congrArg ZMod.val heqZ
      rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt (Finset.mem_range.mp hw)] at hval
    · have hgcd_mod : Nat.gcd (((c + r * j) * r') % q) q = Nat.gcd ((c + r * j) * r') q := by
        rw [← Nat.gcd_rec, Nat.gcd_comm]
      rw [hgcd_mod]
      congr 1
      set A : ℕ := (c + r * j) * r'
      have hdiv : (A : ℝ) = ((A % q : ℕ) : ℝ) + (q : ℝ) * ((A / q : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mod_add_div A q).symm
      have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
      set sh : ℤ := -((n * (A / q) : ℕ) : ℤ)
      have harg : -(((n * A : ℕ) : ℝ) / (q : ℝ)) =
          -(((n * (A % q) : ℕ) : ℝ) / (q : ℝ)) + (sh : ℝ) := by
        dsimp only [sh]
        rw [Int.cast_neg, Int.cast_natCast, Nat.cast_mul n A, hdiv, Nat.cast_mul n (A % q), Nat.cast_mul n (A / q)]
        field_simp [hqR]; ring
      rw [harg, e_periodic]
  rw [hbij_w]
  -- Group w ∈ range q by u = q / gcd(w, q) ∈ q.divisors to recover localSingSeries q n!
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun w => q / Nat.gcd w q) (t := q.divisors) (fun w _ =>
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right w q), by omega⟩)]
  unfold localSingSeries
  have hre_sum : (∑ u ∈ q.divisors, (((ArithmeticFunction.moebius u : ℝ) ^ 2 / (Nat.totient u : ℝ) ^ 2 : ℝ) : ℂ) * ramanujanSum u n).re =
      ∑ u ∈ q.divisors, ((((ArithmeticFunction.moebius u : ℝ) ^ 2 / (Nat.totient u : ℝ) ^ 2 : ℝ) : ℂ) * ramanujanSum u n).re :=
    Complex.re_sum _ _
  rw [hre_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  have huq : u ∣ q := (Nat.mem_divisors.mp hu).1
  have hu1 : 1 ≤ u := Nat.pos_of_dvd_of_pos huq hq1
  have hcongr : ∀ w ∈ (Finset.range q).filter (fun w => q / Nat.gcd w q = u),
      (((((ArithmeticFunction.moebius (q / Nat.gcd w q) : ℝ) ^ 2) /
          (Nat.totient (q / Nat.gcd w q) : ℝ) ^ 2 : ℝ) : ℂ) * e (-(((n * w : ℕ) : ℝ) / (q : ℝ)))) =
      (((ArithmeticFunction.moebius u : ℝ) ^ 2 / (Nat.totient u : ℝ) ^ 2 : ℝ) : ℂ) * e (-(((n * w : ℕ) : ℝ) / (q : ℝ))) :=
    fun w hw => by rw [(Finset.mem_filter.mp hw).2]
  rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]
  have hram_conj : ∑ w ∈ (Finset.range q).filter (fun w => q / Nat.gcd w q = u), e (-(((n * w : ℕ) : ℝ) / (q : ℝ))) =
      ramanujanSum u n := by
    have hconj_eq : ramanujanSum u n = starRingEnd ℂ (ramanujanSum u n) := by
      rw [ramanujanSum_eq_ofReal_re hu1 n, Complex.conj_ofReal]
    rw [hconj_eq]
    unfold ramanujanSum
    rw [map_sum]
    have hqu_pos : 0 < q / u := Nat.div_pos (Nat.le_of_dvd hq1 huq) hu1
    refine Finset.sum_bij (fun w _ => if w = 0 then u else w / (q / u)) (fun w hw => ?_)
      (fun a ha b hb hab => ?_) (fun v hv => ?_) (fun w hw => ?_)
    · have hwf := Finset.mem_filter.mp hw
      have hwq := Finset.mem_range.mp hwf.1
      have hgd : Nat.gcd w q = q / u := by
        have h1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right w q); rw [hwf.2] at h1
        have h2 := Nat.mul_div_cancel' huq
        exact Nat.eq_of_mul_eq_mul_right hu1 (by linarith)
      split_ifs with hw0
      · subst hw0; simp only [Nat.gcd_zero_left] at hgd
        have hu_eq : u = 1 := by
          have : q / 1 = q := Nat.div_one q
          have h1 := Nat.mul_div_cancel' huq; rw [← hgd] at h1
          have : u * q = 1 * q := by linarith
          exact Nat.eq_of_mul_eq_mul_right hq1 this
        rw [hu_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, Nat.coprime_one_left 1⟩
      · have hqu_dvd_w : q / u ∣ w := hgd ▸ Nat.gcd_dvd_left w q
        have hpos : 1 ≤ w / (q / u) := Nat.div_pos (Nat.le_of_dvd (by omega) hqu_dvd_w) hqu_pos
        have hlt : w / (q / u) < u := Nat.div_lt_of_lt_mul (by rwa [mul_comm, Nat.mul_div_cancel' huq])
        have hcop_vu : Nat.Coprime (w / (q / u)) u := by
          have := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right w hq1) (m := w) (n := q)
          rwa [hgd, Nat.div_div_self huq (by omega)] at this
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hlt.le⟩, hcop_vu⟩
    · have haf := Finset.mem_filter.mp ha
      have hbf := Finset.mem_filter.mp hb
      have hgd_a : Nat.gcd a q = q / u := by
        have h1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right a q); rw [haf.2] at h1
        have h2 := Nat.mul_div_cancel' huq
        exact Nat.eq_of_mul_eq_mul_right hu1 (by linarith)
      have hgd_b : Nat.gcd b q = q / u := by
        have h1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right b q); rw [hbf.2] at h1
        have h2 := Nat.mul_div_cancel' huq
        exact Nat.eq_of_mul_eq_mul_right hu1 (by linarith)
      have hlt_a : a / (q / u) < u := Nat.div_lt_of_lt_mul (by have := Finset.mem_range.mp haf.1; rwa [mul_comm, Nat.mul_div_cancel' huq])
      have hlt_b : b / (q / u) < u := Nat.div_lt_of_lt_mul (by have := Finset.mem_range.mp hbf.1; rwa [mul_comm, Nat.mul_div_cancel' huq])
      split_ifs at hab with ha0 hb0 hb0
      · omega
      · omega
      · omega
      · have hda : q / u ∣ a := hgd_a ▸ Nat.gcd_dvd_left a q
        have hdb : q / u ∣ b := hgd_b ▸ Nat.gcd_dvd_left b q
        rw [← Nat.mul_div_cancel' hda, ← Nat.mul_div_cancel' hdb, hab]
    · have hvf := Finset.mem_filter.mp hv
      have hvI := Finset.mem_Icc.mp hvf.1
      by_cases hvu : v = u
      · have hv1 : v = 1 := (Nat.coprime_self v).mp (hvu ▸ hvf.2)
        have hu_eq : u = 1 := hvu.symm.trans hv1
        refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq1, by rw [hu_eq]; simp [Nat.div_self hq1]⟩,
          by simp [hv1, hu_eq]⟩
      · have hvlt : v < u := by omega
        refine ⟨(q / u) * v, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, ?_⟩
        · calc (q / u) * v < (q / u) * u := Nat.mul_lt_mul_of_pos_left hvlt hqu_pos
            _ = q := by rw [mul_comm, Nat.mul_div_cancel' huq]
        · have hgcd : Nat.gcd ((q / u) * v) q = q / u := by
            conv_lhs => arg 2; rw [← Nat.mul_div_cancel' huq, mul_comm u (q / u)]
            rw [Nat.gcd_mul_left, hvf.2.gcd_eq_one, mul_one]
          rw [hgcd, Nat.div_div_self huq (by omega)]
        · have hne0 : (q / u) * v ≠ 0 := Nat.mul_ne_zero hqu_pos.ne' (by omega)
          rw [if_neg hne0, Nat.mul_div_cancel_left v hqu_pos]
    · rw [← e_neg]
      have hwf := Finset.mem_filter.mp hw
      have hgd : Nat.gcd w q = q / u := by
        have h1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right w q); rw [hwf.2] at h1
        have h2 := Nat.mul_div_cancel' huq
        exact Nat.eq_of_mul_eq_mul_right hu1 (by linarith)
      have hqu_dvd_w : q / u ∣ w := hgd ▸ Nat.gcd_dvd_left w q
      split_ifs with hw0
      · subst hw0
        have hu_eq : u = 1 := by
          simp only [Nat.gcd_zero_left] at hgd
          have h1 := Nat.mul_div_cancel' huq; rw [← hgd] at h1
          exact Nat.eq_of_mul_eq_mul_right hq1 (by linarith)
        rw [hu_eq]
        simp only [mul_zero, Nat.cast_zero, zero_div, neg_zero, e_zero, Nat.cast_one, div_one, one_mul]
        rw [show -((n : ℝ)) = ((-(n : ℤ) : ℤ) : ℝ) by push_cast; ring, e_int]
      · congr 1
        have h1 : (q / u) * (w / (q / u)) = w := Nat.mul_div_cancel' hqu_dvd_w
        have h2 : (q / u) * u = q := by rw [mul_comm, Nat.mul_div_cancel' huq]
        have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
        have huR : (u : ℝ) ≠ 0 := by exact_mod_cast (show u ≠ 0 by omega)
        have h1R : ((q / u : ℕ) : ℝ) * ((w / (q / u) : ℕ) : ℝ) = (w : ℝ) := by exact_mod_cast h1
        have h2R : ((q / u : ℕ) : ℝ) * (u : ℝ) = (q : ℝ) := by exact_mod_cast h2
        push_cast; field_simp [hqR, huR]; rw [← h1R, ← h2R]; ring
  rw [hram_conj]
  rw [ramanujanSum_eq_ofReal_re hu1 n, ← Complex.ofReal_mul, Complex.ofReal_re]


end SingleN2sMain
