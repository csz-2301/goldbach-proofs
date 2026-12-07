import Mathlib
import Conjectures.Goldbach.SingleNGeneral2sEnergyGrh.TentKernel

/-!
Weighted prime exponential sum `P X t`, Chebyshev and Euler-loss bounds,
and elementary Gallagher `L^2` short-interval inequality.
-/

open Complex Real MeasureTheory Set Filter Finset
open scoped BigOperators

noncomputable section

namespace SingleN2sMain

lemma continuous_sum_finset {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (s : Finset ι) (f : ι → ℝ → E) (h : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : ℝ => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma intervalIntegrable_sum_finset {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → ℝ → E) (a b : ℝ)
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x : ℝ => ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma intervalIntegral_sum_finset {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) (f : ι → ℝ → E) (a b : ℝ)
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (h i (Finset.mem_insert_self i s))
      (intervalIntegrable_sum_finset s f a b fun j hj => h j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => h j (Finset.mem_insert_of_mem hj)]

lemma intervalIntegrable_re {f : ℝ → ℂ} {a b : ℝ} (h : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun x : ℝ => (f x).re) volume a b :=
  ⟨Complex.reCLM.integrable_comp h.1, Complex.reCLM.integrable_comp h.2⟩

/-- Tent-weighted prime exponential sum `P(X, t) = ∑_{n=1}^X tentW(n/X) Λ(n) e(n t)`. -/
def P (X : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 X,
    ((tentW ((n : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * e ((n : ℝ) * t)

lemma continuous_P (X : ℕ) : Continuous (P X) := by
  unfold P
  exact continuous_sum_finset _ _ fun n _ =>
    continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))

lemma P_periodic (X : ℕ) (t : ℝ) (k : ℤ) : P X (t + (k : ℝ)) = P X t := by
  unfold P
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  rw [mul_add, ← Int.cast_natCast n, ← Int.cast_mul, e_periodic]

lemma chebyshev_psi_le (X : ℕ) :
    ∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n ≤ 6 * (X : ℝ) := by
  have hI : Finset.Icc 1 X = Finset.Ioc 0 ⌊(X : ℝ)⌋₊ := by
    rw [Nat.floor_natCast]
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hI]
  change Chebyshev.psi (X : ℝ) ≤ 6 * (X : ℝ)
  have h1 := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg X)
  have hlog4 : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      have he := Real.exp_one_gt_d9
      rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      calc (4 : ℝ) ≤ (2.7 : ℝ) ^ 2 := by norm_num
        _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    rw [← Real.log_exp 2]
    exact Real.log_le_log (by norm_num) h4
  have hXnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  nlinarith only [h1, hlog4, hXnn]

lemma exists_prime_power_sum_le :
    ∃ C_pp : ℝ, 0 < C_pp ∧ ∀ X : ℕ,
      ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Nat.Prime n), ArithmeticFunction.vonMangoldt n ≤
        C_pp * Real.sqrt (X : ℝ) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun X => ?_⟩
  have hI : Finset.Icc 1 X = Finset.Ioc 0 ⌊(X : ℝ)⌋₊ := by
    rw [Nat.floor_natCast]
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hpsi : Chebyshev.psi (X : ℝ) = ∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n := by
    unfold Chebyshev.psi; rw [hI]
  have htheta : Chebyshev.theta (X : ℝ) =
      ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, ArithmeticFunction.vonMangoldt p := by
    unfold Chebyshev.theta
    rw [← hI]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
  have hsplit : ∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n =
      (∑ n ∈ (Finset.Icc 1 X).filter Nat.Prime, ArithmeticFunction.vonMangoldt n) +
      (∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Nat.Prime n), ArithmeticFunction.vonMangoldt n) := by
    exact (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X) Nat.Prime _).symm
  have hdiff : ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Nat.Prime n), ArithmeticFunction.vonMangoldt n =
      Chebyshev.psi (X : ℝ) - Chebyshev.theta (X : ℝ) := by
    rw [hpsi, htheta]; linarith
  rw [hdiff]
  exact (hC (X : ℝ)).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.sqrt_nonneg _))

lemma integral_P_sq_le {X : ℕ} (hX : 2 ≤ X) :
    ∫ t in (0 : ℝ)..1, ‖P X t‖ ^ 2 ≤ 6 * (X : ℝ) * Real.log (X : ℝ) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlog_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  let w (n : ℕ) : ℝ := tentW ((n : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt n
  have hexp : ∀ t : ℝ, ‖P X t‖ ^ 2 =
      (∑ n₁ ∈ Finset.Icc 1 X, ∑ n₂ ∈ Finset.Icc 1 X,
        ((w n₁ * w n₂ : ℝ) : ℂ) * e ((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * t)).re := by
    intro t
    have h1 : ((‖P X t‖ ^ 2 : ℝ) : ℂ) = P X t * starRingEnd ℂ (P X t) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hre : ‖P X t‖ ^ 2 = (P X t * starRingEnd ℂ (P X t)).re := by rw [← h1, Complex.ofReal_re]
    rw [hre]
    congr 1
    unfold P
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n₂ _ => ?_
    rw [map_mul, Complex.conj_ofReal, ← e_neg]
    have he : e ((n₁ : ℝ) * t) * e (-((n₂ : ℝ) * t)) = e ((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * t) := by
      rw [← e_add]; congr 1; push_cast; ring
    have hw1 : ((tentW ((n₁ : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt n₁ : ℝ) : ℂ) = ((w n₁ : ℝ) : ℂ) := rfl
    have hw2 : ((tentW ((n₂ : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt n₂ : ℝ) : ℂ) = ((w n₂ : ℝ) : ℂ) := rfl
    rw [hw1, hw2]
    calc (((w n₁ : ℝ) : ℂ) * e ((n₁ : ℝ) * t)) * (((w n₂ : ℝ) : ℂ) * e (-((n₂ : ℝ) * t)))
        = (((w n₁ : ℝ) : ℂ) * ((w n₂ : ℝ) : ℂ)) * (e ((n₁ : ℝ) * t) * e (-((n₂ : ℝ) * t))) := by ring
      _ = ((w n₁ * w n₂ : ℝ) : ℂ) * e ((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * t) := by rw [← Complex.ofReal_mul, he]
  have hparseval : ∫ t in (0 : ℝ)..1, ‖P X t‖ ^ 2 = ∑ n ∈ Finset.Icc 1 X, (w n) ^ 2 := by
    have hintC : ∀ n₁ n₂ : ℕ, IntervalIntegrable
        (fun t : ℝ => ((w n₁ * w n₂ : ℝ) : ℂ) * e ((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * t)) volume 0 1 := fun n₁ n₂ =>
      (continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
    have hsum_int : IntervalIntegrable
        (fun t : ℝ => ∑ n₁ ∈ Finset.Icc 1 X, ∑ n₂ ∈ Finset.Icc 1 X,
          ((w n₁ * w n₂ : ℝ) : ℂ) * e ((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * t)) volume 0 1 :=
      intervalIntegrable_sum_finset _ _ 0 1 fun n₁ _ => intervalIntegrable_sum_finset _ _ 0 1 fun n₂ _ => hintC n₁ n₂
    simp_rw [hexp]
    have hclm := ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM hsum_int
    change ∫ t in (0 : ℝ)..1, Complex.reCLM _ = _
    rw [hclm, intervalIntegral_sum_finset _ _ 0 1 (fun n₁ _ => intervalIntegrable_sum_finset _ _ 0 1 fun n₂ _ => hintC n₁ n₂)]
    have hinner : ∀ n₁ ∈ Finset.Icc 1 X,
        (∫ t in (0 : ℝ)..1, ∑ n₂ ∈ Finset.Icc 1 X,
          ((w n₁ * w n₂ : ℝ) : ℂ) * e ((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * t)) = (((w n₁) ^ 2 : ℝ) : ℂ) := by
      intro n₁ hn₁
      rw [intervalIntegral_sum_finset _ _ 0 1 (fun n₂ _ => hintC n₁ n₂)]
      rw [Finset.sum_eq_single n₁]
      · rw [intervalIntegral.integral_const_mul, integral_e_int ((n₁ : ℤ) - (n₁ : ℤ)), sub_self, if_pos rfl]
        simp [sq]
      · intro n₂ _ hne
        rw [intervalIntegral.integral_const_mul, integral_e_int ((n₁ : ℤ) - (n₂ : ℤ)),
          if_neg (sub_ne_zero.mpr (by exact_mod_cast hne.symm)), mul_zero]
      · intro h; exact absurd hn₁ h
    rw [Finset.sum_congr rfl hinner]
    change (∑ n ∈ Finset.Icc 1 X, (((w n) ^ 2 : ℝ) : ℂ)).re = _
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ => Complex.ofReal_re _
  rw [hparseval]
  calc ∑ n ∈ Finset.Icc 1 X, (w n) ^ 2
      ≤ ∑ n ∈ Finset.Icc 1 X, (ArithmeticFunction.vonMangoldt n) ^ 2 := by
        refine Finset.sum_le_sum fun n _ => ?_
        dsimp only [w]
        rw [mul_pow]
        have h1 : 0 ≤ tentW ((n : ℝ) / (X : ℝ)) := tentW_nonneg _
        have h2 : tentW ((n : ℝ) / (X : ℝ)) ≤ 1 := tentW_le_one _
        have hsq : tentW ((n : ℝ) / (X : ℝ)) ^ 2 ≤ 1 := by nlinarith only [h1, h2]
        nlinarith only [hsq, sq_nonneg (ArithmeticFunction.vonMangoldt n)]
    _ ≤ ∑ n ∈ Finset.Icc 1 X, Real.log (X : ℝ) * ArithmeticFunction.vonMangoldt n := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        have hnX : (n : ℝ) ≤ (X : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
        have hv : ArithmeticFunction.vonMangoldt n ≤ Real.log (X : ℝ) :=
          ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by linarith) hnX)
        have h3 : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
        nlinarith only [hv, h3]
    _ = Real.log (X : ℝ) * ∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n := (Finset.mul_sum _ _ _).symm
    _ ≤ Real.log (X : ℝ) * (6 * (X : ℝ)) := mul_le_mul_of_nonneg_left (chebyshev_psi_le X) hlog_nn
    _ = 6 * (X : ℝ) * Real.log (X : ℝ) := by ring

lemma euler_loss_sum_le {X : ℕ} (hX : 100 ≤ X) {m : ℕ} (hm1 : 1 ≤ m) (hmX : m ≤ X) :
    ∑ n ∈ (Finset.Icc 1 (4 * X)).filter (fun n => ¬ Nat.Coprime n m),
      ArithmeticFunction.vonMangoldt n ≤ 4 * (Real.log (X : ℝ)) ^ 2 := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  let S := ((Finset.Icc 1 (4 * X)).filter (fun n => ¬ Nat.Coprime n m)).filter IsPrimePow
  have hsum_S :
      ∑ n ∈ (Finset.Icc 1 (4 * X)).filter (fun n => ¬ Nat.Coprime n m), ArithmeticFunction.vonMangoldt n =
      ∑ n ∈ S, Real.log (n.minFac : ℝ) := by
    rw [← Finset.sum_subset (s₁ := S) (Finset.filter_subset _ _) (fun n hn hns => ?_)]
    · refine Finset.sum_congr rfl fun n hn => ?_
      rw [ArithmeticFunction.vonMangoldt_apply, if_pos (Finset.mem_filter.mp hn).2]
    · have hnp : ¬ IsPrimePow n := fun hp => hns (Finset.mem_filter.mpr ⟨hn, hp⟩)
      rw [ArithmeticFunction.vonMangoldt_apply, if_neg hnp]
  rw [hsum_S]
  let K : ℕ := ⌊3 * Real.log (X : ℝ)⌋₊
  let f : ℕ → ℕ × ℕ := fun n => (n.minFac, n.factorization n.minFac)
  have hpow_eq : ∀ n ∈ S, n.minFac ^ (n.factorization n.minFac) = n ∧ Nat.Prime n.minFac ∧
      1 ≤ n.factorization n.minFac := by
    intro n hn
    obtain ⟨p, k, hp, hk, rfl⟩ := (Finset.mem_filter.mp hn).2
    have hpN : Nat.Prime p := Nat.prime_iff.mpr hp
    have hmf : (p ^ k).minFac = p := by
      have hdvd : (p ^ k).minFac ∣ p ^ k := Nat.minFac_dvd (p ^ k)
      have hne1 : p ^ k ≠ 1 := by
        have hp2 : 2 ≤ p := hpN.two_le
        have : 2 ^ 1 ≤ p ^ k := (Nat.pow_le_pow_left hp2 1).trans (Nat.pow_le_pow_right (by omega) hk)
        omega
      have hpm : Nat.Prime (p ^ k).minFac := Nat.minFac_prime hne1
      have hdp : (p ^ k).minFac ∣ p := hpm.dvd_of_dvd_pow hdvd
      exact (hpN.eq_one_or_self_of_dvd _ hdp).resolve_left hpm.ne_one
    have hfac : (p ^ k).factorization p = k := by
      rw [Nat.Prime.factorization_pow hpN, Finsupp.single_eq_same]
    rw [hmf, hfac]
    exact ⟨rfl, hpN, hk⟩
  calc ∑ n ∈ S, Real.log (n.minFac : ℝ)
      = ∑ n ∈ S, Real.log ((f n).1 : ℝ) := rfl
    _ = ∑ pk ∈ S.image f, Real.log (pk.1 : ℝ) := by
        symm; refine Finset.sum_image fun a ha b hb hab => ?_
        have h1 := (hpow_eq a ha).1
        have h2 := (hpow_eq b hb).1
        have hpair := Prod.mk.inj hab
        rw [← h1, ← h2, hpair.2, hpair.1]
    _ ≤ ∑ pk ∈ m.primeFactors ×ˢ Finset.Icc 1 K, Real.log (pk.1 : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun pk hpk => ?_) (fun pk hpk _ => ?_)
        · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hpk
          obtain ⟨heq, hp, hk1⟩ := hpow_eq n hn
          have hnf := Finset.mem_filter.mp (Finset.mem_filter.mp hn).1
          have hnle : n ≤ 4 * X := (Finset.mem_Icc.mp hnf.1).2
          have hncop : ¬ Nat.Coprime n m := hnf.2
          have hpm : n.minFac ∣ m := by
            by_contra hnd
            have hcop_p : Nat.Coprime n.minFac m := hp.coprime_iff_not_dvd.mpr hnd
            have hcop_n : Nat.Coprime n m := by rw [← heq]; exact hcop_p.pow_left _
            exact hncop hcop_n
          have hmem_pf : n.minFac ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩
          have hk_le : n.factorization n.minFac ≤ K := by
            have h2pow : 2 ^ (n.factorization n.minFac) ≤ 4 * X := by
              calc 2 ^ (n.factorization n.minFac) ≤ n.minFac ^ (n.factorization n.minFac) :=
                    Nat.pow_le_pow_left hp.two_le _
                _ = n := heq
                _ ≤ 4 * X := hnle
            have h4X : (4 * X : ℝ) ≤ (X : ℝ) ^ 2 := by
              have hX100 : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
              nlinarith only [hX100]
            have h2R : ((2 : ℝ) ^ (n.factorization n.minFac)) ≤ (X : ℝ) ^ 2 := by
              have : ((2 ^ (n.factorization n.minFac) : ℕ) : ℝ) ≤ ((4 * X : ℕ) : ℝ) := by exact_mod_cast h2pow
              push_cast at this; linarith
            have hlog_ineq : (n.factorization n.minFac : ℝ) * Real.log 2 ≤ 2 * Real.log (X : ℝ) := by
              have h := Real.log_le_log (by positivity) h2R
              rwa [Real.log_pow, Real.log_pow] at h
            have hlog2 : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
            have hkR : (n.factorization n.minFac : ℝ) ≤ 3 * Real.log (X : ℝ) := by
              nlinarith only [hlog_ineq, hlog2, Nat.cast_nonneg (α := ℝ) (n.factorization n.minFac)]
            exact Nat.le_floor hkR
          exact Finset.mem_product.mpr ⟨hmem_pf, Finset.mem_Icc.mpr ⟨hk1, hk_le⟩⟩
        · have hp := (Nat.mem_primeFactors.mp (Finset.mem_product.mp hpk).1).1
          exact Real.log_nonneg (by exact_mod_cast hp.one_le)
    _ = (K : ℝ) * ∑ p ∈ m.primeFactors, Real.log (p : ℝ) := by
        rw [Finset.sum_product]
        simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        rw [← Finset.mul_sum]
    _ ≤ (3 * Real.log (X : ℝ)) * Real.log (X : ℝ) := by
        have hK_le : (K : ℝ) ≤ 3 * Real.log (X : ℝ) := Nat.floor_le (by positivity)
        have hprod_le : ∑ p ∈ m.primeFactors, Real.log (p : ℝ) ≤ Real.log (X : ℝ) := by
          have hne0 : ∀ p ∈ m.primeFactors, (p : ℝ) ≠ 0 := fun p hp => by
            exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero
          rw [← Real.log_prod hne0]
          have hprod_nat : (∏ p ∈ m.primeFactors, (p : ℝ)) = ((∏ p ∈ m.primeFactors, p : ℕ) : ℝ) := by
            push_cast; rfl
          rw [hprod_nat]
          have hdvd : (∏ p ∈ m.primeFactors, p) ∣ m := Nat.prod_primeFactors_dvd m
          have hpos : 0 < ∏ p ∈ m.primeFactors, p :=
            Finset.prod_pos fun p hp => (Nat.mem_primeFactors.mp hp).1.pos
          have hle_X : (∏ p ∈ m.primeFactors, p) ≤ X := (Nat.le_of_dvd hm1 hdvd).trans hmX
          exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hle_X)
        have hsum_nn : 0 ≤ ∑ p ∈ m.primeFactors, Real.log (p : ℝ) :=
          Finset.sum_nonneg fun p hp => Real.log_nonneg (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_le)
        exact mul_le_mul hK_le hprod_le hsum_nn (by positivity)
    _ ≤ 4 * (Real.log (X : ℝ)) ^ 2 := by nlinarith only [sq_nonneg (Real.log (X : ℝ))]

private lemma gallagher_orth_e {M : ℕ} (hMpos : (0 : ℝ) < (M : ℝ)) (h : ℝ) (k l : ℤ) :
    ∫ x in (-h)..((M : ℝ) - h), e (x * ((k : ℝ) / (M : ℝ))) * starRingEnd ℂ (e (x * ((l : ℝ) / (M : ℝ)))) =
    if k = l then (M : ℂ) else 0 := by
  have hprod : ∀ x : ℝ, e (x * ((k : ℝ) / (M : ℝ))) * starRingEnd ℂ (e (x * ((l : ℝ) / (M : ℝ)))) =
      e ((((k - l : ℤ) : ℝ) / (M : ℝ)) * x) := fun x => by
    rw [← e_neg, ← e_add]; congr 1; push_cast; ring
  simp_rw [hprod]
  have heq1 : (M : ℝ) * (-h / (M : ℝ)) = -h := by field_simp [hMpos.ne']
  have heq_fn : ∀ u : ℝ, e (((k - l : ℤ) : ℝ) * u) = e ((((k - l : ℤ) : ℝ) / (M : ℝ)) * ((M : ℝ) * u)) := fun u => by
    congr 1; field_simp [hMpos.ne']
  have hsub_int : ∫ x in (-h)..((M : ℝ) - h), e ((((k - l : ℤ) : ℝ) / (M : ℝ)) * x) =
      (M : ℂ) * ∫ u in (-h / (M : ℝ))..((-h / (M : ℝ)) + 1), e (((k - l : ℤ) : ℝ) * u) := by
    have hch := intervalIntegral.integral_comp_mul_left
      (f := fun x : ℝ => e ((((k - l : ℤ) : ℝ) / (M : ℝ)) * x))
      (a := -h / (M : ℝ)) (b := (-h / (M : ℝ)) + 1) hMpos.ne'
    have hb : (M : ℝ) * ((-h / (M : ℝ)) + 1) = (M : ℝ) - h := by field_simp [hMpos.ne']; ring
    rw [heq1, hb] at hch
    simp_rw [← heq_fn] at hch
    have hmul := congrArg (fun z : ℂ => (M : ℂ) * z) hch
    rw [Complex.real_smul] at hmul
    have hM_neC : (M : ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
    have hcancel : (M : ℂ) * (((M : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_inv, Complex.ofReal_natCast, mul_inv_cancel₀ hM_neC]
    rw [← mul_assoc, hcancel, one_mul] at hmul
    exact hmul.symm
  rw [hsub_int]
  have hper : Function.Periodic (fun u : ℝ => e (((k - l : ℤ) : ℝ) * u)) 1 := fun u => by
    dsimp only; rw [mul_add, mul_one, e_periodic]
  rw [hper.intervalIntegral_add_eq (-h / (M : ℝ)) 0, zero_add, integral_e_int (k - l)]
  split_ifs with h1 h2 h2
  · rw [mul_one]
  · omega
  · omega
  · rw [mul_zero]

private lemma gallagher_G2_val {M : ℕ} (hMpos : (0 : ℝ) < (M : ℝ)) (h : ℝ) (K : Finset ℤ) (c : ℤ → ℂ) :
    ∫ x in (-h)..((M : ℝ) - h), ‖∑ k ∈ K, c k * e (x * ((k : ℝ) / (M : ℝ)))‖ ^ 2 =
      (M : ℝ) * ∑ k ∈ K, ‖c k‖ ^ 2 := by
  let G (x : ℝ) : ℂ := ∑ k ∈ K, c k * e (x * ((k : ℝ) / (M : ℝ)))
  have hexpG : ∀ x : ℝ, ‖G x‖ ^ 2 =
      (∑ k ∈ K, ∑ l ∈ K, (c k * starRingEnd ℂ (c l)) *
        (e (x * ((k : ℝ) / (M : ℝ))) * starRingEnd ℂ (e (x * ((l : ℝ) / (M : ℝ)))))).re := fun x => by
    have h1 : ((‖G x‖ ^ 2 : ℝ) : ℂ) = G x * starRingEnd ℂ (G x) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [show ‖G x‖ ^ 2 = (G x * starRingEnd ℂ (G x)).re by rw [← h1, Complex.ofReal_re]]
    congr 1; dsimp only [G]; rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by rw [map_mul]; ring
  have hint_kl : ∀ k l : ℤ, IntervalIntegrable
      (fun x : ℝ => (c k * starRingEnd ℂ (c l)) *
        (e (x * ((k : ℝ) / (M : ℝ))) * starRingEnd ℂ (e (x * ((l : ℝ) / (M : ℝ))))))
      volume (-h) ((M : ℝ) - h) := fun k l =>
    (continuous_const.mul ((continuous_e.comp (continuous_id.mul continuous_const)).mul
      (Complex.continuous_conj.comp (continuous_e.comp (continuous_id.mul continuous_const))))).intervalIntegrable _ _
  change ∫ x in (-h)..((M : ℝ) - h), ‖G x‖ ^ 2 = _
  simp_rw [hexpG]
  change ∫ x in (-h)..((M : ℝ) - h), Complex.reCLM _ = _
  rw [ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM
    (intervalIntegrable_sum_finset _ _ _ _ fun k _ => intervalIntegrable_sum_finset _ _ _ _ fun l _ => hint_kl k l)]
  rw [intervalIntegral_sum_finset _ _ _ _ (fun k _ => intervalIntegrable_sum_finset _ _ _ _ fun l _ => hint_kl k l)]
  have hinner : ∀ k ∈ K,
      (∫ x in (-h)..((M : ℝ) - h), ∑ l ∈ K, (c k * starRingEnd ℂ (c l)) *
        (e (x * ((k : ℝ) / (M : ℝ))) * starRingEnd ℂ (e (x * ((l : ℝ) / (M : ℝ)))))) =
      (((M : ℝ) * ‖c k‖ ^ 2 : ℝ) : ℂ) := by
    intro k hk
    rw [intervalIntegral_sum_finset _ _ _ _ (fun l _ => hint_kl k l)]
    rw [Finset.sum_eq_single k]
    · rw [intervalIntegral.integral_const_mul, gallagher_orth_e hMpos h k k, if_pos rfl,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; ring
    · intro l _ hne
      rw [intervalIntegral.integral_const_mul, gallagher_orth_e hMpos h k l, if_neg hne.symm, mul_zero]
    · intro h'; exact absurd hk h'
  rw [Finset.sum_congr rfl hinner]
  change (∑ k ∈ K, (((M : ℝ) * ‖c k‖ ^ 2 : ℝ) : ℂ)).re = _
  rw [Complex.re_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => Complex.ofReal_re _

/-- Helper: finite Bessel inequality for Gallagher's `L^2` bound on `[-h, M - h]`. -/
private lemma gallagher_bessel_step {X : ℕ} (hX : 1 ≤ X) (a : ℕ → ℂ) {h Δ : ℝ}
    (hh : 0 < h) (hΔ : Δ = 1 / (2 * h))
    (hker_ge : ∀ θ : ℝ, |θ| ≤ Δ →
      (2 * h / Real.pi) * ‖∑ n ∈ Finset.Icc 1 X, a n * e ((n : ℝ) * (-θ))‖ ≤
        ‖∫ x in (-h)..(X : ℝ), (∑ n ∈ Finset.Icc 1 X, if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then a n else 0) * e (-(x * θ))‖)
    (M : ℕ) (hM : (X : ℝ) + h ≤ (M : ℝ)) :
    let S (θ : ℝ) : ℂ := ∑ n ∈ Finset.Icc 1 X, a n * e ((n : ℝ) * θ)
    let T (x : ℝ) : ℂ := ∑ n ∈ Finset.Icc 1 X, if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then a n else 0
    let N : ℕ := ⌊(M : ℝ) * Δ⌋₊
    (1 / (M : ℝ)) * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖S ((k : ℝ) / (M : ℝ))‖ ^ 2 ≤
      (Real.pi / (2 * h)) ^ 2 * ∫ x in (-h)..(X : ℝ), ‖T x‖ ^ 2 := by
  intro S T N
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hΔpos : 0 < Δ := by rw [hΔ]; positivity
  have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
  have hXleM : (X : ℝ) ≤ (M : ℝ) - h := by linarith
  have hT_zero_hi : ∀ x : ℝ, (X : ℝ) < x → T x = 0 := by
    intro x hx
    refine Finset.sum_eq_zero fun n hn => ?_
    have hnX : (n : ℝ) ≤ (X : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
    rw [if_neg (fun hc => by linarith [hc.1])]
  have hT_int2_M : IntervalIntegrable (fun x : ℝ => ‖T x‖ ^ 2) volume (-h) ((M : ℝ) - h) := by
    have hmeas : Measurable T := Finset.measurable_sum _ fun n _ =>
      Measurable.ite ((measurableSet_lt measurable_id measurable_const).inter
        (measurableSet_le measurable_const (measurable_id.add measurable_const))) measurable_const measurable_const
    refine (intervalIntegrable_const (c := (∑ n ∈ Finset.Icc 1 X, ‖a n‖) ^ 2)).mono_fun'
      (hmeas.norm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    dsimp only; rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)) 2
    split_ifs <;> simp
  have hT_ext_L2 : ∫ x in (-h)..((M : ℝ) - h), ‖T x‖ ^ 2 = ∫ x in (-h)..(X : ℝ), ‖T x‖ ^ 2 := by
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hT_int2_M.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc) (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, hXleM⟩))))
      (hT_int2_M.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, hXleM⟩)) (Set.right_mem_uIcc)))).symm
    rw [hsplit]
    have hzero : ∫ x in (X : ℝ)..((M : ℝ) - h), ‖T x‖ ^ 2 = 0 := by
      rw [intervalIntegral.integral_of_le hXleM]
      exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx => by rw [hT_zero_hi x hx.1, norm_zero, zero_pow two_ne_zero]
    linarith
  have hT_int_M : ∀ k : ℤ, IntervalIntegrable (fun x : ℝ => T x * e (-(x * ((k : ℝ) / (M : ℝ))))) volume (-h) ((M : ℝ) - h) := by
    intro k
    have hmeas : Measurable T := Finset.measurable_sum _ fun n _ =>
      Measurable.ite ((measurableSet_lt measurable_id measurable_const).inter
        (measurableSet_le measurable_const (measurable_id.add measurable_const))) measurable_const measurable_const
    refine (intervalIntegrable_const (c := ∑ n ∈ Finset.Icc 1 X, ‖a n‖)).mono_fun'
      (hmeas.mul (continuous_e.comp (continuous_id.mul continuous_const).neg).measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    dsimp only; rw [norm_mul, norm_e, mul_one]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => by split_ifs <;> simp)
  have hT_ext_FT : ∀ k : ℤ,
      ∫ x in (-h)..((M : ℝ) - h), T x * e (-(x * ((k : ℝ) / (M : ℝ)))) =
      ∫ x in (-h)..(X : ℝ), T x * e (-(x * ((k : ℝ) / (M : ℝ)))) := by
    intro k
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      ((hT_int_M k).mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, hXleM⟩))))
      ((hT_int_M k).mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, hXleM⟩)) Set.right_mem_uIcc))).symm
    rw [hsplit]
    have hzero : ∫ x in (X : ℝ)..((M : ℝ) - h), T x * e (-(x * ((k : ℝ) / (M : ℝ)))) = 0 := by
      rw [intervalIntegral.integral_of_le hXleM]
      exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx => by rw [hT_zero_hi x hx.1, zero_mul]
    rw [hzero, add_zero]
  let K : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let c (k : ℤ) : ℂ := ((1 / (M : ℝ) : ℝ) : ℂ) * ∫ x in (-h)..((M : ℝ) - h), T x * e (-(x * ((k : ℝ) / (M : ℝ))))
  let G (x : ℝ) : ℂ := ∑ k ∈ K, c k * e (x * ((k : ℝ) / (M : ℝ)))
  have hG_cont : Continuous G := continuous_sum_finset _ _ fun k _ =>
    continuous_const.mul (continuous_e.comp (continuous_id.mul continuous_const))
  have hnn : 0 ≤ ∫ x in (-h)..((M : ℝ) - h), ‖T x - G x‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
  have hexp_bessel : ∀ x : ℝ, ‖T x - G x‖ ^ 2 =
      ‖T x‖ ^ 2 - 2 * (T x * starRingEnd ℂ (G x)).re + ‖G x‖ ^ 2 := by
    intro x
    have h1 : ((‖T x - G x‖ ^ 2 : ℝ) : ℂ) = (T x - G x) * starRingEnd ℂ (T x - G x) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have h2 : (T x - G x) * starRingEnd ℂ (T x - G x) =
        ((‖T x‖ ^ 2 : ℝ) : ℂ) + ((‖G x‖ ^ 2 : ℝ) : ℂ) -
          (T x * starRingEnd ℂ (G x) + starRingEnd ℂ (T x * starRingEnd ℂ (G x))) := by
      have hT : T x * starRingEnd ℂ (T x) = ((‖T x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have hG : G x * starRingEnd ℂ (G x) = ((‖G x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have hc : starRingEnd ℂ (T x * starRingEnd ℂ (G x)) = G x * starRingEnd ℂ (T x) := by
        rw [map_mul, Complex.conj_conj, mul_comm]
      rw [map_sub, hc, ← hT, ← hG]; ring
    have hre := congrArg Complex.re (h1.trans h2)
    simp only [Complex.ofReal_re, Complex.add_re, Complex.sub_re, Complex.conj_re] at hre
    linarith
  have hcross_C : IntervalIntegrable (fun x : ℝ => T x * starRingEnd ℂ (G x)) volume (-h) ((M : ℝ) - h) := by
    have hsum : ∀ x, T x * starRingEnd ℂ (G x) =
        ∑ k ∈ K, starRingEnd ℂ (c k) * (T x * e (-(x * ((k : ℝ) / (M : ℝ))))) := fun x => by
      dsimp only [G]; rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [map_mul, ← e_neg]; ring
    simp_rw [hsum]
    exact intervalIntegrable_sum_finset _ _ _ _ fun k _ => (hT_int_M k).const_mul _
  have hcross_int : IntervalIntegrable (fun x : ℝ => (T x * starRingEnd ℂ (G x)).re) volume (-h) ((M : ℝ) - h) :=
    intervalIntegrable_re hcross_C
  have hG2_int : IntervalIntegrable (fun x : ℝ => ‖G x‖ ^ 2) volume (-h) ((M : ℝ) - h) :=
    (hG_cont.norm.pow 2).intervalIntegrable _ _
  simp_rw [hexp_bessel] at hnn
  rw [intervalIntegral.integral_add (hT_int2_M.sub (hcross_int.const_mul 2)) hG2_int,
    intervalIntegral.integral_sub hT_int2_M (hcross_int.const_mul 2),
    intervalIntegral.integral_const_mul] at hnn
  have hcross_val : ∫ x in (-h)..((M : ℝ) - h), (T x * starRingEnd ℂ (G x)).re =
      (M : ℝ) * ∑ k ∈ K, ‖c k‖ ^ 2 := by
    have hsum : ∀ x, T x * starRingEnd ℂ (G x) =
        ∑ k ∈ K, starRingEnd ℂ (c k) * (T x * e (-(x * ((k : ℝ) / (M : ℝ))))) := fun x => by
      dsimp only [G]; rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [map_mul, ← e_neg]; ring
    change ∫ x in (-h)..((M : ℝ) - h), Complex.reCLM (T x * starRingEnd ℂ (G x)) = _
    rw [ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM hcross_C]
    simp_rw [hsum]
    rw [intervalIntegral_sum_finset _ _ _ _ (fun k _ => (hT_int_M k).const_mul _)]
    have hterm : ∀ k ∈ K,
        (∫ x in (-h)..((M : ℝ) - h), starRingEnd ℂ (c k) * (T x * e (-(x * ((k : ℝ) / (M : ℝ)))))) =
        (((M : ℝ) * ‖c k‖ ^ 2 : ℝ) : ℂ) := by
      intro k _
      rw [intervalIntegral.integral_const_mul]
      have hck : ∫ x in (-h)..((M : ℝ) - h), T x * e (-(x * ((k : ℝ) / (M : ℝ)))) = (M : ℂ) * c k := by
        dsimp only [c]; rw [← mul_assoc]
        have hMneC : (M : ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
        rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast, mul_one_div_cancel hMneC, one_mul]
      rw [hck, show starRingEnd ℂ (c k) * ((M : ℂ) * c k) = (M : ℂ) * (c k * starRingEnd ℂ (c k)) by ring,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; rfl
    rw [Finset.sum_congr rfl hterm]
    change (∑ k ∈ K, (((M : ℝ) * ‖c k‖ ^ 2 : ℝ) : ℂ)).re = _
    rw [Complex.re_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => Complex.ofReal_re _
  have hG2_val : ∫ x in (-h)..((M : ℝ) - h), ‖G x‖ ^ 2 = (M : ℝ) * ∑ k ∈ K, ‖c k‖ ^ 2 :=
    gallagher_G2_val hMpos h K c
  have hB_raw : (M : ℝ) * ∑ k ∈ K, ‖c k‖ ^ 2 ≤ ∫ x in (-h)..(X : ℝ), ‖T x‖ ^ 2 := by
    rw [hcross_val, hG2_val, hT_ext_L2] at hnn; linarith
  have hsum_S : (1 / (M : ℝ)) * ∑ k ∈ K, ‖S ((k : ℝ) / (M : ℝ))‖ ^ 2 =
      (1 / (M : ℝ)) * ∑ k ∈ K, ‖S (-((k : ℝ) / (M : ℝ)))‖ ^ 2 := by
    apply congrArg ((1 / (M : ℝ)) * ·)
    refine Finset.sum_bij (fun k _ => -k) (fun k hk => ?_) (fun a _ b _ h => by omega)
      (fun l hl => ⟨-l, ?_, neg_neg l⟩) (fun k _ => by
        apply congrArg (fun x : ℝ => ‖S x‖ ^ 2)
        push_cast; rw [neg_div, neg_neg])
    · rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · rcases Finset.mem_Icc.mp hl with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [hsum_S]
  have hterm_le : ∀ k ∈ K,
      (2 * h / Real.pi) ^ 2 * ((1 / (M : ℝ)) * ‖S (-((k : ℝ) / (M : ℝ)))‖ ^ 2) ≤ (M : ℝ) * ‖c k‖ ^ 2 := by
    intro k hk
    have hk_abs : |(k : ℝ) / (M : ℝ)| ≤ Δ := by
      rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩
      have hN_le : (N : ℝ) ≤ (M : ℝ) * Δ := Nat.floor_le (by positivity)
      rw [abs_div, abs_of_pos hMpos, div_le_iff₀ hMpos]
      have hkN : |(k : ℝ)| ≤ (N : ℝ) := abs_le.mpr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      linarith
    have hge := hker_ge ((k : ℝ) / (M : ℝ)) hk_abs
    have hsq := pow_le_pow_left₀ (by positivity) hge 2
    rw [mul_pow] at hsq
    have hck_norm : ‖c k‖ = (1 / (M : ℝ)) * ‖∫ x in (-h)..(X : ℝ), T x * e (-(x * ((k : ℝ) / (M : ℝ))))‖ := by
      dsimp only [c]; rw [hT_ext_FT k, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hck_norm, mul_pow]
    have hscale : (M : ℝ) * ((1 / (M : ℝ)) ^ 2 * ‖∫ x in (-h)..(X : ℝ), T x * e (-(x * ((k : ℝ) / (M : ℝ))))‖ ^ 2) =
        (1 / (M : ℝ)) * ‖∫ x in (-h)..(X : ℝ), T x * e (-(x * ((k : ℝ) / (M : ℝ))))‖ ^ 2 := by
      have h1 : (M : ℝ) * (1 / (M : ℝ)) ^ 2 = 1 / (M : ℝ) := by field_simp [hMpos.ne']
      rw [← mul_assoc, h1]
    rw [hscale]
    have := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 1 / (M : ℝ) by positivity)
    linarith
  have hcomb : (2 * h / Real.pi) ^ 2 * ((1 / (M : ℝ)) * ∑ k ∈ K, ‖S (-((k : ℝ) / (M : ℝ)))‖ ^ 2) ≤
      ∫ x in (-h)..(X : ℝ), ‖T x‖ ^ 2 := by
    have hsum_le := Finset.sum_le_sum hterm_le
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_le
    exact hsum_le.trans hB_raw
  have hmul := mul_le_mul_of_nonneg_left hcomb (show (0 : ℝ) ≤ (Real.pi / (2 * h)) ^ 2 by positivity)
  have hcancel : (Real.pi / (2 * h)) ^ 2 * ((2 * h / Real.pi) ^ 2 * ((1 / (M : ℝ)) * ∑ k ∈ K, ‖S (-((k : ℝ) / (M : ℝ)))‖ ^ 2)) =
      (1 / (M : ℝ)) * ∑ k ∈ K, ‖S (-((k : ℝ) / (M : ℝ)))‖ ^ 2 := by
    field_simp [Real.pi_ne_zero, hh.ne']
  rwa [hcancel] at hmul

/-- Elementary Gallagher `L^2` short-interval inequality via periodic Bessel + Riemann sums. -/
lemma gallagher_L2_interval {X : ℕ} (hX : 1 ≤ X) (a : ℕ → ℂ) {h Δ : ℝ}
    (hh : 0 < h) (hΔ : Δ = 1 / (2 * h)) :
    let S (θ : ℝ) : ℂ := ∑ n ∈ Finset.Icc 1 X, a n * e ((n : ℝ) * θ)
    let T (x : ℝ) : ℂ :=
      ∑ n ∈ Finset.Icc 1 X, if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then a n else 0
    ∫ θ in (-Δ)..Δ, ‖S θ‖ ^ 2 ≤ (Real.pi / (2 * h)) ^ 2 * ∫ x in (-h)..(X : ℝ), ‖T x‖ ^ 2 := by
  intro S T
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hΔpos : 0 < Δ := by rw [hΔ]; positivity
  -- Step 1: Fourier transform of T on [-h, X]
  have hFT : ∀ θ : ℝ,
      ∫ x in (-h)..(X : ℝ), T x * e (-(x * θ)) =
        S (-θ) * (if θ = 0 then (h : ℂ) else (1 - e (h * θ)) / (-(((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I))) := by
    intro θ
    have hT_int : ∀ n ∈ Finset.Icc 1 X,
        IntervalIntegrable (fun x : ℝ => (if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then a n else 0) * e (-(x * θ)))
          volume (-h) (X : ℝ) := by
      intro n _
      have hmeas : Measurable (fun x : ℝ => (if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then a n else 0) * e (-(x * θ))) :=
        (Measurable.ite ((measurableSet_lt measurable_id measurable_const).inter
          (measurableSet_le measurable_const (measurable_id.add measurable_const)))
          measurable_const measurable_const).mul
          (continuous_e.comp (continuous_id.mul continuous_const).neg).measurable
      refine (intervalIntegrable_const (c := ‖a n‖)).mono_fun' hmeas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
      dsimp only; rw [norm_mul, norm_e, mul_one]; split_ifs <;> simp
    have hsum_eq : ∀ x : ℝ, T x * e (-(x * θ)) =
        ∑ n ∈ Finset.Icc 1 X, (if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then a n else 0) * e (-(x * θ)) := fun x => by
      dsimp only [T]; rw [Finset.sum_mul]
    simp_rw [hsum_eq]
    rw [intervalIntegral_sum_finset _ _ _ _ hT_int]
    have hterm : ∀ n ∈ Finset.Icc 1 X,
        (∫ x in (-h)..(X : ℝ), (if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then a n else 0) * e (-(x * θ))) =
        a n * e ((n : ℝ) * (-θ)) *
          (if θ = 0 then (h : ℂ) else (1 - e (h * θ)) / (-(((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I))) := by
      intro n hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have hnX : (n : ℝ) ≤ (X : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
      have hle_hX : -h ≤ (X : ℝ) := by linarith
      have hsub1 : (n : ℝ) - h ≤ (n : ℝ) := by linarith
      have h1 : (∫ x in (-h)..(X : ℝ), (if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then a n else 0) * e (-(x * θ))) =
          a n * ∫ x in ((n : ℝ) - h)..(n : ℝ), e (-(x * θ)) := by
        rw [intervalIntegral.integral_of_le hle_hX, intervalIntegral.integral_of_le hsub1]
        have hind : ∀ x ∈ Set.Ioc (-h) (X : ℝ),
            (if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then a n else 0) * e (-(x * θ)) =
            (Set.Ico ((n : ℝ) - h) (n : ℝ)).indicator (fun x => a n * e (-(x * θ))) x := by
          intro x _
          by_cases hcond : x < (n : ℝ) ∧ (n : ℝ) ≤ x + h
          · rw [if_pos hcond, Set.indicator_of_mem (s := Set.Ico ((n : ℝ) - h) (n : ℝ)) ⟨by linarith [hcond.2], hcond.1⟩]
          · rw [if_neg hcond, zero_mul,
              Set.indicator_of_notMem (s := Set.Ico ((n : ℝ) - h) (n : ℝ)) (fun hx => hcond ⟨hx.2, by linarith [hx.1]⟩)]
        rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hind]
        rw [MeasureTheory.setIntegral_indicator measurableSet_Ico]
        have hinter : Set.Ioc (-h) (X : ℝ) ∩ Set.Ico ((n : ℝ) - h) (n : ℝ) = Set.Ico ((n : ℝ) - h) (n : ℝ) := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ico]
          exact ⟨fun h => h.2, fun h => ⟨⟨by linarith [h.1, hn1], by linarith [h.2, hnX]⟩, h⟩⟩
        rw [hinter, MeasureTheory.integral_Ico_eq_integral_Ioc, MeasureTheory.integral_const_mul]
      rw [h1]
      by_cases hθ : θ = 0
      · subst hθ; simp [e_zero, sub_sub_cancel]
      · rw [if_neg hθ]
        set c : ℂ := -(((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I)
        have hc_ne : c ≠ 0 := neg_ne_zero.mpr (mul_ne_zero
          (Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hθ)) Complex.I_ne_zero)
        have hderiv : ∀ x ∈ Set.uIcc ((n : ℝ) - h) (n : ℝ),
            HasDerivAt (fun y : ℝ => Complex.exp (c * (y : ℂ)) / c) (e (-(x * θ))) x := by
          intro x _
          have hd1 : HasDerivAt (fun y : ℝ => c * (y : ℂ)) (c * 1) x := ((hasDerivAt_id x).ofReal_comp).const_mul c
          convert (hd1.cexp).div_const c using 1
          rw [mul_one, mul_div_cancel_right₀ _ hc_ne]
          unfold e; dsimp only [c]; congr 1; push_cast; ring
        have hcont : Continuous (fun x : ℝ => e (-(x * θ))) :=
          continuous_e.comp (continuous_id.mul continuous_const).neg
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
        have he1 : Complex.exp (c * ((n : ℝ) : ℂ)) = e ((n : ℝ) * (-θ)) := by
          unfold e; dsimp only [c]; congr 1; push_cast; ring
        have he2 : Complex.exp (c * (((n : ℝ) - h : ℝ) : ℂ)) = e ((n : ℝ) * (-θ)) * e (h * θ) := by
          rw [← e_add]; unfold e; dsimp only [c]; congr 1; push_cast; ring
        rw [he1, he2]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  -- Step 2: Lower bound on kernel factor for |θ| ≤ Δ = 1 / (2 h)
  have hker_ge : ∀ θ : ℝ, |θ| ≤ Δ →
      (2 * h / Real.pi) * ‖S (-θ)‖ ≤ ‖∫ x in (-h)..(X : ℝ), T x * e (-(x * θ))‖ := by
    intro θ hθ
    rw [hFT θ, norm_mul]
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    by_cases hθ0 : θ = 0
    · subst hθ0; rw [if_pos rfl, Complex.norm_real, Real.norm_of_nonneg hh.le]
      have hpi : 2 ≤ Real.pi := by linarith [Real.pi_gt_three]
      rw [div_le_iff₀ Real.pi_pos]; nlinarith only [hpi, hh]
    · rw [if_neg hθ0, norm_div, norm_one_sub_e, norm_neg, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs, abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num, abs_of_pos Real.pi_pos]
      have hθpos : 0 < |θ| := abs_pos.mpr hθ0
      have hu_le : Real.pi * h * |θ| ≤ Real.pi / 2 := by
        have h1 : h * |θ| ≤ 1 / 2 := by
          rw [hΔ] at hθ
          have hm := mul_le_mul_of_nonneg_left hθ hh.le
          have h2 : h * (1 / (2 * h)) = 1 / 2 := by field_simp [hh.ne']
          linarith
        nlinarith [Real.pi_pos]
      have hsin_ge : (2 / Real.pi) * (Real.pi * h * |θ|) ≤ |Real.sin (Real.pi * (h * θ))| := by
        have habs_sin : |Real.sin (Real.pi * (h * θ))| = Real.sin (Real.pi * h * |θ|) := by
          rcases le_or_gt 0 θ with hge | hlt
          · rw [abs_of_nonneg hge, show Real.pi * (h * θ) = Real.pi * h * θ by ring,
              abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
                (by linarith [Real.pi_pos, abs_of_nonneg hge ▸ hu_le]))]
          · rw [abs_of_neg hlt]
            have hθneg : 0 < -θ := neg_pos.mpr hlt
            have hnn : 0 ≤ Real.sin (Real.pi * h * (-θ)) :=
              Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
                (by linarith [Real.pi_pos, abs_of_neg hlt ▸ hu_le])
            rw [show Real.pi * (h * θ) = -(Real.pi * h * (-θ)) by ring, Real.sin_neg, abs_neg, abs_of_nonneg hnn]
        rw [habs_sin]
        exact Real.mul_le_sin (by positivity) hu_le
      rw [div_le_div_iff₀ Real.pi_pos (by positivity)]
      have h2 : (2 / Real.pi) * (Real.pi * h * |θ|) = 2 * h * |θ| := by field_simp [Real.pi_ne_zero]
      rw [h2] at hsin_ge
      nlinarith only [hsin_ge, Real.pi_pos]
  have hbessel : ∀ M : ℕ, (X : ℝ) + h ≤ (M : ℝ) →
      let N : ℕ := ⌊(M : ℝ) * Δ⌋₊
      (1 / (M : ℝ)) * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖S ((k : ℝ) / (M : ℝ))‖ ^ 2 ≤
        (Real.pi / (2 * h)) ^ 2 * ∫ x in (-h)..(X : ℝ), ‖T x‖ ^ 2 :=
    fun M hM => gallagher_bessel_step hX a hh hΔ hker_ge M hM
  -- Step 4: Lipschitz Riemann-sum passage M → ∞
  set A : ℝ := ∑ n ∈ Finset.Icc 1 X, ‖a n‖
  have hAnn : 0 ≤ A := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hS_bd : ∀ θ : ℝ, ‖S θ‖ ≤ A := fun θ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => by rw [norm_mul, norm_e, mul_one])
  have hS_lip : ∀ θ₁ θ₂ : ℝ, |‖S θ₁‖ ^ 2 - ‖S θ₂‖ ^ 2| ≤ 4 * Real.pi * (X : ℝ) * A ^ 2 * |θ₁ - θ₂| := by
    intro θ₁ θ₂
    have hdiff : ‖S θ₁ - S θ₂‖ ≤ 2 * Real.pi * (X : ℝ) * A * |θ₁ - θ₂| := by
      have hsub : S θ₁ - S θ₂ = ∑ n ∈ Finset.Icc 1 X, a n * (e ((n : ℝ) * θ₁) - e ((n : ℝ) * θ₂)) := by
        dsimp only [S]; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun n _ => by ring
      rw [hsub]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ n ∈ Finset.Icc 1 X, ‖a n * (e ((n : ℝ) * θ₁) - e ((n : ℝ) * θ₂))‖
          ≤ ∑ n ∈ Finset.Icc 1 X, ‖a n‖ * (2 * Real.pi * (X : ℝ) * |θ₁ - θ₂|) := by
            refine Finset.sum_le_sum fun n hn => ?_
            rw [norm_mul]
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            have hnX : (n : ℝ) ≤ (X : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
            have hfac : e ((n : ℝ) * θ₁) - e ((n : ℝ) * θ₂) =
                e ((n : ℝ) * θ₁) * (1 - e ((n : ℝ) * (θ₂ - θ₁))) := by
              rw [mul_sub, mul_one, ← e_add]; congr 2; ring
            rw [hfac, norm_mul, norm_e, one_mul, norm_one_sub_e]
            have hsin := Real.abs_sin_le_abs (x := Real.pi * ((n : ℝ) * (θ₂ - θ₁)))
            have habs_arg : |Real.pi * ((n : ℝ) * (θ₂ - θ₁))| = Real.pi * (n : ℝ) * |θ₁ - θ₂| := by
              rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_nonneg (Nat.cast_nonneg n), abs_sub_comm]; ring
            rw [habs_arg] at hsin
            have hnn_pi : 0 ≤ Real.pi * |θ₁ - θ₂| := by positivity
            nlinarith only [hsin, hnX, hnn_pi]
        _ = 2 * Real.pi * (X : ℝ) * A * |θ₁ - θ₂| := by rw [← Finset.sum_mul]; ring
    have hsq_diff : |‖S θ₁‖ ^ 2 - ‖S θ₂‖ ^ 2| = |‖S θ₁‖ - ‖S θ₂‖| * (‖S θ₁‖ + ‖S θ₂‖) := by
      rw [show ‖S θ₁‖ ^ 2 - ‖S θ₂‖ ^ 2 = (‖S θ₁‖ - ‖S θ₂‖) * (‖S θ₁‖ + ‖S θ₂‖) by ring,
        abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    rw [hsq_diff]
    have h1 : |‖S θ₁‖ - ‖S θ₂‖| ≤ 2 * Real.pi * (X : ℝ) * A * |θ₁ - θ₂| :=
      (abs_norm_sub_norm_le _ _).trans hdiff
    have h2 : ‖S θ₁‖ + ‖S θ₂‖ ≤ 2 * A := by linarith [hS_bd θ₁, hS_bd θ₂]
    calc |‖S θ₁‖ - ‖S θ₂‖| * (‖S θ₁‖ + ‖S θ₂‖)
        ≤ (2 * Real.pi * (X : ℝ) * A * |θ₁ - θ₂|) * (2 * A) :=
          mul_le_mul h1 h2 (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
      _ = 4 * Real.pi * (X : ℝ) * A ^ 2 * |θ₁ - θ₂| := by ring
  have hS_cont : Continuous (fun θ : ℝ => ‖S θ‖ ^ 2) :=
    (continuous_sum_finset _ _ fun n _ => continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))).norm.pow 2
  set L : ℝ := 4 * Real.pi * (X : ℝ) * A ^ 2
  have hLnn : 0 ≤ L := by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let M : ℕ := max (⌈(X : ℝ) + h + 1⌉₊) (⌈(2 * Δ * L + 2 * A ^ 2 + 1) / ε + 1⌉₊)
  have hM_Xh : (X : ℝ) + h ≤ (M : ℝ) := by
    have h1 : (⌈(X : ℝ) + h + 1⌉₊ : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left _ _
    linarith [Nat.le_ceil ((X : ℝ) + h + 1)]
  have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
  have hM_eps : (2 * Δ * L + 2 * A ^ 2) / (M : ℝ) ≤ ε := by
    have h1 : (⌈(2 * Δ * L + 2 * A ^ 2 + 1) / ε + 1⌉₊ : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right _ _
    have h2 : (2 * Δ * L + 2 * A ^ 2 + 1) / ε + 1 ≤ (M : ℝ) := (Nat.le_ceil _).trans h1
    rw [div_le_iff₀ hMpos]
    have h3 : 2 * Δ * L + 2 * A ^ 2 + 1 ≤ ((M : ℝ) - 1) * ε := by
      have := (div_le_iff₀ hε).mp (by linarith : (2 * Δ * L + 2 * A ^ 2 + 1) / ε ≤ (M : ℝ) - 1)
      linarith
    nlinarith only [h3, hε]
  let N : ℕ := ⌊(M : ℝ) * Δ⌋₊
  have hNM_le : (N : ℝ) / (M : ℝ) ≤ Δ :=
    (div_le_iff₀ hMpos).mpr (by rw [mul_comm]; exact Nat.floor_le (by positivity))
  have hΔ_sub : Δ - (N : ℝ) / (M : ℝ) ≤ 1 / (M : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((M : ℝ) * Δ)
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hMpos]
    linarith
  -- Split [-Δ, Δ] = [-Δ, -N/M] ∪ [-N/M, N/M] ∪ [N/M, Δ]
  have hsplit : ∫ θ in (-Δ)..Δ, ‖S θ‖ ^ 2 =
      (∫ θ in (-Δ)..(-((N : ℝ) / (M : ℝ))), ‖S θ‖ ^ 2) +
      (∫ θ in (-((N : ℝ) / (M : ℝ)))..((N : ℝ) / (M : ℝ)), ‖S θ‖ ^ 2) +
      (∫ θ in ((N : ℝ) / (M : ℝ))..Δ, ‖S θ‖ ^ 2) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hS_cont.intervalIntegrable _ _) (hS_cont.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hS_cont.intervalIntegrable _ _) (hS_cont.intervalIntegrable _ _)]
  have htailL : ∫ θ in (-Δ)..(-((N : ℝ) / (M : ℝ))), ‖S θ‖ ^ 2 ≤ A ^ 2 / (M : ℝ) := by
    calc ∫ θ in (-Δ)..(-((N : ℝ) / (M : ℝ))), ‖S θ‖ ^ 2
        ≤ ∫ _θ in (-Δ)..(-((N : ℝ) / (M : ℝ))), A ^ 2 :=
          intervalIntegral.integral_mono_on (by linarith) (hS_cont.intervalIntegrable _ _) intervalIntegrable_const
            fun θ _ => pow_le_pow_left₀ (norm_nonneg _) (hS_bd θ) 2
      _ = (Δ - (N : ℝ) / (M : ℝ)) * A ^ 2 := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ (1 / (M : ℝ)) * A ^ 2 := mul_le_mul_of_nonneg_right hΔ_sub (sq_nonneg A)
      _ = A ^ 2 / (M : ℝ) := by ring
  have htailR : ∫ θ in ((N : ℝ) / (M : ℝ))..Δ, ‖S θ‖ ^ 2 ≤ A ^ 2 / (M : ℝ) := by
    calc ∫ θ in ((N : ℝ) / (M : ℝ))..Δ, ‖S θ‖ ^ 2
        ≤ ∫ _θ in ((N : ℝ) / (M : ℝ))..Δ, A ^ 2 :=
          intervalIntegral.integral_mono_on hNM_le (hS_cont.intervalIntegrable _ _) intervalIntegrable_const
            fun θ _ => pow_le_pow_left₀ (norm_nonneg _) (hS_bd θ) 2
      _ = (Δ - (N : ℝ) / (M : ℝ)) * A ^ 2 := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ (1 / (M : ℝ)) * A ^ 2 := mul_le_mul_of_nonneg_right hΔ_sub (sq_nonneg A)
      _ = A ^ 2 / (M : ℝ) := by ring
  have hmid : ∫ θ in (-((N : ℝ) / (M : ℝ)))..((N : ℝ) / (M : ℝ)), ‖S θ‖ ^ 2 ≤
      (1 / (M : ℝ)) * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖S ((k : ℝ) / (M : ℝ))‖ ^ 2 +
      2 * Δ * L / (M : ℝ) := by
    -- Telescope integral over k ∈ [-N, N - 1] (i.e. i ∈ range (2 * N))
    have htele : ∫ θ in (-((N : ℝ) / (M : ℝ)))..((N : ℝ) / (M : ℝ)), ‖S θ‖ ^ 2 =
        ∑ i ∈ Finset.range (2 * N),
          ∫ θ in ((((i : ℤ) - (N : ℤ) : ℤ) : ℝ) / (M : ℝ))..((((i : ℤ) + 1 - (N : ℤ) : ℤ) : ℝ) / (M : ℝ)), ‖S θ‖ ^ 2 := by
      have hind : ∀ m : ℕ,
          ∫ θ in (-((N : ℝ) / (M : ℝ)))..((((m : ℤ) - (N : ℤ) : ℤ) : ℝ) / (M : ℝ)), ‖S θ‖ ^ 2 =
          ∑ i ∈ Finset.range m,
            ∫ θ in ((((i : ℤ) - (N : ℤ) : ℤ) : ℝ) / (M : ℝ))..((((i : ℤ) + 1 - (N : ℤ) : ℤ) : ℝ) / (M : ℝ)), ‖S θ‖ ^ 2 := by
        intro m
        induction m with
        | zero => simp [neg_div]
        | succ m ih =>
          rw [Finset.sum_range_succ, ← ih]
          have heq_top : ((((m + 1 : ℕ) : ℤ) - (N : ℤ) : ℤ) : ℝ) = ((((m : ℤ) + 1 - (N : ℤ) : ℤ) : ℝ)) := by
            push_cast; ring
          rw [heq_top]
          exact (intervalIntegral.integral_add_adjacent_intervals
            (hS_cont.intervalIntegrable _ _) (hS_cont.intervalIntegrable _ _)).symm
      have h2N := hind (2 * N)
      have htop : ((((2 * N : ℕ) : ℤ) - (N : ℤ) : ℤ) : ℝ) / (M : ℝ) = (N : ℝ) / (M : ℝ) := by
        push_cast; ring
      rwa [htop] at h2N
    rw [htele]
    have hcell : ∀ i ∈ Finset.range (2 * N),
        (∫ θ in ((((i : ℤ) - (N : ℤ) : ℤ) : ℝ) / (M : ℝ))..((((i : ℤ) + 1 - (N : ℤ) : ℤ) : ℝ) / (M : ℝ)), ‖S θ‖ ^ 2) ≤
        (1 / (M : ℝ)) * ‖S ((((i : ℤ) - (N : ℤ) : ℤ) : ℝ) / (M : ℝ))‖ ^ 2 + L / (M : ℝ) ^ 2 := by
      intro i _
      set x₀ : ℝ := ((((i : ℤ) - (N : ℤ) : ℤ) : ℝ) / (M : ℝ))
      set x₁ : ℝ := ((((i : ℤ) + 1 - (N : ℤ) : ℤ) : ℝ) / (M : ℝ))
      have hdx : x₁ - x₀ = 1 / (M : ℝ) := by dsimp [x₀, x₁]; push_cast; field_simp [hMpos.ne']; ring
      have hle : x₀ ≤ x₁ := by linarith [show (0 : ℝ) < 1 / (M : ℝ) by positivity]
      calc ∫ θ in x₀..x₁, ‖S θ‖ ^ 2
          ≤ ∫ _θ in x₀..x₁, (‖S x₀‖ ^ 2 + L / (M : ℝ)) := by
            refine intervalIntegral.integral_mono_on hle (hS_cont.intervalIntegrable _ _) intervalIntegrable_const fun θ hθ => ?_
            have hlip := hS_lip θ x₀
            have habs : |θ - x₀| ≤ 1 / (M : ℝ) := by rw [abs_of_nonneg (by linarith [hθ.1])]; linarith [hθ.2, hdx]
            have h1 := (le_abs_self (‖S θ‖ ^ 2 - ‖S x₀‖ ^ 2)).trans hlip
            have h2 : L * |θ - x₀| ≤ L * (1 / (M : ℝ)) := mul_le_mul_of_nonneg_left habs hLnn
            rw [mul_one_div] at h2
            linarith
        _ = (1 / (M : ℝ)) * (‖S x₀‖ ^ 2 + L / (M : ℝ)) := by rw [intervalIntegral.integral_const, smul_eq_mul, hdx]
        _ = (1 / (M : ℝ)) * ‖S x₀‖ ^ 2 + L / (M : ℝ) ^ 2 := by ring
    refine (Finset.sum_le_sum hcell).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hsum_sub :
        ∑ i ∈ Finset.range (2 * N), ‖S ((((i : ℤ) - (N : ℤ) : ℤ) : ℝ) / (M : ℝ))‖ ^ 2 ≤
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖S ((k : ℝ) / (M : ℝ))‖ ^ 2 := by
      calc ∑ i ∈ Finset.range (2 * N), ‖S ((((i : ℤ) - (N : ℤ) : ℤ) : ℝ) / (M : ℝ))‖ ^ 2
          = ∑ k ∈ (Finset.range (2 * N)).image (fun i : ℕ => (i : ℤ) - (N : ℤ)), ‖S ((k : ℝ) / (M : ℝ))‖ ^ 2 := by
            symm; exact Finset.sum_image fun a _ b _ h => by omega
        _ ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖S ((k : ℝ) / (M : ℝ))‖ ^ 2 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun _ _ _ => sq_nonneg _)
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
            have hi' := Finset.mem_range.mp hi
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have herr_le : ((2 * N : ℕ) : ℝ) * (L / (M : ℝ) ^ 2) ≤ 2 * Δ * L / (M : ℝ) := by
      have hN_le : (N : ℝ) ≤ (M : ℝ) * Δ := Nat.floor_le (by positivity)
      rw [Nat.cast_mul, Nat.cast_ofNat]
      have h1 : 2 * (N : ℝ) * (L / (M : ℝ) ^ 2) ≤ 2 * ((M : ℝ) * Δ) * (L / (M : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h2 : 2 * ((M : ℝ) * Δ) * (L / (M : ℝ) ^ 2) = 2 * Δ * L / (M : ℝ) := by field_simp [hMpos.ne']
      linarith
    have hmul_sub := mul_le_mul_of_nonneg_left hsum_sub (show (0 : ℝ) ≤ 1 / (M : ℝ) by positivity)
    linarith
  have hB := hbessel M hM_Xh
  have hsum_err : A ^ 2 / (M : ℝ) + (2 * Δ * L / (M : ℝ)) + A ^ 2 / (M : ℝ) = (2 * Δ * L + 2 * A ^ 2) / (M : ℝ) := by ring
  linarith [hsplit, htailL, htailR, hmid, hB, hM_eps, hsum_err]


end SingleN2sMain
