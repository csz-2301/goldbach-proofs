import Mathlib
import Conjectures.QuadraticPrimes.LpfBaseline
import Conjectures.QuadraticPrimes.RedAForcedCompositeLargeFactor
import Conjectures.QuadraticPrimes.SieveSquareTail

noncomputable section

section

open scoped BigOperators Classical SchwartzMap
open Finset Filter Set
open Conjectures.QuadraticPrimes.LpfBaselineAux
open Conjectures.QuadraticPrimes.LpfBaselineRootPhases
open Conjectures.QuadraticPrimes.LpfBaselineDensity
open Conjectures.QuadraticPrimes.RedAForcedClass

namespace Conjectures.QuadraticPrimes.RedASquarefreeMod

def baseSign : Fin 4 → ℤ
  | 0 => 1
  | 1 => -1
  | 2 => -1
  | 3 => 1

def baseMod : Fin 4 → ℕ
  | 0 => 5
  | 1 => 10
  | 2 => 25
  | 3 => 50

def baseRes : Fin 4 → ℕ
  | 0 => 2
  | 1 => 7
  | 2 => 7
  | 3 => 7

theorem baseMod_dvd_50 (i : Fin 4) : baseMod i ∣ 50 := by
  fin_cases i <;> decide

theorem baseMod_ge_five (i : Fin 4) : 5 ≤ baseMod i := by
  fin_cases i <;> decide

theorem baseRes_lt (i : Fin 4) : baseRes i < baseMod i := by
  fin_cases i <;> decide

theorem baseMod_dvd_sq_add_one (i : Fin 4) : baseMod i ∣ baseRes i ^ 2 + 1 := by
  fin_cases i <;> decide

theorem abs_baseSign (i : Fin 4) : |(baseSign i : ℝ)| = 1 := by
  fin_cases i <;> norm_num [baseSign]

theorem sum_baseSign_div_baseMod :
    (∑ i : Fin 4, (baseSign i : ℝ) / (baseMod i : ℝ)) = 2 / 25 := by
  rw [Fin.sum_univ_four]
  norm_num [baseSign, baseMod]

private theorem base_indicator_fin50 :
    ∀ m : Fin 50,
      (if m.val % 10 = 2 ∧ ¬ (25 ∣ m.val ^ 2 + 1) then (1 : ℤ) else 0) =
        (if m.val % 5 = 2 then (1 : ℤ) else 0) -
        (if m.val % 10 = 7 then (1 : ℤ) else 0) -
        (if m.val % 25 = 7 then (1 : ℤ) else 0) +
        (if m.val % 50 = 7 then (1 : ℤ) else 0) := by
  decide

theorem base_indicator_eq (n : ℤ) :
    (if n % 10 = 2 ∧ ¬ ((25 : ℤ) ∣ n ^ 2 + 1) then (1 : ℝ) else 0) =
      ∑ i : Fin 4, (baseSign i : ℝ) *
        (if (baseMod i : ℤ) ∣ n - (baseRes i : ℤ) then (1 : ℝ) else 0) := by
  let m : ℕ := (n % 50).toNat
  have hmod_nn : 0 ≤ n % 50 := Int.emod_nonneg n (by norm_num)
  have hmod_lt : n % 50 < 50 := Int.emod_lt_of_pos n (by norm_num)
  have hm_eq : (m : ℤ) = n % 50 := Int.toNat_of_nonneg hmod_nn
  have hm_lt : m < 50 := by omega
  have h50_dvd : (50 : ℤ) ∣ n - (m : ℤ) := ⟨n / 50, by rw [hm_eq]; omega⟩
  have hdvd_shift (q r : ℕ) (hq : q ∣ 50) :
      ((q : ℤ) ∣ n - (r : ℤ)) ↔ ((q : ℤ) ∣ (m : ℤ) - (r : ℤ)) := by
    have hq_nm : (q : ℤ) ∣ n - (m : ℤ) := (by exact_mod_cast hq : (q : ℤ) ∣ 50).trans h50_dvd
    have heq : n - (r : ℤ) = ((m : ℤ) - (r : ℤ)) + (n - (m : ℤ)) := by ring
    rw [heq, dvd_add_left hq_nm]
  have h10_iff : n % 10 = 2 ↔ m % 10 = 2 := by
    have h10_nm : (10 : ℤ) ∣ n - (m : ℤ) := (by norm_num : (10 : ℤ) ∣ 50).trans h50_dvd
    obtain ⟨t, ht⟩ := h10_nm
    have hn_eq : n = (m : ℤ) + 10 * t := by linarith
    rw [hn_eq, Int.add_mul_emod_self_left]
    have hcast : ((m % 10 : ℕ) : ℤ) = (m : ℤ) % 10 := by
      rw [Int.natCast_emod]
      simp
    rw [← hcast]
    exact_mod_cast (Iff.rfl : m % 10 = 2 ↔ m % 10 = 2)
  have h25_iff : ((25 : ℤ) ∣ n ^ 2 + 1) ↔ (25 ∣ m ^ 2 + 1) := by
    have h25_nm : (25 : ℤ) ∣ n - (m : ℤ) := (by norm_num : (25 : ℤ) ∣ 50).trans h50_dvd
    have h25_sq : (25 : ℤ) ∣ (n ^ 2 + 1) - ((m : ℤ) ^ 2 + 1) := by
      have hfac : (n ^ 2 + 1) - ((m : ℤ) ^ 2 + 1) = (n - (m : ℤ)) * (n + (m : ℤ)) := by ring
      rw [hfac]
      exact dvd_mul_of_dvd_left h25_nm _
    have heq : n ^ 2 + 1 = ((m : ℤ) ^ 2 + 1) + ((n ^ 2 + 1) - ((m : ℤ) ^ 2 + 1)) := by ring
    rw [heq, dvd_add_left h25_sq]
    exact_mod_cast (Iff.rfl : 25 ∣ m ^ 2 + 1 ↔ 25 ∣ m ^ 2 + 1)
  have hmod_iff (i : Fin 4) : ((baseMod i : ℤ) ∣ n - (baseRes i : ℤ)) ↔ m % baseMod i = baseRes i := by
    rw [hdvd_shift (baseMod i) (baseRes i) (baseMod_dvd_50 i)]
    exact (nat_mod_eq_iff_int_dvd_sub (baseRes_lt i)).symm
  have h50 := base_indicator_fin50 ⟨m, hm_lt⟩
  have hR : ((if m % 10 = 2 ∧ ¬ (25 ∣ m ^ 2 + 1) then (1 : ℤ) else 0 : ℤ) : ℝ) =
      (((if m % 5 = 2 then (1 : ℤ) else 0) -
        (if m % 10 = 7 then (1 : ℤ) else 0) -
        (if m % 25 = 7 then (1 : ℤ) else 0) +
        (if m % 50 = 7 then (1 : ℤ) else 0) : ℤ) : ℝ) := congrArg Int.cast h50
  have hite {P : Prop} [Decidable P] : ((if P then (1 : ℤ) else 0 : ℤ) : ℝ) = if P then (1 : ℝ) else 0 := by
    split_ifs <;> simp
  have hite_eq {P : Prop} [d1 : Decidable P] [d2 : Decidable P] :
      (@ite ℝ P d1 1 0) = (@ite ℝ P d2 1 0) := by
    by_cases h : P
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]
  simp only [Int.cast_add, Int.cast_sub, hite] at hR
  rw [Fin.sum_univ_four]
  simp only [h10_iff, h25_iff, hmod_iff]
  simp only [baseSign, baseMod, baseRes, Int.cast_one, Int.cast_neg]
  have hcongr {a b c d e a' b' c' d' e' : ℝ}
      (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') (he : e = e')
      (h : a' = b' - c' - d' + e') : a = 1 * b + -1 * c + -1 * d + 1 * e := by
    linarith
  exact hcongr hite_eq hite_eq hite_eq hite_eq hite_eq hR

def sfPrimes (y₀ : ℕ) : Finset ℕ :=
  (Finset.Ioc 5 y₀).filter (fun p => p.Prime ∧ p % 4 = 1)

def sfProd (y₀ : ℕ) : ℕ := ∏ p ∈ sfPrimes y₀, p

def sfMod (y₀ : ℕ) : ℕ := 10 * sfProd y₀

def goodInt (y₀ : ℕ) (n : ℤ) : Prop :=
  n % 10 = 2 ∧ ¬ ((25 : ℤ) ∣ n ^ 2 + 1) ∧
    ∀ p ∈ sfPrimes y₀, ¬ (((p ^ 2 : ℕ) : ℤ) ∣ n ^ 2 + 1)

theorem mem_sfPrimes_props {y₀ p : ℕ} (hp : p ∈ sfPrimes y₀) :
    p.Prime ∧ p % 4 = 1 ∧ 13 ≤ p ∧ p ≤ y₀ := by
  obtain ⟨hpI, hpP, hp4⟩ := Finset.mem_filter.mp hp
  obtain ⟨hp5, hpy⟩ := Finset.mem_Ioc.mp hpI
  have h13 : 13 ≤ p := by
    have h9 : p ≠ 9 := by
      intro h; rw [h] at hpP; exact absurd hpP (by norm_num)
    omega
  exact ⟨hpP, hp4, h13, hpy⟩

theorem sfProd_pos (y₀ : ℕ) : 0 < sfProd y₀ :=
  Finset.prod_pos fun _ hp => (mem_sfPrimes_props hp).1.pos

theorem sfMod_ge_ten (y₀ : ℕ) : 10 ≤ sfMod y₀ := by
  have := sfProd_pos y₀
  unfold sfMod
  omega

theorem sfMod_pos (y₀ : ℕ) : 0 < sfMod y₀ := by
  have := sfMod_ge_ten y₀
  omega

theorem goodInt_mod_ten {y₀ n : ℕ} (h : goodInt y₀ (n : ℤ)) : n % 10 = 2 := by
  have h1 : ((n % 10 : ℕ) : ℤ) = (2 : ℤ) := by
    rw [Int.natCast_emod]
    exact h.1
  exact_mod_cast h1

theorem goodInt_even {y₀ n : ℕ} (h : goodInt y₀ (n : ℤ)) : Even n := by
  have h10 := goodInt_mod_ten h
  exact Nat.even_iff.mpr (by omega)

theorem goodInt_five_dvd {y₀ n : ℕ} (h : goodInt y₀ (n : ℤ)) : 5 ∣ n ^ 2 + 1 := by
  have h10 := goodInt_mod_ten h
  set q := n / 10
  have hdiv : n = 10 * q + 2 := by omega
  refine ⟨20 * q ^ 2 + 8 * q + 1, ?_⟩
  rw [hdiv]
  ring

theorem goodInt_no_small_prime_sq_dvd {y₀ n q : ℕ} (h : goodInt y₀ (n : ℤ))
    (hq : q.Prime) (hqy : q ≤ y₀) : ¬ (q ^ 2 ∣ n ^ 2 + 1) := by
  by_cases hq2 : q = 2
  · subst hq2
    rintro ⟨k, hk⟩
    have h10 := goodInt_mod_ten h
    have hn2 : n = 2 * (n / 2) := by omega
    rw [hn2] at hk
    have : (2 * (n / 2)) ^ 2 + 1 = 4 * (n / 2) ^ 2 + 1 := by ring
    omega
  · by_cases hq5 : q = 5
    · subst hq5
      intro hd
      apply h.2.1
      have : ((5 ^ 2 : ℕ) : ℤ) ∣ (n : ℤ) ^ 2 + 1 := by exact_mod_cast hd
      simpa using this
    · have hodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq2
      have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
      rcases hq4 with h1 | h3
      · have hqgt5 : 5 < q := by
          have := hq.two_le
          omega
        have hmem : q ∈ sfPrimes y₀ :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hqgt5, hqy⟩, hq, h1⟩
        intro hd
        exact h.2.2 q hmem (by exact_mod_cast hd)
      · intro hd
        have hqd : q ∣ n ^ 2 + 1 := (dvd_pow_self q (by norm_num : 2 ≠ 0)).trans hd
        have hpos : 0 < rho q := rho_pos_of_quadratic_multiple hq.pos hqd
        have hzero : rho q = 0 := by
          rw [rho_prime_formula hq, ite_eq_right hq2, ite_eq_right (by omega : q % 4 ≠ 1)]
        omega

theorem int_coprime_mul_dvd {a b : ℕ} {z : ℤ} (hcop : a.Coprime b)
    (ha : (a : ℤ) ∣ z) (hb : (b : ℤ) ∣ z) : ((a * b : ℕ) : ℤ) ∣ z := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  have hcopZ : IsCoprime (a : ℤ) (b : ℤ) := Int.isCoprime_iff_nat_coprime.mpr hcop
  obtain ⟨x, y, hxy⟩ := hcopZ
  refine ⟨x * v + y * u, ?_⟩
  push_cast
  linear_combination -z * hxy + x * (a : ℤ) * hv + y * (b : ℤ) * hu

theorem int_dvd_sub_of_nat_modEq {a b m : ℕ} (h : a ≡ b [MOD m]) :
    (m : ℤ) ∣ (a : ℤ) - (b : ℤ) := by
  refine ⟨(a / m : ℕ) - (b / m : ℕ), ?_⟩
  have ha : (m : ℤ) * (a / m : ℕ) + (a % m : ℕ) = (a : ℤ) := by
    exact_mod_cast Nat.div_add_mod a m
  have hb : (m : ℤ) * (b / m : ℕ) + (b % m : ℕ) = (b : ℤ) := by
    exact_mod_cast Nat.div_add_mod b m
  have hm : ((a % m : ℕ) : ℤ) = ((b % m : ℕ) : ℤ) := by exact_mod_cast h
  linarith

theorem prime_dvd_finset_prod_iff {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    p ∣ ∏ q ∈ s, q ↔ ∃ q ∈ s, p ∣ q := by
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, hp.dvd_mul, ih]
    simp only [Finset.mem_insert, exists_eq_or_imp]

theorem powerset_inclusion_exclusion (S : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (if ∀ p ∈ S, ¬ P p then (1 : ℝ) else 0) =
      ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * (if ∀ p ∈ T, P p then (1 : ℝ) else 0) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro T hT1 hT2
      obtain ⟨T', _, rfl⟩ := Finset.mem_image.mp hT2
      exact ha ((Finset.mem_powerset.mp hT1) (Finset.mem_insert_self a T'))
    have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset ℕ)) := by
      intro T₁ hT₁ T₂ hT₂ heq
      have ha1 : a ∉ T₁ := fun h => ha ((Finset.mem_powerset.mp hT₁) h)
      have ha2 : a ∉ T₂ := fun h => ha ((Finset.mem_powerset.mp hT₂) h)
      have := congrArg (fun u => u.erase a) heq
      simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj]
    have himg :
        (∑ T ∈ s.powerset, (-1 : ℝ) ^ (insert a T).card *
          (if ∀ p ∈ insert a T, P p then (1 : ℝ) else 0)) =
        -(if P a then (1 : ℝ) else 0) *
          ∑ T ∈ s.powerset, (-1 : ℝ) ^ T.card * (if ∀ p ∈ T, P p then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro T hT
      have haT : a ∉ T := fun h => ha ((Finset.mem_powerset.mp hT) h)
      rw [Finset.card_insert_of_notMem haT, pow_succ]
      by_cases hPa : P a
      · by_cases hPT : ∀ p ∈ T, P p
        · have hPi : ∀ p ∈ insert a T, P p := by
            intro p hp
            rcases Finset.mem_insert.mp hp with rfl | hpT
            · exact hPa
            · exact hPT p hpT
          rw [ite_eq_left hPa, ite_eq_left hPT, ite_eq_left hPi]
          ring
        · have hPi : ¬ ∀ p ∈ insert a T, P p :=
            fun h => hPT fun p hp => h p (Finset.mem_insert_of_mem hp)
          rw [ite_eq_left hPa, ite_eq_right hPT, ite_eq_right hPi]
          ring
      · have hnot : ¬ (∀ p ∈ insert a T, P p) := fun h => hPa (h a (Finset.mem_insert_self a T))
        rw [ite_eq_right hnot, ite_eq_right hPa]
        ring
    rw [himg]
    have hcomb :
        (∑ T ∈ s.powerset, (-1 : ℝ) ^ T.card * (if ∀ p ∈ T, P p then (1 : ℝ) else 0)) +
          -(if P a then (1 : ℝ) else 0) *
            (∑ T ∈ s.powerset, (-1 : ℝ) ^ T.card * (if ∀ p ∈ T, P p then (1 : ℝ) else 0)) =
        (1 - if P a then (1 : ℝ) else 0) *
          (∑ T ∈ s.powerset, (-1 : ℝ) ^ T.card * (if ∀ p ∈ T, P p then (1 : ℝ) else 0)) := by ring
    rw [hcomb, ← ih]
    by_cases hPa : P a
    · have hnot : ¬ (∀ p ∈ insert a s, ¬ P p) := fun h => h a (Finset.mem_insert_self a s) hPa
      rw [ite_eq_right hnot, ite_eq_left hPa]
      ring
    · by_cases hPs : ∀ p ∈ s, ¬ P p
      · have hPi : ∀ p ∈ insert a s, ¬ P p := by
          intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hps
          · exact hPa
          · exact hPs p hps
        rw [ite_eq_left hPi, ite_eq_right hPa, ite_eq_left hPs]
        ring
      · have hPi : ¬ ∀ p ∈ insert a s, ¬ P p :=
          fun h => hPs fun p hp => h p (Finset.mem_insert_of_mem hp)
        rw [ite_eq_right hPi, ite_eq_right hPa, ite_eq_right hPs]
        ring

theorem quadratic_dvd_eq_sum_roots {Q : ℕ} (hQ : 0 < Q) (n : ℤ) :
    (if (Q : ℤ) ∣ n ^ 2 + 1 then (1 : ℝ) else 0) =
      ∑ s ∈ quadraticRoots Q, if (Q : ℤ) ∣ n - (s.val : ℤ) then (1 : ℝ) else 0 := by
  have hQZ : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ
  let r : ℕ := (n % (Q : ℤ)).toNat
  have hr_nn : 0 ≤ n % (Q : ℤ) := Int.emod_nonneg n hQZ.ne'
  have hr_ltZ : n % (Q : ℤ) < (Q : ℤ) := Int.emod_lt_of_pos n hQZ
  have hr_eq : (r : ℤ) = n % (Q : ℤ) := Int.toNat_of_nonneg hr_nn
  have hr_lt : r < Q := by omega
  let s₀ : Fin Q := ⟨r, hr_lt⟩
  have hQ_nr : (Q : ℤ) ∣ n - (r : ℤ) :=
    ⟨n / (Q : ℤ), by rw [hr_eq]; linarith [Int.mul_ediv_add_emod n (Q : ℤ)]⟩
  have hs_iff (s : Fin Q) : ((Q : ℤ) ∣ n - (s.val : ℤ)) ↔ s = s₀ := by
    have heq : n - (s.val : ℤ) = ((r : ℤ) - (s.val : ℤ)) + (n - (r : ℤ)) := by ring
    rw [heq, dvd_add_left hQ_nr]
    constructor
    · rintro ⟨t, ht⟩
      have hsZ : (s.val : ℤ) < (Q : ℤ) := by exact_mod_cast s.isLt
      have hrZ : (r : ℤ) < (Q : ℤ) := by exact_mod_cast hr_lt
      have ht0 : t = 0 := by nlinarith
      have : (r : ℤ) = (s.val : ℤ) := by rw [ht0, mul_zero] at ht; linarith
      exact Fin.ext (by exact_mod_cast this.symm)
    · intro h
      rw [h]
      simp [s₀]
  have hmem_iff : s₀ ∈ quadraticRoots Q ↔ (Q : ℤ) ∣ n ^ 2 + 1 := by
    have hQ_sq : (Q : ℤ) ∣ (n ^ 2 + 1) - ((r : ℤ) ^ 2 + 1) := by
      have hfac : (n ^ 2 + 1) - ((r : ℤ) ^ 2 + 1) = (n - (r : ℤ)) * (n + (r : ℤ)) := by ring
      rw [hfac]
      exact dvd_mul_of_dvd_left hQ_nr _
    have heq : n ^ 2 + 1 = ((r : ℤ) ^ 2 + 1) + ((n ^ 2 + 1) - ((r : ℤ) ^ 2 + 1)) := by ring
    simp only [quadraticRoots, Finset.mem_filter, Finset.mem_univ, true_and, s₀]
    conv_rhs => rw [heq, dvd_add_left hQ_sq]
  by_cases hdiv : (Q : ℤ) ∣ n ^ 2 + 1
  · rw [ite_eq_left hdiv]
    symm
    rw [Finset.sum_eq_single s₀]
    · rw [ite_eq_left ((hs_iff s₀).mpr rfl)]
    · intro s _ hne
      rw [ite_eq_right (fun hc => hne ((hs_iff s).mp hc))]
    · intro hnot
      exact absurd (hmem_iff.mpr hdiv) hnot
  · rw [ite_eq_right hdiv]
    symm
    apply Finset.sum_eq_zero
    intro s hs
    have hne : s ≠ s₀ := fun h => hdiv (hmem_iff.mp (h ▸ hs))
    rw [ite_eq_right (fun hc => hne ((hs_iff s).mp hc))]

theorem rho_prime_sq_eq_two {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    rho (p ^ 2) = 2 := by
  have hp2 : p ≠ 2 := by omega
  have h1 := rho_prime_power hp 1
  have h2 := rho_prime_eq_character hp
  have h3 : rho p = 2 := by rw [rho_prime_formula hp, ite_eq_right hp2, ite_eq_left hp4]
  have hc : chiFour p = 1 := by
    rw [h3] at h2
    push_cast at h2
    linarith
  have hpow : chiFour (p ^ 1) = 1 := by
    rw [pow_one]
    exact hc
  rw [hpow, hc] at h1
  norm_num at h1
  exact_mod_cast h1

theorem sfPrimes_subset_coprime_50 {y₀ : ℕ} {T : Finset ℕ} (hT : T ⊆ sfPrimes y₀) :
    (∏ p ∈ T, p).Coprime 50 := by
  refine Nat.Coprime.prod_left fun p hp => ?_
  obtain ⟨hpP, _, hp13, _⟩ := mem_sfPrimes_props (hT hp)
  refine hpP.coprime_iff_not_dvd.mpr fun hd => ?_
  have h50 : (50 : ℕ) = 2 * (5 * 5) := by norm_num
  rw [h50] at hd
  rcases hpP.dvd_mul.mp hd with h2 | h25
  · have := Nat.le_of_dvd (by norm_num) h2; omega
  · rcases hpP.dvd_mul.mp h25 with h5 | h5
    · have := Nat.le_of_dvd (by norm_num) h5; omega
    · have := Nat.le_of_dvd (by norm_num) h5; omega

theorem sfPrimes_subset_prod_pos {y₀ : ℕ} {T : Finset ℕ} (hT : T ⊆ sfPrimes y₀) :
    0 < ∏ p ∈ T, p :=
  Finset.prod_pos fun _ hp => (mem_sfPrimes_props (hT hp)).1.pos

theorem sfPrimes_subset_sq_dvd_iff {y₀ : ℕ} {T : Finset ℕ} (hT : T ⊆ sfPrimes y₀) (n : ℤ) :
    ((((∏ p ∈ T, p) ^ 2 : ℕ) : ℤ) ∣ n ^ 2 + 1) ↔
      ∀ p ∈ T, (((p ^ 2 : ℕ) : ℤ) ∣ n ^ 2 + 1) := by
  have hnn : 0 ≤ n ^ 2 + 1 := by positivity
  let M : ℕ := (n ^ 2 + 1).toNat
  have hM : (M : ℤ) = n ^ 2 + 1 := Int.toNat_of_nonneg hnn
  rw [← hM]
  have hcast (k : ℕ) : ((k : ℤ) ∣ (M : ℤ)) ↔ k ∣ M := by
    exact_mod_cast (Iff.rfl : k ∣ M ↔ k ∣ M)
  simp only [hcast]
  induction T using Finset.induction_on with
  | empty => simp
  | insert p T hpT ih =>
    have hp_mem : p ∈ sfPrimes y₀ := hT (Finset.mem_insert_self p T)
    have hT_sub : T ⊆ sfPrimes y₀ := (Finset.subset_insert p T).trans hT
    have hpP : p.Prime := (mem_sfPrimes_props hp_mem).1
    have hcop_pT : p.Coprime (∏ q ∈ T, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hqP := (mem_sfPrimes_props (hT_sub hq)).1
      have hne : p ≠ q := fun h => hpT (h ▸ hq)
      exact (Nat.coprime_primes hpP hqP).mpr hne
    have hcop_sq : (p ^ 2).Coprime ((∏ q ∈ T, q) ^ 2) := (hcop_pT.pow_left 2).pow_right 2
    rw [Finset.prod_insert hpT, mul_pow]
    constructor
    · intro hd q hq
      rcases Finset.mem_insert.mp hq with rfl | hqT
      · exact (dvd_mul_right _ _).trans hd
      · exact (ih hT_sub).mp ((dvd_mul_left _ _).trans hd) q hqT
    · intro hall
      have hp2 : p ^ 2 ∣ M := hall p (Finset.mem_insert_self p T)
      have hT2 : (∏ q ∈ T, q) ^ 2 ∣ M :=
        (ih hT_sub).mpr fun q hq => hall q (Finset.mem_insert_of_mem hq)
      exact hcop_sq.mul_dvd_of_dvd_of_dvd hp2 hT2

theorem sfPrimes_subset_roots_card {y₀ : ℕ} {T : Finset ℕ} (hT : T ⊆ sfPrimes y₀) :
    (quadraticRoots ((∏ p ∈ T, p) ^ 2)).card = 2 ^ T.card := by
  change rho ((∏ p ∈ T, p) ^ 2) = 2 ^ T.card
  induction T using Finset.induction_on with
  | empty => simp [rho_one]
  | insert p T hpT ih =>
    have hp_mem : p ∈ sfPrimes y₀ := hT (Finset.mem_insert_self p T)
    have hT_sub : T ⊆ sfPrimes y₀ := (Finset.subset_insert p T).trans hT
    obtain ⟨hpP, hp4, _, _⟩ := mem_sfPrimes_props hp_mem
    have hcop_pT : p.Coprime (∏ q ∈ T, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hqP := (mem_sfPrimes_props (hT_sub hq)).1
      have hne : p ≠ q := fun h => hpT (h ▸ hq)
      exact (Nat.coprime_primes hpP hqP).mpr hne
    have hcop_sq : (p ^ 2).Coprime ((∏ q ∈ T, q) ^ 2) := (hcop_pT.pow_left 2).pow_right 2
    rw [Finset.prod_insert hpT, mul_pow, Finset.card_insert_of_notMem hpT,
      rho_mul (pow_pos hpP.pos 2) (pow_pos (sfPrimes_subset_prod_pos hT_sub) 2) hcop_sq,
      rho_prime_sq_eq_two hpP hp4, ih hT_sub, pow_succ' 2 T.card]

abbrev SfIdx := Fin 4 × (T : Finset ℕ) × Fin ((∏ p ∈ T, p) ^ 2)

def sfIndexSet (y₀ : ℕ) : Finset SfIdx :=
  (Finset.univ : Finset (Fin 4)) ×ˢ
    ((sfPrimes y₀).powerset.sigma (fun T => quadraticRoots ((∏ p ∈ T, p) ^ 2)))

theorem sum_sfIndexSet {M : Type*} [AddCommMonoid M] (y₀ : ℕ) (f : SfIdx → M) :
    (∑ idx ∈ sfIndexSet y₀, f idx) =
      ∑ i : Fin 4, ∑ T ∈ (sfPrimes y₀).powerset,
        ∑ s ∈ quadraticRoots ((∏ p ∈ T, p) ^ 2), f (i, ⟨T, s⟩) := by
  unfold sfIndexSet
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_sigma]

def sfTermSign (idx : SfIdx) : ℝ :=
  (baseSign idx.1 : ℝ) * (-1 : ℝ) ^ idx.2.1.card

def sfTermMod (idx : SfIdx) : ℕ :=
  baseMod idx.1 * (∏ p ∈ idx.2.1, p) ^ 2

def sfTermRes (idx : SfIdx) : ℕ :=
  if h : (baseMod idx.1).Coprime ((∏ p ∈ idx.2.1, p) ^ 2) then
    (Nat.chineseRemainder h (baseRes idx.1) idx.2.2.val).val % sfTermMod idx
  else 0

theorem sfTerm_coprime_parts {y₀ : ℕ} {idx : SfIdx} (hidx : idx ∈ sfIndexSet y₀) :
    (baseMod idx.1).Coprime ((∏ p ∈ idx.2.1, p) ^ 2) := by
  have hT : idx.2.1 ⊆ sfPrimes y₀ :=
    Finset.mem_powerset.mp (Finset.mem_sigma.mp (Finset.mem_product.mp hidx).2).1
  have h50 : ((∏ p ∈ idx.2.1, p) ^ 2).Coprime 50 :=
    (sfPrimes_subset_coprime_50 hT).pow_left 2
  exact h50.symm.coprime_dvd_left (baseMod_dvd_50 idx.1)

theorem sfTerm_props {y₀ : ℕ} {idx : SfIdx} (hidx : idx ∈ sfIndexSet y₀) :
    2 ≤ sfTermMod idx ∧
    sfTermRes idx < sfTermMod idx ∧
    sfTermMod idx ∣ (sfTermRes idx) ^ 2 + 1 ∧
    (∀ p : ℕ, p.Prime → p ∣ sfTermMod idx → p ∣ sfMod y₀) ∧
    |sfTermSign idx| = 1 := by
  have hT : idx.2.1 ⊆ sfPrimes y₀ :=
    Finset.mem_powerset.mp (Finset.mem_sigma.mp (Finset.mem_product.mp hidx).2).1
  have hs : idx.2.2 ∈ quadraticRoots ((∏ p ∈ idx.2.1, p) ^ 2) :=
    (Finset.mem_sigma.mp (Finset.mem_product.mp hidx).2).2
  have hcop := sfTerm_coprime_parts hidx
  have hd_pos : 0 < (∏ p ∈ idx.2.1, p) ^ 2 := pow_pos (sfPrimes_subset_prod_pos hT) 2
  have hb_ge5 : 5 ≤ baseMod idx.1 := baseMod_ge_five idx.1
  have hq_ge2 : 2 ≤ sfTermMod idx := by
    unfold sfTermMod
    have : 1 ≤ (∏ p ∈ idx.2.1, p) ^ 2 := hd_pos
    nlinarith
  have hq_pos : 0 < sfTermMod idx := by omega
  have hr_eq : sfTermRes idx =
      (Nat.chineseRemainder hcop (baseRes idx.1) idx.2.2.val).val % sfTermMod idx :=
    dite_eq_left hcop
  have hr_lt : sfTermRes idx < sfTermMod idx := by
    rw [hr_eq]
    exact Nat.mod_lt _ hq_pos
  let hc := Nat.chineseRemainder hcop (baseRes idx.1) idx.2.2.val
  have hmod1 : sfTermRes idx ≡ baseRes idx.1 [MOD baseMod idx.1] := by
    rw [hr_eq]
    have h1 : hc.val % sfTermMod idx ≡ hc.val [MOD sfTermMod idx] :=
      Nat.mod_modEq _ _
    exact (h1.of_dvd (dvd_mul_right _ _)).trans hc.property.1
  have hmod2 : sfTermRes idx ≡ idx.2.2.val [MOD (∏ p ∈ idx.2.1, p) ^ 2] := by
    rw [hr_eq]
    have h1 : hc.val % sfTermMod idx ≡ hc.val [MOD sfTermMod idx] :=
      Nat.mod_modEq _ _
    exact (h1.of_dvd (dvd_mul_left _ _)).trans hc.property.2
  have hdvd1 : baseMod idx.1 ∣ (sfTermRes idx) ^ 2 + 1 :=
    (Nat.ModEq.dvd_iff ((hmod1.pow 2).add_right 1) dvd_rfl).mpr (baseMod_dvd_sq_add_one idx.1)
  have hs_dvd : (∏ p ∈ idx.2.1, p) ^ 2 ∣ idx.2.2.val ^ 2 + 1 := by
    have h := (Finset.mem_filter.mp hs).2
    exact_mod_cast h
  have hdvd2 : (∏ p ∈ idx.2.1, p) ^ 2 ∣ (sfTermRes idx) ^ 2 + 1 :=
    (Nat.ModEq.dvd_iff ((hmod2.pow 2).add_right 1) dvd_rfl).mpr hs_dvd
  have hroot : sfTermMod idx ∣ (sfTermRes idx) ^ 2 + 1 :=
    hcop.mul_dvd_of_dvd_of_dvd hdvd1 hdvd2
  have hp_dvd : ∀ p : ℕ, p.Prime → p ∣ sfTermMod idx → p ∣ sfMod y₀ := by
    intro p hp hd
    unfold sfTermMod at hd
    rcases hp.dvd_mul.mp hd with h1 | h2
    · have h50 : p ∣ 50 := h1.trans (baseMod_dvd_50 idx.1)
      have h50' : p ∣ 2 * (5 * 5) := by
        rwa [show (50 : ℕ) = 2 * (5 * 5) by norm_num] at h50
      rcases hp.dvd_mul.mp h50' with hp2 | hp25
      · exact (hp2.trans (by norm_num : 2 ∣ 10)).trans (dvd_mul_right 10 _)
      · rcases hp.dvd_mul.mp hp25 with hp5 | hp5
        · exact (hp5.trans (by norm_num : 5 ∣ 10)).trans (dvd_mul_right 10 _)
        · exact (hp5.trans (by norm_num : 5 ∣ 10)).trans (dvd_mul_right 10 _)
    · have hp_prod : p ∣ ∏ q ∈ idx.2.1, q := hp.dvd_of_dvd_pow h2
      obtain ⟨q, hqT, hpq⟩ := (prime_dvd_finset_prod_iff hp idx.2.1).mp hp_prod
      have hqP := (mem_sfPrimes_props (hT hqT)).1
      have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqP).mp hpq
      subst hpeq
      exact (Finset.dvd_prod_of_mem (fun x => x) (hT hqT)).trans (dvd_mul_left _ 10)
  have habs : |sfTermSign idx| = 1 := by
    unfold sfTermSign
    rw [abs_mul, abs_baseSign, abs_pow, abs_neg, abs_one, one_pow, mul_one]
  exact ⟨hq_ge2, hr_lt, hroot, hp_dvd, habs⟩

theorem sfTerm_coprime_of_coprime_sfMod {y₀ k : ℕ} {idx : SfIdx}
    (hidx : idx ∈ sfIndexSet y₀) (hk : k.Coprime (sfMod y₀)) :
    k.Coprime (sfTermMod idx) := by
  by_contra hnot
  have hgcd_ne : Nat.gcd k (sfTermMod idx) ≠ 1 := hnot
  have hgcd_pos : 0 < Nat.gcd k (sfTermMod idx) :=
    Nat.gcd_pos_of_pos_right k (by have := (sfTerm_props hidx).1; omega)
  let p := (Nat.gcd k (sfTermMod idx)).minFac
  have hp : p.Prime := Nat.minFac_prime hgcd_ne
  have hpd : p ∣ Nat.gcd k (sfTermMod idx) := Nat.minFac_dvd _
  have hpk : p ∣ k := hpd.trans (Nat.gcd_dvd_left _ _)
  have hpq : p ∣ sfTermMod idx := hpd.trans (Nat.gcd_dvd_right _ _)
  have hpR : p ∣ sfMod y₀ := (sfTerm_props hidx).2.2.2.1 p hp hpq
  have hp1 : p ∣ 1 := by
    have := Nat.dvd_gcd hpk hpR
    rwa [hk.gcd_eq_one] at this
  exact hp.not_dvd_one hp1

theorem sfTerm_dvd_iff {y₀ : ℕ} {idx : SfIdx} (hidx : idx ∈ sfIndexSet y₀) (n : ℤ) :
    ((sfTermMod idx : ℤ) ∣ n - (sfTermRes idx : ℤ)) ↔
      ((baseMod idx.1 : ℤ) ∣ n - (baseRes idx.1 : ℤ) ∧
       (((∏ p ∈ idx.2.1, p) ^ 2 : ℕ) : ℤ) ∣ n - (idx.2.2.val : ℤ)) := by
  have hcop := sfTerm_coprime_parts hidx
  have hr_eq : sfTermRes idx =
      (Nat.chineseRemainder hcop (baseRes idx.1) idx.2.2.val).val % sfTermMod idx :=
    dite_eq_left hcop
  let hc := Nat.chineseRemainder hcop (baseRes idx.1) idx.2.2.val
  have hmod1 : sfTermRes idx ≡ baseRes idx.1 [MOD baseMod idx.1] := by
    rw [hr_eq]
    have h1 : hc.val % sfTermMod idx ≡ hc.val [MOD sfTermMod idx] :=
      Nat.mod_modEq _ _
    exact (h1.of_dvd (dvd_mul_right _ _)).trans hc.property.1
  have hmod2 : sfTermRes idx ≡ idx.2.2.val [MOD (∏ p ∈ idx.2.1, p) ^ 2] := by
    rw [hr_eq]
    have h1 : hc.val % sfTermMod idx ≡ hc.val [MOD sfTermMod idx] :=
      Nat.mod_modEq _ _
    exact (h1.of_dvd (dvd_mul_left _ _)).trans hc.property.2
  have hd1 : (baseMod idx.1 : ℤ) ∣ (sfTermRes idx : ℤ) - (baseRes idx.1 : ℤ) :=
    int_dvd_sub_of_nat_modEq hmod1
  have hd2 : (((∏ p ∈ idx.2.1, p) ^ 2 : ℕ) : ℤ) ∣ (sfTermRes idx : ℤ) - (idx.2.2.val : ℤ) :=
    int_dvd_sub_of_nat_modEq hmod2
  have hshift1 : ((baseMod idx.1 : ℤ) ∣ n - (sfTermRes idx : ℤ)) ↔
      ((baseMod idx.1 : ℤ) ∣ n - (baseRes idx.1 : ℤ)) := by
    have heq : n - (baseRes idx.1 : ℤ) =
        (n - (sfTermRes idx : ℤ)) + ((sfTermRes idx : ℤ) - (baseRes idx.1 : ℤ)) := by ring
    rw [heq, dvd_add_left hd1]
  have hshift2 : ((((∏ p ∈ idx.2.1, p) ^ 2 : ℕ) : ℤ) ∣ n - (sfTermRes idx : ℤ)) ↔
      ((((∏ p ∈ idx.2.1, p) ^ 2 : ℕ) : ℤ) ∣ n - (idx.2.2.val : ℤ)) := by
    have heq : n - (idx.2.2.val : ℤ) =
        (n - (sfTermRes idx : ℤ)) + ((sfTermRes idx : ℤ) - (idx.2.2.val : ℤ)) := by ring
    rw [heq, dvd_add_left hd2]
  rw [← hshift1, ← hshift2]
  unfold sfTermMod
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · exact (by exact_mod_cast dvd_mul_right (baseMod idx.1) ((∏ p ∈ idx.2.1, p) ^ 2) :
        (baseMod idx.1 : ℤ) ∣ ((baseMod idx.1 * (∏ p ∈ idx.2.1, p) ^ 2 : ℕ) : ℤ)).trans h
    · exact (by exact_mod_cast dvd_mul_left ((∏ p ∈ idx.2.1, p) ^ 2) (baseMod idx.1) :
        (((∏ p ∈ idx.2.1, p) ^ 2 : ℕ) : ℤ) ∣
          ((baseMod idx.1 * (∏ p ∈ idx.2.1, p) ^ 2 : ℕ) : ℤ)).trans h
  · rintro ⟨h1, h2⟩
    exact int_coprime_mul_dvd hcop h1 h2

theorem goodInt_indicator_eq (y₀ : ℕ) (n : ℤ) :
    (if goodInt y₀ n then (1 : ℝ) else 0) =
      ∑ idx ∈ sfIndexSet y₀, sfTermSign idx *
        (if (sfTermMod idx : ℤ) ∣ n - (sfTermRes idx : ℤ) then (1 : ℝ) else 0) := by
  have hsplit : (if goodInt y₀ n then (1 : ℝ) else 0) =
      (if n % 10 = 2 ∧ ¬ ((25 : ℤ) ∣ n ^ 2 + 1) then (1 : ℝ) else 0) *
      (if ∀ p ∈ sfPrimes y₀, ¬ (((p ^ 2 : ℕ) : ℤ) ∣ n ^ 2 + 1) then (1 : ℝ) else 0) := by
    unfold goodInt
    by_cases h1 : n % 10 = 2 ∧ ¬ ((25 : ℤ) ∣ n ^ 2 + 1)
    · simp [h1]
    · have hnot : ¬ (n % 10 = 2 ∧ ¬ ((25 : ℤ) ∣ n ^ 2 + 1) ∧
          ∀ p ∈ sfPrimes y₀, ¬ (((p ^ 2 : ℕ) : ℤ) ∣ n ^ 2 + 1)) := fun h => h1 ⟨h.1, h.2.1⟩
      rw [ite_eq_right hnot, ite_eq_right h1, zero_mul]
  have hincl : (if ∀ p ∈ sfPrimes y₀, ¬ (((p ^ 2 : ℕ) : ℤ) ∣ n ^ 2 + 1) then (1 : ℝ) else 0) =
      ∑ T ∈ (sfPrimes y₀).powerset, (-1 : ℝ) ^ T.card *
        (if ∀ p ∈ T, (((p ^ 2 : ℕ) : ℤ) ∣ n ^ 2 + 1) then (1 : ℝ) else 0) := by
    have h := powerset_inclusion_exclusion (sfPrimes y₀) (fun p => ((p ^ 2 : ℕ) : ℤ) ∣ n ^ 2 + 1)
    have hite_eq {P : Prop} {d1 d2 : Decidable P} :
        (@ite ℝ P d1 1 0) = (@ite ℝ P d2 1 0) := by
      cases d1 with
      | isTrue h1 =>
        cases d2 with
        | isTrue _ => rfl
        | isFalse h2 => exact absurd h1 h2
      | isFalse h1 =>
        cases d2 with
        | isTrue h2 => exact absurd h2 h1
        | isFalse _ => rfl
    exact (hite_eq.trans h).trans
      (Finset.sum_congr rfl fun T _ => congrArg ((-1 : ℝ) ^ T.card * ·) hite_eq)
  rw [hsplit, base_indicator_eq n, hincl, sum_sfIndexSet]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T hT
  have hT_sub : T ⊆ sfPrimes y₀ := Finset.mem_powerset.mp hT
  have hd_pos : 0 < (∏ p ∈ T, p) ^ 2 := pow_pos (sfPrimes_subset_prod_pos hT_sub) 2
  simp only [← sfPrimes_subset_sq_dvd_iff hT_sub n]
  rw [quadratic_dvd_eq_sum_roots hd_pos n, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hidx : (i, (⟨T, s⟩ : (T : Finset ℕ) × Fin ((∏ p ∈ T, p) ^ 2))) ∈ sfIndexSet y₀ :=
    Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_sigma.mpr ⟨hT, hs⟩⟩
  simp only [sfTerm_dvd_iff hidx n]
  unfold sfTermSign
  dsimp only
  by_cases h1 : (baseMod i : ℤ) ∣ n - (baseRes i : ℤ)
  · simp [h1]
  · simp [h1]

noncomputable def sfAlpha (y₀ : ℕ) : ℝ :=
  ∑ idx ∈ sfIndexSet y₀, sfTermSign idx / (sfTermMod idx : ℝ)

private theorem prod_neg_two_div_sq {y₀ : ℕ} {T : Finset ℕ} (hT : T ⊆ sfPrimes y₀) :
    (∏ p ∈ T, (-(2 : ℝ) / (p : ℝ) ^ 2)) =
      (-1 : ℝ) ^ T.card * ((2 ^ T.card : ℕ) : ℝ) / (((∏ p ∈ T, p) ^ 2 : ℕ) : ℝ) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert p T hpT ih =>
    have hT_sub : T ⊆ sfPrimes y₀ := (Finset.subset_insert p T).trans hT
    have hp_pos : (0 : ℝ) < (p : ℝ) := by
      exact_mod_cast (mem_sfPrimes_props (hT (Finset.mem_insert_self p T))).1.pos
    have hP_ne : (∏ q ∈ T, (q : ℝ)) ≠ 0 := by
      rw [← Nat.cast_prod]
      exact_mod_cast (sfPrimes_subset_prod_pos hT_sub).ne'
    rw [Finset.prod_insert hpT, Finset.prod_insert hpT, Finset.card_insert_of_notMem hpT,
      ih hT_sub, pow_succ, pow_succ, mul_pow]
    push_cast
    field_simp [hp_pos.ne', hP_ne]
    ring

theorem sfAlpha_eq_prod (y₀ : ℕ) :
    sfAlpha y₀ = (2 / 25 : ℝ) * ∏ p ∈ sfPrimes y₀, (1 - 2 / (p : ℝ) ^ 2) := by
  unfold sfAlpha
  rw [sum_sfIndexSet]
  have hinner (i : Fin 4) :
      (∑ T ∈ (sfPrimes y₀).powerset, ∑ s ∈ quadraticRoots ((∏ p ∈ T, p) ^ 2),
        sfTermSign (i, ⟨T, s⟩) / (sfTermMod (i, ⟨T, s⟩) : ℝ)) =
      ((baseSign i : ℝ) / (baseMod i : ℝ)) *
        ∑ T ∈ (sfPrimes y₀).powerset, ∏ p ∈ T, (-(2 : ℝ) / (p : ℝ) ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro T hT
    have hT_sub : T ⊆ sfPrimes y₀ := Finset.mem_powerset.mp hT
    have hb_ne : (baseMod i : ℝ) ≠ 0 := by
      exact_mod_cast (show 0 < baseMod i by have := baseMod_ge_five i; omega).ne'
    have hP_ne : (((∏ p ∈ T, p) ^ 2 : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (pow_pos (sfPrimes_subset_prod_pos hT_sub) 2).ne'
    unfold sfTermSign sfTermMod
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul, sfPrimes_subset_roots_card hT_sub,
      prod_neg_two_div_sq hT_sub, Nat.cast_mul]
    field_simp [hb_ne, hP_ne]
  simp_rw [hinner]
  rw [← Finset.sum_mul, sum_baseSign_div_baseMod]
  congr 1
  rw [← Finset.prod_one_add]
  apply Finset.prod_congr rfl
  intro p _
  ring

private theorem prod_one_sub_ge_one_sub_sum (S : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ p ∈ S, 0 ≤ f p ∧ f p ≤ 1) :
    1 - ∑ p ∈ S, f p ≤ ∏ p ∈ S, (1 - f p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_mem := hf a (Finset.mem_insert_self a s)
    have hs_mem : ∀ p ∈ s, 0 ≤ f p ∧ f p ≤ 1 := fun p hp => hf p (Finset.mem_insert_of_mem hp)
    have hih := ih hs_mem
    have hsum_nn : 0 ≤ ∑ p ∈ s, f p := Finset.sum_nonneg fun p hp => (hs_mem p hp).1
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hstep : (1 - f a) * (1 - ∑ p ∈ s, f p) ≤ (1 - f a) * ∏ p ∈ s, (1 - f p) :=
      mul_le_mul_of_nonneg_left hih (by linarith [ha_mem.2])
    nlinarith [ha_mem.1, hsum_nn]

private theorem sum_inv_sq_Ioc_le (a M : ℕ) (ha : 1 ≤ a) :
    (∑ n ∈ Finset.Ioc a M, (1 : ℝ) / (n : ℝ) ^ 2) ≤ 1 / (a : ℝ) := by
  have hkey : ∀ m : ℕ, a ≤ m →
      (∑ n ∈ Finset.Ioc a m, (1 : ℝ) / (n : ℝ) ^ 2) ≤ 1 / (a : ℝ) - 1 / (m : ℝ) := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro h
      by_cases ham : a ≤ m
      · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
        have hmp_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m + 1 by omega)
        have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
          have h1 : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
            apply one_div_le_one_div_of_le (mul_pos hm_pos hmp_pos)
            have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
            nlinarith
          have h2 : (1 : ℝ) / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) =
              1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
            field_simp [hm_pos.ne', hmp_pos.ne']
            push_cast
            ring
          linarith
        rw [Finset.sum_Ioc_succ_top ham (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2)]
        linarith [ih ham]
      · have heq : a = m + 1 := by omega
        subst heq
        simp
  by_cases h : a ≤ M
  · have hM_nn : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
    linarith [hkey M h]
  · have hempty : Finset.Ioc a M = ∅ := Finset.Ioc_eq_empty_iff.mpr (by omega)
    rw [hempty, Finset.sum_empty]
    positivity

theorem sfAlpha_bounds (y₀ : ℕ) : 1 / 15 ≤ sfAlpha y₀ ∧ sfAlpha y₀ ≤ 2 / 25 := by
  rw [sfAlpha_eq_prod]
  have hf : ∀ p ∈ sfPrimes y₀, 0 ≤ 2 / (p : ℝ) ^ 2 ∧ 2 / (p : ℝ) ^ 2 ≤ 1 := by
    intro p hp
    have hp13 : (13 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_sfPrimes_props hp).2.2.1
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    nlinarith
  have hsub : sfPrimes y₀ ⊆ Finset.Ioc 12 y₀ := by
    intro p hp
    obtain ⟨_, _, hp13, hpy⟩ := mem_sfPrimes_props hp
    exact Finset.mem_Ioc.mpr ⟨by omega, hpy⟩
  have hsum_le : (∑ p ∈ sfPrimes y₀, 2 / (p : ℝ) ^ 2) ≤ 1 / 6 := by
    calc (∑ p ∈ sfPrimes y₀, 2 / (p : ℝ) ^ 2)
        ≤ ∑ n ∈ Finset.Ioc 12 y₀, 2 / (n : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = 2 * ∑ n ∈ Finset.Ioc 12 y₀, (1 : ℝ) / (n : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro n _; ring
      _ ≤ 2 * (1 / (12 : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_Ioc_le 12 y₀ (by norm_num)) (by norm_num)
      _ = 1 / 6 := by norm_num
  have hprod_lo : 5 / 6 ≤ ∏ p ∈ sfPrimes y₀, (1 - 2 / (p : ℝ) ^ 2) := by
    have := prod_one_sub_ge_one_sub_sum (sfPrimes y₀) (fun p => 2 / (p : ℝ) ^ 2) hf
    linarith
  have hprod_hi : (∏ p ∈ sfPrimes y₀, (1 - 2 / (p : ℝ) ^ 2)) ≤ 1 :=
    Finset.prod_le_one₀ (fun p hp => by linarith [(hf p hp).2]) (fun p hp => by linarith [(hf p hp).1])
  exact ⟨by linarith, by linarith⟩

theorem sfAlpha_pos (y₀ : ℕ) : 0 < sfAlpha y₀ := by
  linarith [(sfAlpha_bounds y₀).1]

end Conjectures.QuadraticPrimes.RedASquarefreeMod
end

section

open scoped BigOperators Classical SchwartzMap FourierTransform ContDiff MatrixGroups Topology ComplexConjugate
open Finset MeasureTheory MeasureTheory.Measure Set Filter Matrix
open Conjectures.QuadraticPrimes.LpfBaselineAux
open Conjectures.QuadraticPrimes.LpfBaselineRootPhases
open Conjectures.QuadraticPrimes.LpfBaselineDensity
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open Conjectures.QuadraticPrimes.RedAForcedClass

namespace Conjectures.QuadraticPrimes.RedASquarefreeTypeI

set_option maxHeartbeats 4000000 in
theorem fixed_class_typeI_for_divisor {q₀ r₀ g : ℕ} (hq₀ : 2 ≤ q₀) (hr₀ : r₀ < q₀) (hg : 0 < g)
    {r ν : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2) (hν : 0 < ν) (hν' : ν ≤ 1 / 100)
    (w : 𝓢(ℝ, ℂ)) (hws : Function.support (w : ℝ → ℂ) ⊆ Icc 1 2) :
    ∀ᶠ x : ℝ in atTop, ∀ P : ℝ, x / (Real.log x) ^ 5 ≤ P → P ≤ x ^ (13231 / 10000 : ℝ) →
      let D := ⌊x ^ (1 / 2 - ν)⌋₊
      ∑ d ∈ Finset.Ioc 0 D,
        |∑ k ∈ (Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊).filter (fun k => g * d ∣ k),
          fsixWindowWeight r P k * (classSmoothedDiscrepancy q₀ r₀ w x k).re| ≤
        x ^ (1 - ν / 8) := by
  have hq0_pos : 0 < q₀ := by omega
  have hq0_Rpos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq0_pos
  have hq0_ge2R : (2 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
  let ε := ν / 64
  have hε : 0 < ε := by dsimp only [ε]; positivity
  let τ := ν / 16
  have hτ : 0 < τ := div_pos hν (by norm_num)
  obtain ⟨A_pois, hA_pois⟩ := exists_nat_ge (12 / τ : ℝ)
  have hA_pois' : 12 ≤ τ * ((A_pois + 1 : ℕ) : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hτ).mp (hA_pois.trans (by push_cast; linarith only []))
  let B_pois := shortPoissonConstant w A_pois
  have hB_pois : 0 ≤ B_pois := shortPoissonConstant_nonneg w A_pois
  obtain ⟨AK, hAK, hKernel⟩ := class_typeI_finite_centered_kernel_from_reference hr hr₂ hε w hws
  obtain ⟨BId, hBId, hIdentity⟩ := typei_reference_identity_uniform_bound hε
  obtain ⟨CRoot, hCRoot, hRoots⟩ := typei_reference_roots_uniform_bound hε
  let L_log : ℝ := (1 + 3 / ε) ^ 2
  let K_main : ℝ := AK * L_log * Real.sqrt BId * Real.sqrt CRoot
  have hK_main : 0 ≤ K_main := by dsimp only [K_main, L_log]; positivity
  have hsmall : ∀ᶠ x : ℝ in atTop,
      ((q₀ * g : ℕ) : ℝ) ≤ x ^ (ν / 32) ∧
      (Real.log x) ^ 5 ≤ x ^ (ν / 32) ∧
      (40 : ℝ) * ((q₀ * g : ℕ) : ℝ) * x ^ (1 / 2 - ν) ≤ x ∧
      (((q₀ * g : ℕ) : ℝ) * x ^ (1 / 2 - ν)) ^ 2 ≤ x ∧
      (1 : ℝ) ≤ x / (Real.log x) ^ 5 ∧
      (2 : ℝ) ≤ x ^ (1 / 8 : ℝ) ∧
      (q₀ : ℝ) * x ^ (13231 / 10000 : ℝ) ≤ x ^ (2 : ℕ) ∧
      2 * (q₀ : ℝ) * x ^ (13231 / 10000 : ℝ) * x ^ (ν / 16) ≤ x ^ (3 : ℕ) ∧
      (16 * K_main * (1 + 2 * (2 : ℝ) ^ (1 / 4 : ℝ)) + 32 * B_pois) * x ^ (-(ν / 8)) ≤ 1 := by
    have hlogt_pow : Tendsto (fun x : ℝ => (Real.log x) ^ 5 / x ^ (ν / 32)) atTop (nhds 0) := by
      simpa [Real.rpow_natCast] using
        (isLittleO_log_rpow_rpow_atTop (5 : ℝ) (show 0 < ν / 32 by positivity)).tendsto_div_nhds_zero
    filter_upwards [eventually_ge_atTop (10 : ℝ),
      (tendsto_rpow_atTop (show 0 < ν / 32 by positivity)).eventually_ge_atTop ((q₀ * g : ℕ) : ℝ),
      hlogt_pow.eventually_lt_const zero_lt_one,
      (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 8 by norm_num)).eventually_ge_atTop (80 : ℝ),
      (tendsto_rpow_atTop (show 0 < ν / 8 by positivity)).eventually_ge_atTop
        (16 * K_main * (1 + 2 * (2 : ℝ) ^ (1 / 4 : ℝ)) + 32 * B_pois)]
      with x hx10 hqg hlog5 h80 hKbig
    have hx1 : (1 : ℝ) ≤ x := by linarith
    have hx0 : (0 : ℝ) < x := by linarith
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hq_le_qg : (q₀ : ℝ) ≤ ((q₀ * g : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_right q₀ hg
    have hq_pow : (q₀ : ℝ) ≤ x ^ (ν / 32) := hq_le_qg.trans hqg
    have hlogx5_le : (Real.log x) ^ 5 ≤ x ^ (ν / 32) :=
      ((div_lt_iff₀ (Real.rpow_pos_of_pos hx0 _)).mp hlog5).le.trans (by ring_nf; exact le_rfl)
    have h2ge : (2 : ℝ) ≤ x ^ (1 / 8 : ℝ) := by linarith
    have h40_le : (40 : ℝ) * ((q₀ * g : ℕ) : ℝ) * x ^ (1 / 2 - ν) ≤ x := by
      calc _ ≤ x ^ (1 / 8 : ℝ) * x ^ (ν / 32) * x ^ (1 / 2 - ν) := by
            have h40 : (40 : ℝ) ≤ x ^ (1 / 8 : ℝ) := by linarith
            gcongr
        _ = x ^ (1 / 8 + ν / 32 + (1 / 2 - ν)) := by
            rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
        _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hν, hν'])
        _ = x := Real.rpow_one x
    have hsq_le : (((q₀ * g : ℕ) : ℝ) * x ^ (1 / 2 - ν)) ^ 2 ≤ x := by
      have h1' : ((q₀ * g : ℕ) : ℝ) * x ^ (1 / 2 - ν) ≤ x ^ (1 / 2 - ν / 2) := by
        calc _ ≤ x ^ (ν / 32) * x ^ (1 / 2 - ν) := by gcongr
          _ = x ^ (ν / 32 + (1 / 2 - ν)) := (Real.rpow_add hx0 _ _).symm
          _ ≤ x ^ (1 / 2 - ν / 2) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hν])
      have h2' := pow_le_pow_left₀ (by positivity) h1' 2
      calc _ ≤ (x ^ (1 / 2 - ν / 2)) ^ 2 := h2'
        _ = x ^ ((1 / 2 - ν / 2) * 2) := by rw [← Real.rpow_mul_natCast hx0.le]; push_cast; rfl
        _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hν])
        _ = x := Real.rpow_one x
    have hdiv1 : (1 : ℝ) ≤ x / (Real.log x) ^ 5 := by
      rw [one_le_div (pow_pos hlog_pos 5)]
      exact hlogx5_le.trans (by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hx1 (show ν / 32 ≤ 1 by linarith only [hν']))
    have hP2_le : (q₀ : ℝ) * x ^ (13231 / 10000 : ℝ) ≤ x ^ (2 : ℕ) := by
      calc _ ≤ x ^ (ν / 32) * x ^ (13231 / 10000 : ℝ) := by gcongr
        _ = x ^ (ν / 32 + 13231 / 10000) := (Real.rpow_add hx0 _ _).symm
        _ ≤ x ^ ((2 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num; linarith only [hν'])
        _ = x ^ (2 : ℕ) := Real.rpow_natCast x 2
    have hY3_le : 2 * (q₀ : ℝ) * x ^ (13231 / 10000 : ℝ) * x ^ (ν / 16) ≤ x ^ (3 : ℕ) := by
      calc _ ≤ x ^ (1 / 8 : ℝ) * x ^ (ν / 32) * x ^ (13231 / 10000 : ℝ) * x ^ (ν / 16) := by gcongr
        _ = x ^ (1 / 8 + ν / 32 + 13231 / 10000 + ν / 16) := by
            rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
        _ ≤ x ^ ((3 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num; linarith only [hν'])
        _ = x ^ (3 : ℕ) := Real.rpow_natCast x 3
    have hK_step : (16 * K_main * (1 + 2 * (2 : ℝ) ^ (1 / 4 : ℝ)) + 32 * B_pois) * x ^ (-(ν / 8)) ≤ 1 := by
      have h1' := mul_le_mul_of_nonneg_right hKbig (Real.rpow_nonneg hx0.le (-(ν / 8)))
      rw [← Real.rpow_add hx0, add_neg_cancel, Real.rpow_zero] at h1'
      exact h1'
    exact ⟨hqg, hlogx5_le, h40_le, hsq_le, hdiv1, h2ge, hP2_le, hY3_le, hK_step⟩
  filter_upwards [eventually_ge_atTop (10 : ℝ), hIdentity, hsmall] with x hx10 hId hLog
  intro P hP_lo hP_hi D
  obtain ⟨hqg_pow, hlogx5_le, h40_le, hsq_le, hdiv1, h2ge, hP2_le, hY3_le, hK_step⟩ := hLog
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hP1 : (1 : ℝ) ≤ P := hdiv1.trans hP_lo
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  have hD1 : 1 ≤ D := Nat.le_floor (by
    simpa only [Nat.cast_one] using Real.one_le_rpow hx1 (show 0 ≤ 1 / 2 - ν by linarith only [hν']))
  have hD_le : (D : ℝ) ≤ x ^ (1 / 2 - ν) := Nat.floor_le (Real.rpow_nonneg hx0.le _)
  have hD_lo : x ^ (1 / 2 - ν) / 2 ≤ (D : ℝ) := by
    have hTwo := h2ge.trans (Real.rpow_le_rpow_of_exponent_le hx1 (show 1 / 8 ≤ 1 / 2 - ν by linarith only [hν']))
    have hFl := Nat.lt_floor_add_one (x ^ (1 / 2 - ν))
    change x ^ (1 / 2 - ν) < (D : ℝ) + 1 at hFl
    linarith only [hTwo, hFl]
  let Q := Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊
  let P' := (q₀ : ℝ) * P
  let Yref := classTypeIRefScale x P q₀ ν
  have hP'1 : (1 : ℝ) ≤ P' := by nlinarith [hq0_ge2R, hP1]
  have hP'0 : 0 < P' := zero_lt_one.trans_le hP'1
  have hP'2 : P' ≤ x ^ (2 : ℕ) := by
    calc P' = (q₀ : ℝ) * P := rfl
      _ ≤ (q₀ : ℝ) * x ^ (13231 / 10000 : ℝ) := by gcongr
      _ ≤ x ^ (2 : ℕ) := hP2_le
  have hYref_ge_x : x ≤ Yref := by
    have h1 : x = (x / (Real.log x) ^ 5) * (Real.log x) ^ 5 := by
      field_simp [(pow_pos hlogx_pos 5).ne']
    have h2 : (Real.log x) ^ 5 ≤ 2 * (q₀ : ℝ) * x ^ (ν / 16) := by
      have hpow : x ^ (ν / 32) ≤ x ^ (ν / 16) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hν])
      nlinarith [hlogx5_le, hq0_ge2R, Real.rpow_pos_of_pos hx0 (ν / 16)]
    calc x = (x / (Real.log x) ^ 5) * (Real.log x) ^ 5 := h1
      _ ≤ P * (2 * (q₀ : ℝ) * x ^ (ν / 16)) := mul_le_mul hP_lo h2 (by positivity) hP0.le
      _ = Yref := by unfold Yref classTypeIRefScale; ring
  have hYref_le_x3 : Yref ≤ x ^ (3 : ℕ) := by
    calc Yref = 2 * ((q₀ : ℝ) * P) * x ^ (ν / 16) := rfl
      _ ≤ 2 * ((q₀ : ℝ) * x ^ (13231 / 10000 : ℝ)) * x ^ (ν / 16) := by gcongr
      _ = 2 * (q₀ : ℝ) * x ^ (13231 / 10000 : ℝ) * x ^ (ν / 16) := by ring
      _ ≤ x ^ (3 : ℕ) := hY3_le
  let D' := q₀ * g * D
  have hD'1 : 1 ≤ D' := by dsimp [D']; exact Nat.mul_pos (Nat.mul_pos hq0_pos hg) hD1
  have hD'R1 : (1 : ℝ) ≤ (D' : ℝ) := by exact_mod_cast hD'1
  have hD'0 : (0 : ℝ) < (D' : ℝ) := zero_lt_one.trans_le hD'R1
  have hD'_le : (D' : ℝ) ≤ ((q₀ * g : ℕ) : ℝ) * x ^ (1 / 2 - ν) := by
    have hcast : (D' : ℝ) = ((q₀ * g : ℕ) : ℝ) * (D : ℝ) := by dsimp [D']; push_cast; ring
    rw [hcast]
    exact mul_le_mul_of_nonneg_left hD_le (Nat.cast_nonneg _)
  have hD'_le_pow : (D' : ℝ) ≤ x ^ (1 / 2 - 31 * ν / 32) := by
    calc (D' : ℝ) ≤ ((q₀ * g : ℕ) : ℝ) * x ^ (1 / 2 - ν) := hD'_le
      _ ≤ x ^ (ν / 32) * x ^ (1 / 2 - ν) := by gcongr
      _ = x ^ (1 / 2 - 31 * ν / 32) := by rw [← Real.rpow_add hx0]; congr 1; ring
  have hD'_lo : x ^ (1 / 2 - ν) / 2 ≤ (D' : ℝ) := by
    have h1 : (D : ℝ) ≤ (D' : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_left D (Nat.mul_pos hq0_pos hg)
    linarith
  have hD'wide : (40 : ℝ) * (D' : ℝ) ≤ x := by
    have := mul_le_mul_of_nonneg_left hD'_le (by norm_num : (0 : ℝ) ≤ 40)
    linarith [h40_le]
  have hD'sq : (D' : ℝ) * (D' : ℝ) ≤ x := by
    rw [← pow_two]
    exact (pow_le_pow_left₀ hD'0.le hD'_le 2).trans hsq_le
  have hD'x : (D' : ℝ) ≤ x := by linarith
  let m := classTypeIHaarMass q₀ r₀ r P w
  let F_ker (Y : ℝ) (d : ℕ) :=
    classTypeIBaseKernel q₀ r₀ Q (typeISieveModulusWeight r P) m w Y (g * d)
  have hCentered (Y : ℝ) (hY : Y = x ∨ Y = Yref) :
      (∑ d ∈ Finset.Ioc 0 D, ‖F_ker Y d‖) ≤
        (K_main * x ^ (ν / 8)) * (typeIEnergyLoss D' P' Y * typeISpectralScale D' Y (1 / 4)) := by
    have hXY : x ≤ Y := by rcases hY with hYx_eq | hYr_eq; exacts [hYx_eq ▸ le_rfl, hYr_eq ▸ hYref_ge_x]
    have hYx : Y ≤ x ^ (3 : ℕ) := by
      rcases hY with hYx_eq | hYr_eq
      · rw [hYx_eq, ← Real.rpow_natCast]
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 : ℝ) ≤ (3 : ℕ))
      · rw [hYr_eq]; exact hYref_le_x3
    have hY1 : 1 ≤ Y := hx1.trans hXY
    have hY0 : 0 < Y := zero_lt_one.trans_le hY1
    let R := Y / P'
    have hR : 0 < R := div_pos hY0 hP'0
    have hR_lo : (x ^ (2 : ℕ))⁻¹ ≤ R :=
      (inv_le_inv₀ (pow_pos hx0 2) hP'0).mpr hP'2 |>.trans
        (by simpa only [one_div] using div_le_div_of_nonneg_right hY1 hP'0.le)
    have hR_hi : R ≤ x ^ (2 : ℕ) := by
      rcases hY with hYx_eq | hYr_eq
      · have h1 : R ≤ (Real.log x) ^ 5 := by
          have hP'ge : x / (Real.log x) ^ 5 ≤ P' :=
            hP_lo.trans (le_mul_of_one_le_left hP0.le (by exact_mod_cast (show 1 ≤ q₀ by omega)))
          calc R = x / P' := by dsimp only [R]; rw [hYx_eq]
            _ ≤ x / (x / (Real.log x) ^ 5) :=
                div_le_div_of_nonneg_left hx0.le (by positivity) hP'ge
            _ = (Real.log x) ^ 5 := by field_simp [hx0.ne']
        exact h1.trans (hlogx5_le.trans
          ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num; linarith only [hν'])).trans_eq (Real.rpow_natCast x 2)))
      · have hEq : R = 2 * x ^ (ν / 16) := by
          dsimp only [R]; rw [hYr_eq]; dsimp only [Yref, classTypeIRefScale, P']; field_simp [hP'0.ne']
        rw [hEq]
        calc 2 * x ^ (ν / 16) ≤ x ^ (1 : ℕ) * x ^ (ν / 16) := by
              rw [pow_one]; gcongr; linarith
          _ = x ^ (1 + ν / 16) := by rw [pow_one, Real.rpow_add hx0, Real.rpow_one]
          _ ≤ x ^ (2 : ℕ) := by
              rw [← Real.rpow_natCast]
              exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num; linarith only [hν'])
    let Z₀ := 1 + Y / (D' : ℝ) ^ 2
    have hZ₀ : 1 ≤ Z₀ := le_add_of_nonneg_right (div_nonneg hY0.le (sq_nonneg _))
    have hZ : Y ≤ Z₀ * (D' : ℝ) * (D' : ℝ) := by
      dsimp only [Z₀]
      rw [show (1 + Y / (D' : ℝ) ^ 2) * (D' : ℝ) * (D' : ℝ) = Y + (D' : ℝ) ^ 2 by
        field_simp [hD'0.ne']; ring]
      exact le_add_of_nonneg_right (sq_nonneg _)
    let S_lvl : Finset ℕ := (Finset.Ioc 0 D).image (fun d => q₀ * (g * d))
    have hS_inj : Set.InjOn (fun d => q₀ * (g * d)) (Finset.Ioc 0 D : Set ℕ) :=
      fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hg (Nat.eq_of_mul_eq_mul_left hq0_pos h)
    have hS_card : S_lvl.card ≤ D' := by
      have h1 : S_lvl.card ≤ (Finset.Ioc 0 D).card := Finset.card_image_le
      rw [Nat.card_Ioc, Nat.sub_zero] at h1
      exact h1.trans (Nat.le_mul_of_pos_left D (Nat.mul_pos hq0_pos hg))
    have hS_sub : S_lvl ⊆ Finset.Ioc 0 D' := by
      intro q hq
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hd0, hdD⟩ := Finset.mem_Ioc.mp hd
      refine Finset.mem_Ioc.mpr ⟨Nat.mul_pos hq0_pos (Nat.mul_pos hg hd0), ?_⟩
      dsimp only [D']
      rw [mul_assoc]
      exact Nat.mul_le_mul_left q₀ (Nat.mul_le_mul_left g hdD)
    let EL (q : ℕ) := finitePointReferenceEnergy q D' ({()} : Finset Unit)
      (fun _ => classDiagFrame R hR) (fun _ => 1)
    let ER (q : ℕ) := finitePointReferenceEnergy q D' (quadraticRoots q)
      (fun p => realHeegnerMatrix (classRootTrans p)) (fun _ => 1)
    have hL_sum : (∑ q ∈ S_lvl, EL q) ≤ (BId * x ^ ε) * ((D' : ℝ) * (1 + R) + R⁻¹) :=
      hId D' hD'1 hD'wide S_lvl hS_card R hR hR_lo hR_hi
    have hR_sum : (∑ q ∈ S_lvl, ER q) ≤ (CRoot * x ^ ε) * (D' : ℝ) := calc
      _ ≤ CRoot * (D' : ℝ) ^ (1 + ε) := hRoots D' hD'1 S_lvl hS_sub
      _ = (CRoot * (D' : ℝ) ^ ε) * (D' : ℝ) := by rw [Real.rpow_add hD'0, Real.rpow_one]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hD'0.le hD'x hε.le) hCRoot.le) hD'0.le
    let F_lvl (q : ℕ) : ℂ := F_ker Y (q / (q₀ * g))
    have hF_sum_eq : (∑ d ∈ Finset.Ioc 0 D, ‖F_ker Y d‖) = ∑ q ∈ S_lvl, ‖F_lvl q‖ := by
      rw [Finset.sum_image hS_inj]
      apply Finset.sum_congr rfl
      intro d _
      have hdiv : q₀ * (g * d) / (q₀ * g) = d := by
        rw [← mul_assoc]; exact Nat.mul_div_cancel_left d (Nat.mul_pos hq0_pos hg)
      simp only [F_lvl, hdiv]
    rw [hF_sum_eq]
    have hF_pt (q : ℕ) (hq : q ∈ S_lvl) :
        ‖F_lvl q‖ ≤ (AK * L_log * x ^ (3 * ε)) * Y ^ (1 / 2 : ℝ) * Z₀ ^ (1 / 4 : ℝ) *
          (Real.sqrt (EL q) * Real.sqrt (ER q)) := by
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hq
      have hd0 : 0 < d := (Finset.mem_Ioc.mp hd).1
      have hgd0 : 0 < g * d := Nat.mul_pos hg hd0
      have hdiv : q₀ * (g * d) / (q₀ * g) = d := by
        rw [← mul_assoc]; exact Nat.mul_div_cancel_left d (Nat.mul_pos hq0_pos hg)
      change ‖F_ker Y (q₀ * (g * d) / (q₀ * g))‖ ≤ _
      rw [hdiv]
      have hId_ker := congrArg (fun z : ℂ => ‖z‖)
        (class_typeI_kernel_identification hq₀ hgd0 hr₀ hr hr₂ hP1 hY0 w hws)
      rw [norm_mul, Complex.norm_ofNat] at hId_ker
      have hK_pt := hKernel (r₀ := r₀) hq0_pos hgd0 hY1 hP1 hZ₀ hD'R1 hD'R1 hZ
      have hPx3 : P ≤ x ^ (3 : ℕ) := by
        calc P ≤ x ^ (13231 / 10000 : ℝ) := hP_hi
          _ ≤ x ^ ((3 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
          _ = x ^ (3 : ℕ) := Real.rpow_natCast x 3
      have hLog_bd : (1 + Real.log P) * (1 + Real.log Y) ≤ L_log * x ^ (2 * ε) := by
        have hp_log : Real.log P ≤ 3 * Real.log x := by
          have := Real.log_le_log hP0 hPx3; rw [Real.log_pow] at this; simpa using this
        have hy_log : Real.log Y ≤ 3 * Real.log x := by
          have := Real.log_le_log hY0 hYx; rw [Real.log_pow] at this; simpa using this
        have hlog_rpow := Real.log_le_rpow_div hx0.le hε
        have hOne := Real.one_le_rpow hx1 hε.le
        have hH : 1 + 3 * Real.log x ≤ (1 + 3 / ε) * x ^ ε := by
          nlinarith [hOne, hlog_rpow, show (3 / ε) * x ^ ε = 3 * (x ^ ε / ε) by ring]
        calc _ ≤ ((1 + 3 / ε) * x ^ ε) * ((1 + 3 / ε) * x ^ ε) :=
              mul_le_mul (by linarith [hp_log, hH]) (by linarith [hy_log, hH])
                (by linarith [Real.log_nonneg hY1]) (by positivity)
          _ = L_log * x ^ (2 * ε) := by
              dsimp only [L_log]; rw [show 2 * ε = ε + ε by ring, Real.rpow_add hx0]; ring
      have hcomb : (1 + Real.log P) * (1 + Real.log Y) * ((D' : ℝ) * (D' : ℝ)) ^ ε ≤
          L_log * x ^ (3 * ε) := by
        calc _ ≤ L_log * x ^ (2 * ε) * x ^ ε :=
              mul_le_mul hLog_bd (Real.rpow_le_rpow (by positivity) hD'sq hε.le)
                (by positivity) (by dsimp [L_log]; positivity)
          _ = _ := by rw [mul_assoc, ← Real.rpow_add hx0]; congr 2; ring
      have h0 : ‖F_ker Y d‖ ≤ 4 * ‖F_ker Y d‖ := by linarith [norm_nonneg (F_ker Y d)]
      apply h0.trans
      apply hId_ker.trans_le
      apply hK_pt.trans
      rw [Real.sqrt_eq_rpow]
      calc _ = (AK * (Y ^ (1 / 2 : ℝ) * Z₀ ^ (1 / 4 : ℝ)) *
                (Real.sqrt (EL (q₀ * (g * d))) * Real.sqrt (ER (q₀ * (g * d))))) *
                ((1 + Real.log P) * (1 + Real.log Y) * ((D' : ℝ) * (D' : ℝ)) ^ ε) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hcomb (by positivity)).trans_eq (by ring)
    have hBnd := typeI_centered_sum_with_actual_reference_scales S_lvl EL ER F_lvl
      hD'0 hY0 hP'0 hx0 (show 0 ≤ AK * L_log * x ^ (3 * ε) by positivity) hBId.le hCRoot.le
      (fun q => finitePointReferenceEnergy_nonneg q hD'R1 _ _ _)
      (fun q => finitePointReferenceEnergy_nonneg q hD'R1 _ _ _)
      hF_pt hL_sum hR_sum
    refine hBnd.trans ?_
    have hPow : x ^ (3 * ε) * x ^ ε ≤ x ^ (ν / 8) := by
      rw [← Real.rpow_add hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp [ε]; linarith only [hν])
    have hm := mul_le_mul_of_nonneg_left hPow hK_main
    refine mul_le_mul_of_nonneg_right ?_ (by unfold typeIEnergyLoss typeISpectralScale; positivity)
    calc _ = K_main * (x ^ (3 * ε) * x ^ ε) := by dsimp [K_main]; ring
      _ ≤ _ := hm
  have hCx := hCentered x (Or.inl rfl)
  have hCy := hCentered Yref (Or.inr rfl)
  have hYref_pos : 0 < Yref := hx0.trans_le hYref_ge_x
  have hTri (d : ℕ) (_ : d ∈ Finset.Ioc 0 D) :
      |∑ k ∈ Q.filter (fun k => g * d ∣ k),
        fsixWindowWeight r P k * (classSmoothedDiscrepancy q₀ r₀ w x k).re| ≤
      ‖F_ker x d‖ + (x / Yref) * ‖F_ker Yref d‖ +
        (x / Yref) * ∑ k ∈ Q.filter (fun k => g * d ∣ k),
          |fsixWindowWeight r P k| * ‖classSmoothedDiscrepancy q₀ r₀ w Yref k‖ := by
    have hEq : (∑ k ∈ Q.filter (fun k => g * d ∣ k),
        fsixWindowWeight r P k * (classSmoothedDiscrepancy q₀ r₀ w x k).re) =
        (F_ker x d - ((x / Yref : ℝ) : ℂ) * F_ker Yref d +
          ((x / Yref : ℝ) : ℂ) * ∑ k ∈ Q.filter (fun k => g * d ∣ k),
            typeISieveModulusWeight r P k * classSmoothedDiscrepancy q₀ r₀ w Yref k).re := by
      have hker_sub : F_ker x d - ((x / Yref : ℝ) : ℂ) * F_ker Yref d =
          ∑ k ∈ Q.filter (fun k => g * d ∣ k),
            typeISieveModulusWeight r P k *
              (classSmoothedCount q₀ r₀ w x k - ((x / Yref : ℝ) : ℂ) * classSmoothedCount q₀ r₀ w Yref k) := by
        unfold F_ker classTypeIBaseKernel
        have hYne : (Yref : ℂ) ≠ 0 := by exact_mod_cast hYref_pos.ne'
        rw [mul_sub, Finset.mul_sum]
        have hcan : ((x / Yref : ℝ) : ℂ) * ((Yref : ℂ) * m (g * d)) = (x : ℂ) * m (g * d) := by
          push_cast; field_simp [hYne]
        rw [hcan, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro k _; ring
      rw [hker_sub, Finset.mul_sum, ← Finset.sum_add_distrib, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro k _
      have hdisc_id := classDiscrepancy_eq_reference_counts q₀ r₀ w x Yref hYref_pos k
      have hsum_k :
          typeISieveModulusWeight r P k *
            (classSmoothedCount q₀ r₀ w x k - ((x / Yref : ℝ) : ℂ) * classSmoothedCount q₀ r₀ w Yref k) +
          ((x / Yref : ℝ) : ℂ) * (typeISieveModulusWeight r P k * classSmoothedDiscrepancy q₀ r₀ w Yref k) =
          (fsixWindowWeight r P k : ℂ) * classSmoothedDiscrepancy q₀ r₀ w x k := by
        unfold typeISieveModulusWeight
        rw [hdisc_id]; ring
      rw [hsum_k]
      simp [Complex.mul_re]
    rw [hEq]
    refine (Complex.abs_re_le_norm _).trans ?_
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hx0.le hYref_pos.le)]
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hx0.le hYref_pos.le)]
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hx0.le hYref_pos.le)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [norm_mul]; unfold typeISieveModulusWeight; rw [Complex.norm_real, Real.norm_eq_abs]
  have hE_x : typeIEnergyLoss D' P' x * typeISpectralScale D' x (1 / 4) ≤
      8 * x ^ (1 - 3 * ν / 8) := by
    unfold typeIEnergyLoss typeISpectralScale
    have hxP' : x / P' ≤ x ^ (ν / 32) := by
      have h1 : x / P' ≤ (Real.log x) ^ 5 := by
        have hP'ge : x / (Real.log x) ^ 5 ≤ P' :=
          hP_lo.trans (le_mul_of_one_le_left hP0.le (by exact_mod_cast (show 1 ≤ q₀ by omega)))
        calc x / P' ≤ x / (x / (Real.log x) ^ 5) :=
              div_le_div_of_nonneg_left hx0.le (by positivity) hP'ge
          _ = (Real.log x) ^ 5 := by field_simp [hx0.ne']
      exact h1.trans hlogx5_le
    have hP'xD : P' / (x * (D' : ℝ)) ≤ 1 := by
      rw [div_le_one (mul_pos hx0 hD'0)]
      have hq_pow : (q₀ : ℝ) ≤ x ^ (ν / 32) :=
        (by exact_mod_cast Nat.le_mul_of_pos_right q₀ hg : (q₀ : ℝ) ≤ ((q₀ * g : ℕ) : ℝ)).trans hqg_pow
      calc P' = (q₀ : ℝ) * P := rfl
        _ ≤ x ^ (ν / 32) * x ^ (13231 / 10000 : ℝ) := by gcongr
        _ = x ^ (ν / 32 + 13231 / 10000) := (Real.rpow_add hx0 _ _).symm
        _ ≤ x ^ (1 + (1 / 2 - ν)) / 2 := by
            have hle : 2 * x ^ (ν / 32 + 13231 / 10000) ≤ x ^ (1 + (1 / 2 - ν)) := by
              calc 2 * x ^ (ν / 32 + 13231 / 10000)
                  ≤ x ^ (1 / 8 : ℝ) * x ^ (ν / 32 + 13231 / 10000) := by gcongr
                _ = x ^ (1 / 8 + (ν / 32 + 13231 / 10000)) := (Real.rpow_add hx0 _ _).symm
                _ ≤ x ^ (1 + (1 / 2 - ν)) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hν'])
            linarith
        _ = x * (x ^ (1 / 2 - ν) / 2) := by rw [Real.rpow_add hx0, Real.rpow_one]; ring
        _ ≤ x * (D' : ℝ) := mul_le_mul_of_nonneg_left hD'_lo hx0.le
    have hL1 : (1 + x / P' + P' / (x * (D' : ℝ))) ^ (1 / 2 : ℝ) ≤ 2 * x ^ (ν / 64) := by
      have hsum : 1 + x / P' + P' / (x * (D' : ℝ)) ≤ 4 * x ^ (ν / 32) := by
        have h1 : (1 : ℝ) ≤ x ^ (ν / 32) := Real.one_le_rpow hx1 (by positivity)
        linarith
      calc _ ≤ (4 * x ^ (ν / 32)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hsum (by norm_num)
        _ = (4 : ℝ) ^ (1 / 2 : ℝ) * (x ^ (ν / 32)) ^ (1 / 2 : ℝ) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ = 2 * x ^ (ν / 64) := by
            rw [← Real.rpow_mul hx0.le, show (4 : ℝ) ^ (1 / 2 : ℝ) = 2 by
              rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
                ← Real.rpow_mul (by norm_num)]; norm_num]
            congr 2; ring
    have hSpec : (1 + x / (D' : ℝ) ^ 2) ^ (1 / 4 : ℝ) ≤ 2 * x ^ (ν / 2) := by
      have hDsq_lo : x ^ (1 - 2 * ν) / 4 ≤ (D' : ℝ) ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hD'_lo 2
        calc x ^ (1 - 2 * ν) / 4 = (x ^ (1 / 2 - ν) / 2) ^ 2 := by
              rw [div_pow, ← Real.rpow_mul_natCast hx0.le]; push_cast; ring_nf
          _ ≤ (D' : ℝ) ^ 2 := h1
      have hdiv_le : x / (D' : ℝ) ^ 2 ≤ 4 * x ^ (2 * ν) := by
        calc x / (D' : ℝ) ^ 2 ≤ x / (x ^ (1 - 2 * ν) / 4) :=
              div_le_div_of_nonneg_left hx0.le (by positivity) hDsq_lo
          _ = 4 * (x / x ^ (1 - 2 * ν)) := by ring
          _ = 4 * x ^ (2 * ν) := by
              congr 1
              calc x / x ^ (1 - 2 * ν) = x ^ (1 : ℝ) / x ^ (1 - 2 * ν) := by rw [Real.rpow_one]
                _ = x ^ (1 - (1 - 2 * ν)) := (Real.rpow_sub hx0 _ _).symm
                _ = x ^ (2 * ν) := by congr 1; ring
      have hsum : 1 + x / (D' : ℝ) ^ 2 ≤ 16 * x ^ (2 * ν) := by
        have h1 : (1 : ℝ) ≤ x ^ (2 * ν) := Real.one_le_rpow hx1 (by positivity)
        linarith
      calc _ ≤ (16 * x ^ (2 * ν)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hsum (by norm_num)
        _ = (16 : ℝ) ^ (1 / 4 : ℝ) * (x ^ (2 * ν)) ^ (1 / 4 : ℝ) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ = 2 * x ^ (ν / 2) := by
            rw [← Real.rpow_mul hx0.le, show (16 : ℝ) ^ (1 / 4 : ℝ) = 2 by
              rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
                ← Real.rpow_mul (by norm_num)]; norm_num]
            congr 2; ring
    calc (1 + x / P' + P' / (x * (D' : ℝ))) ^ (1 / 2 : ℝ) *
          ((D' : ℝ) * x ^ (1 / 2 : ℝ) * (1 + x / (D' : ℝ) ^ 2) ^ (1 / 4 : ℝ))
        ≤ (2 * x ^ (ν / 64)) * (x ^ (1 / 2 - 31 * ν / 32) * x ^ (1 / 2 : ℝ) * (2 * x ^ (ν / 2))) := by
          gcongr
      _ = 4 * (x ^ (ν / 64) * x ^ (1 / 2 - 31 * ν / 32) * x ^ (1 / 2 : ℝ) * x ^ (ν / 2)) := by ring
      _ = 4 * x ^ (1 - 29 * ν / 64) := by
          rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]; congr 2; ring
      _ ≤ 8 * x ^ (1 - 3 * ν / 8) := by
          have h1 : x ^ (1 - 29 * ν / 64) ≤ x ^ (1 - 3 * ν / 8) :=
            Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hν])
          linarith [Real.rpow_pos_of_pos hx0 (1 - 3 * ν / 8)]
  have hE_y : (x / Yref) * (typeIEnergyLoss D' P' Yref * typeISpectralScale D' Yref (1 / 4)) ≤
      8 * (1 + 2 * (2 : ℝ) ^ (1 / 4 : ℝ)) * x ^ (1 - 3 * ν / 8) := by
    unfold typeIEnergyLoss typeISpectralScale
    have hYP' : Yref / P' = 2 * x ^ (ν / 16) := by
      dsimp [Yref, classTypeIRefScale, P']; field_simp [hP'0.ne']
    have hP'Y : P' / (Yref * (D' : ℝ)) ≤ 1 := by
      rw [div_le_one (mul_pos hYref_pos hD'0)]
      have h1 : P' ≤ Yref := by
        dsimp [Yref, classTypeIRefScale, P']
        have := Real.one_le_rpow hx1 (show 0 ≤ ν / 16 by positivity)
        nlinarith [hP'0]
      exact h1.trans (le_mul_of_one_le_right hYref_pos.le hD'R1)
    have hL1 : (1 + Yref / P' + P' / (Yref * (D' : ℝ))) ^ (1 / 2 : ℝ) ≤ 2 * x ^ (ν / 32) := by
      rw [hYP']
      have hsum : 1 + 2 * x ^ (ν / 16) + P' / (Yref * (D' : ℝ)) ≤ 4 * x ^ (ν / 16) := by
        have h1 : (1 : ℝ) ≤ x ^ (ν / 16) := Real.one_le_rpow hx1 (by positivity)
        linarith
      calc _ ≤ (4 * x ^ (ν / 16)) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hsum (by norm_num)
        _ = 2 * x ^ (ν / 32) := by
            rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hx0.le,
              show (4 : ℝ) ^ (1 / 2 : ℝ) = 2 by
                rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
                  ← Real.rpow_mul (by norm_num)]; norm_num]
            congr 2; ring
    have hSub : (1 + Yref / (D' : ℝ) ^ 2) ^ (1 / 4 : ℝ) ≤ 1 + (Yref / (D' : ℝ) ^ 2) ^ (1 / 4 : ℝ) := by
      have hb : 0 ≤ Yref / (D' : ℝ) ^ 2 := by positivity
      have h1 : (1 + Yref / (D' : ℝ) ^ 2) ≤ (1 + (Yref / (D' : ℝ) ^ 2) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) := by
        have hq : ((Yref / (D' : ℝ) ^ 2) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = Yref / (D' : ℝ) ^ 2 := by
          rw [← Real.rpow_mul_natCast hb]; norm_num
        have hnn : 0 ≤ (Yref / (D' : ℝ) ^ 2) ^ (1 / 4 : ℝ) := Real.rpow_nonneg hb _
        have hexp : (1 + (Yref / (D' : ℝ) ^ 2) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) =
            1 + 4 * (Yref / (D' : ℝ) ^ 2) ^ (1 / 4 : ℝ) +
            6 * ((Yref / (D' : ℝ) ^ 2) ^ (1 / 4 : ℝ)) ^ 2 +
            4 * ((Yref / (D' : ℝ) ^ 2) ^ (1 / 4 : ℝ)) ^ 3 +
            ((Yref / (D' : ℝ) ^ 2) ^ (1 / 4 : ℝ)) ^ 4 := by ring
        rw [hexp, hq]; nlinarith [sq_nonneg ((Yref / (D' : ℝ) ^ 2) ^ (1 / 4 : ℝ)), pow_nonneg hnn 3]
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have h4 : ((1 + (Yref / (D' : ℝ) ^ 2) ^ (1 / 4 : ℝ)) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) =
          1 + (Yref / (D' : ℝ) ^ 2) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast (1 + (Yref / (D' : ℝ) ^ 2) ^ (1 / 4 : ℝ)) 4,
            ← Real.rpow_mul (by positivity)]
        norm_num
      exact h2.trans_eq h4
    have hSpec_split :
        (x / Yref) * ((D' : ℝ) * Yref ^ (1 / 2 : ℝ) * (1 + Yref / (D' : ℝ) ^ 2) ^ (1 / 4 : ℝ)) ≤
        (1 + 2 * (2 : ℝ) ^ (1 / 4 : ℝ)) * x ^ (1 - 15 * ν / 32) := by
      have h1 : (x / Yref) * ((D' : ℝ) * Yref ^ (1 / 2 : ℝ) * (1 + Yref / (D' : ℝ) ^ 2) ^ (1 / 4 : ℝ)) ≤
          x * (D' : ℝ) * Yref ^ (-(1 / 2 : ℝ)) +
          x * (D' : ℝ) ^ (1 / 2 : ℝ) * Yref ^ (-(1 / 4 : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_left hSub
          (show 0 ≤ (x / Yref) * ((D' : ℝ) * Yref ^ (1 / 2 : ℝ)) by positivity)
        rw [← mul_assoc]
        refine hmul.trans_eq ?_
        rw [Real.div_rpow hYref_pos.le (sq_nonneg _),
            show ((D' : ℝ) ^ 2) ^ (1 / 4 : ℝ) = (D' : ℝ) ^ (1 / 2 : ℝ) by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hD'0.le]; push_cast; congr 1; norm_num]
        have hY1 : Yref ^ (1 / 2 : ℝ) / Yref = Yref ^ (-(1 / 2 : ℝ)) := by
          calc Yref ^ (1 / 2 : ℝ) / Yref = Yref ^ (1 / 2 : ℝ) / Yref ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = Yref ^ ((1 / 2 : ℝ) - 1) := (Real.rpow_sub hYref_pos _ _).symm
            _ = Yref ^ (-(1 / 2 : ℝ)) := by congr 1; norm_num
        have hY2 : Yref ^ (1 / 2 : ℝ) * Yref ^ (1 / 4 : ℝ) / Yref = Yref ^ (-(1 / 4 : ℝ)) := by
          calc Yref ^ (1 / 2 : ℝ) * Yref ^ (1 / 4 : ℝ) / Yref
              = Yref ^ ((1 / 2 : ℝ) + 1 / 4) / Yref ^ (1 : ℝ) := by rw [← Real.rpow_add hYref_pos, Real.rpow_one]
            _ = Yref ^ (((1 / 2 : ℝ) + 1 / 4) - 1) := (Real.rpow_sub hYref_pos _ _).symm
            _ = Yref ^ (-(1 / 4 : ℝ)) := by congr 1; norm_num
        have hD2 : (D' : ℝ) / (D' : ℝ) ^ (1 / 2 : ℝ) = (D' : ℝ) ^ (1 / 2 : ℝ) := by
          calc (D' : ℝ) / (D' : ℝ) ^ (1 / 2 : ℝ)
              = (D' : ℝ) ^ (1 : ℝ) / (D' : ℝ) ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
            _ = (D' : ℝ) ^ ((1 : ℝ) - 1 / 2) := (Real.rpow_sub hD'0 _ _).symm
            _ = (D' : ℝ) ^ (1 / 2 : ℝ) := by congr 1; norm_num
        calc (x / Yref) * ((D' : ℝ) * Yref ^ (1 / 2 : ℝ)) * (1 + Yref ^ (1 / 4 : ℝ) / (D' : ℝ) ^ (1 / 2 : ℝ))
            = x * (D' : ℝ) * (Yref ^ (1 / 2 : ℝ) / Yref) +
              x * ((D' : ℝ) / (D' : ℝ) ^ (1 / 2 : ℝ)) * (Yref ^ (1 / 2 : ℝ) * Yref ^ (1 / 4 : ℝ) / Yref) := by ring
          _ = _ := by rw [hY1, hY2, hD2]
      have hT1 : x * (D' : ℝ) * Yref ^ (-(1 / 2 : ℝ)) ≤ x ^ (1 - 15 * ν / 32) := by
        have hYneg : Yref ^ (-(1 / 2 : ℝ)) ≤ x ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hx0 hYref_ge_x (by norm_num)
        calc _ ≤ x * x ^ (1 / 2 - 31 * ν / 32) * x ^ (-(1 / 2 : ℝ)) := by gcongr
          _ = x ^ (1 + (1 / 2 - 31 * ν / 32) + -(1 / 2 : ℝ)) := by
              calc x * x ^ (1 / 2 - 31 * ν / 32) * x ^ (-(1 / 2 : ℝ))
                  = x ^ (1 : ℝ) * x ^ (1 / 2 - 31 * ν / 32) * x ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
                _ = _ := by rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
          _ ≤ x ^ (1 - 15 * ν / 32) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hν])
      have hT2 : x * (D' : ℝ) ^ (1 / 2 : ℝ) * Yref ^ (-(1 / 4 : ℝ)) ≤
          2 * (2 : ℝ) ^ (1 / 4 : ℝ) * x ^ (1 - 15 * ν / 32) := by
        have hYneg : Yref ^ (-(1 / 4 : ℝ)) ≤ x ^ (-(1 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hx0 hYref_ge_x (by norm_num)
        have hDhalf : (D' : ℝ) ^ (1 / 2 : ℝ) ≤ x ^ (1 / 4 - 31 * ν / 64) := by
          calc _ ≤ (x ^ (1 / 2 - 31 * ν / 32)) ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow hD'0.le hD'_le_pow (by norm_num)
            _ = x ^ (1 / 4 - 31 * ν / 64) := by rw [← Real.rpow_mul hx0.le]; congr 1; ring
        calc _ ≤ x * x ^ (1 / 4 - 31 * ν / 64) * x ^ (-(1 / 4 : ℝ)) := by gcongr
          _ = x ^ (1 - 31 * ν / 64) := by
              calc x * x ^ (1 / 4 - 31 * ν / 64) * x ^ (-(1 / 4 : ℝ))
                  = x ^ (1 : ℝ) * x ^ (1 / 4 - 31 * ν / 64) * x ^ (-(1 / 4 : ℝ)) := by rw [Real.rpow_one]
                _ = x ^ (1 + (1 / 4 - 31 * ν / 64) + -(1 / 4 : ℝ)) := by
                    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
                _ = x ^ (1 - 31 * ν / 64) := by congr 1; ring
          _ ≤ 1 * x ^ (1 - 15 * ν / 32) := by
              rw [one_mul]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hν])
          _ ≤ 2 * (2 : ℝ) ^ (1 / 4 : ℝ) * x ^ (1 - 15 * ν / 32) := by
              have h24 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
              nlinarith [Real.rpow_pos_of_pos hx0 (1 - 15 * ν / 32)]
      linarith
    calc (x / Yref) * ((1 + Yref / P' + P' / (Yref * (D' : ℝ))) ^ (1 / 2 : ℝ) *
          ((D' : ℝ) * Yref ^ (1 / 2 : ℝ) * (1 + Yref / (D' : ℝ) ^ 2) ^ (1 / 4 : ℝ)))
        = (1 + Yref / P' + P' / (Yref * (D' : ℝ))) ^ (1 / 2 : ℝ) *
          ((x / Yref) * ((D' : ℝ) * Yref ^ (1 / 2 : ℝ) * (1 + Yref / (D' : ℝ) ^ 2) ^ (1 / 4 : ℝ))) := by ring
      _ ≤ (2 * x ^ (ν / 32)) * ((1 + 2 * (2 : ℝ) ^ (1 / 4 : ℝ)) * x ^ (1 - 15 * ν / 32)) :=
          mul_le_mul hL1 hSpec_split (by positivity) (by positivity)
      _ = 2 * (1 + 2 * (2 : ℝ) ^ (1 / 4 : ℝ)) * (x ^ (ν / 32) * x ^ (1 - 15 * ν / 32)) := by ring
      _ = 2 * (1 + 2 * (2 : ℝ) ^ (1 / 4 : ℝ)) * x ^ (1 - 7 * ν / 16) := by
          rw [← Real.rpow_add hx0]; congr 2; ring
      _ ≤ 8 * (1 + 2 * (2 : ℝ) ^ (1 / 4 : ℝ)) * x ^ (1 - 3 * ν / 8) := by
          have h1 : x ^ (1 - 7 * ν / 16) ≤ x ^ (1 - 3 * ν / 8) :=
            Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hν])
          nlinarith [Real.rpow_pos_of_pos hx0 (1 - 3 * ν / 8),
            Real.rpow_pos_of_pos (show (0 : ℝ) < 2 by norm_num) (1 / 4 : ℝ)]
  have hTail_sum :
      (∑ d ∈ Finset.Ioc 0 D, (x / Yref) * ∑ k ∈ Q.filter (fun k => g * d ∣ k),
        |fsixWindowWeight r P k| * ‖classSmoothedDiscrepancy q₀ r₀ w Yref k‖) ≤
      32 * B_pois * x ^ (1 - ν / 4) :=
    class_typeI_poisson_tail_bound hr hν hx10 hq0_pos hr₀ hP0 w hA_pois' hD_le hP'2 hYref_ge_x
  calc (∑ d ∈ Finset.Ioc 0 D,
          |∑ k ∈ Q.filter (fun k => g * d ∣ k),
            fsixWindowWeight r P k * (classSmoothedDiscrepancy q₀ r₀ w x k).re|)
      ≤ (∑ d ∈ Finset.Ioc 0 D, ‖F_ker x d‖) +
        (x / Yref) * (∑ d ∈ Finset.Ioc 0 D, ‖F_ker Yref d‖) +
        (∑ d ∈ Finset.Ioc 0 D, (x / Yref) * ∑ k ∈ Q.filter (fun k => g * d ∣ k),
          |fsixWindowWeight r P k| * ‖classSmoothedDiscrepancy q₀ r₀ w Yref k‖) := by
        have h1 := Finset.sum_le_sum hTri
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
        exact h1
    _ ≤ (K_main * x ^ (ν / 8)) * (8 * x ^ (1 - 3 * ν / 8)) +
        (K_main * x ^ (ν / 8)) * (8 * (1 + 2 * (2 : ℝ) ^ (1 / 4 : ℝ)) * x ^ (1 - 3 * ν / 8)) +
        32 * B_pois * x ^ (1 - ν / 4) := by
        refine add_le_add (add_le_add ?_ ?_) hTail_sum
        · exact hCx.trans (mul_le_mul_of_nonneg_left hE_x (by positivity))
        · have hcy' := mul_le_mul_of_nonneg_left hCy (div_nonneg hx0.le hYref_pos.le)
          refine hcy'.trans ?_
          calc _ = (K_main * x ^ (ν / 8)) *
                    ((x / Yref) * (typeIEnergyLoss D' P' Yref * typeISpectralScale D' Yref (1 / 4))) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hE_y (by positivity)
    _ = (8 * K_main + 8 * K_main * (1 + 2 * (2 : ℝ) ^ (1 / 4 : ℝ))) * x ^ (1 - ν / 4) +
          32 * B_pois * x ^ (1 - ν / 4) := by
        have hexp : x ^ (ν / 8) * x ^ (1 - 3 * ν / 8) = x ^ (1 - ν / 4) := by
          rw [← Real.rpow_add hx0]; congr 1; ring
        have h1 : K_main * x ^ (ν / 8) * (8 * x ^ (1 - 3 * ν / 8)) = 8 * K_main * x ^ (1 - ν / 4) := by
          calc _ = 8 * K_main * (x ^ (ν / 8) * x ^ (1 - 3 * ν / 8)) := by ring
            _ = _ := by rw [hexp]
        have h2 : K_main * x ^ (ν / 8) * (8 * (1 + 2 * (2 : ℝ) ^ (1 / 4 : ℝ)) * x ^ (1 - 3 * ν / 8)) =
            8 * K_main * (1 + 2 * (2 : ℝ) ^ (1 / 4 : ℝ)) * x ^ (1 - ν / 4) := by
          calc _ = 8 * K_main * (1 + 2 * (2 : ℝ) ^ (1 / 4 : ℝ)) * (x ^ (ν / 8) * x ^ (1 - 3 * ν / 8)) := by ring
            _ = _ := by rw [hexp]
        rw [h1, h2]; ring
    _ ≤ (16 * K_main * (1 + 2 * (2 : ℝ) ^ (1 / 4 : ℝ)) + 32 * B_pois) * x ^ (1 - ν / 4) := by
        have h24 : (0 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) := by positivity
        have hK24 : 0 ≤ K_main * (2 : ℝ) ^ (1 / 4 : ℝ) := mul_nonneg hK_main h24
        nlinarith [hK24, Real.rpow_pos_of_pos hx0 (1 - ν / 4)]
    _ = ((16 * K_main * (1 + 2 * (2 : ℝ) ^ (1 / 4 : ℝ)) + 32 * B_pois) * x ^ (-(ν / 8))) *
          x ^ (1 - ν / 8) := by
        have hexp : x ^ (1 - ν / 4) = x ^ (-(ν / 8)) * x ^ (1 - ν / 8) := by
          rw [← Real.rpow_add hx0]; congr 1; ring
        rw [hexp]; ring
    _ ≤ 1 * x ^ (1 - ν / 8) := mul_le_mul_of_nonneg_right hK_step (Real.rpow_nonneg hx0.le _)
    _ = x ^ (1 - ν / 8) := one_mul _

end Conjectures.QuadraticPrimes.RedASquarefreeTypeI
end

section

open scoped BigOperators Classical SchwartzMap FourierTransform ContDiff MatrixGroups Topology ComplexConjugate
open Finset MeasureTheory MeasureTheory.Measure Set Filter Matrix
open Conjectures.QuadraticPrimes.LpfBaselineAux
open Conjectures.QuadraticPrimes.LpfBaselineRootPhases
open Conjectures.QuadraticPrimes.LpfBaselineDensity
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open Conjectures.QuadraticPrimes.RedAForcedClass
open Conjectures.QuadraticPrimes.RedAForcedTypeII
open Conjectures.QuadraticPrimes.RedAForcedTypeIIWrap

namespace Conjectures.QuadraticPrimes.RedASquarefreeTypeII

set_option maxHeartbeats 5000000 in
theorem fixed_class_typeII {q₀ r₀ : ℕ} (hq₀ : 2 ≤ q₀) (hr₀ : r₀ < q₀)
    (hroot : q₀ ∣ r₀ ^ 2 + 1) {ν : ℝ} (hν : 0 < ν) (hν' : ν ≤ 1 / 100)
    (w : 𝓢(ℝ, ℂ)) (hwr : ∀ t, (w t).im = 0)
    (hws : Function.support (w : ℝ → ℂ) ⊆ Icc 1 2) :
    ∀ᶠ x : ℝ in atTop,
      FundamentalSourceTypeII (fun k => (hybridClassError q₀ r₀ w x k : ℂ))
        x ν 1 (x ^ (1 - ν / 16)) := by
  have hq0_pos : 0 < q₀ := by omega
  have hq0_Rpos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq0_pos
  have hq0_Rge2 : (2 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
  let ψ := typeIICofactorBump
  have hψs : Function.support ψ ⊆ Icc 1 2 :=
    typeii_cofactor_bump_properties.2.1.trans Ioo_subset_Icc_self
  obtain ⟨C, hC, hLeft⟩ := typeii_actual_first_moment_power hν
  obtain ⟨D, hD, hRight⟩ := typeii_smoothed_second_moment_power w hwr hws ψ
    typeii_cofactor_bump_properties.1 hψs zero_le_one typeii_cofactor_bump_norm_le_one hν
    (hν'.trans (by norm_num))
  obtain ⟨A, hA, hCover⟩ := class_typeii_actual_second_moment_smoothed_cover
  let K := 8 * A * D
  let U := Real.sqrt C * (Real.sqrt K + Real.sqrt K)
  have hU : 0 ≤ U := mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  let C_main := 2 * U * (1 + (2 : ℝ) ^ (1 / 4 : ℝ))
  have hC_main : 0 ≤ C_main := by unfold C_main; positivity
  let τ := ν / 16
  have hτ : 0 < τ := by dsimp [τ]; positivity
  obtain ⟨A_pois, hA_pois⟩ := exists_nat_ge (12 / τ)
  have hA_pois' : 12 ≤ τ * ((A_pois + 1 : ℕ) : ℝ) := by
    have h1 := (div_le_iff₀ hτ).mp hA_pois
    push_cast
    nlinarith [hτ]
  let B_pois := shortPoissonConstant w A_pois
  have hB_pois : 0 ≤ B_pois := shortPoissonConstant_nonneg w A_pois
  obtain ⟨Kdiv, hKdiv, hDiv⟩ := divisor_count_le_rpow (show (0 : ℝ) < 1 / 4 by norm_num)
  have hBig_x : ∀ᶠ x : ℝ in atTop,
      (5 / 4 : ℝ) * (q₀ : ℝ) * (2 * x) ^ (1 - ν) ≤ x ∧
      (8 / 3 : ℝ) * x ^ (ν / 16) ≤ (2 * x) ^ ν ∧
      2 * (q₀ : ℝ) * (2 * x) ^ (2 : ℕ) * x ^ (ν / 16) ≤ x ^ (3 : ℕ) ∧
      (C_main + 128 * Kdiv ^ 2 * B_pois * (2 : ℝ) ^ (A_pois + 1)) * x ^ (-(ν / 16)) ≤ 1 := by
    filter_upwards [eventually_ge_atTop (10 : ℝ),
      (tendsto_rpow_atTop (show 0 < ν / 32 by positivity)).eventually_ge_atTop (q₀ : ℝ),
      (tendsto_rpow_atTop (show 0 < ν / 2 by positivity)).eventually_ge_atTop (100 : ℝ),
      (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).eventually_ge_atTop (100 : ℝ),
      (tendsto_rpow_atTop (show 0 < ν / 16 by positivity)).eventually_ge_atTop
        (C_main + 128 * Kdiv ^ 2 * B_pois * (2 : ℝ) ^ (A_pois + 1))]
      with x hx10 hq_pow h100ν h100half hCbig
    have hx1 : (1 : ℝ) ≤ x := by linarith
    have hx0 : (0 : ℝ) < x := by linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 : (2 * x) ^ (1 - ν) ≤ 2 * x ^ (1 - ν) := by
        rw [Real.mul_rpow (by norm_num) hx0.le]
        have h2 : (2 : ℝ) ^ (1 - ν) ≤ 2 :=
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hν])).trans_eq (Real.rpow_one 2)
        gcongr
      calc _ ≤ (5 / 4 : ℝ) * x ^ (ν / 32) * (2 * x ^ (1 - ν)) := by gcongr
        _ = (5 / 2 : ℝ) * (x ^ (ν / 32) * x ^ (1 - ν)) := by ring
        _ ≤ x ^ (ν / 2) * (x ^ (ν / 32) * x ^ (1 - ν)) := by
            have : (5 / 2 : ℝ) ≤ x ^ (ν / 2) := by linarith
            gcongr
        _ = x ^ (ν / 2 + ν / 32 + (1 - ν)) := by rw [← mul_assoc, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
        _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hν])
        _ = x := Real.rpow_one x
    · calc (8 / 3 : ℝ) * x ^ (ν / 16)
          ≤ x ^ (ν / 2) * x ^ (ν / 16) := by
            have : (8 / 3 : ℝ) ≤ x ^ (ν / 2) := by linarith
            gcongr
        _ = x ^ (ν / 2 + ν / 16) := (Real.rpow_add hx0 _ _).symm
        _ ≤ x ^ ν := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hν])
        _ ≤ (2 * x) ^ ν := Real.rpow_le_rpow hx0.le (by linarith) hν.le
    · calc 2 * (q₀ : ℝ) * (2 * x) ^ (2 : ℕ) * x ^ (ν / 16)
          = 8 * (q₀ : ℝ) * x ^ (2 : ℕ) * x ^ (ν / 16) := by ring
        _ ≤ x ^ (1 / 2 : ℝ) * x ^ (ν / 32) * x ^ ((2 : ℕ) : ℝ) * x ^ (ν / 16) := by
            rw [Real.rpow_natCast]
            have : (8 : ℝ) ≤ x ^ (1 / 2 : ℝ) := by linarith
            gcongr
        _ = x ^ (1 / 2 + ν / 32 + 2 + ν / 16) := by
            rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]; push_cast; rfl
        _ ≤ x ^ ((3 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num; linarith only [hν'])
        _ = x ^ (3 : ℕ) := Real.rpow_natCast x 3
    · have h1 := mul_le_mul_of_nonneg_right hCbig (Real.rpow_nonneg hx0.le (-(ν / 16)))
      rw [← Real.rpow_add hx0, add_neg_cancel, Real.rpow_zero] at h1
      exact h1
  filter_upwards [eventually_ge_atTop (10 : ℝ), hLeft, hRight, hBig_x]
    with x hx10 hL_ev hR_ev hBig
  intro M N hN hNM hMN α β hαl hβu S T hS hT a b ha hb
  obtain ⟨hMx_big, hN_big, hY3_big, hK_step⟩ := hBig
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hM : 1 ≤ M := hN.trans hNM
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have h2x1 : 1 < 2 * x := by linarith
  have h2x0 : 0 < 2 * x := by linarith
  have hlog2x : 0 < Real.log (2 * x) := Real.log_pos h2x1
  have hMN_eq : M * N = (2 * x) ^ α := by
    dsimp [α]
    rw [Real.rpow_def_of_pos h2x0, mul_div_cancel₀ _ hlog2x.ne', Real.exp_log (mul_pos hM0 hN0)]
  have hN_eq : N = (2 * x) ^ β := by
    dsimp [β]
    rw [Real.rpow_def_of_pos h2x0, mul_div_cancel₀ _ hlog2x.ne', Real.exp_log hN0]
  have hM_eq : M = (2 * x) ^ (α - β) := by
    have : M = (M * N) / N := by field_simp [hN0.ne']
    rw [this, hMN_eq, hN_eq, Real.rpow_sub h2x0]
  have hα_ge1 : 1 ≤ α := by
    dsimp [α]
    rw [one_le_div hlog2x]
    exact Real.log_le_log h2x0 hMN
  have hβ_geν : ν ≤ β := by linarith only [hα_ge1, hαl]
  have hα_le2 : α ≤ 2 := by
    have : 0 ≤ β := by linarith only [hν, hβ_geν]
    linarith only [this, hβu, hν]
  have hM_le_pow : M ≤ (2 * x) ^ (1 - ν) := by
    rw [hM_eq]
    exact Real.rpow_le_rpow_of_exponent_le h2x1.le (by linarith only [hαl])
  have hN_ge_pow : (2 * x) ^ ν ≤ N := by
    rw [hN_eq]
    exact Real.rpow_le_rpow_of_exponent_le h2x1.le hβ_geν
  have hMN_le_sq : M * N ≤ (2 * x) ^ (2 : ℕ) := by
    rw [hMN_eq, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h2x1.le (by push_cast; exact hα_le2)
  have hMx : M ≤ x := by
    have : (1 : ℝ) ≤ (5 / 4 : ℝ) * (q₀ : ℝ) := by linarith [hq0_Rge2]
    calc M ≤ (2 * x) ^ (1 - ν) := hM_le_pow
      _ ≤ (5 / 4 : ℝ) * (q₀ : ℝ) * (2 * x) ^ (1 - ν) :=
          le_mul_of_one_le_left (Real.rpow_nonneg h2x0.le _) this
      _ ≤ x := hMx_big
  have hNx : N ≤ x := hNM.trans hMx
  let S' := S.filter (fun m => m.Coprime q₀)
  let T' := T.filter (fun n => n.Coprime q₀)
  let S'' := S'.image (fun m => q₀ * m)
  have hS'_mem (m : ℕ) (hm : m ∈ S') : (m : ℝ) ∈ Ioc M (2 * M) := hS m (Finset.mem_filter.mp hm).1
  have hS'_data (m : ℕ) (hm : m ∈ S') : 0 < m ∧ m.Coprime q₀ :=
    ⟨by exact_mod_cast hM0.trans (hS'_mem m hm).1, (Finset.mem_filter.mp hm).2⟩
  have hT'_mem (n : ℕ) (hn : n ∈ T') : Squarefree n ∧ (n : ℝ) ≤ 2 * N :=
    ⟨(hT n (Finset.mem_filter.mp hn).1).1, (hT n (Finset.mem_filter.mp hn).1).2.2⟩
  have hT'_data (n : ℕ) (hn : n ∈ T') : Squarefree n ∧ n.Coprime q₀ :=
    ⟨(hT'_mem n hn).1, (Finset.mem_filter.mp hn).2⟩
  have ha' (m : ℕ) (hm : m ∈ S') : ‖a m‖ ≤ (m.divisors.card : ℝ) ^ 2 := by
    simpa only [one_mul] using ha m (Finset.mem_filter.mp hm).1
  have hb' (n : ℕ) (hn : n ∈ T') : ‖b n‖ ≤ 1 := hb n (Finset.mem_filter.mp hn).1
  have hDrop_sum :
      (∑ m ∈ S, ∑ n ∈ T, a m * b n * (hybridClassError q₀ r₀ w x (m * n) : ℂ)) =
      ∑ m ∈ S', ∑ n ∈ T', a m * b n * (hybridClassError q₀ r₀ w x (m * n) : ℂ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m _
    by_cases hm : m.Coprime q₀
    · rw [ite_eq_left hm, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n _
      by_cases hn : n.Coprime q₀
      · rw [ite_eq_left hn]
      · rw [ite_eq_right hn]
        have hncop : ¬ (m * n).Coprime q₀ := fun hc => hn (hc.coprime_dvd_left (dvd_mul_left n m))
        rw [hybridClassError_eq_zero_of_not_coprime w x hncop, Complex.ofReal_zero, mul_zero]
    · rw [ite_eq_right hm]
      apply Finset.sum_eq_zero
      intro n _
      have hncop : ¬ (m * n).Coprime q₀ := fun hc => hm (hc.coprime_dvd_left (dvd_mul_right m n))
      rw [hybridClassError_eq_zero_of_not_coprime w x hncop, Complex.ofReal_zero, mul_zero]
  rw [hDrop_sum]
  let M' := (q₀ : ℝ) * M
  let Y := 2 * M' * N * x ^ (ν / 16)
  have hM'0 : 0 < M' := mul_pos hq0_Rpos hM0
  have hXY : x ≤ Y := by
    have hpow : 1 ≤ x ^ (ν / 16) := Real.one_le_rpow hx1 (by positivity)
    have h1 : 2 * x ≤ M' * N := by
      calc 2 * x ≤ M * N := hMN
        _ ≤ (q₀ : ℝ) * M * N := by nlinarith [hq0_Rge2, mul_pos hM0 hN0]
    dsimp [Y]; nlinarith
  have hY0 : 0 < Y := hx0.trans_le hXY
  have hYx3 : Y ≤ x ^ (3 : ℕ) := by
    calc Y = 2 * (q₀ : ℝ) * (M * N) * x ^ (ν / 16) := by dsimp [Y, M']; ring
      _ ≤ 2 * (q₀ : ℝ) * (2 * x) ^ (2 : ℕ) * x ^ (ν / 16) := by gcongr
      _ ≤ x ^ (3 : ℕ) := hY3_big
  let P₀ : Finset ℤ := Finset.Icc 0 ⌊2 * Y⌋
  let F := referencePhysicalWindow w hx0 hY0
  let G (l : ℤ) := F (l : ℝ)
  let B := ⌊2 * N⌋₊
  have hTB (n : ℕ) (hn : n ∈ T') : n ≤ B := Nat.le_floor (hT'_mem n hn).2
  have hDiscSplit (m : ℕ) (hm : m ∈ S') (n : ℕ) (hn : n ∈ T') :
      (hybridClassError q₀ r₀ w x (m * n) : ℂ) =
        classPhysicalRootCount q₀ r₀ P₀ G (m * n) +
          ((x / Y : ℝ) : ℂ) * classSmoothedDiscrepancy q₀ r₀ w Y (m * n) := by
    have hmn_pos : 0 < m * n :=
      Nat.mul_pos (hS'_data m hm).1 (Nat.pos_of_ne_zero (hT'_data n hn).1.ne_zero)
    have hmn_cop : (m * n).Coprime q₀ := (hS'_data m hm).2.mul_left (hT'_data n hn).2
    have hre := hybridClassError_eq_discrepancy_re_of_coprime hq0_pos hmn_pos hr₀ hroot hmn_cop w hwr x
    have him : (classSmoothedDiscrepancy q₀ r₀ w x (m * n)).im = 0 := by
      unfold classSmoothedDiscrepancy classSmoothedCount
      rw [Complex.sub_im, Complex.im_tsum (classSmoothedCount_summable q₀ r₀ w hx0 (m * n))]
      have hz1 : (∑' n_1 : ℤ, (if (q₀ : ℤ) ∣ n_1 - (r₀ : ℤ) ∧ ((q₀ * (m * n) : ℕ) : ℤ) ∣ n_1 ^ 2 + 1
          then w ((n_1 : ℝ) / x) else 0).im) = 0 := by
        have hpt (n_1 : ℤ) : (if (q₀ : ℤ) ∣ n_1 - (r₀ : ℤ) ∧ ((q₀ * (m * n) : ℕ) : ℤ) ∣ n_1 ^ 2 + 1
            then w ((n_1 : ℝ) / x) else 0).im = 0 := by split_ifs <;> simp [hwr]
        exact (tsum_congr hpt).trans tsum_zero
      rw [hz1, zero_sub, neg_eq_zero]
      have hEq : (∫ t : ℝ, w t) = ((∫ t : ℝ, (w t).re : ℝ) : ℂ) := by
        have hfun : (fun t : ℝ => w t) = fun t => Complex.ofRealCLM (w t).re :=
          funext fun t => Complex.ext rfl (by simp [hwr t])
        rw [hfun]
        exact ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM
          (Complex.reCLM.integrable_comp (w.integrable))
      rw [hEq, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_im]
    have hC : (hybridClassError q₀ r₀ w x (m * n) : ℂ) = classSmoothedDiscrepancy q₀ r₀ w x (m * n) := by
      apply Complex.ext
      · simpa using hre
      · simp [him]
    rw [hC, classDiscrepancy_eq_reference_counts q₀ r₀ w x Y hY0 (m * n),
        class_typeii_reference_window_eq_physical w hws hx0 hXY]
  let z_main := ∑ m ∈ S', ∑ n ∈ T', a m * b n * classPhysicalRootCount q₀ r₀ P₀ G (m * n)
  let z_tail := ∑ m ∈ S', ∑ n ∈ T', a m * b n * (((x / Y : ℝ) : ℂ) * classSmoothedDiscrepancy q₀ r₀ w Y (m * n))
  have hSum_split :
      (∑ m ∈ S', ∑ n ∈ T', a m * b n * (hybridClassError q₀ r₀ w x (m * n) : ℂ)) = z_main + z_tail := by
    dsimp only [z_main, z_tail]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro m hm
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro n hn
    rw [hDiscSplit m hm n hn, mul_add]
  have hMain_bd : ‖z_main‖ ≤ C_main * x ^ (1 - ν / 8) := by
    have hS''_mem (m' : ℕ) (hm' : m' ∈ S'') : (m' : ℝ) ∈ Icc M' (2 * M') := by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hm'
      obtain ⟨h1, h2⟩ := hS'_mem m hm
      push_cast
      exact ⟨by dsimp [M']; nlinarith [hq0_Rpos], by dsimp [M']; nlinarith [hq0_Rpos]⟩
    have hMoment := hCover hM'0 hS''_mem (fun n hn => (hT'_data n hn).1) hTB b P₀ G
    have hWindow (c : ℝ) (hc : c ∈ Icc (3 / 4 : ℝ) (5 / 4)) :
        (typeIISmoothPhysicalMoment T' B ψ (c * M') b P₀ G).re ≤
          4 * D * x ^ (ν / 8) * (x + typeIIOffProfile x M N) := by
      have hcM'_ge1 : 1 ≤ c * M' := by
        have h1 : (3 / 4 : ℝ) * 2 ≤ c * (q₀ : ℝ) := by nlinarith [hc.1, hq0_Rge2]
        dsimp [M']; nlinarith [hM]
      have hcM'_le_x : c * M' ≤ x := by
        calc c * M' = c * (q₀ : ℝ) * M := by dsimp [M']; ring
          _ ≤ (5 / 4 : ℝ) * (q₀ : ℝ) * (2 * x) ^ (1 - ν) := by gcongr; exact hc.2
          _ ≤ x := hMx_big
      have hVK : Y ≤ (16 * x ^ (ν / 16)) * (c * M') * N := by
        dsimp [Y]
        have : 2 ≤ 16 * c := by linarith [hc.1]
        have hnn : 0 ≤ M' * N * x ^ (ν / 16) := by positivity
        nlinarith
      have hVN : Y ≤ (c * M') * N ^ 2 := by
        have hN_step : (8 / 3 : ℝ) * x ^ (ν / 16) ≤ N := hN_big.trans hN_ge_pow
        have h1 : 2 * x ^ (ν / 16) ≤ c * N := by
          have : (2 : ℝ) ≤ (3 / 4 : ℝ) * (8 / 3 : ℝ) := by norm_num
          nlinarith [hc.1, hN_step, Real.rpow_pos_of_pos hx0 (ν / 16)]
        dsimp [Y]
        have hnn : 0 ≤ M' * N := by positivity
        calc 2 * M' * N * x ^ (ν / 16) = (M' * N) * (2 * x ^ (ν / 16)) := by ring
          _ ≤ (M' * N) * (c * N) := mul_le_mul_of_nonneg_left h1 hnn
          _ = (c * M') * N ^ 2 := by ring
      have h1 := hR_ev hcM'_ge1 hN hNx hcM'_le_x hXY hYx3 hVK hVN T' B b hT'_mem hb' hx0 hXY
      have hcq : 1 / 2 ≤ c * (q₀ : ℝ) := by nlinarith [hc.1, hq0_Rge2]
      have h2 := typeii_off_profile_rescale hx0 hM0 hN0 hcq
      have h3 : typeIIOffProfile x (c * M') N = typeIIOffProfile x ((c * (q₀ : ℝ)) * M) N := by
        dsimp [M']; rw [mul_assoc]
      rw [h3] at h1
      refine h1.trans ?_
      calc _ ≤ D * x ^ (ν / 8) * (x + 4 * typeIIOffProfile x M N) :=
            mul_le_mul_of_nonneg_left (add_le_add (le_refl x) h2) (by positivity)
        _ ≤ _ := by nlinarith only [mul_nonneg (mul_nonneg hD (Real.rpow_nonneg hx0.le (ν / 8))) hx0.le]
    have hR : (typeIIPhysicalSecondMoment S'' T' b P₀ G).re ≤
        K * x ^ (ν / 8) * (x + typeIIOffProfile x M N) := hMoment.trans
      ((mul_le_mul_of_nonneg_left (add_le_add (hWindow (3 / 4) (by norm_num))
        (hWindow (5 / 4) (by norm_num))) hA.le).trans_eq (by unfold K; ring))
    obtain ⟨hR₀, hCS⟩ := class_typeii_actual_root_second_moment hq0_pos hroot S' T' hS'_data hT'_data B hTB a b P₀ G
    have hL := hL_ev hN hNM hMx S' T' a hS'_mem hT'_mem ha'
    have hC₀ := typeii_power_from_positive_moments hx0 hM0 hN0 hC (by unfold K; positivity) hR₀ z_main hCS hL hR
    have hDouble := typeii_moment_profile_at_double hx0 hM0 hN0
    have hPow : x ^ (ν / 8) ≤ (2 * x) ^ (ν / 8) :=
      Real.rpow_le_rpow hx0.le (by linarith) (by positivity)
    have hProfile := typeII_source_profile_with_reference_loss h2x1 hM0 hN hNM hν hU hαl hβu
    have hZ : ‖z_main‖ ≤ U * (1 + (2 : ℝ) ^ (1 / 4 : ℝ)) * (2 * x) ^ (1 - ν / 8) := by
      refine hC₀.trans ?_
      refine (mul_le_mul_of_nonneg_left hDouble (mul_nonneg hU (Real.rpow_nonneg hx0.le (ν / 8)))).trans ?_
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow hU) (by positivity)).trans hProfile
    have hXpow : (2 * x) ^ (1 - ν / 8) ≤ 2 * x ^ (1 - ν / 8) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx0.le]
      have hTwo : (2 : ℝ) ^ (1 - ν / 8) ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hν])).trans_eq (Real.rpow_one 2)
      exact mul_le_mul_of_nonneg_right hTwo (Real.rpow_nonneg hx0.le _)
    exact hZ.trans ((mul_le_mul_of_nonneg_left hXpow (by positivity)).trans_eq (by dsimp [C_main]; ring))
  have hTail_bd : ‖z_tail‖ ≤ 128 * Kdiv ^ 2 * B_pois * (2 : ℝ) ^ (A_pois + 1) * x ^ (1 - ν / 8) := by
    have hxY1 : x / Y ≤ 1 := (div_le_one hY0).mpr hXY
    have hS'_card : (S'.card : ℝ) ≤ 2 * x := by
      have hsub : S' ⊆ Finset.Icc 1 ⌊2 * x⌋₊ := by
        intro m hm
        obtain ⟨h1, h2⟩ := hS'_mem m hm
        exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hM0.trans h1, Nat.le_floor (h2.trans (by linarith))⟩
      have h1 : S'.card ≤ ⌊2 * x⌋₊ := (Finset.card_le_card hsub).trans_eq (by rw [Nat.card_Icc]; omega)
      exact (by exact_mod_cast h1 : (S'.card : ℝ) ≤ (⌊2 * x⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
    have hT'_card : (T'.card : ℝ) ≤ 2 * x := by
      have hsub : T' ⊆ Finset.Icc 1 ⌊2 * x⌋₊ := by
        intro n hn
        exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (hT'_data n hn).1.ne_zero,
          Nat.le_floor ((hT'_mem n hn).2.trans (by linarith))⟩
      have h1 : T'.card ≤ ⌊2 * x⌋₊ := (Finset.card_le_card hsub).trans_eq (by rw [Nat.card_Icc]; omega)
      exact (by exact_mod_cast h1 : (T'.card : ℝ) ≤ (⌊2 * x⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
    have hterm (m : ℕ) (hm : m ∈ S') (n : ℕ) (hn : n ∈ T') :
        ‖a m * b n * (((x / Y : ℝ) : ℂ) * classSmoothedDiscrepancy q₀ r₀ w Y (m * n))‖ ≤
          32 * Kdiv ^ 2 * B_pois * (2 : ℝ) ^ (A_pois + 1) * x ^ (-4 : ℝ) := by
      have hm_pos : 0 < m := (hS'_data m hm).1
      have hn_pos : 0 < n := Nat.pos_of_ne_zero (hT'_data n hn).1.ne_zero
      have hmn_pos : 0 < m * n := Nat.mul_pos hm_pos hn_pos
      have hm_le : (m : ℝ) ≤ 2 * x := (hS'_mem m hm).2.trans (by linarith)
      have ha_bd : ‖a m‖ ≤ 2 * Kdiv ^ 2 * x ^ (1 / 2 : ℝ) := by
        have hd_bd : (m.divisors.card : ℝ) ≤ Kdiv * (2 * x) ^ (1 / 4 : ℝ) :=
          (hDiv m hm_pos).trans
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hm_le (by norm_num)) hKdiv.le)
        calc ‖a m‖ ≤ (m.divisors.card : ℝ) ^ 2 := ha' m hm
          _ ≤ (Kdiv * (2 * x) ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hd_bd 2
          _ = Kdiv ^ 2 * (2 * x) ^ (1 / 2 : ℝ) := by
              rw [mul_pow, ← Real.rpow_mul_natCast (by positivity)]; congr 2; norm_num
          _ = Kdiv ^ 2 * ((2 : ℝ) ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ)) := by rw [Real.mul_rpow (by norm_num) hx0.le]
          _ ≤ Kdiv ^ 2 * (2 * x ^ (1 / 2 : ℝ)) := by
              have h2h : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 :=
                (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq (Real.rpow_one 2)
              gcongr
          _ = 2 * Kdiv ^ 2 * x ^ (1 / 2 : ℝ) := by ring
      have hqmn_le : ((q₀ * (m * n) : ℕ) : ℝ) ≤ 4 * M' * N := by
        have h1 : (m : ℝ) ≤ 2 * M := (hS'_mem m hm).2
        have h2 : (n : ℝ) ≤ 2 * N := (hT'_mem n hn).2
        push_cast; dsimp [M']
        calc (q₀ : ℝ) * ((m : ℝ) * (n : ℝ)) ≤ (q₀ : ℝ) * ((2 * M) * (2 * N)) := by gcongr
          _ = 4 * ((q₀ : ℝ) * M) * N := by ring
      have hbr_le : ((branchRoots q₀ r₀ (m * n)).card : ℝ) ≤ 4 * x ^ (3 : ℕ) := by
        have h1 : (branchRoots q₀ r₀ (m * n)).card ≤ q₀ * (m * n) := by
          simpa [Fintype.card_fin] using Finset.card_le_univ (branchRoots q₀ r₀ (m * n))
        have h4MN : 4 * M' * N ≤ 2 * Y := by
          dsimp [Y]
          have : (1 : ℝ) ≤ x ^ (ν / 16) := Real.one_le_rpow hx1 (by positivity)
          nlinarith [mul_pos hM'0 hN0]
        calc ((branchRoots q₀ r₀ (m * n)).card : ℝ) ≤ ((q₀ * (m * n) : ℕ) : ℝ) := by exact_mod_cast h1
          _ ≤ 4 * M' * N := hqmn_le
          _ ≤ 2 * Y := h4MN
          _ ≤ 2 * x ^ (3 : ℕ) := by gcongr
          _ ≤ 4 * x ^ (3 : ℕ) := by linarith [pow_pos hx0 3]
      have hrat : ((q₀ * (m * n) : ℕ) : ℝ) / Y ≤ 2 * x ^ (-τ) := by
        calc ((q₀ * (m * n) : ℕ) : ℝ) / Y ≤ (4 * M' * N) / Y := div_le_div_of_nonneg_right hqmn_le hY0.le
          _ = 2 * x ^ (-τ) := by
              dsimp [Y, τ]
              rw [Real.rpow_neg hx0.le]
              field_simp [hM'0.ne', hN0.ne', (Real.rpow_pos_of_pos hx0 (ν / 16)).ne']
              ring
      have hpow_le : (((q₀ * (m * n) : ℕ) : ℝ) / Y) ^ (A_pois + 1) ≤ (2 : ℝ) ^ (A_pois + 1) * x ^ (-12 : ℝ) := by
        calc _ ≤ (2 * x ^ (-τ)) ^ (A_pois + 1) := pow_le_pow_left₀ (by positivity) hrat _
          _ = (2 : ℝ) ^ (A_pois + 1) * x ^ (-(τ * ((A_pois + 1 : ℕ) : ℝ))) := by
              rw [mul_pow, ← Real.rpow_mul_natCast hx0.le]; congr 2; ring
          _ ≤ (2 : ℝ) ^ (A_pois + 1) * x ^ (-12 : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hA_pois']))
                (by positivity)
      have hdisc := classSmoothedDiscrepancy_short_le hq0_pos hmn_pos hr₀ w A_pois hY0
      have hdisc_le : ‖classSmoothedDiscrepancy q₀ r₀ w Y (m * n)‖ ≤
          4 * B_pois * (2 : ℝ) ^ (A_pois + 1) * x ^ (-9 : ℝ) := by
        calc _ ≤ B_pois * (4 * x ^ (3 : ℕ)) * ((2 : ℝ) ^ (A_pois + 1) * x ^ (-12 : ℝ)) :=
              hdisc.trans (mul_le_mul (mul_le_mul_of_nonneg_left hbr_le hB_pois) hpow_le
                (by positivity) (by positivity))
          _ = 4 * B_pois * (2 : ℝ) ^ (A_pois + 1) * (x ^ ((3 : ℕ) : ℝ) * x ^ (-12 : ℝ)) := by
              rw [Real.rpow_natCast]; ring
          _ = 4 * B_pois * (2 : ℝ) ^ (A_pois + 1) * x ^ (-9 : ℝ) := by
              rw [← Real.rpow_add hx0]; norm_num
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hx0.le hY0.le)]
      calc ‖a m‖ * ‖b n‖ * (x / Y * ‖classSmoothedDiscrepancy q₀ r₀ w Y (m * n)‖)
          ≤ (2 * Kdiv ^ 2 * x ^ (1 / 2 : ℝ)) * 1 * (1 * (4 * B_pois * (2 : ℝ) ^ (A_pois + 1) * x ^ (-9 : ℝ))) := by
            gcongr; exact hb' n hn
        _ = 8 * Kdiv ^ 2 * B_pois * (2 : ℝ) ^ (A_pois + 1) * (x ^ (1 / 2 : ℝ) * x ^ (-9 : ℝ)) := by ring
        _ = 8 * Kdiv ^ 2 * B_pois * (2 : ℝ) ^ (A_pois + 1) * x ^ (-17 / 2 : ℝ) := by
            rw [← Real.rpow_add hx0]; norm_num
        _ ≤ 32 * Kdiv ^ 2 * B_pois * (2 : ℝ) ^ (A_pois + 1) * x ^ (-4 : ℝ) := by
            have h1 : x ^ (-17 / 2 : ℝ) ≤ x ^ (-4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
            have hnn : 0 ≤ Kdiv ^ 2 * B_pois * (2 : ℝ) ^ (A_pois + 1) := by positivity
            nlinarith [Real.rpow_pos_of_pos hx0 (-4 : ℝ)]
    calc ‖z_tail‖ ≤ ∑ m ∈ S', ∑ n ∈ T',
            ‖a m * b n * (((x / Y : ℝ) : ℂ) * classSmoothedDiscrepancy q₀ r₀ w Y (m * n))‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => norm_sum_le _ _)
      _ ≤ ∑ _m ∈ S', ∑ _n ∈ T', (32 * Kdiv ^ 2 * B_pois * (2 : ℝ) ^ (A_pois + 1) * x ^ (-4 : ℝ)) :=
          Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => hterm m hm n hn
      _ = (S'.card : ℝ) * ((T'.card : ℝ) * (32 * Kdiv ^ 2 * B_pois * (2 : ℝ) ^ (A_pois + 1) * x ^ (-4 : ℝ))) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * x) * ((2 * x) * (32 * Kdiv ^ 2 * B_pois * (2 : ℝ) ^ (A_pois + 1) * x ^ (-4 : ℝ))) := by
          have hc_nn : 0 ≤ 32 * Kdiv ^ 2 * B_pois * (2 : ℝ) ^ (A_pois + 1) * x ^ (-4 : ℝ) :=
            mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg Kdiv)) hB_pois)
              (pow_nonneg (by norm_num) _)) (Real.rpow_nonneg hx0.le _)
          exact mul_le_mul hS'_card
            (mul_le_mul hT'_card le_rfl hc_nn (by linarith))
            (mul_nonneg (Nat.cast_nonneg _) hc_nn) (by linarith)
      _ = 128 * Kdiv ^ 2 * B_pois * (2 : ℝ) ^ (A_pois + 1) * (x ^ ((2 : ℕ) : ℝ) * x ^ (-4 : ℝ)) := by
          rw [Real.rpow_natCast]; ring
      _ = 128 * Kdiv ^ 2 * B_pois * (2 : ℝ) ^ (A_pois + 1) * x ^ (-2 : ℝ) := by
          rw [← Real.rpow_add hx0]; norm_num
      _ ≤ 128 * Kdiv ^ 2 * B_pois * (2 : ℝ) ^ (A_pois + 1) * x ^ (1 - ν / 8) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hν'])) (by positivity)
  rw [hSum_split]
  calc ‖z_main + z_tail‖ ≤ ‖z_main‖ + ‖z_tail‖ := norm_add_le _ _
    _ ≤ (C_main + 128 * Kdiv ^ 2 * B_pois * (2 : ℝ) ^ (A_pois + 1)) * x ^ (1 - ν / 8) :=
        (add_le_add hMain_bd hTail_bd).trans_eq (by ring)
    _ = ((C_main + 128 * Kdiv ^ 2 * B_pois * (2 : ℝ) ^ (A_pois + 1)) * x ^ (-(ν / 16))) *
          x ^ (1 - ν / 16) := by
        have heq : x ^ (1 - ν / 8) = x ^ (-(ν / 16)) * x ^ (1 - ν / 16) := by
          rw [← Real.rpow_add hx0]; congr 1; ring
        rw [heq]; ring
    _ ≤ 1 * x ^ (1 - ν / 16) := mul_le_mul_of_nonneg_right hK_step (Real.rpow_nonneg hx0.le _)
    _ = x ^ (1 - ν / 16) := one_mul _

end Conjectures.QuadraticPrimes.RedASquarefreeTypeII
end

section

open scoped BigOperators Classical SchwartzMap Topology
open Finset Filter Set MeasureTheory
open Conjectures.QuadraticPrimes.LpfBaselineAux
open Conjectures.QuadraticPrimes.LpfBaselineRootPhases
open Conjectures.QuadraticPrimes.LpfBaselineDensity
open Conjectures.QuadraticPrimes.RedAForcedClass
open Conjectures.QuadraticPrimes.RedAForcedSieve
open Conjectures.QuadraticPrimes.RedASquarefreeMod
open Conjectures.QuadraticPrimes.RedASquarefreeTypeI
open Conjectures.QuadraticPrimes.RedASquarefreeTypeII

namespace Conjectures.QuadraticPrimes.RedASquarefreeSieve

noncomputable def sfCount (y₀ : ℕ) (x : ℝ) (k : ℕ) : ℝ :=
  if 0 < x then
    if k.Coprime (sfMod y₀) then
      (sfAlpha y₀)⁻¹ *
        ∑' n : ℤ, if goodInt y₀ n ∧ (k : ℤ) ∣ n ^ 2 + 1 then (fixedWindow ((n : ℝ) / x)).re else 0
    else fixedIntegral * x * (rho k : ℝ) / (k : ℝ)
  else 0

theorem sfCount_summable (y₀ : ℕ) {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Summable (fun n : ℤ =>
      if goodInt y₀ n ∧ (k : ℤ) ∣ n ^ 2 + 1 then (fixedWindow ((n : ℝ) / x)).re else 0) := by
  have hsum : Summable (fun n : ℤ => ‖fixedWindow ((n : ℝ) / x)‖) := by
    simpa only [rescale_apply, div_eq_mul_inv, mul_comm] using
      schwartz_int_norm_summable (rescale fixedWindow x⁻¹ (inv_ne_zero hx.ne'))
  apply Summable.of_norm
  refine hsum.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  split_ifs
  · rw [Real.norm_eq_abs]
    exact Complex.abs_re_le_norm _
  · simp [norm_nonneg]

theorem sfCount_nonneg (y₀ : ℕ) (x : ℝ) (k : ℕ) : 0 ≤ sfCount y₀ x k := by
  unfold sfCount
  split_ifs with hx hcop
  · apply mul_nonneg (inv_nonneg.mpr (sfAlpha_pos y₀).le)
    refine tsum_nonneg fun n => ?_
    split_ifs
    · exact (fixedWindow_re_mem_unit _).1
    · exact le_rfl
  · have hI : 0 ≤ fixedIntegral := fixedIntegral_pos.le
    positivity
  · exact le_rfl

theorem sfCount_vanish (y₀ : ℕ) (x : ℝ) {u p : ℕ}
    (hp : p.Prime) (hdu : p ∣ u) (hZero : rootSievePrimeDensity p = 0) :
    sfCount y₀ x u = 0 := by
  have hρp0 : rho p = 0 := by
    unfold rootSievePrimeDensity at hZero
    have hpR : (p : ℝ) + 1 ≠ 0 := by positivity
    have h1 : (rho p : ℝ) = 0 := (div_eq_zero_iff.mp hZero).resolve_right hpR
    exact_mod_cast h1
  unfold sfCount
  split_ifs with hx hcop
  · suffices hts : (∑' n : ℤ,
        if goodInt y₀ n ∧ (u : ℤ) ∣ n ^ 2 + 1 then (fixedWindow ((n : ℝ) / x)).re else 0) = 0 by
      rw [hts, mul_zero]
    have hz (n : ℤ) :
        (if goodInt y₀ n ∧ (u : ℤ) ∣ n ^ 2 + 1 then (fixedWindow ((n : ℝ) / x)).re else 0) = 0 := by
      rw [ite_eq_right]
      rintro ⟨_, hdvd⟩
      have hp_dvd : (p : ℤ) ∣ n ^ 2 + 1 :=
        (by exact_mod_cast hdu : (p : ℤ) ∣ (u : ℤ)).trans hdvd
      have hpos : 0 < rho p := by
        have : NeZero p := ⟨hp.pos.ne'⟩
        have hz' : ((n : ZMod p) ^ 2 + 1) = 0 := by
          have := (ZMod.intCast_zmod_eq_zero_iff_dvd (n ^ 2 + 1) p).mpr hp_dvd
          simpa using this
        have hcard := Fintype.card_pos_iff.mpr (⟨⟨(n : ZMod p), hz'⟩⟩ : Nonempty (QuadraticRootResidue p))
        rwa [quadraticRootResidue_card] at hcard
      omega
    exact (tsum_congr hz).trans tsum_zero
  · rcases Nat.eq_zero_or_pos u with rfl | hu
    · simp
    · have hρu0 : rho u = 0 := by
        by_contra hne
        have : 0 < rho p := by
          have hpos := Nat.pos_of_ne_zero hne
          rw [rho_eq_card] at hpos
          obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
          have ha_dvd : u ∣ a ^ 2 + 1 := (Finset.mem_filter.mp ha).2
          exact rho_pos_of_quadratic_multiple hp.pos (hdu.trans ha_dvd)
        omega
      rw [hρu0]; simp
  · rfl

def sfFam (y₀ : ℕ) : AbsCountFamily where
  val := sfCount y₀
  mass := fixedIntegral
  nonneg := sfCount_nonneg y₀
  vanish := fun x _ _ hp hd hZ => sfCount_vanish y₀ x hp hd hZ

theorem sfCount_eq_sum_class {y₀ k : ℕ} {x : ℝ} (hx : 0 < x) (hcop : k.Coprime (sfMod y₀)) :
    sfCount y₀ x k =
      (sfAlpha y₀)⁻¹ * ∑ idx ∈ sfIndexSet y₀,
        sfTermSign idx * (classSmoothedCount (sfTermMod idx) (sfTermRes idx) fixedWindow x k).re := by
  unfold sfCount
  rw [ite_eq_left hx, ite_eq_left hcop]
  congr 1
  have hterm_summable (idx : SfIdx) (hidx : idx ∈ sfIndexSet y₀) :
      Summable (fun n : ℤ => sfTermSign idx *
        (if (sfTermMod idx : ℤ) ∣ n - (sfTermRes idx : ℤ) ∧
            ((sfTermMod idx * k : ℕ) : ℤ) ∣ n ^ 2 + 1
          then (fixedWindow ((n : ℝ) / x)).re else 0)) := by
    have hs := Complex.reCLM.summable (classSmoothedCount_summable (sfTermMod idx) (sfTermRes idx) fixedWindow hx k)
    have hEq : (fun n : ℤ => sfTermSign idx *
        (if (sfTermMod idx : ℤ) ∣ n - (sfTermRes idx : ℤ) ∧
            ((sfTermMod idx * k : ℕ) : ℤ) ∣ n ^ 2 + 1
          then (fixedWindow ((n : ℝ) / x)).re else 0)) =
        fun n : ℤ => sfTermSign idx * Complex.reCLM
          (if (sfTermMod idx : ℤ) ∣ n - (sfTermRes idx : ℤ) ∧
              ((sfTermMod idx * k : ℕ) : ℤ) ∣ n ^ 2 + 1
            then fixedWindow ((n : ℝ) / x) else 0) := by
      funext n; split_ifs <;> simp
    rw [hEq]
    exact hs.mul_left (sfTermSign idx)
  have hpt (n : ℤ) :
      (if goodInt y₀ n ∧ (k : ℤ) ∣ n ^ 2 + 1 then (fixedWindow ((n : ℝ) / x)).re else 0) =
        ∑ idx ∈ sfIndexSet y₀, sfTermSign idx *
          (if (sfTermMod idx : ℤ) ∣ n - (sfTermRes idx : ℤ) ∧
              ((sfTermMod idx * k : ℕ) : ℤ) ∣ n ^ 2 + 1
            then (fixedWindow ((n : ℝ) / x)).re else 0) := by
    have h1 : (if goodInt y₀ n ∧ (k : ℤ) ∣ n ^ 2 + 1 then (fixedWindow ((n : ℝ) / x)).re else 0) =
        (if goodInt y₀ n then (1 : ℝ) else 0) *
          (if (k : ℤ) ∣ n ^ 2 + 1 then (fixedWindow ((n : ℝ) / x)).re else 0) := by
      by_cases hg : goodInt y₀ n <;> by_cases hk : (k : ℤ) ∣ n ^ 2 + 1 <;> simp [hg, hk]
    rw [h1, goodInt_indicator_eq y₀ n, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro idx hidx
    have hprops := sfTerm_props hidx
    have hcop_q : k.Coprime (sfTermMod idx) := sfTerm_coprime_of_coprime_sfMod hidx hcop
    have hiff : ((sfTermMod idx : ℤ) ∣ n - (sfTermRes idx : ℤ) ∧ (k : ℤ) ∣ n ^ 2 + 1) ↔
        ((sfTermMod idx : ℤ) ∣ n - (sfTermRes idx : ℤ) ∧
          ((sfTermMod idx * k : ℕ) : ℤ) ∣ n ^ 2 + 1) := by
      constructor
      · rintro ⟨hmod, hkd⟩
        refine ⟨hmod, ?_⟩
        have hq_sq : (sfTermMod idx : ℤ) ∣ (n ^ 2 + 1) - ((sfTermRes idx : ℤ) ^ 2 + 1) := by
          have hfac : (n ^ 2 + 1) - ((sfTermRes idx : ℤ) ^ 2 + 1) =
              (n - (sfTermRes idx : ℤ)) * (n + (sfTermRes idx : ℤ)) := by ring
          rw [hfac]
          exact dvd_mul_of_dvd_left hmod _
        have hq_root : (sfTermMod idx : ℤ) ∣ (sfTermRes idx : ℤ) ^ 2 + 1 := by
          exact_mod_cast hprops.2.2.1
        have hq_n : (sfTermMod idx : ℤ) ∣ n ^ 2 + 1 := by
          have heq : n ^ 2 + 1 = ((sfTermRes idx : ℤ) ^ 2 + 1) +
              ((n ^ 2 + 1) - ((sfTermRes idx : ℤ) ^ 2 + 1)) := by ring
          rw [heq]
          exact dvd_add hq_root hq_sq
        exact int_coprime_mul_dvd hcop_q.symm hq_n hkd
      · rintro ⟨hmod, hqkd⟩
        refine ⟨hmod, ?_⟩
        exact (by exact_mod_cast dvd_mul_left k (sfTermMod idx) :
          (k : ℤ) ∣ ((sfTermMod idx * k : ℕ) : ℤ)).trans hqkd
    by_cases hA : (sfTermMod idx : ℤ) ∣ n - (sfTermRes idx : ℤ)
    · by_cases hB : (k : ℤ) ∣ n ^ 2 + 1
      · have hC := (hiff.mp ⟨hA, hB⟩).2
        simp only [hA, hB, hC, and_self, ite_true, mul_one]
      · have hC : ¬ (((sfTermMod idx * k : ℕ) : ℤ) ∣ n ^ 2 + 1) :=
          fun h => hB (hiff.mpr ⟨hA, h⟩).2
        simp only [hA, hB, hC, and_false, ite_true, ite_false, mul_zero]
    · simp only [hA, false_and, ite_false, mul_zero, zero_mul]
  rw [tsum_congr hpt, Summable.tsum_finsetSum hterm_summable]
  apply Finset.sum_congr rfl
  intro idx _
  rw [tsum_mul_left]
  congr 1
  rw [classSmoothedCount, Complex.re_tsum (classSmoothedCount_summable (sfTermMod idx) (sfTermRes idx) fixedWindow hx k)]
  apply tsum_congr
  intro n
  split_ifs <;> simp

theorem sfError_eq_zero_of_not_coprime {y₀ k : ℕ} {x : ℝ} (hx : 0 < x) (hncop : ¬ k.Coprime (sfMod y₀)) :
    abs_realRootWindowError (sfFam y₀) x ((sfFam y₀).mass * x) k = 0 := by
  unfold abs_realRootWindowError sfFam sfCount
  dsimp only
  rw [ite_eq_left hx, ite_eq_right hncop, sub_self]

theorem sfError_eq_sum_hybrid {y₀ k : ℕ} {x : ℝ} (hx : 0 < x) (hcop : k.Coprime (sfMod y₀)) :
    abs_realRootWindowError (sfFam y₀) x ((sfFam y₀).mass * x) k =
      (sfAlpha y₀)⁻¹ * ∑ idx ∈ sfIndexSet y₀,
        sfTermSign idx * hybridClassError (sfTermMod idx) (sfTermRes idx) fixedWindow x k := by
  unfold abs_realRootWindowError sfFam
  dsimp only
  rw [sfCount_eq_sum_class hx hcop]
  have hmain : fixedIntegral * x * (rho k : ℝ) / (k : ℝ) =
      (sfAlpha y₀)⁻¹ * ∑ idx ∈ sfIndexSet y₀,
        sfTermSign idx * (classMainScale (sfTermMod idx) fixedWindow x * (rho k : ℝ) / (k : ℝ)) := by
    have hsum : (∑ idx ∈ sfIndexSet y₀,
          sfTermSign idx * (classMainScale (sfTermMod idx) fixedWindow x * (rho k : ℝ) / (k : ℝ))) =
        sfAlpha y₀ * (fixedIntegral * x * (rho k : ℝ) / (k : ℝ)) := by
      unfold sfAlpha classMainScale fixedIntegral
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro idx _
      ring
    rw [hsum, inv_mul_cancel_left₀ (sfAlpha_pos y₀).ne']
  rw [hmain, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro idx hidx
  have hcop_q : k.Coprime (sfTermMod idx) := sfTerm_coprime_of_coprime_sfMod hidx hcop
  unfold hybridClassError hybridClassCount
  rw [ite_eq_left hcop_q]
  ring

theorem sfError_eq_sum_discrepancy {y₀ k : ℕ} {x : ℝ} (hx : 0 < x) (hk : 0 < k)
    (hcop : k.Coprime (sfMod y₀)) :
    abs_realRootWindowError (sfFam y₀) x ((sfFam y₀).mass * x) k =
      (sfAlpha y₀)⁻¹ * ∑ idx ∈ sfIndexSet y₀,
        sfTermSign idx * (classSmoothedDiscrepancy (sfTermMod idx) (sfTermRes idx) fixedWindow x k).re := by
  rw [sfError_eq_sum_hybrid hx hcop]
  congr 1
  apply Finset.sum_congr rfl
  intro idx hidx
  have hp := sfTerm_props hidx
  have hcop_q := sfTerm_coprime_of_coprime_sfMod hidx hcop
  rw [hybridClassError_eq_discrepancy_re_of_coprime (by omega) hk hp.2.1 hp.2.2.1 hcop_q
    fixedWindow fixedWindow_im x]

theorem moebius_coprime_indicator {R k : ℕ} (hR : 0 < R) :
    (∑ g ∈ (Nat.gcd R k).divisors, (ArithmeticFunction.moebius g : ℝ)) =
      if k.Coprime R then (1 : ℝ) else 0 := by
  have hm0 : Nat.gcd R k ≠ 0 := by
    intro h0
    have := (Nat.gcd_eq_zero_iff.mp h0).1
    omega
  have hZ : (∑ g ∈ (Nat.gcd R k).divisors, (ArithmeticFunction.moebius g : ℤ)) =
      if Nat.gcd R k = 1 then 1 else 0 := by
    have hv := congrArg (fun f : ArithmeticFunction ℤ => f (Nat.gcd R k))
      ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply,
      Nat.sum_divisorsAntidiagonal (f := fun a b =>
        ArithmeticFunction.moebius a *
          (↑(ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) b)] at hv
    have hterm : (∑ g ∈ (Nat.gcd R k).divisors,
          ArithmeticFunction.moebius g *
            (↑(ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ)
              (Nat.gcd R k / g)) =
        ∑ g ∈ (Nat.gcd R k).divisors, (ArithmeticFunction.moebius g : ℤ) := by
      apply Finset.sum_congr rfl
      intro g hg
      have hq_ne : Nat.gcd R k / g ≠ 0 := by
        have hg_le : g ≤ Nat.gcd R k := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Nat.dvd_of_mem_divisors hg)
        exact (Nat.div_pos hg_le (Nat.pos_of_mem_divisors hg)).ne'
      simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hq_ne]
    rwa [hterm] at hv
  have hR' : ((∑ g ∈ (Nat.gcd R k).divisors, (ArithmeticFunction.moebius g : ℤ) : ℤ) : ℝ) =
      ((if Nat.gcd R k = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) := congrArg Int.cast hZ
  push_cast at hR'
  rw [hR']
  by_cases h : k.Coprime R
  · have h1 : Nat.gcd R k = 1 := by rw [Nat.gcd_comm]; exact h
    rw [ite_eq_left h, ite_eq_left h1]
  · have h1 : Nat.gcd R k ≠ 1 := by rw [Nat.gcd_comm]; exact h
    rw [ite_eq_right h, ite_eq_right h1]

set_option maxHeartbeats 1500000 in
theorem sf_typeI_power (y₀ : ℕ) {r ν : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2)
    (hν : 0 < ν) (hν' : ν ≤ 1 / 100) :
    ∀ᶠ x : ℝ in atTop, ∀ P : ℝ, x / (Real.log x) ^ 5 ≤ P → P ≤ x ^ (13231 / 10000 : ℝ) →
      abs_smoothRootTypeIDiscrepancy (sfFam y₀) x r P ((sfFam y₀).mass * x) ⌊x ^ (1 / 2 - ν)⌋₊ ≤
        x ^ (1 - ν / 16) := by
  let R := sfMod y₀
  have hR_pos : 0 < R := sfMod_pos y₀
  have hEach : ∀ᶠ x : ℝ in atTop, ∀ idx ∈ sfIndexSet y₀, ∀ g ∈ R.divisors,
      ∀ P : ℝ, x / (Real.log x) ^ 5 ≤ P → P ≤ x ^ (13231 / 10000 : ℝ) →
        ∑ d ∈ Finset.Ioc 0 ⌊x ^ (1 / 2 - ν)⌋₊,
          |∑ k ∈ (Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊).filter (fun k => g * d ∣ k),
            fsixWindowWeight r P k *
              (classSmoothedDiscrepancy (sfTermMod idx) (sfTermRes idx) fixedWindow x k).re| ≤
          x ^ (1 - ν / 8) := by
    rw [Filter.eventually_all_finset]
    intro idx hidx
    rw [Filter.eventually_all_finset]
    intro g hg
    have hp := sfTerm_props hidx
    exact fixed_class_typeI_for_divisor hp.1 hp.2.1 (Nat.pos_of_mem_divisors hg) hr hr₂ hν hν'
      fixedWindow (fixedWindow_support.trans Ioc_subset_Icc_self)
  let C_ti : ℝ := (sfAlpha y₀)⁻¹ * ((sfIndexSet y₀).card : ℝ) * (R.divisors.card : ℝ)
  filter_upwards [eventually_ge_atTop (10 : ℝ), hEach,
    (tendsto_rpow_atTop (show 0 < ν / 16 by positivity)).eventually_ge_atTop C_ti]
    with x hx10 hE hC_pow
  intro P hPl hPh
  have hx0 : 0 < x := by linarith
  let D := ⌊x ^ (1 / 2 - ν)⌋₊
  let Q := Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊
  have hQpos : ∀ k ∈ Q, 0 < k := fun k hk => Nat.zero_lt_of_lt (Finset.mem_Ioc.mp hk).1
  unfold abs_smoothRootTypeIDiscrepancy
  change (∑ d ∈ Finset.Ioc 0 D, |∑ k ∈ Q.filter (fun k => d ∣ k),
      fsixWindowWeight r P k * abs_realRootWindowError (sfFam y₀) x ((sfFam y₀).mass * x) k|) ≤ _
  have hdrop_d :
      (∑ d ∈ Finset.Ioc 0 D, |∑ k ∈ Q.filter (fun k => d ∣ k),
        fsixWindowWeight r P k * abs_realRootWindowError (sfFam y₀) x ((sfFam y₀).mass * x) k|) =
      ∑ d ∈ (Finset.Ioc 0 D).filter (fun d => d.Coprime R),
        |∑ k ∈ Q.filter (fun k => d ∣ k),
          fsixWindowWeight r P k * abs_realRootWindowError (sfFam y₀) x ((sfFam y₀).mass * x) k| := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d _
    by_cases hd : d.Coprime R
    · rw [ite_eq_left hd]
    · rw [ite_eq_right hd]
      have hz : (∑ k ∈ Q.filter (fun k => d ∣ k),
          fsixWindowWeight r P k * abs_realRootWindowError (sfFam y₀) x ((sfFam y₀).mass * x) k) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hncop : ¬ k.Coprime R := fun hkc => hd (hkc.coprime_dvd_left (Finset.mem_filter.mp hk).2)
        rw [sfError_eq_zero_of_not_coprime hx0 hncop, mul_zero]
      rw [hz, abs_zero]
  rw [hdrop_d]
  have hper_d (d : ℕ) (hd : d ∈ (Finset.Ioc 0 D).filter (fun d => d.Coprime R)) :
      (∑ k ∈ Q.filter (fun k => d ∣ k),
        fsixWindowWeight r P k * abs_realRootWindowError (sfFam y₀) x ((sfFam y₀).mass * x) k) =
      (sfAlpha y₀)⁻¹ * ∑ idx ∈ sfIndexSet y₀, sfTermSign idx *
        ∑ g ∈ R.divisors, (ArithmeticFunction.moebius g : ℝ) *
          ∑ k ∈ Q.filter (fun k => g * d ∣ k),
            fsixWindowWeight r P k *
              (classSmoothedDiscrepancy (sfTermMod idx) (sfTermRes idx) fixedWindow x k).re := by
    have hd_cop : d.Coprime R := (Finset.mem_filter.mp hd).2
    have hmoeb_idx (idx : SfIdx) :
        (∑ g ∈ R.divisors, (ArithmeticFunction.moebius g : ℝ) *
          ∑ k ∈ Q.filter (fun k => g * d ∣ k),
            fsixWindowWeight r P k *
              (classSmoothedDiscrepancy (sfTermMod idx) (sfTermRes idx) fixedWindow x k).re) =
        ∑ k ∈ Q.filter (fun k => d ∣ k),
          (if k.Coprime R then (1 : ℝ) else 0) *
            (fsixWindowWeight r P k *
              (classSmoothedDiscrepancy (sfTermMod idx) (sfTermRes idx) fixedWindow x k).re) := by
      have hinner (g : ℕ) (hg : g ∈ R.divisors) :
          (ArithmeticFunction.moebius g : ℝ) *
            (∑ k ∈ Q.filter (fun k => g * d ∣ k),
              fsixWindowWeight r P k *
                (classSmoothedDiscrepancy (sfTermMod idx) (sfTermRes idx) fixedWindow x k).re) =
          ∑ k ∈ Q.filter (fun k => d ∣ k),
            if g ∣ k then (ArithmeticFunction.moebius g : ℝ) *
              (fsixWindowWeight r P k *
                (classSmoothedDiscrepancy (sfTermMod idx) (sfTermRes idx) fixedWindow x k).re) else 0 := by
        have hgd_cop : g.Coprime d := (hd_cop.coprime_dvd_right (Nat.dvd_of_mem_divisors hg)).symm
        rw [Finset.mul_sum, ← Finset.sum_filter, Finset.filter_filter]
        have hset : Q.filter (fun k => g * d ∣ k) = Q.filter (fun k => d ∣ k ∧ g ∣ k) := by
          ext k
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hk, hgd⟩; exact ⟨hk, (dvd_mul_left d g).trans hgd, (dvd_mul_right g d).trans hgd⟩
          · rintro ⟨hk, hd', hg'⟩; exact ⟨hk, hgd_cop.mul_dvd_of_dvd_of_dvd hg' hd'⟩
        rw [hset]
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      have hsub : R.divisors.filter (fun g => g ∣ k) = (Nat.gcd R k).divisors := by
        ext g
        simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
        have hgcdnz : Nat.gcd R k ≠ 0 := by
          intro h0
          have := (Nat.gcd_eq_zero_iff.mp h0).1
          omega
        have hRne : R ≠ 0 := hR_pos.ne'
        tauto
      rw [← Finset.sum_filter, hsub, ← Finset.sum_mul, moebius_coprime_indicator hR_pos]
    simp_rw [hmoeb_idx]
    rw [Finset.mul_sum]
    have hswap :
        (∑ idx ∈ sfIndexSet y₀, (sfAlpha y₀)⁻¹ * (sfTermSign idx *
          ∑ k ∈ Q.filter (fun k => d ∣ k),
            (if k.Coprime R then (1 : ℝ) else 0) *
              (fsixWindowWeight r P k *
                (classSmoothedDiscrepancy (sfTermMod idx) (sfTermRes idx) fixedWindow x k).re))) =
        ∑ k ∈ Q.filter (fun k => d ∣ k),
          (if k.Coprime R then (1 : ℝ) else 0) * (fsixWindowWeight r P k *
            ((sfAlpha y₀)⁻¹ * ∑ idx ∈ sfIndexSet y₀, sfTermSign idx *
              (classSmoothedDiscrepancy (sfTermMod idx) (sfTermRes idx) fixedWindow x k).re)) := by
      have h1 : (∑ idx ∈ sfIndexSet y₀, (sfAlpha y₀)⁻¹ * (sfTermSign idx *
            ∑ k ∈ Q.filter (fun k => d ∣ k),
              (if k.Coprime R then (1 : ℝ) else 0) *
                (fsixWindowWeight r P k *
                  (classSmoothedDiscrepancy (sfTermMod idx) (sfTermRes idx) fixedWindow x k).re))) =
          ∑ idx ∈ sfIndexSet y₀, ∑ k ∈ Q.filter (fun k => d ∣ k),
            (if k.Coprime R then (1 : ℝ) else 0) * (fsixWindowWeight r P k *
              ((sfAlpha y₀)⁻¹ * (sfTermSign idx *
                (classSmoothedDiscrepancy (sfTermMod idx) (sfTermRes idx) fixedWindow x k).re))) := by
        apply Finset.sum_congr rfl; intro idx _
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _; ring
      rw [h1, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    rw [hswap]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hkc : k.Coprime R
    · rw [ite_eq_left hkc, one_mul, sfError_eq_sum_discrepancy hx0 (hQpos k (Finset.mem_filter.mp hk).1) hkc]
    · rw [ite_eq_right hkc, zero_mul, sfError_eq_zero_of_not_coprime hx0 hkc, mul_zero]
  have htri (d : ℕ) (hd : d ∈ (Finset.Ioc 0 D).filter (fun d => d.Coprime R)) :
      |∑ k ∈ Q.filter (fun k => d ∣ k),
        fsixWindowWeight r P k * abs_realRootWindowError (sfFam y₀) x ((sfFam y₀).mass * x) k| ≤
      (sfAlpha y₀)⁻¹ * ∑ idx ∈ sfIndexSet y₀, ∑ g ∈ R.divisors,
        |∑ k ∈ Q.filter (fun k => g * d ∣ k),
          fsixWindowWeight r P k *
            (classSmoothedDiscrepancy (sfTermMod idx) (sfTermRes idx) fixedWindow x k).re| := by
    rw [hper_d d hd, abs_mul, abs_of_pos (inv_pos.mpr (sfAlpha_pos y₀))]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (sfAlpha_pos y₀).le)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun idx hidx => ?_)
    rw [abs_mul, (sfTerm_props hidx).2.2.2.2, one_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g _ => ?_)
    rw [abs_mul]
    have hμ : |(ArithmeticFunction.moebius g : ℝ)| ≤ 1 := by
      have h1 : |ArithmeticFunction.moebius g| ≤ 1 := by
        change |(if Squarefree g then (-1 : ℤ) ^ ArithmeticFunction.cardFactors g else 0)| ≤ 1
        split_ifs <;> simp
      exact_mod_cast h1
    exact mul_le_of_le_one_left (abs_nonneg _) hμ
  calc (∑ d ∈ (Finset.Ioc 0 D).filter (fun d => d.Coprime R),
          |∑ k ∈ Q.filter (fun k => d ∣ k),
            fsixWindowWeight r P k * abs_realRootWindowError (sfFam y₀) x ((sfFam y₀).mass * x) k|)
      ≤ ∑ d ∈ (Finset.Ioc 0 D).filter (fun d => d.Coprime R),
          (sfAlpha y₀)⁻¹ * ∑ idx ∈ sfIndexSet y₀, ∑ g ∈ R.divisors,
            |∑ k ∈ Q.filter (fun k => g * d ∣ k),
              fsixWindowWeight r P k *
                (classSmoothedDiscrepancy (sfTermMod idx) (sfTermRes idx) fixedWindow x k).re| :=
        Finset.sum_le_sum htri
    _ = (sfAlpha y₀)⁻¹ * ∑ idx ∈ sfIndexSet y₀, ∑ g ∈ R.divisors,
          ∑ d ∈ (Finset.Ioc 0 D).filter (fun d => d.Coprime R),
            |∑ k ∈ Q.filter (fun k => g * d ∣ k),
              fsixWindowWeight r P k *
                (classSmoothedDiscrepancy (sfTermMod idx) (sfTermRes idx) fixedWindow x k).re| := by
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro idx _
        exact Finset.sum_comm
    _ ≤ (sfAlpha y₀)⁻¹ * ∑ idx ∈ sfIndexSet y₀, ∑ g ∈ R.divisors,
          ∑ d ∈ Finset.Ioc 0 D,
            |∑ k ∈ Q.filter (fun k => g * d ∣ k),
              fsixWindowWeight r P k *
                (classSmoothedDiscrepancy (sfTermMod idx) (sfTermRes idx) fixedWindow x k).re| := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (sfAlpha_pos y₀).le)
        refine Finset.sum_le_sum fun idx _ => Finset.sum_le_sum fun g _ => ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _
    _ ≤ (sfAlpha y₀)⁻¹ * ∑ _idx ∈ sfIndexSet y₀, ∑ _g ∈ R.divisors, x ^ (1 - ν / 8) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (sfAlpha_pos y₀).le)
        exact Finset.sum_le_sum fun idx hidx => Finset.sum_le_sum fun g hg => hE idx hidx g hg P hPl hPh
    _ = C_ti * x ^ (1 - ν / 8) := by
        simp only [Finset.sum_const, nsmul_eq_mul, C_ti]
        ring
    _ ≤ x ^ (ν / 16) * x ^ (1 - ν / 8) :=
        mul_le_mul_of_nonneg_right hC_pow (Real.rpow_nonneg hx0.le _)
    _ = x ^ (1 - ν / 16) := by
        rw [← Real.rpow_add hx0]; congr 1; ring

set_option maxHeartbeats 1200000 in
theorem sf_typeII_power (y₀ : ℕ) {ν : ℝ} (hν : 0 < ν) (hν' : ν ≤ 1 / 100) :
    ∀ᶠ x : ℝ in atTop,
      FundamentalSourceTypeII
        (fun k => (abs_realRootWindowError (sfFam y₀) x ((sfFam y₀).mass * x) k : ℂ))
        x ν 1 (x ^ (1 - ν / 32)) := by
  let R := sfMod y₀
  have hEach : ∀ᶠ x : ℝ in atTop, ∀ idx ∈ sfIndexSet y₀,
      FundamentalSourceTypeII
        (fun k => (hybridClassError (sfTermMod idx) (sfTermRes idx) fixedWindow x k : ℂ))
        x ν 1 (x ^ (1 - ν / 16)) := by
    rw [Filter.eventually_all_finset]
    intro idx hidx
    have hp := sfTerm_props hidx
    exact fixed_class_typeII hp.1 hp.2.1 hp.2.2.1 hν hν'
      fixedWindow fixedWindow_im (fixedWindow_support.trans Ioc_subset_Icc_self)
  let C_tii : ℝ := (sfAlpha y₀)⁻¹ * ((sfIndexSet y₀).card : ℝ)
  filter_upwards [eventually_ge_atTop (10 : ℝ), hEach,
    (tendsto_rpow_atTop (show 0 < ν / 32 by positivity)).eventually_ge_atTop C_tii]
    with x hx10 hE hC_pow
  intro M N hN hNM hMN α β hαl hβu S T hS hT c d hc hd
  have hx0 : 0 < x := by linarith
  let S' := S.filter (fun m => m.Coprime R)
  let T' := T.filter (fun n => n.Coprime R)
  have hS' : ∀ m ∈ S', (m : ℝ) ∈ Set.Ioc M (2 * M) := fun m hm => hS m (Finset.mem_filter.mp hm).1
  have hT' : ∀ n ∈ T', Squarefree n ∧ (n : ℝ) ∈ Set.Icc N (2 * N) :=
    fun n hn => hT n (Finset.mem_filter.mp hn).1
  have hc' : ∀ m ∈ S', ‖c m‖ ≤ 1 * (m.divisors.card : ℝ) ^ 2 :=
    fun m hm => hc m (Finset.mem_filter.mp hm).1
  have hd' : ∀ n ∈ T', ‖d n‖ ≤ 1 := fun n hn => hd n (Finset.mem_filter.mp hn).1
  have hDrop :
      (∑ m ∈ S, ∑ n ∈ T,
        c m * d n * (abs_realRootWindowError (sfFam y₀) x ((sfFam y₀).mass * x) (m * n) : ℂ)) =
      ∑ m ∈ S', ∑ n ∈ T',
        c m * d n * (abs_realRootWindowError (sfFam y₀) x ((sfFam y₀).mass * x) (m * n) : ℂ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m _
    by_cases hm : m.Coprime R
    · rw [ite_eq_left hm, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n _
      by_cases hn : n.Coprime R
      · rw [ite_eq_left hn]
      · rw [ite_eq_right hn]
        have hncop : ¬ (m * n).Coprime R := fun h => hn (h.coprime_dvd_left (dvd_mul_left n m))
        rw [sfError_eq_zero_of_not_coprime hx0 hncop, Complex.ofReal_zero, mul_zero]
    · rw [ite_eq_right hm]
      apply Finset.sum_eq_zero
      intro n _
      have hncop : ¬ (m * n).Coprime R := fun h => hm (h.coprime_dvd_left (dvd_mul_right m n))
      rw [sfError_eq_zero_of_not_coprime hx0 hncop, Complex.ofReal_zero, mul_zero]
  have hExpand :
      (∑ m ∈ S', ∑ n ∈ T',
        c m * d n * (abs_realRootWindowError (sfFam y₀) x ((sfFam y₀).mass * x) (m * n) : ℂ)) =
      ((sfAlpha y₀)⁻¹ : ℂ) * ∑ idx ∈ sfIndexSet y₀, (sfTermSign idx : ℂ) *
        (∑ m ∈ S', ∑ n ∈ T',
          c m * d n * (hybridClassError (sfTermMod idx) (sfTermRes idx) fixedWindow x (m * n) : ℂ)) := by
    have hpt (m : ℕ) (hm : m ∈ S') (n : ℕ) (hn : n ∈ T') :
        (abs_realRootWindowError (sfFam y₀) x ((sfFam y₀).mass * x) (m * n) : ℂ) =
          ((sfAlpha y₀)⁻¹ : ℂ) * ∑ idx ∈ sfIndexSet y₀, (sfTermSign idx : ℂ) *
            (hybridClassError (sfTermMod idx) (sfTermRes idx) fixedWindow x (m * n) : ℂ) := by
      have hcop_mn : (m * n).Coprime R :=
        (Finset.mem_filter.mp hm).2.mul_left (Finset.mem_filter.mp hn).2
      rw [sfError_eq_sum_hybrid hx0 hcop_mn]
      push_cast
      rfl
    calc (∑ m ∈ S', ∑ n ∈ T',
            c m * d n * (abs_realRootWindowError (sfFam y₀) x ((sfFam y₀).mass * x) (m * n) : ℂ))
        = ∑ m ∈ S', ∑ n ∈ T', ∑ idx ∈ sfIndexSet y₀,
            ((sfAlpha y₀)⁻¹ : ℂ) * ((sfTermSign idx : ℂ) *
              (c m * d n * (hybridClassError (sfTermMod idx) (sfTermRes idx) fixedWindow x (m * n) : ℂ))) := by
          apply Finset.sum_congr rfl; intro m hm
          apply Finset.sum_congr rfl; intro n hn
          rw [hpt m hm n hn, Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro idx _; ring
      _ = ∑ m ∈ S', ∑ idx ∈ sfIndexSet y₀, ∑ n ∈ T',
            ((sfAlpha y₀)⁻¹ : ℂ) * ((sfTermSign idx : ℂ) *
              (c m * d n * (hybridClassError (sfTermMod idx) (sfTermRes idx) fixedWindow x (m * n) : ℂ))) := by
          apply Finset.sum_congr rfl; intro m _
          exact Finset.sum_comm
      _ = ∑ idx ∈ sfIndexSet y₀, ∑ m ∈ S', ∑ n ∈ T',
            ((sfAlpha y₀)⁻¹ : ℂ) * ((sfTermSign idx : ℂ) *
              (c m * d n * (hybridClassError (sfTermMod idx) (sfTermRes idx) fixedWindow x (m * n) : ℂ))) :=
          Finset.sum_comm
      _ = ((sfAlpha y₀)⁻¹ : ℂ) * ∑ idx ∈ sfIndexSet y₀, (sfTermSign idx : ℂ) *
            (∑ m ∈ S', ∑ n ∈ T',
              c m * d n * (hybridClassError (sfTermMod idx) (sfTermRes idx) fixedWindow x (m * n) : ℂ)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro idx _
          rw [← mul_assoc, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro m _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro n _; ring
  rw [hDrop, hExpand, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (sfAlpha_pos y₀).le]
  calc (sfAlpha y₀)⁻¹ *
          ‖∑ idx ∈ sfIndexSet y₀, (sfTermSign idx : ℂ) *
            (∑ m ∈ S', ∑ n ∈ T',
              c m * d n * (hybridClassError (sfTermMod idx) (sfTermRes idx) fixedWindow x (m * n) : ℂ))‖
      ≤ (sfAlpha y₀)⁻¹ * ∑ idx ∈ sfIndexSet y₀,
          ‖(sfTermSign idx : ℂ) *
            (∑ m ∈ S', ∑ n ∈ T',
              c m * d n * (hybridClassError (sfTermMod idx) (sfTermRes idx) fixedWindow x (m * n) : ℂ))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (sfAlpha_pos y₀).le)
    _ ≤ (sfAlpha y₀)⁻¹ * ∑ _idx ∈ sfIndexSet y₀, x ^ (1 - ν / 16) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (sfAlpha_pos y₀).le)
        refine Finset.sum_le_sum fun idx hidx => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, (sfTerm_props hidx).2.2.2.2, one_mul]
        exact hE idx hidx M N hN hNM hMN hαl hβu S' T' hS' hT' c d hc' hd'
    _ = C_tii * x ^ (1 - ν / 16) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        dsimp only [C_tii]; ring
    _ ≤ x ^ (ν / 32) * x ^ (1 - ν / 16) :=
        mul_le_mul_of_nonneg_right hC_pow (Real.rpow_nonneg hx0.le _)
    _ = x ^ (1 - ν / 32) := by
        rw [← Real.rpow_add hx0]; congr 1; ring

theorem sf_three_bands_and_strip (y₀ : ℕ) :
    ∀ᶠ x : ℕ in atTop,
      let M := fixedIntegral * (x : ℝ) * Real.log (x : ℝ)
      let c := (x : ℝ) ^ (132301 / 100000 : ℝ)
      (∑ p ∈ (Finset.Ioc ⌊(x : ℝ) / (Real.log (x : ℝ)) ^ 4⌋₊ x).filter Nat.Prime,
        sfCount y₀ (x : ℝ) p * Real.log (p : ℝ)) ≤ (1 / 1000000) * M ∧
      absPrimeSum (sfFam y₀) x (fun p => (p : ℝ) ≤ c) ≤ (1 - 1 / 20000) * M := by
  let r : ℝ := 1001 / 1000
  let ν : ℝ := 1 / (10 : ℝ) ^ 20
  have hr : 1 < r := by norm_num [r]
  have hr₂ : r ^ 2 ≤ 2 := by norm_num [r]
  have hν : 0 < ν := by norm_num [ν]
  have hν' : ν ≤ 1 / (10 : ℝ) ^ 20 := le_rfl
  have hν100 : ν ≤ 1 / 100 := by norm_num [ν]
  have hd_pos : 0 < ν / 32 := by positivity
  have hSave : ∀ᶠ x : ℕ in atTop, (3170 : ℝ) / 100000 < endpointRecursiveBlockSaving r x :=
    recursive_grid_logarithmic_blocks_eventually_lower hr recursive_grid_sum_unscaled
  have hTI : ∀ᶠ x : ℝ in atTop, ∀ P : ℝ, x / (Real.log x) ^ 5 ≤ P → P ≤ x ^ (13231 / 10000 : ℝ) →
      abs_smoothRootTypeIDiscrepancy (sfFam y₀) x r P ((sfFam y₀).mass * x) ⌊x ^ (1 / 2 - ν)⌋₊ ≤
        x ^ (1 - ν / 32) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), sf_typeI_power y₀ hr hr₂ hν hν100] with x hx1 h1
    intro P hPl hPh
    exact (h1 P hPl hPh).trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hν]))
  have hTII := sf_typeII_power y₀ hν hν100
  exact abs_three_bands_and_strip_of_power (sfFam y₀) fixedIntegral_pos hr hr₂ hν hν' hd_pos
    hSave hTI hTII

end Conjectures.QuadraticPrimes.RedASquarefreeSieve
end

section

open scoped BigOperators Classical SchwartzMap
open Finset Filter Set MeasureTheory
open Conjectures.QuadraticPrimes.LpfBaselineAux
open Conjectures.QuadraticPrimes.LpfBaselineRootPhases
open Conjectures.QuadraticPrimes.LpfBaselineDensity
open Conjectures.QuadraticPrimes.RedAForcedClass
open Conjectures.QuadraticPrimes.RedAForcedSieve
open Conjectures.QuadraticPrimes.RedASquarefreeMod
open Conjectures.QuadraticPrimes.RedASquarefreeSieve
open GoldbachRoughFifth.AnalyticInput.WeightedTorusJets.Mertens

namespace Conjectures.QuadraticPrimes.RedASquarefreeChebyshev

noncomputable def sfWeight (y₀ x n : ℕ) : ℝ :=
  if goodInt y₀ (n : ℤ) then (sfAlpha y₀)⁻¹ * (fixedWindow ((n : ℝ) / (x : ℝ))).re else 0

theorem sfWeight_nonneg (y₀ x n : ℕ) : 0 ≤ sfWeight y₀ x n := by
  unfold sfWeight
  split_ifs
  · exact mul_nonneg (inv_nonneg.mpr (sfAlpha_pos y₀).le) (fixedWindow_re_mem_unit _).1
  · exact le_rfl

theorem sfWeight_le_two_class (y₀ x n : ℕ) :
    sfWeight y₀ x n ≤ ((sfAlpha y₀)⁻¹ / 2) *
      (if n % 2 = 0 then (2 : ℝ) * (fixedWindow ((n : ℝ) / (x : ℝ))).re else 0) := by
  unfold sfWeight
  split_ifs with hg h2
  · ring_nf; exact le_rfl
  · exfalso
    have he := Nat.even_iff.mp (goodInt_even hg)
    exact h2 he
  · exact mul_nonneg (by have := sfAlpha_pos y₀; positivity)
      (mul_nonneg (by norm_num) (fixedWindow_re_mem_unit _).1)
  · simp

theorem sfCount_eq_nat_block_sfWeight {y₀ x k : ℕ} (hx : 0 < x) (hcop : k.Coprime (sfMod y₀)) :
    sfCount y₀ (x : ℝ) k =
      ∑ n ∈ Finset.Ioc x (2 * x), if k ∣ n ^ 2 + 1 then sfWeight y₀ x n else 0 := by
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  unfold sfCount
  rw [ite_eq_left hxR, ite_eq_left hcop]
  let embed : ℕ ↪ ℤ := ⟨Int.ofNat, fun _ _ h => Int.ofNat.inj h⟩
  let block := (Finset.Ioc x (2 * x)).map embed
  rw [tsum_eq_sum (s := block)]
  · dsimp only [block]
    rw [Finset.sum_map, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    have hdiv : ((k : ℤ) ∣ (embed n) ^ 2 + 1) ↔ k ∣ n ^ 2 + 1 := by
      change ((k : ℤ) ∣ (n : ℤ) ^ 2 + 1) ↔ _
      exact_mod_cast (Iff.rfl : k ∣ n ^ 2 + 1 ↔ k ∣ n ^ 2 + 1)
    have hcast : ((embed n : ℤ) : ℝ) = (n : ℝ) := Int.cast_natCast n
    unfold sfWeight
    by_cases hg : goodInt y₀ (n : ℤ)
    · by_cases hk : k ∣ n ^ 2 + 1
      · have h1 : goodInt y₀ (embed n) ∧ (k : ℤ) ∣ (embed n) ^ 2 + 1 := ⟨hg, hdiv.mpr hk⟩
        simp [h1, hg, hk, hcast]
      · have h1 : ¬ (goodInt y₀ (embed n) ∧ (k : ℤ) ∣ (embed n) ^ 2 + 1) := fun h => hk (hdiv.mp h.2)
        simp [h1, hk]
    · have h1 : ¬ (goodInt y₀ (embed n) ∧ (k : ℤ) ∣ (embed n) ^ 2 + 1) := fun h => hg h.1
      simp [h1, hg]
  · intro n hn
    by_cases hcond : goodInt y₀ n ∧ (k : ℤ) ∣ n ^ 2 + 1
    · rw [ite_eq_left hcond]
      by_contra hre
      have hw : fixedWindow ((n : ℝ) / (x : ℝ)) ≠ 0 := fun h => hre (by rw [h, Complex.zero_re])
      obtain ⟨hlo, hhi⟩ := fixedWindow_support hw
      have hloR : (x : ℝ) < (n : ℝ) := by simpa only [one_mul] using (lt_div_iff₀ hxR).mp hlo
      have hhiR : (n : ℝ) ≤ 2 * (x : ℝ) := (div_le_iff₀ hxR).mp hhi
      have hloZ : (x : ℤ) < n := by exact_mod_cast hloR
      have hhiZ : n ≤ 2 * (x : ℤ) := by exact_mod_cast hhiR
      have hn0 : 0 ≤ n := (Int.natCast_nonneg _).trans hloZ.le
      have hnat : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn0
      have hloNat : x < n.toNat := by exact_mod_cast (show (x : ℤ) < (n.toNat : ℤ) by rwa [hnat])
      have hhiNat : n.toNat ≤ 2 * x := by
        exact_mod_cast (show (n.toNat : ℤ) ≤ 2 * (x : ℤ) by rwa [hnat])
      exact hn (Finset.mem_map.mpr ⟨n.toNat, Finset.mem_Ioc.mpr ⟨hloNat, hhiNat⟩, hnat⟩)
    · exact ite_eq_right hcond

theorem sfPrimeMass_eq_absPrimeSum {y₀ x : ℕ} (hx : 0 < x) (hRx : sfMod y₀ ≤ x) (keep : ℕ → Prop) :
    primeMass x (sfWeight y₀ x) keep = absPrimeSum (sfFam y₀) x keep := by
  let block := Finset.Ioc x (2 * x)
  let primes := primeModuli x keep
  have hpmod (p : ℕ) : p ∈ primes ↔ (x < p ∧ p ≤ (2 * x) ^ 2 + 1) ∧ (Nat.Prime p ∧ keep p) := by
    simp only [primes, primeModuli, Finset.mem_filter, Finset.mem_Ioc]
  have hset (n : ℕ) (hn : n ∈ block) :
      ((n ^ 2 + 1).primeFactors.filter (fun p => x < p ∧ keep p)) =
        primes.filter (fun p => p ∣ n ^ 2 + 1) := by
    ext p
    simp only [Finset.mem_filter, hpmod]
    constructor
    · rintro ⟨hpf, hpx, hkeep⟩
      obtain ⟨hp, hdvd, hnonzero⟩ := Nat.mem_primeFactors.mp hpf
      have hn2 := (Finset.mem_Ioc.mp hn).2
      have hpb := (Nat.le_of_dvd (Nat.pos_of_ne_zero hnonzero) hdvd).trans
        (Nat.add_le_add_right (Nat.pow_le_pow_left hn2 2) 1)
      exact ⟨⟨⟨hpx, hpb⟩, hp, hkeep⟩, hdvd⟩
    · rintro ⟨⟨⟨hpx, _⟩, hp, hkeep⟩, hdvd⟩
      exact ⟨Nat.mem_primeFactors.mpr ⟨hp, hdvd, by positivity⟩, hpx, hkeep⟩
  calc primeMass x (sfWeight y₀ x) keep
      = ∑ n ∈ block, ∑ p ∈ primes,
          (if p ∣ n ^ 2 + 1 then sfWeight y₀ x n else 0) * Real.log (p : ℝ) := by
        unfold primeMass
        apply Finset.sum_congr rfl
        intro n hn
        rw [hset n hn, Finset.sum_filter, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        by_cases hd : p ∣ n ^ 2 + 1 <;> simp [hd]
    _ = ∑ p ∈ primes, (∑ n ∈ block, if p ∣ n ^ 2 + 1 then sfWeight y₀ x n else 0) * Real.log (p : ℝ) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro p _; rw [Finset.sum_mul]
    _ = absPrimeSum (sfFam y₀) x keep := by
        unfold absPrimeSum sfFam
        dsimp only
        apply Finset.sum_congr rfl
        intro p hp
        obtain ⟨⟨hpx, _⟩, hpPrime, _⟩ := (hpmod p).mp hp
        have hRp : sfMod y₀ < p := hRx.trans_lt hpx
        have hcop : p.Coprime (sfMod y₀) :=
          hpPrime.coprime_iff_not_dvd.mpr fun hd => (Nat.le_of_dvd (sfMod_pos y₀) hd).not_gt hRp
        rw [sfCount_eq_nat_block_sfWeight hx hcop]

theorem sfWeight_total_near_main (y₀ : ℕ) :
    ∀ᶠ x : ℕ in atTop,
      |(∑ n ∈ Finset.Ioc x (2 * x), sfWeight y₀ x n) - fixedIntegral * (x : ℝ)| ≤ (x : ℝ) / 1000000 := by
  let Cpois := shortPoissonConstant fixedWindow 2
  have hCpois : 0 ≤ Cpois := shortPoissonConstant_nonneg fixedWindow 2
  let Q3 : ℝ := ∑ idx ∈ sfIndexSet y₀, (sfTermMod idx : ℝ) ^ 3
  let K : ℝ := (sfAlpha y₀)⁻¹ * Cpois * Q3
  have hlim : Tendsto (fun t : ℝ => K / t ^ 4) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 4 ≠ 0))
  filter_upwards [eventually_ge_atTop (4 : ℕ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (hlim.eventually_lt_const (show (0 : ℝ) < 1 / 1000000 by norm_num))] with x hx hsm
  have hxpos : 0 < x := by omega
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hxpos
  have hsum_eq : (∑ n ∈ Finset.Ioc x (2 * x), sfWeight y₀ x n) = sfCount y₀ (x : ℝ) 1 := by
    have h1 := sfCount_eq_nat_block_sfWeight (y₀ := y₀) hxpos (Nat.coprime_one_left (sfMod y₀))
    rw [h1]
    apply Finset.sum_congr rfl
    intro n _
    simp
  have herr_eq : sfCount y₀ (x : ℝ) 1 - fixedIntegral * (x : ℝ) =
      abs_realRootWindowError (sfFam y₀) (x : ℝ) ((sfFam y₀).mass * (x : ℝ)) 1 := by
    unfold abs_realRootWindowError sfFam
    dsimp only
    rw [rho_one, Nat.cast_one, mul_one, div_one]
  rw [hsum_eq, herr_eq,
      sfError_eq_sum_discrepancy hxR Nat.zero_lt_one (Nat.coprime_one_left (sfMod y₀)),
      abs_mul, abs_of_pos (inv_pos.mpr (sfAlpha_pos y₀))]
  have htri : |∑ idx ∈ sfIndexSet y₀, sfTermSign idx *
        (classSmoothedDiscrepancy (sfTermMod idx) (sfTermRes idx) fixedWindow (x : ℝ) 1).re| ≤
      Cpois * Q3 / (x : ℝ) ^ 3 := by
    calc _ ≤ ∑ idx ∈ sfIndexSet y₀,
              |sfTermSign idx *
                (classSmoothedDiscrepancy (sfTermMod idx) (sfTermRes idx) fixedWindow (x : ℝ) 1).re| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ idx ∈ sfIndexSet y₀, Cpois * ((sfTermMod idx : ℝ) / (x : ℝ)) ^ 3 := by
          apply Finset.sum_le_sum
          intro idx hidx
          have hp := sfTerm_props hidx
          rw [abs_mul, hp.2.2.2.2, one_mul]
          have hdisc := classSmoothedDiscrepancy_short_le (by omega : 0 < sfTermMod idx)
            Nat.zero_lt_one hp.2.1 fixedWindow 2 hxR
          have hcard1 := branchRoots_card_one (by omega : 0 < sfTermMod idx) hp.2.1 hp.2.2.1
          rw [hcard1, Nat.cast_one, mul_one, mul_one] at hdisc
          exact (Complex.abs_re_le_norm _).trans hdisc
      _ = Cpois * Q3 / (x : ℝ) ^ 3 := by
          unfold Q3
          rw [Finset.mul_sum, Finset.sum_div]
          apply Finset.sum_congr rfl
          intro idx _
          rw [div_pow]
          ring
  calc (sfAlpha y₀)⁻¹ *
          |∑ idx ∈ sfIndexSet y₀, sfTermSign idx *
            (classSmoothedDiscrepancy (sfTermMod idx) (sfTermRes idx) fixedWindow (x : ℝ) 1).re|
      ≤ (sfAlpha y₀)⁻¹ * (Cpois * Q3 / (x : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr (sfAlpha_pos y₀).le)
    _ = (K / (x : ℝ) ^ 4) * (x : ℝ) := by
        unfold K
        field_simp [hxR.ne', (sfAlpha_pos y₀).ne']
    _ ≤ (1 / 1000000) * (x : ℝ) := mul_le_mul_of_nonneg_right hsm.le hxR.le
    _ = (x : ℝ) / 1000000 := by ring

set_option maxHeartbeats 1500000 in
theorem sf_primeMass_lower_of_strip_upper (y₀ : ℕ) :
    ∀ᶠ x : ℕ in atTop,
      let M := fixedIntegral * (x : ℝ) * Real.log (x : ℝ)
      (∑ p ∈ (Finset.Ioc ⌊(x : ℝ) / (Real.log (x : ℝ)) ^ 4⌋₊ x).filter Nat.Prime,
        sfCount y₀ (x : ℝ) p * Real.log (p : ℝ)) ≤ (1 / 1000000) * M →
      (1 - 1 / 100000) * M ≤ primeMass x (sfWeight y₀ x) (fun _ => True) := by
  let R := sfMod y₀
  have hR_pos : 0 < R := sfMod_pos y₀
  obtain ⟨CM, hCM, hMertens⟩ := rho_log_div_sum_upper
  let Cpois := shortPoissonConstant fixedWindow 2
  have hCpois : 0 ≤ Cpois := shortPoissonConstant_nonneg fixedWindow 2
  let Q3 : ℝ := ∑ idx ∈ sfIndexSet y₀, (sfTermMod idx : ℝ) ^ 3
  have hQ3_nn : 0 ≤ Q3 := Finset.sum_nonneg fun idx _ => by positivity
  let L_R : ℝ := ∑ p ∈ R.primeFactors, Real.log (p : ℝ)
  have hL_R_nn : 0 ≤ L_R := Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p
  let C_const : ℝ := 3 * L_R + fixedIntegral * CM + (sfAlpha y₀)⁻¹ * (E₁ : ℝ)
  let C_pois_tot : ℝ := 2 * (sfAlpha y₀)⁻¹ * Cpois * Q3
  let C_small_pp : ℝ := 8 * (sfAlpha y₀)⁻¹ / Real.log 2
  let C_large_pp : ℝ := 60 * (sfAlpha y₀)⁻¹
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlim_err : Tendsto (fun t : ℝ =>
      C_const / Real.log t +
      C_pois_tot / (Real.log t) ^ 16 +
      C_small_pp * (Real.log t / t ^ (1 / 4 : ℝ)) +
      C_large_pp / t ^ (1 / 2 : ℝ)) atTop (nhds 0) := by
    have h1 : Tendsto (fun t : ℝ => C_const / Real.log t) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have h2 : Tendsto (fun t : ℝ => C_pois_tot / (Real.log t) ^ 16) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 16 ≠ 0)).comp Real.tendsto_log_atTop)
    have h3 : Tendsto (fun t : ℝ => C_small_pp * (Real.log t / t ^ (1 / 4 : ℝ))) atTop (nhds 0) := by
      have h30 : Tendsto (fun t : ℝ => Real.log t / t ^ (1 / 4 : ℝ)) atTop (nhds 0) := by
        simpa [Real.rpow_one] using
          (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (show (0 : ℝ) < 1 / 4 by norm_num)).tendsto_div_nhds_zero
      simpa using h30.const_mul C_small_pp
    have h4 : Tendsto (fun t : ℝ => C_large_pp / t ^ (1 / 2 : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num))
    have hsum := ((h1.add h2).add h3).add h4
    simpa only [add_zero] using hsum
  have hR_lt_strip : ∀ᶠ x : ℕ in atTop,
      (R : ℝ) < (x : ℝ) / (Real.log (x : ℝ)) ^ 4 ∧
      1 ≤ ⌊(x : ℝ) / (Real.log (x : ℝ)) ^ 4⌋₊ := by
    have hdiv_top : Tendsto (fun t : ℝ => t / (Real.log t) ^ 4) atTop atTop := by
      have h4t : Tendsto (fun t : ℝ => (Real.log t) ^ 4 / t) atTop (nhds 0) := by
        simpa [Real.rpow_natCast, Real.rpow_one] using
          (isLittleO_log_rpow_rpow_atTop (4 : ℝ) zero_lt_one).tendsto_div_nhds_zero
      have h0 : Tendsto (fun t : ℝ => ((Real.log t) ^ 4 / t)⁻¹) atTop atTop :=
        Tendsto.inv_tendsto_nhdsGT_zero <| tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h4t
          (by filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
              exact div_pos (pow_pos (Real.log_pos ht) 4) (by linarith))
      refine h0.congr' (Filter.Eventually.of_forall fun t => by rw [inv_div])
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (hdiv_top.eventually_gt_atTop (max (R : ℝ) 2))] with x hx
    exact ⟨(le_max_left _ _).trans_lt hx,
      Nat.le_floor ((show ((1 : ℕ) : ℝ) ≤ 2 by norm_num).trans ((le_max_right _ _).trans hx.le))⟩
  filter_upwards [eventually_ge_atTop (20 : ℕ), sfWeight_total_near_main y₀, hR_lt_strip,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (hlim_err.eventually_lt_const (show (0 : ℝ) < fixedIntegral / 1000000 by
        have := fixedIntegral_pos; positivity))] with x hx20 hnear hRstrip herr
  intro M hstrip
  have hxpos : 0 < x := by omega
  have hxRpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hxpos
  have hx1R : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
  have hlogx_gt1 : (1 : ℝ) < Real.log (x : ℝ) := by
    have hxR : (20 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx20
    have : Real.exp 1 < (x : ℝ) := by linarith [Real.exp_one_lt_d9]
    exact (Real.lt_log_iff_exp_lt hxRpos).mpr this
  have hlogx_pos : 0 < Real.log (x : ℝ) := by linarith
  let y := ⌊(x : ℝ) / (Real.log (x : ℝ)) ^ 4⌋₊
  let B := ⌊(x : ℝ) ^ (3 / 4 : ℝ)⌋₊
  have hy1 : 1 ≤ y := hRstrip.2
  have hy_le_x : y ≤ x := by
    have h1 : (y : ℝ) ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ 4 := Nat.floor_le (by positivity)
    have h2 : (x : ℝ) / (Real.log (x : ℝ)) ^ 4 ≤ (x : ℝ) :=
      div_le_self hxRpos.le (one_le_pow₀ hlogx_gt1.le)
    exact_mod_cast h1.trans h2
  have hB1 : 1 ≤ B := Nat.le_floor (by
    simpa only [Nat.cast_one] using Real.one_le_rpow hx1R (by norm_num : (0 : ℝ) ≤ 3 / 4))
  have hB_le_xR : (B : ℝ) ≤ (x : ℝ) :=
    (Nat.floor_le (by positivity)).trans
      ((Real.rpow_le_rpow_of_exponent_le hx1R (by norm_num : (3 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have hsumW_lo : fixedIntegral * (x : ℝ) - (x : ℝ) / 1000000 ≤ ∑ n ∈ Finset.Ioc x (2 * x), sfWeight y₀ x n := by
    linarith [(abs_sub_le_iff.mp hnear).2]
  have hsumW_hi : (∑ n ∈ Finset.Ioc x (2 * x), sfWeight y₀ x n) ≤ 3 * (x : ℝ) := by
    have hI := fixedIntegral_bounds.2
    nlinarith [(abs_sub_le_iff.mp hnear).1, hxRpos]
  have htotal_lo : 2 * (fixedIntegral * (x : ℝ) - (x : ℝ) / 1000000) * Real.log (x : ℝ) ≤
      ∑ n ∈ Finset.Ioc x (2 * x), sfWeight y₀ x n * Real.log ((n ^ 2 + 1 : ℕ) : ℝ) := by
    calc 2 * (fixedIntegral * (x : ℝ) - (x : ℝ) / 1000000) * Real.log (x : ℝ)
        ≤ (∑ n ∈ Finset.Ioc x (2 * x), sfWeight y₀ x n) * (2 * Real.log (x : ℝ)) := by nlinarith
      _ = ∑ n ∈ Finset.Ioc x (2 * x), sfWeight y₀ x n * (2 * Real.log (x : ℝ)) := by rw [Finset.sum_mul]
      _ ≤ ∑ n ∈ Finset.Ioc x (2 * x), sfWeight y₀ x n * Real.log ((n ^ 2 + 1 : ℕ) : ℝ) := by
          apply Finset.sum_le_sum
          intro n hn
          apply mul_le_mul_of_nonneg_left _ (sfWeight_nonneg y₀ x n)
          have hxn : (x : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn).1.le
          have hsq : (x : ℝ) ^ 2 ≤ ((n ^ 2 + 1 : ℕ) : ℝ) := by push_cast; nlinarith
          have h1 := Real.log_le_log (pow_pos hxRpos 2) hsq
          rw [Real.log_pow] at h1; simpa using h1
  have hdecomp_n (n : ℕ) :
      Real.log ((n ^ 2 + 1 : ℕ) : ℝ) ≤
        (∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => p ∣ R), Real.log (p : ℝ)) +
        (∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => ¬ p ∣ R ∧ p ≤ y), Real.log (p : ℝ)) +
        (∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => y < p ∧ p ≤ x), Real.log (p : ℝ)) +
        (∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => x < p ∧ True), Real.log (p : ℝ)) +
        (∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => p ≤ B),
          (((n ^ 2 + 1).factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) +
        (∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => B < p),
          (((n ^ 2 + 1).factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) := by
    have hfac := Real.log_nat_eq_sum_factorization (n ^ 2 + 1)
    simp only [Finsupp.sum, Nat.support_factorization] at hfac
    rw [hfac]
    have hlin_exc :
        (∑ p ∈ ((n ^ 2 + 1).primeFactors : Finset ℕ), ((n ^ 2 + 1).factorization p : ℝ) * Real.log (p : ℝ)) =
        (∑ p ∈ ((n ^ 2 + 1).primeFactors : Finset ℕ), Real.log (p : ℝ)) +
        (∑ p ∈ ((n ^ 2 + 1).primeFactors : Finset ℕ),
          (((n ^ 2 + 1).factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      have h1 : 1 ≤ (n ^ 2 + 1).factorization p := factorization_pos_of_mem hp
      rw [Nat.cast_sub h1]; ring
    rw [hlin_exc]
    have hlin_split :
        (∑ p ∈ ((n ^ 2 + 1).primeFactors : Finset ℕ), Real.log (p : ℝ)) ≤
        (∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => p ∣ R), Real.log (p : ℝ)) +
        (∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => ¬ p ∣ R ∧ p ≤ y), Real.log (p : ℝ)) +
        (∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => y < p ∧ p ≤ x), Real.log (p : ℝ)) +
        (∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => x < p ∧ True), Real.log (p : ℝ)) := by
      have hs1 := (Finset.sum_filter_add_sum_filter_not (s := (n ^ 2 + 1).primeFactors)
        (p := fun p : ℕ => p ∣ R) (f := fun p : ℕ => Real.log (p : ℝ))).symm
      rw [hs1]
      have hs2 := (Finset.sum_filter_add_sum_filter_not
        (s := Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => ¬ p ∣ R))
        (p := fun p : ℕ => p ≤ y) (f := fun p : ℕ => Real.log (p : ℝ))).symm
      rw [hs2, Finset.filter_filter]
      have hs3 := (Finset.sum_filter_add_sum_filter_not
        (s := (Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => ¬ p ∣ R)).filter (fun p : ℕ => ¬ p ≤ y))
        (p := fun p : ℕ => p ≤ x) (f := fun p : ℕ => Real.log (p : ℝ))).symm
      rw [hs3]
      have hmid_sub : ((Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => ¬ p ∣ R)).filter (fun p : ℕ => ¬ p ≤ y)).filter
          (fun p : ℕ => p ≤ x) ⊆ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => y < p ∧ p ≤ x) := by
        intro p hp; simp only [Finset.mem_filter, not_le] at hp ⊢; exact ⟨hp.1.1.1, hp.1.2, hp.2⟩
      have hhi_sub : ((Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => ¬ p ∣ R)).filter (fun p : ℕ => ¬ p ≤ y)).filter
          (fun p : ℕ => ¬ p ≤ x) ⊆ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => x < p ∧ True) := by
        intro p hp; simp only [Finset.mem_filter, not_le] at hp ⊢; exact ⟨hp.1.1.1, hp.2, trivial⟩
      have hm1 := Finset.sum_le_sum_of_subset_of_nonneg hmid_sub fun p _ _ => Real.log_natCast_nonneg p
      have hm2 := Finset.sum_le_sum_of_subset_of_nonneg hhi_sub fun p _ _ => Real.log_natCast_nonneg p
      linarith
    have hexc_split :
        (∑ p ∈ ((n ^ 2 + 1).primeFactors : Finset ℕ),
          (((n ^ 2 + 1).factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) =
        (∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => p ≤ B),
          (((n ^ 2 + 1).factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) +
        (∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => B < p),
          (((n ^ 2 + 1).factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) := by
      have hs := (Finset.sum_filter_add_sum_filter_not (s := (n ^ 2 + 1).primeFactors)
        (p := fun p : ℕ => p ≤ B)
        (f := fun p : ℕ => (((n ^ 2 + 1).factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ))).symm
      rw [hs]
      congr 1
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext p; simp [not_le]
    linarith
  have hsum_decomp :
      (∑ n ∈ Finset.Ioc x (2 * x), sfWeight y₀ x n * Real.log ((n ^ 2 + 1 : ℕ) : ℝ)) ≤
        (∑ n ∈ Finset.Ioc x (2 * x), sfWeight y₀ x n *
          ∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => p ∣ R), Real.log (p : ℝ)) +
        (∑ n ∈ Finset.Ioc x (2 * x), sfWeight y₀ x n *
          ∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => ¬ p ∣ R ∧ p ≤ y), Real.log (p : ℝ)) +
        (∑ n ∈ Finset.Ioc x (2 * x), sfWeight y₀ x n *
          ∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => y < p ∧ p ≤ x), Real.log (p : ℝ)) +
        primeMass x (sfWeight y₀ x) (fun _ => True) +
        (∑ n ∈ Finset.Ioc x (2 * x), sfWeight y₀ x n *
          ∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => p ≤ B),
            (((n ^ 2 + 1).factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) +
        (∑ n ∈ Finset.Ioc x (2 * x), sfWeight y₀ x n *
          ∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => B < p),
            (((n ^ 2 + 1).factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) := by
    have hsum1 := Finset.sum_le_sum fun n (_ : n ∈ Finset.Ioc x (2 * x)) =>
      mul_le_mul_of_nonneg_left (hdecomp_n n) (sfWeight_nonneg y₀ x n)
    simp only [mul_add, Finset.sum_add_distrib] at hsum1
    have hpm : primeMass x (sfWeight y₀ x) (fun _ => True) =
        ∑ n ∈ Finset.Ioc x (2 * x), sfWeight y₀ x n *
          ∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => x < p ∧ True), Real.log (p : ℝ) := by
      unfold primeMass
      apply Finset.sum_congr rfl; intro n _; congr 1
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext p; simp
    rw [hpm]
    exact hsum1
  have hPartA :
      (∑ n ∈ Finset.Ioc x (2 * x), sfWeight y₀ x n *
        ∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => p ∣ R), Real.log (p : ℝ)) ≤
      3 * L_R * (x : ℝ) := by
    calc _ ≤ ∑ n ∈ Finset.Ioc x (2 * x), sfWeight y₀ x n * L_R := by
          apply Finset.sum_le_sum; intro n _
          apply mul_le_mul_of_nonneg_left _ (sfWeight_nonneg y₀ x n)
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => Real.log_natCast_nonneg p
          intro p hp
          obtain ⟨hpf, hpR⟩ := Finset.mem_filter.mp hp
          exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hpf, hpR, hR_pos.ne'⟩
      _ = (∑ n ∈ Finset.Ioc x (2 * x), sfWeight y₀ x n) * L_R := (Finset.sum_mul _ _ _).symm
      _ ≤ (3 * (x : ℝ)) * L_R := mul_le_mul_of_nonneg_right hsumW_hi hL_R_nn
      _ = 3 * L_R * (x : ℝ) := by ring
  have hPartB :
      (∑ n ∈ Finset.Ioc x (2 * x), sfWeight y₀ x n *
        ∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => ¬ p ∣ R ∧ p ≤ y), Real.log (p : ℝ)) ≤
      fixedIntegral * (x : ℝ) * (Real.log (x : ℝ) + CM) +
        C_pois_tot * (x : ℝ) / (Real.log (x : ℝ)) ^ 15 := by
    let Sy := y.primesLE.filter (fun p => ¬ p ∣ R)
    have hswap :
        (∑ n ∈ Finset.Ioc x (2 * x), sfWeight y₀ x n *
          ∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => ¬ p ∣ R ∧ p ≤ y), Real.log (p : ℝ)) =
        ∑ p ∈ Sy, sfCount y₀ (x : ℝ) p * Real.log (p : ℝ) := by
      have hrow (n : ℕ) :
          sfWeight y₀ x n * ∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => ¬ p ∣ R ∧ p ≤ y), Real.log (p : ℝ) =
            ∑ p ∈ Sy, (if p ∣ n ^ 2 + 1 then sfWeight y₀ x n else 0) * Real.log (p : ℝ) := by
        have hEq : Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => ¬ p ∣ R ∧ p ≤ y) =
            Sy.filter (fun p : ℕ => p ∣ n ^ 2 + 1) := by
          ext p
          simp only [Sy, Finset.mem_filter, Nat.mem_primeFactors, Nat.mem_primesLE]
          constructor
          · rintro ⟨⟨hp, hpd, _⟩, hnd, hle⟩; exact ⟨⟨⟨hle, hp⟩, hnd⟩, hpd⟩
          · rintro ⟨⟨⟨hle, hp⟩, hnd⟩, hpd⟩; exact ⟨⟨hp, hpd, by positivity⟩, hnd, hle⟩
        rw [hEq, Finset.sum_filter, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro p _; split_ifs <;> ring
      calc _ = ∑ n ∈ Finset.Ioc x (2 * x), ∑ p ∈ Sy, (if p ∣ n ^ 2 + 1 then sfWeight y₀ x n else 0) * Real.log (p : ℝ) :=
            Finset.sum_congr rfl fun n _ => hrow n
        _ = ∑ p ∈ Sy, (∑ n ∈ Finset.Ioc x (2 * x), if p ∣ n ^ 2 + 1 then sfWeight y₀ x n else 0) * Real.log (p : ℝ) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro p _; rw [Finset.sum_mul]
        _ = _ := by
            apply Finset.sum_congr rfl; intro p hp
            obtain ⟨hp1, hnd⟩ := Finset.mem_filter.mp hp
            have hpPrime := (Nat.mem_primesLE.mp hp1).2
            rw [sfCount_eq_nat_block_sfWeight hxpos (hpPrime.coprime_iff_not_dvd.mpr hnd)]
    rw [hswap]
    have hterm (p : ℕ) (hp : p ∈ Sy) :
        sfCount y₀ (x : ℝ) p * Real.log (p : ℝ) ≤
          fixedIntegral * (x : ℝ) * ((rho p : ℝ) * Real.log (p : ℝ) / (p : ℝ)) +
          C_pois_tot / (Real.log (x : ℝ)) ^ 12 * Real.log (x : ℝ) := by
      obtain ⟨hp1, hnd⟩ := Finset.mem_filter.mp hp
      obtain ⟨hple, hpPrime⟩ := Nat.mem_primesLE.mp hp1
      have hcop : p.Coprime R := hpPrime.coprime_iff_not_dvd.mpr hnd
      have hp_le_yR : (p : ℝ) ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ 4 :=
        (by exact_mod_cast hple : (p : ℝ) ≤ (y : ℝ)).trans (Nat.floor_le (by positivity))
      have hp_div_x : (p : ℝ) / (x : ℝ) ≤ 1 / (Real.log (x : ℝ)) ^ 4 := by
        rw [div_le_div_iff₀ hxRpos (pow_pos hlogx_pos 4), one_mul]
        exact (le_div_iff₀ (pow_pos hlogx_pos 4)).mp hp_le_yR
      have herr_p : |sfCount y₀ (x : ℝ) p - fixedIntegral * (x : ℝ) * (rho p : ℝ) / (p : ℝ)| ≤
          C_pois_tot / (Real.log (x : ℝ)) ^ 12 := by
        change |abs_realRootWindowError (sfFam y₀) (x : ℝ) ((sfFam y₀).mass * (x : ℝ)) p| ≤ _
        rw [sfError_eq_sum_discrepancy hxRpos hpPrime.pos hcop,
            abs_mul, abs_of_pos (inv_pos.mpr (sfAlpha_pos y₀))]
        have hsum_d : |∑ idx ∈ sfIndexSet y₀, sfTermSign idx *
              (classSmoothedDiscrepancy (sfTermMod idx) (sfTermRes idx) fixedWindow (x : ℝ) p).re| ≤
            2 * Cpois * Q3 / (Real.log (x : ℝ)) ^ 12 := by
          calc _ ≤ ∑ idx ∈ sfIndexSet y₀,
                    |sfTermSign idx *
                      (classSmoothedDiscrepancy (sfTermMod idx) (sfTermRes idx) fixedWindow (x : ℝ) p).re| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ idx ∈ sfIndexSet y₀, 2 * Cpois * (sfTermMod idx : ℝ) ^ 3 / (Real.log (x : ℝ)) ^ 12 := by
                apply Finset.sum_le_sum
                intro idx hidx
                have hpr := sfTerm_props hidx
                have hcop_q := sfTerm_coprime_of_coprime_sfMod hidx hcop
                rw [abs_mul, hpr.2.2.2.2, one_mul]
                have hdisc := classSmoothedDiscrepancy_short_le (by omega : 0 < sfTermMod idx)
                  hpPrime.pos hpr.2.1 fixedWindow 2 hxRpos
                rw [branchRoots_card_eq_rho_of_coprime (by omega : 0 < sfTermMod idx)
                  hpPrime.pos hpr.2.1 hpr.2.2.1 hcop_q] at hdisc
                have hrho2 : (rho p : ℝ) ≤ 2 := by exact_mod_cast rho_prime_le_two hpPrime
                have hrat : (((sfTermMod idx * p : ℕ) : ℝ) / (x : ℝ)) ^ 3 ≤
                    (sfTermMod idx : ℝ) ^ 3 / (Real.log (x : ℝ)) ^ 12 := by
                  have h1 : ((sfTermMod idx * p : ℕ) : ℝ) / (x : ℝ) =
                      (sfTermMod idx : ℝ) * ((p : ℝ) / (x : ℝ)) := by push_cast; ring
                  rw [h1, mul_pow]
                  have h3 : ((p : ℝ) / (x : ℝ)) ^ 3 ≤ (1 / (Real.log (x : ℝ)) ^ 4) ^ 3 :=
                    pow_le_pow_left₀ (by positivity) hp_div_x 3
                  calc (sfTermMod idx : ℝ) ^ 3 * ((p : ℝ) / (x : ℝ)) ^ 3
                      ≤ (sfTermMod idx : ℝ) ^ 3 * (1 / (Real.log (x : ℝ)) ^ 4) ^ 3 :=
                        mul_le_mul_of_nonneg_left h3 (by positivity)
                    _ = (sfTermMod idx : ℝ) ^ 3 / (Real.log (x : ℝ)) ^ 12 := by
                        rw [div_pow, one_pow, ← pow_mul]; ring
                calc |(classSmoothedDiscrepancy (sfTermMod idx) (sfTermRes idx) fixedWindow (x : ℝ) p).re|
                    ≤ ‖classSmoothedDiscrepancy (sfTermMod idx) (sfTermRes idx) fixedWindow (x : ℝ) p‖ :=
                      Complex.abs_re_le_norm _
                  _ ≤ Cpois * (rho p : ℝ) * (((sfTermMod idx * p : ℕ) : ℝ) / (x : ℝ)) ^ 3 := hdisc
                  _ ≤ (Cpois * 2) * ((sfTermMod idx : ℝ) ^ 3 / (Real.log (x : ℝ)) ^ 12) := by gcongr
                  _ = 2 * Cpois * (sfTermMod idx : ℝ) ^ 3 / (Real.log (x : ℝ)) ^ 12 := by ring
            _ = 2 * Cpois * Q3 / (Real.log (x : ℝ)) ^ 12 := by
                unfold Q3
                rw [Finset.mul_sum, Finset.sum_div]
        calc (sfAlpha y₀)⁻¹ *
                |∑ idx ∈ sfIndexSet y₀, sfTermSign idx *
                  (classSmoothedDiscrepancy (sfTermMod idx) (sfTermRes idx) fixedWindow (x : ℝ) p).re|
            ≤ (sfAlpha y₀)⁻¹ * (2 * Cpois * Q3 / (Real.log (x : ℝ)) ^ 12) :=
              mul_le_mul_of_nonneg_left hsum_d (inv_nonneg.mpr (sfAlpha_pos y₀).le)
          _ = C_pois_tot / (Real.log (x : ℝ)) ^ 12 := by unfold C_pois_tot; ring
      have hsf_le : sfCount y₀ (x : ℝ) p ≤
          fixedIntegral * (x : ℝ) * (rho p : ℝ) / (p : ℝ) + C_pois_tot / (Real.log (x : ℝ)) ^ 12 := by
        linarith [(abs_sub_le_iff.mp herr_p).1]
      have hlogp_le : Real.log (p : ℝ) ≤ Real.log (x : ℝ) :=
        Real.log_le_log (by exact_mod_cast hpPrime.pos) (by exact_mod_cast hple.trans hy_le_x)
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
      have hC_nn : 0 ≤ C_pois_tot / (Real.log (x : ℝ)) ^ 12 := by
        unfold C_pois_tot; have := sfAlpha_pos y₀; positivity
      calc sfCount y₀ (x : ℝ) p * Real.log (p : ℝ)
          ≤ (fixedIntegral * (x : ℝ) * (rho p : ℝ) / (p : ℝ) +
              C_pois_tot / (Real.log (x : ℝ)) ^ 12) * Real.log (p : ℝ) :=
            mul_le_mul_of_nonneg_right hsf_le hlogp_nn
        _ = fixedIntegral * (x : ℝ) * ((rho p : ℝ) * Real.log (p : ℝ) / (p : ℝ)) +
            C_pois_tot / (Real.log (x : ℝ)) ^ 12 * Real.log (p : ℝ) := by ring
        _ ≤ fixedIntegral * (x : ℝ) * ((rho p : ℝ) * Real.log (p : ℝ) / (p : ℝ)) +
            C_pois_tot / (Real.log (x : ℝ)) ^ 12 * Real.log (x : ℝ) := by gcongr
    have hSy_card : (Sy.card : ℝ) ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ 4 := by
      have h1 : Sy.card ≤ y.primesLE.card := Finset.card_filter_le _ _
      have h2 : y.primesLE.card ≤ (Finset.Ioc 0 y).card := by
        rw [Nat.primesLE_eq_filter_Ioc_zero]; exact Finset.card_filter_le _ _
      rw [Nat.card_Ioc, Nat.sub_zero] at h2
      exact (by exact_mod_cast h1.trans h2 : (Sy.card : ℝ) ≤ (y : ℝ)).trans (Nat.floor_le (by positivity))
    calc (∑ p ∈ Sy, sfCount y₀ (x : ℝ) p * Real.log (p : ℝ))
        ≤ ∑ p ∈ Sy, (fixedIntegral * (x : ℝ) * ((rho p : ℝ) * Real.log (p : ℝ) / (p : ℝ)) +
            C_pois_tot / (Real.log (x : ℝ)) ^ 12 * Real.log (x : ℝ)) := Finset.sum_le_sum hterm
      _ = fixedIntegral * (x : ℝ) * (∑ p ∈ Sy, (rho p : ℝ) * Real.log (p : ℝ) / (p : ℝ)) +
          (Sy.card : ℝ) * (C_pois_tot / (Real.log (x : ℝ)) ^ 12 * Real.log (x : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ fixedIntegral * (x : ℝ) * (Real.log (x : ℝ) + CM) +
          ((x : ℝ) / (Real.log (x : ℝ)) ^ 4) * (C_pois_tot / (Real.log (x : ℝ)) ^ 12 * Real.log (x : ℝ)) := by
          have hmert : (∑ p ∈ Sy, (rho p : ℝ) * Real.log (p : ℝ) / (p : ℝ)) ≤ Real.log (x : ℝ) + CM := by
            calc _ ≤ ∑ p ∈ y.primesLE, (rho p : ℝ) * Real.log (p : ℝ) / (p : ℝ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ =>
                    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)) (Nat.cast_nonneg _)
              _ ≤ Real.log (y : ℝ) + CM := hMertens y hy1
              _ ≤ Real.log (x : ℝ) + CM := by
                  have := Real.log_le_log (by exact_mod_cast hy1 : (0 : ℝ) < (y : ℝ))
                    (by exact_mod_cast hy_le_x : (y : ℝ) ≤ (x : ℝ))
                  linarith
          have hC_nn : 0 ≤ C_pois_tot / (Real.log (x : ℝ)) ^ 12 * Real.log (x : ℝ) := by
            unfold C_pois_tot; have := sfAlpha_pos y₀; positivity
          exact add_le_add
            (mul_le_mul_of_nonneg_left hmert (mul_nonneg fixedIntegral_pos.le hxRpos.le))
            (mul_le_mul_of_nonneg_right hSy_card hC_nn)
      _ = fixedIntegral * (x : ℝ) * (Real.log (x : ℝ) + CM) +
          C_pois_tot * (x : ℝ) / (Real.log (x : ℝ)) ^ 15 := by
          field_simp [hlogx_pos.ne']
  have hPartC :
      (∑ n ∈ Finset.Ioc x (2 * x), sfWeight y₀ x n *
        ∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => y < p ∧ p ≤ x), Real.log (p : ℝ)) ≤
      (1 / 1000000) * M := by
    let Pstrip := (Finset.Ioc y x).filter Nat.Prime
    have hswap :
        (∑ n ∈ Finset.Ioc x (2 * x), sfWeight y₀ x n *
          ∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => y < p ∧ p ≤ x), Real.log (p : ℝ)) =
        ∑ p ∈ Pstrip, sfCount y₀ (x : ℝ) p * Real.log (p : ℝ) := by
      have hrow (n : ℕ) :
          sfWeight y₀ x n * ∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => y < p ∧ p ≤ x), Real.log (p : ℝ) =
            ∑ p ∈ Pstrip, (if p ∣ n ^ 2 + 1 then sfWeight y₀ x n else 0) * Real.log (p : ℝ) := by
        have hEq : Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => y < p ∧ p ≤ x) =
            Pstrip.filter (fun p : ℕ => p ∣ n ^ 2 + 1) := by
          ext p
          simp only [Pstrip, Finset.mem_filter, Finset.mem_Ioc, Nat.mem_primeFactors]
          constructor
          · rintro ⟨⟨hp, hpd, _⟩, h1, h2⟩; exact ⟨⟨⟨h1, h2⟩, hp⟩, hpd⟩
          · rintro ⟨⟨⟨h1, h2⟩, hp⟩, hpd⟩; exact ⟨⟨hp, hpd, by positivity⟩, h1, h2⟩
        rw [hEq, Finset.sum_filter, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro p _; split_ifs <;> ring
      calc _ = ∑ n ∈ Finset.Ioc x (2 * x), ∑ p ∈ Pstrip,
                (if p ∣ n ^ 2 + 1 then sfWeight y₀ x n else 0) * Real.log (p : ℝ) :=
            Finset.sum_congr rfl fun n _ => hrow n
        _ = ∑ p ∈ Pstrip, (∑ n ∈ Finset.Ioc x (2 * x), if p ∣ n ^ 2 + 1 then sfWeight y₀ x n else 0) * Real.log (p : ℝ) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro p _; rw [Finset.sum_mul]
        _ = _ := by
            apply Finset.sum_congr rfl; intro p hp
            obtain ⟨hpI, hpPrime⟩ := Finset.mem_filter.mp hp
            have hp_gt_R : R < p := by
              have h1 : (x : ℝ) / (Real.log (x : ℝ)) ^ 4 < (p : ℝ) :=
                (Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp hpI).1
              exact_mod_cast hRstrip.1.trans h1
            have hcop : p.Coprime R :=
              hpPrime.coprime_iff_not_dvd.mpr fun hd => (Nat.le_of_dvd hR_pos hd).not_gt hp_gt_R
            rw [sfCount_eq_nat_block_sfWeight hxpos hcop]
    rw [hswap]
    exact hstrip
  let W2 : ℕ → ℝ := fun n =>
    if n % 2 = 0 then (2 : ℝ) * (fixedWindow ((n : ℝ) / (x : ℝ))).re else 0
  have hPartD1 :
      (∑ n ∈ Finset.Ioc x (2 * x), sfWeight y₀ x n *
        ∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => p ≤ B),
          (((n ^ 2 + 1).factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) ≤
      (sfAlpha y₀)⁻¹ * (E₁ : ℝ) * (x : ℝ) +
        C_small_pp * (x : ℝ) ^ (3 / 4 : ℝ) * (Real.log (x : ℝ)) ^ 2 := by
    have hcomp :
        (∑ n ∈ Finset.Ioc x (2 * x), sfWeight y₀ x n *
          ∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => p ≤ B),
            (((n ^ 2 + 1).factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) ≤
        ((sfAlpha y₀)⁻¹ / 2) * ∑ n ∈ Finset.Ioc x (2 * x), W2 n *
          ∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => ¬ p ∣ 2 ∧ p ≤ B),
            (((n ^ 2 + 1).factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro n _
      by_cases hg : goodInt y₀ (n : ℤ)
      · have hfilt_eq : Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => p ≤ B) =
            Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => ¬ p ∣ 2 ∧ p ≤ B) := by
          ext p
          simp only [Finset.mem_filter, Nat.mem_primeFactors]
          constructor
          · rintro ⟨⟨hp, hpd, hne⟩, hle⟩
            refine ⟨⟨hp, hpd, hne⟩, ?_, hle⟩
            intro hp2
            have hpeq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
            subst hpeq
            have he := Nat.even_iff.mp (goodInt_even hg)
            have hn2 : n = 2 * (n / 2) := by omega
            rw [hn2] at hpd
            obtain ⟨k, hk⟩ := hpd
            have : (2 * (n / 2)) ^ 2 + 1 = 2 * (2 * (n / 2) ^ 2) + 1 := by ring
            omega
          · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
        rw [hfilt_eq, ← mul_assoc]
        apply mul_le_mul_of_nonneg_right (sfWeight_le_two_class y₀ x n)
        exact Finset.sum_nonneg fun p _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
      · have hW0 : sfWeight y₀ x n = 0 := by simp [sfWeight, hg]
        rw [hW0, zero_mul]
        have hW2nn : 0 ≤ W2 n := by
          dsimp only [W2]; split_ifs
          · exact mul_nonneg (by norm_num) (fixedWindow_re_mem_unit _).1
          · exact le_rfl
        exact mul_nonneg (by have := sfAlpha_pos y₀; positivity)
          (mul_nonneg hW2nn
            (Finset.sum_nonneg fun p _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)))
    have hcl := class_small_prime_pow_excess_upper (q₀ := 2) (r₀ := 0) (x := x) (B := B)
      (by norm_num) (by norm_num) dvd_rfl (by omega)
    simp only [Nat.cast_ofNat] at hcl
    have hlog2_bd : ((Nat.log 2 (4 * x ^ 2 + 1) : ℕ) : ℝ) ≤ 4 * Real.log (x : ℝ) / Real.log 2 := by
      have hpow : 2 ^ Nat.log 2 (4 * x ^ 2 + 1) ≤ 4 * x ^ 2 + 1 :=
        Nat.pow_log_le_self 2 (by positivity)
      have hle : ((2 : ℝ) ^ Nat.log 2 (4 * x ^ 2 + 1)) ≤ (x : ℝ) ^ 4 := by
        have h1 : ((2 : ℝ) ^ Nat.log 2 (4 * x ^ 2 + 1)) ≤ 4 * (x : ℝ) ^ 2 + 1 := by exact_mod_cast hpow
        have hx20R : (20 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx20
        nlinarith [sq_nonneg ((x : ℝ) - 20)]
      have hlog := Real.log_le_log (by positivity) hle
      rw [Real.log_pow, Real.log_pow] at hlog
      rw [le_div_iff₀ hlog2_pos]
      simpa using hlog
    have hlogB_le : Real.log (B : ℝ) ≤ Real.log (x : ℝ) :=
      Real.log_le_log (by exact_mod_cast hB1) hB_le_xR
    have hB_le_pow : (B : ℝ) ≤ (x : ℝ) ^ (3 / 4 : ℝ) := Nat.floor_le (by positivity)
    have halpha_nn : 0 ≤ (sfAlpha y₀)⁻¹ / 2 := by have := sfAlpha_pos y₀; positivity
    calc _ ≤ ((sfAlpha y₀)⁻¹ / 2) * (2 * (x : ℝ) * (E₁ : ℝ) +
              2 * (2 : ℝ) * ((Nat.log 2 (4 * x ^ 2 + 1) : ℕ) : ℝ) * (B : ℝ) * Real.log (B : ℝ)) :=
          hcomp.trans (mul_le_mul_of_nonneg_left hcl halpha_nn)
      _ ≤ ((sfAlpha y₀)⁻¹ / 2) * (2 * (x : ℝ) * (E₁ : ℝ) +
              2 * (2 : ℝ) * (4 * Real.log (x : ℝ) / Real.log 2) * (x : ℝ) ^ (3 / 4 : ℝ) * Real.log (x : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ halpha_nn
          refine add_le_add le_rfl ?_
          have hlogB_nn : 0 ≤ Real.log (B : ℝ) := Real.log_natCast_nonneg B
          gcongr
      _ = (sfAlpha y₀)⁻¹ * (E₁ : ℝ) * (x : ℝ) +
            C_small_pp * (x : ℝ) ^ (3 / 4 : ℝ) * (Real.log (x : ℝ)) ^ 2 := by
          unfold C_small_pp; ring
  have hPartD2 :
      (∑ n ∈ Finset.Ioc x (2 * x), sfWeight y₀ x n *
        ∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => B < p),
          (((n ^ 2 + 1).factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) ≤
      C_large_pp * (x : ℝ) ^ (1 / 2 : ℝ) * Real.log (x : ℝ) := by
    have hcomp :
        (∑ n ∈ Finset.Ioc x (2 * x), sfWeight y₀ x n *
          ∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => B < p),
            (((n ^ 2 + 1).factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) ≤
        ((sfAlpha y₀)⁻¹ / 2) * ∑ n ∈ Finset.Ioc x (2 * x), W2 n *
          ∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => B < p),
            (((n ^ 2 + 1).factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro n _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (sfWeight_le_two_class y₀ x n)
        (Finset.sum_nonneg fun p _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p))
    have hcl := class_large_prime_pow_excess_upper (q₀ := 2) (r₀ := 0) (x := x) (B := B) (by omega)
    simp only [Nat.cast_ofNat] at hcl
    have hdiv_le : (((4 * x ^ 2 + 1) / (B + 1) ^ 2 : ℕ) : ℝ) ≤ 5 * (x : ℝ) ^ (1 / 2 : ℝ) := by
      have hBgt : (x : ℝ) ^ (3 / 4 : ℝ) < ((B + 1 : ℕ) : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((x : ℝ) ^ (3 / 4 : ℝ))
      have hBsq_ge : (x : ℝ) ^ (3 / 2 : ℝ) ≤ (((B + 1 : ℕ) : ℝ)) ^ 2 := by
        have h1 := pow_le_pow_left₀ (Real.rpow_nonneg hxRpos.le _) hBgt.le 2
        calc (x : ℝ) ^ (3 / 2 : ℝ) = ((x : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by
              rw [← Real.rpow_mul_natCast hxRpos.le]; norm_num
          _ ≤ (((B + 1 : ℕ) : ℝ)) ^ 2 := h1
      have hBpos : (0 : ℝ) < (((B + 1 : ℕ) : ℝ)) ^ 2 := by positivity
      have h1 : (((4 * x ^ 2 + 1) / (B + 1) ^ 2 : ℕ) : ℝ) ≤
          ((4 * x ^ 2 + 1 : ℕ) : ℝ) / (((B + 1 : ℕ) : ℝ)) ^ 2 := by
        rw [le_div_iff₀ hBpos]
        exact_mod_cast Nat.div_mul_le_self (4 * x ^ 2 + 1) ((B + 1) ^ 2)
      have hnum : ((4 * x ^ 2 + 1 : ℕ) : ℝ) ≤ 5 * (x : ℝ) ^ 2 := by
        push_cast; nlinarith [hx1R]
      calc (((4 * x ^ 2 + 1) / (B + 1) ^ 2 : ℕ) : ℝ)
          ≤ ((4 * x ^ 2 + 1 : ℕ) : ℝ) / (((B + 1 : ℕ) : ℝ)) ^ 2 := h1
        _ ≤ (5 * (x : ℝ) ^ 2) / (x : ℝ) ^ (3 / 2 : ℝ) :=
            div_le_div₀ (by positivity) hnum (Real.rpow_pos_of_pos hxRpos _) hBsq_ge
        _ = 5 * (x : ℝ) ^ (1 / 2 : ℝ) := by
            rw [mul_div_assoc, ← Real.rpow_natCast (x : ℝ) 2, ← Real.rpow_sub hxRpos]
            norm_num
    have halpha_nn : 0 ≤ (sfAlpha y₀)⁻¹ / 2 := by have := sfAlpha_pos y₀; positivity
    calc _ ≤ ((sfAlpha y₀)⁻¹ / 2) *
              (12 * (((4 * x ^ 2 + 1) / (B + 1) ^ 2 : ℕ) : ℝ) * (2 : ℝ) * Real.log (x : ℝ)) :=
          hcomp.trans (mul_le_mul_of_nonneg_left hcl halpha_nn)
      _ ≤ ((sfAlpha y₀)⁻¹ / 2) * (12 * (5 * (x : ℝ) ^ (1 / 2 : ℝ)) * (2 : ℝ) * Real.log (x : ℝ)) := by
          gcongr
      _ = C_large_pp * (x : ℝ) ^ (1 / 2 : ℝ) * Real.log (x : ℝ) := by unfold C_large_pp; ring
  have herr_scaled :
      3 * L_R * (x : ℝ) +
      fixedIntegral * (x : ℝ) * CM +
      C_pois_tot * (x : ℝ) / (Real.log (x : ℝ)) ^ 15 +
      (sfAlpha y₀)⁻¹ * (E₁ : ℝ) * (x : ℝ) +
      C_small_pp * (x : ℝ) ^ (3 / 4 : ℝ) * (Real.log (x : ℝ)) ^ 2 +
      C_large_pp * (x : ℝ) ^ (1 / 2 : ℝ) * Real.log (x : ℝ) ≤
      (1 / 1000000) * M := by
    have heq :
        3 * L_R * (x : ℝ) +
        fixedIntegral * (x : ℝ) * CM +
        C_pois_tot * (x : ℝ) / (Real.log (x : ℝ)) ^ 15 +
        (sfAlpha y₀)⁻¹ * (E₁ : ℝ) * (x : ℝ) +
        C_small_pp * (x : ℝ) ^ (3 / 4 : ℝ) * (Real.log (x : ℝ)) ^ 2 +
        C_large_pp * (x : ℝ) ^ (1 / 2 : ℝ) * Real.log (x : ℝ) =
        (C_const / Real.log (x : ℝ) +
         C_pois_tot / (Real.log (x : ℝ)) ^ 16 +
         C_small_pp * (Real.log (x : ℝ) / (x : ℝ) ^ (1 / 4 : ℝ)) +
         C_large_pp / (x : ℝ) ^ (1 / 2 : ℝ)) * ((x : ℝ) * Real.log (x : ℝ)) := by
      have hx34 : (x : ℝ) ^ (3 / 4 : ℝ) = (x : ℝ) / (x : ℝ) ^ (1 / 4 : ℝ) := by
        rw [eq_div_iff (Real.rpow_pos_of_pos hxRpos _).ne', ← Real.rpow_add hxRpos]
        norm_num
      have hx12 : (x : ℝ) ^ (1 / 2 : ℝ) = (x : ℝ) / (x : ℝ) ^ (1 / 2 : ℝ) := by
        rw [eq_div_iff (Real.rpow_pos_of_pos hxRpos _).ne', ← Real.rpow_add hxRpos]
        norm_num
      conv_lhs => rw [hx34, hx12]
      unfold C_const
      field_simp [hlogx_pos.ne', (sfAlpha_pos y₀).ne',
        (Real.rpow_pos_of_pos hxRpos (1 / 4 : ℝ)).ne',
        (Real.rpow_pos_of_pos hxRpos (1 / 2 : ℝ)).ne']
      ring
    rw [heq]
    have hmul := mul_le_mul_of_nonneg_right herr.le (mul_nonneg hxRpos.le hlogx_pos.le)
    refine hmul.trans_eq ?_
    dsimp only [M]; ring
  have hxlog_le : (x : ℝ) * Real.log (x : ℝ) ≤ 2 * M := by
    have hI := fixedIntegral_bounds.1
    have hmul := mul_le_mul_of_nonneg_right hI (mul_nonneg hxRpos.le hlogx_pos.le)
    dsimp only [M]
    linarith
  have hM_nn : 0 ≤ M := mul_nonneg (mul_nonneg fixedIntegral_pos.le hxRpos.le) hlogx_pos.le
  dsimp only [M] at hPartC herr_scaled hxlog_le hM_nn ⊢
  linarith [htotal_lo, hsum_decomp, hPartA, hPartB, hPartC, hPartD1, hPartD2, herr_scaled, hxlog_le, hM_nn]

end Conjectures.QuadraticPrimes.RedASquarefreeChebyshev
end

section

open scoped BigOperators Classical
open Finset Filter Set
open Conjectures.QuadraticPrimes.LpfBaselineAux
open Conjectures.QuadraticPrimes.LpfBaselineRootPhases
open Conjectures.QuadraticPrimes.LpfBaselineDensity
open Conjectures.QuadraticPrimes.RedAForcedClass
open Conjectures.QuadraticPrimes.RedAForcedSieve
open Conjectures.QuadraticPrimes.RedASquarefreeMod
open Conjectures.QuadraticPrimes.RedASquarefreeSieve
open Conjectures.QuadraticPrimes.RedASquarefreeChebyshev

private theorem exists_prime_sq_dvd_of_not_squarefree {m : ℕ} (hm : 0 < m) (hnsq : ¬ Squarefree m) :
    ∃ q : ℕ, q.Prime ∧ q ^ 2 ∣ m := by
  unfold Squarefree at hnsq
  push Not at hnsq
  obtain ⟨x, hxx, hnu⟩ := hnsq
  have hx0 : x ≠ 0 := by
    intro h0
    subst h0
    simp only [zero_mul, zero_dvd_iff] at hxx
    omega
  have hx1 : x ≠ 1 := fun h1 => hnu (h1 ▸ isUnit_one)
  let q := x.minFac
  have hq : q.Prime := Nat.minFac_prime hx1
  have hqx : q ∣ x := Nat.minFac_dvd x
  have hq2 : q ^ 2 ∣ m := by
    rw [pow_two]
    exact (mul_dvd_mul hqx hqx).trans hxx
  exact ⟨q, hq, hq2⟩

set_option maxHeartbeats 1200000 in
theorem Conjectures.QuadraticPrimes.RedASquarefreeLargeFactorCofactor : (∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X ≥ X₀, ∃ n p m : ℕ,
  X < n ∧ n ≤ 2*X ∧ Even n ∧ p.Prime ∧ 1 < m ∧
  n^2 + 1 = p*m ∧ Squarefree (n^2+1) ∧ n^1323 < p^1000) := by
  obtain ⟨C_sq, hC_sq, hSqTail⟩ := Conjectures.QuadraticPrimes.SieveSquareTail
  let y₀ : ℕ := max 10 ⌈100000000 * C_sq⌉₊
  have hy₀_ge10 : 10 ≤ y₀ := le_max_left _ _
  have hy₀_ge2 : 2 ≤ y₀ := by omega
  have hy₀_pos : (0 : ℝ) < (y₀ : ℝ) := by exact_mod_cast (show 0 < y₀ by omega)
  have hC_div_y₀ : 60 * C_sq / (y₀ : ℝ) ≤ 1 / 1000000 := by
    have h1 : 100000000 * C_sq ≤ (y₀ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 10 ⌈100000000 * C_sq⌉₊)
    rw [div_le_iff₀ hy₀_pos]
    linarith
  have hpow_gap : ∀ᶠ X : ℕ in atTop, (2 : ℝ) ^ (1323 : ℕ) ≤ (X : ℝ) ^ (1 / 100 : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 100 by norm_num)).eventually_ge_atTop ((2 : ℝ) ^ (1323 : ℕ)))
  have htail_small : ∀ᶠ X : ℕ in atTop, 60 * C_sq * (X : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 / 1000000 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ),
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
        ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).eventually_ge_atTop (60000000 * C_sq))]
      with X hX hbig
    have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
    have h1 := mul_le_mul_of_nonneg_right hbig (Real.rpow_nonneg hX0.le (-(1 / 3 : ℝ)))
    rw [← Real.rpow_add hX0, add_neg_cancel, Real.rpow_zero] at h1
    linarith
  have hAll : ∀ᶠ X : ℕ in atTop,
      3 ≤ X ∧
      (∃ n p m : ℕ, X < n ∧ n ≤ 2 * X ∧ Even n ∧ p.Prime ∧ 1 < m ∧
        n ^ 2 + 1 = p * m ∧ Squarefree (n ^ 2 + 1) ∧ n ^ 1323 < p ^ 1000) := by
    filter_upwards [eventually_ge_atTop (max 10 (sfMod y₀)), hpow_gap, htail_small,
      sf_three_bands_and_strip y₀, sf_primeMass_lower_of_strip_upper y₀]
      with X hX_big hGap hTailSm hSieve hCheb
    have hX10 : 10 ≤ X := (le_max_left _ _).trans hX_big
    have hRX : sfMod y₀ ≤ X := (le_max_right _ _).trans hX_big
    refine ⟨by omega, ?_⟩
    have hXpos : 0 < X := by omega
    have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hXpos
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
    let M := fixedIntegral * (X : ℝ) * Real.log (X : ℝ)
    let c := (X : ℝ) ^ (132301 / 100000 : ℝ)
    obtain ⟨hStrip, hBand⟩ := hSieve
    have hLower : (1 - 1 / 100000) * M ≤ primeMass X (sfWeight y₀ X) (fun _ => True) :=
      hCheb hStrip
    have hUpper : primeMass X (sfWeight y₀ X) (fun p => (p : ℝ) ≤ c) ≤ (1 - 1 / 20000) * M := by
      rw [sfPrimeMass_eq_absPrimeSum hXpos hRX]
      exact hBand
    have hPart := primeMass_partition_boundary X (sfWeight y₀ X) (fun _ => True) (fun p => (p : ℝ) ≤ c)
    have hTrueAnd : (fun p : ℕ => True ∧ (p : ℝ) ≤ c) = (fun p : ℕ => (p : ℝ) ≤ c) := by
      funext p; exact true_and _
    have hTrueNot : (fun p : ℕ => True ∧ ¬ (p : ℝ) ≤ c) = (fun p : ℕ => c < (p : ℝ)) := by
      funext p; exact propext (by simp [not_le])
    rw [hTrueAnd, hTrueNot] at hPart
    have hTailLower : (2 / 100000) * ((X : ℝ) * Real.log (X : ℝ)) ≤
        primeMass X (sfWeight y₀ X) (fun p => c < (p : ℝ)) := by
      have hM_lo : (1 / 2) * ((X : ℝ) * Real.log (X : ℝ)) ≤ M := by
        have hI := fixedIntegral_bounds.1
        have hmul := mul_le_mul_of_nonneg_right hI (mul_nonneg hX0.le hlogX_pos.le)
        dsimp only [M]
        linarith
      linarith [hLower, hUpper, hPart, hM_lo]
    have hexists : ∃ n ∈ Finset.Ioc X (2 * X), goodInt y₀ (n : ℤ) ∧ Squarefree (n ^ 2 + 1) ∧
        ∃ p ∈ (n ^ 2 + 1).primeFactors, X < p ∧ c < (p : ℝ) := by
      by_contra hNone
      push Not at hNone
      let BadN : Finset ℕ := (Finset.Ioc X (2 * X)).filter (fun n : ℕ => goodInt y₀ (n : ℤ) ∧ ¬ Squarefree (n ^ 2 + 1))
      let Flagged : Finset ℕ := (Finset.Ioc (X / 2) X).filter (fun k : ℕ =>
        ((Finset.Ioc y₀ (2 * X)).filter (fun p : ℕ => Nat.Prime p ∧ p ^ 2 ∣ 4 * k ^ 2 + 1)).Nonempty)
      have hMass_le : primeMass X (sfWeight y₀ X) (fun p => c < (p : ℝ)) ≤
          (BadN.card : ℝ) * (60 * Real.log (X : ℝ)) := by
        have hterm (n : ℕ) (hn : n ∈ Finset.Ioc X (2 * X)) :
            sfWeight y₀ X n *
              ∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => X < p ∧ c < (p : ℝ)), Real.log (p : ℝ) ≤
            if n ∈ BadN then 60 * Real.log (X : ℝ) else 0 := by
          by_cases hnB : n ∈ BadN
          · rw [ite_eq_left hnB]
            have hW_le : sfWeight y₀ X n ≤ 15 := by
              unfold sfWeight
              split_ifs
              · have hα := (sfAlpha_bounds y₀).1
                have hinv : (sfAlpha y₀)⁻¹ ≤ 15 := by
                  rw [← one_div, div_le_iff₀ (sfAlpha_pos y₀)]
                  linarith
                have hwin := (fixedWindow_re_mem_unit ((n : ℝ) / (X : ℝ))).2
                calc (sfAlpha y₀)⁻¹ * (fixedWindow ((n : ℝ) / (X : ℝ))).re
                    ≤ (sfAlpha y₀)⁻¹ * 1 :=
                      mul_le_mul_of_nonneg_left hwin (inv_nonneg.mpr (sfAlpha_pos y₀).le)
                  _ ≤ 15 := by linarith
              · norm_num
            have hsum_le :
                (∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => X < p ∧ c < (p : ℝ)), Real.log (p : ℝ)) ≤
                4 * Real.log (X : ℝ) := by
              calc _ ≤ ∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => X < p ∧ c < (p : ℝ)),
                        ((n ^ 2 + 1).factorization p : ℝ) * Real.log (p : ℝ) := by
                    apply Finset.sum_le_sum; intro p hp
                    have h1 : (1 : ℝ) ≤ ((n ^ 2 + 1).factorization p : ℝ) := by
                      exact_mod_cast factorization_pos_of_mem (Finset.mem_filter.mp hp).1
                    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (Real.log_natCast_nonneg p)
                _ ≤ ∑ p ∈ ((n ^ 2 + 1).primeFactors : Finset ℕ),
                        ((n ^ 2 + 1).factorization p : ℝ) * Real.log (p : ℝ) :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ =>
                      mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
                _ = Real.log ((n ^ 2 + 1 : ℕ) : ℝ) := by
                    have h := Real.log_nat_eq_sum_factorization (n ^ 2 + 1)
                    simp only [Finsupp.sum, Nat.support_factorization] at h
                    exact h.symm
                _ ≤ 4 * Real.log (X : ℝ) := by
                    have hn2 : n ≤ 2 * X := (Finset.mem_Ioc.mp hn).2
                    have hle : ((n ^ 2 + 1 : ℕ) : ℝ) ≤ (X : ℝ) ^ 4 := by
                      have hX10R : (10 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX10
                      have hnR : (n : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hn2
                      have hn2R : (n : ℝ) ^ 2 ≤ 4 * (X : ℝ) ^ 2 := by
                        calc (n : ℝ) ^ 2 ≤ (2 * (X : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg n) hnR 2
                          _ = 4 * (X : ℝ) ^ 2 := by ring
                      have hX2 : (100 : ℝ) ≤ (X : ℝ) ^ 2 := by
                        calc (100 : ℝ) = (10 : ℝ) ^ 2 := by norm_num
                          _ ≤ (X : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hX10R 2
                      have hX4 : 5 * (X : ℝ) ^ 2 ≤ (X : ℝ) ^ 4 := by
                        calc 5 * (X : ℝ) ^ 2 ≤ (X : ℝ) ^ 2 * (X : ℝ) ^ 2 :=
                              mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
                          _ = (X : ℝ) ^ 4 := by ring
                      push_cast
                      linarith
                    have h1 := Real.log_le_log (by positivity) hle
                    rw [Real.log_pow] at h1
                    simpa using h1
            have hsum_nn : 0 ≤ ∑ p ∈ Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => X < p ∧ c < (p : ℝ)),
                Real.log (p : ℝ) := Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p
            calc _ ≤ 15 * (4 * Real.log (X : ℝ)) :=
                  mul_le_mul hW_le hsum_le hsum_nn (by norm_num)
              _ = 60 * Real.log (X : ℝ) := by ring
          · rw [ite_eq_right hnB]
            by_cases hg : goodInt y₀ (n : ℤ)
            · have hsq : Squarefree (n ^ 2 + 1) := by
                by_contra hnsq
                exact hnB (Finset.mem_filter.mpr ⟨hn, hg, hnsq⟩)
              have hemp : Finset.filter (s := (n ^ 2 + 1).primeFactors) (fun p : ℕ => X < p ∧ c < (p : ℝ)) = ∅ := by
                rw [Finset.filter_eq_empty_iff]
                intro p hp ⟨hpx, hpc⟩
                exact not_lt_of_ge (hNone n hn hg hsq p hp hpx) hpc
              rw [hemp, Finset.sum_empty, mul_zero]
            · have hW0 : sfWeight y₀ X n = 0 := by simp [sfWeight, hg]
              rw [hW0, zero_mul]
        unfold primeMass
        calc _ ≤ ∑ n ∈ Finset.Ioc X (2 * X), if n ∈ BadN then 60 * Real.log (X : ℝ) else 0 :=
              Finset.sum_le_sum hterm
          _ = (BadN.card : ℝ) * (60 * Real.log (X : ℝ)) := by
              rw [← Finset.sum_filter]
              have hEq : (Finset.Ioc X (2 * X)).filter (fun n : ℕ => n ∈ BadN) = BadN := by
                ext n; simp only [Finset.mem_filter, and_iff_right_iff_imp]
                exact fun h => (Finset.mem_filter.mp h).1
              rw [hEq, Finset.sum_const, nsmul_eq_mul]
      have hCard_le : BadN.card ≤ Flagged.card := by
        refine Finset.card_le_card_of_injOn (fun n : ℕ => n / 2) ?_ ?_
        · intro n hn
          obtain ⟨hnI, hg, hnsq⟩ := Finset.mem_filter.mp hn
          obtain ⟨hn_gt, hn_le⟩ := Finset.mem_Ioc.mp hnI
          have hn_even : n % 2 = 0 := Nat.even_iff.mp (goodInt_even hg)
          have hn2 : n = 2 * (n / 2) := by omega
          have hkI : n / 2 ∈ Finset.Ioc (X / 2) X := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
          obtain ⟨q, hqP, hq2⟩ := exists_prime_sq_dvd_of_not_squarefree (by positivity) hnsq
          have hqy : y₀ < q := by
            by_contra hle
            exact goodInt_no_small_prime_sq_dvd hg hqP (Nat.le_of_not_gt hle) hq2
          have hqX : q ≤ 2 * X := by
            have hqsq : q ^ 2 ≤ (2 * X) ^ 2 + 1 :=
              (Nat.le_of_dvd (by positivity) hq2).trans
                (Nat.add_le_add_right (Nat.pow_le_pow_left hn_le 2) 1)
            by_contra hgt
            have hge : 2 * X + 1 ≤ q := by omega
            have hsq1 : (2 * X + 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hge 2
            have hsq2 : (2 * X + 1) ^ 2 = (2 * X) ^ 2 + 4 * X + 1 := by ring
            omega
          have hq4 : q ^ 2 ∣ 4 * (n / 2) ^ 2 + 1 := by
            have heq : 4 * (n / 2) ^ 2 + 1 = n ^ 2 + 1 := by
              conv_rhs => rw [hn2]
              ring
            rw [heq]
            exact hq2
          exact Finset.mem_filter.mpr ⟨hkI, ⟨q, Finset.mem_filter.mpr
            ⟨Finset.mem_Ioc.mpr ⟨hqy, hqX⟩, hqP, hq4⟩⟩⟩
        · intro n₁ hn₁ n₂ hn₂ heq
          have h1 : n₁ % 2 = 0 := Nat.even_iff.mp (goodInt_even (Finset.mem_filter.mp hn₁).2.1)
          have h2 : n₂ % 2 = 0 := Nat.even_iff.mp (goodInt_even (Finset.mem_filter.mp hn₂).2.1)
          dsimp only at heq
          omega
      have hSq : (Flagged.card : ℝ) ≤ C_sq * ((X : ℝ) / (y₀ : ℝ) + (X : ℝ) ^ (2 / 3 : ℝ)) :=
        hSqTail X y₀ (by omega) hy₀_ge2
      have hMass_up : primeMass X (sfWeight y₀ X) (fun p => c < (p : ℝ)) ≤
          (2 / 1000000) * ((X : ℝ) * Real.log (X : ℝ)) := by
        have hBadR : (BadN.card : ℝ) ≤ (Flagged.card : ℝ) := by exact_mod_cast hCard_le
        have hx23 : (X : ℝ) ^ (2 / 3 : ℝ) = (X : ℝ) ^ (-(1 / 3 : ℝ)) * (X : ℝ) := by
          calc (X : ℝ) ^ (2 / 3 : ℝ) = (X : ℝ) ^ (-(1 / 3 : ℝ) + (1 : ℝ)) := by norm_num
            _ = (X : ℝ) ^ (-(1 / 3 : ℝ)) * (X : ℝ) ^ (1 : ℝ) := Real.rpow_add hX0 _ _
            _ = (X : ℝ) ^ (-(1 / 3 : ℝ)) * (X : ℝ) := by rw [Real.rpow_one]
        calc primeMass X (sfWeight y₀ X) (fun p => c < (p : ℝ))
            ≤ (BadN.card : ℝ) * (60 * Real.log (X : ℝ)) := hMass_le
          _ ≤ (Flagged.card : ℝ) * (60 * Real.log (X : ℝ)) :=
              mul_le_mul_of_nonneg_right hBadR (by positivity)
          _ ≤ (C_sq * ((X : ℝ) / (y₀ : ℝ) + (X : ℝ) ^ (2 / 3 : ℝ))) * (60 * Real.log (X : ℝ)) :=
              mul_le_mul_of_nonneg_right hSq (by positivity)
          _ = (60 * C_sq / (y₀ : ℝ) + 60 * C_sq * (X : ℝ) ^ (-(1 / 3 : ℝ))) *
                ((X : ℝ) * Real.log (X : ℝ)) := by
              rw [hx23]; ring
          _ ≤ (1 / 1000000 + 1 / 1000000) * ((X : ℝ) * Real.log (X : ℝ)) :=
              mul_le_mul_of_nonneg_right (add_le_add hC_div_y₀ hTailSm) (mul_nonneg hX0.le hlogX_pos.le)
          _ = (2 / 1000000) * ((X : ℝ) * Real.log (X : ℝ)) := by ring
      have hpos : 0 < (X : ℝ) * Real.log (X : ℝ) := mul_pos hX0 hlogX_pos
      linarith [hpos, hTailLower, hMass_up]
    obtain ⟨n, hnIoc, hg, hsq, p, hp_pf, hpX, hpc⟩ := hexists
    obtain ⟨hn_gt, hn_le⟩ := Finset.mem_Ioc.mp hnIoc
    obtain ⟨hp_prime, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp_pf
    let m : ℕ := (n ^ 2 + 1) / p
    have hpm : n ^ 2 + 1 = p * m := (Nat.mul_div_cancel' hp_dvd).symm
    have hm_gt1 : 1 < m := by
      have h5 : 5 ∣ p * m := hpm ▸ goodInt_five_dvd hg
      have h5p : ¬ (5 ∣ p) := by
        intro h
        have h5eq : 5 = p := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp_prime).mp h
        omega
      have h5m : 5 ∣ m := ((by norm_num : Nat.Prime 5).dvd_mul.mp h5).resolve_left h5p
      have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 => by
        rw [hm0, mul_zero] at hpm
        exact Nat.succ_ne_zero _ hpm
      have h5le : 5 ≤ m := Nat.le_of_dvd hm_pos h5m
      omega
    refine ⟨n, p, m, hn_gt, hn_le, goodInt_even hg, hp_prime, hm_gt1, hpm, hsq, ?_⟩
    have hn_leR : (n : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hn_le
    have hR_lt : ((n ^ 1323 : ℕ) : ℝ) < ((p ^ 1000 : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast (n : ℝ), ← Real.rpow_natCast (p : ℝ)]
      have h1 : (n : ℝ) ^ ((1323 : ℕ) : ℝ) ≤ (2 * (X : ℝ)) ^ ((1323 : ℕ) : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg n) hn_leR (Nat.cast_nonneg _)
      have h2 : (2 * (X : ℝ)) ^ ((1323 : ℕ) : ℝ) ≤ c ^ ((1000 : ℕ) : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hX0.le, Real.rpow_natCast (2 : ℝ) 1323]
        calc (2 : ℝ) ^ (1323 : ℕ) * (X : ℝ) ^ ((1323 : ℕ) : ℝ)
            ≤ (X : ℝ) ^ (1 / 100 : ℝ) * (X : ℝ) ^ ((1323 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right hGap (Real.rpow_nonneg hX0.le _)
          _ = (X : ℝ) ^ (132301 / 100 : ℝ) := by
              rw [← Real.rpow_add hX0]; congr 1; norm_num
          _ = c ^ ((1000 : ℕ) : ℝ) := by
              dsimp only [c]; rw [← Real.rpow_mul hX0.le]; congr 1; norm_num
      have h3 : c ^ ((1000 : ℕ) : ℝ) < (p : ℝ) ^ ((1000 : ℕ) : ℝ) :=
        Real.rpow_lt_rpow (Real.rpow_nonneg hX0.le _) hpc (by norm_num)
      exact (h1.trans h2).trans_lt h3
    exact_mod_cast hR_lt
  rw [Filter.eventually_atTop] at hAll
  obtain ⟨X₀, hX₀⟩ := hAll
  exact ⟨max X₀ 3, le_max_right _ _, fun X hX => (hX₀ X ((le_max_left _ _).trans hX)).2⟩

end
