import Mathlib
import Conjectures.Goldbach.SingleNMajorMainAndSieveL2

/-!
# Fourth-power root counts, Selberg sieve L2 moment, and singular series bounds

Adapts the three-zone prime split and Euler-product singular series estimates from
`SingleNMajorMainAndSieveL2` to fourth-power shifts `N - 2 m^4`.
-/

namespace Conjectures.Goldbach.SingleNFourthPowerShiftEightGrh.FourthRootSieveL2

open scoped BigOperators
open Finset Filter Topology
open Conjectures.Goldbach.SingleNMajorMainAndSieveL2Aux

noncomputable section

/-! ## Section 1: Fourth-power root counts mod `d` and residue class counting -/

def fourthRootCount (K d : ℕ) : ℕ :=
  ((Finset.range d).filter (fun x => (x ^ 4) % d = K % d)).card

lemma fourthRootCount_one (K : ℕ) : fourthRootCount K 1 = 1 := by
  simp [fourthRootCount, Nat.mod_one]

lemma fourthRootCount_eq_zmod_card (K d : ℕ) [NeZero d] :
    fourthRootCount K d = (Finset.univ.filter (fun x : ZMod d => x ^ 4 = (K : ZMod d))).card := by
  unfold fourthRootCount
  refine Finset.card_bij (fun x _ => (x : ZMod d)) ?_ ?_ ?_
  · intro x hx
    obtain ⟨_, hmod⟩ := Finset.mem_filter.mp hx
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
    exact hmod
  · intro a ha b hb hab
    have ha' := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have hb' := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    have h1 : a % d = b % d := (ZMod.natCast_eq_natCast_iff a b d).mp hab
    rwa [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h1
  · intro y hy
    have hy' := (Finset.mem_filter.mp hy).2
    refine ⟨y.val, ?_, ZMod.natCast_zmod_val y⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_range.mpr (ZMod.val_lt y), ?_⟩
    change (y.val ^ 4) ≡ K [MOD d]
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, ZMod.natCast_zmod_val]
    exact hy'

lemma fourthRootCount_prime_le (K p : ℕ) (hp : p.Prime) : fourthRootCount K p ≤ 4 := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [fourthRootCount_eq_zmod_card]
  set P : Polynomial (ZMod p) := Polynomial.X ^ 4 - Polynomial.C (K : ZMod p)
  have hdeg : P.natDegree = 4 := Polynomial.natDegree_X_pow_sub_C (K : ZMod p)
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  set S := Finset.univ.filter (fun x : ZMod p => x ^ 4 = (K : ZMod p))
  have hsub : S ⊆ P.roots.toFinset := by
    intro x hx
    have hx4 : x ^ 4 = (K : ZMod p) := (Finset.mem_filter.mp hx).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
    simp [P, hx4]
  calc S.card ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ = 4 := hdeg

lemma fourthRootCount_three_le (K : ℕ) : fourthRootCount K 3 ≤ 2 := by
  unfold fourthRootCount
  have hlt : K % 3 < 3 := Nat.mod_lt K (by norm_num)
  interval_cases h : K % 3 <;> decide

lemma fourthRootCount_mul (K a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    fourthRootCount K (a * b) = fourthRootCount K a * fourthRootCount K b := by
  haveI : NeZero a := ⟨ha.ne'⟩
  haveI : NeZero b := ⟨hb.ne'⟩
  haveI : NeZero (a * b) := ⟨(Nat.mul_pos ha hb).ne'⟩
  rw [fourthRootCount_eq_zmod_card, fourthRootCount_eq_zmod_card, fourthRootCount_eq_zmod_card]
  rw [← Finset.card_product]
  let eCR := ZMod.chineseRemainder hab
  refine Finset.card_bij (fun x _ => eCR x) ?_ ?_ ?_
  · intro x hx
    have hx4 : x ^ 4 = (K : ZMod (a * b)) := (Finset.mem_filter.mp hx).2
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
    have hmap : eCR (x ^ 4) = eCR (K : ZMod (a * b)) := congrArg eCR hx4
    rw [map_pow, map_natCast] at hmap
    exact ⟨⟨Finset.mem_univ _, congrArg Prod.fst hmap⟩, ⟨Finset.mem_univ _, congrArg Prod.snd hmap⟩⟩
  · intro x _ y _ hxy
    exact eCR.injective hxy
  · intro p hp
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
    refine ⟨eCR.symm p, ?_, eCR.apply_symm_apply p⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    apply eCR.injective
    rw [map_pow, map_natCast, eCR.apply_symm_apply]
    exact Prod.ext hp.1.2 hp.2.2

lemma fourthRootCount_eq_prod_primes (K d : ℕ) (hd0 : 0 < d) (hsq : Squarefree d) :
    fourthRootCount K d = ∏ p ∈ d.primeFactors, fourthRootCount K p := by
  have hprod : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hsq
  have hmain : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      fourthRootCount K (∏ p ∈ s, p) = ∏ p ∈ s, fourthRootCount K p := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp [fourthRootCount_one]
    | @insert p s hps ih =>
      intro hall
      have hp : p.Prime := hall p (Finset.mem_insert_self p s)
      have hs : ∀ q ∈ s, q.Prime := fun q hq => hall q (Finset.mem_insert_of_mem hq)
      rw [Finset.prod_insert hps, Finset.prod_insert hps]
      have hcop : p.Coprime (∏ q ∈ s, q) := by
        apply Nat.Coprime.prod_right
        intro q hq
        have hqp : q.Prime := hs q hq
        exact (hp.coprime_iff_not_dvd).mpr fun hdvd =>
          hps ((Nat.prime_dvd_prime_iff_eq hp hqp).mp hdvd ▸ hq)
      have hprod_pos : 0 < ∏ q ∈ s, q := Finset.prod_pos fun q hq => (hs q hq).pos
      rw [fourthRootCount_mul K p _ hp.pos hprod_pos hcop, ih hs]
  conv_lhs => rw [← hprod]
  exact hmain d.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)

lemma fourthRootCount_le_four_pow (K d : ℕ) (hd0 : 0 < d) (hsq : Squarefree d) :
    fourthRootCount K d ≤ 4 ^ d.primeFactors.card := by
  rw [fourthRootCount_eq_prod_primes K d hd0 hsq]
  calc ∏ p ∈ d.primeFactors, fourthRootCount K p
      ≤ ∏ _p ∈ d.primeFactors, 4 := Finset.prod_le_prod' fun p hp =>
        fourthRootCount_prime_le K p (Nat.prime_of_mem_primeFactors hp)
    _ = 4 ^ d.primeFactors.card := by rw [Finset.prod_const]

lemma card_Icc_mod_eq_ge (M d r : ℕ) (hd : 0 < d) (hr : r < d) :
    M / d ≤ ((Finset.Icc 1 M).filter (fun m => m % d = r)).card := by
  let f : ℕ → ℕ := fun q => if r = 0 then (q + 1) * d else q * d + r
  have hinj : Set.InjOn f ↑(Finset.range (M / d)) := by
    intro q1 _ q2 _ heq
    dsimp only [f] at heq
    split_ifs at heq
    · have := Nat.eq_of_mul_eq_mul_right hd heq; omega
    · have := congrArg (· / d) heq
      have h1 : (q1 * d + r) / d = q1 := by
        rw [mul_comm q1 d, Nat.mul_add_div hd, Nat.div_eq_of_lt hr, add_zero]
      have h2 : (q2 * d + r) / d = q2 := by
        rw [mul_comm q2 d, Nat.mul_add_div hd, Nat.div_eq_of_lt hr, add_zero]
      omega
  have hmaps : ∀ q ∈ Finset.range (M / d), f q ∈ (Finset.Icc 1 M).filter (fun m => m % d = r) := by
    intro q hq
    have hqlt : q < M / d := Finset.mem_range.mp hq
    have hmul_le : (M / d) * d ≤ M := Nat.div_mul_le_self M d
    rw [Finset.mem_filter, Finset.mem_Icc]
    dsimp only [f]
    split_ifs with hr0
    · refine ⟨⟨by nlinarith, ?_⟩, ?_⟩
      · exact (Nat.mul_le_mul_right d (Nat.succ_le_of_lt hqlt)).trans hmul_le
      · rw [hr0, Nat.mul_mod_left]
    · refine ⟨⟨by omega, ?_⟩, ?_⟩
      · have h1 : (q + 1) * d ≤ M := (Nat.mul_le_mul_right d (Nat.succ_le_of_lt hqlt)).trans hmul_le
        rw [Nat.add_mul, one_mul] at h1
        omega
      · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
  calc M / d = (Finset.range (M / d)).card := (Finset.card_range _).symm
    _ ≤ ((Finset.Icc 1 M).filter (fun m => m % d = r)).card :=
        Finset.card_le_card_of_injOn f hmaps hinj

lemma card_Icc_fourth_dvd_eq_sum (M K d : ℕ) (hd : 0 < d) (hM4 : M ^ 4 ≤ K) :
    ((Finset.Icc 1 M).filter (fun m => d ∣ (K - m ^ 4))).card =
      ∑ r ∈ (Finset.range d).filter (fun x => (x ^ 4) % d = K % d),
        ((Finset.Icc 1 M).filter (fun m => m % d = r)).card := by
  set R := (Finset.range d).filter (fun x => (x ^ 4) % d = K % d)
  have heq : (Finset.Icc 1 M).filter (fun m => d ∣ (K - m ^ 4)) =
      R.biUnion (fun r => (Finset.Icc 1 M).filter (fun m => m % d = r)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_biUnion, R, Finset.mem_range]
    constructor
    · rintro ⟨hIcc, hdvd⟩
      have hmM : m ≤ M := (Finset.mem_Icc.mp hIcc).2
      have hm4K : m ^ 4 ≤ K := (Nat.pow_le_pow_left hmM 4).trans hM4
      have hmod : m ^ 4 % d = K % d := (Nat.modEq_iff_dvd' hm4K).mpr hdvd
      refine ⟨m % d, ⟨Nat.mod_lt m hd, ?_⟩, hIcc, rfl⟩
      rw [← Nat.pow_mod]
      exact hmod
    · rintro ⟨r, ⟨_, hr4⟩, hIcc, hmr⟩
      refine ⟨hIcc, ?_⟩
      have hmM : m ≤ M := (Finset.mem_Icc.mp hIcc).2
      have hm4K : m ^ 4 ≤ K := (Nat.pow_le_pow_left hmM 4).trans hM4
      apply (Nat.modEq_iff_dvd' hm4K).mp
      change m ^ 4 % d = K % d
      rw [Nat.pow_mod, hmr]
      exact hr4
  rw [heq, Finset.card_biUnion]
  intro r1 _ r2 _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro m hm1 hm2
  exact hne ((Finset.mem_filter.mp hm1).2.symm.trans (Finset.mem_filter.mp hm2).2)

lemma card_Icc_fourth_dvd_sub_main_le (M K d : ℕ) (hd : 0 < d) (hM4 : M ^ 4 ≤ K) :
    |(((Finset.Icc 1 M).filter (fun m => d ∣ (K - m ^ 4))).card : ℝ) -
      ((M : ℝ) / (d : ℝ)) * (fourthRootCount K d : ℝ)| ≤ (fourthRootCount K d : ℝ) := by
  set R := (Finset.range d).filter (fun x => (x ^ 4) % d = K % d)
  have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
  have hsum_eq : (((Finset.Icc 1 M).filter (fun m => d ∣ (K - m ^ 4))).card : ℝ) =
      ∑ r ∈ R, (((Finset.Icc 1 M).filter (fun m => m % d = r)).card : ℝ) := by
    rw [card_Icc_fourth_dvd_eq_sum M K d hd hM4, Nat.cast_sum]
  have hmain_eq : ((M : ℝ) / (d : ℝ)) * (fourthRootCount K d : ℝ) =
      ∑ _r ∈ R, ((M : ℝ) / (d : ℝ)) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
  rw [hsum_eq, hmain_eq, ← Finset.sum_sub_distrib]
  calc |∑ r ∈ R, ((((Finset.Icc 1 M).filter (fun m => m % d = r)).card : ℝ) - (M : ℝ) / (d : ℝ))|
      ≤ ∑ r ∈ R, |(((Finset.Icc 1 M).filter (fun m => m % d = r)).card : ℝ) - (M : ℝ) / (d : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ R, (1 : ℝ) := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hrlt : r < d := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
        have hlo_nat : M / d ≤ ((Finset.Icc 1 M).filter (fun m => m % d = r)).card :=
          card_Icc_mod_eq_ge M d r hd hrlt
        have hhi_nat : ((Finset.Icc 1 M).filter (fun m => m % d = r)).card ≤ M / d + 1 := by
          have h := card_Icc_mod_eq_le M d r hd
          rwa [Nat.mod_eq_of_lt hrlt] at h
        have hlo : ((M / d : ℕ) : ℝ) ≤ (((Finset.Icc 1 M).filter (fun m => m % d = r)).card : ℝ) := by
          exact_mod_cast hlo_nat
        have hhi : (((Finset.Icc 1 M).filter (fun m => m % d = r)).card : ℝ) ≤ ((M / d : ℕ) : ℝ) + 1 := by
          exact_mod_cast hhi_nat
        have hq_lo : ((M / d : ℕ) : ℝ) ≤ (M : ℝ) / (d : ℝ) := by
          rw [le_div_iff₀ hdpos]
          exact_mod_cast Nat.div_mul_le_self M d
        have hq_hi : (M : ℝ) / (d : ℝ) ≤ ((M / d : ℕ) : ℝ) + 1 := by
          rw [div_le_iff₀ hdpos]
          have hlt := Nat.lt_div_mul_add (a := M) (b := d) hd
          have hcast : (M : ℝ) < ((M / d : ℕ) : ℝ) * (d : ℝ) + (d : ℝ) := by exact_mod_cast hlt
          linarith
        rw [abs_le]
        constructor <;> linarith
    _ = (fourthRootCount K d : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]; rfl

lemma card_Icc_fourth_dvd_le (M K d : ℕ) (hd : 0 < d) (hsq : Squarefree d) (hM4 : M ^ 4 ≤ K) :
    ((Finset.Icc 1 M).filter (fun m => d ∣ (K - m ^ 4))).card ≤
      (M / d + 1) * 4 ^ d.primeFactors.card := by
  rw [card_Icc_fourth_dvd_eq_sum M K d hd hM4]
  set R := (Finset.range d).filter (fun x => (x ^ 4) % d = K % d)
  calc ∑ r ∈ R, ((Finset.Icc 1 M).filter (fun m => m % d = r)).card
      ≤ ∑ _r ∈ R, (M / d + 1) := Finset.sum_le_sum fun r hr => by
        have hrlt : r < d := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
        have h := card_Icc_mod_eq_le M d r hd
        rwa [Nat.mod_eq_of_lt hrlt] at h
    _ = (M / d + 1) * fourthRootCount K d := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]; rfl
    _ ≤ (M / d + 1) * 4 ^ d.primeFactors.card :=
        Nat.mul_le_mul_left _ (fourthRootCount_le_four_pow K d hd hsq)

lemma card_Icc_fourth_dvd_le_real (M K d : ℕ) (hd : 0 < d) (hdM : d ≤ M)
    (hsq : Squarefree d) (hM4 : M ^ 4 ≤ K) :
    (((Finset.Icc 1 M).filter (fun m => d ∣ (K - m ^ 4))).card : ℝ) ≤
      2 * (M : ℝ) * ((4 : ℝ) ^ d.primeFactors.card) / (d : ℝ) := by
  have h1 : (((Finset.Icc 1 M).filter (fun m => d ∣ (K - m ^ 4))).card : ℝ) ≤
      ((M / d + 1 : ℕ) : ℝ) * ((4 : ℝ) ^ d.primeFactors.card) := by
    exact_mod_cast card_Icc_fourth_dvd_le M K d hd hsq hM4
  have hdiv : ((M / d + 1 : ℕ) : ℝ) ≤ 2 * (M : ℝ) / (d : ℝ) := by
    have hdR : (0 : ℝ) < (d : ℝ) := by positivity
    rw [le_div_iff₀ hdR]
    have hnat : (M / d) * d ≤ M := Nat.div_mul_le_self M d
    have h2 : (M / d + 1) * d ≤ 2 * M := by rw [Nat.add_mul, one_mul]; omega
    exact_mod_cast h2
  calc (((Finset.Icc 1 M).filter (fun m => d ∣ (K - m ^ 4))).card : ℝ)
      ≤ ((M / d + 1 : ℕ) : ℝ) * ((4 : ℝ) ^ d.primeFactors.card) := h1
    _ ≤ (2 * (M : ℝ) / (d : ℝ)) * ((4 : ℝ) ^ d.primeFactors.card) :=
        mul_le_mul_of_nonneg_right hdiv (by positivity)
    _ = 2 * (M : ℝ) * ((4 : ℝ) ^ d.primeFactors.card) / (d : ℝ) := by ring

/-! ## Section 2: Selberg sieve L2 moment for fourth-power shifts -/

lemma zone1_fourth_sum_sq_le (N M K z J : ℕ)
    (hKeq : N = 2 * K) (hM4K : M ^ 4 ≤ K) (hz4 : 4 ≤ z) (hJ1 : 1 ≤ J)
    (hzJ_pow : (z : ℝ) ^ J ≤ (M : ℝ))
    (hJ_ge : 2 * Real.exp 1 * (∑ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (12 : ℝ) / (p : ℝ)) ≤ (J : ℝ)) :
    ∑ m ∈ Finset.Icc 1 M, (zone1Prod (N - 2 * m ^ 4) z) ^ 2 ≤
      (1 + 2 * Real.exp 96) * (M : ℝ) := by
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  set U : Finset (Finset ℕ) :=
    (((Finset.Icc 5 z).filter Nat.Prime).powerset).filter (fun s => s.card ≤ J)
  have hA_sq_le : ∀ m ∈ Finset.Icc 1 M,
      (zone1Prod (N - 2 * m ^ 4) z) ^ 2 ≤
      1 + ∑ s ∈ U,
        if (∏ p ∈ s, p) ∣ (K - m ^ 4) then ∏ p ∈ s, ((12 : ℝ) / (p : ℝ)) else 0 := by
    intro m hm
    have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
    have hm4K : m ^ 4 ≤ K := (Nat.pow_le_pow_left hmM 4).trans hM4K
    set S := Finset.filter (fun p : ℕ => 5 ≤ p ∧ p ≤ z) (N - 2 * m ^ 4).primeFactors
    have hS_sub : S ⊆ (Finset.Icc 2 z).filter Nat.Prime := fun p hp => by
      obtain ⟨hpf, hp5, hpz⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hpz⟩, Nat.prime_of_mem_primeFactors hpf⟩
    have hS_sum : 2 * Real.exp 1 * (∑ p ∈ S, (12 : ℝ) / (p : ℝ)) ≤ (J : ℝ) := by
      have h1 : ∑ p ∈ S, (12 : ℝ) / (p : ℝ) ≤ ∑ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (12 : ℝ) / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ => by positivity)
      nlinarith [Real.exp_pos 1]
    have hA_step : (zone1Prod (N - 2 * m ^ 4) z) ^ 2 ≤
        ∏ p ∈ S, (1 + (12 : ℝ) / (p : ℝ)) := by
      dsimp only [zone1Prod]
      rw [← Finset.prod_pow]
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
      have hp5 : 5 ≤ p := (Finset.mem_filter.mp hp).2.1
      rw [← pow_mul]
      exact four_pow_one_add_le_one_add_twelve_div hp5
    have htrunc := prod_one_add_le_trunc_add_one (S := S) (f := fun p => (12 : ℝ) / (p : ℝ))
      (fun _ _ => by positivity) J hS_sum hJ1
    refine hA_step.trans (htrunc.trans ?_)
    gcongr
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
    intro s hs
    obtain ⟨hspow, hscard⟩ := Finset.mem_filter.mp hs
    have hssub : s ⊆ S := Finset.mem_powerset.mp hspow
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun p hp => ?_, hscard⟩, ?_⟩
    · obtain ⟨hpf, hp5, hpz⟩ := Finset.mem_filter.mp (hssub hp)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp5, hpz⟩, Nat.prime_of_mem_primeFactors hpf⟩
    · apply Finset.prod_primes_dvd
      · intro p hp
        exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hssub hp)).1).prime
      · intro p hp
        obtain ⟨hpf, hp5, _⟩ := Finset.mem_filter.mp (hssub hp)
        have hp_pr := Nat.prime_of_mem_primeFactors hpf
        have hdvd2 : p ∣ (2 * (K - m ^ 4)) := by
          have h := Nat.dvd_of_mem_primeFactors hpf
          have heq : N - 2 * m ^ 4 = 2 * (K - m ^ 4) := by omega
          rwa [heq] at h
        have hcop2 : p.Coprime 2 := (hp_pr.coprime_iff_not_dvd).mpr fun h => by
          have := Nat.le_of_dvd (by norm_num) h; omega
        exact hcop2.dvd_of_dvd_mul_left hdvd2
  calc ∑ m ∈ Finset.Icc 1 M, (zone1Prod (N - 2 * m ^ 4) z) ^ 2
      ≤ ∑ m ∈ Finset.Icc 1 M,
          (1 + ∑ s ∈ U, if (∏ p ∈ s, p) ∣ (K - m ^ 4) then ∏ p ∈ s, ((12 : ℝ) / (p : ℝ)) else 0) :=
        Finset.sum_le_sum hA_sq_le
    _ = (M : ℝ) + ∑ s ∈ U,
          (((Finset.Icc 1 M).filter (fun m => (∏ p ∈ s, p) ∣ (K - m ^ 4))).card : ℝ) *
            ∏ p ∈ s, ((12 : ℝ) / (p : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (M : ℝ) + ∑ s ∈ U, (2 * (M : ℝ)) * ∏ p ∈ s, ((48 : ℝ) / ((p : ℝ) ^ 2)) := by
        refine add_le_add le_rfl (Finset.sum_le_sum fun s hs => ?_)
        obtain ⟨hspow, hscard⟩ := Finset.mem_filter.mp hs
        have hssub := Finset.mem_powerset.mp hspow
        have hspr : ∀ p ∈ s, p.Prime := fun p hp => (Finset.mem_filter.mp (hssub hp)).2
        set D := ∏ p ∈ s, p
        have hD_pos : 0 < D := Finset.prod_pos fun p hp => (hspr p hp).pos
        have hD_sqf : Squarefree D := squarefree_prod_primes hspr
        have hD_pf : D.primeFactors = s := primeFactors_prod_primes hspr
        have hDcast : (D : ℝ) = ∏ p ∈ s, (p : ℝ) := by dsimp only [D]; push_cast; rfl
        have hD_le_M : D ≤ M := by
          have hDR : (D : ℝ) ≤ (M : ℝ) := by
            calc (D : ℝ) = ∏ p ∈ s, (p : ℝ) := hDcast
              _ ≤ ∏ _p ∈ s, (z : ℝ) := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p hp =>
                  by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp (hssub hp)).1).2
              _ = (z : ℝ) ^ s.card := by rw [Finset.prod_const]
              _ ≤ (z : ℝ) ^ J := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ z)) hscard
              _ ≤ (M : ℝ) := hzJ_pow
          exact_mod_cast hDR
        have hcnt := card_Icc_fourth_dvd_le_real M K D hD_pos hD_le_M hD_sqf hM4K
        rw [hD_pf] at hcnt
        calc (((Finset.Icc 1 M).filter (fun m => D ∣ (K - m ^ 4))).card : ℝ) *
              ∏ p ∈ s, ((12 : ℝ) / (p : ℝ))
            ≤ (2 * (M : ℝ) * ((4 : ℝ) ^ s.card) / (D : ℝ)) * ∏ p ∈ s, ((12 : ℝ) / (p : ℝ)) :=
              mul_le_mul_of_nonneg_right hcnt (Finset.prod_nonneg fun _ _ => by positivity)
          _ = (2 * (M : ℝ)) * ∏ p ∈ s, ((48 : ℝ) / ((p : ℝ) ^ 2)) := by
              have h4pow : (4 : ℝ) ^ s.card = ∏ _p ∈ s, (4 : ℝ) := (Finset.prod_const _).symm
              have hprod12 : (∏ p ∈ s, ((12 : ℝ) / (p : ℝ))) =
                  (∏ _p ∈ s, (12 : ℝ)) / (∏ p ∈ s, (p : ℝ)) :=
                Finset.prod_div_distrib (fun _ : ℕ => (12 : ℝ)) (fun p : ℕ => (p : ℝ))
              have hprod48 : (∏ p ∈ s, ((48 : ℝ) / ((p : ℝ) ^ 2))) =
                  (∏ _p ∈ s, (48 : ℝ)) / (∏ p ∈ s, (p : ℝ) ^ 2) :=
                Finset.prod_div_distrib (fun _ : ℕ => (48 : ℝ)) (fun p : ℕ => (p : ℝ) ^ 2)
              rw [hDcast, h4pow, hprod12, hprod48, Finset.prod_pow]
              have h48 : (∏ _p ∈ s, (4 : ℝ)) * (∏ _p ∈ s, (12 : ℝ)) = ∏ _p ∈ s, (48 : ℝ) := by
                rw [← Finset.prod_mul_distrib]; norm_num
              have hDne : (∏ p ∈ s, (p : ℝ)) ≠ 0 :=
                Finset.prod_ne_zero_iff.mpr fun p hp => by exact_mod_cast (hspr p hp).ne_zero
              field_simp [hDne]
              linarith [congrArg (fun x => (2 * (M : ℝ)) * x) h48]
    _ ≤ (M : ℝ) + 2 * (M : ℝ) * ∏ p ∈ (Finset.Icc 5 z).filter Nat.Prime, (1 + (48 : ℝ) / ((p : ℝ) ^ 2)) := by
        rw [← Finset.mul_sum]
        gcongr
        rw [Finset.prod_one_add]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
          (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
    _ ≤ (1 + 2 * Real.exp 96) * (M : ℝ) := by
        have hprod_le : ∏ p ∈ (Finset.Icc 5 z).filter Nat.Prime, (1 + (48 : ℝ) / ((p : ℝ) ^ 2)) ≤
            Real.exp 96 := by
          calc _ ≤ ∏ p ∈ (Finset.Icc 5 z).filter Nat.Prime, Real.exp ((48 : ℝ) / ((p : ℝ) ^ 2)) :=
                Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p _ => by
                  linarith [Real.add_one_le_exp ((48 : ℝ) / ((p : ℝ) ^ 2))]
            _ = Real.exp (∑ p ∈ (Finset.Icc 5 z).filter Nat.Prime, (48 : ℝ) / ((p : ℝ) ^ 2)) :=
                (Real.exp_sum ..).symm
            _ ≤ Real.exp 96 := by
                apply Real.exp_le_exp.mpr
                have hsub : (Finset.Icc 5 z).filter Nat.Prime ⊆ Finset.Icc 1 z := fun p hp => by
                  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
                  exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
                calc ∑ p ∈ (Finset.Icc 5 z).filter Nat.Prime, (48 : ℝ) / ((p : ℝ) ^ 2)
                    = 48 * ∑ p ∈ (Finset.Icc 5 z).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2) := by
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
                  _ ≤ 48 * ∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / ((n : ℝ) ^ 2) :=
                      mul_le_mul_of_nonneg_left
                        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by norm_num)
                  _ ≤ 48 * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le_two z) (by norm_num)
                  _ = 96 := by norm_num
        nlinarith

lemma zone2_fourth_sum_sq_le (N M K z L : ℕ)
    (hKeq : N = 2 * K) (hM4K : M ^ 4 ≤ K) (hz4 : 4 ≤ z) (hL4 : 4 ≤ L)
    (hL_le_log : (L : ℝ) ≤ Real.log (N : ℝ)) (hMlo : (Real.log (N : ℝ)) ^ 2 ≤ (M : ℝ))
    (hll10 : (10 : ℝ) ≤ Real.log (Real.log (N : ℝ)))
    (hz_ge : (Real.log (Real.log (N : ℝ))) ^ 20 / 2 ≤ (z : ℝ))
    (hzone2 : Real.exp 48 * 10240 ≤ (Real.log (Real.log (N : ℝ))) ^ 24) :
    ∑ m ∈ Finset.Icc 1 M, (zone2Prod (N - 2 * m ^ 4) z L) ^ 2 ≤
      (Real.exp 1 + 1) * (M : ℝ) := by
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  set P2all := (Finset.Ioc z L).filter Nat.Prime
  let Y : ℕ → ℝ := fun m =>
    ∑ p ∈ P2all, if p ∣ (K - m ^ 4) then (8 : ℝ) / (p : ℝ) else 0
  have hB_le_expY : ∀ m ∈ Finset.Icc 1 M, (zone2Prod (N - 2 * m ^ 4) z L) ^ 2 ≤ Real.exp (Y m) := by
    intro m hm
    have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
    have hm4K : m ^ 4 ≤ K := (Nat.pow_le_pow_left hmM 4).trans hM4K
    dsimp only [zone2Prod, Y]
    rw [← Finset.prod_pow, ← Finset.sum_filter]
    set S2 := Finset.filter (fun p : ℕ => z < p ∧ p ≤ L) (N - 2 * m ^ 4).primeFactors
    have hS2_sub : S2 ⊆ P2all.filter (fun p => p ∣ (K - m ^ 4)) := by
      intro p hp
      obtain ⟨hpf, hzlt, hpL⟩ := Finset.mem_filter.mp hp
      have hp_pr := Nat.prime_of_mem_primeFactors hpf
      have hp5 : 5 ≤ p := by omega
      have hdvd2 : p ∣ 2 * (K - m ^ 4) := by
        have h := Nat.dvd_of_mem_primeFactors hpf
        have heq : N - 2 * m ^ 4 = 2 * (K - m ^ 4) := by omega
        rwa [heq] at h
      have hcop2 : p.Coprime 2 := (hp_pr.coprime_iff_not_dvd).mpr fun h => by
        have := Nat.le_of_dvd (by norm_num) h; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hzlt, hpL⟩, hp_pr⟩,
        hcop2.dvd_of_dvd_mul_left hdvd2⟩
    calc ∏ p ∈ S2, ((1 + 1 / (((p : ℕ) : ℝ) - 2)) ^ 2) ^ 2
        ≤ ∏ p ∈ S2, Real.exp ((8 : ℝ) / (p : ℝ)) := by
          refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
          have hp5 : 5 ≤ p := by have := (Finset.mem_filter.mp hp).2.1; omega
          have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
          have hp2pos : (0 : ℝ) < (p : ℝ) - 2 := by linarith
          have hinv : 1 / ((p : ℝ) - 2) ≤ 2 / (p : ℝ) := by
            rw [div_le_div_iff₀ hp2pos (by linarith)]; linarith
          rw [← pow_mul]
          calc (1 + 1 / ((p : ℝ) - 2)) ^ 4
              ≤ (Real.exp (1 / ((p : ℝ) - 2))) ^ 4 :=
                pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / ((p : ℝ) - 2))]) 4
            _ = Real.exp (4 * (1 / ((p : ℝ) - 2))) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
            _ ≤ Real.exp (8 / (p : ℝ)) := by
                apply Real.exp_le_exp.mpr
                have h4eq : 4 * (2 / (p : ℝ)) = 8 / (p : ℝ) := by ring
                linarith
      _ = Real.exp (∑ p ∈ S2, (8 : ℝ) / (p : ℝ)) := (Real.exp_sum ..).symm
      _ ≤ Real.exp (∑ p ∈ P2all.filter (fun p => p ∣ (K - m ^ 4)), (8 : ℝ) / (p : ℝ)) :=
          Real.exp_le_exp.mpr (Finset.sum_le_sum_of_subset_of_nonneg hS2_sub fun _ _ _ => by positivity)
  have hY_pt : ∀ m, Real.exp (Y m) ≤ Real.exp 48 * (Real.log (Real.log (N : ℝ))) ^ 16 := by
    intro m
    have hY_le : Y m ≤ 16 * Real.log (Real.log (Real.log (N : ℝ))) + 48 := by
      have hsub : P2all ⊆ (Finset.Icc 2 L).filter Nat.Prime := fun p hp => by
        obtain ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, (Finset.mem_Ioc.mp hIoc).2⟩, hpr⟩
      have h1 : Y m ≤ 8 * ∑ p ∈ (Finset.Icc 2 L).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
        calc Y m ≤ ∑ p ∈ P2all, (8 : ℝ) / (p : ℝ) := Finset.sum_le_sum fun p _ => by
              split_ifs
              · exact le_rfl
              · positivity
          _ = 8 * ∑ p ∈ P2all, (1 : ℝ) / (p : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ 8 * ∑ p ∈ (Finset.Icc 2 L).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by norm_num)
      have h2 := sum_prime_inv_le L hL4
      have hlogL : Real.log (Real.log (L : ℝ)) ≤ Real.log (Real.log (Real.log (N : ℝ))) := by
        have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
        have hlogL_pos : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < L))
        exact Real.log_le_log hlogL_pos (Real.log_le_log hLpos hL_le_log)
      linarith
    calc Real.exp (Y m) ≤ Real.exp (16 * Real.log (Real.log (Real.log (N : ℝ))) + 48) :=
          Real.exp_le_exp.mpr hY_le
      _ = Real.exp 48 * Real.exp (16 * Real.log (Real.log (Real.log (N : ℝ)))) := by
          rw [Real.exp_add, mul_comm]
      _ = Real.exp 48 * (Real.log (Real.log (N : ℝ))) ^ 16 := by
          congr 1
          have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
          rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hll_pos]
  have hY_sq : ∑ m ∈ Finset.Icc 1 M, (Y m) ^ 2 ≤ 2560 * (M : ℝ) / ((z : ℝ) ^ 2) := by
    have hexp : ∑ m ∈ Finset.Icc 1 M, (Y m) ^ 2 =
        ∑ p ∈ P2all, ∑ q ∈ P2all,
          ((8 : ℝ) / (p : ℝ)) * ((8 : ℝ) / (q : ℝ)) *
            (((Finset.Icc 1 M).filter (fun m => p ∣ (K - m ^ 4) ∧ q ∣ (K - m ^ 4))).card : ℝ) := by
      have h1 : ∀ m, (Y m) ^ 2 = ∑ p ∈ P2all, ∑ q ∈ P2all,
          (if p ∣ (K - m ^ 4) ∧ q ∣ (K - m ^ 4) then ((8 : ℝ) / (p : ℝ)) * ((8 : ℝ) / (q : ℝ)) else 0) := by
        intro m
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by split_ifs <;> simp_all
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hexp]
    have hL2M : L * L ≤ M := by
      have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
      have : (L : ℝ) * (L : ℝ) ≤ (M : ℝ) := by nlinarith
      exact_mod_cast this
    have hsplit_pq : ∀ p ∈ P2all,
        ∑ q ∈ P2all, ((8 : ℝ) / (p : ℝ)) * ((8 : ℝ) / (q : ℝ)) *
          (((Finset.Icc 1 M).filter (fun m => p ∣ (K - m ^ 4) ∧ q ∣ (K - m ^ 4))).card : ℝ) ≤
        512 * (M : ℝ) / ((p : ℝ) ^ 3) +
          ∑ q ∈ P2all, 2048 * (M : ℝ) / (((p : ℝ) ^ 2) * ((q : ℝ) ^ 2)) := by
      intro p hp
      obtain ⟨hpIoc, hpPr⟩ := Finset.mem_filter.mp hp
      have hp_le_L : p ≤ L := (Finset.mem_Ioc.mp hpIoc).2
      have hpM : p ≤ M := by nlinarith
      have hdiag_term : ((8 : ℝ) / (p : ℝ)) * ((8 : ℝ) / (p : ℝ)) *
          (((Finset.Icc 1 M).filter (fun m => p ∣ (K - m ^ 4) ∧ p ∣ (K - m ^ 4))).card : ℝ) ≤
          512 * (M : ℝ) / ((p : ℝ) ^ 3) := by
        have hfilt : (Finset.Icc 1 M).filter (fun m => p ∣ (K - m ^ 4) ∧ p ∣ (K - m ^ 4)) =
            (Finset.Icc 1 M).filter (fun m => p ∣ (K - m ^ 4)) := by ext m; simp
        rw [hfilt]
        have hcnt := card_Icc_fourth_dvd_le_real M K p hpPr.pos hpM hpPr.squarefree hM4K
        rw [hpPr.primeFactors, Finset.card_singleton, pow_one] at hcnt
        calc ((8 : ℝ) / (p : ℝ)) * ((8 : ℝ) / (p : ℝ)) *
              (((Finset.Icc 1 M).filter (fun m => p ∣ (K - m ^ 4))).card : ℝ)
            ≤ ((8 : ℝ) / (p : ℝ)) * ((8 : ℝ) / (p : ℝ)) * (2 * (M : ℝ) * 4 / (p : ℝ)) :=
              mul_le_mul_of_nonneg_left hcnt (by positivity)
          _ = 512 * (M : ℝ) / ((p : ℝ) ^ 3) := by ring
      have hoff : ∀ q ∈ P2all, q ≠ p →
          ((8 : ℝ) / (p : ℝ)) * ((8 : ℝ) / (q : ℝ)) *
            (((Finset.Icc 1 M).filter (fun m => p ∣ (K - m ^ 4) ∧ q ∣ (K - m ^ 4))).card : ℝ) ≤
          2048 * (M : ℝ) / (((p : ℝ) ^ 2) * ((q : ℝ) ^ 2)) := by
        intro q hq hqp
        obtain ⟨hqIoc, hqPr⟩ := Finset.mem_filter.mp hq
        have hq_le_L : q ≤ L := (Finset.mem_Ioc.mp hqIoc).2
        have hcop : p.Coprime q := (hpPr.coprime_iff_not_dvd).mpr fun hdvd =>
          hqp ((Nat.prime_dvd_prime_iff_eq hpPr hqPr).mp hdvd).symm
        have hpq_le_M : p * q ≤ M := (Nat.mul_le_mul hp_le_L hq_le_L).trans hL2M
        have hpq_sqf : Squarefree (p * q) :=
          (Nat.squarefree_mul hcop).mpr ⟨hpPr.squarefree, hqPr.squarefree⟩
        have hfilt : (Finset.Icc 1 M).filter (fun m => p ∣ (K - m ^ 4) ∧ q ∣ (K - m ^ 4)) =
            (Finset.Icc 1 M).filter (fun m => p * q ∣ (K - m ^ 4)) := by
          ext m
          simp only [Finset.mem_filter, and_congr_right_iff]
          intro _
          exact ⟨fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2,
            fun h => ⟨(dvd_mul_right p q).trans h, (dvd_mul_left q p).trans h⟩⟩
        rw [hfilt]
        have hcnt := card_Icc_fourth_dvd_le_real M K (p * q) (Nat.mul_pos hpPr.pos hqPr.pos)
          hpq_le_M hpq_sqf hM4K
        have hpf : (p * q).primeFactors.card = 2 := by
          rw [Nat.primeFactors_mul hpPr.ne_zero hqPr.ne_zero, hpPr.primeFactors, hqPr.primeFactors,
            Finset.card_union_of_disjoint (by simp [Ne.symm hqp])]
          simp
        rw [hpf] at hcnt
        calc ((8 : ℝ) / (p : ℝ)) * ((8 : ℝ) / (q : ℝ)) *
              (((Finset.Icc 1 M).filter (fun m => p * q ∣ (K - m ^ 4))).card : ℝ)
            ≤ ((8 : ℝ) / (p : ℝ)) * ((8 : ℝ) / (q : ℝ)) * (2 * (M : ℝ) * 4 ^ 2 / ((p * q : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hcnt (by positivity)
          _ = 2048 * (M : ℝ) / (((p : ℝ) ^ 2) * ((q : ℝ) ^ 2)) := by push_cast; ring
      have hsum_er : ∑ q ∈ P2all,
          ((8 : ℝ) / (p : ℝ)) * ((8 : ℝ) / (q : ℝ)) *
            (((Finset.Icc 1 M).filter (fun m => p ∣ (K - m ^ 4) ∧ q ∣ (K - m ^ 4))).card : ℝ) =
          ((8 : ℝ) / (p : ℝ)) * ((8 : ℝ) / (p : ℝ)) *
            (((Finset.Icc 1 M).filter (fun m => p ∣ (K - m ^ 4) ∧ p ∣ (K - m ^ 4))).card : ℝ) +
          ∑ q ∈ P2all.erase p, ((8 : ℝ) / (p : ℝ)) * ((8 : ℝ) / (q : ℝ)) *
            (((Finset.Icc 1 M).filter (fun m => p ∣ (K - m ^ 4) ∧ q ∣ (K - m ^ 4))).card : ℝ) :=
        (Finset.add_sum_erase _ _ hp).symm
      rw [hsum_er]
      have h2 : ∑ q ∈ P2all.erase p, ((8 : ℝ) / (p : ℝ)) * ((8 : ℝ) / (q : ℝ)) *
          (((Finset.Icc 1 M).filter (fun m => p ∣ (K - m ^ 4) ∧ q ∣ (K - m ^ 4))).card : ℝ) ≤
          ∑ q ∈ P2all, 2048 * (M : ℝ) / (((p : ℝ) ^ 2) * ((q : ℝ) ^ 2)) := by
        calc _ ≤ ∑ q ∈ P2all.erase p, 2048 * (M : ℝ) / (((p : ℝ) ^ 2) * ((q : ℝ) ^ 2)) :=
              Finset.sum_le_sum fun q hq => hoff q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq)
          _ ≤ ∑ q ∈ P2all, 2048 * (M : ℝ) / (((p : ℝ) ^ 2) * ((q : ℝ) ^ 2)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset ..) fun _ _ _ => by positivity
      linarith
    calc ∑ p ∈ P2all, ∑ q ∈ P2all, _
        ≤ ∑ p ∈ P2all, (512 * (M : ℝ) / ((p : ℝ) ^ 3) +
            ∑ q ∈ P2all, 2048 * (M : ℝ) / (((p : ℝ) ^ 2) * ((q : ℝ) ^ 2))) :=
          Finset.sum_le_sum hsplit_pq
      _ = (512 * (M : ℝ)) * (∑ p ∈ P2all, (1 : ℝ) / ((p : ℝ) ^ 3)) +
          (2048 * (M : ℝ)) * (∑ p ∈ P2all, (1 : ℝ) / ((p : ℝ) ^ 2)) ^ 2 := by
          rw [Finset.sum_add_distrib]
          congr 1
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          · rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => by ring
      _ ≤ (512 * (M : ℝ)) * (1 / ((z : ℝ) ^ 2)) + (2048 * (M : ℝ)) * (1 / (z : ℝ)) ^ 2 := by
          have hcube : ∑ p ∈ P2all, (1 : ℝ) / ((p : ℝ) ^ 3) ≤ 1 / ((z : ℝ) ^ 2) :=
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) fun _ _ _ => by positivity).trans
              (sum_inv_cube_tail z L (by omega))
          have hsq : ∑ p ∈ P2all, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 / (z : ℝ) :=
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) fun _ _ _ => by positivity).trans
              (sum_inv_sq_tail z L (by omega))
          have hsq_nn : 0 ≤ ∑ p ∈ P2all, (1 : ℝ) / ((p : ℝ) ^ 2) := Finset.sum_nonneg fun _ _ => by positivity
          have hsq2 := pow_le_pow_left₀ hsq_nn hsq 2
          nlinarith
      _ = 2560 * (M : ℝ) / ((z : ℝ) ^ 2) := by ring
  have hsplit_m : ∀ m ∈ Finset.Icc 1 M,
      (zone2Prod (N - 2 * m ^ 4) z L) ^ 2 ≤
      Real.exp 1 + Real.exp 48 * (Real.log (Real.log (N : ℝ))) ^ 16 * (Y m) ^ 2 := by
    intro m hm
    have h1 := hB_le_expY m hm
    by_cases hY1 : Y m ≤ 1
    · have h2 : Real.exp (Y m) ≤ Real.exp 1 := Real.exp_le_exp.mpr hY1
      have h3 : 0 ≤ Real.exp 48 * (Real.log (Real.log (N : ℝ))) ^ 16 * (Y m) ^ 2 := by positivity
      linarith
    · have hYgt : 1 < Y m := not_le.mp hY1
      have hYsq1 : 1 ≤ (Y m) ^ 2 := by nlinarith
      have h2 := hY_pt m
      have h3 : Real.exp (Y m) ≤ Real.exp 48 * (Real.log (Real.log (N : ℝ))) ^ 16 * (Y m) ^ 2 := by
        nlinarith [Real.exp_pos 48, show 0 ≤ (Real.log (Real.log (N : ℝ))) ^ 16 by positivity]
      linarith [Real.exp_pos 1]
  calc ∑ m ∈ Finset.Icc 1 M, (zone2Prod (N - 2 * m ^ 4) z L) ^ 2
      ≤ ∑ m ∈ Finset.Icc 1 M,
          (Real.exp 1 + Real.exp 48 * (Real.log (Real.log (N : ℝ))) ^ 16 * (Y m) ^ 2) :=
        Finset.sum_le_sum hsplit_m
    _ = Real.exp 1 * (M : ℝ) +
        Real.exp 48 * (Real.log (Real.log (N : ℝ))) ^ 16 * ∑ m ∈ Finset.Icc 1 M, (Y m) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
          nsmul_eq_mul, mul_comm (M : ℝ), ← Finset.mul_sum]
    _ ≤ Real.exp 1 * (M : ℝ) +
        Real.exp 48 * (Real.log (Real.log (N : ℝ))) ^ 16 * (2560 * (M : ℝ) / ((z : ℝ) ^ 2)) := by
        gcongr
    _ ≤ (Real.exp 1 + 1) * (M : ℝ) := by
        have hz_sq_ge : (Real.log (Real.log (N : ℝ))) ^ 40 / 4 ≤ (z : ℝ) ^ 2 := by
          have h1 := pow_le_pow_left₀ (by positivity) hz_ge 2
          calc (Real.log (Real.log (N : ℝ))) ^ 40 / 4
              = ((Real.log (Real.log (N : ℝ))) ^ 20 / 2) ^ 2 := by ring
            _ ≤ (z : ℝ) ^ 2 := h1
        have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
        have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
        have hratio : Real.exp 48 * (Real.log (Real.log (N : ℝ))) ^ 16 * 2560 / ((z : ℝ) ^ 2) ≤ 1 := by
          rw [div_le_one (sq_pos_of_pos hz_pos)]
          have h40 : (Real.log (Real.log (N : ℝ))) ^ 40 =
              (Real.log (Real.log (N : ℝ))) ^ 16 * (Real.log (Real.log (N : ℝ))) ^ 24 := by ring
          nlinarith [pow_pos hll_pos 16]
        have hmul : Real.exp 48 * (Real.log (Real.log (N : ℝ))) ^ 16 * (2560 * (M : ℝ) / ((z : ℝ) ^ 2)) =
            (Real.exp 48 * (Real.log (Real.log (N : ℝ))) ^ 16 * 2560 / ((z : ℝ) ^ 2)) * (M : ℝ) := by ring
        rw [hmul]
        nlinarith

lemma sum_singular_fourth_sq_le :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∃ N₂ : ℕ, 10000 ≤ N₂ ∧
      ∀ N M : ℕ, N₂ ≤ N → Even N → (Real.log (N : ℝ)) ^ 2 ≤ (M : ℝ) → 5 * (2 * M ^ 4) < N →
        ∑ m ∈ Finset.Icc 1 M, (CentralSelberg.singular (N - 2 * m ^ 4)) ^ 2 ≤ C₂ * (M : ℝ) := by
  have ht_ll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have ht_lll : Tendsto (fun N : ℕ => Real.log (Real.log (Real.log (N : ℝ)))) atTop atTop :=
    Real.tendsto_log_atTop.comp ht_ll
  have hev_zJ : ∀ᶠ N : ℕ in atTop,
      (600 * Real.log (Real.log (Real.log (N : ℝ))) + 1500) *
        (20 * Real.log (Real.log (Real.log (N : ℝ))) + 1) ≤ 2 * Real.log (Real.log (N : ℝ)) := by
    filter_upwards [log_log_poly_lt_log 3 10000 (by norm_num) (by norm_num),
      ht_lll.eventually (eventually_ge_atTop (2 : ℝ))] with N hN h3
    nlinarith
  have hev_zone2 : ∀ᶠ N : ℕ in atTop,
      Real.exp 48 * 10240 ≤ (Real.log (Real.log (N : ℝ))) ^ 24 := by
    have hpow : Tendsto (fun N : ℕ => (Real.log (Real.log (N : ℝ))) ^ 24) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 24 ≠ 0)).comp ht_ll
    exact hpow.eventually (eventually_ge_atTop (Real.exp 48 * 10240))
  have hev_small : ∀ᶠ N : ℕ in atTop,
      (10 : ℝ) ≤ Real.log (Real.log (N : ℝ)) ∧
      (2 : ℝ) ≤ Real.log (Real.log (Real.log (N : ℝ))) ∧
      (Real.log (Real.log (N : ℝ))) ^ 20 + 2 ≤ Real.log (N : ℝ) := by
    have hll_log : Tendsto (fun N : ℕ => ((Real.log (Real.log (N : ℝ))) ^ 20 + 2) / Real.log (N : ℝ))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ => (Real.log u) ^ 20 / u) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 20 (by norm_num : (1 : ℝ) ≠ 0)
      have h2 : Tendsto (fun u : ℝ => (2 : ℝ) / u) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have h3 : Tendsto (fun u : ℝ => ((Real.log u) ^ 20 + 2) / u) atTop (𝓝 0) := by
        simpa [add_div] using h1.add h2
      exact h3.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    filter_upwards [ht_ll.eventually (eventually_ge_atTop (10 : ℝ)),
      ht_lll.eventually (eventually_ge_atTop (2 : ℝ)),
      hll_log.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      eventually_ge_atTop 10000] with N h1 h2 h3 h5
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    exact ⟨h1, h2, (div_le_one hlogN_pos).mp h3.le⟩
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hev_zJ.and (hev_zone2.and hev_small))
  refine ⟨4 * Real.exp 6 * Real.sqrt ((1 + 2 * Real.exp 96) * (Real.exp 1 + 1)), by positivity,
    max N₂ 10000, le_max_right .., ?_⟩
  intro N M hN hEven hMlo hMhi
  obtain ⟨hzJ, hzone2, hll10, hlll2, hzL⟩ := hN₂ N ((le_max_left ..).trans hN)
  have hN10000 : 10000 ≤ N := (le_max_right ..).trans hN
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    nlinarith
  obtain ⟨K, hNK⟩ := hEven
  have hKeq : N = 2 * K := by omega
  have hM4K : M ^ 4 ≤ K := by omega
  set L : ℕ := ⌊Real.log (N : ℝ)⌋₊
  set z : ℕ := ⌊(Real.log (Real.log (N : ℝ))) ^ 20⌋₊
  set J : ℕ := ⌊600 * Real.log (Real.log (Real.log (N : ℝ))) + 1400⌋₊
  have hz_ge : (Real.log (Real.log (N : ℝ))) ^ 20 / 2 ≤ (z : ℝ) := by
    have h1 : (Real.log (Real.log (N : ℝ))) ^ 20 - 1 < (z : ℝ) := Nat.sub_one_lt_floor _
    have h2 : (10 : ℝ) ^ 20 ≤ (Real.log (Real.log (N : ℝ))) ^ 20 :=
      pow_le_pow_left₀ (by norm_num) hll10 20
    linarith
  have hz4 : 4 ≤ z := by
    apply Nat.le_floor
    have h2 : (10 : ℝ) ^ 20 ≤ (Real.log (Real.log (N : ℝ))) ^ 20 :=
      pow_le_pow_left₀ (by norm_num) hll10 20
    push_cast
    linarith [show (4 : ℝ) ≤ 10 ^ 20 by norm_num]
  have hz_le_L : z ≤ L := Nat.floor_mono (by linarith)
  have hL4 : 4 ≤ L := hz4.trans hz_le_L
  have hL_le_log : (L : ℝ) ≤ Real.log (N : ℝ) :=
    Nat.floor_le (by linarith [Real.log_pos (show (1 : ℝ) < N by exact_mod_cast (by omega : 1 < N))])
  let A : ℕ → ℝ := fun m => zone1Prod (N - 2 * m ^ 4) z
  let B : ℕ → ℝ := fun m => zone2Prod (N - 2 * m ^ 4) z L
  have hpt : ∀ m ∈ Finset.Icc 1 M,
      (CentralSelberg.singular (N - 2 * m ^ 4)) ^ 2 ≤ 4 * Real.exp 6 * (A m * B m) := by
    intro m hm
    have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
    have hv_pos : 0 < N - 2 * m ^ 4 := by
      have : m ^ 4 ≤ M ^ 4 := Nat.pow_le_pow_left hmM 4
      omega
    have hv_le : N - 2 * m ^ 4 ≤ N := Nat.sub_le ..
    set v := N - 2 * m ^ 4
    unfold CentralSelberg.singular
    rw [← Finset.prod_pow]
    set P := v.primeFactors.filter (fun p : ℕ => 2 < p)
    set P3 := P.filter (fun p : ℕ => p = 3)
    set P1 := v.primeFactors.filter (fun p : ℕ => 5 ≤ p ∧ p ≤ z)
    set P2 := v.primeFactors.filter (fun p : ℕ => z < p ∧ p ≤ L)
    set P4 := v.primeFactors.filter (fun p : ℕ => L < p)
    have hP_sub : P ⊆ P3 ∪ (P1 ∪ (P2 ∪ P4)) := by
      intro p hp
      obtain ⟨hpf, hgt2⟩ := Finset.mem_filter.mp hp
      have hpr := Nat.prime_of_mem_primeFactors hpf
      by_cases h3 : p = 3
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h3⟩)
      · have hp5 : 5 ≤ p := by
          have := hpr.ne_one
          by_contra hlt
          have h4 : p = 4 := by omega
          subst h4
          exact (by decide : ¬ Nat.Prime 4) hpr
        apply Finset.mem_union_right
        by_cases h1 : p ≤ z
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpf, hp5, h1⟩)
        · apply Finset.mem_union_right
          by_cases h2 : p ≤ L
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpf, by omega, h2⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpf, by omega⟩)
    have hone_le : ∀ p ∈ P3 ∪ (P1 ∪ (P2 ∪ P4)), 1 ≤ (1 + 1 / ((p : ℝ) - 2)) ^ 2 := by
      intro p hp
      have hp_gt2 : 2 < p := by
        simp only [Finset.mem_union, Finset.mem_filter, P3, P, P1, P2, P4] at hp
        rcases hp with ⟨⟨_, h⟩, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h⟩ <;> omega
      have hpos : 0 ≤ 1 / ((p : ℝ) - 2) := by
        have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp_gt2
        positivity
      nlinarith
    have hdisj1 : Disjoint P3 (P1 ∪ (P2 ∪ P4)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h3 : p = 3 := (Finset.mem_filter.mp hp1).2
      simp only [Finset.mem_union, Finset.mem_filter, P1, P2, P4] at hp2
      rcases hp2 with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h⟩ <;> omega
    have hdisj2 : Disjoint P1 (P2 ∪ P4) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have hle : p ≤ z := (Finset.mem_filter.mp hp1).2.2
      simp only [Finset.mem_union, Finset.mem_filter, P2, P4] at hp2
      rcases hp2 with ⟨_, h, _⟩ | ⟨_, h⟩ <;> omega
    have hdisj3 : Disjoint P2 P4 := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have hle : p ≤ L := (Finset.mem_filter.mp hp1).2.2
      have hgt : L < p := (Finset.mem_filter.mp hp2).2
      omega
    have hP3_le : ∏ p ∈ P3, (1 + 1 / ((p : ℝ) - 2)) ^ 2 ≤ 4 := by
      by_cases hmem3 : 3 ∈ P3
      · have heq : P3 = {3} := by
          ext p; simp only [Finset.mem_singleton]
          exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => h ▸ hmem3⟩
        rw [heq]; norm_num
      · have hemp : P3 = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro p hp
          exact hmem3 ((Finset.mem_filter.mp hp).2 ▸ hp)
        rw [hemp]; norm_num
    have hP4_le : ∏ p ∈ P4, (1 + 1 / ((p : ℝ) - 2)) ^ 2 ≤ Real.exp 6 :=
      zone3_prod_bound N v hN10000 hv_pos hv_le
    have hA_nn : 0 ≤ A m := Finset.prod_nonneg fun _ _ => sq_nonneg _
    have hB_nn : 0 ≤ B m := Finset.prod_nonneg fun _ _ => sq_nonneg _
    calc ∏ p ∈ P, (1 + 1 / ((p : ℝ) - 2)) ^ 2
        ≤ ∏ p ∈ P3 ∪ (P1 ∪ (P2 ∪ P4)), (1 + 1 / ((p : ℝ) - 2)) ^ 2 :=
          Finset.prod_le_prod_of_subset_of_one_le₀ hP_sub (fun _ _ => sq_nonneg _)
            (fun p hp _ => hone_le p hp)
      _ = (∏ p ∈ P3, (1 + 1 / ((p : ℝ) - 2)) ^ 2) *
          (A m * (B m * ∏ p ∈ P4, (1 + 1 / ((p : ℝ) - 2)) ^ 2)) := by
          rw [Finset.prod_union hdisj1, Finset.prod_union hdisj2, Finset.prod_union hdisj3]
          dsimp only [A, B, zone1Prod, zone2Prod]
      _ ≤ 4 * (A m * (B m * Real.exp 6)) := by
          have hP4_nn : 0 ≤ ∏ p ∈ P4, (1 + 1 / ((p : ℝ) - 2)) ^ 2 := Finset.prod_nonneg fun _ _ => sq_nonneg _
          apply mul_le_mul hP3_le _ (mul_nonneg hA_nn (mul_nonneg hB_nn hP4_nn)) (by norm_num)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP4_le hB_nn) hA_nn
      _ = 4 * Real.exp 6 * (A m * B m) := by ring
  have hzJ_pow : (z : ℝ) ^ J ≤ (M : ℝ) := by
    have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
    have hlog_z : Real.log (z : ℝ) ≤ 20 * Real.log (Real.log (Real.log (N : ℝ))) := by
      have hz_le : (z : ℝ) ≤ (Real.log (Real.log (N : ℝ))) ^ 20 := Nat.floor_le (by positivity)
      calc Real.log (z : ℝ) ≤ Real.log ((Real.log (Real.log (N : ℝ))) ^ 20) := Real.log_le_log hz_pos hz_le
        _ = 20 * Real.log (Real.log (Real.log (N : ℝ))) := by rw [Real.log_pow]; norm_num
    have hJ_le : (J : ℝ) ≤ 600 * Real.log (Real.log (Real.log (N : ℝ))) + 1400 :=
      Nat.floor_le (by linarith)
    have hlog_prod : (J : ℝ) * Real.log (z : ℝ) ≤ Real.log (M : ℝ) := by
      have hM_log : 2 * Real.log (Real.log (N : ℝ)) ≤ Real.log (M : ℝ) := by
        have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
        have h := Real.log_le_log (sq_pos_of_pos hlogN_pos) hMlo
        rw [Real.log_pow] at h
        norm_num at h
        linarith
      have h1 : (J : ℝ) * Real.log (z : ℝ) ≤
          (600 * Real.log (Real.log (Real.log (N : ℝ))) + 1500) *
            (20 * Real.log (Real.log (Real.log (N : ℝ))) + 1) := by
        have hlogz_nn : 0 ≤ Real.log (z : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z))
        have hJ_nn : 0 ≤ (J : ℝ) := Nat.cast_nonneg J
        nlinarith
      exact h1.trans (hzJ.trans hM_log)
    rw [← Real.exp_log (pow_pos hz_pos J), ← Real.exp_log hM_pos]
    apply Real.exp_le_exp.mpr
    rwa [Real.log_pow]
  have hJ_ge : 2 * Real.exp 1 * (∑ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (12 : ℝ) / (p : ℝ)) ≤ (J : ℝ) := by
    have hsum := sum_prime_inv_le z hz4
    have hsum12 : ∑ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (12 : ℝ) / (p : ℝ) ≤
        24 * Real.log (Real.log (z : ℝ)) + 72 := by
      have h1 : ∑ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (12 : ℝ) / (p : ℝ) =
          12 * ∑ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      linarith
    have hllz : Real.log (Real.log (z : ℝ)) ≤ Real.log (Real.log (Real.log (N : ℝ))) + 4 := by
      have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
      have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
      have hlogz_le : Real.log (z : ℝ) ≤ 20 * Real.log (Real.log (Real.log (N : ℝ))) := by
        have hz_le : (z : ℝ) ≤ (Real.log (Real.log (N : ℝ))) ^ 20 := Nat.floor_le (by positivity)
        calc Real.log (z : ℝ) ≤ Real.log ((Real.log (Real.log (N : ℝ))) ^ 20) := Real.log_le_log hz_pos hz_le
          _ = 20 * Real.log (Real.log (Real.log (N : ℝ))) := by rw [Real.log_pow]; norm_num
      calc Real.log (Real.log (z : ℝ))
          ≤ Real.log (20 * Real.log (Real.log (Real.log (N : ℝ)))) := Real.log_le_log hlogz_pos hlogz_le
        _ = Real.log 20 + Real.log (Real.log (Real.log (Real.log (N : ℝ)))) :=
            Real.log_mul (by norm_num) (by linarith)
        _ ≤ Real.log (Real.log (Real.log (N : ℝ))) + 4 := by
            have h20 : Real.log 20 ≤ 4 := by
              rw [Real.log_le_iff_le_exp (by norm_num)]
              have hgt : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
              have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
              rw [h4]
              calc (20 : ℝ) ≤ (2.7 : ℝ) ^ 4 := by norm_num
                _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) hgt 4
            have hlog_le : Real.log (Real.log (Real.log (Real.log (N : ℝ)))) ≤
                Real.log (Real.log (Real.log (N : ℝ))) := by
              have h1 := Real.log_le_sub_one_of_pos (show 0 < Real.log (Real.log (Real.log (N : ℝ))) by linarith)
              linarith
            linarith
    have hJ_lo : 600 * Real.log (Real.log (Real.log (N : ℝ))) + 1399 ≤ (J : ℝ) := by
      have := Nat.sub_one_lt_floor (600 * Real.log (Real.log (Real.log (N : ℝ))) + 1400)
      linarith
    have he_lt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hsum_nn : 0 ≤ ∑ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (12 : ℝ) / (p : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    nlinarith
  have hJ1 : 1 ≤ J := by
    apply Nat.le_floor; push_cast; linarith
  have hZone1 : ∑ m ∈ Finset.Icc 1 M, (A m) ^ 2 ≤ (1 + 2 * Real.exp 96) * (M : ℝ) :=
    zone1_fourth_sum_sq_le N M K z J hKeq hM4K hz4 hJ1 hzJ_pow hJ_ge
  have hZone2 : ∑ m ∈ Finset.Icc 1 M, (B m) ^ 2 ≤ (Real.exp 1 + 1) * (M : ℝ) :=
    zone2_fourth_sum_sq_le N M K z L hKeq hM4K hz4 hL4 hL_le_log hMlo hll10 hz_ge hzone2
  have hCS : ∑ m ∈ Finset.Icc 1 M, A m * B m ≤
      Real.sqrt ((1 + 2 * Real.exp 96) * (Real.exp 1 + 1)) * (M : ℝ) := by
    have h1 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.Icc 1 M) A B
    have h2 : Real.sqrt (∑ m ∈ Finset.Icc 1 M, (A m) ^ 2) * Real.sqrt (∑ m ∈ Finset.Icc 1 M, (B m) ^ 2) ≤
        Real.sqrt ((1 + 2 * Real.exp 96) * (M : ℝ)) * Real.sqrt ((Real.exp 1 + 1) * (M : ℝ)) :=
      mul_le_mul (Real.sqrt_le_sqrt hZone1) (Real.sqrt_le_sqrt hZone2)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h3 : Real.sqrt ((1 + 2 * Real.exp 96) * (M : ℝ)) * Real.sqrt ((Real.exp 1 + 1) * (M : ℝ)) =
        Real.sqrt ((1 + 2 * Real.exp 96) * (Real.exp 1 + 1)) * (M : ℝ) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
      calc Real.sqrt (1 + 2 * Real.exp 96) * Real.sqrt (M : ℝ) *
            (Real.sqrt (Real.exp 1 + 1) * Real.sqrt (M : ℝ))
          = (Real.sqrt (1 + 2 * Real.exp 96) * Real.sqrt (Real.exp 1 + 1)) *
            (Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ)) := by ring
        _ = Real.sqrt ((1 + 2 * Real.exp 96) * (Real.exp 1 + 1)) * (M : ℝ) := by
            rw [← Real.sqrt_mul (by positivity), Real.mul_self_sqrt hM_pos.le]
    exact h1.trans (h2.trans_eq h3)
  calc ∑ m ∈ Finset.Icc 1 M, (CentralSelberg.singular (N - 2 * m ^ 4)) ^ 2
      ≤ ∑ m ∈ Finset.Icc 1 M, 4 * Real.exp 6 * (A m * B m) := Finset.sum_le_sum hpt
    _ = 4 * Real.exp 6 * ∑ m ∈ Finset.Icc 1 M, A m * B m := by rw [← Finset.mul_sum]
    _ ≤ 4 * Real.exp 6 * (Real.sqrt ((1 + 2 * Real.exp 96) * (Real.exp 1 + 1)) * (M : ℝ)) :=
        mul_le_mul_of_nonneg_left hCS (by positivity)
    _ = 4 * Real.exp 6 * Real.sqrt ((1 + 2 * Real.exp 96) * (Real.exp 1 + 1)) * (M : ℝ) := by ring

lemma sieve_fourth_conjunct_bound {W : ℝ → ℝ} {KW0 : ℝ} (hKW0 : 0 ≤ KW0)
    (hWnn : ∀ x, 0 ≤ W x) (hWbdd : ∀ x, |W x| ≤ KW0)
    {X₀ N M K : ℕ} (hN100 : 100 ≤ N) (h2X0 : 2 * X₀ ≤ N)
    (hKeq : N = 2 * K) (h2M4_lt : 5 * (2 * M ^ 4) < N)
    (hSelberg : ∀ v : ℕ, X₀ ≤ v → Even v →
      ((OAI.Problem337.PrimePairSieve.primePairs v).card : ℝ) * (Real.log (v : ℝ)) ^ 2 ≤
        4114 * (v : ℝ) * CentralSelberg.singular v)
    (m : ℕ) (hm : m ∈ Finset.Icc 1 M) :
    let θw : ℕ → ℝ := fun n => if Nat.Prime n then Real.log (n : ℝ) else 0
    let R_W : ℕ → ℝ := fun v =>
      ∑ p ∈ Finset.range (v + 1),
        (W ((p : ℝ) / (N : ℝ)) * θw p) * (W (((v - p : ℕ) : ℝ) / (N : ℝ)) * θw (v - p))
    0 ≤ CentralSelberg.singular (N - 2 * m ^ 4) ∧
      R_W (N - 2 * m ^ 4) ≤ (4 * 4114 * (KW0 ^ 2 + 1)) * (N : ℝ) * CentralSelberg.singular (N - 2 * m ^ 4) := by
  intro θw R_W
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
  have h2m4 : 5 * (2 * m ^ 4) < N :=
    (Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hmM 4))).trans_lt h2M4_lt
  set v := N - 2 * m ^ 4
  have hv_ge : N / 2 ≤ v := by omega
  have hv_le : v ≤ N := Nat.sub_le ..
  have hv_X0 : X₀ ≤ v := by omega
  have hv_even : Even v := ⟨K - m ^ 4, by omega⟩
  refine ⟨le_trans (by norm_num) (CentralSelberg.singular_one_le v), ?_⟩
  have hRW_le : R_W v ≤
      KW0 ^ 2 * ((OAI.Problem337.PrimePairSieve.primePairs v).card : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    dsimp only [R_W, θw]
    calc ∑ p ∈ Finset.range (v + 1), _
        ≤ ∑ p ∈ Finset.range (v + 1),
            if p ∈ OAI.Problem337.PrimePairSieve.primePairs v then
              KW0 ^ 2 * (Real.log (N : ℝ)) ^ 2
            else 0 := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpv : p ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
          by_cases hpP : p.Prime
          · by_cases hqP : (v - p).Prime
            · have hmem : p ∈ OAI.Problem337.PrimePairSieve.primePairs v :=
                Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpP.one_le, by have := hqP.one_le; omega⟩, hpP, hqP⟩
              rw [if_pos hmem, if_pos hpP, if_pos hqP]
              have hWp : W ((p : ℝ) / (N : ℝ)) ≤ KW0 := (le_abs_self _).trans (hWbdd _)
              have hWq : W (((v - p : ℕ) : ℝ) / (N : ℝ)) ≤ KW0 := (le_abs_self _).trans (hWbdd _)
              have hlp : Real.log (p : ℝ) ≤ Real.log (N : ℝ) :=
                Real.log_le_log (by exact_mod_cast hpP.pos) (by exact_mod_cast (hpv.trans hv_le))
              have hlq : Real.log ((v - p : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
                Real.log_le_log (by exact_mod_cast hqP.pos) (by exact_mod_cast ((Nat.sub_le v p).trans hv_le))
              have hlp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpP.one_le)
              have hlq_nn : 0 ≤ Real.log ((v - p : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hqP.one_le)
              have h1 : W ((p : ℝ) / (N : ℝ)) * Real.log (p : ℝ) ≤ KW0 * Real.log (N : ℝ) :=
                mul_le_mul hWp hlp hlp_nn hKW0
              have h2 : W (((v - p : ℕ) : ℝ) / (N : ℝ)) * Real.log ((v - p : ℕ) : ℝ) ≤ KW0 * Real.log (N : ℝ) :=
                mul_le_mul hWq hlq hlq_nn hKW0
              calc (W ((p : ℝ) / (N : ℝ)) * Real.log (p : ℝ)) *
                    (W (((v - p : ℕ) : ℝ) / (N : ℝ)) * Real.log ((v - p : ℕ) : ℝ))
                  ≤ (KW0 * Real.log (N : ℝ)) * (KW0 * Real.log (N : ℝ)) :=
                    mul_le_mul h1 h2 (mul_nonneg (hWnn _) hlq_nn) (mul_nonneg hKW0 (hlp_nn.trans hlp))
                _ = KW0 ^ 2 * (Real.log (N : ℝ)) ^ 2 := by ring
            · rw [if_neg hqP, mul_zero, mul_zero]; split_ifs
              · positivity
              · exact le_rfl
          · rw [if_neg hpP, mul_zero, zero_mul]; split_ifs
            · positivity
            · exact le_rfl
      _ = (((Finset.range (v + 1)).filter (· ∈ OAI.Problem337.PrimePairSieve.primePairs v)).card : ℝ) *
            (KW0 ^ 2 * (Real.log (N : ℝ)) ^ 2) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((OAI.Problem337.PrimePairSieve.primePairs v).card : ℝ) *
            (KW0 ^ 2 * (Real.log (N : ℝ)) ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast Finset.card_le_card fun p hp => (Finset.mem_filter.mp hp).2
      _ = KW0 ^ 2 * ((OAI.Problem337.PrimePairSieve.primePairs v).card : ℝ) * (Real.log (N : ℝ)) ^ 2 := by ring
  have hlog_cmp : (Real.log (N : ℝ)) ^ 2 ≤ 4 * (Real.log (v : ℝ)) ^ 2 := by
    have hv_sq : (N : ℝ) ≤ (v : ℝ) ^ 2 := by
      have hN2v : N ≤ 2 * v := by omega
      have hv50 : 50 ≤ v := by omega
      have : N ≤ v * v := by nlinarith
      exact_mod_cast (by simpa [sq] using this)
    have h1 : Real.log (N : ℝ) ≤ 2 * Real.log (v : ℝ) := by
      have h := Real.log_le_log hNpos hv_sq
      rw [Real.log_pow] at h; simpa using h
    have h2 := pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))) h1 2
    nlinarith
  have hsel := hSelberg v hv_X0 hv_even
  have hvN_R : (v : ℝ) ≤ (N : ℝ) := by exact_mod_cast hv_le
  have hsing_nn : 0 ≤ CentralSelberg.singular v := le_trans (by norm_num) (CentralSelberg.singular_one_le v)
  calc R_W v ≤ KW0 ^ 2 * ((OAI.Problem337.PrimePairSieve.primePairs v).card : ℝ) * (Real.log (N : ℝ)) ^ 2 := hRW_le
    _ ≤ KW0 ^ 2 * ((OAI.Problem337.PrimePairSieve.primePairs v).card : ℝ) * (4 * (Real.log (v : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hlog_cmp (by positivity)
    _ = 4 * KW0 ^ 2 * (((OAI.Problem337.PrimePairSieve.primePairs v).card : ℝ) * (Real.log (v : ℝ)) ^ 2) := by ring
    _ ≤ 4 * KW0 ^ 2 * (4114 * (v : ℝ) * CentralSelberg.singular v) :=
        mul_le_mul_of_nonneg_left hsel (by positivity)
    _ ≤ 4 * (KW0 ^ 2 + 1) * (4114 * (N : ℝ) * CentralSelberg.singular v) := by
        have h1 : 4114 * (v : ℝ) * CentralSelberg.singular v ≤ 4114 * (N : ℝ) * CentralSelberg.singular v :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvN_R (by norm_num)) hsing_nn
        nlinarith [sq_nonneg KW0, mul_nonneg (by positivity : 0 ≤ 4114 * (N : ℝ)) hsing_nn]
    _ = (4 * 4114 * (KW0 ^ 2 + 1)) * (N : ℝ) * CentralSelberg.singular v := by ring

/-! ## Section 3: Fourth-power singular series lower bound and discrepancy error -/

lemma fourth_prime_tail_factor (K p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    |((fourthRootCount K p : ℝ) - 1) / (((p : ℝ) - 1) ^ 2)| * ((p : ℝ) ^ (3 / 2 : ℝ)) ≤
      if p = 3 then 2 else if p = 5 then 3 else if p = 7 then 2 else if p = 11 then 2 else 1 := by
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hden_pos : 0 < ((p : ℝ) - 1) ^ 2 := by nlinarith
  have hq4 : fourthRootCount K p ≤ 4 := fourthRootCount_prime_le K p hp
  have habs3 : |(fourthRootCount K p : ℝ) - 1| ≤ 3 := by
    rw [abs_le]
    have hR : (fourthRootCount K p : ℝ) ≤ 4 := by exact_mod_cast hq4
    have hnn : (0 : ℝ) ≤ (fourthRootCount K p : ℝ) := Nat.cast_nonneg _
    constructor <;> linarith
  have hrpow32 : ((p : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (p : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast ((p : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hp_pos.le]
    norm_num
  rw [abs_div, abs_of_pos hden_pos, div_mul_eq_mul_div]
  split_ifs with h3 h5 h7 h11
  · subst h3
    norm_num at hrpow32
    have hq2 : fourthRootCount K 3 ≤ 2 := fourthRootCount_three_le K
    have habs1 : |(fourthRootCount K 3 : ℝ) - 1| ≤ 1 := by
      rw [abs_le]
      have hR : (fourthRootCount K 3 : ℝ) ≤ 2 := by exact_mod_cast hq2
      have hnn : (0 : ℝ) ≤ (fourthRootCount K 3 : ℝ) := Nat.cast_nonneg _
      constructor <;> linarith
    rw [div_le_iff₀ hden_pos]
    have hpow_le : (3 : ℝ) ^ (3 / 2 : ℝ) ≤ 8 := by
      have hsq : ((3 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ 8 ^ 2 := by rw [hrpow32]; norm_num
      nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (3 / 2 : ℝ)]
    have : |(fourthRootCount K 3 : ℝ) - 1| * (3 : ℝ) ^ (3 / 2 : ℝ) ≤ 1 * 8 :=
      mul_le_mul habs1 hpow_le (Real.rpow_nonneg (by norm_num) _) (by norm_num)
    norm_num at hden_pos ⊢; linarith
  · subst h5
    norm_num at hrpow32
    rw [div_le_iff₀ hden_pos]
    have hpow_le : (5 : ℝ) ^ (3 / 2 : ℝ) ≤ 16 := by
      have hsq : ((5 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ 16 ^ 2 := by rw [hrpow32]; norm_num
      nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 5) (3 / 2 : ℝ)]
    have : |(fourthRootCount K 5 : ℝ) - 1| * (5 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 * 16 :=
      mul_le_mul habs3 hpow_le (Real.rpow_nonneg (by norm_num) _) (by norm_num)
    norm_num at hden_pos ⊢; linarith
  · subst h7
    norm_num at hrpow32
    rw [div_le_iff₀ hden_pos]
    have hpow_le : (7 : ℝ) ^ (3 / 2 : ℝ) ≤ 24 := by
      have hsq : ((7 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ 24 ^ 2 := by rw [hrpow32]; norm_num
      nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 7) (3 / 2 : ℝ)]
    have : |(fourthRootCount K 7 : ℝ) - 1| * (7 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 * 24 :=
      mul_le_mul habs3 hpow_le (Real.rpow_nonneg (by norm_num) _) (by norm_num)
    norm_num at hden_pos ⊢; linarith
  · subst h11
    norm_num at hrpow32
    rw [div_le_iff₀ hden_pos]
    have hpow_le : (11 : ℝ) ^ (3 / 2 : ℝ) ≤ 66 := by
      have hsq : ((11 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ 66 ^ 2 := by rw [hrpow32]; norm_num
      nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 11) (3 / 2 : ℝ)]
    have : |(fourthRootCount K 11 : ℝ) - 1| * (11 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 * 66 :=
      mul_le_mul habs3 hpow_le (Real.rpow_nonneg (by norm_num) _) (by norm_num)
    norm_num at hden_pos ⊢; linarith
  · have hp13 : 13 ≤ p := by
      by_contra hlt
      interval_cases p
      all_goals first | contradiction | exact (by decide : ¬ Nat.Prime _) hp
    have hp13R : (13 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp13
    rw [div_le_one hden_pos]
    have hsq : (3 * (p : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ (((p : ℝ) - 1) ^ 2) ^ 2 := by
      rw [mul_pow, hrpow32]
      have hdiff : ((p : ℝ) - 1) ^ 4 - 9 * (p : ℝ) ^ 3 =
          (p : ℝ) ^ 3 * ((p : ℝ) - 13) + (p : ℝ) * (6 * (p : ℝ) - 4) + 1 := by ring
      have hnonneg : 0 ≤ (p : ℝ) ^ 3 * ((p : ℝ) - 13) + (p : ℝ) * (6 * (p : ℝ) - 4) + 1 := by
        nlinarith [pow_nonneg hp_pos.le 3]
      nlinarith [show (((p : ℝ) - 1) ^ 2) ^ 2 = ((p : ℝ) - 1) ^ 4 by ring]
    have h3p : 3 * (p : ℝ) ^ (3 / 2 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by
      nlinarith [Real.rpow_nonneg hp_pos.le (3 / 2 : ℝ)]
    exact (mul_le_mul_of_nonneg_right habs3 (Real.rpow_nonneg hp_pos.le _)).trans h3p

lemma fourth_singular_series_sum_lower (K R₀ : ℕ) (hR : 36864 ≤ R₀) :
    (1 / 4 : ℝ) ≤ ∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r),
      (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (r.totient : ℝ) ^ 2) *
        ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) * (fourthRootCount K d : ℝ) := by
  let aK : ℕ → ℝ := fun r =>
    (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (r.totient : ℝ) ^ 2) *
      ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) * (fourthRootCount K d : ℝ)
  have haK_prod : ∀ r : ℕ, ¬ 2 ∣ r → Squarefree r →
      aK r = ∏ p ∈ r.primeFactors, (((fourthRootCount K p : ℝ) - 1) / (((p : ℝ) - 1) ^ 2)) := by
    intro r hodd hsq
    have hr0 : r ≠ 0 := hsq.ne_zero
    have hmu2 : ((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 = 1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
      push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hphi : (r.totient : ℝ) = ∏ p ∈ r.primeFactors, ((p : ℝ) - 1) := by
      rw [Nat.totient_eq_prod_factorization hr0, Finsupp.prod, Nat.support_factorization, Nat.cast_prod]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hfac1 : r.factorization p = 1 := by
        have hge1 := (hpr.dvd_iff_one_le_factorization hr0).mp (Nat.dvd_of_mem_primeFactors hp)
        have hle1 : r.factorization p ≤ 1 := by
          by_contra hgt
          exact hpr.not_isUnit (hsq p (by
            rw [← sq]; exact (hpr.pow_dvd_iff_le_factorization hr0).mpr (by omega)))
        omega
      rw [hfac1, Nat.sub_self, pow_zero, one_mul, Nat.cast_sub hpr.one_le, Nat.cast_one]
    have hconv : ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) * (fourthRootCount K d : ℝ) =
        ∏ p ∈ r.primeFactors, ((fourthRootCount K p : ℝ) - 1) := by
      have hprod_eq : ∏ p ∈ r.primeFactors, p = r := Nat.prod_primeFactors_of_squarefree hsq
      have hbij : ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) * (fourthRootCount K d : ℝ) =
          ∑ s ∈ r.primeFactors.powerset,
            ((ArithmeticFunction.moebius (∏ p ∈ r.primeFactors \ s, p) : ℤ) : ℝ) *
              (fourthRootCount K (∏ p ∈ s, p) : ℝ) := by
        refine (Finset.sum_bij (fun s _ => ∏ p ∈ s, p) ?_ ?_ ?_ ?_).symm
        · intro s hs
          rw [Nat.mem_divisors]
          exact ⟨hprod_eq ▸ Finset.prod_dvd_prod_of_subset s r.primeFactors id (Finset.mem_powerset.mp hs), hr0⟩
        · intro s1 hs1 s2 hs2 heq
          have h1 := Finset.mem_powerset.mp hs1
          have h2 := Finset.mem_powerset.mp hs2
          ext p
          have hmem : ∀ s ⊆ r.primeFactors, p ∈ s ↔ p.Prime ∧ p ∣ ∏ q ∈ s, q := by
            intro s hs
            constructor
            · intro hps; exact ⟨Nat.prime_of_mem_primeFactors (hs hps), Finset.dvd_prod_of_mem _ hps⟩
            · rintro ⟨hp, hdvd⟩
              obtain ⟨q, hqs, hpq⟩ := (prime_dvd_finset_prod_iff hp).mp hdvd
              exact (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors (hs hqs))).mp hpq ▸ hqs
          rw [hmem s1 h1, hmem s2 h2, heq]
        · intro d hd
          obtain ⟨hdr, _⟩ := Nat.mem_divisors.mp hd
          exact ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hdr hr0),
            Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd hdr)⟩
        · intro s hs
          have hsub := Finset.mem_powerset.mp hs
          have hmul : (∏ p ∈ r.primeFactors \ s, p) * (∏ p ∈ s, p) = r := by
            rw [Finset.prod_sdiff hsub, hprod_eq]
          have hpos : 0 < ∏ p ∈ s, p :=
            Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (hsub hp)).pos
          have hdiv : r / (∏ p ∈ s, p) = ∏ p ∈ r.primeFactors \ s, p := by
            conv_lhs => rw [← hmul]
            exact Nat.mul_div_cancel _ hpos
          rw [hdiv]
      rw [hbij]
      have hterm : ∀ s ∈ r.primeFactors.powerset,
          ((ArithmeticFunction.moebius (∏ p ∈ r.primeFactors \ s, p) : ℤ) : ℝ) *
            (fourthRootCount K (∏ p ∈ s, p) : ℝ) =
          (∏ _p ∈ r.primeFactors \ s, (-1 : ℝ)) * (∏ p ∈ s, (fourthRootCount K p : ℝ)) := by
        intro s hs
        have hsub := Finset.mem_powerset.mp hs
        have hds_dvd : (∏ p ∈ s, p) ∣ r :=
          hprod_eq ▸ Finset.prod_dvd_prod_of_subset s r.primeFactors id hsub
        have hds : Squarefree (∏ p ∈ s, p) := hsq.squarefree_of_dvd hds_dvd
        have hds_pos : 0 < ∏ p ∈ s, p :=
          Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (hsub hp)).pos
        have hpf_s : (∏ p ∈ s, p).primeFactors = s :=
          primeFactors_prod_primes fun p hp => Nat.prime_of_mem_primeFactors (hsub hp)
        have hqr : (fourthRootCount K (∏ p ∈ s, p) : ℝ) = ∏ p ∈ s, (fourthRootCount K p : ℝ) := by
          rw [fourthRootCount_eq_prod_primes K _ hds_pos hds, hpf_s, Nat.cast_prod]
        have hmu_t : ((ArithmeticFunction.moebius (∏ p ∈ r.primeFactors \ s, p) : ℤ) : ℝ) =
            ∏ _p ∈ r.primeFactors \ s, (-1 : ℝ) :=
          moebius_prod_primes fun p hp => Nat.prime_of_mem_primeFactors (Finset.sdiff_subset hp)
        rw [hqr, hmu_t]
      rw [Finset.sum_congr rfl hterm]
      have hsub_add : ∏ p ∈ r.primeFactors, ((fourthRootCount K p : ℝ) - 1) =
          ∏ p ∈ r.primeFactors, ((fourthRootCount K p : ℝ) + (-1 : ℝ)) := by
        refine Finset.prod_congr rfl fun _ _ => by ring
      rw [hsub_add, Finset.prod_add]
      refine Finset.sum_congr rfl fun s _ => mul_comm ..
    dsimp only [aK]
    rw [hmu2, hphi, hconv, one_div, inv_mul_eq_div, Finset.prod_div_distrib, Finset.prod_pow]
  set P := (Finset.Icc 3 R₀).filter Nat.Prime
  set E : ℝ := ∏ p ∈ P, (1 + ((fourthRootCount K p : ℝ) - 1) / (((p : ℝ) - 1) ^ 2))
  have hE_lower : (1 / 2 : ℝ) ≤ E := by
    have h1 : ∏ p ∈ P, (1 - 1 / (((p : ℝ) - 1) ^ 2)) ≤ E := by
      refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
      · have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
        have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
        have hle : 1 / (((p : ℝ) - 1) ^ 2) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
        linarith
      · have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
        have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
        have hden : 0 < ((p : ℝ) - 1) ^ 2 := by nlinarith
        have hqnn : (0 : ℝ) ≤ (fourthRootCount K p : ℝ) := Nat.cast_nonneg _
        have hdiv : -1 / (((p : ℝ) - 1) ^ 2) ≤ ((fourthRootCount K p : ℝ) - 1) / (((p : ℝ) - 1) ^ 2) :=
          div_le_div_of_nonneg_right (by linarith) hden.le
        have heq : 1 - 1 / (((p : ℝ) - 1) ^ 2) = 1 + -1 / (((p : ℝ) - 1) ^ 2) := by ring
        linarith
    have h2 : ∏ n ∈ Finset.Icc 2 (R₀ - 1), (1 - 1 / ((n : ℝ) ^ 2)) ≤
        ∏ p ∈ P, (1 - 1 / (((p : ℝ) - 1) ^ 2)) := by
      have himg : P.image (fun p : ℕ => p - 1) ⊆ Finset.Icc 2 (R₀ - 1) := by
        intro n hn
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
        obtain ⟨hp3, hpR⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hprod_eq : ∏ p ∈ P, (1 - 1 / (((p : ℝ) - 1) ^ 2)) =
          ∏ n ∈ P.image (fun p : ℕ => p - 1), (1 - 1 / (((n : ℕ) : ℝ) ^ 2)) := by
        rw [Finset.prod_image]
        · refine Finset.prod_congr rfl fun p hp => ?_
          have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
          rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
        · intro a ha b hb hab
          dsimp only at hab
          have ha3 : 3 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1).1
          have hb3 : 3 ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1).1
          omega
      rw [hprod_eq]
      have hle1 : ∀ n ∈ Finset.Icc 2 (R₀ - 1), (0 : ℝ) ≤ 1 - 1 / ((n : ℝ) ^ 2) ∧ 1 - 1 / ((n : ℝ) ^ 2) ≤ 1 := by
        intro n hn
        have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
        have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        have hpos : 0 < 1 / ((n : ℝ) ^ 2) := by positivity
        have hle : 1 / ((n : ℝ) ^ 2) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
        exact ⟨by linarith, by linarith⟩
      rw [← Finset.prod_sdiff himg]
      have hsdiff_le1 : ∏ n ∈ Finset.Icc 2 (R₀ - 1) \ P.image (fun p : ℕ => p - 1), (1 - 1 / ((n : ℝ) ^ 2)) ≤ 1 :=
        Finset.prod_le_one₀ (fun n hn => (hle1 n (Finset.sdiff_subset hn)).1)
          (fun n hn => (hle1 n (Finset.sdiff_subset hn)).2)
      have himg_nn : 0 ≤ ∏ n ∈ P.image (fun p : ℕ => p - 1), (1 - 1 / (((n : ℕ) : ℝ) ^ 2)) :=
        Finset.prod_nonneg fun n hn => (hle1 n (himg hn)).1
      nlinarith
    exact (telescoping_one_sub_inv_sq (R₀ - 1) (by omega)).trans (h2.trans h1)
  set R_smooth := P.powerset.image (fun s => ∏ p ∈ s, p)
  have hE_eq : E = ∑ r ∈ R_smooth, aK r := by
    dsimp only [E]
    rw [Finset.prod_one_add]
    refine Finset.sum_bij (fun s _ => ∏ p ∈ s, p) ?_ ?_ ?_ ?_
    · intro s hs; exact Finset.mem_image.mpr ⟨s, hs, rfl⟩
    · intro s1 hs1 s2 hs2 heq
      have h1 := Finset.mem_powerset.mp hs1
      have h2 := Finset.mem_powerset.mp hs2
      ext p
      have hmem : ∀ s ⊆ P, p ∈ s ↔ p.Prime ∧ p ∣ ∏ q ∈ s, q := by
        intro s hs
        constructor
        · intro hps; exact ⟨(Finset.mem_filter.mp (hs hps)).2, Finset.dvd_prod_of_mem _ hps⟩
        · rintro ⟨hp, hdvd⟩
          obtain ⟨q, hqs, hpq⟩ := (prime_dvd_finset_prod_iff hp).mp hdvd
          exact (Nat.prime_dvd_prime_iff_eq hp (Finset.mem_filter.mp (hs hqs)).2).mp hpq ▸ hqs
      rw [hmem s1 h1, hmem s2 h2, heq]
    · intro r hr; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hr; exact ⟨s, hs, rfl⟩
    · intro s hs
      have hsub := Finset.mem_powerset.mp hs
      have hodd : ¬ 2 ∣ ∏ p ∈ s, p := by
        intro hdvd
        obtain ⟨q, hqs, h2q⟩ := (prime_dvd_finset_prod_iff Nat.prime_two).mp hdvd
        have hq3 : 3 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hsub hqs)).1).1
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (Finset.mem_filter.mp (hsub hqs)).2).mp h2q
        omega
      have hsq : Squarefree (∏ p ∈ s, p) :=
        squarefree_prod_primes fun p hp => (Finset.mem_filter.mp (hsub hp)).2
      have hpf : (∏ p ∈ s, p).primeFactors = s :=
        primeFactors_prod_primes fun p hp => (Finset.mem_filter.mp (hsub hp)).2
      rw [haK_prod _ hodd hsq, hpf]
  have hsum_eq_filt : ∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r), aK r =
      ∑ r ∈ R_smooth.filter (fun r => r ≤ R₀), aK r := by
    have hsub1 : R_smooth.filter (fun r => r ≤ R₀) ⊆ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r) := by
      intro r hr
      obtain ⟨hRs, hrR⟩ := Finset.mem_filter.mp hr
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hRs
      have hsub := Finset.mem_powerset.mp hs
      have hpos : 0 < ∏ p ∈ s, p := Finset.prod_pos fun p hp => (Finset.mem_filter.mp (hsub hp)).2.pos
      have hodd : ¬ 2 ∣ ∏ p ∈ s, p := by
        intro hdvd
        obtain ⟨q, hqs, h2q⟩ := (prime_dvd_finset_prod_iff Nat.prime_two).mp hdvd
        have hq3 : 3 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hsub hqs)).1).1
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (Finset.mem_filter.mp (hsub hqs)).2).mp h2q
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hrR⟩, hodd⟩
    refine (Finset.sum_subset hsub1 fun r hr hnot => ?_).symm
    obtain ⟨hrIcc, hodd⟩ := Finset.mem_filter.mp hr
    obtain ⟨hr1, hrR⟩ := Finset.mem_Icc.mp hrIcc
    by_cases hsq : Squarefree r
    · exfalso
      apply hnot
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_image.mpr ⟨r.primeFactors, Finset.mem_powerset.mpr fun p hp => ?_,
        Nat.prod_primeFactors_of_squarefree hsq⟩, hrR⟩
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hp_dvd := Nat.dvd_of_mem_primeFactors hp
      have hp_le : p ≤ R₀ := (Nat.le_of_dvd hr1 hp_dvd).trans hrR
      have hp_ne2 : p ≠ 2 := fun h => hodd (h ▸ hp_dvd)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := hpr.two_le; omega, hp_le⟩, hpr⟩
    · dsimp only [aK]
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
      simp
  have hsplit_E : E = (∑ r ∈ R_smooth.filter (fun r => r ≤ R₀), aK r) +
      (∑ r ∈ R_smooth.filter (fun r => R₀ < r), aK r) := by
    rw [hE_eq, ← Finset.sum_filter_add_sum_filter_not R_smooth (fun r => r ≤ R₀)]
    congr 2; ext r; simp [not_le]
  have htail_le : |∑ r ∈ R_smooth.filter (fun r => R₀ < r), aK r| ≤ 1 / 4 := by
    set Mmax := R_smooth.sup id
    have hsub_Ioc : R_smooth.filter (fun r => R₀ < r) ⊆ Finset.Ioc R₀ Mmax := fun r hr =>
      Finset.mem_Ioc.mpr ⟨(Finset.mem_filter.mp hr).2, Finset.le_sup (f := id) (Finset.mem_filter.mp hr).1⟩
    have habs_term : ∀ r ∈ R_smooth.filter (fun r => R₀ < r),
        |aK r| ≤ 24 / ((r : ℝ) ^ (3 / 2 : ℝ)) := by
      intro r hr
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hr).1
      have hsub := Finset.mem_powerset.mp hs
      have hpos : 0 < ∏ p ∈ s, p := Finset.prod_pos fun p hp => (Finset.mem_filter.mp (hsub hp)).2.pos
      have hodd : ¬ 2 ∣ ∏ p ∈ s, p := by
        intro hdvd
        obtain ⟨q, hqs, h2q⟩ := (prime_dvd_finset_prod_iff Nat.prime_two).mp hdvd
        have hq3 : 3 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hsub hqs)).1).1
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (Finset.mem_filter.mp (hsub hqs)).2).mp h2q
        omega
      have hsq : Squarefree (∏ p ∈ s, p) :=
        squarefree_prod_primes fun p hp => (Finset.mem_filter.mp (hsub hp)).2
      have hpf : (∏ p ∈ s, p).primeFactors = s :=
        primeFactors_prod_primes fun p hp => (Finset.mem_filter.mp (hsub hp)).2
      have hr32_pos : (0 : ℝ) < ((∏ q ∈ s, q : ℕ) : ℝ) ^ (3 / 2 : ℝ) :=
        Real.rpow_pos_of_pos (by positivity) _
      rw [le_div_iff₀ hr32_pos, haK_prod _ hodd hsq, hpf, Finset.abs_prod]
      have hr_prod : ((∏ q ∈ s, q : ℕ) : ℝ) ^ (3 / 2 : ℝ) = ∏ p ∈ s, ((p : ℝ) ^ (3 / 2 : ℝ)) := by
        rw [Nat.cast_prod]
        clear hsub hpos hodd hsq hpf hr32_pos hr hs
        induction s using Finset.induction_on with
        | empty => simp
        | @insert p t hpt ih =>
          rw [Finset.prod_insert hpt, Finset.prod_insert hpt,
            Real.mul_rpow (Nat.cast_nonneg p) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _), ih]
      rw [hr_prod, ← Finset.prod_mul_distrib]
      let f_exc : ℕ → ℝ := fun p =>
        if p = 3 then 2 else if p = 5 then 3 else if p = 7 then 2 else if p = 11 then 2 else 1
      have hprod_le : ∏ p ∈ s, (|((fourthRootCount K p : ℝ) - 1) / (((p : ℝ) - 1) ^ 2)| * (p : ℝ) ^ (3 / 2 : ℝ)) ≤
          ∏ p ∈ s, f_exc p := by
        refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
        have hp_mem := Finset.mem_filter.mp (hsub hp)
        exact fourth_prime_tail_factor K p hp_mem.2 (Finset.mem_Icc.mp hp_mem.1).1
      have hf_ge1 : ∀ p : ℕ, 1 ≤ f_exc p := by
        intro p; dsimp only [f_exc]; split_ifs <;> norm_num
      have hf_le24 : ∏ p ∈ s, f_exc p ≤ 24 := by
        have hsub_exc : s.filter (fun p => p ∈ ({3, 5, 7, 11} : Finset ℕ)) ⊆ ({3, 5, 7, 11} : Finset ℕ) :=
          fun p hp => (Finset.mem_filter.mp hp).2
        have heq_filt : ∏ p ∈ s, f_exc p = ∏ p ∈ s.filter (fun p => p ∈ ({3, 5, 7, 11} : Finset ℕ)), f_exc p := by
          rw [← Finset.prod_filter_mul_prod_filter_not s (fun p => p ∈ ({3, 5, 7, 11} : Finset ℕ))]
          have h1 : ∏ p ∈ s.filter (fun p => ¬ p ∈ ({3, 5, 7, 11} : Finset ℕ)), f_exc p = 1 := by
            refine Finset.prod_eq_one fun p hp => ?_
            have hnot := (Finset.mem_filter.mp hp).2
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            dsimp only [f_exc]
            simp [hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2]
          rw [h1, mul_one]
        rw [heq_filt]
        calc ∏ p ∈ s.filter (fun p => p ∈ ({3, 5, 7, 11} : Finset ℕ)), f_exc p
            ≤ ∏ p ∈ ({3, 5, 7, 11} : Finset ℕ), f_exc p :=
              Finset.prod_le_prod_of_subset_of_one_le₀ hsub_exc (fun p _ => by linarith [hf_ge1 p])
                (fun p _ _ => hf_ge1 p)
          _ = 24 := by simp [f_exc]; norm_num
      exact hprod_le.trans hf_le24
    calc |∑ r ∈ R_smooth.filter (fun r => R₀ < r), aK r|
        ≤ ∑ r ∈ R_smooth.filter (fun r => R₀ < r), |aK r| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ r ∈ R_smooth.filter (fun r => R₀ < r), 24 / ((r : ℝ) ^ (3 / 2 : ℝ)) :=
          Finset.sum_le_sum habs_term
      _ ≤ ∑ r ∈ Finset.Ioc R₀ Mmax, 24 / ((r : ℝ) ^ (3 / 2 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_Ioc fun _ _ _ => by positivity
      _ = 24 * ∑ r ∈ Finset.Ioc R₀ Mmax, (1 : ℝ) / ((r : ℝ) ^ (3 / 2 : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 24 * (2 / Real.sqrt (R₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_rpow_three_halves_tail R₀ (by omega) Mmax) (by norm_num)
      _ ≤ 1 / 4 := by
          have hsq : (192 : ℝ) ≤ Real.sqrt (R₀ : ℝ) := by
            rw [Real.le_sqrt (by norm_num) (by positivity)]
            exact_mod_cast hR
          have hpos : 0 < Real.sqrt (R₀ : ℝ) := by linarith
          rw [show 24 * (2 / Real.sqrt (R₀ : ℝ)) = 48 / Real.sqrt (R₀ : ℝ) by ring,
            div_le_div_iff₀ hpos (by norm_num)]
          linarith
  have habs_le := (abs_le.mp htail_le).2
  change _ ≤ ∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r), aK r
  rw [hsum_eq_filt]
  linarith

lemma fourth_singular_error_sum_le (K R₀ : ℕ) (hR : 4 ≤ R₀) :
    ∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r),
      (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (r.totient : ℝ) ^ 2) *
        ∑ d ∈ r.divisors, (d : ℝ) * (fourthRootCount K d : ℝ) ≤
      Real.exp 88 * (Real.log (R₀ : ℝ)) ^ 16 := by
  set P := (Finset.Icc 3 R₀).filter Nat.Prime
  have hterm_le : ∀ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r),
      (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (r.totient : ℝ) ^ 2) *
        ∑ d ∈ r.divisors, (d : ℝ) * (fourthRootCount K d : ℝ) ≤
      if Squarefree r then ∏ p ∈ r.primeFactors, ((1 + 4 * (p : ℝ)) / (((p : ℝ) - 1) ^ 2)) else 0 := by
    intro r _
    by_cases hsq : Squarefree r
    · rw [if_pos hsq]
      have hr0 : r ≠ 0 := hsq.ne_zero
      have hmu2 : ((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 = 1 := by
        rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
        push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hphi : (r.totient : ℝ) = ∏ p ∈ r.primeFactors, ((p : ℝ) - 1) := by
        rw [Nat.totient_eq_prod_factorization hr0, Finsupp.prod, Nat.support_factorization, Nat.cast_prod]
        refine Finset.prod_congr rfl fun p hp => ?_
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hfac1 : r.factorization p = 1 := by
          have hge1 := (hpr.dvd_iff_one_le_factorization hr0).mp (Nat.dvd_of_mem_primeFactors hp)
          have hle1 : r.factorization p ≤ 1 := by
            by_contra hgt
            exact hpr.not_isUnit (hsq p (by
              rw [← sq]; exact (hpr.pow_dvd_iff_le_factorization hr0).mpr (by omega)))
          omega
        rw [hfac1, Nat.sub_self, pow_zero, one_mul, Nat.cast_sub hpr.one_le, Nat.cast_one]
      have hdiv_le : ∑ d ∈ r.divisors, (d : ℝ) * (fourthRootCount K d : ℝ) ≤
          ∏ p ∈ r.primeFactors, (1 + 4 * (p : ℝ)) := by
        rw [Finset.prod_one_add]
        have hprod_eq : ∏ p ∈ r.primeFactors, p = r := Nat.prod_primeFactors_of_squarefree hsq
        have hbij : ∑ d ∈ r.divisors, (d : ℝ) * (fourthRootCount K d : ℝ) =
            ∑ s ∈ r.primeFactors.powerset, ((∏ p ∈ s, p : ℕ) : ℝ) * (fourthRootCount K (∏ p ∈ s, p) : ℝ) := by
          refine (Finset.sum_bij (fun s _ => ∏ p ∈ s, p) ?_ ?_ ?_ ?_).symm
          · intro s hs
            rw [Nat.mem_divisors]
            exact ⟨hprod_eq ▸ Finset.prod_dvd_prod_of_subset s r.primeFactors id (Finset.mem_powerset.mp hs), hr0⟩
          · intro s1 hs1 s2 hs2 heq
            have h1 := Finset.mem_powerset.mp hs1
            have h2 := Finset.mem_powerset.mp hs2
            ext p
            have hmem : ∀ s ⊆ r.primeFactors, p ∈ s ↔ p.Prime ∧ p ∣ ∏ q ∈ s, q := by
              intro s hs
              constructor
              · intro hps; exact ⟨Nat.prime_of_mem_primeFactors (hs hps), Finset.dvd_prod_of_mem _ hps⟩
              · rintro ⟨hp, hdvd⟩
                obtain ⟨q, hqs, hpq⟩ := (prime_dvd_finset_prod_iff hp).mp hdvd
                exact (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors (hs hqs))).mp hpq ▸ hqs
            rw [hmem s1 h1, hmem s2 h2, heq]
          · intro d hd
            obtain ⟨hdr, _⟩ := Nat.mem_divisors.mp hd
            exact ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hdr hr0),
              Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd hdr)⟩
          · intro _ _; rfl
        rw [hbij]
        refine Finset.sum_le_sum fun s hs => ?_
        have hsub := Finset.mem_powerset.mp hs
        have hds_dvd : (∏ p ∈ s, p) ∣ r :=
          hprod_eq ▸ Finset.prod_dvd_prod_of_subset s r.primeFactors id hsub
        have hds : Squarefree (∏ p ∈ s, p) := hsq.squarefree_of_dvd hds_dvd
        have hds_pos : 0 < ∏ p ∈ s, p :=
          Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (hsub hp)).pos
        have hpf_s : (∏ p ∈ s, p).primeFactors = s :=
          primeFactors_prod_primes fun p hp => Nat.prime_of_mem_primeFactors (hsub hp)
        have hqle : (fourthRootCount K (∏ p ∈ s, p) : ℝ) ≤ (4 : ℝ) ^ s.card := by
          have := fourthRootCount_le_four_pow K (∏ p ∈ s, p) hds_pos hds
          rw [hpf_s] at this
          exact_mod_cast this
        calc ((∏ p ∈ s, p : ℕ) : ℝ) * (fourthRootCount K (∏ p ∈ s, p) : ℝ)
            ≤ (∏ p ∈ s, (p : ℝ)) * ((4 : ℝ) ^ s.card) := by
              rw [Nat.cast_prod]
              exact mul_le_mul_of_nonneg_left hqle (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
          _ = ∏ p ∈ s, (4 * (p : ℝ)) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, mul_comm]
      rw [hmu2, hphi, one_div, inv_mul_eq_div, Finset.prod_div_distrib, Finset.prod_pow]
      exact div_le_div_of_nonneg_right hdiv_le (sq_nonneg _)
    · rw [if_neg hsq, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
  calc ∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r),
        (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (r.totient : ℝ) ^ 2) *
          ∑ d ∈ r.divisors, (d : ℝ) * (fourthRootCount K d : ℝ)
      ≤ ∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r),
          if Squarefree r then ∏ p ∈ r.primeFactors, ((1 + 4 * (p : ℝ)) / (((p : ℝ) - 1) ^ 2)) else 0 :=
        Finset.sum_le_sum hterm_le
    _ = ∑ r ∈ ((Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r)).filter Squarefree,
          ∏ p ∈ r.primeFactors, ((1 + 4 * (p : ℝ)) / (((p : ℝ) - 1) ^ 2)) := (Finset.sum_filter ..).symm
    _ ≤ ∑ s ∈ P.powerset, ∏ p ∈ s, ((1 + 4 * (p : ℝ)) / (((p : ℝ) - 1) ^ 2)) := by
        have hinj : Set.InjOn Nat.primeFactors
            ↑(((Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r)).filter Squarefree) := by
          intro a ha b hb hab
          have ha_sq : Squarefree a := (Finset.mem_filter.mp ha).2
          have hb_sq : Squarefree b := (Finset.mem_filter.mp hb).2
          rw [← Nat.prod_primeFactors_of_squarefree ha_sq, ← Nat.prod_primeFactors_of_squarefree hb_sq, hab]
        have hmaps : (((Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r)).filter Squarefree).image Nat.primeFactors ⊆
            P.powerset := by
          intro s hs
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
          obtain ⟨hr1, _⟩ := Finset.mem_filter.mp hr
          obtain ⟨hrIcc, hodd⟩ := Finset.mem_filter.mp hr1
          obtain ⟨hrpos, hrR⟩ := Finset.mem_Icc.mp hrIcc
          rw [Finset.mem_powerset]
          intro p hp
          have hpr := Nat.prime_of_mem_primeFactors hp
          have hdvd := Nat.dvd_of_mem_primeFactors hp
          have hpne2 : p ≠ 2 := fun h => hodd (h ▸ hdvd)
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := hpr.two_le; omega,
            (Nat.le_of_dvd hrpos hdvd).trans hrR⟩, hpr⟩
        have himg_sum : ∑ s ∈ (((Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r)).filter Squarefree).image Nat.primeFactors,
              ∏ p ∈ s, ((1 + 4 * (p : ℝ)) / (((p : ℝ) - 1) ^ 2)) =
            ∑ r ∈ ((Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r)).filter Squarefree,
              ∏ p ∈ r.primeFactors, ((1 + 4 * (p : ℝ)) / (((p : ℝ) - 1) ^ 2)) :=
          Finset.sum_image hinj
        rw [← himg_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg hmaps fun _ _ _ =>
          Finset.prod_nonneg fun _ _ => div_nonneg (by positivity) (sq_nonneg _)
    _ = ∏ p ∈ P, (1 + (1 + 4 * (p : ℝ)) / (((p : ℝ) - 1) ^ 2)) := (Finset.prod_one_add _).symm
    _ ≤ ∏ p ∈ P, Real.exp ((1 + 4 * (p : ℝ)) / (((p : ℝ) - 1) ^ 2)) :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p _ => by
          linarith [Real.add_one_le_exp ((1 + 4 * (p : ℝ)) / (((p : ℝ) - 1) ^ 2))]
    _ = Real.exp (∑ p ∈ P, (1 + 4 * (p : ℝ)) / (((p : ℝ) - 1) ^ 2)) := (Real.exp_sum ..).symm
    _ ≤ Real.exp (16 * Real.log (Real.log (R₀ : ℝ)) + 88) := by
        apply Real.exp_le_exp.mpr
        have hterm2 : ∀ p ∈ P, (1 + 4 * (p : ℝ)) / (((p : ℝ) - 1) ^ 2) ≤
            8 / (p : ℝ) + 20 / ((p : ℝ) ^ 2) := by
          intro p hp
          have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
          have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
          have hden1 : 0 < ((p : ℝ) - 1) ^ 2 := by nlinarith
          have hden2 : 0 < (p : ℝ) ^ 2 := by positivity
          rw [show 8 / (p : ℝ) + 20 / ((p : ℝ) ^ 2) = (8 * (p : ℝ) + 20) / ((p : ℝ) ^ 2) by
            field_simp [show (p : ℝ) ≠ 0 by linarith]]
          rw [div_le_div_iff₀ hden1 hden2]
          nlinarith
        have hPsub1 : P ⊆ (Finset.Icc 2 R₀).filter Nat.Prime := fun p hp => by
          obtain ⟨hIcc, hpr⟩ := Finset.mem_filter.mp hp
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hIcc
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, h2⟩, hpr⟩
        have hPsub2 : P ⊆ Finset.Icc 1 R₀ := fun p hp => by
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
          exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
        calc ∑ p ∈ P, (1 + 4 * (p : ℝ)) / (((p : ℝ) - 1) ^ 2)
            ≤ ∑ p ∈ P, (8 / (p : ℝ) + 20 / ((p : ℝ) ^ 2)) := Finset.sum_le_sum hterm2
          _ = 8 * (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) + 20 * (∑ p ∈ P, (1 : ℝ) / ((p : ℝ) ^ 2)) := by
              rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
              congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ 8 * (2 * Real.log (Real.log (R₀ : ℝ)) + 6) + 20 * 2 := by
              have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hPsub1 fun _ _ _ => by positivity).trans
                (sum_prime_inv_le R₀ hR)
              have h2 := (Finset.sum_le_sum_of_subset_of_nonneg hPsub2 fun _ _ _ => by positivity).trans
                (sum_inv_sq_Icc_le_two R₀)
              linarith
          _ = 16 * Real.log (Real.log (R₀ : ℝ)) + 88 := by ring
    _ = Real.exp 88 * (Real.log (R₀ : ℝ)) ^ 16 := by
        rw [Real.exp_add, mul_comm]
        congr 1
        have hlogR_pos : 0 < Real.log (R₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < R₀))
        rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hlogR_pos]

end

end Conjectures.Goldbach.SingleNFourthPowerShiftEightGrh.FourthRootSieveL2
