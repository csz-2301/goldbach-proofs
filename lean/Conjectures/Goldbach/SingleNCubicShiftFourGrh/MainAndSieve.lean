import Mathlib
import Conjectures.Goldbach.SingleNMajorMainAndSieveL2

/-!
# Major-arc main term and Selberg sieve L2 bound for single-N cubic shifts

Proves:
1. Cubic root counting mod `d` (`cubicRootCount K d`), showing `cubicRootCount K 3 = 1`,
   `cubicRootCount K p <= 3` for every prime `p`, and multiplicativity by CRT.
2. Selberg sieve pointwise upper bound and L2 moment of `CentralSelberg.singular (N - 2 * m^3)`
   for `m in Icc 1 M`.
3. Major-arc main term lower bound for
   `sum_{q <= R0} sum_{(a,q)=1} int_{-1/(q*Q)}^{1/(q*Q)} M_arc(q, beta)^2 * F3(M, a/q + beta) * e(-N*(a/q + beta))`.
-/

namespace Conjectures.Goldbach.SingleNCubicShiftFourGrh.MainAndSieve

open scoped BigOperators
open Finset Filter Topology MeasureTheory
open Conjectures.Goldbach.SingleNMajorMainAndSieveL2Aux

noncomputable section

/-! ## Section 1: Explicit smooth bump function `W` and cubic exponential sum -/

def W_bump : ContDiffBump (1 / 2 : ℝ) :=
  ⟨1 / 10, 1 / 4, by norm_num, by norm_num⟩

def W_fn : ℝ → ℝ := W_bump

lemma W_fn_contDiff (j : ℕ) : ContDiff ℝ j W_fn := W_bump.contDiff
lemma W_fn_nonneg (x : ℝ) : 0 ≤ W_fn x := W_bump.nonneg
lemma W_fn_le_one (x : ℝ) : W_fn x ≤ 1 := W_bump.le_one

lemma W_fn_support : Function.support W_fn ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5) := by
  intro x hx
  have hball : x ∈ Metric.ball (1 / 2 : ℝ) (1 / 4) := by
    have := W_bump.support_eq
    change x ∈ Function.support W_bump at hx
    rw [this] at hx
    exact hx
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hball
  exact ⟨by linarith, by linarith⟩

lemma W_fn_half_pos : 0 < W_fn (1 / 2) := by
  have h1 : W_fn (1 / 2) = 1 :=
    W_bump.one_of_mem_closedBall (Metric.mem_closedBall_self (by dsimp [W_bump]; norm_num))
  linarith

lemma W_fn_zero : W_fn 0 = 0 := by
  by_contra h
  have hmem := W_fn_support h
  norm_num at hmem

def θw (n : ℕ) : ℝ :=
  if Nat.Prime n then Real.log (n : ℝ) else 0

def R_W_fn (W : ℝ → ℝ) (N v : ℕ) : ℝ :=
  ∑ p ∈ Finset.range (v + 1),
    (W ((p : ℝ) / (N : ℝ)) * θw p) * (W (((v - p : ℕ) : ℝ) / (N : ℝ)) * θw (v - p))

def M_arc_fn (W : ℝ → ℝ) (N q : ℕ) (β : ℝ) : ℂ :=
  ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) *
    ∑ n ∈ Finset.Icc 1 N, (W ((n : ℝ) / (N : ℝ)) : ℂ) * e ((n : ℝ) * β)

def F3_sum (M : ℕ) (α : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 M, e (2 * (m : ℝ) ^ 3 * α)

/-! ## Section 2: Cubic root counting mod d and residue class bounds -/

def cubicRootCount (K d : ℕ) : ℕ :=
  ((Finset.range d).filter (fun x => HMod.hMod (x ^ 3) d = HMod.hMod K d)).card

lemma cubicRootCount_one (K : ℕ) : cubicRootCount K 1 = 1 := by
  simp [cubicRootCount, Nat.mod_one]

lemma cubicRootCount_eq_zmod_card (K d : ℕ) [NeZero d] :
    cubicRootCount K d = (Finset.univ.filter (fun x : ZMod d => x ^ 3 = (K : ZMod d))).card := by
  unfold cubicRootCount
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
    have h1 : HMod.hMod a d = HMod.hMod b d := (ZMod.natCast_eq_natCast_iff a b d).mp hab
    rwa [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h1
  · intro y hy
    have hy' := (Finset.mem_filter.mp hy).2
    refine ⟨y.val, ?_, ZMod.natCast_zmod_val y⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_range.mpr (ZMod.val_lt y), ?_⟩
    change y.val ^ 3 ≡ K [MOD d]
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, ZMod.natCast_zmod_val]
    exact hy'

lemma cubicRootCount_three (K : ℕ) : cubicRootCount K 3 = 1 := by
  rw [cubicRootCount_eq_zmod_card]
  have h : ∀ c : ZMod 3, (Finset.univ.filter (fun x : ZMod 3 => x ^ 3 = c)).card = 1 := by
    intro c
    fin_cases c <;> decide
  exact h (K : ZMod 3)

lemma cubicRootCount_prime_le (K p : ℕ) (hp : p.Prime) : cubicRootCount K p ≤ 3 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [cubicRootCount_eq_zmod_card]
  let f : Polynomial (ZMod p) := Polynomial.X ^ 3 - Polynomial.C (K : ZMod p)
  have hf_ne : f ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun g : Polynomial (ZMod p) => g.coeff 3) h0
    simp [f, Polynomial.coeff_X_pow] at hcoeff
  have hf_deg : f.natDegree ≤ 3 := by
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    simp
  have hsub : Finset.univ.filter (fun x : ZMod p => x ^ 3 = (K : ZMod p)) ⊆ f.roots.toFinset := by
    intro x hx
    have hx3 : x ^ 3 = (K : ZMod p) := (Finset.mem_filter.mp hx).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_ne, Polynomial.IsRoot.def]
    simp [f, hx3]
  calc (Finset.univ.filter (fun x : ZMod p => x ^ 3 = (K : ZMod p))).card
      ≤ f.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ f.roots.card := Multiset.toFinset_card_le f.roots
    _ ≤ f.natDegree := Polynomial.card_roots' f
    _ ≤ 3 := hf_deg

lemma cubicRootCount_mul (K a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    cubicRootCount K (a * b) = cubicRootCount K a * cubicRootCount K b := by
  have : NeZero a := ⟨ha.ne'⟩
  have : NeZero b := ⟨hb.ne'⟩
  have : NeZero (a * b) := ⟨(Nat.mul_pos ha hb).ne'⟩
  rw [cubicRootCount_eq_zmod_card, cubicRootCount_eq_zmod_card, cubicRootCount_eq_zmod_card]
  rw [← Finset.card_product]
  let eCR := ZMod.chineseRemainder hab
  refine Finset.card_bij (fun x _ => eCR x) ?_ ?_ ?_
  · intro x hx
    have hxx : x ^ 3 = (K : ZMod (a * b)) := (Finset.mem_filter.mp hx).2
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
    have hmap : eCR (x ^ 3) = eCR (K : ZMod (a * b)) := congrArg eCR hxx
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

lemma cubicRootCount_eq_prod_primes (K d : ℕ) (_hd0 : 0 < d) (hsq : Squarefree d) :
    cubicRootCount K d = ∏ p ∈ d.primeFactors, cubicRootCount K p := by
  have hprod : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hsq
  have hmain : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      cubicRootCount K (∏ p ∈ s, p) = ∏ p ∈ s, cubicRootCount K p := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp [cubicRootCount_one]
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
      rw [cubicRootCount_mul K p _ hp.pos hprod_pos hcop, ih hs]
  conv_lhs => rw [← hprod]
  exact hmain d.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)

lemma cubicRootCount_le_three_pow (K d : ℕ) (hd0 : 0 < d) (hsq : Squarefree d) :
    cubicRootCount K d ≤ 3 ^ d.primeFactors.card := by
  rw [cubicRootCount_eq_prod_primes K d hd0 hsq]
  calc ∏ p ∈ d.primeFactors, cubicRootCount K p
      ≤ ∏ _p ∈ d.primeFactors, 3 := Finset.prod_le_prod fun p hp =>
        cubicRootCount_prime_le K p (Nat.prime_of_mem_primeFactors hp)
    _ = 3 ^ d.primeFactors.card := by rw [Finset.prod_const]

lemma card_Icc_mod_eq_bounds (M d x : ℕ) (hd : 0 < d) :
    |(((Finset.Icc 1 M).filter (fun m => HMod.hMod m d = HMod.hMod x d)).card : ℝ) -
        (M : ℝ) / (d : ℝ)| ≤ 1 := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  set q := M / d
  set r0 := if HMod.hMod x d = 0 then d else HMod.hMod x d
  have hr0_lo : 1 ≤ r0 := by
    dsimp only [r0]; split_ifs with h
    · exact hd
    · exact Nat.pos_of_ne_zero h
  have hr0_hi : r0 ≤ d := by
    dsimp only [r0]; split_ifs with h
    · exact le_rfl
    · exact (Nat.mod_lt x hd).le
  have hr0_mod : HMod.hMod r0 d = HMod.hMod x d := by
    dsimp only [r0]; split_ifs with h
    · rw [Nat.mod_self, h]
    · exact Nat.mod_eq_of_lt (Nat.mod_lt x hd)
  have hlo : q ≤ ((Finset.Icc 1 M).filter (fun m => HMod.hMod m d = HMod.hMod x d)).card := by
    let f : ℕ → ℕ := fun j => j * d + r0
    have hmaps : (Finset.range q).image f ⊆
        (Finset.Icc 1 M).filter (fun m => HMod.hMod m d = HMod.hMod x d) := by
      intro m hm
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
      have hjq : j < q := Finset.mem_range.mp hj
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by dsimp only [f]; omega, ?_⟩, ?_⟩
      · dsimp only [f]
        calc j * d + r0 ≤ j * d + d := by omega
          _ = (j + 1) * d := by ring
          _ ≤ q * d := Nat.mul_le_mul_right d hjq
          _ ≤ M := Nat.div_mul_le_self M d
      · dsimp only [f]
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, hr0_mod]
    have hinj : Function.Injective f := fun a b hab => by
      dsimp only [f] at hab
      have h1 : a * d = b * d := by omega
      exact Nat.eq_of_mul_eq_mul_right hd h1
    calc q = (Finset.range q).card := (Finset.card_range q).symm
      _ = ((Finset.range q).image f).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ ((Finset.Icc 1 M).filter (fun m => HMod.hMod m d = HMod.hMod x d)).card :=
          Finset.card_le_card hmaps
  have hhi : ((Finset.Icc 1 M).filter (fun m => HMod.hMod m d = HMod.hMod x d)).card ≤ q + 1 := by
    have hsub : ((Finset.Icc 1 M).filter (fun m => HMod.hMod m d = HMod.hMod x d)) ⊆
        (Finset.range (q + 1)).image (fun j => j * d + HMod.hMod x d) := by
      intro m hm
      obtain ⟨hIcc, hmod⟩ := Finset.mem_filter.mp hm
      obtain ⟨_, hmM⟩ := Finset.mem_Icc.mp hIcc
      rw [Finset.mem_image]
      refine ⟨m / d, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hmM)), ?_⟩
      rw [← hmod, mul_comm]
      exact Nat.div_add_mod m d
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  have hq_le : (q : ℝ) ≤ (M : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ hdR]
    exact_mod_cast Nat.div_mul_le_self M d
  have hq_gt : (M : ℝ) / (d : ℝ) < (q : ℝ) + 1 := by
    rw [div_lt_iff₀ hdR]
    have h1 : M < (q + 1) * d := by
      have h2 : d * q + HMod.hMod M d = M := Nat.div_add_mod M d
      have h3 : HMod.hMod M d < d := Nat.mod_lt M hd
      have h4 : (q + 1) * d = d * q + d := by ring
      omega
    exact_mod_cast h1
  have hloR : (q : ℝ) ≤ (((Finset.Icc 1 M).filter (fun m => HMod.hMod m d = HMod.hMod x d)).card : ℝ) := by
    exact_mod_cast hlo
  have hhiR : (((Finset.Icc 1 M).filter (fun m => HMod.hMod m d = HMod.hMod x d)).card : ℝ) ≤ (q : ℝ) + 1 := by
    exact_mod_cast hhi
  rw [abs_le]
  constructor <;> linarith

lemma card_Icc_cubic_dvd_diff (M K d : ℕ) (hd : 0 < d) (hM3 : M ^ 3 ≤ K) :
    |(((Finset.Icc 1 M).filter (fun m => d ∣ (K - m ^ 3))).card : ℝ) -
        (cubicRootCount K d : ℝ) * ((M : ℝ) / (d : ℝ))| ≤ (cubicRootCount K d : ℝ) := by
  set Rset := (Finset.range d).filter (fun x => HMod.hMod (x ^ 3) d = HMod.hMod K d)
  have hpart : (Finset.Icc 1 M).filter (fun m => d ∣ (K - m ^ 3)) =
      Rset.biUnion (fun x => (Finset.Icc 1 M).filter (fun m => HMod.hMod m d = HMod.hMod x d)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_biUnion, Rset, Finset.mem_range]
    constructor
    · rintro ⟨hmI, hdvd⟩
      have hm3K : m ^ 3 ≤ K := (Nat.pow_le_pow_left (Finset.mem_Icc.mp hmI).2 3).trans hM3
      have hmod_eq : HMod.hMod (m ^ 3) d = HMod.hMod K d := (Nat.modEq_iff_dvd' hm3K).mpr hdvd
      refine ⟨HMod.hMod m d, ⟨Nat.mod_lt m hd, ?_⟩, hmI, (Nat.mod_mod m d).symm⟩
      rw [← Nat.pow_mod]; exact hmod_eq
    · rintro ⟨x, ⟨_, hx3⟩, hmI, hmx⟩
      have hm3K : m ^ 3 ≤ K := (Nat.pow_le_pow_left (Finset.mem_Icc.mp hmI).2 3).trans hM3
      refine ⟨hmI, (Nat.modEq_iff_dvd' hm3K).mp ?_⟩
      change HMod.hMod (m ^ 3) d = HMod.hMod K d
      rw [Nat.pow_mod, hmx, ← Nat.pow_mod]
      exact hx3
  have hdisj : Set.PairwiseDisjoint (Rset : Set ℕ)
      (fun x => (Finset.Icc 1 M).filter (fun m => HMod.hMod m d = HMod.hMod x d)) := by
    intro a ha b hb hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro m hma hmb
    have ha' := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have hb' := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    have hma' := (Finset.mem_filter.mp hma).2
    have hmb' := (Finset.mem_filter.mp hmb).2
    have heq : HMod.hMod a d = HMod.hMod b d := hma'.symm.trans hmb'
    rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at heq
    exact hab heq
  rw [hpart, Finset.card_biUnion hdisj, Nat.cast_sum]
  have hRcard : (Rset.card : ℝ) = (cubicRootCount K d : ℝ) := rfl
  rw [← hRcard, show (Rset.card : ℝ) * ((M : ℝ) / (d : ℝ)) = ∑ _x ∈ Rset, ((M : ℝ) / (d : ℝ)) by
    rw [Finset.sum_const, nsmul_eq_mul], ← Finset.sum_sub_distrib]
  calc |∑ x ∈ Rset, ((((Finset.Icc 1 M).filter (fun m => HMod.hMod m d = HMod.hMod x d)).card : ℝ) -
          (M : ℝ) / (d : ℝ))|
      ≤ ∑ x ∈ Rset, |(((Finset.Icc 1 M).filter (fun m => HMod.hMod m d = HMod.hMod x d)).card : ℝ) -
          (M : ℝ) / (d : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ Rset, (1 : ℝ) := Finset.sum_le_sum fun x _ => card_Icc_mod_eq_bounds M d x hd
    _ = (Rset.card : ℝ) := by simp

lemma card_Icc_cubic_dvd_le_real (M K d : ℕ) (hd : 0 < d) (hdM : d ≤ M)
    (hsq : Squarefree d) (hM3 : M ^ 3 ≤ K) :
    (((Finset.Icc 1 M).filter (fun m => d ∣ (K - m ^ 3))).card : ℝ) ≤
      2 * (M : ℝ) * ((3 : ℝ) ^ d.primeFactors.card) / (d : ℝ) := by
  have hdiff := (abs_le.mp (card_Icc_cubic_dvd_diff M K d hd hM3)).2
  have hrc : (cubicRootCount K d : ℝ) ≤ (3 : ℝ) ^ d.primeFactors.card := by
    exact_mod_cast cubicRootCount_le_three_pow K d hd hsq
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h1le : (1 : ℝ) ≤ (M : ℝ) / (d : ℝ) := (one_le_div hdR).mpr (by exact_mod_cast hdM)
  calc (((Finset.Icc 1 M).filter (fun m => d ∣ (K - m ^ 3))).card : ℝ)
      ≤ (cubicRootCount K d : ℝ) * ((M : ℝ) / (d : ℝ)) + (cubicRootCount K d : ℝ) := by linarith
    _ ≤ (cubicRootCount K d : ℝ) * ((M : ℝ) / (d : ℝ)) +
          (cubicRootCount K d : ℝ) * ((M : ℝ) / (d : ℝ)) := by
        have hnn : (0 : ℝ) ≤ (cubicRootCount K d : ℝ) := Nat.cast_nonneg _
        nlinarith
    _ = 2 * ((M : ℝ) / (d : ℝ)) * (cubicRootCount K d : ℝ) := by ring
    _ ≤ 2 * ((M : ℝ) / (d : ℝ)) * ((3 : ℝ) ^ d.primeFactors.card) :=
        mul_le_mul_of_nonneg_left hrc (by positivity)
    _ = 2 * (M : ℝ) * ((3 : ℝ) ^ d.primeFactors.card) / (d : ℝ) := by ring

/-! ## Section 3: Selberg sieve upper bound and L2 moment for cubic shifts -/

lemma cubic_zone1_sum_sq_le (N M K z J : ℕ)
    (hKeq : N = 2 * K) (hM3K : M ^ 3 ≤ K) (hz4 : 4 ≤ z) (hJ1 : 1 ≤ J)
    (hzJ_pow : (z : ℝ) ^ J ≤ (M : ℝ))
    (hJ_ge : 2 * Real.exp 1 * (∑ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (12 : ℝ) / (p : ℝ)) ≤ (J : ℝ)) :
    ∑ m ∈ Finset.Icc 1 M, (zone1Prod (N - 2 * m ^ 3) z) ^ 2 ≤
      (1 + 2 * Real.exp 72) * (M : ℝ) := by
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  set U : Finset (Finset ℕ) :=
    (((Finset.Icc 5 z).filter Nat.Prime).powerset).filter (fun s => s.card ≤ J)
  have hA_sq_le : ∀ m ∈ Finset.Icc 1 M,
      (zone1Prod (N - 2 * m ^ 3) z) ^ 2 ≤
      1 + ∑ s ∈ U,
        if (∏ p ∈ s, p) ∣ (K - m ^ 3) then ∏ p ∈ s, ((12 : ℝ) / (p : ℝ)) else 0 := by
    intro m hm
    have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
    have hm3K : m ^ 3 ≤ K := (Nat.pow_le_pow_left hmM 3).trans hM3K
    set S := Finset.filter (fun p : ℕ => 5 ≤ p ∧ p ≤ z) (N - 2 * m ^ 3).primeFactors
    have hS_sub : S ⊆ (Finset.Icc 2 z).filter Nat.Prime := fun p hp => by
      obtain ⟨hpf, hp5, hpz⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hpz⟩, Nat.prime_of_mem_primeFactors hpf⟩
    have hS_sum : 2 * Real.exp 1 * (∑ p ∈ S, (12 : ℝ) / (p : ℝ)) ≤ (J : ℝ) := by
      have h1 : ∑ p ∈ S, (12 : ℝ) / (p : ℝ) ≤ ∑ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (12 : ℝ) / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ => by positivity)
      nlinarith [Real.exp_pos 1]
    have hA_step : (zone1Prod (N - 2 * m ^ 3) z) ^ 2 ≤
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
        have hdvd2 : p ∣ (2 * (K - m ^ 3)) := by
          have h := Nat.dvd_of_mem_primeFactors hpf
          have heq : N - 2 * m ^ 3 = 2 * (K - m ^ 3) := by omega
          rwa [heq] at h
        have hcop2 : p.Coprime 2 := (hp_pr.coprime_iff_not_dvd).mpr fun h => by
          have := Nat.le_of_dvd (by norm_num) h; omega
        exact hcop2.dvd_of_dvd_mul_left hdvd2
  calc ∑ m ∈ Finset.Icc 1 M, (zone1Prod (N - 2 * m ^ 3) z) ^ 2
      ≤ ∑ m ∈ Finset.Icc 1 M,
          (1 + ∑ s ∈ U, if (∏ p ∈ s, p) ∣ (K - m ^ 3) then ∏ p ∈ s, ((12 : ℝ) / (p : ℝ)) else 0) :=
        Finset.sum_le_sum hA_sq_le
    _ = (M : ℝ) + ∑ s ∈ U,
          (((Finset.Icc 1 M).filter (fun m => (∏ p ∈ s, p) ∣ (K - m ^ 3))).card : ℝ) *
            ∏ p ∈ s, ((12 : ℝ) / (p : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (M : ℝ) + ∑ s ∈ U, (2 * (M : ℝ)) * ∏ p ∈ s, ((36 : ℝ) / ((p : ℝ) ^ 2)) := by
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
        have hcnt := card_Icc_cubic_dvd_le_real M K D hD_pos hD_le_M hD_sqf hM3K
        rw [hD_pf] at hcnt
        calc (((Finset.Icc 1 M).filter (fun m => D ∣ (K - m ^ 3))).card : ℝ) *
              ∏ p ∈ s, ((12 : ℝ) / (p : ℝ))
            ≤ (2 * (M : ℝ) * ((3 : ℝ) ^ s.card) / (D : ℝ)) * ∏ p ∈ s, ((12 : ℝ) / (p : ℝ)) :=
              mul_le_mul_of_nonneg_right hcnt (Finset.prod_nonneg fun _ _ => by positivity)
          _ = (2 * (M : ℝ)) * ∏ p ∈ s, ((36 : ℝ) / ((p : ℝ) ^ 2)) := by
              have h3pow : (3 : ℝ) ^ s.card = ∏ _p ∈ s, (3 : ℝ) := (Finset.prod_const _).symm
              have hprod12 : (∏ p ∈ s, ((12 : ℝ) / (p : ℝ))) =
                  (∏ _p ∈ s, (12 : ℝ)) / (∏ p ∈ s, (p : ℝ)) :=
                Finset.prod_div_distrib (fun _ : ℕ => (12 : ℝ)) (fun p : ℕ => (p : ℝ))
              have hprod36 : (∏ p ∈ s, ((36 : ℝ) / ((p : ℝ) ^ 2))) =
                  (∏ _p ∈ s, (36 : ℝ)) / (∏ p ∈ s, (p : ℝ) ^ 2) :=
                Finset.prod_div_distrib (fun _ : ℕ => (36 : ℝ)) (fun p : ℕ => (p : ℝ) ^ 2)
              rw [hDcast, h3pow, hprod12, hprod36, Finset.prod_pow]
              have h36 : (∏ _p ∈ s, (3 : ℝ)) * (∏ _p ∈ s, (12 : ℝ)) = ∏ _p ∈ s, (36 : ℝ) := by
                rw [← Finset.prod_mul_distrib]; norm_num
              have hDne : (∏ p ∈ s, (p : ℝ)) ≠ 0 :=
                Finset.prod_ne_zero_iff.mpr fun p hp => by exact_mod_cast (hspr p hp).ne_zero
              field_simp [hDne]
              linarith [congrArg (fun x => (2 * (M : ℝ)) * x) h36]
    _ ≤ (M : ℝ) + 2 * (M : ℝ) * ∏ p ∈ (Finset.Icc 5 z).filter Nat.Prime, (1 + (36 : ℝ) / ((p : ℝ) ^ 2)) := by
        rw [← Finset.mul_sum]
        gcongr
        rw [Finset.prod_one_add]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
    _ ≤ (1 + 2 * Real.exp 72) * (M : ℝ) := by
        have hprod_le : ∏ p ∈ (Finset.Icc 5 z).filter Nat.Prime, (1 + (36 : ℝ) / ((p : ℝ) ^ 2)) ≤
            Real.exp 72 := by
          calc _ ≤ ∏ p ∈ (Finset.Icc 5 z).filter Nat.Prime, Real.exp ((36 : ℝ) / ((p : ℝ) ^ 2)) :=
                Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p _ => by
                  linarith [Real.add_one_le_exp ((36 : ℝ) / ((p : ℝ) ^ 2))]
            _ = Real.exp (∑ p ∈ (Finset.Icc 5 z).filter Nat.Prime, (36 : ℝ) / ((p : ℝ) ^ 2)) :=
                (Real.exp_sum _ _).symm
            _ ≤ Real.exp 72 := by
                apply Real.exp_le_exp.mpr
                have hsub : (Finset.Icc 5 z).filter Nat.Prime ⊆ Finset.Icc 1 z := fun p hp => by
                  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
                  exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
                calc ∑ p ∈ (Finset.Icc 5 z).filter Nat.Prime, (36 : ℝ) / ((p : ℝ) ^ 2)
                    = 36 * ∑ p ∈ (Finset.Icc 5 z).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2) := by
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
                  _ ≤ 36 * ∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / ((n : ℝ) ^ 2) :=
                      mul_le_mul_of_nonneg_left
                        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by norm_num)
                  _ ≤ 36 * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le_two z) (by norm_num)
                  _ = 72 := by norm_num
        nlinarith

lemma cubic_zone2_sum_sq_le (N M K z L : ℕ)
    (hKeq : N = 2 * K) (hM3K : M ^ 3 ≤ K) (hz4 : 4 ≤ z) (hL4 : 4 ≤ L)
    (hL_le_log : (L : ℝ) ≤ Real.log (N : ℝ)) (hMlo : (Real.log (N : ℝ)) ^ 2 ≤ (M : ℝ))
    (hll10 : (10 : ℝ) ≤ Real.log (Real.log (N : ℝ)))
    (hz_ge : (Real.log (Real.log (N : ℝ))) ^ 20 / 2 ≤ (z : ℝ))
    (hzone2 : Real.exp 48 * 6144 ≤ (Real.log (Real.log (N : ℝ))) ^ 24) :
    ∑ m ∈ Finset.Icc 1 M, (zone2Prod (N - 2 * m ^ 3) z L) ^ 2 ≤
      (Real.exp 1 + 1) * (M : ℝ) := by
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  set P2all := (Finset.Ioc z L).filter Nat.Prime
  let Y : ℕ → ℝ := fun m =>
    ∑ p ∈ P2all, if p ∣ (K - m ^ 3) then (8 : ℝ) / (p : ℝ) else 0
  have hB_le_expY : ∀ m ∈ Finset.Icc 1 M, (zone2Prod (N - 2 * m ^ 3) z L) ^ 2 ≤ Real.exp (Y m) := by
    intro m hm
    have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
    have hm3K : m ^ 3 ≤ K := (Nat.pow_le_pow_left hmM 3).trans hM3K
    dsimp only [zone2Prod, Y]
    rw [← Finset.prod_pow, ← Finset.sum_filter]
    set S2 := Finset.filter (fun p : ℕ => z < p ∧ p ≤ L) (N - 2 * m ^ 3).primeFactors
    have hS2_sub : S2 ⊆ P2all.filter (fun p => p ∣ (K - m ^ 3)) := by
      intro p hp
      obtain ⟨hpf, hzlt, hpL⟩ := Finset.mem_filter.mp hp
      have hp_pr := Nat.prime_of_mem_primeFactors hpf
      have hp5 : 5 ≤ p := by omega
      have hdvd2 : p ∣ 2 * (K - m ^ 3) := by
        have h := Nat.dvd_of_mem_primeFactors hpf
        have heq : N - 2 * m ^ 3 = 2 * (K - m ^ 3) := by omega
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
      _ = Real.exp (∑ p ∈ S2, (8 : ℝ) / (p : ℝ)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (∑ p ∈ P2all.filter (fun p => p ∣ (K - m ^ 3)), (8 : ℝ) / (p : ℝ)) :=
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
  have hY_sq : ∑ m ∈ Finset.Icc 1 M, (Y m) ^ 2 ≤ 1536 * (M : ℝ) / ((z : ℝ) ^ 2) := by
    have hexp : ∑ m ∈ Finset.Icc 1 M, (Y m) ^ 2 =
        ∑ p ∈ P2all, ∑ q ∈ P2all,
          ((8 : ℝ) / (p : ℝ)) * ((8 : ℝ) / (q : ℝ)) *
            (((Finset.Icc 1 M).filter (fun m => p ∣ (K - m ^ 3) ∧ q ∣ (K - m ^ 3))).card : ℝ) := by
      have h1 : ∀ m, (Y m) ^ 2 = ∑ p ∈ P2all, ∑ q ∈ P2all,
          (if p ∣ (K - m ^ 3) ∧ q ∣ (K - m ^ 3) then ((8 : ℝ) / (p : ℝ)) * ((8 : ℝ) / (q : ℝ)) else 0) := by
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
          (((Finset.Icc 1 M).filter (fun m => p ∣ (K - m ^ 3) ∧ q ∣ (K - m ^ 3))).card : ℝ) ≤
        384 * (M : ℝ) / ((p : ℝ) ^ 3) +
          ∑ q ∈ P2all, 1152 * (M : ℝ) / (((p : ℝ) ^ 2) * ((q : ℝ) ^ 2)) := by
      intro p hp
      obtain ⟨hpIoc, hpPr⟩ := Finset.mem_filter.mp hp
      have hp_le_L : p ≤ L := (Finset.mem_Ioc.mp hpIoc).2
      have hpM : p ≤ M := by nlinarith
      have hdiag_term : ((8 : ℝ) / (p : ℝ)) * ((8 : ℝ) / (p : ℝ)) *
          (((Finset.Icc 1 M).filter (fun m => p ∣ (K - m ^ 3) ∧ p ∣ (K - m ^ 3))).card : ℝ) ≤
          384 * (M : ℝ) / ((p : ℝ) ^ 3) := by
        have hfilt : (Finset.Icc 1 M).filter (fun m => p ∣ (K - m ^ 3) ∧ p ∣ (K - m ^ 3)) =
            (Finset.Icc 1 M).filter (fun m => p ∣ (K - m ^ 3)) := by ext m; simp
        rw [hfilt]
        have hcnt := card_Icc_cubic_dvd_le_real M K p hpPr.pos hpM hpPr.squarefree hM3K
        rw [hpPr.primeFactors, Finset.card_singleton, pow_one] at hcnt
        calc ((8 : ℝ) / (p : ℝ)) * ((8 : ℝ) / (p : ℝ)) *
              (((Finset.Icc 1 M).filter (fun m => p ∣ (K - m ^ 3))).card : ℝ)
            ≤ ((8 : ℝ) / (p : ℝ)) * ((8 : ℝ) / (p : ℝ)) * (2 * (M : ℝ) * 3 / (p : ℝ)) :=
              mul_le_mul_of_nonneg_left hcnt (by positivity)
          _ = 384 * (M : ℝ) / ((p : ℝ) ^ 3) := by ring
      have hoff : ∀ q ∈ P2all, q ≠ p →
          ((8 : ℝ) / (p : ℝ)) * ((8 : ℝ) / (q : ℝ)) *
            (((Finset.Icc 1 M).filter (fun m => p ∣ (K - m ^ 3) ∧ q ∣ (K - m ^ 3))).card : ℝ) ≤
          1152 * (M : ℝ) / (((p : ℝ) ^ 2) * ((q : ℝ) ^ 2)) := by
        intro q hq hqp
        obtain ⟨hqIoc, hqPr⟩ := Finset.mem_filter.mp hq
        have hq_le_L : q ≤ L := (Finset.mem_Ioc.mp hqIoc).2
        have hcop : p.Coprime q := (hpPr.coprime_iff_not_dvd).mpr fun hdvd =>
          hqp ((Nat.prime_dvd_prime_iff_eq hpPr hqPr).mp hdvd).symm
        have hpq_le_M : p * q ≤ M := (Nat.mul_le_mul hp_le_L hq_le_L).trans hL2M
        have hpq_sqf : Squarefree (p * q) :=
          (Nat.squarefree_mul hcop).mpr ⟨hpPr.squarefree, hqPr.squarefree⟩
        have hfilt : (Finset.Icc 1 M).filter (fun m => p ∣ (K - m ^ 3) ∧ q ∣ (K - m ^ 3)) =
            (Finset.Icc 1 M).filter (fun m => p * q ∣ (K - m ^ 3)) := by
          ext m
          simp only [Finset.mem_filter, and_congr_right_iff]
          intro _
          exact ⟨fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2,
            fun h => ⟨(dvd_mul_right p q).trans h, (dvd_mul_left q p).trans h⟩⟩
        rw [hfilt]
        have hcnt := card_Icc_cubic_dvd_le_real M K (p * q) (Nat.mul_pos hpPr.pos hqPr.pos)
          hpq_le_M hpq_sqf hM3K
        have hpf : (p * q).primeFactors.card = 2 := by
          rw [Nat.primeFactors_mul hpPr.ne_zero hqPr.ne_zero, hpPr.primeFactors, hqPr.primeFactors,
            Finset.card_union_of_disjoint (by simp [Ne.symm hqp])]
          simp
        rw [hpf] at hcnt
        calc ((8 : ℝ) / (p : ℝ)) * ((8 : ℝ) / (q : ℝ)) *
              (((Finset.Icc 1 M).filter (fun m => p * q ∣ (K - m ^ 3))).card : ℝ)
            ≤ ((8 : ℝ) / (p : ℝ)) * ((8 : ℝ) / (q : ℝ)) * (2 * (M : ℝ) * 3 ^ 2 / ((p * q : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hcnt (by positivity)
          _ = 1152 * (M : ℝ) / (((p : ℝ) ^ 2) * ((q : ℝ) ^ 2)) := by push_cast; ring
      have hsum_er : ∑ q ∈ P2all,
          ((8 : ℝ) / (p : ℝ)) * ((8 : ℝ) / (q : ℝ)) *
            (((Finset.Icc 1 M).filter (fun m => p ∣ (K - m ^ 3) ∧ q ∣ (K - m ^ 3))).card : ℝ) =
          ((8 : ℝ) / (p : ℝ)) * ((8 : ℝ) / (p : ℝ)) *
            (((Finset.Icc 1 M).filter (fun m => p ∣ (K - m ^ 3) ∧ p ∣ (K - m ^ 3))).card : ℝ) +
          ∑ q ∈ P2all.erase p, ((8 : ℝ) / (p : ℝ)) * ((8 : ℝ) / (q : ℝ)) *
            (((Finset.Icc 1 M).filter (fun m => p ∣ (K - m ^ 3) ∧ q ∣ (K - m ^ 3))).card : ℝ) :=
        (Finset.add_sum_erase _ _ hp).symm
      rw [hsum_er]
      have h2 : ∑ q ∈ P2all.erase p, ((8 : ℝ) / (p : ℝ)) * ((8 : ℝ) / (q : ℝ)) *
          (((Finset.Icc 1 M).filter (fun m => p ∣ (K - m ^ 3) ∧ q ∣ (K - m ^ 3))).card : ℝ) ≤
          ∑ q ∈ P2all, 1152 * (M : ℝ) / (((p : ℝ) ^ 2) * ((q : ℝ) ^ 2)) := by
        calc _ ≤ ∑ q ∈ P2all.erase p, 1152 * (M : ℝ) / (((p : ℝ) ^ 2) * ((q : ℝ) ^ 2)) :=
              Finset.sum_le_sum fun q hq => hoff q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq)
          _ ≤ ∑ q ∈ P2all, 1152 * (M : ℝ) / (((p : ℝ) ^ 2) * ((q : ℝ) ^ 2)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => by positivity
      linarith
    calc ∑ p ∈ P2all, ∑ q ∈ P2all, _
        ≤ ∑ p ∈ P2all, (384 * (M : ℝ) / ((p : ℝ) ^ 3) +
            ∑ q ∈ P2all, 1152 * (M : ℝ) / (((p : ℝ) ^ 2) * ((q : ℝ) ^ 2))) :=
          Finset.sum_le_sum hsplit_pq
      _ = (384 * (M : ℝ)) * (∑ p ∈ P2all, (1 : ℝ) / ((p : ℝ) ^ 3)) +
          (1152 * (M : ℝ)) * (∑ p ∈ P2all, (1 : ℝ) / ((p : ℝ) ^ 2)) ^ 2 := by
          rw [Finset.sum_add_distrib]
          congr 1
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          · rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => by ring
      _ ≤ (384 * (M : ℝ)) * (1 / ((z : ℝ) ^ 2)) + (1152 * (M : ℝ)) * (1 / (z : ℝ)) ^ 2 := by
          have hcube : ∑ p ∈ P2all, (1 : ℝ) / ((p : ℝ) ^ 3) ≤ 1 / ((z : ℝ) ^ 2) :=
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans
              (sum_inv_cube_tail z L (by omega))
          have hsq : ∑ p ∈ P2all, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 / (z : ℝ) :=
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans
              (sum_inv_sq_tail z L (by omega))
          have hsq_nn : 0 ≤ ∑ p ∈ P2all, (1 : ℝ) / ((p : ℝ) ^ 2) := Finset.sum_nonneg fun _ _ => by positivity
          have hsq2 := pow_le_pow_left₀ hsq_nn hsq 2
          nlinarith
      _ = 1536 * (M : ℝ) / ((z : ℝ) ^ 2) := by ring
  have hsplit_m : ∀ m ∈ Finset.Icc 1 M,
      (zone2Prod (N - 2 * m ^ 3) z L) ^ 2 ≤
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
  calc ∑ m ∈ Finset.Icc 1 M, (zone2Prod (N - 2 * m ^ 3) z L) ^ 2
      ≤ ∑ m ∈ Finset.Icc 1 M,
          (Real.exp 1 + Real.exp 48 * (Real.log (Real.log (N : ℝ))) ^ 16 * (Y m) ^ 2) :=
        Finset.sum_le_sum hsplit_m
    _ = Real.exp 1 * (M : ℝ) +
        Real.exp 48 * (Real.log (Real.log (N : ℝ))) ^ 16 * ∑ m ∈ Finset.Icc 1 M, (Y m) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
          nsmul_eq_mul, mul_comm (M : ℝ), ← Finset.mul_sum]
    _ ≤ Real.exp 1 * (M : ℝ) +
        Real.exp 48 * (Real.log (Real.log (N : ℝ))) ^ 16 * (1536 * (M : ℝ) / ((z : ℝ) ^ 2)) := by
        gcongr
    _ ≤ (Real.exp 1 + 1) * (M : ℝ) := by
        have hz_sq_ge : (Real.log (Real.log (N : ℝ))) ^ 40 / 4 ≤ (z : ℝ) ^ 2 := by
          have h1 := pow_le_pow_left₀ (by positivity) hz_ge 2
          calc (Real.log (Real.log (N : ℝ))) ^ 40 / 4
              = ((Real.log (Real.log (N : ℝ))) ^ 20 / 2) ^ 2 := by ring
            _ ≤ (z : ℝ) ^ 2 := h1
        have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
        have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
        have hratio : Real.exp 48 * (Real.log (Real.log (N : ℝ))) ^ 16 * 1536 / ((z : ℝ) ^ 2) ≤ 1 := by
          rw [div_le_one (sq_pos_of_pos hz_pos)]
          have h40 : (Real.log (Real.log (N : ℝ))) ^ 40 =
              (Real.log (Real.log (N : ℝ))) ^ 16 * (Real.log (Real.log (N : ℝ))) ^ 24 := by ring
          nlinarith [pow_pos hll_pos 16]
        have hmul : Real.exp 48 * (Real.log (Real.log (N : ℝ))) ^ 16 * (1536 * (M : ℝ) / ((z : ℝ) ^ 2)) =
            (Real.exp 48 * (Real.log (Real.log (N : ℝ))) ^ 16 * 1536 / ((z : ℝ) ^ 2)) * (M : ℝ) := by ring
        rw [hmul]
        nlinarith

lemma cubic_sum_singular_sq_le :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∃ N₂ : ℕ, 10000 ≤ N₂ ∧
      ∀ N M : ℕ, N₂ ≤ N → Even N → (Real.log (N : ℝ)) ^ 2 ≤ (M : ℝ) → (M : ℝ) ^ 4 ≤ (N : ℝ) →
        ∑ m ∈ Finset.Icc 1 M, (CentralSelberg.singular (N - 2 * m ^ 3)) ^ 2 ≤ C₂ * (M : ℝ) := by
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
      Real.exp 48 * 6144 ≤ (Real.log (Real.log (N : ℝ))) ^ 24 := by
    have hpow : Tendsto (fun N : ℕ => (Real.log (Real.log (N : ℝ))) ^ 24) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 24 ≠ 0)).comp ht_ll
    exact hpow.eventually (eventually_ge_atTop (Real.exp 48 * 6144))
  have hev_small : ∀ᶠ N : ℕ in atTop,
      (10 : ℝ) ≤ Real.log (Real.log (N : ℝ)) ∧
      (2 : ℝ) ≤ Real.log (Real.log (Real.log (N : ℝ))) ∧
      (Real.log (Real.log (N : ℝ))) ^ 20 + 2 ≤ Real.log (N : ℝ) ∧
      10 * (N : ℝ) ^ (3 / 4 : ℝ) + 4 ≤ (N : ℝ) / 2 := by
    have hll_log : Tendsto (fun N : ℕ => ((Real.log (Real.log (N : ℝ))) ^ 20 + 2) / Real.log (N : ℝ))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ => (Real.log u) ^ 20 / u) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 20 (by norm_num : (1 : ℝ) ≠ 0)
      have h2 : Tendsto (fun u : ℝ => (2 : ℝ) / u) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have h3 : Tendsto (fun u : ℝ => ((Real.log u) ^ 20 + 2) / u) atTop (𝓝 0) := by
        simpa [add_div] using h1.add h2
      exact h3.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hpow34 : Tendsto (fun N : ℕ => (10 * (N : ℝ) ^ (3 / 4 : ℝ) + 4) / (N : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => 10 * x ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul 10
      have h2 : Tendsto (fun x : ℝ => (4 : ℝ) / x) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have h12 : Tendsto (fun x : ℝ => 10 * x ^ (-(1 / 4 : ℝ)) + 4 / x) atTop (𝓝 0) := by
        simpa using h1.add h2
      have h3 : Tendsto (fun x : ℝ => (10 * x ^ (3 / 4 : ℝ) + 4) / x) atTop (𝓝 0) := by
        refine h12.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        rw [add_div, mul_div_assoc]
        congr 1
        rw [← Real.rpow_sub_one hx.ne']
        norm_num
      exact h3.comp tendsto_natCast_atTop_atTop
    filter_upwards [ht_ll.eventually (eventually_ge_atTop (10 : ℝ)),
      ht_lll.eventually (eventually_ge_atTop (2 : ℝ)),
      hll_log.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      hpow34.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      eventually_ge_atTop 10000] with N h1 h2 h3 h4 h5
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    refine ⟨h1, h2, (div_le_one hlogN_pos).mp h3.le, ?_⟩
    have h4' := (div_lt_iff₀ hN_pos).mp h4
    linarith
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hev_zJ.and (hev_zone2.and hev_small))
  refine ⟨4 * Real.exp 6 * Real.sqrt ((1 + 2 * Real.exp 72) * (Real.exp 1 + 1)), by positivity,
    max N₂ 10000, le_max_right _ _, ?_⟩
  intro N M hN hEven hMlo hMhi
  obtain ⟨hzJ, hzone2, hll10, hlll2, hzL, hpowN⟩ := hN₂ N ((le_max_left _ _).trans hN)
  have hN10000 : 10000 ≤ N := (le_max_right _ _).trans hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    nlinarith
  obtain ⟨K, hNK⟩ := hEven
  have hKeq : N = 2 * K := by omega
  have hM3_le : 2 * M ^ 3 < N := by
    have hM3R : (M : ℝ) ^ 3 ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hMhi (by norm_num : (0 : ℝ) ≤ 3 / 4)
      have h2 : ((M : ℝ) ^ (4 : ℕ)) ^ (3 / 4 : ℝ) = (M : ℝ) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast (M : ℝ) 4, ← Real.rpow_mul hM_pos.le]
        norm_num
      rwa [h2] at h1
    have hNgt : 2 * (M : ℝ) ^ 3 < (N : ℝ) := by linarith [Real.rpow_nonneg hN_pos.le (3 / 4 : ℝ)]
    exact_mod_cast hNgt
  have hM3K : M ^ 3 ≤ K := by omega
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
  let A : ℕ → ℝ := fun m => zone1Prod (N - 2 * m ^ 3) z
  let B : ℕ → ℝ := fun m => zone2Prod (N - 2 * m ^ 3) z L
  have hpt : ∀ m ∈ Finset.Icc 1 M,
      (CentralSelberg.singular (N - 2 * m ^ 3)) ^ 2 ≤ 4 * Real.exp 6 * (A m * B m) := by
    intro m hm
    have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
    have hv_pos : 0 < N - 2 * m ^ 3 := by
      have : m ^ 3 ≤ M ^ 3 := Nat.pow_le_pow_left hmM 3
      omega
    have hv_le : N - 2 * m ^ 3 ≤ N := Nat.sub_le _ _
    set v := N - 2 * m ^ 3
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
    apply Nat.le_floor
    push_cast
    linarith
  have hZone1 : ∑ m ∈ Finset.Icc 1 M, (A m) ^ 2 ≤ (1 + 2 * Real.exp 72) * (M : ℝ) :=
    cubic_zone1_sum_sq_le N M K z J hKeq hM3K hz4 hJ1 hzJ_pow hJ_ge
  have hZone2 : ∑ m ∈ Finset.Icc 1 M, (B m) ^ 2 ≤ (Real.exp 1 + 1) * (M : ℝ) :=
    cubic_zone2_sum_sq_le N M K z L hKeq hM3K hz4 hL4 hL_le_log hMlo hll10 hz_ge hzone2
  have hCS : ∑ m ∈ Finset.Icc 1 M, A m * B m ≤
      Real.sqrt ((1 + 2 * Real.exp 72) * (Real.exp 1 + 1)) * (M : ℝ) := by
    have h1 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.Icc 1 M) A B
    have h2 : Real.sqrt (∑ m ∈ Finset.Icc 1 M, (A m) ^ 2) * Real.sqrt (∑ m ∈ Finset.Icc 1 M, (B m) ^ 2) ≤
        Real.sqrt ((1 + 2 * Real.exp 72) * (M : ℝ)) * Real.sqrt ((Real.exp 1 + 1) * (M : ℝ)) :=
      mul_le_mul (Real.sqrt_le_sqrt hZone1) (Real.sqrt_le_sqrt hZone2)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h3 : Real.sqrt ((1 + 2 * Real.exp 72) * (M : ℝ)) * Real.sqrt ((Real.exp 1 + 1) * (M : ℝ)) =
        Real.sqrt ((1 + 2 * Real.exp 72) * (Real.exp 1 + 1)) * (M : ℝ) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
      calc Real.sqrt (1 + 2 * Real.exp 72) * Real.sqrt (M : ℝ) *
            (Real.sqrt (Real.exp 1 + 1) * Real.sqrt (M : ℝ))
          = (Real.sqrt (1 + 2 * Real.exp 72) * Real.sqrt (Real.exp 1 + 1)) *
            (Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ)) := by ring
        _ = Real.sqrt ((1 + 2 * Real.exp 72) * (Real.exp 1 + 1)) * (M : ℝ) := by
            rw [← Real.sqrt_mul (by positivity), Real.mul_self_sqrt hM_pos.le]
    exact h1.trans (h2.trans_eq h3)
  calc ∑ m ∈ Finset.Icc 1 M, (CentralSelberg.singular (N - 2 * m ^ 3)) ^ 2
      ≤ ∑ m ∈ Finset.Icc 1 M, 4 * Real.exp 6 * (A m * B m) := Finset.sum_le_sum hpt
    _ = 4 * Real.exp 6 * ∑ m ∈ Finset.Icc 1 M, A m * B m := by rw [← Finset.mul_sum]
    _ ≤ 4 * Real.exp 6 * (Real.sqrt ((1 + 2 * Real.exp 72) * (Real.exp 1 + 1)) * (M : ℝ)) :=
        mul_le_mul_of_nonneg_left hCS (by positivity)
    _ = 4 * Real.exp 6 * Real.sqrt ((1 + 2 * Real.exp 72) * (Real.exp 1 + 1)) * (M : ℝ) := by ring

lemma cubic_sieve_pointwise {X₀ N M K : ℕ} (hN100 : 100 ≤ N) (h2X0 : 2 * X₀ ≤ N)
    (hKeq : N = 2 * K) (h2M3_lt : 5 * (2 * M ^ 3) < N)
    (hSelberg : ∀ v : ℕ, X₀ ≤ v → Even v →
      ((OAI.Problem337.PrimePairSieve.primePairs v).card : ℝ) * (Real.log (v : ℝ)) ^ 2 ≤
        4114 * (v : ℝ) * CentralSelberg.singular v)
    (m : ℕ) (hm : m ∈ Finset.Icc 1 M) :
    R_W_fn W_fn N (N - 2 * m ^ 3) ≤
      (8 * 4114) * (N : ℝ) * CentralSelberg.singular (N - 2 * m ^ 3) := by
  have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
  set v : ℕ := N - 2 * m ^ 3
  have hv_ge_half : N / 2 ≤ v := by
    have : m ^ 3 ≤ M ^ 3 := Nat.pow_le_pow_left hmM 3
    omega
  have hv_ge_X0 : X₀ ≤ v := by omega
  have hv_le_N : v ≤ N := Nat.sub_le _ _
  have hv_even : Even v := by
    have : v = 2 * (K - m ^ 3) := by
      have : m ^ 3 ≤ M ^ 3 := Nat.pow_le_pow_left hmM 3
      omega
    exact ⟨K - m ^ 3, by omega⟩
  have hv_ge_4 : 4 ≤ v := by omega
  have hvN_R : (v : ℝ) ≤ (N : ℝ) := by exact_mod_cast hv_le_N
  have hlogv_pos : 0 < Real.log (v : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < v))
  have hlogN_le_2logv : Real.log (N : ℝ) ≤ 2 * Real.log (v : ℝ) := by
    have hNv2 : (N : ℝ) ≤ (v : ℝ) ^ 2 := by
      have h2v : N ≤ 2 * v + 1 := by omega
      have hnat : N ≤ v * v := by nlinarith
      exact_mod_cast (by simpa [sq] using hnat : N ≤ v ^ 2)
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (N : ℝ)) hNv2
    rw [Real.log_pow] at hlog
    norm_num at hlog
    exact hlog
  have hsub : (Finset.range (v + 1)).filter (fun p => p.Prime ∧ (v - p).Prime) ⊆
      OAI.Problem337.PrimePairSieve.primePairs v := by
    intro p hp
    obtain ⟨hrange, hp1, hp2⟩ := Finset.mem_filter.mp hp
    have hpv : p ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hrange)
    unfold OAI.Problem337.PrimePairSieve.primePairs
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp1.one_le, by have := hp2.one_le; omega⟩, hp1, hp2⟩
  have hRW_le : R_W_fn W_fn N v ≤
      ((OAI.Problem337.PrimePairSieve.primePairs v).card : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    unfold R_W_fn
    calc ∑ p ∈ Finset.range (v + 1),
            (W_fn ((p : ℝ) / (N : ℝ)) * θw p) * (W_fn (((v - p : ℕ) : ℝ) / (N : ℝ)) * θw (v - p))
        = ∑ p ∈ (Finset.range (v + 1)).filter (fun p => p.Prime ∧ (v - p).Prime),
            (W_fn ((p : ℝ) / (N : ℝ)) * θw p) * (W_fn (((v - p : ℕ) : ℝ) / (N : ℝ)) * θw (v - p)) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hnot => ?_
          have hnot' : ¬ (p.Prime ∧ (v - p).Prime) := fun h => hnot (Finset.mem_filter.mpr ⟨‹_›, h⟩)
          unfold θw
          by_cases hp1 : p.Prime
          · have hp2 : ¬ (v - p).Prime := fun h => hnot' ⟨hp1, h⟩
            simp [hp1, hp2]
          · simp [hp1]
      _ ≤ ∑ _p ∈ (Finset.range (v + 1)).filter (fun p => p.Prime ∧ (v - p).Prime),
            (Real.log (N : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨hrange, hp1, hp2⟩ := Finset.mem_filter.mp hp
          have hpv : p ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hrange)
          have hW1 : W_fn ((p : ℝ) / (N : ℝ)) ≤ 1 := W_fn_le_one _
          have hW2 : W_fn (((v - p : ℕ) : ℝ) / (N : ℝ)) ≤ 1 := W_fn_le_one _
          have hW1nn : 0 ≤ W_fn ((p : ℝ) / (N : ℝ)) := W_fn_nonneg _
          have hW2nn : 0 ≤ W_fn (((v - p : ℕ) : ℝ) / (N : ℝ)) := W_fn_nonneg _
          have hlp : Real.log (p : ℝ) ≤ Real.log (N : ℝ) :=
            Real.log_le_log (by exact_mod_cast hp1.pos) (by exact_mod_cast hpv.trans hv_le_N)
          have hlq : Real.log ((v - p : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
            Real.log_le_log (by exact_mod_cast hp2.pos) (by exact_mod_cast (Nat.sub_le v p).trans hv_le_N)
          have hlp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp1.one_le)
          have hlq_nn : 0 ≤ Real.log ((v - p : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hp2.one_le)
          unfold θw
          simp only [hp1, hp2, ite_true]
          have ha : W_fn ((p : ℝ) / (N : ℝ)) * Real.log (p : ℝ) ≤ Real.log (N : ℝ) := by nlinarith
          have hb : W_fn (((v - p : ℕ) : ℝ) / (N : ℝ)) * Real.log ((v - p : ℕ) : ℝ) ≤ Real.log (N : ℝ) := by nlinarith
          have ha_nn : 0 ≤ W_fn ((p : ℝ) / (N : ℝ)) * Real.log (p : ℝ) := mul_nonneg hW1nn hlp_nn
          have hb_nn : 0 ≤ W_fn (((v - p : ℕ) : ℝ) / (N : ℝ)) * Real.log ((v - p : ℕ) : ℝ) := mul_nonneg hW2nn hlq_nn
          nlinarith
      _ = (((Finset.range (v + 1)).filter (fun p => p.Prime ∧ (v - p).Prime)).card : ℝ) *
            (Real.log (N : ℝ)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((OAI.Problem337.PrimePairSieve.primePairs v).card : ℝ) * (Real.log (N : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (sq_nonneg _)
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hlog_sq : (Real.log (N : ℝ)) ^ 2 ≤ 4 * (Real.log (v : ℝ)) ^ 2 := by
    nlinarith only [hlogN_le_2logv, hlogN_nn, hlogv_pos]
  have hsel := hSelberg v hv_ge_X0 hv_even
  have hsing_nn : 0 ≤ CentralSelberg.singular v := (by linarith [CentralSelberg.singular_one_le v])
  calc R_W_fn W_fn N v
      ≤ ((OAI.Problem337.PrimePairSieve.primePairs v).card : ℝ) * (4 * (Real.log (v : ℝ)) ^ 2) :=
        hRW_le.trans (mul_le_mul_of_nonneg_left hlog_sq (Nat.cast_nonneg _))
    _ = 4 * (((OAI.Problem337.PrimePairSieve.primePairs v).card : ℝ) * (Real.log (v : ℝ)) ^ 2) := by ring
    _ ≤ 4 * (4114 * (v : ℝ) * CentralSelberg.singular v) :=
        mul_le_mul_of_nonneg_left hsel (by norm_num)
    _ ≤ 4 * (4114 * (N : ℝ) * CentralSelberg.singular v) := by
        have h1 : 4114 * (v : ℝ) * CentralSelberg.singular v ≤ 4114 * (N : ℝ) * CentralSelberg.singular v :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvN_R (by norm_num)) hsing_nn
        linarith
    _ ≤ (8 * 4114) * (N : ℝ) * CentralSelberg.singular v := by
        have hnn : 0 ≤ 4114 * (N : ℝ) * CentralSelberg.singular v := by positivity
        linarith

theorem cubic_sieve_L2_bound :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∃ N₀ : ℕ, 10000 ≤ N₀ ∧
      ∀ N M : ℕ, N₀ ≤ N → Even N →
        (Real.log (N : ℝ)) ^ 2 ≤ (M : ℝ) → (M : ℝ) ^ 4 ≤ (N : ℝ) →
        ∃ S : ℕ → ℝ,
          (∀ m ∈ Finset.Icc 1 M, 0 ≤ S m ∧ R_W_fn W_fn N (N - 2 * m ^ 3) ≤ C₁ * (N : ℝ) * S m) ∧
          ∑ m ∈ Finset.Icc 1 M, (S m) ^ 2 ≤ C₂ * (M : ℝ) := by
  obtain ⟨X₀, _, hSelberg⟩ := primePairs_mul_log_sq_le
  obtain ⟨C₂, hC₂, N₂, hN₂, hL2⟩ := cubic_sum_singular_sq_le
  refine ⟨8 * 4114, C₂, by norm_num, hC₂, max (max N₂ (2 * X₀)) 20000,
    le_trans (by norm_num) (le_max_right _ _), ?_⟩
  intro N M hN hEven hMlo hMhi
  have hN2 : N₂ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have h2X0 : 2 * X₀ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN20000 : 20000 ≤ N := (le_max_right _ _).trans hN
  obtain ⟨K, hNK⟩ := hEven
  have hKeq : N = 2 * K := by omega
  have h2M3_lt : 5 * (2 * M ^ 3) < N := by
    have hM3R : (M : ℝ) ^ 3 ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hMhi (by norm_num : (0 : ℝ) ≤ 3 / 4)
      have h2 : ((M : ℝ) ^ (4 : ℕ)) ^ (3 / 4 : ℝ) = (M : ℝ) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast (M : ℝ) 4, ← Real.rpow_mul (Nat.cast_nonneg M)]
        norm_num
      rwa [h2] at h1
    have h10 : 10 * (N : ℝ) ^ (3 / 4 : ℝ) < (N : ℝ) := by
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      have h4 : (10 : ℝ) ^ 4 < (N : ℝ) := by
        have : (20000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN20000
        linarith
      have h14 : (10 : ℝ) < (N : ℝ) ^ (1 / 4 : ℝ) := by
        have hlt := Real.rpow_lt_rpow (by positivity) h4 (by norm_num : (0 : ℝ) < 1 / 4)
        have heq : ((10 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = 10 := by
          rw [← Real.rpow_natCast (10 : ℝ) 4, ← Real.rpow_mul (by norm_num)]; norm_num
        rwa [heq] at hlt
      have hmul : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) = (N : ℝ) := by
        rw [← Real.rpow_add hNpos]; norm_num
      nlinarith [Real.rpow_pos_of_pos hNpos (3 / 4 : ℝ)]
    have hR : 5 * (2 * (M : ℝ) ^ 3) < (N : ℝ) := by linarith
    exact_mod_cast hR
  refine ⟨fun m => CentralSelberg.singular (N - 2 * m ^ 3), ?_, hL2 N M hN2 ⟨K, hNK⟩ hMlo hMhi⟩
  intro m hm
  refine ⟨by linarith [CentralSelberg.singular_one_le (N - 2 * m ^ 3)], ?_⟩
  exact cubic_sieve_pointwise (by omega) h2X0 hKeq h2M3_lt hSelberg m hm

/-! ## Section 4: Cubic singular series lower bound and error sum -/

lemma odd_not3_sqf_two_pow_totient_sq (r : ℕ) (hodd : ¬ 2 ∣ r) (hnot3 : ¬ 3 ∣ r) (hsq : Squarefree r) :
    (2 : ℝ) ^ r.primeFactors.card * (r : ℝ) ^ (3 / 2 : ℝ) ≤ 2 * (r.totient : ℝ) ^ 2 := by
  have hr0 : r ≠ 0 := hsq.ne_zero
  have h4 : (4 : ℝ) ^ r.primeFactors.card * (r : ℝ) ^ 3 ≤ 4 * (r.totient : ℝ) ^ 4 := by
    have hnat : 4 ^ r.primeFactors.card * r ^ 3 ≤ 4 * r.totient ^ 4 := by
      have hprod : ∏ p ∈ r.primeFactors, p = r := Nat.prod_primeFactors_of_squarefree hsq
      have hphi : ∏ p ∈ r.primeFactors, (p - 1) = r.totient := by
        rw [Nat.totient_eq_prod_factorization hr0, Finsupp.prod, Nat.support_factorization]
        refine Finset.prod_congr rfl fun p hp => ?_
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hfac1 : r.factorization p = 1 := by
          have hge1 := (hpr.dvd_iff_one_le_factorization hr0).mp (Nat.dvd_of_mem_primeFactors hp)
          have hle1 : r.factorization p ≤ 1 := by
            by_contra hgt
            exact hpr.not_isUnit (hsq p (by
              rw [← sq]; exact (hpr.pow_dvd_iff_le_factorization hr0).mpr (by omega)))
          omega
        rw [hfac1]; simp
      rw [← hphi]
      have h4prod : 4 ^ r.primeFactors.card * r ^ 3 = ∏ p ∈ r.primeFactors, (4 * p ^ 3) := by
        calc 4 ^ r.primeFactors.card * r ^ 3
            = (∏ _p ∈ r.primeFactors, 4) * (∏ p ∈ r.primeFactors, p) ^ 3 := by
              rw [Finset.prod_const, hprod]
          _ = (∏ _p ∈ r.primeFactors, 4) * (∏ p ∈ r.primeFactors, p ^ 3) := by
              rw [Finset.prod_pow]
          _ = ∏ p ∈ r.primeFactors, (4 * p ^ 3) := (Finset.prod_mul_distrib).symm
      rw [h4prod, ← Finset.prod_pow]
      have hge11 : ∀ p ∈ r.primeFactors, p ≠ 5 → p ≠ 7 → 4 * p ^ 3 ≤ (p - 1) ^ 4 := by
        intro p hp hp5 hp7
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hp2 : p ≠ 2 := fun h => hodd (h ▸ Nat.dvd_of_mem_primeFactors hp)
        have hp3 : p ≠ 3 := fun h => hnot3 (h ▸ Nat.dvd_of_mem_primeFactors hp)
        have hp11 : 11 ≤ p := by
          by_contra hlt
          have hcases : p = 4 ∨ p = 6 ∨ p = 8 ∨ p = 9 ∨ p = 10 := by
            have := hpr.two_le; omega
          rcases hcases with rfl | rfl | rfl | rfl | rfl <;> exact (by decide : ¬ Nat.Prime _) hpr
        set t := p - 11
        have hp_eq : p = t + 11 := by omega
        rw [hp_eq]
        have hsub : t + 11 - 1 = t + 10 := by omega
        rw [hsub]
        nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
      set Sbig := (r.primeFactors.erase 5).erase 7
      have hbig : ∏ p ∈ Sbig, (4 * p ^ 3) ≤ ∏ p ∈ Sbig, (p - 1) ^ 4 := by
        refine Finset.prod_le_prod fun p hp => ?_
        have hne7 := (Finset.mem_erase.mp hp).1
        have hmem5 := (Finset.mem_erase.mp hp).2
        have hne5 := (Finset.mem_erase.mp hmem5).1
        exact hge11 p (Finset.mem_erase.mp hmem5).2 hne5 hne7
      by_cases h5 : 5 ∈ r.primeFactors <;> by_cases h7 : 7 ∈ r.primeFactors
      · have h7' : 7 ∈ r.primeFactors.erase 5 := Finset.mem_erase.mpr ⟨by norm_num, h7⟩
        rw [← Finset.mul_prod_erase _ _ h5, ← Finset.mul_prod_erase _ _ h7',
          ← Finset.mul_prod_erase _ _ h5, ← Finset.mul_prod_erase _ _ h7']
        calc (4 * 5 ^ 3) * ((4 * 7 ^ 3) * ∏ p ∈ Sbig, (4 * p ^ 3))
            = (4 * 5 ^ 3 * (4 * 7 ^ 3)) * ∏ p ∈ Sbig, (4 * p ^ 3) := by ring
          _ ≤ (4 * ((5 - 1) ^ 4 * (7 - 1) ^ 4)) * ∏ p ∈ Sbig, (p - 1) ^ 4 :=
              Nat.mul_le_mul (by norm_num) hbig
          _ = 4 * ((5 - 1) ^ 4 * ((7 - 1) ^ 4 * ∏ p ∈ Sbig, (p - 1) ^ 4)) := by ring
      · have hSbig : Sbig = r.primeFactors.erase 5 :=
          Finset.erase_eq_of_notMem (fun h => h7 (Finset.mem_of_mem_erase h))
        rw [hSbig] at hbig
        rw [← Finset.mul_prod_erase _ _ h5, ← Finset.mul_prod_erase _ _ h5]
        calc (4 * 5 ^ 3) * ∏ p ∈ r.primeFactors.erase 5, (4 * p ^ 3)
            ≤ (4 * (5 - 1) ^ 4) * ∏ p ∈ r.primeFactors.erase 5, (p - 1) ^ 4 :=
              Nat.mul_le_mul (by norm_num) hbig
          _ = 4 * ((5 - 1) ^ 4 * ∏ p ∈ r.primeFactors.erase 5, (p - 1) ^ 4) := by ring
      · have hSbig : Sbig = r.primeFactors.erase 7 := by
          dsimp only [Sbig]; rw [Finset.erase_eq_of_notMem h5]
        rw [hSbig] at hbig
        rw [← Finset.mul_prod_erase _ _ h7, ← Finset.mul_prod_erase _ _ h7]
        calc (4 * 7 ^ 3) * ∏ p ∈ r.primeFactors.erase 7, (4 * p ^ 3)
            ≤ (4 * (7 - 1) ^ 4) * ∏ p ∈ r.primeFactors.erase 7, (p - 1) ^ 4 :=
              Nat.mul_le_mul (by norm_num) hbig
          _ = 4 * ((7 - 1) ^ 4 * ∏ p ∈ r.primeFactors.erase 7, (p - 1) ^ 4) := by ring
      · have hSbig : Sbig = r.primeFactors := by
          dsimp only [Sbig]; rw [Finset.erase_eq_of_notMem h5, Finset.erase_eq_of_notMem h7]
        rw [hSbig] at hbig
        exact hbig.trans (Nat.le_mul_of_pos_left _ (by norm_num))
    exact_mod_cast hnat
  have hsq_lhs : ((2 : ℝ) ^ r.primeFactors.card * (r : ℝ) ^ (3 / 2 : ℝ)) ^ 2 =
      (4 : ℝ) ^ r.primeFactors.card * (r : ℝ) ^ 3 := by
    rw [mul_pow, ← pow_mul, mul_comm r.primeFactors.card 2, pow_mul,
      ← Real.rpow_natCast ((r : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (Nat.cast_nonneg r)]
    norm_num
  have hsq_rhs : (2 * (r.totient : ℝ) ^ 2) ^ 2 = 4 * (r.totient : ℝ) ^ 4 := by ring
  nlinarith [mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) r.primeFactors.card)
    (Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) r) (3 / 2 : ℝ)),
    sq_nonneg ((r.totient : ℝ) ^ 2)]

lemma cubic_singular_series_sum_lower (K R₀ : ℕ) (hR : 1024 ≤ R₀) :
    (1 / 4 : ℝ) ≤ ∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r),
      (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (r.totient : ℝ) ^ 2) *
        ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) * (cubicRootCount K d : ℝ) := by
  let aK : ℕ → ℝ := fun r =>
    (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (r.totient : ℝ) ^ 2) *
      ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) * (cubicRootCount K d : ℝ)
  have haK_prod : ∀ r : ℕ, ¬ 2 ∣ r → Squarefree r →
      aK r = ∏ p ∈ r.primeFactors, (((cubicRootCount K p : ℝ) - 1) / (((p : ℝ) - 1) ^ 2)) := by
    intro r _ hsq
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
    have hconv : ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) * (cubicRootCount K d : ℝ) =
        ∏ p ∈ r.primeFactors, ((cubicRootCount K p : ℝ) - 1) := by
      have hprod_eq : ∏ p ∈ r.primeFactors, p = r := Nat.prod_primeFactors_of_squarefree hsq
      have hbij : ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) * (cubicRootCount K d : ℝ) =
          ∑ s ∈ r.primeFactors.powerset,
            ((ArithmeticFunction.moebius (∏ p ∈ r.primeFactors \ s, p) : ℤ) : ℝ) *
              (cubicRootCount K (∏ p ∈ s, p) : ℝ) := by
        refine (Finset.sum_bij (fun s _ => ∏ p ∈ s, p) ?_ ?_ ?_ ?_).symm
        · intro s hs
          have hsub := Finset.mem_powerset.mp hs
          rw [Nat.mem_divisors]
          refine ⟨?_, hr0⟩
          rw [← hprod_eq]
          exact Finset.prod_dvd_prod_of_subset s r.primeFactors (fun p => p) hsub
        · intro s1 hs1 s2 hs2 heq
          have h1 := Finset.mem_powerset.mp hs1
          have h2 := Finset.mem_powerset.mp hs2
          ext p
          have hmem : ∀ s ⊆ r.primeFactors, p ∈ s ↔ p.Prime ∧ p ∣ ∏ q ∈ s, q := by
            intro s hs
            constructor
            · intro hps
              exact ⟨Nat.prime_of_mem_primeFactors (hs hps), Finset.dvd_prod_of_mem _ hps⟩
            · rintro ⟨hp, hdvd⟩
              obtain ⟨q, hqs, hpq⟩ := (prime_dvd_finset_prod_iff hp).mp hdvd
              exact (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors (hs hqs))).mp hpq ▸ hqs
          rw [hmem s1 h1, hmem s2 h2, heq]
        · intro d hd
          obtain ⟨hdr, _⟩ := Nat.mem_divisors.mp hd
          have hd_sqf : Squarefree d := hsq.squarefree_of_dvd hdr
          refine ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hdr hr0),
            Nat.prod_primeFactors_of_squarefree hd_sqf⟩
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
            (cubicRootCount K (∏ p ∈ s, p) : ℝ) =
          (∏ _p ∈ r.primeFactors \ s, (-1 : ℝ)) * (∏ p ∈ s, (cubicRootCount K p : ℝ)) := by
        intro s hs
        have hsub := Finset.mem_powerset.mp hs
        have hds_dvd : (∏ p ∈ s, p) ∣ r := by
          rw [← hprod_eq]; exact Finset.prod_dvd_prod_of_subset s r.primeFactors (fun p => p) hsub
        have hds : Squarefree (∏ p ∈ s, p) := hsq.squarefree_of_dvd hds_dvd
        have hds_pos : 0 < ∏ p ∈ s, p :=
          Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (hsub hp)).pos
        have hpf_s : (∏ p ∈ s, p).primeFactors = s :=
          primeFactors_prod_primes fun p hp => Nat.prime_of_mem_primeFactors (hsub hp)
        have hqr : (cubicRootCount K (∏ p ∈ s, p) : ℝ) = ∏ p ∈ s, (cubicRootCount K p : ℝ) := by
          rw [cubicRootCount_eq_prod_primes K _ hds_pos hds, hpf_s, Nat.cast_prod]
        have hmu_t : ((ArithmeticFunction.moebius (∏ p ∈ r.primeFactors \ s, p) : ℤ) : ℝ) =
            ∏ _p ∈ r.primeFactors \ s, (-1 : ℝ) :=
          moebius_prod_primes fun p hp => Nat.prime_of_mem_primeFactors (Finset.sdiff_subset hp)
        rw [hqr, hmu_t]
      rw [Finset.sum_congr rfl hterm]
      have hsub_add : ∏ p ∈ r.primeFactors, ((cubicRootCount K p : ℝ) - 1) =
          ∏ p ∈ r.primeFactors, ((cubicRootCount K p : ℝ) + (-1 : ℝ)) :=
        Finset.prod_congr rfl fun _ _ => by ring
      rw [hsub_add, Finset.prod_add]
      refine Finset.sum_congr rfl fun s _ => mul_comm _ _
    dsimp only [aK]
    rw [hmu2, hphi, hconv, one_div, inv_mul_eq_div, Finset.prod_div_distrib, Finset.prod_pow]
  set P := (Finset.Icc 3 R₀).filter Nat.Prime
  set E : ℝ := ∏ p ∈ P, (1 + ((cubicRootCount K p : ℝ) - 1) / (((p : ℝ) - 1) ^ 2))
  have hE_lower : (1 / 2 : ℝ) ≤ E := by
    have h1 : ∏ p ∈ P, (1 - 1 / (((p : ℝ) - 1) ^ 2)) ≤ E := by
      refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
      · have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
        have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
        have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
        have hle : 1 / (((p : ℝ) - 1) ^ 2) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsq
        linarith
      · have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
        have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
        have hden : 0 < ((p : ℝ) - 1) ^ 2 := by nlinarith
        have hqnn : (0 : ℝ) ≤ (cubicRootCount K p : ℝ) := Nat.cast_nonneg _
        have hdiv : -1 / (((p : ℝ) - 1) ^ 2) ≤ ((cubicRootCount K p : ℝ) - 1) / (((p : ℝ) - 1) ^ 2) :=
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
        · intro hps
          exact ⟨(Finset.mem_filter.mp (hs hps)).2, Finset.dvd_prod_of_mem _ hps⟩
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
        |aK r| ≤ 2 / ((r : ℝ) ^ (3 / 2 : ℝ)) := by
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
      rw [haK_prod _ hodd hsq]
      by_cases h3 : 3 ∣ ∏ p ∈ s, p
      · have h3mem : 3 ∈ (∏ p ∈ s, p).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hpos.ne'⟩
        have hzero : ∏ p ∈ (∏ q ∈ s, q).primeFactors,
            (((cubicRootCount K p : ℝ) - 1) / (((p : ℝ) - 1) ^ 2)) = 0 := by
          refine Finset.prod_eq_zero h3mem ?_
          rw [cubicRootCount_three K]; norm_num
        rw [hzero, abs_zero]
        positivity
      · rw [Finset.abs_prod]
        have hprod_le : ∏ p ∈ (∏ q ∈ s, q).primeFactors,
              |((cubicRootCount K p : ℝ) - 1) / (((p : ℝ) - 1) ^ 2)| ≤
            (2 : ℝ) ^ (∏ q ∈ s, q).primeFactors.card / ((∏ q ∈ s, q).totient : ℝ) ^ 2 := by
          have hphi : ((∏ q ∈ s, q).totient : ℝ) = ∏ p ∈ (∏ q ∈ s, q).primeFactors, ((p : ℝ) - 1) := by
            rw [Nat.totient_eq_prod_factorization hpos.ne', Finsupp.prod, Nat.support_factorization, Nat.cast_prod]
            refine Finset.prod_congr rfl fun p hp => ?_
            have hpr := Nat.prime_of_mem_primeFactors hp
            have hfac1 : (∏ q ∈ s, q).factorization p = 1 := by
              have hge1 := (hpr.dvd_iff_one_le_factorization hpos.ne').mp (Nat.dvd_of_mem_primeFactors hp)
              have hle1 : (∏ q ∈ s, q).factorization p ≤ 1 := by
                by_contra hgt
                exact hpr.not_isUnit (hsq p (by
                  rw [← sq]; exact (hpr.pow_dvd_iff_le_factorization hpos.ne').mpr (by omega)))
              omega
            rw [hfac1, Nat.sub_self, pow_zero, one_mul, Nat.cast_sub hpr.one_le, Nat.cast_one]
          rw [hphi, ← Finset.prod_pow, ← Finset.prod_const, ← Finset.prod_div_distrib]
          refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p hp => ?_
          have hpr := Nat.prime_of_mem_primeFactors hp
          have hqle : cubicRootCount K p ≤ 3 := cubicRootCount_prime_le K p hpr
          have habs2 : |(cubicRootCount K p : ℝ) - 1| ≤ 2 := by
            rw [abs_le]
            have hqR : (cubicRootCount K p : ℝ) ≤ 3 := by exact_mod_cast hqle
            have hqnn : (0 : ℝ) ≤ (cubicRootCount K p : ℝ) := Nat.cast_nonneg _
            constructor <;> linarith
          rw [abs_div, abs_of_nonneg (sq_nonneg ((p : ℝ) - 1))]
          exact div_le_div_of_nonneg_right habs2 (sq_nonneg _)
        have htot := odd_not3_sqf_two_pow_totient_sq _ hodd h3 hsq
        have htot_pos : (0 : ℝ) < ((∏ q ∈ s, q).totient : ℝ) ^ 2 := by
          have : 0 < (∏ q ∈ s, q).totient := Nat.totient_pos.mpr hpos
          positivity
        have hr32_pos : (0 : ℝ) < ((∏ q ∈ s, q : ℕ) : ℝ) ^ (3 / 2 : ℝ) :=
          Real.rpow_pos_of_pos (by positivity) _
        refine hprod_le.trans ?_
        rw [div_le_div_iff₀ htot_pos hr32_pos]
        exact htot
    calc |∑ r ∈ R_smooth.filter (fun r => R₀ < r), aK r|
        ≤ ∑ r ∈ R_smooth.filter (fun r => R₀ < r), |aK r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ R_smooth.filter (fun r => R₀ < r), 2 / ((r : ℝ) ^ (3 / 2 : ℝ)) :=
          Finset.sum_le_sum habs_term
      _ ≤ ∑ r ∈ Finset.Ioc R₀ Mmax, 2 / ((r : ℝ) ^ (3 / 2 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_Ioc fun _ _ _ => by positivity
      _ = 2 * ∑ r ∈ Finset.Ioc R₀ Mmax, (1 : ℝ) / ((r : ℝ) ^ (3 / 2 : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 2 * (2 / Real.sqrt (R₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_rpow_three_halves_tail R₀ (by omega) Mmax) (by norm_num)
      _ ≤ 1 / 4 := by
          have hsq : (32 : ℝ) ≤ Real.sqrt (R₀ : ℝ) := by
            rw [Real.le_sqrt (by norm_num) (by positivity)]
            exact_mod_cast hR
          have hpos : 0 < Real.sqrt (R₀ : ℝ) := by linarith
          rw [show 2 * (2 / Real.sqrt (R₀ : ℝ)) = 4 / Real.sqrt (R₀ : ℝ) by ring,
            div_le_div_iff₀ hpos (by norm_num)]
          linarith
  have habs_le := (abs_le.mp htail_le).2
  change _ ≤ ∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r), aK r
  rw [hsum_eq_filt]
  linarith

lemma cubic_singular_error_sum_le (K R₀ : ℕ) (hR : 4 ≤ R₀) :
    ∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r),
      (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (r.totient : ℝ) ^ 2) *
        ∑ d ∈ r.divisors, (d : ℝ) * (cubicRootCount K d : ℝ) ≤
      Real.exp 66 * (Real.log (R₀ : ℝ)) ^ 12 := by
  set P := (Finset.Icc 3 R₀).filter Nat.Prime
  have hterm_le : ∀ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r),
      (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (r.totient : ℝ) ^ 2) *
        ∑ d ∈ r.divisors, (d : ℝ) * (cubicRootCount K d : ℝ) ≤
      if Squarefree r then ∏ p ∈ r.primeFactors, ((1 + 3 * (p : ℝ)) / (((p : ℝ) - 1) ^ 2)) else 0 := by
    intro r _
    by_cases hsq : Squarefree r
    · simp only [hsq, ite_true]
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
      have hdiv_le : ∑ d ∈ r.divisors, (d : ℝ) * (cubicRootCount K d : ℝ) ≤
          ∏ p ∈ r.primeFactors, (1 + 3 * (p : ℝ)) := by
        rw [Finset.prod_one_add]
        have hprod_eq : ∏ p ∈ r.primeFactors, p = r := Nat.prod_primeFactors_of_squarefree hsq
        have hbij : ∑ d ∈ r.divisors, (d : ℝ) * (cubicRootCount K d : ℝ) =
            ∑ s ∈ r.primeFactors.powerset, ((∏ p ∈ s, p : ℕ) : ℝ) * (cubicRootCount K (∏ p ∈ s, p) : ℝ) := by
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
        have hds_dvd : (∏ p ∈ s, p) ∣ r := by
          rw [← hprod_eq]; exact Finset.prod_dvd_prod_of_subset s r.primeFactors (fun p => p) hsub
        have hds : Squarefree (∏ p ∈ s, p) := hsq.squarefree_of_dvd hds_dvd
        have hds_pos : 0 < ∏ p ∈ s, p :=
          Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (hsub hp)).pos
        have hpf_s : (∏ p ∈ s, p).primeFactors = s :=
          primeFactors_prod_primes fun p hp => Nat.prime_of_mem_primeFactors (hsub hp)
        have hqle : (cubicRootCount K (∏ p ∈ s, p) : ℝ) ≤ (3 : ℝ) ^ s.card := by
          have := cubicRootCount_le_three_pow K (∏ p ∈ s, p) hds_pos hds
          rw [hpf_s] at this
          exact_mod_cast this
        calc ((∏ p ∈ s, p : ℕ) : ℝ) * (cubicRootCount K (∏ p ∈ s, p) : ℝ)
            ≤ (∏ p ∈ s, (p : ℝ)) * ((3 : ℝ) ^ s.card) := by
              rw [Nat.cast_prod]
              exact mul_le_mul_of_nonneg_left hqle (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
          _ = ∏ p ∈ s, (3 * (p : ℝ)) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, mul_comm]
      rw [hmu2, hphi, one_div, inv_mul_eq_div, Finset.prod_div_distrib, Finset.prod_pow]
      exact div_le_div_of_nonneg_right hdiv_le (sq_nonneg _)
    · simp only [hsq, ite_false, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
      simp
  calc ∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r),
        (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (r.totient : ℝ) ^ 2) *
          ∑ d ∈ r.divisors, (d : ℝ) * (cubicRootCount K d : ℝ)
      ≤ ∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r),
          if Squarefree r then ∏ p ∈ r.primeFactors, ((1 + 3 * (p : ℝ)) / (((p : ℝ) - 1) ^ 2)) else 0 :=
        Finset.sum_le_sum hterm_le
    _ = ∑ r ∈ ((Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r)).filter Squarefree,
          ∏ p ∈ r.primeFactors, ((1 + 3 * (p : ℝ)) / (((p : ℝ) - 1) ^ 2)) := (Finset.sum_filter _ _).symm
    _ ≤ ∑ s ∈ P.powerset, ∏ p ∈ s, ((1 + 3 * (p : ℝ)) / (((p : ℝ) - 1) ^ 2)) := by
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
              ∏ p ∈ s, ((1 + 3 * (p : ℝ)) / (((p : ℝ) - 1) ^ 2)) =
            ∑ r ∈ ((Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r)).filter Squarefree,
              ∏ p ∈ r.primeFactors, ((1 + 3 * (p : ℝ)) / (((p : ℝ) - 1) ^ 2)) :=
          Finset.sum_image hinj
        rw [← himg_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg hmaps fun _ _ _ =>
          Finset.prod_nonneg fun _ _ => div_nonneg (by positivity) (sq_nonneg _)
    _ = ∏ p ∈ P, (1 + (1 + 3 * (p : ℝ)) / (((p : ℝ) - 1) ^ 2)) := (Finset.prod_one_add _).symm
    _ ≤ ∏ p ∈ P, Real.exp ((1 + 3 * (p : ℝ)) / (((p : ℝ) - 1) ^ 2)) :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p _ => by
          linarith [Real.add_one_le_exp ((1 + 3 * (p : ℝ)) / (((p : ℝ) - 1) ^ 2))]
    _ = Real.exp (∑ p ∈ P, (1 + 3 * (p : ℝ)) / (((p : ℝ) - 1) ^ 2)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (12 * Real.log (Real.log (R₀ : ℝ)) + 66) := by
        apply Real.exp_le_exp.mpr
        have hterm2 : ∀ p ∈ P, (1 + 3 * (p : ℝ)) / (((p : ℝ) - 1) ^ 2) ≤
            6 / (p : ℝ) + 15 / ((p : ℝ) ^ 2) := by
          intro p hp
          have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
          have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
          have hden1 : 0 < ((p : ℝ) - 1) ^ 2 := by nlinarith
          have hden2 : 0 < (p : ℝ) ^ 2 := by positivity
          rw [show 6 / (p : ℝ) + 15 / ((p : ℝ) ^ 2) = (6 * (p : ℝ) + 15) / ((p : ℝ) ^ 2) by
            field_simp [show (p : ℝ) ≠ 0 by linarith]]
          rw [div_le_div_iff₀ hden1 hden2]
          set t : ℝ := (p : ℝ) - 3
          have ht : 0 ≤ t := by linarith
          have hp_eq : (p : ℝ) = t + 3 := by dsimp only [t]; ring
          rw [hp_eq]
          nlinarith [sq_nonneg t]
        have hPsub1 : P ⊆ (Finset.Icc 2 R₀).filter Nat.Prime := fun p hp => by
          obtain ⟨hIcc, hpr⟩ := Finset.mem_filter.mp hp
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hIcc
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, h2⟩, hpr⟩
        have hPsub2 : P ⊆ Finset.Icc 1 R₀ := fun p hp => by
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
          exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
        calc ∑ p ∈ P, (1 + 3 * (p : ℝ)) / (((p : ℝ) - 1) ^ 2)
            ≤ ∑ p ∈ P, (6 / (p : ℝ) + 15 / ((p : ℝ) ^ 2)) := Finset.sum_le_sum hterm2
          _ = 6 * (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) + 15 * (∑ p ∈ P, (1 : ℝ) / ((p : ℝ) ^ 2)) := by
              rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
              congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ 6 * (2 * Real.log (Real.log (R₀ : ℝ)) + 6) + 15 * 2 := by
              have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hPsub1 fun _ _ _ => by positivity).trans
                (sum_prime_inv_le R₀ hR)
              have h2 := (Finset.sum_le_sum_of_subset_of_nonneg hPsub2 fun _ _ _ => by positivity).trans
                (sum_inv_sq_Icc_le_two R₀)
              linarith
          _ = 12 * Real.log (Real.log (R₀ : ℝ)) + 66 := by ring
    _ = Real.exp 66 * (Real.log (R₀ : ℝ)) ^ 12 := by
        rw [Real.exp_add, mul_comm]
        congr 1
        have hlogR_pos : 0 < Real.log (R₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < R₀))
        rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hlogR_pos]

/-! ## Section 5: Major-arc main term lower bound -/

lemma ramanujan_odd_even_eq (r k : ℕ) (hr : 1 ≤ r) (hodd : ¬ 2 ∣ r) :
    ∑ a ∈ (Finset.Icc 1 r).filter (fun a => Nat.Coprime a r),
        e (-(((2 * k : ℕ) : ℝ) * (a : ℝ) / (r : ℝ))) =
      ((∑ d ∈ r.divisors, (ArithmeticFunction.moebius (r / d) : ℝ) *
        (if d ∣ k then (d : ℝ) else 0) : ℝ) : ℂ) := by
  rw [ramanujan_sum_eq r (2 * k) hr]
  congr 1
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_dvd_r : d ∣ r := Nat.dvd_of_mem_divisors hd
  have hd_odd : ¬ 2 ∣ d := fun h => hodd (h.trans hd_dvd_r)
  have hcop2 : d.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hd_odd).symm
  have hiff : d ∣ 2 * k ↔ d ∣ k :=
    ⟨fun h => hcop2.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h 2⟩
  simp [hiff]

lemma ramanujan_two_mul_odd_eq (r k : ℕ) (hr : 1 ≤ r) (hodd : ¬ 2 ∣ r) :
    ∑ a ∈ (Finset.Icc 1 (2 * r)).filter (fun a => Nat.Coprime a (2 * r)),
        e (-(((2 * k : ℕ) : ℝ) * (a : ℝ) / ((2 * r : ℕ) : ℝ))) =
      ((∑ d ∈ r.divisors, (ArithmeticFunction.moebius (r / d) : ℝ) *
        (if d ∣ k then (d : ℝ) else 0) : ℝ) : ℂ) := by
  have hbij : ∑ a ∈ (Finset.Icc 1 (2 * r)).filter (fun a => Nat.Coprime a (2 * r)),
        e (-(((2 * k : ℕ) : ℝ) * (a : ℝ) / ((2 * r : ℕ) : ℝ))) =
      ∑ c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r),
        e (-((k : ℝ) * (c : ℝ) / (r : ℝ))) := by
    refine Finset.sum_bij (fun a _ => if a ≤ r then a else a - r) ?_ ?_ ?_ ?_
    · intro a ha
      obtain ⟨haI, hcop⟩ := Finset.mem_filter.mp ha
      obtain ⟨ha1, ha2r⟩ := Finset.mem_Icc.mp haI
      have hcopr : Nat.Coprime a r := (Nat.coprime_mul_iff_right.mp hcop).2
      rw [Finset.mem_filter, Finset.mem_Icc]
      split_ifs with hle
      · exact ⟨⟨ha1, hle⟩, hcopr⟩
      · refine ⟨⟨by omega, by omega⟩, ?_⟩
        have heq : (a - r) + r = a := by omega
        rw [← heq] at hcopr
        exact (Nat.coprime_add_self_right.mp hcopr.symm).symm
    · intro a₁ ha₁ a₂ ha₂ heq
      obtain ⟨ha₁I, hcop₁⟩ := Finset.mem_filter.mp ha₁
      obtain ⟨ha₂I, hcop₂⟩ := Finset.mem_filter.mp ha₂
      obtain ⟨h1lo, h1hi⟩ := Finset.mem_Icc.mp ha₁I
      obtain ⟨h2lo, h2hi⟩ := Finset.mem_Icc.mp ha₂I
      have ha₁_odd : ¬ 2 ∣ a₁ := fun h => by
        have h2 : 2 ∣ Nat.gcd a₁ (2 * r) := Nat.dvd_gcd h (dvd_mul_right 2 r)
        rw [hcop₁.gcd_eq_one] at h2; omega
      have ha₂_odd : ¬ 2 ∣ a₂ := fun h => by
        have h2 : 2 ∣ Nat.gcd a₂ (2 * r) := Nat.dvd_gcd h (dvd_mul_right 2 r)
        rw [hcop₂.gcd_eq_one] at h2; omega
      have hodd' : ¬ HMod.hMod r 2 = 0 := mt Nat.dvd_iff_mod_eq_zero.mpr hodd
      rw [Nat.dvd_iff_mod_eq_zero] at ha₁_odd ha₂_odd
      split_ifs at heq with h1 h2
      · exact heq
      · omega
      · omega
      · omega
    · intro c hc
      obtain ⟨hcI, hcopc⟩ := Finset.mem_filter.mp hc
      obtain ⟨hc1, hcr⟩ := Finset.mem_Icc.mp hcI
      by_cases hc2 : 2 ∣ c
      · refine ⟨c + r, ?_, by simp [show ¬ c + r ≤ r by omega]⟩
        rw [Finset.mem_filter, Finset.mem_Icc]
        have hodd_cr : ¬ 2 ∣ (c + r) := fun h => hodd ((Nat.dvd_add_right hc2).mp h)
        have hcop2 : Nat.Coprime (c + r) 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hodd_cr).symm
        have hcopr : Nat.Coprime (c + r) r := (Nat.coprime_add_self_right.mpr hcopc.symm).symm
        exact ⟨⟨by omega, by omega⟩, hcop2.mul_right hcopr⟩
      · refine ⟨c, ?_, by simp [hcr]⟩
        rw [Finset.mem_filter, Finset.mem_Icc]
        have hcop2 : Nat.Coprime c 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hc2).symm
        exact ⟨⟨hc1, by omega⟩, hcop2.mul_right hcopc⟩
    · intro a ha
      obtain ⟨haI, _⟩ := Finset.mem_filter.mp ha
      obtain ⟨_, ha2r⟩ := Finset.mem_Icc.mp haI
      have hrne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
      split_ifs with hle
      · congr 1; push_cast; field_simp [hrne]
      · have harg : -(((2 * k : ℕ) : ℝ) * (a : ℝ) / ((2 * r : ℕ) : ℝ)) =
            -((k : ℝ) * ((a - r : ℕ) : ℝ) / (r : ℝ)) + ((-k : ℤ) : ℝ) := by
          rw [Nat.cast_sub (by omega : r ≤ a)]
          push_cast; field_simp [hrne]; ring
        rw [harg, e_add, e_int, mul_one]
  rw [hbij, ramanujan_sum_eq r k hr]

lemma Jm_cubic_diff_J0_le {KW0 KW1 : ℝ} (hKW0 : 0 ≤ KW0) (hKW1 : 0 ≤ KW1)
    (hWbdd : ∀ x, |W_fn x| ≤ KW0) (hWlip : ∀ x y, |W_fn x - W_fn y| ≤ KW1 * |x - y|)
    {N M : ℕ} (hNpos : (0 : ℝ) < (N : ℝ)) (h2M3_lt : 5 * (2 * M ^ 3) < N)
    (m : ℕ) (hm : m ∈ Finset.Icc 1 M) :
    let Jm : ℝ :=
      ∑ n ∈ Finset.Icc 1 (N - 2 * m ^ 3),
        if n ≤ N ∧ (N - 2 * m ^ 3) - n ≤ N ∧ 1 ≤ (N - 2 * m ^ 3) - n then
          W_fn ((n : ℝ) / (N : ℝ)) * W_fn ((((N - 2 * m ^ 3) - n : ℕ) : ℝ) / (N : ℝ))
        else 0
    let J0 : ℝ := ∑ n ∈ Finset.Icc 1 N, W_fn ((n : ℝ) / (N : ℝ)) * W_fn (((N - n : ℕ) : ℝ) / (N : ℝ))
    |Jm - J0| ≤ 2 * KW0 * KW1 * (M : ℝ) ^ 3 := by
  intro Jm J0
  have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
  have h2m3 : 5 * (2 * m ^ 3) < N :=
    (Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hmM 3))).trans_lt h2M3_lt
  have h2m3_R : ((2 * m ^ 3 : ℕ) : ℝ) < (N : ℝ) / 5 := by
    have h3 : (5 : ℝ) * ((2 * m ^ 3 : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast h2m3
    linarith
  have hzero_hi : ∀ n ∈ Finset.Icc 1 N, N - 2 * m ^ 3 ≤ n → W_fn ((n : ℝ) / (N : ℝ)) = 0 := by
    intro n _ hn
    apply Function.notMem_support.mp
    intro hmem
    have hhi := (div_le_iff₀ hNpos).mp (W_fn_support hmem).2
    have h1 : (N : ℝ) - ((2 * m ^ 3 : ℕ) : ℝ) ≤ (n : ℝ) := by
      rw [← Nat.cast_sub (by omega : 2 * m ^ 3 ≤ N)]
      exact_mod_cast hn
    linarith
  have hJm_eq : Jm = ∑ n ∈ Finset.Icc 1 N,
      W_fn ((n : ℝ) / (N : ℝ)) * W_fn ((((N - 2 * m ^ 3) - n : ℕ) : ℝ) / (N : ℝ)) := by
    dsimp only [Jm]
    have hsub : Finset.Icc 1 (N - 2 * m ^ 3) ⊆ Finset.Icc 1 N := fun n hn => by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
      exact Finset.mem_Icc.mpr ⟨h1, h2.trans (Nat.sub_le _ _)⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun n hn => ?_
      obtain ⟨_, hnv⟩ := Finset.mem_Icc.mp hn
      by_cases hlt : n < N - 2 * m ^ 3
      · have hcond : n ≤ N ∧ N - 2 * m ^ 3 - n ≤ N ∧ 1 ≤ N - 2 * m ^ 3 - n :=
          ⟨hnv.trans (Nat.sub_le _ _), (Nat.sub_le _ _).trans (Nat.sub_le _ _), by omega⟩
        simp [hcond]
      · simp [hzero_hi n (hsub hn) (by omega)]
    · intro n hn hnot
      have hge : N - 2 * m ^ 3 < n := by simp only [Finset.mem_Icc] at hn hnot; omega
      rw [hzero_hi n hn hge.le, zero_mul]
  rw [hJm_eq]
  dsimp only [J0]
  rw [← Finset.sum_sub_distrib]
  calc |∑ n ∈ Finset.Icc 1 N, (W_fn ((n : ℝ) / (N : ℝ)) * W_fn ((((N - 2 * m ^ 3) - n : ℕ) : ℝ) / (N : ℝ)) -
          W_fn ((n : ℝ) / (N : ℝ)) * W_fn (((N - n : ℕ) : ℝ) / (N : ℝ)))|
      ≤ ∑ n ∈ Finset.Icc 1 N, |W_fn ((n : ℝ) / (N : ℝ)) *
          (W_fn ((((N - 2 * m ^ 3) - n : ℕ) : ℝ) / (N : ℝ)) - W_fn (((N - n : ℕ) : ℝ) / (N : ℝ)))| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        refine Finset.sum_congr rfl fun _ _ => by ring_nf
    _ ≤ ∑ _n ∈ Finset.Icc 1 N, KW0 * (KW1 * (2 * (M : ℝ) ^ 3 / (N : ℝ))) := by
        refine Finset.sum_le_sum fun n hn => ?_
        obtain ⟨_, hnN⟩ := Finset.mem_Icc.mp hn
        rw [abs_mul]
        by_cases hlt : n ≤ N - 2 * m ^ 3
        · apply mul_le_mul (hWbdd _) _ (abs_nonneg _) hKW0
          refine (hWlip _ _).trans (mul_le_mul_of_nonneg_left ?_ hKW1)
          have hdiff : (((N - 2 * m ^ 3 - n : ℕ) : ℝ) / (N : ℝ)) - (((N - n : ℕ) : ℝ) / (N : ℝ)) =
              -((2 * (m : ℝ) ^ 3) / (N : ℝ)) := by
            rw [Nat.cast_sub hlt, Nat.cast_sub (by omega : 2 * m ^ 3 ≤ N), Nat.cast_sub hnN]
            push_cast; field_simp [hNpos.ne']; ring
          rw [hdiff, abs_neg, abs_of_nonneg (by positivity)]
          have hm3M3 : (m : ℝ) ^ 3 ≤ (M : ℝ) ^ 3 := by exact_mod_cast Nat.pow_le_pow_left hmM 3
          exact div_le_div_of_nonneg_right (by linarith) hNpos.le
        · rw [hzero_hi n hn (by omega), abs_zero, zero_mul]
          positivity
    _ = 2 * KW0 * KW1 * (M : ℝ) ^ 3 := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        field_simp [hNpos.ne']

lemma single_q_major_eq_aux (N M q : ℕ) (rad : ℝ) (c_q : ℂ) (V : ℝ → ℂ)
    (hVcont : Continuous V) (h2M3_le : 2 * M ^ 3 ≤ N) :
    ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
      intervalIntegral (fun β : ℝ =>
        (c_q * V β ^ 2) * F3_sum M ((a : ℝ) / (q : ℝ) + β) *
          e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β))) (-rad) rad volume =
    c_q *
      ∑ m ∈ Finset.Icc 1 M,
        (∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
          e (-(((N - 2 * m ^ 3 : ℕ) : ℝ) * (a : ℝ) / (q : ℝ)))) *
        intervalIntegral (fun β : ℝ => V β ^ 2 * e (-(((N - 2 * m ^ 3 : ℕ) : ℝ) * β)))
          (-rad) rad volume := by
  have hterm : ∀ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
      intervalIntegral (fun β : ℝ =>
        (c_q * V β ^ 2) * F3_sum M ((a : ℝ) / (q : ℝ) + β) *
          e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β))) (-rad) rad volume =
      c_q *
        ∑ m ∈ Finset.Icc 1 M,
          e (-(((N - 2 * m ^ 3 : ℕ) : ℝ) * (a : ℝ) / (q : ℝ))) *
          intervalIntegral (fun β : ℝ => V β ^ 2 * e (-(((N - 2 * m ^ 3 : ℕ) : ℝ) * β)))
            (-rad) rad volume := by
    intro a _
    have hcongr : ∀ β : ℝ,
        (c_q * V β ^ 2) * F3_sum M ((a : ℝ) / (q : ℝ) + β) *
          e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β)) =
        c_q *
          ∑ m ∈ Finset.Icc 1 M,
            e (-(((N - 2 * m ^ 3 : ℕ) : ℝ) * (a : ℝ) / (q : ℝ))) *
            (V β ^ 2 * e (-(((N - 2 * m ^ 3 : ℕ) : ℝ) * β))) := by
      intro β
      unfold F3_sum
      rw [mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
      have h2m3N : 2 * m ^ 3 ≤ N :=
        (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hmM 3)).trans h2M3_le
      have harg : 2 * (m : ℝ) ^ 3 * ((a : ℝ) / (q : ℝ) + β) + -(N : ℝ) * ((a : ℝ) / (q : ℝ) + β) =
          -(((N - 2 * m ^ 3 : ℕ) : ℝ) * (a : ℝ) / (q : ℝ)) + -(((N - 2 * m ^ 3 : ℕ) : ℝ) * β) := by
        rw [Nat.cast_sub h2m3N]; push_cast; ring
      have he : e (2 * (m : ℝ) ^ 3 * ((a : ℝ) / (q : ℝ) + β)) *
            e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β)) =
          e (-(((N - 2 * m ^ 3 : ℕ) : ℝ) * (a : ℝ) / (q : ℝ))) *
            e (-(((N - 2 * m ^ 3 : ℕ) : ℝ) * β)) := by
        rw [← e_add, harg, e_add]
      rw [he]; ring
    rw [intervalIntegral.integral_congr fun β _ => hcongr β,
      intervalIntegral.integral_const_mul, integral_finset_sum_complex]
    · congr 1
      refine Finset.sum_congr rfl fun m _ => intervalIntegral.integral_const_mul _ _
    · intro m _
      have h1 : Continuous (fun β : ℝ => V β ^ 2 * e (-(((N - 2 * m ^ 3 : ℕ) : ℝ) * β))) :=
        (hVcont.pow 2).mul (continuous_e.comp (continuous_const.mul continuous_id).neg)
      exact (continuous_const.mul h1).intervalIntegrable _ _
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun m _ => by rw [← Finset.sum_mul]

lemma single_q_major_eq (N M q Q : ℕ) (_hq : 1 ≤ q) (h2M3_le : 2 * M ^ 3 ≤ N) :
    let V : ℝ → ℂ := fun β => ∑ n ∈ Finset.Icc 1 N, (W_fn ((n : ℝ) / (N : ℝ)) : ℂ) * e ((n : ℝ) * β)
    let rad : ℝ := 1 / ((q : ℝ) * (Q : ℝ))
    ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
      intervalIntegral (fun β : ℝ =>
        M_arc_fn W_fn N q β ^ 2 * F3_sum M ((a : ℝ) / (q : ℝ) + β) *
          e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β))) (-rad) rad volume =
    ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ)) ^ 2 : ℝ) *
      ∑ m ∈ Finset.Icc 1 M,
        (∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
          e (-(((N - 2 * m ^ 3 : ℕ) : ℝ) * (a : ℝ) / (q : ℝ)))) *
        intervalIntegral (fun β : ℝ => V β ^ 2 * e (-(((N - 2 * m ^ 3 : ℕ) : ℝ) * β)))
          (-rad) rad volume := by
  intro V rad
  have hVcont : Continuous V := continuous_sum_complex _ fun n _ =>
    continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))
  have hMsq : ∀ β : ℝ, M_arc_fn W_fn N q β ^ 2 =
      (((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ)) ^ 2 : ℝ) : ℂ) * V β ^ 2 := by
    intro β
    unfold M_arc_fn
    rw [mul_pow, ← Complex.ofReal_pow]
  have hlhs :
      ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        intervalIntegral (fun β : ℝ =>
          M_arc_fn W_fn N q β ^ 2 * F3_sum M ((a : ℝ) / (q : ℝ) + β) *
            e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β))) (-rad) rad volume =
      ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        intervalIntegral (fun β : ℝ =>
          ((((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ)) ^ 2 : ℝ) : ℂ) * V β ^ 2) *
            F3_sum M ((a : ℝ) / (q : ℝ) + β) * e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β))) (-rad) rad volume := by
    refine Finset.sum_congr rfl fun a _ => intervalIntegral.integral_congr fun β _ => ?_
    rw [hMsq β]
  rw [hlhs]
  exact single_q_major_eq_aux N M q rad _ V hVcont h2M3_le

lemma card_coprime_Icc_eq_totient (q : ℕ) (hq : 1 ≤ q) :
    ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)).card = q.totient := by
  rw [Nat.totient_eq_card_coprime]
  refine Finset.card_bij (fun c _ => HMod.hMod c q) ?_ ?_ ?_
  · intro c hc
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt c (by omega)), ?_⟩
    have hcop := (Finset.mem_filter.mp hc).2
    unfold Nat.Coprime at hcop ⊢
    rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hcop
  · intro a ha b hb hab
    obtain ⟨ha1, haq⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
    obtain ⟨hb1, hbq⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
    by_cases ha' : a = q <;> by_cases hb' : b = q
    · rw [ha', hb']
    · rw [ha', Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hab; omega
    · rw [hb', Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hab; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hab; exact hab
  · intro c hc
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hc).1
    have hcop := (Finset.mem_filter.mp hc).2
    by_cases hc0 : c = 0
    · subst hc0
      exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq, le_rfl⟩, by simpa using hcop.symm⟩, Nat.mod_self q⟩
    · exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hcop.symm⟩, Nat.mod_eq_of_lt hlt⟩

lemma odd_series_mainC_lower (K M R₀ : ℕ)
    (hR₀ : 1024 ≤ R₀) (_hR₀M : R₀ ≤ M) (hM3K : M ^ 3 ≤ K)
    (herr : Real.exp 66 * (Real.log (R₀ : ℝ)) ^ 12 ≤ (1 / 8 : ℝ) * (M : ℝ)) :
    (1 / 8 : ℝ) * (M : ℝ) ≤
      ∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r),
        (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (r.totient : ℝ) ^ 2) *
          ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) * (d : ℝ) *
            (((Finset.Icc 1 M).filter (fun m => d ∣ (K - m ^ 3))).card : ℝ) := by
  set S_main : ℝ :=
    ∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r),
      (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (r.totient : ℝ) ^ 2) *
        ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) * (cubicRootCount K d : ℝ)
  set S_actual : ℝ :=
    ∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r),
      (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (r.totient : ℝ) ^ 2) *
        ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) * (d : ℝ) *
          (((Finset.Icc 1 M).filter (fun m => d ∣ (K - m ^ 3))).card : ℝ)
  have hS_main_ge : (1 / 4 : ℝ) ≤ S_main := cubic_singular_series_sum_lower K R₀ hR₀
  have hrew : S_actual - (M : ℝ) * S_main =
      ∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r),
        (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (r.totient : ℝ) ^ 2) *
          ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) * (d : ℝ) *
            ((((Finset.Icc 1 M).filter (fun m => d ∣ (K - m ^ 3))).card : ℝ) -
              (cubicRootCount K d : ℝ) * ((M : ℝ) / (d : ℝ))) := by
    dsimp only [S_actual, S_main]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
    have hmul : (M : ℝ) * ((((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (r.totient : ℝ) ^ 2) *
          ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) * (cubicRootCount K d : ℝ)) =
        (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (r.totient : ℝ) ^ 2) *
          ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) * (d : ℝ) *
            ((cubicRootCount K d : ℝ) * ((M : ℝ) / (d : ℝ))) := by
      rw [← mul_assoc, mul_comm (M : ℝ), mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdne : (d : ℝ) ≠ 0 := by
        have := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) (by omega)
        positivity
      field_simp [hdne]
    rw [hmul, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun d _ => by ring
  have hmu_abs : ∀ k : ℕ, |((ArithmeticFunction.moebius k : ℤ) : ℝ)| ≤ 1 := fun k => by
    by_cases hsq : Squarefree k
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; push_cast
      rw [abs_pow, abs_neg, abs_one, one_pow]
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
  have hdiff_le : |S_actual - (M : ℝ) * S_main| ≤ Real.exp 66 * (Real.log (R₀ : ℝ)) ^ 12 := by
    rw [hrew]
    calc |∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r), _|
        ≤ ∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r),
            (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (r.totient : ℝ) ^ 2) *
              ∑ d ∈ r.divisors, (d : ℝ) * (cubicRootCount K d : ℝ) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr => ?_)
          have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
          rw [abs_mul, abs_of_nonneg (by positivity)]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd => ?_)
          have hdpos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) (by omega)
          rw [abs_mul, abs_mul, Nat.abs_cast]
          calc |((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ)| * (d : ℝ) *
                |(((Finset.Icc 1 M).filter (fun m => d ∣ (K - m ^ 3))).card : ℝ) -
                  (cubicRootCount K d : ℝ) * ((M : ℝ) / (d : ℝ))|
              ≤ 1 * (d : ℝ) * (cubicRootCount K d : ℝ) :=
                mul_le_mul (mul_le_mul_of_nonneg_right (hmu_abs _) (Nat.cast_nonneg d))
                  (card_Icc_cubic_dvd_diff M K d hdpos hM3K) (abs_nonneg _) (by positivity)
            _ = (d : ℝ) * (cubicRootCount K d : ℝ) := by ring
      _ ≤ Real.exp 66 * (Real.log (R₀ : ℝ)) ^ 12 := cubic_singular_error_sum_le K R₀ (by omega)
  have hlo := (abs_le.mp (hdiff_le.trans herr)).1
  have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  nlinarith

lemma cubic_major_mainC_lower_aux {cW J0 : ℝ} (hcW : 0 < cW)
    {N K M R₀ : ℕ} (hNpos : (0 : ℝ) < (N : ℝ)) (hKeq : N = 2 * K)
    (hR₀2048 : 2048 ≤ R₀) (hR₀M : R₀ ≤ M) (hM3K : M ^ 3 ≤ K)
    (hMlo : (Real.log (N : ℝ)) ^ 2 ≤ (M : ℝ))
    (hlog_e12 : Real.exp 12 ≤ (Real.log (N : ℝ)) ^ 2)
    (herr_log : Real.exp 66 * (Real.log ((Real.log (N : ℝ)) ^ 2)) ^ 12 ≤ (1 / 8 : ℝ) * (Real.log (N : ℝ)) ^ 2)
    (hJ0_ge : cW * (N : ℝ) ≤ J0) :
    (cW / 4) * ((M : ℝ) * (N : ℝ)) ≤
      (∑ q ∈ Finset.Icc 1 R₀,
        ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ)) ^ 2 : ℝ) *
          ∑ m ∈ Finset.Icc 1 M,
            (∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
              e (-(((N - 2 * m ^ 3 : ℕ) : ℝ) * (a : ℝ) / (q : ℝ)))) * (J0 : ℂ)).re := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  let termQ : ℕ → ℂ := fun q =>
    ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ)) ^ 2 : ℝ) *
      ∑ m ∈ Finset.Icc 1 M,
        (∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
          e (-(((N - 2 * m ^ 3 : ℕ) : ℝ) * (a : ℝ) / (q : ℝ)))) * (J0 : ℂ)
  set Qodd := (Finset.Icc 1 R₀).filter (fun q => ¬ 2 ∣ q)
  set Qeven2 := (Finset.Icc 1 R₀).filter (fun q => 2 ∣ q ∧ ¬ 4 ∣ q)
  have hsplitQ : ∑ q ∈ Finset.Icc 1 R₀, termQ q = (∑ q ∈ Qodd, termQ q) + (∑ q ∈ Qeven2, termQ q) := by
    have h1 : ∑ q ∈ Finset.Icc 1 R₀, termQ q =
        (∑ q ∈ Qodd, termQ q) + (∑ q ∈ (Finset.Icc 1 R₀).filter (fun q => 2 ∣ q), termQ q) := by
      dsimp only [Qodd]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 R₀) (fun q => ¬ 2 ∣ q) termQ]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext q; simp only [Finset.mem_filter, not_not]
    rw [h1]
    congr 1
    have h2 := (Finset.sum_filter_add_sum_filter_not ((Finset.Icc 1 R₀).filter (fun q => 2 ∣ q))
      (fun q => ¬ 4 ∣ q) termQ).symm
    rw [h2]
    have hQ4_zero : ∑ q ∈ ((Finset.Icc 1 R₀).filter (fun q => 2 ∣ q)).filter (fun q => ¬ ¬ 4 ∣ q),
        termQ q = 0 := by
      refine Finset.sum_eq_zero fun q hq => ?_
      have h4 : 4 ∣ q := not_not.mp (Finset.mem_filter.mp hq).2
      have hnsq : ¬ Squarefree q := by
        intro hsq
        have h22 : 2 * 2 ∣ q := h4
        exact absurd (hsq 2 h22) (by norm_num)
      dsimp only [termQ]
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
      simp
    rw [hQ4_zero, add_zero]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext q; simp [Qeven2, Finset.mem_filter, and_assoc]
  set QoddHalf := (Finset.Icc 1 (R₀ / 2)).filter (fun r => ¬ 2 ∣ r)
  have heven2_eq : ∑ q ∈ Qeven2, termQ q =
      ∑ r ∈ QoddHalf,
        ((((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 : ℝ) *
          ∑ m ∈ Finset.Icc 1 M,
            (∑ a ∈ (Finset.Icc 1 (2 * r)).filter (fun a => Nat.Coprime a (2 * r)),
              e (-(((N - 2 * m ^ 3 : ℕ) : ℝ) * (a : ℝ) / ((2 * r : ℕ) : ℝ)))) * (J0 : ℂ) := by
    refine (Finset.sum_bij (fun r _ => 2 * r) ?_ ?_ ?_ ?_).symm
    · intro r hr
      obtain ⟨hrI, hodd⟩ := Finset.mem_filter.mp hr
      obtain ⟨hr1, hrH⟩ := Finset.mem_Icc.mp hrI
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, dvd_mul_right 2 r, ?_⟩
      intro h4
      obtain ⟨t, ht⟩ := h4
      exact hodd ⟨t, by omega⟩
    · intro r₁ _ r₂ _ h; omega
    · intro q hq
      obtain ⟨hqI, h2q, h4q⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq1, hqR⟩ := Finset.mem_Icc.mp hqI
      obtain ⟨r, rfl⟩ := h2q
      refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, rfl⟩
      intro h2r
      obtain ⟨t, rfl⟩ := h2r
      exact h4q ⟨t, by ring⟩
    · intro r hr
      have hodd : ¬ 2 ∣ r := (Finset.mem_filter.mp hr).2
      have hcop2r : Nat.Coprime 2 r := Nat.prime_two.coprime_iff_not_dvd.mpr hodd
      have hmu2r : ((ArithmeticFunction.moebius (2 * r) : ℤ) : ℝ) ^ 2 =
          ((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 := by
        rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop2r,
          ArithmeticFunction.moebius_apply_prime Nat.prime_two, neg_one_mul]
        push_cast; ring
      have hphi2r : Nat.totient (2 * r) = Nat.totient r := by
        rw [Nat.totient_mul hcop2r, Nat.totient_two, one_mul]
      dsimp only [termQ]
      congr 1
      rw [div_pow, div_pow, hmu2r, hphi2r]
  have hsimp_odd : ∀ B : ℕ, 1 ≤ B →
      (∑ r ∈ (Finset.Icc 1 B).filter (fun r => ¬ 2 ∣ r),
        ((((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 : ℝ) *
          ∑ m ∈ Finset.Icc 1 M,
            ((∑ d ∈ r.divisors, (ArithmeticFunction.moebius (r / d) : ℝ) *
              (if d ∣ (K - m ^ 3) then (d : ℝ) else 0) : ℝ) : ℂ) * (J0 : ℂ)) =
      ((J0 * ∑ r ∈ (Finset.Icc 1 B).filter (fun r => ¬ 2 ∣ r),
        (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (r.totient : ℝ) ^ 2) *
          ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) * (d : ℝ) *
            (((Finset.Icc 1 M).filter (fun m => d ∣ (K - m ^ 3))).card : ℝ) : ℝ) : ℂ) := by
    intro B _
    rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hinner : ∑ m ∈ Finset.Icc 1 M,
          ((∑ d ∈ r.divisors, (ArithmeticFunction.moebius (r / d) : ℝ) *
            (if d ∣ (K - m ^ 3) then (d : ℝ) else 0) : ℝ) : ℂ) * (J0 : ℂ) =
        (J0 : ℂ) * ((∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) * (d : ℝ) *
          (((Finset.Icc 1 M).filter (fun m => d ∣ (K - m ^ 3))).card : ℝ) : ℝ) : ℂ) := by
      rw [← Finset.sum_mul, mul_comm _ (J0 : ℂ), ← Complex.ofReal_sum]
      congr 2
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      have heq : ∑ m ∈ Finset.Icc 1 M,
            ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) *
              (if d ∣ (K - m ^ 3) then (d : ℝ) else 0) =
          ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) * (d : ℝ) *
            ∑ m ∈ Finset.Icc 1 M, (if d ∣ (K - m ^ 3) then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
      rw [heq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hinner]
    push_cast; ring
  have hQodd_real : ∑ q ∈ Qodd, termQ q =
      ((J0 * ∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r),
        (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (r.totient : ℝ) ^ 2) *
          ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) * (d : ℝ) *
            (((Finset.Icc 1 M).filter (fun m => d ∣ (K - m ^ 3))).card : ℝ) : ℝ) : ℂ) := by
    rw [← hsimp_odd R₀ (by omega)]
    refine Finset.sum_congr rfl fun r hr => ?_
    obtain ⟨hrI, hodd⟩ := Finset.mem_filter.mp hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hrI).1
    dsimp only [termQ]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
    have hm3K : m ^ 3 ≤ K := (Nat.pow_le_pow_left hmM 3).trans hM3K
    have heqN : N - 2 * m ^ 3 = 2 * (K - m ^ 3) := by omega
    rw [heqN, ramanujan_odd_even_eq r (K - m ^ 3) hr1 hodd]
  have hQeven2_real : ∑ q ∈ Qeven2, termQ q =
      ((J0 * ∑ r ∈ (Finset.Icc 1 (R₀ / 2)).filter (fun r => ¬ 2 ∣ r),
        (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (r.totient : ℝ) ^ 2) *
          ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) * (d : ℝ) *
            (((Finset.Icc 1 M).filter (fun m => d ∣ (K - m ^ 3))).card : ℝ) : ℝ) : ℂ) := by
    rw [heven2_eq, ← hsimp_odd (R₀ / 2) (by omega)]
    refine Finset.sum_congr rfl fun r hr => ?_
    obtain ⟨hrI, hodd⟩ := Finset.mem_filter.mp hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hrI).1
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
    have hm3K : m ^ 3 ≤ K := (Nat.pow_le_pow_left hmM 3).trans hM3K
    have heqN : N - 2 * m ^ 3 = 2 * (K - m ^ 3) := by omega
    rw [heqN, ramanujan_two_mul_odd_eq r (K - m ^ 3) hr1 hodd]
  have herr_B : ∀ B : ℕ, 1 ≤ B → B ≤ M →
      Real.exp 66 * (Real.log (B : ℝ)) ^ 12 ≤ (1 / 8 : ℝ) * (M : ℝ) := by
    intro B hB1 hBM
    have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB1
    have hlogB_le : (Real.log (B : ℝ)) ^ 12 / (M : ℝ) ≤
        (Real.log ((Real.log (N : ℝ)) ^ 2)) ^ 12 / (Real.log (N : ℝ)) ^ 2 := by
      have h1 : (Real.log (B : ℝ)) ^ 12 / (M : ℝ) ≤ (Real.log (M : ℝ)) ^ 12 / (M : ℝ) := by
        apply div_le_div_of_nonneg_right _ hMpos.le
        exact pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hB1))
          (Real.log_le_log hBpos (by exact_mod_cast hBM)) 12
      refine h1.trans ?_
      have hanti : AntitoneOn (fun x : ℝ => (Real.log x) ^ 12 / x) (Set.Ici (Real.exp 12)) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ici _)
        · intro x hx
          have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 12) hx
          exact (((Real.continuousAt_log hxpos.ne').pow 12).div continuousAt_id hxpos.ne').continuousWithinAt
        · intro x hx
          have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 12) (interior_subset hx)
          exact (((Real.differentiableAt_log hxpos.ne').pow 12).div differentiableAt_id hxpos.ne').differentiableWithinAt
        · intro x hx
          have hx_ge : Real.exp 12 ≤ x := interior_subset hx
          have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 12) hx_ge
          have hlog_ge : 12 ≤ Real.log x := by
            calc (12 : ℝ) = Real.log (Real.exp 12) := (Real.log_exp 12).symm
              _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 12) hx_ge
          have hd : HasDerivAt (fun t : ℝ => (Real.log t) ^ 12 / t)
              ((12 * (Real.log x) ^ 11 * x⁻¹ * x - (Real.log x) ^ 12 * 1) / x ^ 2) x :=
            ((Real.hasDerivAt_log hxpos.ne').pow 12).div (hasDerivAt_id x) hxpos.ne'
          rw [hd.deriv]
          apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg x)
          have hinv : x⁻¹ * x = 1 := inv_mul_cancel₀ hxpos.ne'
          have hrew : 12 * (Real.log x) ^ 11 * x⁻¹ * x - (Real.log x) ^ 12 * 1 =
              (Real.log x) ^ 11 * (12 - Real.log x) := by
            rw [mul_assoc (12 * (Real.log x) ^ 11), hinv]; ring
          rw [hrew]
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      exact hanti hlog_e12 (hlog_e12.trans hMlo) hMlo
    have h1 : (Real.log (B : ℝ)) ^ 12 ≤
        ((Real.log ((Real.log (N : ℝ)) ^ 2)) ^ 12 / (Real.log (N : ℝ)) ^ 2) * (M : ℝ) :=
      (div_le_iff₀ hMpos).mp hlogB_le
    have hu_pos : 0 < (Real.log (N : ℝ)) ^ 2 := lt_of_lt_of_le (Real.exp_pos 12) hlog_e12
    have hscale : Real.exp 66 * ((Real.log ((Real.log (N : ℝ)) ^ 2)) ^ 12 / (Real.log (N : ℝ)) ^ 2) ≤ 1 / 8 := by
      rw [← mul_div_assoc, div_le_iff₀ hu_pos]; linarith
    calc Real.exp 66 * (Real.log (B : ℝ)) ^ 12
        ≤ Real.exp 66 * (((Real.log ((Real.log (N : ℝ)) ^ 2)) ^ 12 / (Real.log (N : ℝ)) ^ 2) * (M : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (Real.exp 66 * ((Real.log ((Real.log (N : ℝ)) ^ 2)) ^ 12 / (Real.log (N : ℝ)) ^ 2)) * (M : ℝ) := by ring
      _ ≤ (1 / 8 : ℝ) * (M : ℝ) := mul_le_mul_of_nonneg_right hscale hMpos.le
  have hodd_lb := odd_series_mainC_lower K M R₀ (by omega) hR₀M hM3K (herr_B R₀ (by omega) hR₀M)
  have hhalf_lb := odd_series_mainC_lower K M (R₀ / 2) (by omega) (by omega) hM3K
    (herr_B (R₀ / 2) (by omega) (by omega))
  change (cW / 4) * ((M : ℝ) * (N : ℝ)) ≤ (∑ q ∈ Finset.Icc 1 R₀, termQ q).re
  rw [hsplitQ, hQodd_real, hQeven2_real, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]
  have hJ0_pos : 0 < J0 := lt_of_lt_of_le (mul_pos hcW hNpos) hJ0_ge
  have hm1 := mul_le_mul hJ0_ge hodd_lb (by positivity) hJ0_pos.le
  have hm2 := mul_le_mul hJ0_ge hhalf_lb (by positivity) hJ0_pos.le
  linarith only [hm1, hm2]

theorem cubic_major_main_lower :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ N₀ : ℕ, 10000 ≤ N₀ ∧
      ∀ N M R₀ Q : ℕ,
        N₀ ≤ N → Even N →
        2048 ≤ R₀ → R₀ ≤ M → 2 ≤ Q → R₀ * Q ≤ M ^ 3 →
        (Real.log (N : ℝ)) ^ 2 ≤ (M : ℝ) → (M : ℝ) ^ 12 ≤ (N : ℝ) →
        c₀ * ((M : ℝ) * (N : ℝ)) ≤
          (∑ q ∈ Finset.Icc 1 R₀,
            ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
              intervalIntegral (fun β : ℝ =>
                M_arc_fn W_fn N q β ^ 2 * F3_sum M ((a : ℝ) / (q : ℝ) + β) *
                  e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β)))
                (-(1 / ((q : ℝ) * (Q : ℝ)))) (1 / ((q : ℝ) * (Q : ℝ))) volume).re := by
  have hWsupp01 : Function.support W_fn ⊆ Set.Icc (0 : ℝ) 1 :=
    W_fn_support.trans fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨KW0, KW1, KW2, hKW0, hKW1, hKW2, hWbdd, hWlip, hW2nd⟩ := bump_bounds W_fn_contDiff hWsupp01
  obtain ⟨cW, hcW, N1, hN1, hJ0⟩ := J0_lower (W_fn_contDiff 0).continuous W_fn_nonneg W_fn_half_pos
  have hev_log : ∀ᶠ N : ℕ in atTop,
      Real.exp 12 ≤ (Real.log (N : ℝ)) ^ 2 ∧
      Real.exp 66 * (Real.log ((Real.log (N : ℝ)) ^ 2)) ^ 12 ≤ (1 / 8 : ℝ) * (Real.log (N : ℝ)) ^ 2 ∧
      (2 * KW0 * KW1 + KW2 ^ 2 / 384) * (N : ℝ) ^ (5 / 6 : ℝ) ≤ (cW / 8) * (N : ℝ) ∧
      10 * (N : ℝ) ^ (1 / 4 : ℝ) < (N : ℝ) := by
    have hlog2 : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have herr_lim : Tendsto (fun u : ℝ => Real.exp 66 * (Real.log u) ^ 12 / u) atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ => (Real.log u) ^ 12 / u) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 12 (by norm_num : (1 : ℝ) ≠ 0)
      simpa [mul_div_assoc] using h1.const_mul (Real.exp 66)
    have hpow_lim : Tendsto (fun x : ℝ => (2 * KW0 * KW1 + KW2 ^ 2 / 384) * x ^ (-(1 / 6 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).const_mul (2 * KW0 * KW1 + KW2 ^ 2 / 384)
    have hpow_lim' : Tendsto (fun N : ℕ => (2 * KW0 * KW1 + KW2 ^ 2 / 384) * (N : ℝ) ^ (5 / 6 : ℝ) / (N : ℝ))
        atTop (𝓝 0) := by
      refine (hpow_lim.comp tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      rw [mul_div_assoc, ← Real.rpow_sub_one hNpos.ne']
      norm_num
    have h14_lim : Tendsto (fun N : ℕ => 10 * (N : ℝ) ^ (1 / 4 : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => 10 * x ^ (-(3 / 4 : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).const_mul 10
      refine (h1.comp tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      rw [mul_div_assoc, ← Real.rpow_sub_one hNpos.ne']
      norm_num
    filter_upwards [hlog2.eventually (eventually_ge_atTop (Real.exp 12)),
      (herr_lim.comp hlog2).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)),
      hpow_lim'.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < cW / 8)),
      h14_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      eventually_ge_atTop 10000] with N h1 h2 h3 h4 h5
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hlog2pos : 0 < (Real.log (N : ℝ)) ^ 2 := lt_of_lt_of_le (Real.exp_pos 12) h1
    refine ⟨h1, ?_, ?_, ?_⟩
    · have := (div_lt_iff₀ hlog2pos).mp h2; linarith
    · have := (div_lt_iff₀ hNpos).mp h3; linarith
    · have := (div_lt_iff₀ hNpos).mp h4; linarith
  obtain ⟨N2, hN2⟩ := eventually_atTop.mp hev_log
  refine ⟨cW / 8, by positivity, max (max N1 N2) 10000, le_max_right _ _, ?_⟩
  intro N M R₀ Q hN hEven hR₀2048 hR₀M hQ2 hR₀QM3 hMlo hM12
  have hN1_le : N1 ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN2_le : N2 ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN10000 : 10000 ≤ N := (le_max_right _ _).trans hN
  obtain ⟨hlog_e12, herr_log, hpow_err, h10N14⟩ := hN2 N hN2_le
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hR₀pos : (0 : ℝ) < (R₀ : ℝ) := by exact_mod_cast (by omega : 0 < R₀)
  obtain ⟨K, hNK⟩ := hEven
  have hKeq : N = 2 * K := by omega
  have hM3_le_N14 : (M : ℝ) ^ 3 ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hM12 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have h2 : ((M : ℝ) ^ (12 : ℕ)) ^ (1 / 4 : ℝ) = (M : ℝ) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast (M : ℝ) 12, ← Real.rpow_mul hMpos.le]; norm_num
    rwa [h2] at h1
  have h2M3_lt : 5 * (2 * M ^ 3) < N := by
    have h1 : 5 * (2 * (M : ℝ) ^ 3) < (N : ℝ) := by linarith
    exact_mod_cast h1
  have hM3K : M ^ 3 ≤ K := by omega
  let V : ℝ → ℂ := fun β => ∑ n ∈ Finset.Icc 1 N, (W_fn ((n : ℝ) / (N : ℝ)) : ℂ) * e ((n : ℝ) * β)
  let J0 : ℝ := ∑ n ∈ Finset.Icc 1 N, W_fn ((n : ℝ) / (N : ℝ)) * W_fn (((N - n : ℕ) : ℝ) / (N : ℝ))
  have hJ0_ge : cW * (N : ℝ) ≤ J0 := hJ0 N hN1_le
  have hVcont : Continuous V := continuous_sum_complex _ fun n _ =>
    continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))
  -- Rewrite totalC via single_q_major_eq
  set totalC : ℂ :=
    ∑ q ∈ Finset.Icc 1 R₀,
      ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        intervalIntegral (fun β : ℝ =>
          M_arc_fn W_fn N q β ^ 2 * F3_sum M ((a : ℝ) / (q : ℝ) + β) *
            e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β)))
          (-(1 / ((q : ℝ) * (Q : ℝ)))) (1 / ((q : ℝ) * (Q : ℝ))) volume
  set mainC : ℂ :=
    ∑ q ∈ Finset.Icc 1 R₀,
      ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ)) ^ 2 : ℝ) *
        ∑ m ∈ Finset.Icc 1 M,
          (∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
            e (-(((N - 2 * m ^ 3 : ℕ) : ℝ) * (a : ℝ) / (q : ℝ)))) * (J0 : ℂ)
  -- Step 1: Replacement error ‖totalC - mainC‖ ≤ (cW / 8) * (M * N)
  have hrepl_err : ‖totalC - mainC‖ ≤ (cW / 8) * ((M : ℝ) * (N : ℝ)) := by
    have htotal_eq : totalC =
        ∑ q ∈ Finset.Icc 1 R₀,
          ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ)) ^ 2 : ℝ) *
            ∑ m ∈ Finset.Icc 1 M,
              (∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
                e (-(((N - 2 * m ^ 3 : ℕ) : ℝ) * (a : ℝ) / (q : ℝ)))) *
              intervalIntegral (fun β : ℝ => V β ^ 2 * e (-(((N - 2 * m ^ 3 : ℕ) : ℝ) * β)))
                (-(1 / ((q : ℝ) * (Q : ℝ)))) (1 / ((q : ℝ) * (Q : ℝ))) volume :=
      Finset.sum_congr rfl fun q hq =>
        single_q_major_eq N M q Q (Finset.mem_Icc.mp hq).1 (by omega)
    have hdiff_eq : totalC - mainC =
        ∑ q ∈ Finset.Icc 1 R₀,
          ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ)) ^ 2 : ℝ) *
            ∑ m ∈ Finset.Icc 1 M,
              (∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
                e (-(((N - 2 * m ^ 3 : ℕ) : ℝ) * (a : ℝ) / (q : ℝ)))) *
              (intervalIntegral (fun β : ℝ => V β ^ 2 * e (-(((N - 2 * m ^ 3 : ℕ) : ℝ) * β)))
                (-(1 / ((q : ℝ) * (Q : ℝ)))) (1 / ((q : ℝ) * (Q : ℝ))) volume - (J0 : ℂ)) := by
      rw [htotal_eq]
      dsimp only [mainC]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hdiff_eq]
    have hInt_diff : ∀ q ∈ Finset.Icc 1 R₀, ∀ m ∈ Finset.Icc 1 M,
        ‖intervalIntegral (fun β : ℝ => V β ^ 2 * e (-(((N - 2 * m ^ 3 : ℕ) : ℝ) * β)))
          (-(1 / ((q : ℝ) * (Q : ℝ)))) (1 / ((q : ℝ) * (Q : ℝ))) volume - (J0 : ℂ)‖ ≤
          2 * KW0 * KW1 * (M : ℝ) ^ 3 + KW2 ^ 2 * ((q : ℝ) * (Q : ℝ)) ^ 3 / (384 * (N : ℝ) ^ 2) := by
      intro q hq m hm
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      set rad : ℝ := 1 / ((q : ℝ) * (Q : ℝ))
      have hrad0 : 0 < rad := by positivity
      have hrad_le : rad ≤ 1 / 2 := by
        dsimp only [rad]
        apply one_div_le_one_div_of_le (by norm_num)
        have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
        have hQR : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ2
        nlinarith
      let fβ : ℝ → ℂ := fun β => V β ^ 2 * e (-(((N - 2 * m ^ 3 : ℕ) : ℝ) * β))
      have hfcont : Continuous fβ :=
        (hVcont.pow 2).mul (continuous_e.comp (continuous_const.mul continuous_id).neg)
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
        (hfcont.intervalIntegrable (μ := volume) (-(1 / 2 : ℝ)) (-rad))
        (hfcont.intervalIntegrable (μ := volume) (-rad) rad)
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
        (hfcont.intervalIntegrable (μ := volume) (-(1 / 2 : ℝ)) rad)
        (hfcont.intervalIntegrable (μ := volume) rad (1 / 2 : ℝ))
      have hfull := full_integral_V_sq (W := W_fn) N (N - 2 * m ^ 3) (Nat.sub_le _ _)
      set Jm : ℝ :=
        ∑ n ∈ Finset.Icc 1 (N - 2 * m ^ 3),
          if n ≤ N ∧ (N - 2 * m ^ 3) - n ≤ N ∧ 1 ≤ (N - 2 * m ^ 3) - n then
            W_fn ((n : ℝ) / (N : ℝ)) * W_fn ((((N - 2 * m ^ 3) - n : ℕ) : ℝ) / (N : ℝ))
          else 0
      have hdiff_tail : intervalIntegral fβ (-rad) rad volume - (Jm : ℂ) =
          -(intervalIntegral fβ (-(1 / 2 : ℝ)) (-rad) volume + intervalIntegral fβ rad (1 / 2 : ℝ) volume) := by
        have hJeq : (Jm : ℂ) = intervalIntegral fβ (-(1 / 2 : ℝ)) (1 / 2 : ℝ) volume := by
          rw [← hfull]
          exact intervalIntegral.integral_congr fun β _ => by dsimp only [fβ]; rw [neg_mul]
        rw [hJeq, ← hsplit2, ← hsplit1]
        ring
      have htail_norm : ‖intervalIntegral fβ (-rad) rad volume - (Jm : ℂ)‖ ≤
          KW2 ^ 2 * ((q : ℝ) * (Q : ℝ)) ^ 3 / (384 * (N : ℝ) ^ 2) := by
        rw [hdiff_tail, norm_neg]
        have htri := norm_add_le (intervalIntegral fβ (-(1 / 2 : ℝ)) (-rad) volume)
          (intervalIntegral fβ rad (1 / 2 : ℝ) volume)
        have hL : ‖intervalIntegral fβ (-(1 / 2 : ℝ)) (-rad) volume‖ ≤
            intervalIntegral (fun β => ‖V β‖ ^ 2) (-(1 / 2 : ℝ)) (-rad) volume := by
          refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans_eq ?_
          refine intervalIntegral.integral_congr fun β _ => ?_
          rw [norm_mul, norm_pow, norm_e, mul_one]
        have hR : ‖intervalIntegral fβ rad (1 / 2 : ℝ) volume‖ ≤
            intervalIntegral (fun β => ‖V β‖ ^ 2) rad (1 / 2 : ℝ) volume := by
          refine (intervalIntegral.norm_integral_le_integral_norm hrad_le).trans_eq ?_
          refine intervalIntegral.integral_congr fun β _ => ?_
          rw [norm_mul, norm_pow, norm_e, mul_one]
        refine (htri.trans ((add_le_add hL hR).trans
          (tail_integral_V_sq_le hKW2 W_fn_support hW2nd (by omega) hrad0 hrad_le))).trans_eq ?_
        dsimp only [rad]
        have hqQne : (q : ℝ) * (Q : ℝ) ≠ 0 := by positivity
        field_simp [hNpos.ne', hqQne]
      have hJmJ0 : ‖(Jm : ℂ) - (J0 : ℂ)‖ ≤ 2 * KW0 * KW1 * (M : ℝ) ^ 3 := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact Jm_cubic_diff_J0_le hKW0 hKW1 hWbdd hWlip hNpos h2M3_lt m hm
      calc ‖intervalIntegral fβ (-rad) rad volume - (J0 : ℂ)‖
          = ‖(intervalIntegral fβ (-rad) rad volume - (Jm : ℂ)) + ((Jm : ℂ) - (J0 : ℂ))‖ := by ring_nf
        _ ≤ ‖intervalIntegral fβ (-rad) rad volume - (Jm : ℂ)‖ + ‖(Jm : ℂ) - (J0 : ℂ)‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    have hterm_q : ∀ q ∈ Finset.Icc 1 R₀,
        ‖((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ)) ^ 2 : ℝ) *
          ∑ m ∈ Finset.Icc 1 M,
            (∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
              e (-(((N - 2 * m ^ 3 : ℕ) : ℝ) * (a : ℝ) / (q : ℝ)))) *
            (intervalIntegral (fun β : ℝ => V β ^ 2 * e (-(((N - 2 * m ^ 3 : ℕ) : ℝ) * β)))
              (-(1 / ((q : ℝ) * (Q : ℝ)))) (1 / ((q : ℝ) * (Q : ℝ))) volume - (J0 : ℂ))‖ ≤
        (M : ℝ) * (2 * KW0 * KW1 * (M : ℝ) ^ 3 + KW2 ^ 2 * (M : ℝ) ^ 9 / (384 * (N : ℝ) ^ 2)) := by
      intro q hq
      obtain ⟨hq1, hqR⟩ := Finset.mem_Icc.mp hq
      have hphi1 : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
      have hmu_le : ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 ≤ 1 := by
        by_cases hsq : Squarefree q
        · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; push_cast
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; norm_num
      have hqQ_le : ((q : ℝ) * (Q : ℝ)) ^ 3 ≤ (M : ℝ) ^ 9 := by
        have h1 : (q : ℝ) * (Q : ℝ) ≤ (M : ℝ) ^ 3 := by
          have : q * Q ≤ M ^ 3 := (Nat.mul_le_mul_right Q hqR).trans hR₀QM3
          exact_mod_cast this
        calc ((q : ℝ) * (Q : ℝ)) ^ 3 ≤ ((M : ℝ) ^ 3) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
          _ = (M : ℝ) ^ 9 := by ring
      have hram : ∀ m : ℕ, ‖∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
          e (-(((N - 2 * m ^ 3 : ℕ) : ℝ) * (a : ℝ) / (q : ℝ)))‖ ≤ (q.totient : ℝ) := fun m => by
        calc _ ≤ ∑ _a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q), (1 : ℝ) :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => (norm_e _).le)
          _ = (q.totient : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_coprime_Icc_eq_totient q hq1]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hsum_m :
          ‖∑ m ∈ Finset.Icc 1 M,
            (∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
              e (-(((N - 2 * m ^ 3 : ℕ) : ℝ) * (a : ℝ) / (q : ℝ)))) *
            (intervalIntegral (fun β : ℝ => V β ^ 2 * e (-(((N - 2 * m ^ 3 : ℕ) : ℝ) * β)))
              (-(1 / ((q : ℝ) * (Q : ℝ)))) (1 / ((q : ℝ) * (Q : ℝ))) volume - (J0 : ℂ))‖ ≤
          (M : ℝ) * ((q.totient : ℝ) * (2 * KW0 * KW1 * (M : ℝ) ^ 3 +
            KW2 ^ 2 * (M : ℝ) ^ 9 / (384 * (N : ℝ) ^ 2))) := by
        calc ‖∑ m ∈ Finset.Icc 1 M,
                (∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
                  e (-(((N - 2 * m ^ 3 : ℕ) : ℝ) * (a : ℝ) / (q : ℝ)))) *
                (intervalIntegral (fun β : ℝ => V β ^ 2 * e (-(((N - 2 * m ^ 3 : ℕ) : ℝ) * β)))
                  (-(1 / ((q : ℝ) * (Q : ℝ)))) (1 / ((q : ℝ) * (Q : ℝ))) volume - (J0 : ℂ))‖
            ≤ ∑ m ∈ Finset.Icc 1 M,
                ‖∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
                  e (-(((N - 2 * m ^ 3 : ℕ) : ℝ) * (a : ℝ) / (q : ℝ)))‖ *
                ‖intervalIntegral (fun β : ℝ => V β ^ 2 * e (-(((N - 2 * m ^ 3 : ℕ) : ℝ) * β)))
                  (-(1 / ((q : ℝ) * (Q : ℝ)))) (1 / ((q : ℝ) * (Q : ℝ))) volume - (J0 : ℂ)‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => (norm_mul _ _).le)
          _ ≤ ∑ _m ∈ Finset.Icc 1 M,
                ((q.totient : ℝ) * (2 * KW0 * KW1 * (M : ℝ) ^ 3 +
                  KW2 ^ 2 * (M : ℝ) ^ 9 / (384 * (N : ℝ) ^ 2))) := by
              refine Finset.sum_le_sum fun m hm => ?_
              have h3 := (hInt_diff q hq m hm).trans (add_le_add le_rfl
                (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hqQ_le (sq_nonneg _)) (by positivity)))
              exact mul_le_mul (hram m) h3 (norm_nonneg _) (by positivity)
          _ = _ := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      have hcoef : (((ArithmeticFunction.moebius q : ℤ) : ℝ) / (q.totient : ℝ)) ^ 2 * (q.totient : ℝ) ≤ 1 := by
        rw [div_pow]
        have hne : (q.totient : ℝ) ≠ 0 := by linarith
        have heq : (((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) * (q.totient : ℝ) =
            ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (q.totient : ℝ) := by field_simp [hne]
        rw [heq, div_le_one (by linarith)]
        linarith
      calc _ ≤ (((ArithmeticFunction.moebius q : ℤ) : ℝ) / (q.totient : ℝ)) ^ 2 *
            ((M : ℝ) * ((q.totient : ℝ) * (2 * KW0 * KW1 * (M : ℝ) ^ 3 +
              KW2 ^ 2 * (M : ℝ) ^ 9 / (384 * (N : ℝ) ^ 2)))) :=
            mul_le_mul_of_nonneg_left hsum_m (sq_nonneg _)
        _ = ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (q.totient : ℝ)) ^ 2 * (q.totient : ℝ)) *
            ((M : ℝ) * (2 * KW0 * KW1 * (M : ℝ) ^ 3 + KW2 ^ 2 * (M : ℝ) ^ 9 / (384 * (N : ℝ) ^ 2))) := by ring
        _ ≤ 1 * ((M : ℝ) * (2 * KW0 * KW1 * (M : ℝ) ^ 3 + KW2 ^ 2 * (M : ℝ) ^ 9 / (384 * (N : ℝ) ^ 2))) :=
            mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ = _ := one_mul _
    have hR₀_le_M : (R₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hR₀M
    have hR₀M3 : (R₀ : ℝ) * (M : ℝ) ^ 3 ≤ (N : ℝ) ^ (5 / 6 : ℝ) := by
      have h1 : (R₀ : ℝ) * (M : ℝ) ^ 3 ≤ (M : ℝ) ^ 4 := by
        have hm := mul_le_mul_of_nonneg_right hR₀_le_M (by positivity : 0 ≤ (M : ℝ) ^ 3)
        refine hm.trans_eq (by ring)
      have h2 : (M : ℝ) ^ 4 ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
        have h := Real.rpow_le_rpow (by positivity) hM12 (by norm_num : (0 : ℝ) ≤ 1 / 3)
        have heq : ((M : ℝ) ^ (12 : ℕ)) ^ (1 / 3 : ℝ) = (M : ℝ) ^ (4 : ℕ) := by
          rw [← Real.rpow_natCast (M : ℝ) 12, ← Real.rpow_mul hMpos.le]; norm_num
        rwa [heq] at h
      have h3 : (N : ℝ) ^ (1 / 3 : ℝ) ≤ (N : ℝ) ^ (5 / 6 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
      exact h1.trans (h2.trans h3)
    have hR₀M9 : (R₀ : ℝ) * (M : ℝ) ^ 9 / (N : ℝ) ^ 2 ≤ (N : ℝ) ^ (5 / 6 : ℝ) := by
      have h1 : (R₀ : ℝ) * (M : ℝ) ^ 9 ≤ (M : ℝ) ^ 10 := by
        have hm := mul_le_mul_of_nonneg_right hR₀_le_M (by positivity : 0 ≤ (M : ℝ) ^ 9)
        refine hm.trans_eq (by ring)
      have h2 : (M : ℝ) ^ 10 ≤ (N : ℝ) ^ (5 / 6 : ℝ) := by
        have h := Real.rpow_le_rpow (by positivity) hM12 (by norm_num : (0 : ℝ) ≤ 5 / 6)
        have heq : ((M : ℝ) ^ (12 : ℕ)) ^ (5 / 6 : ℝ) = (M : ℝ) ^ (10 : ℕ) := by
          rw [← Real.rpow_natCast (M : ℝ) 12, ← Real.rpow_mul hMpos.le]; norm_num
        rwa [heq] at h
      have hNsq1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
        nlinarith
      calc (R₀ : ℝ) * (M : ℝ) ^ 9 / (N : ℝ) ^ 2
          ≤ (M : ℝ) ^ 10 / 1 := div_le_div₀ (by positivity) h1 (by norm_num) hNsq1
        _ = (M : ℝ) ^ 10 := div_one _
        _ ≤ (N : ℝ) ^ (5 / 6 : ℝ) := h2
    calc ‖∑ q ∈ Finset.Icc 1 R₀, _‖
        ≤ ∑ q ∈ Finset.Icc 1 R₀,
            (M : ℝ) * (2 * KW0 * KW1 * (M : ℝ) ^ 3 + KW2 ^ 2 * (M : ℝ) ^ 9 / (384 * (N : ℝ) ^ 2)) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hterm_q)
      _ = (R₀ : ℝ) * ((M : ℝ) * (2 * KW0 * KW1 * (M : ℝ) ^ 3 + KW2 ^ 2 * (M : ℝ) ^ 9 / (384 * (N : ℝ) ^ 2))) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ = (M : ℝ) * (2 * KW0 * KW1 * ((R₀ : ℝ) * (M : ℝ) ^ 3) +
            (KW2 ^ 2 / 384) * ((R₀ : ℝ) * (M : ℝ) ^ 9 / (N : ℝ) ^ 2)) := by ring
      _ ≤ (M : ℝ) * ((2 * KW0 * KW1 + KW2 ^ 2 / 384) * (N : ℝ) ^ (5 / 6 : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ hMpos.le
          have ha := mul_le_mul_of_nonneg_left hR₀M3 (by positivity : 0 ≤ 2 * KW0 * KW1)
          have hb := mul_le_mul_of_nonneg_left hR₀M9 (by positivity : 0 ≤ KW2 ^ 2 / 384)
          linarith only [ha, hb]
      _ ≤ (M : ℝ) * ((cW / 8) * (N : ℝ)) := mul_le_mul_of_nonneg_left hpow_err hMpos.le
      _ = (cW / 8) * ((M : ℝ) * (N : ℝ)) := by ring
  -- Step 2: Lower bound on mainC.re via cubic_major_mainC_lower_aux
  have hmain_lower : (cW / 4) * ((M : ℝ) * (N : ℝ)) ≤ mainC.re :=
    cubic_major_mainC_lower_aux hcW hNpos hKeq hR₀2048 hR₀M hM3K hMlo hlog_e12 herr_log hJ0_ge
  -- Combine Step 1 and Step 2
  have hre_diff : |totalC.re - mainC.re| ≤ (cW / 8) * ((M : ℝ) * (N : ℝ)) := by
    have h1 : |totalC.re - mainC.re| = |(totalC - mainC).re| := by rw [Complex.sub_re]
    rw [h1]
    exact (Complex.abs_re_le_norm _).trans hrepl_err
  linarith [(abs_le.mp hre_diff).1]

end

end Conjectures.Goldbach.SingleNCubicShiftFourGrh.MainAndSieve
