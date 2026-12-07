import Mathlib
import Conjectures.Goldbach.ExceptionalZeroProgressions
import Conjectures.OddPerfect.SingleDeficitSeeds

namespace Conjectures.OddPerfect.SizeBounds

open Finset Real

theorem boundedAP : ∃ K : ℕ, 0 < K ∧ ∀ q a : ℕ, 0 < q → a.Coprime q →
    ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD q] ∧ p ≤ (K*q)^16 := by
  obtain ⟨C,hC,hab⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  obtain ⟨K,hK⟩ := exists_nat_gt (400*(C+1))
  have hk : 0 < K := by exact_mod_cast (show (0 : ℝ) < K by linarith)
  refine ⟨K,hk,?_⟩
  intro q a hq hc
  let R := K*q
  let X := R^16
  have hkr : K ≤ R := Nat.le_mul_of_pos_right _ hq
  have hqr : q ≤ R := Nat.le_mul_of_pos_left _ hk
  have hr : 400*(C+1) < (R:ℝ) := hK.trans_le (by exact_mod_cast hkr)
  have hr1 : 1 ≤ (R:ℝ) := by linarith
  have hrn : 2 ≤ R := by exact_mod_cast (show (2:ℝ) ≤ R by linarith)
  have hX : 2 ≤ X := by dsimp [X]; exact le_trans hrn (Nat.le_self_pow (by decide) _)
  have hx : (X : ℝ) = (R:ℝ)^16 := by simp [X]
  have hsqrt : √(X : ℝ) = (R:ℝ)^8 := by rw [hx,show (R:ℝ)^16=((R:ℝ)^8)^2 by ring,Real.sqrt_sq (by positivity)]
  have hqreal : (q:ℝ) ≤ R := by exact_mod_cast hqr
  have hp1 : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hpr : (q.totient:ℝ) ≤ R := by exact_mod_cast ((Nat.totient_le q).trans hqr)
  have hmain : (R:ℝ)^15 ≤ (X:ℝ) / q.totient := by
    rw [le_div_iff₀ hp1,hx,pow_succ]
    exact mul_le_mul_of_nonneg_left hpr (by positivity)
  have hlR : Real.log (R:ℝ) ≤ R := Real.log_le_self (by positivity)
  have hlX : Real.log (X:ℝ) ≤ 16*(R:ℝ) := by rw [hx,Real.log_pow]; norm_num; linarith
  have hlq : Real.log (q:ℝ) ≤ R := (Real.log_le_self (by positivity)).trans hqreal
  have hl2 : Real.log (2:ℝ) ≤ R := (Real.log_le_self (by norm_num)).trans (by linarith)
  have hl : Real.log (2*(q:ℝ)*X) ≤ 18*R := by
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity)]
    linarith
  have hl0 : 0 ≤ Real.log (2*(q:ℝ)*X) := by
    apply Real.log_nonneg
    exact_mod_cast (show 0 < 2*q*X by positivity)
  classical
  by_contra! hnone
  let T := (range (X+1)).filter (fun k => k % q = a % q)
  have ht : (∑ k ∈ T, ArithmeticFunction.vonMangoldt k) ≤ 2*√(X:ℝ)*Real.log X := by
    have hzero : ∀ k ∈ T, ¬k.Prime := by
      intro k hk hp
      obtain ⟨h1,h2⟩ := mem_filter.mp hk
      have hle : k ≤ X := by have := mem_range.mp h1; omega
      exact (not_lt_of_ge hle) (hnone k hp h2)
    have hu := Chebyshev.psi_sub_theta_eq_sum_not_prime (X:ℝ)
    rw [Nat.floor_natCast] at hu
    have hb := Chebyshev.psi_sub_theta_le (x := (X:ℝ)) (by exact_mod_cast (show 1 ≤ X by omega))
    rw [hu] at hb
    refine le_trans ?_ hb
    rw [← Finset.sum_erase (s := T) (a := 0) (f := fun k => ArithmeticFunction.vonMangoldt k) (by simp)]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    intro k hk
    obtain ⟨hk0,hkT⟩ := mem_erase.mp hk
    have hle := mem_range.mp (mem_filter.mp hkT).1
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩, hzero k hkT⟩
  have hd := hab q a X hq hc hX
  change |(∑ k ∈ T, ArithmeticFunction.vonMangoldt k) - _| ≤ _ at hd
  have herr := (abs_le.mp hd).1
  rw [hsqrt] at ht herr
  have hpow := pow_le_pow_left₀ hl0 hl 2
  have hb := mul_le_mul_of_nonneg_left hpow (show 0 ≤ C*(R:ℝ)^8 by positivity)
  have ht2 := mul_le_mul_of_nonneg_left hlX (show 0 ≤ 2*(R:ℝ)^8 by positivity)
  have hmag : (R:ℝ)^10 ≤ (R:ℝ)^14 := pow_le_pow_right₀ hr1 (by decide)
  have h9 : (R:ℝ)^9 ≤ (R:ℝ)^10 := pow_le_pow_right₀ hr1 (by decide)
  have hbig := mul_lt_mul_of_pos_right hr (show 0 < (R:ℝ)^10 by positivity)
  have h11 : (R:ℝ)^11 ≤ (R:ℝ)^15 := pow_le_pow_right₀ hr1 (by decide)
  linarith only [hmain,herr,hb,ht,ht2,hbig,h11,h9,show 0 ≤ C*(R:ℝ)^10 by positivity,show 0 ≤ (R:ℝ)^10 by positivity]

noncomputable def mass (n : ℕ) : ℝ := ∑ q ∈ n.primeFactors, (1:ℝ)/q

theorem smallMass {v Y base scale : ℕ} (hv : v ≠ 0) (hy : 0 < Y) (hb : 1 < base)
    (hY : base^scale ≤ Y) (hs : v ≤ base^Y) (hrough : ∀ q ∈ v.primeFactors, Y ≤ q) :
    (scale:ℝ)*mass v ≤ 1 := by
  have hc : base^(scale*v.primeFactors.card) ≤ base^Y := by
    rw [pow_mul, ← Finset.prod_const]
    refine le_trans (Finset.prod_le_prod (fun q h => hY.trans (hrough q h))) ?_
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hv) (Nat.prod_primeFactors_dvd v)).trans hs
  have hcard := (Nat.pow_le_pow_iff_right hb).mp hc
  have hm : mass v ≤ (v.primeFactors.card:ℝ) * (1/(Y:ℝ)) := by
    calc mass v ≤ ∑ q ∈ v.primeFactors, (1/(Y:ℝ)) := Finset.sum_le_sum (fun q h => one_div_le_one_div_of_le (by exact_mod_cast hy) (by exact_mod_cast hrough q h))
         _ = _ := by simp
  refine (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg scale)).trans ?_
  rw [← mul_assoc,mul_one_div,div_le_one (by exact_mod_cast hy)]
  exact_mod_cast hcard

theorem selectPrime {modulus residue : ℕ} (hmod : 0 < modulus) (hcop : residue.Coprime modulus)
    (bound degree scale : ℕ) (negative : Bool) : ∃ prime cutoff : ℕ,
    bound < cutoff ∧ cutoff < prime ∧ prime.Prime ∧ prime ≡ residue [MOD modulus] ∧
    (∀ q, q.Prime → q ≤ cutoff → ¬ q ∣ modulus →
      (if negative then q ∣ prime+1 else prime ≡ 1 [MOD q])) ∧
    ∀ v : ℕ, v ≠ 0 → v ≤ (prime+1)^degree → (∀ q ∈ v.primeFactors, cutoff < q) → (scale:ℝ)*mass v ≤ 1 := by
  classical
  obtain ⟨K,hK,hAP⟩ := boundedAP
  let B := (8*K*modulus)^(16*(degree+1))
  let Y := bound+B^scale+2
  let S := (range (Y+1)).filter (fun p => p.Prime ∧ ¬ p ∣ modulus)
  let F := ∏ p ∈ S, p
  have hF : 0 < F := prod_pos (fun p hp => (mem_filter.mp hp).2.1.pos)
  have hmf : modulus.Coprime F := by
    exact Nat.Coprime.prod_right (fun p hp => ((mem_filter.mp hp).2.1.coprime_iff_not_dvd.mpr (mem_filter.mp hp).2.2).symm)
  let sign := if negative then F-1 else 1
  have hsign : sign.Coprime F := by
    dsimp [sign]; split
    · exact (Nat.coprime_self_sub_left hF).mpr (Nat.coprime_one_left _)
    · exact Nat.coprime_one_left _
  obtain ⟨k,hk1,hk2⟩ := Nat.chineseRemainder hmf residue sign
  have hk : k.Coprime (modulus*F) := Nat.Coprime.mul_right (hk1.gcd_eq.trans hcop) (hk2.gcd_eq.trans hsign)
  obtain ⟨p,hp,hm,hsize⟩ := hAP _ _ (Nat.mul_pos hmod hF) hk
  have hcp : p.Coprime (modulus*F) := hm.gcd_eq.trans hk
  have hs (q) (hq : q.Prime) (hy : q ≤ Y) (hh : ¬q ∣ modulus) : q ∣ F :=
    dvd_prod_of_mem id (mem_filter.mpr ⟨mem_range.mpr (by omega),hq,hh⟩ : q ∈ S)
  have hpy : Y < p := by
    by_contra! hh
    apply (hp.coprime_iff_not_dvd.mp hcp)
    by_cases hd : p ∣ modulus
    · exact hd.trans (dvd_mul_right _ _)
    · exact (hs p hp hh hd).trans (dvd_mul_left _ _)
  have hpF := (hm.of_dvd (dvd_mul_left _ _)).trans hk2
  refine ⟨p,Y,by dsimp [Y];omega,hpy,hp,(hm.of_dvd (dvd_mul_right _ _)).trans hk1,?_,?_⟩
  · intro q hq hy hd
    have dvdF := hs q hq hy hd
    cases negative
    · exact hpF.of_dvd dvdF
    · change q ∣ p+1
      have h : p ≡ F-1 [MOD F] := hpF
      have hh := h.add_right 1
      rw [Nat.sub_add_cancel hF] at hh
      exact (hh.dvd_iff dvdF).mpr dvdF
  · intro v hv hvp hr
    have hbase : 1 < 8*K*modulus := by nlinarith [Nat.mul_pos hK hmod]
    apply smallMass (Y := Y) (base := B) hv (by dsimp [Y];omega)
      (one_lt_pow₀ hbase (by omega)) (by dsimp [Y];omega) _ (fun q h => (hr q h).le)
    have hFbound : F ≤ 4^Y := by
      refine le_trans ?_ (primorial_le_four_pow Y)
      apply Finset.prod_le_prod_of_subset_of_one_le (f := id) _ (fun i hi _ => (mem_filter.mp hi).2.one_lt.le)
      intro i hi; exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.1⟩
    have hY : 1 ≤ Y := by dsimp [Y];omega
    have hKM : K*modulus ≤ (K*modulus)^Y := Nat.le_self_pow (by omega) _
    have hx : K*(modulus*F) ≤ (4*K*modulus)^Y := by
      rw [show 4*K*modulus=K*modulus*4 by ring,mul_pow,← mul_assoc]
      exact Nat.mul_le_mul hKM hFbound
    have hz : p ≤ ((4*K*modulus)^Y)^16 := hsize.trans (Nat.pow_le_pow_left hx _)
    have h2 : 2 ≤ (2^Y)^16 := by
      exact (Nat.le_self_pow (by omega : Y ≠ 0) 2).trans (Nat.le_self_pow (by decide) _)
    have hpp : p+1 ≤ ((8*K*modulus)^Y)^16 := by
      rw [show 8*K*modulus=2*(4*K*modulus) by ring,mul_pow,mul_pow]
      have := Nat.mul_le_mul h2 hz
      have := hp.two_le
      omega
    refine hvp.trans ((Nat.pow_le_pow_left hpp _).trans ?_)
    rw [←pow_mul,←pow_mul,show Y*(16*degree)=16*degree*Y by ring,pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega) (by omega : 16*degree ≤ 16*(degree+1))) _

end Conjectures.OddPerfect.SizeBounds

namespace Conjectures.OddPerfect.ExactSeedsAux

open Conjectures.OddPerfect.SingleDeficitSeeds_aux Finset
open Conjectures.OddPerfect.SizeBounds

theorem chooseSubset (j : ℕ) (hj : 0 < j) (S : Finset ℕ) (L : ℕ) (hL3 : 2 ≤ L)
    (hSgood : ∀ p ∈ S, Good j (100 * (j+1)) p)
    (hprod : (2 : ℝ) ≤ ∏ p ∈ S, factor 2 p) : ∃ A ⊆ S, 4*j+2 ≤ A.card ∧
    2 - 1 / (j : ℝ) < (∏ p ∈ A, factor L p) ∧
    (∏ p ∈ A, factor L p) < 2 - 1 / (2 * (j : ℝ)) := by
  classical
  let c : ℕ := 100 * (j + 1)
  let C : ℝ := 100 * ((j : ℝ) + 1)
  let r : ℝ := 1 / C
  let T : ℝ := 2 - 1 / (2 * (j : ℝ))
  have hJ : (0 : ℝ) < j := by exact_mod_cast hj
  have hJ1 : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hC : 0 < C := by dsimp [C]; positivity
  have hc : 0 < c := by dsimp [c]; omega
  have hcast : (c : ℝ) = C := by simp [c, C]
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr100 : r ≤ 1 / 100 := by
    apply one_div_le_one_div_of_le (by norm_num)
    dsimp [C]
    linarith
  have hrecip : 0 < 1 / (2 * (j : ℝ)) := by positivity
  have hreciphalf : 1 / (2 * (j : ℝ)) ≤ (1 / 2 : ℝ) := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have hT : 1 < T := by dsimp [T]; linarith
  have hTlower : (3 / 2 : ℝ) ≤ T := by dsimp [T]; linarith
  have hTupper : T < 2 := by dsimp [T]; linarith
  have hSprod : T ≤ ∏ p ∈ S, factor L p := by
    refine hTupper.le.trans (hprod.trans (Finset.prod_le_prod₀ (fun p _ => (factor_pos 2 p (by decide)).le) ?_))
    intro p _
    exact sum_le_sum_of_subset_of_nonneg (range_mono hL3) (fun _ _ _ => by positivity)
  have hf (p : ℕ) (hp : p ∈ S) : 0 ≤ factor L p ∧ factor L p ≤ 1 + r := by
    refine ⟨(factor_pos L p (by omega)).le, ?_⟩
    have hb := factor_small (L := L) hc (hSgood p hp).2.1
    simpa only [hcast] using hb
  obtain ⟨A, hAS, hAlt, hAcross⟩ :=
    crossing S (factor L) T (1 + r) hT hf hSprod
  have hAgood (p : ℕ) (hp : p ∈ A) : Good j c p := hSgood p (hAS hp)
  have hPnonneg : 0 ≤ ∏ p ∈ A, factor L p :=
    prod_nonneg (fun p hp => (hf p (hAS hp)).1)
  have hPupper : (∏ p ∈ A, factor L p) < 2 := hAlt.trans hTupper
  have hPr : (∏ p ∈ A, factor L p) * r ≤ 2 * r :=
    mul_le_mul_of_nonneg_right hPupper.le hr
  have hPlower : (5 / 4 : ℝ) < ∏ p ∈ A, factor L p := by
    nlinarith
  have hcard : 4 * j + 2 ≤ A.card := by
    by_contra hcard
    have hcard' : (A.card : ℝ) ≤ 4 * (j : ℝ) + 1 := by
      exact_mod_cast (show A.card ≤ 4 * j + 1 by omega)
    have hsmall : (A.card : ℝ) * r ≤ 1 / 5 := by
      change (A.card : ℝ) * (1 / C) ≤ 1 / 5
      rw [mul_one_div, div_le_iff₀ hC]
      dsimp [C]
      linarith
    have hb := product_card_bound A (factor L) r (by linarith)
      (fun p hp => hf p (hAS hp)) hsmall
    linarith
  have hgap : 2 * r < 1 / (2 * (j : ℝ)) := by
    dsimp [r, C]
    rw [mul_one_div]
    apply (div_lt_div_iff₀ (by positivity : 0 < 100 * ((j : ℝ) + 1))
      (by positivity : 0 < 2 * (j : ℝ))).2
    nlinarith
  have hfinalLower : 2 - 1 / (j : ℝ) < ∏ p ∈ A, factor L p := by
    have hid : (1 : ℝ) / j = 2 * (1 / (2 * (j : ℝ))) := by field_simp
    dsimp [T] at hAcross
    nlinarith
  exact ⟨A, hAS, hcard, hfinalLower, hAlt⟩

theorem primeCRT {a b u v : ℕ} (bound : ℕ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a.Coprime b) (hu : u.Coprime a) (hv : v.Coprime b) :
    ∃ q > bound, q.Prime ∧ q ≡ u [MOD a] ∧ q ≡ v [MOD b] := by
  obtain ⟨k, hku, hkv⟩ := Nat.chineseRemainder hab u v
  have hc : k.Coprime (a * b) := Nat.Coprime.mul_right
    (hku.gcd_eq.trans hu) (hkv.gcd_eq.trans hv)
  obtain ⟨q, hq, hp, hm⟩ := Nat.forall_exists_prime_gt_and_modEq bound (mul_ne_zero ha hb) hc
  exact ⟨q, hq, hp, (hm.of_dvd (dvd_mul_right a b)).trans hku,
    (hm.of_dvd (dvd_mul_left b a)).trans hkv⟩

theorem noSmallCyclo {q x L : ℕ} (hq : q.Prime) (hL : L.Prime) (hql : q < L)
    (hx : 0 < x) : ¬ q ∣ ∑ i ∈ range L, x ^ i := by
  intro hd
  have ht := dvd_pow_sub_one_of_dvd_geom hx hd
  have h1 := modEq_one_of_dvd_sub (one_le_pow₀ (show 1 ≤ x by omega)) ht
  have hc : x.Coprime q := by
    rw [Nat.coprime_comm, hq.coprime_iff_not_dvd]
    intro h
    exact hq.not_dvd_one ((h1.dvd_iff (dvd_refl _)).mp (h.trans (dvd_pow_self x hL.ne_zero)))
  have he := Nat.ModEq.pow_card_sub_one_eq_one hq hc
  have hh := pow_eq_one_modEq hL (by have := hq.two_le; omega) (by omega) h1 he
  have hdq := dvd_of_modEq_one_sum hh hd
  exact hq.ne_one ((hL.eq_one_or_self_of_dvd _ hdq).resolve_right (by omega))

theorem geomPos {x len : ℕ} (hl : 0 < len) : 0 < ∑ i ∈ range len, x^i := by
  have h := single_le_sum (f := fun i => x^i) (fun _ _ => Nat.zero_le _) (mem_range.mpr hl)
  simpa only [pow_zero, Nat.lt_iff_add_one_le, Nat.zero_add] using h

theorem emultCast {p v : ℕ} (hp : p.Prime) (hv : 0 < v) :
    emultiplicity p v = (v.factorization p : ℕ∞) := by
  rw [← Nat.multiplicity_eq_factorization hp]
  exact (Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, hv⟩).emultiplicity_eq_multiplicity

theorem geomLTE {p Q D W : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hQ : 1 < Q)
    (hD : 0 < D) (hW : 0 < W) (hqd : Q^D ≡ 1 [MOD p]) (h1 : ¬ p ∣ Q-1) :
    (∑ i ∈ range (D*W), Q^i).factorization p = (Q^D-1).factorization p + W.factorization p := by
  have ha : 1 < Q^D := one_lt_pow₀ hQ hD.ne'
  have hb : 1 < (Q^D)^W := one_lt_pow₀ ha hW.ne'
  have hv : p ∣ Q^D - 1 := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hqd)
  have hn : ¬ p ∣ Q^D := fun h => hp.not_dvd_one ((hqd.dvd_iff (dvd_refl _)).mp h)
  have h := Nat.emultiplicity_pow_sub_pow hp (hp.odd_of_ne_two hp2) (x := Q^D) (y := 1) hv hn W
  simp only [one_pow] at h
  rw [emultCast hp (by omega), emultCast hp (by omega), emultCast hp hW, ← Nat.cast_add] at h
  have hh : ((Q^D)^W-1).factorization p = (Q^D-1).factorization p + W.factorization p := by exact_mod_cast h
  rw [← pow_mul, ← geom_sum_mul_of_one_le hQ.le, Nat.factorization_mul
    (geomPos (x := Q) (Nat.mul_pos hD hW)).ne' (by omega), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd h1, add_zero] at hh
  exact hh

theorem oddGeom {x M q : ℕ} (hM : Odd M) (hq : q.Prime) (hx : q ∣ x+1) :
    ¬ q ∣ ∑ i ∈ range M, x^i := by
  have hx' : (x : ZMod q) + 1 = 0 := by exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).2 hx
  have hx'' : (x : ZMod q) = -1 := by linear_combination hx'
  intro hd
  have h := (ZMod.natCast_eq_zero_iff _ _).2 hd
  push_cast at h
  rw [hx''] at h
  obtain ⟨k,hk⟩ := hM
  have hz : ∀ t : ℕ, (∑ i ∈ range (2*t+1), (-1 : ZMod q)^i) = 1 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [show 2*(t+1)+1=2*t+1+1+1 by omega, sum_range_succ, sum_range_succ, ih, pow_succ]; ring
  have : Fact q.Prime := ⟨hq⟩
  rw [hk, hz] at h
  exact one_ne_zero h

theorem prodFac {S : Finset ℕ} {p : ℕ} (f : ℕ → ℕ) (hs : ∀ x ∈ S, x.Prime) (hp : p ∈ S) :
    (∏ x ∈ S, x^(f x)).factorization p = f p := by
  rw [Nat.factorization_prod_apply (fun x hx => pow_ne_zero _ (hs x hx).ne_zero)]
  rw [Finset.sum_eq_single_of_mem p hp]
  · exact Nat.factorization_pow_self (hs p hp)
  · intro x hx hxp
    rw [factorization_pow_apply, Nat.factorization_eq_zero_of_not_dvd, mul_zero]
    exact fun h => hxp (((hs x hx).dvd_iff_eq (hs p hp).ne_one).mp h)

theorem geomSizePos (x len : ℕ) (hx : 0 < x) : (∑ i ∈ range len, x^i) ≤ (x+1)^len := by
  induction len with
  | zero => simp
  | succ len ih =>
    rw [sum_range_succ,pow_succ]
    have hp := Nat.pow_le_pow_left (by omega : x ≤ x+1) len
    nlinarith [Nat.mul_le_mul_left ((x+1)^len) (by omega : 1 ≤ x)]

theorem transferVal {p a b k : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0)
    (hm : a ≡ b [MOD p^(k+1)]) (hk : b.factorization p = k) : a.factorization p = k := by
  have h := hm.dvd_iff (pow_dvd_pow p (by omega : k ≤ k+1))
  have h' := hm.dvd_iff (dvd_refl _)
  rw [hp.pow_dvd_iff_le_factorization ha,hp.pow_dvd_iff_le_factorization hb,hk] at h h'
  omega

set_option maxHeartbeats 1600000 in
theorem network (j : ℕ) (hj : 0 < j) : ∃ (A : Finset ℕ) (Q L M : ℕ),
    (∀ p ∈ A, p.Prime ∧ 2*j+2 < p ∧ p < Q) ∧ 4*j+2 ≤ A.card ∧
    Q.Prime ∧ 16*j+2 < Q ∧ L.Prime ∧ Q < L ∧ Odd M ∧ 2 ≤ M ∧
    (∀ p ∈ A, (∑ i ∈ range M, Q^i).factorization p = L-1) ∧
    (∀ p ∈ A, ∀ h, 1 ≤ h → h ≤ j → Q^h % p ≠ 1) ∧
    j.factorial ∣ Q+1 ∧ 2 - 1 / (j : ℝ) < (∏ p ∈ A, factor L p) ∧
    (∏ p ∈ A, factor L p) < 2 - 1 / (2 * (j : ℝ)) ∧
    (1000*j:ℕ)*mass (∏ p ∈ A, ∑ i ∈ range L, p^i) ≤ 1 := by
  classical
  obtain ⟨S, hSgood, hSprod⟩ := exists_large_product j (100*(j+1)) 2 (by decide) 2
  have hAprime : ∀ p ∈ S, p.Prime := fun p hp => (hSgood p hp).1
  have hAgt2 (p) (hp : p ∈ S) : 2 < p := by have := (hSgood p hp).2.1; omega
  have hdex : ∀ p : ℕ, ∃ d : ℕ, p ∈ S → d ∣ p - 1 ∧ Odd d ∧ j < d := by
    intro p
    by_cases hp : p ∈ S
    · obtain ⟨d, h1, h2, h3⟩ := (hSgood p hp).2.2
      exact ⟨d, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨1, fun h => absurd h hp⟩
  choose d hd_spec using hdex
  have hd_dvd : ∀ p ∈ S, d p ∣ p - 1 := fun p hp => (hd_spec p hp).1
  have hd_odd : ∀ p ∈ S, Odd (d p) := fun p hp => (hd_spec p hp).2.1
  have hd_gt : ∀ p ∈ S, j < d p := fun p hp => (hd_spec p hp).2.2
  have hd_pos : ∀ p ∈ S, 0 < d p := fun p hp => by have := hd_gt p hp; omega
  have hd_ge2 : ∀ p ∈ S, 2 ≤ d p := fun p hp => by
    have := hd_gt p hp
    obtain ⟨k, hk⟩ := hd_odd p hp
    omega
  have hrho_ex : ∀ p : ℕ, ∃ ρ : ℕ, p ∈ S →
      ρ < p ∧ (∀ k, 0 < k → k < d p → ρ ^ k % p ≠ 1) ∧ ρ ^ (d p) % p = 1 := by
    intro p
    by_cases hp : p ∈ S
    · obtain ⟨ρ, h1, h2, h3⟩ := exists_prim_root p (d p) (hAprime p hp) (hd_dvd p hp)
      exact ⟨ρ, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose ρ hρ_spec using hrho_ex
  have hρ_lt : ∀ p ∈ S, ρ p < p := fun p hp => (hρ_spec p hp).1
  have hρ_ne : ∀ p ∈ S, ∀ k, 0 < k → k < d p → ρ p ^ k % p ≠ 1 := fun p hp => (hρ_spec p hp).2.1
  have hρ_pow : ∀ p ∈ S, ρ p ^ (d p) % p = 1 := fun p hp => (hρ_spec p hp).2.2
  let P1 : ℕ := ∏ p ∈ S, p
  have hP1ne : P1 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hAprime p hp).ne_zero
  have hpair : (↑S : Set ℕ).Pairwise (Function.onFun Nat.Coprime (fun p : ℕ => p)) := by
    intro p hp q hq hpq
    simp only [Function.onFun]
    have hp1 : p ≠ 1 := by have := (hAprime p hp).one_lt; omega
    rw [Nat.Prime.coprime_iff_not_dvd (hAprime p hp)]
    intro h
    exact hpq (((hAprime q hq).dvd_iff_eq hp1).mp h).symm
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset ρ (fun p : ℕ => p) S
    (fun p hp => (hAprime p hp).ne_zero) hpair
  have hcop : k.Coprime P1 := by
    apply Nat.Coprime.prod_right
    intro p hp
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (hAprime p hp)]
    intro hdvd
    have hmod : k % p = ρ p % p := hk p hp
    have hk0 : k % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
    rw [hmod, Nat.mod_eq_of_lt (hρ_lt p hp)] at hk0
    have hdvdρ : p ∣ ρ p := by rw [hk0]; exact dvd_zero p
    have hρ0 : ρ p = 0 := by
      by_contra hne
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvdρ
      have := hρ_lt p hp
      omega
    have hbad := hρ_pow p hp
    rw [hρ0, zero_pow (hd_pos p hp).ne', Nat.zero_mod] at hbad
    omega
  have hcopF : P1.Coprime j.factorial := by
    apply Nat.Coprime.prod_left
    intro p hp
    exact (hAprime p hp).coprime_factorial_of_lt (by have := (hSgood p hp).2.1; omega)
  have hfpos := Nat.factorial_pos j
  obtain ⟨Q,hQgt,hQprime,hQmod,hQsmall⟩ := primeCRT (S.sup id + 16*j+2) hP1ne hfpos.ne' hcopF hcop
    (u := k) (v := j.factorial - 1) (coprime_of_dvd_sub_one hfpos (dvd_refl _)).symm
  have hQsm : j.factorial ∣ Q+1 := by
    have hh := hQsmall.add_right 1
    rw [Nat.sub_add_cancel hfpos] at hh
    exact (hh.dvd_iff (dvd_refl _)).mpr (dvd_refl _)
  have hQgtA : ∀ p ∈ S, p < Q := fun p hp => by
    have : p ≤ S.sup id := Finset.le_sup (f := id) hp
    omega
  have hQgt2 : 2 < Q := by omega
  have hQodd : Odd Q := hQprime.odd_of_ne_two (by omega)
  have hQmodp : ∀ p ∈ S, Q ≡ ρ p [MOD p] := fun p hp =>
    (Nat.ModEq.of_dvd (Finset.dvd_prod_of_mem id hp) hQmod).trans (hk p hp)
  have hQpow : ∀ p ∈ S, Q ^ (d p) % p = 1 := fun p hp => by
    have h : Q ^ (d p) % p = ρ p ^ (d p) % p := (hQmodp p hp).pow (d p)
    rw [hρ_pow p hp] at h
    exact h
  have hQnot1 : ∀ p ∈ S, ¬ p ∣ Q - 1 := by
    intro p hp h
    have h1 : Q % p = 1 % p := by
      have hpos : 1 ≤ Q := by omega
      conv_lhs => rw [show Q = Q - 1 + 1 by omega]
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h, Nat.zero_add, Nat.mod_mod]
    have h2 : Q % p = ρ p % p := hQmodp p hp
    rw [h1, Nat.mod_eq_of_lt (hρ_lt p hp)] at h2
    have h1p : 1 % p = 1 := Nat.mod_eq_of_lt (by have := hAgt2 p hp; omega)
    rw [h1p] at h2
    have hρ1 : ρ p = 1 := by omega
    have hne := hρ_ne p hp 1 (by omega) (by have := hd_gt p hp; omega)
    rw [hρ1, pow_one, Nat.mod_eq_of_lt (by have := hAgt2 p hp; omega)] at hne
    exact hne rfl
  let D := ∏ p ∈ S, d p
  have hD : 0 < D := Finset.prod_pos (fun p hp => hd_pos p hp)
  have hDodd : Odd D := odd_prod hd_odd
  have hqd (p) (hp : p ∈ S) : Q^D ≡ 1 [MOD p] := by
    obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem d hp
    have heq : Q^(d p) ≡ 1 [MOD p] := by
      change Q^(d p) % p = 1 % p
      rw [hQpow p hp, Nat.mod_eq_of_lt (by have := hAgt2 p hp; omega)]
    simpa only [D,ht,pow_mul,one_pow] using heq.pow t
  let v := (Q^D-1).factorization
  let base := 2 * ∏ p ∈ S, (p+1)
  obtain ⟨L, hLbound, hLprime⟩ := Nat.exists_infinite_primes (Q + S.sup (fun p => v p) + 4 + base^(1000*j))
  obtain ⟨A, hAS, hcard,hlo,hhi⟩ := chooseSubset j hj S L (by omega) hSgood hSprod
  let W := ∏ p ∈ A, p ^ (L-1-v p)
  have hW : 0 < W := Finset.prod_pos (fun p hp => pow_pos (hAprime p (hAS hp)).pos _)
  have hwOdd : Odd W := odd_prod (fun p hp => ((hAprime p (hAS hp)).odd_of_ne_two (by have := hAgt2 p (hAS hp); omega)).pow)
  refine ⟨A,Q,L,D*W,fun p hp => ⟨hAprime p (hAS hp), by have := (hSgood p (hAS hp)).2.1; omega,hQgtA p (hAS hp)⟩,
    hcard,hQprime, by omega,hLprime,by omega,hDodd.mul hwOdd,?_,?_,?_,hQsm,hlo,hhi,?_⟩
  · obtain ⟨p,hp⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    have hdvd : d p ∣ D := Finset.dvd_prod_of_mem d (hAS hp)
    have := Nat.le_of_dvd hD hdvd
    have := hd_ge2 p (hAS hp)
    exact le_trans (by omega : 2 ≤ D) (Nat.le_mul_of_pos_right _ hW)
  · intro p hp
    rw [geomLTE (hAprime p (hAS hp)) (by have := hAgt2 p (hAS hp); omega) (by omega) hD hW (hqd p (hAS hp)) (hQnot1 p (hAS hp)),
      show W.factorization p = L-1-v p from prodFac _ (fun x h => hAprime x (hAS h)) hp]
    change v p + (L-1-v p) = L-1
    have := Finset.le_sup (s := S) (f := fun t => v t) (hAS hp)
    omega
  · intro p hp h hh hjh
    have hmod : Q^h % p = (ρ p)^h % p := (hQmodp p (hAS hp)).pow h
    rw [hmod]
    exact hρ_ne p (hAS hp) h hh (by have := hd_gt p (hAS hp); omega)
  · apply smallMass (base := base) (Y := L) (prod_ne_zero_iff.mpr (fun p _ => (geomPos hLprime.pos).ne')) hLprime.pos
      (by dsimp [base]; have hpos : 0 < ∏ p ∈ S, (p+1) := Finset.prod_pos (fun p _ => by omega); omega) (by omega)
    · refine le_trans (Finset.prod_le_prod (fun p hp => geomSizePos p L (hAprime p (hAS hp)).pos)) ?_
      rw [Finset.prod_pow]
      apply Nat.pow_le_pow_left
      have hsub := Finset.prod_le_prod_of_subset_of_one_le (f := fun p : ℕ => p+1) hAS (fun p _ _ => by omega)
      dsimp only [base]; omega
    · intro q hq
      obtain ⟨hq',hd,_⟩ := Nat.mem_primeFactors.mp hq
      obtain ⟨p,hp,hqp⟩ := prime_dvd_prod_exists hq' hd
      by_contra! hlt
      exact noSmallCyclo hq' hLprime hlt (hAprime p (hAS hp)).pos hqp

theorem eulerSource {Q E F B : ℕ} (hQ : Q.Prime) (hE : 0 < E) (hF : F ≠ 0)
    (hcop : Q.Coprime F) : ∃ e t, B < e ∧ e.Prime ∧ e ≡ 1 [MOD F] ∧
    e+1 = Q^E*t ∧ ¬ Q ∣ t := by
  let z := Q^E
  have hpos : 0 < z := pow_pos hQ.pos _
  have hqz : Q ∣ z := dvd_pow_self _ hE.ne'
  have hc : (z-1).Coprime (Q^(E+1)) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm,hQ.coprime_iff_not_dvd]
    intro hd
    have hh := Nat.dvd_sub hqz hd
    rw [show z-(z-1)=1 by omega] at hh
    exact hQ.not_dvd_one hh
  obtain ⟨e, he, hp, ha, hb⟩ := primeCRT B (pow_ne_zero _ hQ.ne_zero) hF (hcop.pow_left _) hc (Nat.coprime_one_left F)
  have hez := ha.add_right 1
  rw [Nat.sub_add_cancel hpos] at hez
  have hmod : Q^(E+1) = z*Q := pow_succ _ _
  rw [hmod] at hez
  have hz : z ∣ e+1 := (hez.dvd_iff (dvd_mul_right z Q)).mpr (dvd_refl _)
  obtain ⟨t,ht⟩ := hz
  refine ⟨e,t,he,hp,hb,ht,?_⟩
  intro htq
  have hd : z*Q ∣ e+1 := ht ▸ Nat.mul_dvd_mul_left z htq
  have hh := (hez.dvd_iff (dvd_refl _)).mp hd
  have hle := Nat.le_of_dvd hpos hh
  have := hQ.one_lt
  nlinarith

set_option maxHeartbeats 2500000 in
theorem exactSeeds (j : ℕ) (hj : 0 < j) : ∃ n r s : ℕ, seed j n r ∧ s.Coprime n ∧
    sig n = 2 * (n / r) * s ∧ (∀ q ∈ s.primeFactors, j < q) ∧
    (1000*j:ℕ)*mass s ≤ 3 ∧ 8*j*s+r ≤ 8*j*r := by
  classical
  obtain ⟨A,Qold,L,M,hset,hAcard,hOldprime,hOldgt,hLprime,hOldL,hModd,hM2,hvalOld,hordOld,hsmallOld,hPlo,hPhi,hmassA⟩ := network j hj
  have hAprime : ∀ p ∈ A, p.Prime := fun p hp => (hset p hp).1
  have hAgt : ∀ p ∈ A, 2*j+2 < p := fun p hp => (hset p hp).2.1
  have hOldA : ∀ p ∈ A, p < Qold := fun p hp => (hset p hp).2.2
  have hL3 : 3 ≤ L := by omega
  have hjL : j < L := by omega
  have hAgt2 : ∀ p ∈ A, 2 < p := fun p hp => by have := hAgt p hp; omega
  have hAne2 : ∀ p ∈ A, p ≠ 2 := fun p hp => by have := hAgt2 p hp; omega
  have hAodd : ∀ p ∈ A, Odd p := fun p hp => (hAprime p hp).odd_of_ne_two (hAne2 p hp)
  have hLodd : Odd L := hLprime.odd_of_ne_two (by omega)
  have hL1even : Even (L - 1) := by obtain ⟨k, hk⟩ := hLodd; exact ⟨k, by omega⟩
  have hL1pos : 1 ≤ L - 1 := by omega
  have hLpos : 1 ≤ L := by omega
  let mA : ℕ := ∏ p ∈ A, p ^ (L - 1)
  let P1 : ℕ := ∏ p ∈ A, p
  have hmAne : mA ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp =>
    pow_ne_zero _ (hAprime p hp).ne_zero
  have hP1ne : P1 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hAprime p hp).ne_zero
  let paid := ∏ p ∈ A, p^L
  have hpaid : 0 < paid := Finset.prod_pos (fun p hp => pow_pos (hAprime p hp).pos _)
  have hcp : Qold.Coprime paid := by
    apply Nat.Coprime.prod_right
    intro p hp
    exact (hOldprime.coprime_iff_not_dvd.mpr (fun hd => (not_le_of_gt (hOldA p hp)) (Nat.le_of_dvd (hAprime p hp).pos hd))).pow_right L
  obtain ⟨Q,Y,hY,hQY,hQprime,hQpaid,havoidQ,hmassQ⟩ := selectPrime hpaid hcp
    (Qold + ∏ p ∈ A, ∑ i ∈ range L, p^i) M (1000*j) true
  have hbig : Qold < Y := by omega
  have hQgt : 16*j+2 < Q := by omega
  have hQgtA : ∀ p ∈ A, p < Q := fun p hp => by have := hOldA p hp;omega
  have hQpowmod (p) (hp : p ∈ A) : Q ≡ Qold [MOD p^L] := hQpaid.of_dvd (Finset.dvd_prod_of_mem (fun x => x^L) hp)
  have hval (p) (hp : p ∈ A) : (∑ i ∈ range M, Q^i).factorization p = L-1 := by
    apply transferVal (hAprime p hp) (geomPos (by omega)).ne' (geomPos (x := Qold) (by omega : 0<M)).ne' _ (hvalOld p hp)
    rw [Nat.sub_add_cancel hLprime.pos]
    exact Nat.ModEq.sum (fun i _ => (hQpowmod p hp).pow i)
  have hordQ (p) (hp : p ∈ A) (h) (hh : 1 ≤ h) (hjh : h ≤ j) : Q^h % p ≠ 1 := by
    have hmod := ((hQpowmod p hp).of_dvd (dvd_pow_self p hLprime.ne_zero)).pow h
    change Q^h % p = Qold^h % p at hmod
    rw [hmod]; exact hordOld p hp h hh hjh
  have hdpaid (p) (hp : p.Prime) (hd : p ∣ paid) : p ∈ A := by
    obtain ⟨q,hq,hdq⟩ := prime_dvd_prod_exists hp hd
    have heq := ((hAprime q hq).dvd_iff_eq hp.ne_one).mp (prime_dvd_pow_imp hp hdq)
    simpa only [← heq] using hq
  have hMpos : 1 ≤ M := le_trans (by norm_num) hM2
  have hM1 : 1 ≤ M - 1 := by omega
  have hM1ne : M - 1 ≠ 0 := Nat.one_le_iff_ne_zero.mp hM1
  have hMeven : Even (M - 1) := by obtain ⟨k, hk⟩ := hModd; exact ⟨k, by omega⟩
  have hQgt2 : 2 < Q := by omega
  have hQodd : Odd Q := hQprime.odd_of_ne_two (by omega)
  have hkey (p) (hp : p ∈ A) : p^(L-1) ∣ ∑ i ∈ range M, Q^i := by
    apply ((hAprime p hp).pow_dvd_iff_le_factorization (geomPos (x := Q) (by omega : 0 < M)).ne').2
    exact (hval p hp).ge
  have hmAdvd : mA ∣ ∑ i ∈ Finset.range M, Q ^ i := by
    apply prod_dvd_of_coprime_nat
    · intro p hp q hq hpq
      have hp1 : p ≠ 1 := by have := (hAprime p hp).one_lt; omega
      have hcopq : p.Coprime q := by
        rw [Nat.Prime.coprime_iff_not_dvd (hAprime p hp)]
        intro h
        exact hpq (((hAprime q hq).dvd_iff_eq hp1).mp h).symm
      exact hcopq.pow (L - 1) (L - 1)
    · intro p hp
      exact hkey p hp
  let sigQ : ℕ := ∑ i ∈ Finset.range M, Q ^ i
  let sigA : ℕ := ∏ p ∈ A, ∑ i ∈ Finset.range L, p ^ i
  have hsigQ1 : 1 ≤ sigQ := by
    have hmem : 0 ∈ Finset.range M := Finset.mem_range.mpr (by omega)
    have := Finset.single_le_sum (f := fun i => Q ^ i) (fun i _ => Nat.zero_le _) hmem
    simpa using this
  have hsigA1 : 1 ≤ sigA := by
    apply Finset.one_le_prod
    intro p _
    have hmem : 0 ∈ Finset.range L := Finset.mem_range.mpr (by omega)
    have := Finset.single_le_sum (f := fun i => p ^ i) (fun i _ => Nat.zero_le _) hmem
    simpa using this
  have hsigQpos : 0 < sigQ := lt_of_lt_of_le Nat.zero_lt_one hsigQ1
  have hsigApos : 0 < sigA := lt_of_lt_of_le Nat.zero_lt_one hsigA1
  let modE : ℕ := Q ^ (M - 1)
  let modF := (4*P1) * j.factorial
  have hcF : Q.Coprime modF := by
    apply Nat.Coprime.mul_right _ (hQprime.coprime_factorial_of_lt (by omega))
    apply Nat.Coprime.mul_right
    · rw [hQprime.coprime_iff_not_dvd]
      intro h
      have := Nat.le_of_dvd (by decide : 0 < 4) h
      omega
    · apply Nat.Coprime.prod_right
      intro p hp
      rw [hQprime.coprime_iff_not_dvd]
      intro hd
      have := Nat.le_of_dvd (hAprime p hp).pos hd
      have := hQgtA p hp
      omega
  have hFne : modF ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) hP1ne) (Nat.factorial_ne_zero j)
  let B : ℕ := sigQ * sigA + Q + A.sup id + 16 * j + 2
  obtain ⟨old,told,holdgt,holdprime,holdF,holdt,holdQt⟩ := eulerSource (B := B) hQprime hM1 hFne hcF
  let fullMod := Q^M*modF
  have hfullpos : 0 < fullMod := Nat.mul_pos (pow_pos hQprime.pos _) (Nat.pos_of_ne_zero hFne)
  have holdcop : old.Coprime fullMod := by
    apply Nat.Coprime.mul_right _ (holdF.gcd_eq.trans (Nat.coprime_one_left _))
    apply Nat.Coprime.pow_right
    exact holdprime.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd hQprime.pos hd; dsimp [B] at holdgt;omega)
  obtain ⟨e,Z,hZ,heZ,heprime,heold,havoidE,hmassE⟩ := selectPrime hfullpos holdcop B 1 (1000*j) false
  have hegt : B < e := by omega
  have hemodF : e ≡ 1 [MOD modF] := (heold.of_dvd (dvd_mul_left _ _)).trans holdF
  have heplus := (heold.of_dvd (dvd_mul_right (Q^M) modF)).add_right 1
  have hdM : modE ∣ Q^M := pow_dvd_pow Q (by omega)
  obtain ⟨t,het⟩ := (heplus.dvd_iff hdM).mpr (show modE ∣ old+1 from ⟨told,holdt⟩)
  have hQt : ¬ Q ∣ t := by
    intro hh
    have heM : Q^M = modE*Q := by change Q^M=Q^(M-1)*Q; nth_rw 1 [←Nat.sub_add_cancel hMpos];rw [pow_succ]
    have hd : Q^M ∣ e+1 := by rw [het,heM];exact Nat.mul_dvd_mul_left _ hh
    have hh := (heplus.dvd_iff (dvd_refl _)).mp hd
    rw [holdt,heM] at hh
    exact holdQt (Nat.dvd_of_mul_dvd_mul_left (pow_pos hQprime.pos _) hh)
  have hegtB : sigQ * sigA < e := by omega
  have hegtQ : Q < e := by omega
  have hegtA : ∀ p ∈ A, p < e := fun p hp => by
    have : p ≤ A.sup id := Finset.le_sup (f := id) hp
    omega
  have hegt2 : 2 < e := by omega
  have he_ne_Q : e ≠ Q := by omega
  have he_notA : e ∉ A := fun h => by have := hegtA e h; omega
  have he_odd : Odd e := heprime.odd_of_ne_two (by omega)
  have hmodEdvd : modE ∣ e+1 := ⟨t,het⟩
  have hQdvd_e : Q ∣ e + 1 := (dvd_pow_self Q hM1ne).trans hmodEdvd
  have he4 : e % 4 = 1 := by
    have hd4 : 4 ∣ modF := (dvd_mul_right 4 P1).trans (dvd_mul_right _ _)
    exact (Nat.ModEq.of_dvd hd4 hemodF : e % 4 = 1 % 4)
  have he_modp (p) (hp : p ∈ A) : e ≡ 1 [MOD p] := Nat.ModEq.of_dvd
    ((Finset.dvd_prod_of_mem id hp).trans ((dvd_mul_left P1 4).trans (dvd_mul_right _ _))) hemodF
  let n : ℕ := e * Q ^ (M - 1) * mA
  have hnne : n ≠ 0 := by
    dsimp only [n]
    exact mul_ne_zero (mul_ne_zero heprime.ne_zero (pow_ne_zero _ hQprime.ne_zero)) hmAne
  have hpf : n.primeFactors = insert e (insert Q A) := by
    have h1 : n.primeFactors = (e * Q ^ (M - 1)).primeFactors ∪ mA.primeFactors :=
      Nat.primeFactors_mul (mul_ne_zero heprime.ne_zero (pow_ne_zero _ hQprime.ne_zero)) hmAne
    have h2 : (e * Q ^ (M - 1)).primeFactors = e.primeFactors ∪ (Q ^ (M - 1)).primeFactors :=
      Nat.primeFactors_mul heprime.ne_zero (pow_ne_zero _ hQprime.ne_zero)
    rw [h1, h2, heprime.primeFactors, Nat.primeFactors_pow Q hM1ne, hQprime.primeFactors]
    have h3 : mA.primeFactors = A := by
      ext q
      rw [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hq, hdvd, _⟩
        obtain ⟨p, hp, hqp⟩ := prime_dvd_prod_exists hq hdvd
        have hqp' : q ∣ p := prime_dvd_pow_imp hq hqp
        have hq1 : q ≠ 1 := by have := hq.one_lt; omega
        have hpeq : p = q := ((hAprime p hp).dvd_iff_eq hq1).mp hqp'
        exact hpeq ▸ hp
      · intro hq
        refine ⟨hAprime q hq, ?_, hmAne⟩
        exact (dvd_pow_self q (by omega : L - 1 ≠ 0)).trans
          (Finset.dvd_prod_of_mem (fun p => p ^ (L - 1)) hq)
    rw [h3]
    ext q
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hpfcard : n.primeFactors.card = A.card + 2 := by
    have h1 : e ∉ insert Q A := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨he_ne_Q, he_notA⟩
    have h2 : Q ∉ A := fun h => by have := hQgtA Q h; omega
    rw [hpf, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2]
  have hfac : n.factorization = e.factorization + (Q ^ (M - 1)).factorization + mA.factorization := by
    dsimp only [n]
    rw [Nat.factorization_mul (mul_ne_zero heprime.ne_zero (pow_ne_zero _ hQprime.ne_zero)) hmAne,
        Nat.factorization_mul heprime.ne_zero (pow_ne_zero _ hQprime.ne_zero)]
  have hfac_e : n.factorization e = 1 := by
    rw [hfac]
    simp only [Finsupp.add_apply]
    have h1 : e.factorization e = 1 := heprime.factorization_self
    have h2 : (Q ^ (M - 1)).factorization e = 0 := by
      rw [factorization_pow_apply]
      have h0 : Q.factorization e = 0 := by
        by_contra h
        exact he_ne_Q (hQprime.eq_of_factorization_pos h).symm
      rw [h0, mul_zero]
    have h3 : mA.factorization e = 0 := by
      dsimp only [mA]
      rw [Nat.factorization_prod_apply (fun p hp => pow_ne_zero _ (hAprime p hp).ne_zero)]
      apply Finset.sum_eq_zero
      intro p hp
      rw [factorization_pow_apply]
      have hne : p ≠ e := by have := hegtA p hp; omega
      have h0 : p.factorization e = 0 := by
        by_contra h
        exact hne ((hAprime p hp).eq_of_factorization_pos h)
      rw [h0, mul_zero]
    omega
  have hfac_Q : n.factorization Q = M - 1 := by
    rw [hfac]
    simp only [Finsupp.add_apply]
    have h1 : e.factorization Q = 0 := by
      by_contra h
      exact he_ne_Q (heprime.eq_of_factorization_pos h)
    have h2 : (Q ^ (M - 1)).factorization Q = M - 1 := Nat.factorization_pow_self hQprime
    have h3 : mA.factorization Q = 0 := by
      dsimp only [mA]
      rw [Nat.factorization_prod_apply (fun p hp => pow_ne_zero _ (hAprime p hp).ne_zero)]
      apply Finset.sum_eq_zero
      intro p hp
      rw [factorization_pow_apply]
      have hne : p ≠ Q := by have := hQgtA p hp; omega
      have h0 : p.factorization Q = 0 := by
        by_contra h
        exact hne ((hAprime p hp).eq_of_factorization_pos h)
      rw [h0, mul_zero]
    omega
  have hfac_p : ∀ p ∈ A, n.factorization p = L - 1 := by
    intro p hp
    rw [hfac]
    simp only [Finsupp.add_apply]
    have h1 : e.factorization p = 0 := by
      by_contra h
      have := heprime.eq_of_factorization_pos h
      have := hegtA p hp
      omega
    have h2 : (Q ^ (M - 1)).factorization p = 0 := by
      rw [factorization_pow_apply]
      have hne : Q ≠ p := by have := hQgtA p hp; omega
      have h0 : Q.factorization p = 0 := by
        by_contra h
        exact hne (hQprime.eq_of_factorization_pos h)
      rw [h0, mul_zero]
    have h3 : mA.factorization p = L - 1 := by
      dsimp only [mA]
      rw [Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (hAprime q hq).ne_zero)]
      have hsum : ∑ q ∈ A, (q ^ (L - 1)).factorization p = ∑ q ∈ A, (L - 1) * q.factorization p := by
        apply Finset.sum_congr rfl
        intro q hq
        rw [factorization_pow_apply]
      rw [hsum, ← Finset.mul_sum]
      have hsum2 : ∑ q ∈ A, q.factorization p = 1 := by
        have hsum3 : ∑ q ∈ A, q.factorization p = ∑ q ∈ A, (if q = p then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro q hq
          by_cases hqp : q = p
          · subst hqp
            simp only [ite_true]
            exact (hAprime q hq).factorization_self
          · simp only [hqp, ite_false]
            by_contra h
            exact hqp ((hAprime q hq).eq_of_factorization_pos h)
        rw [hsum3, Finset.sum_ite_eq' A p (fun _ => 1)]
        simp [hp]
      rw [hsum2, mul_one]
    omega
  have hsig : sig n = (e + 1) * sigQ * sigA := by
    rw [sig]
    have hsumid : n.divisors.sum id = ∑ d ∈ n.divisors, d := rfl
    rw [hsumid, Nat.sum_divisors hnne, hpf]
    have h1 : e ∉ insert Q A := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨he_ne_Q, he_notA⟩
    have h2 : Q ∉ A := fun h => by have := hQgtA Q h; omega
    rw [Finset.prod_insert h1, Finset.prod_insert h2]
    rw [hfac_e, hfac_Q, Nat.sub_add_cancel hMpos]
    have hA : ∏ p ∈ A, ∑ k ∈ Finset.range (n.factorization p + 1), p ^ k =
        ∏ p ∈ A, ∑ k ∈ Finset.range L, p ^ k := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [hfac_p p hp, Nat.sub_add_cancel hLpos]
    rw [hA]
    dsimp only [sigQ, sigA]
    have he1 : (∑ k ∈ Finset.range (1 + 1), e ^ k) = e + 1 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      ring
    rw [he1]
    ring
  have hn_eq : n = e * (Q ^ (M - 1) * mA) := by dsimp only [n]; ring
  have hndvd : n ∣ e * sig n := by
    have hcopQmA : (Q ^ (M - 1)).Coprime mA := by
      apply Nat.Coprime.prod_right
      intro p hp
      have hcopQ : Q.Coprime p := by
        rw [Nat.Prime.coprime_iff_not_dvd hQprime]
        intro h
        have := Nat.le_of_dvd (hAprime p hp).pos h
        have := hQgtA p hp
        omega
      exact hcopQ.pow (M - 1) (L - 1)
    have hmodEdvd' : Q ^ (M - 1) ∣ e + 1 := hmodEdvd
    have hmAdvd' : mA ∣ sigQ := hmAdvd
    have hdvd : Q ^ (M - 1) * mA ∣ (e + 1) * sigQ :=
      hcopQmA.mul_dvd_of_dvd_of_dvd (hmodEdvd'.trans (dvd_mul_right (e + 1) sigQ))
        (hmAdvd'.trans (dvd_mul_left sigQ (e + 1)))
    have hdvd2 : Q ^ (M - 1) * mA ∣ sig n := by
      rw [hsig]
      exact hdvd.trans (dvd_mul_right ((e + 1) * sigQ) sigA)
    have hndvd2 : e * (Q ^ (M - 1) * mA) ∣ e * sig n := Nat.mul_dvd_mul_left e hdvd2
    rwa [← hn_eq] at hndvd2
  have hnndvd : ¬ n ∣ sig n := by
    intro h
    have he1 : e ∣ sig n := by
      have : e ∣ n := by rw [hn_eq]; exact dvd_mul_right e _
      exact this.trans h
    rw [hsig] at he1
    rcases heprime.dvd_mul.mp he1 with h | h
    · rcases heprime.dvd_mul.mp h with h | h
      · have : e ∣ 1 := by
          have := Nat.dvd_sub h (dvd_refl e)
          rwa [show e + 1 - e = 1 by omega] at this
        have := Nat.le_of_dvd (by norm_num) this
        have := heprime.one_lt
        omega
      · have := Nat.le_of_dvd hsigQpos h
        have : sigQ ≤ sigQ * sigA := Nat.le_mul_of_pos_right sigQ hsigApos
        omega
    · have := Nat.le_of_dvd hsigApos h
      have : sigA ≤ sigQ * sigA := by
        rw [mul_comm sigQ sigA]
        exact Nat.le_mul_of_pos_right sigA hsigQpos
      omega
  have hsigQ_cast : (sigQ : ℝ) = ∑ i ∈ Finset.range M, (Q : ℝ) ^ i := by
    dsimp only [sigQ]
    push_cast
    rfl
  have hsigA_cast : (sigA : ℝ) = ∏ p ∈ A, ∑ i ∈ Finset.range L, (p : ℝ) ^ i := by
    dsimp only [sigA]
    push_cast
    rfl
  have hmA_cast : (mA : ℝ) = ∏ p ∈ A, (p : ℝ) ^ (L - 1) := by
    dsimp only [mA]
    push_cast
    rfl
  have hn_cast : (n : ℝ) = (e : ℝ) * (Q : ℝ) ^ (M - 1) * (mA : ℝ) := by
    dsimp only [n]
    push_cast
    ring
  have habund : (sig n : ℝ) / (n : ℝ) =
      ((e : ℝ) + 1) / (e : ℝ) * ((sigQ : ℝ) / (Q : ℝ) ^ (M - 1)) * ((sigA : ℝ) / (mA : ℝ)) := by
    rw [hsig, hn_cast]
    have he0 : (e : ℝ) ≠ 0 := by exact_mod_cast heprime.ne_zero
    have hQ0 : (Q : ℝ) ≠ 0 := by exact_mod_cast hQprime.ne_zero
    have hmA0 : (mA : ℝ) ≠ 0 := by exact_mod_cast hmAne
    push_cast
    field_simp
  have hG : (sigQ : ℝ) / (Q : ℝ) ^ (M - 1) ≤ 1 + 1 / ((Q : ℝ) - 1) := by
    rw [hsigQ_cast]
    have hQ1 : (1 : ℝ) < Q := by exact_mod_cast (by omega : 1 < Q)
    have hpos : 0 < (Q : ℝ) - 1 := by linarith
    have hgeom : (∑ i ∈ Finset.range M, (Q : ℝ) ^ i) * ((Q : ℝ) - 1) = (Q : ℝ) ^ M - 1 :=
      geom_sum_mul (Q : ℝ) M
    have hle : (∑ i ∈ Finset.range M, (Q : ℝ) ^ i) ≤ (Q : ℝ) ^ M / ((Q : ℝ) - 1) := by
      rw [le_div_iff₀ hpos]
      have : (∑ i ∈ Finset.range M, (Q : ℝ) ^ i) * ((Q : ℝ) - 1) ≤ (Q : ℝ) ^ M := by
        rw [hgeom]
        exact sub_le_iff_le_add.mpr (le_add_of_nonneg_right zero_le_one)
      exact this
    calc (∑ i ∈ Finset.range M, (Q : ℝ) ^ i) / (Q : ℝ) ^ (M - 1)
        ≤ ((Q : ℝ) ^ M / ((Q : ℝ) - 1)) / (Q : ℝ) ^ (M - 1) :=
          div_le_div_of_nonneg_right hle (by positivity)
      _ = (Q : ℝ) / ((Q : ℝ) - 1) := by
          have hQpow : (Q : ℝ) ^ M = (Q : ℝ) ^ (M - 1) * (Q : ℝ) := by
            rw [← pow_succ, Nat.sub_add_cancel hMpos]
          rw [hQpow]
          field_simp
      _ = 1 + 1 / ((Q : ℝ) - 1) := by field_simp; ring
  have hG1 : 1 ≤ (sigQ : ℝ) / (Q : ℝ) ^ (M - 1) := by
    rw [hsigQ_cast]
    have hQ0 : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
    rw [le_div_iff₀ (by positivity)]
    have hmem : M - 1 ∈ Finset.range M := Finset.mem_range.mpr (by omega)
    have hsingle := Finset.single_le_sum (f := fun i => (Q : ℝ) ^ i) (fun i _ => by positivity) hmem
    rw [one_mul]
    exact hsingle
  have hE1 : ((e : ℝ) + 1) / (e : ℝ) ≤ 1 + 1 / (16 * (j : ℝ)) := by
    have he0 : (0 : ℝ) < e := by exact_mod_cast (by omega : 0 < e)
    have hj : (0 : ℝ) < j := by exact_mod_cast hj
    have hsplit : ((e : ℝ) + 1) / (e : ℝ) = 1 + 1 / (e : ℝ) := by field_simp
    rw [hsplit]
    have hle : 1 / (e : ℝ) ≤ 1 / (16 * (j : ℝ)) :=
      one_div_le_one_div_of_le (mul_pos (by norm_num) hj)
        (by exact_mod_cast (by omega : 16 * j ≤ e))
    exact add_le_add_right hle 1
  have hE1' : 1 ≤ ((e : ℝ) + 1) / (e : ℝ) := by
    have he0 : (0 : ℝ) < e := by exact_mod_cast (by omega : 0 < e)
    rw [le_div_iff₀ he0, one_mul]
    exact le_add_of_nonneg_right zero_le_one
  have hG_bound : (sigQ : ℝ) / (Q : ℝ) ^ (M - 1) ≤ 1 + 1 / (16 * (j : ℝ)) := by
    have hle : 1 / ((Q : ℝ) - 1) ≤ 1 / (16 * (j : ℝ)) := by
      apply one_div_le_one_div_of_le (by positivity)
      have h1 : 16 * j + 1 ≤ Q := by omega
      have hcast : ((16 * j + 1 : ℕ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast h1
      push_cast at hcast
      exact le_sub_iff_add_le.mpr hcast
    exact le_trans hG (add_le_add_right hle 1)
  have hPA : (sigA : ℝ) / (mA : ℝ) = ∏ p ∈ A, ∑ i ∈ Finset.range L, (1 : ℝ) / (p : ℝ) ^ i := by
    rw [hsigA_cast, hmA_cast, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (by have := hAgt2 p hp; omega : 0 < p)
    have h := geom_div_pow hp0 L (by omega)
    rw [h]
    apply Finset.sum_congr rfl
    intro i _
    rw [one_div_pow]
  have hPA0 : 0 ≤ (sigA : ℝ) / (mA : ℝ) := by
    rw [hPA]
    apply Finset.prod_nonneg
    intro p hp
    apply Finset.sum_nonneg
    intro i _
    positivity
  have hubStrong : (sig n : ℝ) / (n : ℝ) ≤ 2-1/(4*(j:ℝ)) := by
    rw [habund]
    have hPA' : (sigA : ℝ) / (mA : ℝ) < 2 - 1 / (2 * (j : ℝ)) := by rw [hPA]; exact hPhi
    have hE0 : 0 ≤ ((e : ℝ) + 1) / (e : ℝ) :=
      div_nonneg (by positivity) (Nat.cast_nonneg e)
    have hG0 : 0 ≤ (sigQ : ℝ) / (Q : ℝ) ^ (M - 1) :=
      div_nonneg (Nat.cast_nonneg sigQ) (by positivity)
    have hb0 : 0 ≤ 1 + 1 / (16 * (j : ℝ)) := by
      have h16 : 0 ≤ 16 * (j : ℝ) := mul_nonneg (by norm_num) (Nat.cast_nonneg j)
      have : 0 ≤ 1 / (16 * (j : ℝ)) := div_nonneg (by norm_num) h16
      exact add_nonneg zero_le_one this
    have h1 : ((e : ℝ) + 1) / (e : ℝ) * ((sigQ : ℝ) / (Q : ℝ) ^ (M - 1)) ≤
        (1 + 1 / (16 * (j : ℝ))) * (1 + 1 / (16 * (j : ℝ))) :=
      mul_le_mul hE1 hG_bound hG0 hb0
    have h2a : ((e : ℝ) + 1) / (e : ℝ) * ((sigQ : ℝ) / (Q : ℝ) ^ (M - 1)) * ((sigA : ℝ) / (mA : ℝ)) ≤
        ((e : ℝ) + 1) / (e : ℝ) * ((sigQ : ℝ) / (Q : ℝ) ^ (M - 1)) * (2 - 1 / (2 * (j : ℝ))) :=
      mul_le_mul_of_nonneg_left (le_of_lt hPA') (mul_nonneg hE0 hG0)
    have h2b : 0 ≤ 2 - 1 / (2 * (j : ℝ)) := le_of_lt (lt_of_le_of_lt hPA0 hPA')
    have h2 : ((e : ℝ) + 1) / (e : ℝ) * ((sigQ : ℝ) / (Q : ℝ) ^ (M - 1)) * ((sigA : ℝ) / (mA : ℝ)) ≤
        (1 + 1 / (16 * (j : ℝ))) * (1 + 1 / (16 * (j : ℝ))) * (2 - 1 / (2 * (j : ℝ))) :=
      le_trans h2a (mul_le_mul_of_nonneg_right h1 h2b)
    have hkey2 : (1 + 1 / (16 * (j : ℝ))) * (1 + 1 / (16 * (j : ℝ))) * (2 - 1 / (2 * (j : ℝ))) ≤ 2-1/(4*(j:ℝ)) := by
      have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
      have hjid : (1 : ℝ) / (2 * (j : ℝ)) = 8 * (1 / (16 * (j : ℝ))) := by field_simp; ring
      rw [hjid,show (1:ℝ)/(4*(j:ℝ))=4*(1/(16*(j:ℝ))) by field_simp;ring]
      set t : ℝ := 1 / (16 * (j : ℝ))
      have ht : 0 < t := by positivity
      have hid : (1 + t) * (1 + t) * (2 - 8 * t) = 2 - 4 * t - 14 * t ^ 2 - 8 * t ^ 3 := by ring
      rw [hid]
      have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
      have ht3 : 0 ≤ t ^ 3 := by positivity
      linarith
    calc ((e : ℝ) + 1) / (e : ℝ) * ((sigQ : ℝ) / (Q : ℝ) ^ (M - 1)) * ((sigA : ℝ) / (mA : ℝ))
        ≤ (1 + 1 / (16 * (j : ℝ))) * (1 + 1 / (16 * (j : ℝ))) * (2 - 1 / (2 * (j : ℝ))) := h2
      _ ≤ 2-1/(4*(j:ℝ)) := hkey2
  have hub : (sig n : ℝ)/(n:ℝ) < 2 := by
    have hh : (0:ℝ)<1/(4*(j:ℝ)) := by positivity
    linarith only [hubStrong,hh]
  have hlb : (2 - 1 / (j : ℝ)) < (sig n : ℝ) / (n : ℝ) := by
    rw [habund]
    have hPA' : (2 - 1 / (j : ℝ)) < (sigA : ℝ) / (mA : ℝ) := by rw [hPA]; exact hPlo
    have h2 : 1 ≤ ((e : ℝ) + 1) / (e : ℝ) * ((sigQ : ℝ) / (Q : ℝ) ^ (M - 1)) :=
      one_le_mul_of_one_le_of_one_le hE1' hG1
    have h1 : (sigA : ℝ) / (mA : ℝ) ≤
        ((e : ℝ) + 1) / (e : ℝ) * ((sigQ : ℝ) / (Q : ℝ) ^ (M - 1)) * ((sigA : ℝ) / (mA : ℝ)) :=
      le_trans (le_of_eq (one_mul _).symm) (mul_le_mul_of_nonneg_right h2 hPA0)
    exact lt_of_lt_of_le hPA' h1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero hnne)
  have hsig_lt : sig n < 2 * n := by
    have h := (div_lt_iff₀ hn0).mp hub
    have h2 : (sig n : ℝ) < ((2 * n : ℕ) : ℝ) := by push_cast; exact h
    exact_mod_cast h2
  have hsig_gt : n < sig n := by
    have h := (lt_div_iff₀ hn0).mp hlb
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
    have hle : 1 / (j : ℝ) ≤ 1 := by rw [div_le_one hj0]; exact hj1
    have hge1 : (1 : ℝ) ≤ 2 - 1 / (j : ℝ) := by
      have : 2 - 1 / (j : ℝ) = 1 + (1 - 1 / (j : ℝ)) := by ring
      rw [this]
      exact le_add_of_nonneg_right (sub_nonneg.mpr hle)
    have h1 : (n : ℝ) ≤ (2 - 1 / (j : ℝ)) * (n : ℝ) :=
      calc (n : ℝ) = 1 * (n : ℝ) := (one_mul _).symm
        _ ≤ (2 - 1 / (j : ℝ)) * (n : ℝ) := mul_le_mul_of_nonneg_right hge1 hn0.le
    have h2 : (n : ℝ) < (sig n : ℝ) := lt_of_le_of_lt h1 h
    exact_mod_cast h2
  have hjdef : j * (2 * n - sig n) < n := by
    have h := (lt_div_iff₀ hn0).mp hlb
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
    have h3 : (2 - 1 / (j : ℝ)) * (n : ℝ) < (sig n : ℝ) := h
    have h4 : (j : ℝ) * ((2 - 1 / (j : ℝ)) * (n : ℝ)) < (j : ℝ) * (sig n : ℝ) :=
      mul_lt_mul_of_pos_left h3 hj0
    have h5 : (j : ℝ) * ((2 - 1 / (j : ℝ)) * (n : ℝ)) = (2 * (j : ℝ) - 1) * (n : ℝ) := by
      field_simp
    rw [h5] at h4
    have h2 : (2 * (j : ℝ) - 1) * (n : ℝ) < (j : ℝ) * (sig n : ℝ) := h4
    have h6 : (2 * j - 1) * n < j * sig n := by
      have hc : ((2 * j - 1 : ℕ) : ℝ) = 2 * (j : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * j)]
        push_cast
        ring
      have h2' : ((2 * j - 1 : ℕ) : ℝ) * (n : ℝ) < (j : ℝ) * (sig n : ℝ) := by
        rw [hc]
        exact h2
      exact_mod_cast h2'
    have h7 : (2 * j - 1) * n = 2 * j * n - n := by rw [Nat.sub_mul, one_mul]
    have h8 : j * (2 * n - sig n) = 2 * j * n - j * sig n := by
      rw [Nat.mul_sub_left_distrib]
      ring
    omega
  have hodd_n : Odd n := by
    dsimp only [n]
    exact (he_odd.mul hQodd.pow).mul (odd_prod fun p hp => (hAodd p hp).pow)
  have heuler : ∃ e' a s : ℕ, e'.Prime ∧ e' % 4 = 1 ∧ e'.Coprime s ∧ n = e' ^ (4 * a + 1) * s ^ 2 := by
    refine ⟨e, 0, Q ^ ((M - 1) / 2) * ∏ p ∈ A, p ^ ((L - 1) / 2), heprime, he4, ?_, ?_⟩
    · apply Nat.Coprime.mul_right
      · apply Nat.Coprime.pow_right
        rw [Nat.Prime.coprime_iff_not_dvd heprime]
        intro h
        have := Nat.le_of_dvd hQprime.pos h
        omega
      · apply Nat.Coprime.prod_right
        intro p hp
        apply Nat.Coprime.pow_right
        rw [Nat.Prime.coprime_iff_not_dvd heprime]
        intro h
        have := Nat.le_of_dvd (hAprime p hp).pos h
        have := hegtA p hp
        omega
    · dsimp only [n]
      have h1 : (M - 1) / 2 * 2 = M - 1 := by obtain ⟨k, hk⟩ := hMeven; omega
      have h2 : (L - 1) / 2 * 2 = L - 1 := by obtain ⟨k, hk⟩ := hL1even; omega
      have hs : (Q ^ ((M - 1) / 2) * ∏ p ∈ A, p ^ ((L - 1) / 2)) ^ 2 =
          Q ^ (M - 1) * ∏ p ∈ A, p ^ (L - 1) := by
        rw [mul_pow]
        have hA2 : (∏ p ∈ A, p ^ ((L - 1) / 2)) ^ 2 = ∏ p ∈ A, p ^ (L - 1) := by
          rw [← Finset.prod_pow]
          apply Finset.prod_congr rfl
          intro p hp
          rw [← pow_mul, h2]
        have hQ2 : (Q ^ ((M - 1) / 2)) ^ 2 = Q ^ (M - 1) := by rw [← pow_mul, h1]
        rw [hA2, hQ2]
      have he1 : e ^ (4 * 0 + 1) = e := by norm_num
      rw [hs, he1]
      ring
  have hjn : j < n := by
    have hpos : 0 < Q ^ (M - 1) * mA :=
      mul_pos (pow_pos (by have := hQprime.one_lt; omega) _) (Nat.pos_of_ne_zero hmAne)
    have h1 : e ≤ n := by
      dsimp only [n]
      rw [Nat.mul_assoc]
      exact Nat.le_mul_of_pos_right e hpos
    omega
  have hcapq : ∀ q ∈ n.primeFactors,
      (∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ sig (p ^ n.factorization p) ∧
        ∃ h ∈ Finset.Icc 1 j, p ^ h % q = 1) → q = Q ∧ 2 ≤ j := by
    intro q hq ⟨p, hp, hpq, hdvd, ⟨h, hh, hord⟩⟩
    have hq' : q = e ∨ q = Q ∨ q ∈ A := by
      rw [hpf] at hq
      simpa using hq
    have hp' : p = e ∨ p = Q ∨ p ∈ A := by
      rw [hpf] at hp
      simpa using hp
    have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
    have hhj : h ≤ j := (Finset.mem_Icc.mp hh).2
    have hL_gt_h : h < L := by omega
    rcases hq' with hqe | hqQ | hqA
    · rw [hqe] at hdvd hord hpq
      rcases hp' with hpe | hpQ | hpA
      · rw [hpe] at hpq
        exact absurd rfl hpq
      · rw [hpQ] at hdvd hord hpq
        exfalso
        rw [hfac_Q] at hdvd
        rw [sig_prime_pow hQprime] at hdvd
        rw [Nat.sub_add_cancel hMpos] at hdvd
        have := Nat.le_of_dvd hsigQpos hdvd
        have : sigQ ≤ sigQ * sigA := Nat.le_mul_of_pos_right sigQ hsigApos
        omega
      · exfalso
        rw [hfac_p p hpA] at hdvd
        rw [sig_prime_pow (hAprime p hpA)] at hdvd
        rw [Nat.sub_add_cancel hLpos] at hdvd
        have hle1 : ∑ k ∈ Finset.range L, p ^ k ≤ sigA := by
          apply Finset.single_le_prod (f := fun q => ∑ k ∈ Finset.range L, q ^ k)
          · intro q _
            have hmem : 0 ∈ Finset.range L := Finset.mem_range.mpr (by omega)
            have := Finset.single_le_sum (f := fun k => q ^ k) (fun k _ => Nat.zero_le _) hmem
            simpa using this
          · exact hpA
        have hsumpos : 0 < ∑ k ∈ Finset.range L, p ^ k := by
          have hmem : 0 ∈ Finset.range L := Finset.mem_range.mpr (by omega)
          have := Finset.single_le_sum (f := fun k => p ^ k) (fun k _ => Nat.zero_le _) hmem
          have h1 : 1 ≤ ∑ k ∈ Finset.range L, p ^ k := by simpa using this
          omega
        have := Nat.le_of_dvd hsumpos hdvd
        have : sigA ≤ sigQ * sigA := by
          rw [mul_comm sigQ sigA]
          exact Nat.le_mul_of_pos_right sigA hsigQpos
        omega
    · rw [hqQ] at hdvd hord hpq
      rcases hp' with hpe | hpQ | hpA
      · rw [hpe] at hdvd hord hpq
        refine ⟨hqQ, ?_⟩
        by_contra hj1
        have hh1' : h = 1 := by omega
        rw [hfac_e] at hdvd
        rw [sig_prime_pow heprime] at hdvd
        have h1 : ∑ k ∈ Finset.range (1 + 1), e ^ k = e + 1 := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
          ring
        rw [h1] at hdvd
        have hmod1 : e ≡ 1 [MOD Q] := by
          show e % Q = 1 % Q
          have h2 : e ^ h % Q = 1 := hord
          rw [hh1', pow_one] at h2
          rw [h2, Nat.mod_eq_of_lt (by have := hQgt2; omega)]
        have hmod2 : (e + 1) % Q = 0 := Nat.mod_eq_zero_of_dvd hdvd
        have hmod3 : (e + 1) % Q = 2 % Q :=
          hmod1.add (Nat.ModEq.refl (1 : ℕ))
        have hmod4 : (2 : ℕ) % Q = 0 := by rw [← hmod3, hmod2]
        have h5 : Q ∣ 2 := Nat.dvd_of_mod_eq_zero hmod4
        have := Nat.le_of_dvd (by norm_num) h5
        omega
      · rw [hpQ] at hpq
        exact absurd rfl hpq
      · exfalso
        rw [hfac_p p hpA] at hdvd
        rw [sig_prime_pow (hAprime p hpA)] at hdvd
        rw [Nat.sub_add_cancel hLpos] at hdvd
        have hdvd2 : Q ∣ p ^ L - 1 :=
          dvd_pow_sub_one_of_dvd_geom (by have := hAgt2 p hpA; omega) hdvd
        have hmod1 : p ^ L ≡ 1 [MOD Q] :=
          modEq_one_of_dvd_sub (one_le_pow₀ (by have := hAgt2 p hpA; omega)) hdvd2
        have hmod2 : p ^ h ≡ 1 [MOD Q] := by
          show p ^ h % Q = 1 % Q
          rw [hord, Nat.mod_eq_of_lt (by have := hQgt2; omega)]
        have hp1 : p ≡ 1 [MOD Q] := pow_eq_one_modEq hLprime hh1 hL_gt_h hmod1 hmod2
        have hdvd3 : Q ∣ p - 1 := by
          have h0 : (p - 1) % Q = 0 := Nat.sub_mod_eq_zero_of_mod_eq hp1
          exact Nat.dvd_of_mod_eq_zero h0
        have := Nat.le_of_dvd (by have := hAgt2 p hpA; omega : 0 < p - 1) hdvd3
        have := hQgtA p hpA
        omega
    · rcases hp' with hpe | hpQ | hpA
      · rw [hpe] at hdvd hord hpq
        exfalso
        rw [hfac_e] at hdvd
        rw [sig_prime_pow heprime] at hdvd
        have h1 : ∑ k ∈ Finset.range (1 + 1), e ^ k = e + 1 := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
          ring
        rw [h1] at hdvd
        have h2 : e ≡ 1 [MOD q] := he_modp q hqA
        have hmod2 : (e + 1) % q = 0 := Nat.mod_eq_zero_of_dvd hdvd
        have hmod3 : (e + 1) % q = 2 % q := h2.add (Nat.ModEq.refl (1 : ℕ))
        have hmod4 : (2 : ℕ) % q = 0 := by rw [← hmod3, hmod2]
        have h5 : q ∣ 2 := Nat.dvd_of_mod_eq_zero hmod4
        have := Nat.le_of_dvd (by norm_num) h5
        have := hAgt q hqA
        omega
      · rw [hpQ] at hdvd hord hpq
        exfalso
        exact hordQ q hqA h hh1 hhj hord
      · exfalso
        rw [hfac_p p hpA] at hdvd
        rw [sig_prime_pow (hAprime p hpA)] at hdvd
        rw [Nat.sub_add_cancel hLpos] at hdvd
        exact (noSmallCyclo (hAprime q hqA) hLprime ((hOldA q hqA).trans hOldL) (hAprime p hpA).pos) hdvd
  have hcapcard : captured j n ≤ 1 := by
    have hsub : (n.primeFactors.filter fun q =>
        ∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ sig (p ^ n.factorization p) ∧
          ∃ h ∈ Finset.Icc 1 j, p ^ h % q = 1) ⊆ {Q} := by
      intro q hq
      simp only [Finset.mem_filter] at hq
      rw [Finset.mem_singleton]
      exact (hcapq q hq.1 hq.2).1
    calc captured j n = (n.primeFactors.filter fun q =>
          ∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ sig (p ^ n.factorization p) ∧
            ∃ h ∈ Finset.Icc 1 j, p ^ h % q = 1).card := rfl
      _ ≤ ({Q} : Finset ℕ).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton Q
  have hfinal : 2 * (j + 1) * (captured j n + 1) ≤ n.primeFactors.card := by
    rw [hpfcard]
    have h1 : 2 * (j + 1) * (captured j n + 1) ≤ 2 * (j + 1) * 2 := by
      apply Nat.mul_le_mul_left
      omega
    have h2 : 4 * (j + 1) ≤ A.card + 2 := by omega
    omega
  have hseed : seed j n e := by
    refine ⟨hjn, hodd_n, heuler, heprime, by omega, ?_, hndvd, hnndvd, hsig_gt, hsig_lt, hjdef, hfinal⟩
    rw [hn_eq]
    exact dvd_mul_right _ _
  have hmodEodd : Odd modE := hQodd.pow
  have ht2 : 2 ∣ t := by
    have heven : 2 ∣ modE*t := het ▸ (by omega : 2 ∣ e+1)
    exact (Nat.prime_two.dvd_mul.mp heven).resolve_left hmodEodd.not_two_dvd_nat
  obtain ⟨u,hu⟩ := ht2
  obtain ⟨w,hw⟩ := hmAdvd
  change sigQ = mA*w at hw
  have hmw : w ≠ 0 := by rintro rfl; simp [hw] at hsigQpos
  let s := u*w*sigA
  have hnDiv : n / e = modE*mA := by rw [hn_eq,Nat.mul_div_cancel_left _ heprime.pos]
  have heq : sig n = 2*(n/e)*s := by
    rw [hsig,hnDiv,het,hu,hw]
    dsimp only [s,modE]
    ring
  have hse : s < e := by
    rw [heq,hnDiv,hn_eq] at hsig_lt
    change 2*(modE*mA)*s < 2*(e*(modE*mA)) at hsig_lt
    by_contra! hes
    have hh := Nat.mul_le_mul_left (2*(modE*mA)) hes
    nlinarith only [hsig_lt,hh]
  have hsp : 0 < s := by
    by_contra! hz
    have hs0 : s = 0 := by omega
    rw [heq,hs0,mul_zero] at hsig_gt
    omega
  have hnodA (q) (hp : q.Prime) (hq : q < L) : ¬ q ∣ sigA := by
    intro hd
    obtain ⟨p,hpA,hdp⟩ := prime_dvd_prod_exists hp hd
    exact noSmallCyclo hp hLprime hq (hAprime p hpA).pos hdp
  have hnu (q) (h : e ≡ 1 [MOD q]) (hq : 2 < q) : ¬ q ∣ u := by
    intro hd
    have hx : q ∣ e+1 := by rw [het,hu]; exact hd.trans ((dvd_mul_left u 2).trans (dvd_mul_left _ _))
    have hq2 := ((h.add_right 1).dvd_iff (dvd_refl _)).mp hx
    have := Nat.le_of_dvd (by decide : 0 < 1+1) hq2
    omega
  have hn2u : ¬ 2 ∣ u := by
    rintro ⟨b,hb⟩
    have ff : 4 ∣ e+1 := ⟨modE*b,by rw [het,hu,hb]; dsimp [modE]; ring⟩
    omega
  have hnq : ¬ Q ∣ sigQ := by
    intro hd
    have hx := dvd_pow_sub_one_of_dvd_geom hQprime.pos hd
    have hy := (dvd_pow_self Q (by omega : M ≠ 0))
    have hz := Nat.dvd_sub hy hx
    have hpos := pow_pos hQprime.pos M
    rw [show Q^M-(Q^M-1)=1 by omega] at hz
    exact hQprime.not_dvd_one hz
  have ha (p) (hp : p ∈ A) : ¬ p ∣ w := by
    have hh := hval p hp
    change sigQ.factorization p = _ at hh
    rw [hw,Nat.factorization_mul hmAne hmw,Finsupp.add_apply,
      show mA.factorization p = L-1 from prodFac _ hAprime hp] at hh
    intro hd
    have hf := (hAprime p hp).factorization_pos_of_dvd hmw hd
    omega
  have hnQA : ¬ Q ∣ sigA := by intro hd;have := Nat.le_of_dvd hsigApos hd;change Qold+sigA < Y at hY; omega
  refine ⟨n,e,s,hseed,?_,heq,?_,?_,?_⟩
  · apply Nat.coprime_of_dvd
    intro q hp hqs hqn
    have hmem := Nat.mem_primeFactors.mpr ⟨hp,hqn,hnne⟩
    rw [hpf] at hmem
    simp only [mem_insert] at hmem
    rcases hmem with rfl | rfl | hpA
    · have := Nat.le_of_dvd hsp hqs; omega
    · rcases hp.dvd_mul.mp hqs with hh | hh
      · rcases hp.dvd_mul.mp hh with hd | hd
        · exact hQt (hu ▸ (hd.trans (dvd_mul_left u 2)))
        · exact hnq (hw ▸ (hd.trans (dvd_mul_left w mA)))
      · exact hnQA hh
    · rcases hp.dvd_mul.mp hqs with hh | hh
      · rcases hp.dvd_mul.mp hh with hd | hd
        · exact hnu _ (he_modp _ hpA) (hAgt2 _ hpA) hd
        · exact ha _ hpA hd
      · exact hnodA _ hp ((hOldA _ hpA).trans hOldL) hh
  · intro q hq
    by_contra! hjq
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hq
    have hfac := Nat.dvd_factorial hp.pos hjq
    rcases hp.dvd_mul.mp hd with hh | hh
    · rcases hp.dvd_mul.mp hh with hv | hv
      · by_cases h2 : q = 2
        · exact hn2u (h2 ▸ hv)
        · exact hnu _ (hemodF.of_dvd (hfac.trans (dvd_mul_left _ _))) (by have := hp.two_le; omega) hv
      · have hdq : q ∣ sigQ := hw ▸ (hv.trans (dvd_mul_left w mA))
        have hnpaid : ¬ q ∣ paid := fun hd => by have := hAgt q (hdpaid q hp hd);omega
        exact oddGeom hModd hp (havoidQ q hp (by omega) hnpaid) hdq
    · exact hnodA _ hp (by omega) hh
  · have hu0 : u ≠ 0 := by rintro rfl; simp [s] at hsp
    have huu : u ≤ (e+1)^1 := by
      rw [pow_one,het,hu]
      have hh : u ∣ modE*(2*u) := (dvd_mul_left _ _).trans (dvd_mul_left _ _)
      exact Nat.le_of_dvd (by change 0 < Q^(M-1)*(2*u);positivity) hh
    have hmu := hmassE u hu0 huu (by
      intro q hq
      obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hq
      by_contra! hle
      by_cases h2 : q = 2
      · exact hn2u (h2 ▸ hd)
      have hq2 : 2 < q := by have := hp.two_le;omega
      by_cases hfm : q ∣ fullMod
      · rcases hp.dvd_mul.mp hfm with hpow | hF
        · have h' := (hQprime.dvd_iff_eq hp.ne_one).mp (prime_dvd_pow_imp hp hpow)
          subst q; exact hQt (hu ▸ (hd.trans (dvd_mul_left u 2)))
        · exact hnu _ (hemodF.of_dvd hF) hq2 hd
      · exact hnu _ (havoidE q hp hle hfm) hq2 hd)
    have hww : w ≤ (Q+1)^M := by
      refine le_trans ?_ (geomSizePos Q M hQprime.pos)
      change w ≤ sigQ
      exact Nat.le_of_dvd hsigQpos (hw ▸ dvd_mul_left _ _)
    have hmw' := hmassQ w hmw hww (by
      intro q hq
      obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hq
      by_contra! hle
      by_cases hm : q ∣ paid
      · exact ha _ (hdpaid q hp hm) hd
      · have hh : q ∣ sigQ := hw ▸ (hd.trans (dvd_mul_left _ _))
        exact oddGeom hModd hp (havoidQ q hp hle hm) hh)
    have hmul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : mass (a*b) ≤ mass a+mass b := by
      simp only [mass,Nat.primeFactors_mul ha hb]
      have hh := Finset.sum_union_inter (s₁ := a.primeFactors) (s₂ := b.primeFactors) (f := fun q:ℕ => (1:ℝ)/q)
      have hi : 0 ≤ ∑ q ∈ a.primeFactors ∩ b.primeFactors, (1:ℝ)/q := Finset.sum_nonneg (fun _ _ => by positivity)
      linarith
    have hh : mass s ≤ mass u + mass w + mass sigA := (hmul (mul_ne_zero hu0 hmw) hsigApos.ne').trans (add_le_add (hmul hu0 hmw) le_rfl)
    have hb := mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ (1000*j:ℕ))
    change ((1000*j:ℕ):ℝ)*mass sigA ≤ 1 at hmassA
    linarith only [hmu,hmw',hmassA,hb]
  · have hnQ : 0 < modE*mA := Nat.mul_pos (pow_pos hQprime.pos _) (Nat.pos_of_ne_zero hmAne)
    rw [heq,hnDiv,hn_eq] at hubStrong
    change ((2*(modE*mA)*s:ℕ):ℝ)/((e*(modE*mA):ℕ):ℝ) ≤ _ at hubStrong
    push_cast at hubStrong
    have hz : (0:ℝ) < (modE:ℝ)*mA := by exact_mod_cast hnQ
    have he : (0:ℝ) < e := by exact_mod_cast heprime.pos
    have hj' : (0:ℝ) < j := by exact_mod_cast hj
    have hm0 : (modE:ℝ) ≠ 0 := by exact_mod_cast (pow_ne_zero (M-1) hQprime.ne_zero)
    field_simp [hm0] at hubStrong
    exact_mod_cast (show 8*(j:ℝ)*s+e ≤ 8*j*e by linarith only [hubStrong])

end Conjectures.OddPerfect.ExactSeedsAux

namespace Conjectures.OddPerfect.BudgetEnd

open Conjectures.OddPerfect.SingleDeficitSeeds_aux Conjectures.OddPerfect.SizeBounds Finset

theorem prodLower (primes : Finset ℕ) (primeMem : ∀ q ∈ primes, q.Prime) :
    1 - (∑ q ∈ primes, (1:ℝ)/q) ≤ ∏ q ∈ primes, (1-(1:ℝ)/q) := by
  classical
  induction primes using Finset.induction_on with
  | empty => simp
  | @insert p primes hn ih =>
    have hpos := (primeMem p (mem_insert_self ..)).one_lt
    have hf : (1:ℝ)/p ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hpos.le)
    have hmass : 0 ≤ ∑ q ∈ primes, (1:ℝ)/q := sum_nonneg (fun _ _ => by positivity)
    have hb := ih (fun q h => primeMem q (mem_insert_of_mem h))
    have hm := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hf)
    rw [sum_insert hn,prod_insert hn]
    linarith only [hm, mul_nonneg (show (0:ℝ) ≤ 1/p by positivity) hmass]

theorem abundancyBound (b : ℕ) (hb : b ≠ 0) :
    ((sig b:ℝ)/(b:ℝ)) * (1-mass b) ≤ 1 := by
  classical
  let f := fun p => factor (b.factorization p + 1) p
  have heq : (sig b:ℝ)/(b:ℝ) = ∏ p ∈ b.primeFactors, f p := by
    have hsig : sig b = ∏ p ∈ b.primeFactors, ∑ k ∈ range (b.factorization p+1), p^k := Nat.sum_divisors hb
    have hp : (b:ℝ) = ∏ p ∈ b.primeFactors, (p:ℝ)^b.factorization p := by exact_mod_cast Nat.prod_primeFactors_pow_factorization hb
    rw [hsig,hp]
    push_cast
    rw [←Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hm
    have hpos : (0:ℝ)<p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hm).pos
    have hh := geom_div_pow hpos (b.factorization p + 1) (by omega)
    simpa only [Nat.add_sub_cancel, f, factor,div_pow,one_pow] using hh
  have hprod := prodLower b.primeFactors (fun p h => Nat.prime_of_mem_primeFactors h)
  have hnon : 0 ≤ (sig b:ℝ)/(b:ℝ) := by positivity
  refine (mul_le_mul_of_nonneg_left hprod hnon).trans ?_
  rw [heq,←Finset.prod_mul_distrib]
  calc ∏ p ∈ b.primeFactors, (f p * (1-(1:ℝ)/p)) ≤ ∏ _p ∈ b.primeFactors, (1:ℝ) := by
         apply Finset.prod_le_prod₀
         · intro p hp
           have h : (1:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
           exact mul_nonneg (factor_pos _ _ (by omega)).le (sub_nonneg.mpr ((div_le_one (by linarith)).mpr h.le))
         · intro p hp
           have h := (Nat.prime_of_mem_primeFactors hp).one_lt
           have h' : (1:ℝ)<p := by exact_mod_cast h
           have hpos : 0 < 1 - (1:ℝ)/p := sub_pos.mpr ((div_lt_one (by linarith)).mpr h')
           have hu := mul_le_mul_of_nonneg_right (factor_upper (L := b.factorization p+1) h) hpos.le
           rwa [inv_mul_cancel₀ hpos.ne'] at hu
       _ = 1 := by simp

noncomputable def squareB (s : ℕ) := ∏ q ∈ s.primeFactors, q^(2*((s.factorization q+1)/2))

theorem squareBudget {j r s : ℕ} (hj : 0 < j) (hm : ((1000*j:ℕ):ℝ)*mass s ≤ 3)
    (hload : 8*j*s+r ≤ 8*j*r) :
    20*j*sig (squareB s)*s + s*squareB s ≤ 20*j*r*squareB s := by
  classical
  let b := squareB s
  have hb : 0 < b := prod_pos (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)
  have hsub : b.primeFactors ⊆ s.primeFactors := by
    intro p hp
    obtain ⟨hpp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨q,hq,hdq⟩ := prime_dvd_prod_exists hpp hd
    have hqp := ((Nat.prime_of_mem_primeFactors hq).dvd_iff_eq hpp.ne_one).mp (prime_dvd_pow_imp hpp hdq)
    simpa only [←hqp] using hq
  have hz : mass b ≤ mass s := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  let I : ℝ := (sig b:ℝ)/(b:ℝ)
  have hb' : (0:ℝ)<b := by exact_mod_cast hb
  have hI : 0 ≤ I := by dsimp [I]; positivity
  have hauc : I*(1-mass s) ≤ 1 := (mul_le_mul_of_nonneg_left (sub_le_sub_left hz 1) hI).trans (abundancyBound b hb.ne')
  push_cast at hm
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hm0 : 0 ≤ mass s := Finset.sum_nonneg (fun _ _ => by positivity)
  have hm1 : mass s ≤ 1/2 := by nlinarith only [hm,mul_le_mul_of_nonneg_right hj1 hm0]
  have hi2 : I ≤ 2 := by nlinarith only [hauc,mul_le_mul_of_nonneg_left hm1 hI]
  have hjm : 0 ≤ (j:ℝ)*mass s := by positivity
  have hi : 100*(j:ℝ)*I ≤ 100*j + 1 := by
    have hh := mul_le_mul_of_nonneg_left hauc (Nat.cast_nonneg j)
    have h2 := mul_le_mul_of_nonneg_right hi2 hjm
    linarith only [hh,h2,hm]
  have hr : 8*(j:ℝ)*s+r ≤ 8*j*r := by exact_mod_cast hload
  have hsr : s ≤ r := by
    by_contra! h
    have := Nat.mul_lt_mul_of_pos_left h (by positivity : 0 < 8*j)
    omega
  have hsr' : (s:ℝ) ≤ r := by exact_mod_cast hsr
  have hine : 20*(j:ℝ)*I*s+s ≤ 20*j*r := by
    linarith only [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg s),hr,hsr',show (0:ℝ) ≤ s by positivity]
  have hh := mul_le_mul_of_nonneg_right hine hb'.le
  dsimp only [I] at hh
  field_simp [hb'.ne'] at hh
  change 20*j*sig b*s+s*b ≤ 20*j*r*b
  exact_mod_cast (show 20*(j:ℝ)*(sig b:ℝ)*s+s*b ≤ 20*j*r*b by linarith only [hh])

end Conjectures.OddPerfect.BudgetEnd

theorem Conjectures.OddPerfect.RedASquareBudgetRoom : by
  classical
  exact
    let sigma := fun n : ℕ => n.divisors.sum id
    let captured := fun D n : ℕ => (n.primeFactors.filter fun q =>
      ∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ sigma (p ^ n.factorization p) ∧
        ∃ h ∈ Finset.Icc 1 D, p ^ h % q = 1).card
    let seed := fun j n r : ℕ =>
      j < n ∧ Odd n ∧ (∃ e a s : ℕ, e.Prime ∧ e % 4 = 1 ∧ e.Coprime s ∧ n = e^(4*a+1)*s^2) ∧
      r.Prime ∧ j < r ∧ r ∣ n ∧ n ∣ r * sigma n ∧ ¬n ∣ sigma n ∧
      n < sigma n ∧ sigma n < 2*n ∧ j * (2*n - sigma n) < n ∧
      2*(j+1)*(captured j n + 1) ≤ n.primeFactors.card
    let squareMultiple := fun s : ℕ => ∏ q ∈ s.primeFactors, q ^ (2 * ((s.factorization q + 1) / 2))

    ∀ j : ℕ, 0 < j → ∃ n r s : ℕ,
      seed j n r ∧ s.Coprime n ∧ sigma n = 2 * (n / r) * s ∧
      (∀ q ∈ s.primeFactors, j < q) ∧
      20 * j * sigma (squareMultiple s) * s + s * squareMultiple s ≤ 20 * j * r * squareMultiple s := by
  dsimp only
  intro j hj
  obtain ⟨n,r,s,hseed,hcop,heq,hrough,hmass,hload⟩ := Conjectures.OddPerfect.ExactSeedsAux.exactSeeds j hj
  exact ⟨n,r,s,hseed,hcop,heq,hrough,Conjectures.OddPerfect.BudgetEnd.squareBudget hj hmass hload⟩
